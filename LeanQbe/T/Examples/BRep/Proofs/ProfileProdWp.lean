/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.BRep.Src.ProfileProd
public import LeanQbe.T.Examples.BRep.Proofs.ProfileProdMath
public import LeanQbe.T.Examples.BRep.Proofs.ProfileProdCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.ProfileProdExtrudeWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega
/-! # Revolve Caps/Bands WP Proofs, `ModuleOk`, & `brepProfileProdUnit` (`ProfileProdWp.lean`) -/
set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
namespace LeanQbe.T.Examples.BRep.Proofs
open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Src.ProfileProd
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind
local macro "fwp_dsimp" : tactic =>
  `(tactic| dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, lift2])
local macro "fstep_loads2 " h1:term:arg h2:term:arg " => " k:tacticSeq : tactic =>
  `(tactic| (sym =>
    fsteps_nogrp; ftactic => apply wp_load64_pp $h1
    fsteps_nogrp; ftactic => apply wp_load64_pp $h2
    fsteps_nogrp; ftactic => ($k:tacticSeq)))
local macro "fstep_loads3_rw " rw1:tactic h1:term:arg h2:term:arg h3:term:arg rw2:tactic
    " => " k:tacticSeq : tactic =>
  `(tactic| (sym =>
    fsteps_nogrp; ftactic => ($rw1:tactic); apply wp_load64_pp $h1
    fsteps_nogrp; ftactic => apply wp_load64_pp $h2
    fsteps_nogrp; ftactic => apply wp_load64_pp $h3
    fsteps_nogrp; ftactic => ($rw2:tactic); ($k:tacticSeq)))
local macro "fstep_loads5 " h1:term:arg h2:term:arg h3:term:arg h4:term:arg h5:term:arg
    " => " k:tacticSeq : tactic =>
  `(tactic| (sym =>
    fsteps_nogrp; ftactic => apply wp_load64_pp $h1
    fsteps_nogrp; ftactic => apply wp_load64_pp $h2
    fsteps_nogrp; ftactic => apply wp_load64_pp $h3
    fsteps_nogrp; ftactic => apply wp_load64_pp $h4
    fsteps_nogrp; ftactic => apply wp_load64_pp $h5
    fsteps_nogrp; ftactic => ($k:tacticSeq)))
local macro "fstep_loads6 " h1:term:arg h2:term:arg h3:term:arg h4:term:arg h5:term:arg
    h6:term:arg " => " k:tacticSeq : tactic =>
  `(tactic| (sym =>
    fsteps_nogrp; ftactic => apply wp_load64_pp $h1
    fsteps_nogrp; ftactic => apply wp_load64_pp $h2
    fsteps_nogrp; ftactic => apply wp_load64_pp $h3
    fsteps_nogrp; ftactic => apply wp_load64_pp $h4
    fsteps_nogrp; ftactic => apply wp_load64_pp $h5
    fsteps_nogrp; ftactic => apply wp_load64_pp $h6
    fsteps_nogrp; ftactic => ($k:tacticSeq)))
private abbrev ws := @wp_store64_arg_pp
local macro "fstep_store8 " a:term:arg b:term:arg c:term:arg d:term:arg e:term:arg f:term:arg
    g:term:arg h:term:arg " => " k:tacticSeq : tactic =>
  `(tactic| (sym =>
   fsteps_nogrp; ftactic => apply ws $a
   fsteps_nogrp; ftactic => apply ws $b
   fsteps_nogrp; ftactic => apply ws $c
   fsteps_nogrp; ftactic => apply ws $d
   fsteps_nogrp; ftactic => apply ws $e
   fsteps_nogrp; ftactic => apply ws $f
   fsteps_nogrp; ftactic => apply ws $g
   fsteps_nogrp; ftactic => apply ws $h; ($k:tacticSeq)))
private def capFixed (surfsPtr facesPtr : BitVec 64) (rev : ProfRevolveParamsModel)
    (nL mTot : Nat) (mR : Mem 64) : Mem 64 → Prop :=
  Hold (Hold (ProfSurfArrayAt surfsPtr [profRevStartCapSurf rev, profRevEndCapSurf rev] ⋆
    ProfFaceArrayAt facesPtr [⟨0, 0, nL, profPackOriginTag profTagCap0 0 0⟩,
      ⟨1, mTot, nL, profPackOriginTag profTagCap1 0 0⟩]) ⋆ Eq mR)
private def capStFn (loops : List ProfLoopModel) (segs : List ProfSegModel)
    (rev : ProfRevolveParamsModel) (l j : Nat) : ProfHeModel :=
  let lp := loops.getD l default
  profRevStartCapHe rev segs l (lp.segStart + j)
    (profLoopPrevIdx lp.segStart lp.segCount j) (profLoopNextIdx lp.segStart lp.segCount j)
private def capEnFn (loops : List ProfLoopModel) (segs : List ProfSegModel)
    (rev : ProfRevolveParamsModel) (l j : Nat) : ProfHeModel :=
  let lp := loops.getD l default
  profRevEndCapHe rev segs l (lp.segStart + j)
    (profLoopPrevIdx lp.segStart lp.segCount j) (profLoopNextIdx lp.segStart lp.segCount j)
private def capShL (p : BitVec 64) (ls : List ProfLoopModel) (ss : List ProfSegModel)
    (r : ProfRevolveParamsModel) (k : Nat) : Mem 64 → Prop :=
  let c := ((ls.take k).map ProfLoopModel.segCount).sum
  ProfHeArrayAt p ((List.range k).flatMap fun l =>
    (List.range (ls.getD l default).segCount).map (capStFn ls ss r l)) ⋆
  ProfHeSlots (p + BitVec.ofNat 64 (64 * c)) (ss.length - c)
private def capEhL (p : BitVec 64) (ls : List ProfLoopModel) (ss : List ProfSegModel)
    (r : ProfRevolveParamsModel) (k : Nat) : Mem 64 → Prop :=
  let c := ((ls.take k).map ProfLoopModel.segCount).sum
  ProfHeArrayAt (p + BitVec.ofNat 64 (64 * ss.length)) ((List.range k).flatMap fun l =>
    (List.range (ls.getD l default).segCount).map (capEnFn ls ss r l)) ⋆
  ProfHeSlots (p + BitVec.ofNat 64 (64 * (ss.length + c))) (ss.length - c)
private def capShJ (p : BitVec 64) (ls : List ProfLoopModel) (ss : List ProfSegModel)
    (r : ProfRevolveParamsModel) (l st k : Nat) : Mem 64 → Prop :=
  ProfHeArrayAt p (((List.range l).flatMap fun i =>
    (List.range (ls.getD i default).segCount).map (capStFn ls ss r i)) ++
    (List.range k).map (capStFn ls ss r l)) ⋆
  ProfHeSlots (p + BitVec.ofNat 64 (64 * (st + k))) (ss.length - (st + k))
private def capEhJ (p : BitVec 64) (ls : List ProfLoopModel) (ss : List ProfSegModel)
    (r : ProfRevolveParamsModel) (l st k : Nat) : Mem 64 → Prop :=
  ProfHeArrayAt (p + BitVec.ofNat 64 (64 * ss.length)) (((List.range l).flatMap fun i =>
    (List.range (ls.getD i default).segCount).map (capEnFn ls ss r i)) ++
    (List.range k).map (capEnFn ls ss r l)) ⋆
  ProfHeSlots (p + BitVec.ofNat 64 (64 * (ss.length + (st + k)))) (ss.length - (st + k))
private theorem capFixed_lift_eq {sP fP : BitVec 64} {r : ProfRevolveParamsModel} {nL mT : Nat}
    {mR m : Mem 64} {A : Mem 64 → Prop} (h : (A ⋆ capFixed sP fP r nL mT mR) m) :
    ((A ⋆ Hold (ProfSurfArrayAt sP [profRevStartCapSurf r, profRevEndCapSurf r] ⋆
      ProfFaceArrayAt fP [⟨0, 0, nL, profPackOriginTag profTagCap0 0 0⟩,
        ⟨1, mT, nL, profPackOriginTag profTagCap1 0 0⟩])) ⋆ Eq mR) m := by
  unfold capFixed at h; unfold Hold at h ⊢; fperm h
private theorem capSeg_step_start {hesPtr : BitVec 64} {loops : List ProfLoopModel}
    {segs : List ProfSegModel} {rev : ProfRevolveParamsModel} {l st cnt j : Nat}
    {jBv jpBv jnBv lBv : BitVec 64} {Fix : Mem 64 → Prop} {ml2 : Mem 64}
    (hlLe : l ≤ loops.length)
    (hLpD : loops.getD l default = ⟨st, cnt, (loops.getD l default).isHole,
      (loops.getD l default).loopId⟩)
    (hCur : ((loops.take l).map ProfLoopModel.segCount).sum = st) (hSLt : st + j < segs.length)
    (hSAdd : (BitVec.ofNat 64 st + jBv).toNat = st + j)
    (hSpBv : BitVec.ofNat 64 st + jpBv = BitVec.ofNat 64 (profLoopPrevIdx st cnt j))
    (hSnBv : BitVec.ofNat 64 st + jnBv = BitVec.ofNat 64 (profLoopNextIdx st cnt j))
    (hlBv : lBv.toNat = l)
    (h0In : let h0 := capStFn loops segs rev l j
      h0.v0 < 2 ^ 64 ∧ h0.v1 < 2 ^ 64 ∧ h0.twin < 2 ^ 64 ∧ h0.next < 2 ^ 64 ∧
      h0.prev < 2 ^ 64 ∧ h0.face < 2 ^ 64 ∧ h0.loop < 2 ^ 64 ∧ h0.flags < 2 ^ 64)
    (hm : (Sep2 (capShJ hesPtr loops segs rev l st j)
      (capEhJ hesPtr loops segs rev l st j) ⋆ Fix) ml2) :
    HeStore8Ok ml2 (hesPtr + (BitVec.ofNat 64 st + jBv) * (64 : BitVec 64))
      (BitVec.ofNat 64 (profRevVertPrefix (profRevNumStations rev) segs (st + j)))
      (BitVec.ofNat 64 (profRevVertPrefix (profRevNumStations rev) segs
        (profLoopNextIdx st cnt j)))
      (BitVec.ofNat 64 (capStFn loops segs rev l j).twin)
      (BitVec.ofNat 64 st + jnBv) (BitVec.ofNat 64 st + jpBv) 0#64 lBv
      (BitVec.ofNat 64 (if (segs.getD (st + j) default).kind = 0 then 0 else profHeFlagArc))
      (Sep2 (capShJ hesPtr loops segs rev l st (j + 1))
        (capEhJ hesPtr loops segs rev l st j) ⋆ Fix) := by
  have hLen : (((List.range l).flatMap fun i =>
      (List.range (loops.getD i default).segCount).map (capStFn loops segs rev i)) ++
      (List.range j).map (capStFn loops segs rev l)).length = st + j := by
    rw [List.length_append, profRevCap_len_pp loops l hlLe _, hCur, List.length_map,
      List.length_range]
  have hPull := sep2_pull1 hm; unfold capShJ at hPull
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, hmA⟩ := he_append_raw (base := hesPtr)
    (p := hesPtr + (BitVec.ofNat 64 st + jBv) * (64 : BitVec 64))
    (rem := segs.length - (st + j)) (by omega) (by rw [hLen, bv64_idx64_pp _ _ (st + j) hSAdd])
    (BitVec.ofNat 64 (profRevVertPrefix (profRevNumStations rev) segs (st + j)))
    (BitVec.ofNat 64 (profRevVertPrefix (profRevNumStations rev) segs (profLoopNextIdx st cnt j)))
    (BitVec.ofNat 64 (capStFn loops segs rev l j).twin) (BitVec.ofNat 64 st + jnBv)
    (BitVec.ofNat 64 st + jpBv) 0#64 lBv
    (BitVec.ofNat 64 (if (segs.getD (st + j) default).kind = 0 then 0 else profHeFlagArc))
    (capStFn loops segs rev l j) h0In
    (by rw [hSnBv, hSpBv, ← bv64_ofNat_toNat_eq_pp lBv, hlBv]
        unfold capStFn; rw [hLpD]; dsimp only; unfold profRevStartCapHe profRevVertAt; simp)
    (by rw [hLen]; exact hPull)
  refine ⟨a0, a1, a2, a3, a4, a5, a6, a7, sep2_put1 (by
    unfold capShJ; rw [list_range_succ_map_pp, ← List.append_assoc,
      show st + (j + 1) = (st + j) + 1 by omega]
    rw [hLen, show segs.length - (st + j) - 1 = segs.length - ((st + j) + 1) by omega] at hmA
    exact hmA)⟩
private theorem capSeg_step_end {hesPtr : BitVec 64} {loops : List ProfLoopModel}
    {segs : List ProfSegModel} {rev : ProfRevolveParamsModel} {l st cnt j : Nat}
    {jBv jpBv jnBv lBv : BitVec 64} {Fix : Mem 64 → Prop} {m6 : Mem 64}
    (hlLe : l ≤ loops.length)
    (hLpD : loops.getD l default = ⟨st, cnt, (loops.getD l default).isHole,
      (loops.getD l default).loopId⟩)
    (hCur : ((loops.take l).map ProfLoopModel.segCount).sum = st) (hSLt : st + j < segs.length)
    (hMSAdd : (BitVec.ofNat 64 segs.length + (BitVec.ofNat 64 st + jBv)).toNat =
      segs.length + (st + j))
    (hSpBv : BitVec.ofNat 64 st + jpBv = BitVec.ofNat 64 (profLoopPrevIdx st cnt j))
    (hSnBv : BitVec.ofNat 64 st + jnBv = BitVec.ofNat 64 (profLoopNextIdx st cnt j))
    (hlBv : lBv.toNat = l)
    (h1In : let h1 := capEnFn loops segs rev l j
      h1.v0 < 2 ^ 64 ∧ h1.v1 < 2 ^ 64 ∧ h1.twin < 2 ^ 64 ∧ h1.next < 2 ^ 64 ∧
      h1.prev < 2 ^ 64 ∧ h1.face < 2 ^ 64 ∧ h1.loop < 2 ^ 64 ∧ h1.flags < 2 ^ 64)
    (hm : (Sep2 (capShJ hesPtr loops segs rev l st (j + 1))
      (capEhJ hesPtr loops segs rev l st j) ⋆ Fix) m6) :
    HeStore8Ok m6 (hesPtr + (BitVec.ofNat 64 segs.length + (BitVec.ofNat 64 st + jBv)) *
      (64 : BitVec 64)) (BitVec.ofNat 64 (capEnFn loops segs rev l j).v0)
      (BitVec.ofNat 64 (capEnFn loops segs rev l j).v1)
      (BitVec.ofNat 64 (capEnFn loops segs rev l j).twin)
      (BitVec.ofNat 64 segs.length + (BitVec.ofNat 64 st + jpBv))
      (BitVec.ofNat 64 segs.length + (BitVec.ofNat 64 st + jnBv)) 1#64 lBv
      (BitVec.ofNat 64 (if (segs.getD (st + j) default).kind = 0 then 0 else profHeFlagArc))
      (Sep2 (capShJ hesPtr loops segs rev l st (j + 1))
        (capEhJ hesPtr loops segs rev l st (j + 1)) ⋆ Fix) := by
  have hLen : (((List.range l).flatMap fun i =>
      (List.range (loops.getD i default).segCount).map (capEnFn loops segs rev i)) ++
      (List.range j).map (capEnFn loops segs rev l)).length = st + j := by
    rw [List.length_append, profRevCap_len_pp loops l hlLe _, hCur, List.length_map,
      List.length_range]
  have hPull := sep2_pull2 hm; unfold capEhJ at hPull
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hmB⟩ := he_append_raw
    (base := hesPtr + BitVec.ofNat 64 (64 * segs.length))
    (p := hesPtr + (BitVec.ofNat 64 segs.length + (BitVec.ofNat 64 st + jBv)) * (64 : BitVec 64))
    (rem := segs.length - (st + j)) (by omega)
    (by rw [hLen, bv64_idx64_pp _ _ _ hMSAdd, bv64_ptr_shift_pp])
    (BitVec.ofNat 64 (capEnFn loops segs rev l j).v0)
    (BitVec.ofNat 64 (capEnFn loops segs rev l j).v1)
    (BitVec.ofNat 64 (capEnFn loops segs rev l j).twin)
    (BitVec.ofNat 64 segs.length + (BitVec.ofNat 64 st + jpBv))
    (BitVec.ofNat 64 segs.length + (BitVec.ofNat 64 st + jnBv)) 1#64 lBv
    (BitVec.ofNat 64 (if (segs.getD (st + j) default).kind = 0 then 0 else profHeFlagArc))
    (capEnFn loops segs rev l j) h1In
    (by rw [hSpBv, hSnBv, bv64_add_eq_ofNat_pp, bv64_add_eq_ofNat_pp,
          ← bv64_ofNat_toNat_eq_pp lBv, hlBv]
        unfold capEnFn; rw [hLpD]; dsimp only; unfold profRevEndCapHe; rfl)
    (by rw [hLen, bv64_ptr_shift_pp]; exact hPull)
  refine ⟨b0, b1, b2, b3, b4, b5, b6, b7, sep2_put2 (by
    unfold capEhJ; rw [list_range_succ_map_pp, ← List.append_assoc,
      show st + (j + 1) = (st + j) + 1 by omega]
    rw [hLen, bv64_ptr_shift_pp, show segs.length - (st + j) - 1 = segs.length - ((st + j) + 1)
      by omega, Nat.add_assoc] at hmB; exact hmB)⟩
private theorem capSeg_tw1_pos_bv {loops : List ProfLoopModel} {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel} {lp : ProfLoopModel} {l j : Nat} {curS : ProfSegModel}
    (hLpD : loops.getD l default = lp) (hCurD : segs.getD (lp.segStart + j) default = curS)
    (hf0 : rev.full360 = 0) (hSecPos : 1 ≤ profRevNumSectors rev ∧ profRevNumSectors rev ≤ 4)
    (hPos : 0 < profRevSegHeCnt curS) :
    BitVec.ofNat 64 (2 * segs.length + profRevHePrefix (profRevNumSectors rev) segs
      (lp.segStart + j)) + (BitVec.ofNat 64 (profRevNumSectors rev) - (1 : BitVec 64)) *
      BitVec.ofNat 64 (profRevSegHeCnt curS) + BitVec.ofNat 64 (if curS.x0 = 0 then 0 else 1) =
    BitVec.ofNat 64 (capEnFn loops segs rev l j).twin := by
  unfold capEnFn; rw [hLpD]; dsimp only; unfold profRevEndCapHe; dsimp only
  simp only [hCurD, show profRevSegHeCnt curS ≠ 0 by omega, ite_false, profRevSegHeBase, hf0,
    (by decide : (0 : Nat) ≠ 1)]
  change _ + (BitVec.ofNat 64 (profRevNumSectors rev) - BitVec.ofNat 64 1) * _ + _ = _
  rw [bv64_sub_ofNat_pp hSecPos.1 (by omega), bv64_mul_eq_ofNat_pp, bv64_add_eq_ofNat_pp,
    bv64_add_eq_ofNat_pp]
private theorem capSeg_tw0_pos_bv {loops : List ProfLoopModel} {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel} {lp : ProfLoopModel} {l j : Nat} {curS : ProfSegModel}
    (hLpD : loops.getD l default = lp) (hCurD : segs.getD (lp.segStart + j) default = curS)
    (hf0 : rev.full360 = 0) (hPos : 0 < profRevSegHeCnt curS) :
    BitVec.ofNat 64 (2 * segs.length + profRevHePrefix (profRevNumSectors rev) segs
      (lp.segStart + j)) + (BitVec.ofNat 64 (profRevSegHeCnt curS) - (1 : BitVec 64)) =
    BitVec.ofNat 64 (capStFn loops segs rev l j).twin := by
  unfold capStFn; rw [hLpD]; dsimp only; unfold profRevStartCapHe; dsimp only
  simp only [hCurD, show profRevSegHeCnt curS ≠ 0 by omega, ite_false, profRevSegHeBase, hf0,
    (by decide : (0 : Nat) ≠ 1)]
  change _ + (BitVec.ofNat 64 (profRevSegHeCnt curS) - BitVec.ofNat 64 1) = _
  rw [bv64_sub_ofNat_pp hPos (by unfold profRevSegHeCnt; split <;> (try split) <;> omega),
    bv64_add_eq_ofNat_pp]
private theorem capSeg_ve1_bv {loops : List ProfLoopModel} {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel} {lp : ProfLoopModel} {l j : Nat} {curS : ProfSegModel}
    (hLpD : loops.getD l default = lp) (hCurD : segs.getD (lp.segStart + j) default = curS)
    (hx0 : profProdInI64Range curS.x0) :
    (BitVec.ofInt 64 curS.x0 = 0#64 →
      BitVec.ofNat 64 (profRevVertPrefix (profRevNumStations rev) segs (lp.segStart + j)) =
      BitVec.ofNat 64 (capEnFn loops segs rev l j).v1) ∧
    (BitVec.ofInt 64 curS.x0 ≠ 0#64 →
      BitVec.ofNat 64 (profRevVertPrefix (profRevNumStations rev) segs (lp.segStart + j)) +
        BitVec.ofNat 64 (profRevNumSectors rev) =
      BitVec.ofNat 64 (capEnFn loops segs rev l j).v1) :=
  ⟨fun h0b => by unfold capEnFn; rw [hLpD]; dsimp only; unfold profRevEndCapHe; dsimp only
                 unfold profRevVertAt; simp only [hCurD, (bv64_ofInt_eq_zero_iff_pp hx0).mp h0b,
                   ite_true],
   fun hn0b => by rw [bv64_add_eq_ofNat_pp]; unfold capEnFn; rw [hLpD]; dsimp only
                  unfold profRevEndCapHe; dsimp only; unfold profRevVertAt
                  simp only [hCurD, show curS.x0 ≠ 0 from fun h => hn0b
                    ((bv64_ofInt_eq_zero_iff_pp hx0).mpr h), ite_false]⟩
private theorem capSeg_ve0_bv {loops : List ProfLoopModel} {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel} {lp : ProfLoopModel} {l j : Nat} {curS : ProfSegModel}
    (hLpD : loops.getD l default = lp)
    (hChain : curS.x1 = (segs.getD (profLoopNextIdx lp.segStart lp.segCount j) default).x0)
    (hx1 : profProdInI64Range curS.x1) :
    (BitVec.ofInt 64 curS.x1 = 0#64 →
      BitVec.ofNat 64 (profRevVertPrefix (profRevNumStations rev) segs
        (profLoopNextIdx lp.segStart lp.segCount j)) =
      BitVec.ofNat 64 (capEnFn loops segs rev l j).v0) ∧
    (BitVec.ofInt 64 curS.x1 ≠ 0#64 →
      BitVec.ofNat 64 (profRevVertPrefix (profRevNumStations rev) segs
        (profLoopNextIdx lp.segStart lp.segCount j)) + BitVec.ofNat 64 (profRevNumSectors rev) =
      BitVec.ofNat 64 (capEnFn loops segs rev l j).v0) :=
  ⟨fun h1b => by unfold capEnFn; rw [hLpD]; dsimp only; unfold profRevEndCapHe; dsimp only
                 unfold profRevVertAt
                 simp only [hChain.symm.trans ((bv64_ofInt_eq_zero_iff_pp hx1).mp h1b), ite_true],
   fun hn1b => by rw [bv64_add_eq_ofNat_pp]; unfold capEnFn; rw [hLpD]; dsimp only
                  unfold profRevEndCapHe; dsimp only; unfold profRevVertAt
                  simp only [show (segs.getD (profLoopNextIdx lp.segStart lp.segCount j) default).x0
                    ≠ 0 from fun h => hn1b ((bv64_ofInt_eq_zero_iff_pp hx1).mpr (hChain.trans h)),
                    ite_false]⟩
private theorem capSeg_tw0_zero_bv {loops : List ProfLoopModel} {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel} {lp : ProfLoopModel} {l j : Nat} {curS : ProfSegModel}
    (hLpD : loops.getD l default = lp) (hCurD : segs.getD (lp.segStart + j) default = curS)
    (hZ : profRevSegHeCnt curS = 0) :
    BitVec.ofNat 64 segs.length + BitVec.ofNat 64 (lp.segStart + j) =
    BitVec.ofNat 64 (capStFn loops segs rev l j).twin := by
  rw [bv64_add_eq_ofNat_pp]; unfold capStFn; rw [hLpD]; dsimp only
  unfold profRevStartCapHe; dsimp only; simp only [hCurD, hZ, ite_true]
public theorem brep_prof_revolve_emit_caps_wp (Γ : Env)
    (hCapSurfs : Γ.Has "brep_prof_revolve_emit_cap_surfs" brepProfRevolveEmitCapSurfsSpec) :
    ∀ xs m Q X, brepProfRevolveEmitCapsSpec xs m Q X →
      Func.wp Γ brep_prof_revolve_emit_caps.body xs m Q X := by
  dsimp [brep_prof_revolve_emit_caps]
  rintro ⟨inpPtr, revPtr, bufsPtr, ⟨⟩⟩ m Q X
    ⟨loops, segs, rev, vertsPtr, surfsPtr, facesPtr, hesPtr, vCap, sCap, fCap, hCap, R,
     hInpWf, hRevWf, hm0, hRro, hQ⟩
  obtain ⟨mW, mR, hu0, hdj0, hW0, hRm⟩ := sep_iff.mp hm0
  have hmEq0 : ((ProfSurfSlots surfsPtr (if rev.full360 = 1 then 0 else 2) ⋆
      ProfFaceSlots facesPtr (if rev.full360 = 1 then 0 else 2) ⋆
      ProfHeSlots hesPtr (if rev.full360 = 1 then 0 else 2 * segs.length)) ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mW, mR, hu0, hdj0, hW0, rfl⟩
  obtain ⟨hInpR, hRevR, hBufsR⟩ := hRro mR hRm
  rcases hInpR with ⟨loopsPtr, segsPtr, lLpP, lNLp, lSgP, lNSg, hLArrR, hSArrR⟩
  have hL64 : loops.length < 2 ^ 64 := by have := hLArrR.1; omega
  have hS64 : segs.length < 2 ^ 64 := by have := hSArrR.1; omega
  have ⟨hf64, _, _, _, _, _, _, _, lfR, _, _, _, _, _, _, _⟩ := hRevR
  have ⟨_, _, _, _, _, _, _, _, _, _, lhpR, _⟩ := hBufsR
  have lf := loadVal_sep_right_pp hmEq0 lfR; have hfN := bv64_ofNat_toNat_pp hf64
  unfold Func.wp brep_prof_revolve_emit_caps_body
  sym =>
    fsteps_nogrp; ftactic => apply wp_load64_pp lf
    fsteps_nogrp
    · ftactic =>
        have hf1 : rev.full360 = 1 := by
          have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 rev.full360 = 1#64)
          rwa [hfN] at h
        simp only [hf1, ite_true, profRevCapHes, ProfSurfArrayAt, ProfFaceArrayAt, ProfHeArrayAt,
          ProfSurfSlots, ProfFaceSlots, ProfHeSlots, sep_emp, emp_sep] at hm0 ⊢
        exact hm0
    ftactic =>
      have hf0 : rev.full360 = 0 := by
        have hne : rev.full360 ≠ 1 := fun h =>
          (by assumption : BitVec.ofNat 64 rev.full360 ≠ 1#64) (by simp [h])
        have := hRevWf.1; omega
      rcases hInpWf with ⟨_, hL1, hLMax, hS2, hSMax, hPart, hLpAll⟩
      have hLpAllO : OpaqueProp (∀ l (hl : l < loops.length),
        let lp := loops[l]'hl
        (l = 0 → lp.isHole = 0) ∧ (0 < l → lp.isHole = 1) ∧ ProfLoopWf 1 segs lp) := ⟨hLpAll⟩
      clear hLpAll
      have hSecPos : 1 ≤ profRevNumSectors rev ∧ profRevNumSectors rev ≤ 4 := by
        unfold profRevNumSectors; have := hRevWf.2 hf0; simp [hf0]; split <;> omega
      have hStDef : profRevNumStations rev = profRevNumSectors rev + 1 := by
        unfold profRevNumStations; simp [hf0]
      unfold profMaxSegs at hSMax hLMax
      have lLp := loadVal_sep_right_pp hmEq0 lLpP; have lNL := loadVal_sep_right_pp hmEq0 lNLp
      have lSg := loadVal_sep_right_pp hmEq0 lSgP; have lNS := loadVal_sep_right_pp hmEq0 lNSg
      have lhp := loadVal_sep_right_pp hmEq0 lhpR
      have hNLN := bv64_ofNat_toNat_pp hL64; have hNSN := bv64_ofNat_toNat_pp hS64
      have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
      have hStBv : BitVec.ofNat 64 (profRevNumSectors rev) + (1 : BitVec 64) =
          BitVec.ofNat 64 (profRevNumStations rev) := by rw [hStDef]; exact bv64_add_eq_ofNat_pp _ 1
      have hmCall : (ProfSurfSlots surfsPtr 2 ⋆ ProfFaceSlots facesPtr 2 ⋆
          Hold (ProfHeSlots hesPtr segs.length ⋆
            ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * segs.length)) segs.length ⋆ Eq mR)) m := by
        simp [hf0] at hmEq0
        rw [show 2 * segs.length = segs.length + segs.length by omega, profHeSlots_split] at hmEq0
        unfold Hold; exact Eq.mp (congrFun (by sep_perm!) m) hmEq0
      fstep_loads5 lLp lNL lSg lNS lhp =>
      apply wp_call_of_spec; apply hCapSurfs
      dsimp only [vals, Arg.val, brepProfRevolveEmitCapSurfsSpec]
      refine ⟨rev, vertsPtr, surfsPtr, facesPtr, hesPtr, vCap, sCap, fCap, hCap, _,
        hRevWf, hf0, hmCall, fun mH hH => by
          unfold Hold at hH; have hE : (_ ⋆ Eq mR) mH := Eq.mp (congrFun (by sep_perm!) mH) hH
          exact ⟨profRevolveParamsRo_lift_eq hE hRevR, profOutBufsRo_lift_eq hE hBufsR⟩,
        fun m1 hm1 => ?_⟩
      rw [hNLN, hNSN] at hm1
      have hmL0 : (Sep2 (capShL hesPtr loops segs rev 0) (capEhL hesPtr loops segs rev 0) ⋆
          capFixed surfsPtr facesPtr rev loops.length segs.length mR) m1 := by
        unfold capShL capEhL capFixed Sep2; unfold Hold at hm1 ⊢
        simp only [List.range_zero, List.flatMap_nil, List.take_zero, List.map_nil, List.sum_nil,
          Nat.mul_zero, Nat.add_zero, Nat.sub_zero, BitVec.add_zero, ProfHeArrayAt, emp_sep]
        exact Eq.mp (congrFun (by sep_perm!) m1) hm1
      clear hm0 hmEq0 hmCall hm1 lLp lNL lSg lNS lhp lf hRevR hBufsR lLpP lNLp lSgP lNSg lfR lhpR
      sym =>
        fsteps_nogrp; ftactic =>
        floop_inv
          (inv := fun (vcBv, hcBv, lBv, ()) ml => lBv.toNat ≤ loops.length ∧
            vcBv = BitVec.ofNat 64 (profRevVertPrefix (profRevNumStations rev) segs
              ((loops.take lBv.toNat).map ProfLoopModel.segCount).sum) ∧
            hcBv = BitVec.ofNat 64 (2 * segs.length + profRevHePrefix (profRevNumSectors rev) segs
              ((loops.take lBv.toNat).map ProfLoopModel.segCount).sum) ∧
            (Sep2 (capShL hesPtr loops segs rev lBv.toNat)
              (capEhL hesPtr loops segs rev lBv.toNat) ⋆
              capFixed surfsPtr facesPtr rev loops.length segs.length mR) ml)
          (μ := fun (_, _, lBv, ()) => loops.length - lBv.toNat)
        · fjump; refine ⟨by omega, by rw [h0N]; rfl, ?_, by rw [h0N]; exact hmL0⟩
          rw [h0N]; change BitVec.ofNat 64 2 * BitVec.ofNat 64 segs.length = _
          rw [bv64_mul_eq_ofNat_pp]; rfl
        · rename_i ml ih hlLe hvcEq hhcEq hInvM
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hlLt : lBv.toNat < loops.length := by omega
                let lp := loops[lBv.toNat]'hlLt
                have hLpD : loops.getD lBv.toNat default = lp := list_getD_eq_pp loops _ hlLt
                have hLpWf := (hLpAllO.val lBv.toNat hlLt).2.2
                have hPG := profLoopsPartition_getElem loops 0 segs.length hPart lBv.toNat hlLt
                have hCurEq : ((loops.take lBv.toNat).map ProfLoopModel.segCount).sum =
                    lp.segStart := by dsimp only [lp]; omega
                have hCurNext : ((loops.take (lBv.toNat + 1)).map ProfLoopModel.segCount).sum =
                    lp.segStart + lp.segCount := by
                  rw [List.take_succ_eq_append_getElem hlLt, List.map_append, List.sum_append]
                  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
                  exact congrArg (· + lp.segCount) hCurEq
                have hStCnt : lp.segStart + lp.segCount ≤ segs.length := hPG.2.1
                rcases loopRoArr_at_bv_pp (profLoopRoArr_lift_eq (capFixed_lift_eq hInvM) hLArrR)
                  lBv hlLt with ⟨hst64, hcnt64, _, _, lst, lcnt, _, _⟩
                have hstN := bv64_ofNat_toNat_pp hst64; have hcntN := bv64_ofNat_toNat_pp hcnt64
                fstep_loads2 lst lcnt =>
                floop_inv
                  (inv := fun (vcJ, hcJ, jBv, ()) ml2 => jBv.toNat ≤ lp.segCount ∧
                    vcJ = BitVec.ofNat 64 (profRevVertPrefix (profRevNumStations rev) segs
                      (lp.segStart + jBv.toNat)) ∧
                    hcJ = BitVec.ofNat 64 (2 * segs.length + profRevHePrefix (profRevNumSectors rev)
                      segs (lp.segStart + jBv.toNat)) ∧
                    (Sep2 (capShJ hesPtr loops segs rev lBv.toNat lp.segStart jBv.toNat)
                      (capEhJ hesPtr loops segs rev lBv.toNat lp.segStart jBv.toNat) ⋆
                      capFixed surfsPtr facesPtr rev loops.length segs.length mR) ml2)
                  (μ := fun (_, _, jBv, ()) => lp.segCount - jBv.toNat)
                · fjump; refine ⟨by omega, by rw [h0N, Nat.add_zero, ← hCurEq]; exact hvcEq,
                    by rw [h0N, Nat.add_zero, ← hCurEq]; exact hhcEq, ?_⟩
                  unfold capShJ capEhJ; rw [h0N]
                  simp only [List.range_zero, List.map_nil, List.append_nil, Nat.add_zero]
                  unfold capShL capEhL at hInvM; rw [hCurEq] at hInvM; exact hInvM
                · rename_i ml2 ih2 hjLe hvcJ hhcJ hInvJ
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hjLt : jBv.toNat < lp.segCount := by
                          have := Nat.mod_eq_of_lt hcnt64; dsimp only [lp] at *; omega
                        have hj1N := bv64_add1_toNat_pp (x := jBv) (by omega)
                        have hSAddN : (BitVec.ofNat 64 lp.segStart + jBv).toNat =
                            lp.segStart + jBv.toNat := by
                          rw [bv64_add_toNat_pp (by rw [hstN]; omega), hstN]
                        have hSLt : lp.segStart + jBv.toNat < segs.length := by omega
                        let curS := segs[lp.segStart + jBv.toNat]'hSLt
                        have hCurD : segs.getD (lp.segStart + jBv.toNat) default = curS :=
                          list_getD_eq_pp segs _ hSLt
                        have hCurChain := hLpWf.2.2.2.2.2.2.1 jBv.toNat hjLt
                        have hCurRo : ProfSegRoAt
                            (segsPtr + (BitVec.ofNat 64 lp.segStart + jBv) * (64 : BitVec 64))
                            curS ml2 := by
                          have h := segRoArr_at_bv_pp
                            (profSegRoArr_lift_eq (capFixed_lift_eq hInvJ) hSArrR)
                            (BitVec.ofNat 64 lp.segStart + jBv) (by rw [hSAddN]; exact hSLt)
                          simpa only [curS, hSAddN] using h
                        rcases hCurRo with
                          ⟨hk64, hx0r, _, hx1r, _, _, _, _, lk, lx0, _, lx1, _, _, _, _⟩
                        have hkN := bv64_ofNat_toNat_pp hk64
                        apply wp_join_group (ts := [i64]) (P := fun (jpBv, ()) m3 => ml2 = m3 ∧
                          jpBv.toNat = if jBv.toNat = 0 then lp.segCount - 1 else jBv.toNat - 1)
                        rotate_left
                        · intro Jp hJp; fwp_dsimp; constructor
                          · intro hc; exact hJp _ _ ⟨rfl, (profLoop_jp_cases hcntN hjLt).1
                              (of_decide_eq_true hc)⟩
                          · intro hc; exact hJp _ _ ⟨rfl, (profLoop_jp_cases hcntN hjLt).2
                              (of_decide_eq_false hc)⟩
                        rintro _Jp ⟨jpBv, ⟨⟩⟩ m3 ⟨rfl, hJpN⟩
                        apply wp_join_group (ts := [i64]) (P := fun (jnBv, ()) m4 => ml2 = m4 ∧
                          jnBv.toNat = if jBv.toNat + 1 = lp.segCount then 0 else jBv.toNat + 1)
                        rotate_left
                        · intro Jn hJn; fwp_dsimp; constructor
                          · intro hc; exact hJn _ _ ⟨rfl, (profLoop_jn_cases hj1N hcntN).1
                              (of_decide_eq_true hc)⟩
                          · intro hc; exact hJn _ _ ⟨rfl, (profLoop_jn_cases hj1N hcntN).2
                              (of_decide_eq_false hc)⟩
                        rintro _Jn ⟨jnBv, ⟨⟩⟩ m4 ⟨rfl, hJnN⟩
                        have hSBv : BitVec.ofNat 64 lp.segStart + jBv =
                            BitVec.ofNat 64 (lp.segStart + jBv.toNat) :=
                          BitVec.eq_of_toNat_eq (by rw [hSAddN, bv64_ofNat_toNat_pp (by omega)])
                        have hSpBv : BitVec.ofNat 64 lp.segStart + jpBv =
                            BitVec.ofNat 64 (profLoopPrevIdx lp.segStart lp.segCount jBv.toNat) :=
                          BitVec.eq_of_toNat_eq (by
                            rw [bv64_add_toNat_pp (by rw [hstN]; split at hJpN <;> omega), hstN,
                              hJpN, bv64_ofNat_toNat_pp
                                (by unfold profLoopPrevIdx; split <;> omega)]; rfl)
                        have hSnBv : BitVec.ofNat 64 lp.segStart + jnBv =
                            BitVec.ofNat 64 (profLoopNextIdx lp.segStart lp.segCount jBv.toNat) :=
                          BitVec.eq_of_toNat_eq (by
                            rw [bv64_add_toNat_pp (by rw [hstN]; split at hJnN <;> omega), hstN,
                              hJnN, bv64_ofNat_toNat_pp
                                (by unfold profLoopNextIdx; split <;> omega)]; rfl)
                        fstep_loads2 lx0 lx1 =>
                        apply wp_join_group (ts := [i64]) (P := fun (iaBv, ()) m5 => ml2 = m5 ∧
                          iaBv = BitVec.ofNat 64 (if curS.kind = 0 then 0 else profHeFlagArc))
                        rotate_left
                        · intro Ja hJa; fwp_dsimp; refine ⟨_, lk, ?_, ?_⟩
                          · intro hc; exact hJa _ _ ⟨rfl, (profLoop_kind_arc hkN).1
                              (of_decide_eq_true hc)⟩
                          · intro hc; exact hJa _ _ ⟨rfl, (profLoop_kind_arc hkN).2
                              (Classical.byContradiction fun h => of_decide_eq_false hc h)⟩
                        rintro _Ja ⟨iaBv, ⟨⟩⟩ m5 ⟨rfl, rfl⟩
                        apply wp_join_group (ts := [i64]) (P := fun (vsBv, ()) m5 => ml2 = m5 ∧
                          vsBv = BitVec.ofNat 64 (profRevVertStride (profRevNumStations rev) curS))
                        rotate_left
                        · intro Jvs hJvs; fwp_dsimp; constructor
                          · intro hc; have h0 := (bv64_ofInt_eq_zero_iff_pp hx0r).mp
                              (of_decide_eq_true hc)
                            exact hJvs _ _ ⟨rfl, by unfold profRevVertStride; simp [h0]⟩
                          · intro hc; have hn0 : curS.x0 ≠ 0 := fun h =>
                              of_decide_eq_false hc ((bv64_ofInt_eq_zero_iff_pp hx0r).mpr h)
                            exact hJvs _ _ ⟨rfl, by rw [hStBv]; unfold profRevVertStride
                                                    simp only [hn0, ite_false]⟩
                        rintro _Jvs ⟨vsBv, ⟨⟩⟩ m5 ⟨rfl, rfl⟩
                        apply wp_join_group (ts := [i64]) (P := fun (vnBv, ()) m5 => ml2 = m5 ∧
                          vnBv = BitVec.ofNat 64 (profRevVertPrefix (profRevNumStations rev) segs
                            (profLoopNextIdx lp.segStart lp.segCount jBv.toNat)))
                        rotate_left
                        · intro Jvn hJvn; fwp_dsimp; constructor
                          · intro hc; have heq : jBv.toNat + 1 = lp.segCount := by
                              have h := congrArg BitVec.toNat (of_decide_eq_true hc)
                              rwa [hj1N, hcntN] at h
                            exact hJvn _ _ ⟨rfl, by rw [hvcEq, hCurEq]; unfold profLoopNextIdx
                                                    simp only [heq, ite_true, Nat.add_zero]⟩
                          · intro hc; have hne : jBv.toNat + 1 ≠ lp.segCount := fun h =>
                              of_decide_eq_false hc (BitVec.eq_of_toNat_eq (by rw [hj1N, hcntN, h]))
                            exact hJvn _ _ ⟨rfl, by
                              rw [hvcJ, bv64_add_eq_ofNat_pp]
                              unfold profLoopNextIdx; simp only [hne, ite_false]
                              rw [show lp.segStart + (jBv.toNat + 1) =
                                (lp.segStart + jBv.toNat) + 1 by omega]
                              simp only [profRevVertPrefix, hCurD]⟩
                        rintro _Jvn ⟨vnBv, ⟨⟩⟩ m5 ⟨rfl, rfl⟩
                        apply wp_join_group (ts := [i64]) (P := fun (hc1Bv, ()) m5 => ml2 = m5 ∧
                          hc1Bv = BitVec.ofNat 64 (profRevSegHeCnt curS))
                        rotate_left
                        · intro Jhc hJhc; fwp_dsimp; constructor
                          · intro hc0; exact hJhc _ _ ⟨rfl, profRevSegHeCnt_bv_0 hx0r hx1r
                              (of_decide_eq_true hc0)⟩
                          · intro hc0 Js1 hJs1; constructor
                            · intro hc1; apply hJs1.1; exact hJhc _ _ ⟨rfl, profRevSegHeCnt_bv_3l
                                hx0r hx1r (of_decide_eq_false hc0) (of_decide_eq_true hc1)⟩
                            · intro hc1 Js2 hJs2; constructor
                              · intro hc2; apply hJs2.1; apply hJs1.1
                                exact hJhc _ _ ⟨rfl, profRevSegHeCnt_bv_3r hx0r hx1r
                                  (of_decide_eq_false hc0) (of_decide_eq_true hc2)⟩
                              · intro hc2; apply hJs2.1; apply hJs1.1
                                exact hJhc _ _ ⟨rfl, profRevSegHeCnt_bv_4 hx0r hx1r
                                  (of_decide_eq_false hc1) (of_decide_eq_false hc2)⟩
                        rintro _Jhc ⟨hc1Bv, ⟨⟩⟩ m5 ⟨rfl, rfl⟩
                        have ⟨h0In, h1In⟩ := profRevCap_hes_inRange hSMax hRevWf hf0 hStCnt hjLt
                          lBv.isLt
                        have hLpDEq : loops.getD lBv.toNat default = ⟨lp.segStart, lp.segCount,
                            (loops.getD lBv.toNat default).isHole,
                            (loops.getD lBv.toNat default).loopId⟩ := by rw [hLpD]
                        apply wp_join_group (ts := [i64]) (P := fun (tw0Bv, ()) m5 => ml2 = m5 ∧
                          tw0Bv = BitVec.ofNat 64 (capStFn loops segs rev lBv.toNat jBv.toNat).twin)
                        rotate_left
                        · intro Jtw0 hJtw0; fwp_dsimp; constructor
                          · intro hc; apply hJtw0; exact ⟨rfl, (by
                              rw [hhcJ]; exact capSeg_tw0_pos_bv hLpD hCurD hf0
                                ((capSeg_tw0_hc_dec curS).1 hc))⟩
                          · intro hc; apply hJtw0; exact ⟨rfl, (by
                              rw [hSBv]; exact capSeg_tw0_zero_bv hLpD hCurD
                                ((capSeg_tw0_hc_dec curS).2 hc))⟩
                        rintro _Jtw0 ⟨tw0Bv, ⟨⟩⟩ m5 ⟨rfl, rfl⟩
                        obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, hmSh⟩ := capSeg_step_start hlLe
                          hLpDEq hCurEq hSLt hSAddN hSpBv hSnBv rfl
                          (by unfold capStFn; rw [hLpD]; exact h0In) hInvJ
                        rw [← hvcJ] at a1 a2 a3 a4 a5 a6 a7 hmSh; rw [hCurD] at hmSh
                        fstep_store8 a0 a1 a2 a3 a4 a5 a6 a7 =>
                        refine wp_let_mem hmSh fun m6 hmSh => ?_
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_join_group (ts := [i64]) (P := fun (ve0Bv, ()) m7 => m6 = m7 ∧
                          ve0Bv = BitVec.ofNat 64 (capEnFn loops segs rev lBv.toNat jBv.toNat).v0)
                        rotate_left
                        · intro Jve0 hJve0; fwp_dsimp
                          have hC := hCurChain.2.1; rw [hCurD] at hC; constructor
                          · intro hc; exact hJve0 _ _ ⟨rfl, (capSeg_ve0_bv hLpD hC hx1r).1
                              (of_decide_eq_true hc)⟩
                          · intro hc; exact hJve0 _ _ ⟨rfl, (capSeg_ve0_bv hLpD hC hx1r).2
                              (of_decide_eq_false hc)⟩
                        rintro _Jve0 ⟨ve0Bv, ⟨⟩⟩ m7 ⟨rfl, rfl⟩
                        apply wp_join_group (ts := [i64]) (P := fun (ve1Bv, ()) m7 => m6 = m7 ∧
                          ve1Bv = BitVec.ofNat 64 (capEnFn loops segs rev lBv.toNat jBv.toNat).v1)
                        rotate_left
                        · intro Jve1 hJve1; fwp_dsimp; constructor
                          · intro hc; apply hJve1; exact ⟨rfl, (by
                              rw [hvcJ]; exact (capSeg_ve1_bv hLpD hCurD hx0r).1
                                (of_decide_eq_true hc))⟩
                          · intro hc; apply hJve1; exact ⟨rfl, (by
                              rw [hvcJ]; exact (capSeg_ve1_bv hLpD hCurD hx0r).2
                                (of_decide_eq_false hc))⟩
                        rintro _Jve1 ⟨ve1Bv, ⟨⟩⟩ m7 ⟨rfl, rfl⟩
                        apply wp_join_group (ts := [i64]) (P := fun (tw1Bv, ()) m7 => m6 = m7 ∧
                          tw1Bv = BitVec.ofNat 64 (capEnFn loops segs rev lBv.toNat jBv.toNat).twin)
                        rotate_left
                        · intro Jtw1 hJtw1; clear hInvM hInvJ hmSh h0In h1In hLpAllO hmL0
                          fwp_dsimp; constructor
                          · intro hc; have hPos := (capSeg_tw0_hc_dec curS).1 hc
                            intro Jrf hJrf; constructor
                            · intro hc0; apply hJrf.1; apply hJtw1; dsimp only [vals, Arg.val,
                                Prod.fst, lift2]
                              have h0 := (bv64_ofInt_eq_zero_iff_pp hx0r).mp (of_decide_eq_true hc0)
                              have hC := capSeg_tw1_pos_bv hLpD hCurD hf0 hSecPos hPos
                              simp only [h0, ite_true] at hC; exact ⟨rfl, by rw [hhcJ]; exact hC⟩
                            · intro hc0; apply hJrf.1; apply hJtw1; dsimp only [vals, Arg.val,
                                Prod.fst, lift2]
                              have hn0 : curS.x0 ≠ 0 := fun h =>
                                of_decide_eq_false hc0 ((bv64_ofInt_eq_zero_iff_pp hx0r).mpr h)
                              have hC := capSeg_tw1_pos_bv hLpD hCurD hf0 hSecPos hPos
                              simp only [hn0, ite_false] at hC; exact ⟨rfl, by rw [hhcJ]; exact hC⟩
                          · intro hc; apply hJtw1; have hZ := (capSeg_tw0_hc_dec curS).2 hc
                            refine ⟨rfl, ?_⟩; rw [hSBv]; unfold capEnFn; rw [hLpD]; dsimp only
                            unfold profRevEndCapHe; dsimp only; simp only [hCurD, hZ, ite_true]
                        rintro _Jtw1 ⟨tw1Bv, ⟨⟩⟩ m7 ⟨rfl, rfl⟩
                        have hMSAddN : (BitVec.ofNat 64 segs.length +
                            (BitVec.ofNat 64 lp.segStart + jBv)).toNat =
                            segs.length + (lp.segStart + jBv.toNat) := by
                          rw [bv64_add_toNat_pp (by rw [hNSN, hSAddN]; omega), hNSN, hSAddN]
                        obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hmEh⟩ := capSeg_step_end hlLe hLpDEq
                          hCurEq hSLt hMSAddN hSpBv hSnBv rfl
                          (by unfold capEnFn; rw [hLpD]; exact h1In) hmSh
                        rw [hCurD] at hmEh
                        fstep_store8 b0 b1 b2 b3 b4 b5 b6 b7 =>
                        refine wp_let_mem hmEh fun m8 hmEh => ?_
                        have hvcN : vcJ + BitVec.ofNat 64 (profRevVertStride (profRevNumStations
                            rev) curS) = BitVec.ofNat 64 (profRevVertPrefix (profRevNumStations rev)
                            segs (lp.segStart + (jBv.toNat + 1))) := by
                          rw [hvcJ, bv64_add_eq_ofNat_pp,
                            show lp.segStart + (jBv.toNat + 1) = (lp.segStart + jBv.toNat) + 1 by
                              omega]
                          simp only [profRevVertPrefix, hCurD]
                        have hhcN : hcJ + BitVec.ofNat 64 (profRevNumSectors rev) *
                            BitVec.ofNat 64 (profRevSegHeCnt curS) = BitVec.ofNat 64 (2 *
                            segs.length + profRevHePrefix (profRevNumSectors rev) segs
                            (lp.segStart + (jBv.toNat + 1))) := by
                          rw [hhcJ, bv64_mul_eq_ofNat_pp, bv64_add_eq_ofNat_pp,
                            show lp.segStart + (jBv.toNat + 1) = (lp.segStart + jBv.toNat) + 1 by
                              omega]
                          simp only [profRevHePrefix, hCurD, Nat.add_assoc]
                        sym =>
                          fsteps_nogrp
                          · ftactic => omega
                          · ftactic => rw [hj1N]; exact ⟨by omega, hvcN, hhcN, hmEh⟩
                    · ftactic =>
                        have hl1N := bv64_add1_toNat_pp (x := lBv) (by omega)
                        rw [hl1N]; omega
                    · ftactic =>
                        have hjEnd : jBv.toNat = lp.segCount := by
                          have := Nat.mod_eq_of_lt hcnt64; dsimp only [lp] at *; omega
                        have hl1N := bv64_add1_toNat_pp (x := lBv) (by omega)
                        rw [hjEnd, ← hCurNext] at hvcJ hhcJ; rw [hjEnd] at hInvJ
                        have hInvNext : (Sep2 (capShL hesPtr loops segs rev (lBv.toNat + 1))
                            (capEhL hesPtr loops segs rev (lBv.toNat + 1)) ⋆
                            capFixed surfsPtr facesPtr rev loops.length segs.length mR) ml2 := by
                          unfold capShL capEhL; rw [hCurNext]
                          rw [list_range_succ_flatMap_pp, list_range_succ_flatMap_pp, hLpD]
                          exact hInvJ
                        rw [hl1N]; exact ⟨by omega, hvcJ, hhcJ, hInvNext⟩
            · ftactic =>
                have hlEnd : lBv.toNat = loops.length := by
                  have := Nat.mod_eq_of_lt hL64; omega
                have hCurEnd : ((loops.take loops.length).map ProfLoopModel.segCount).sum =
                    segs.length := by
                  rw [List.take_length]
                  have := (profLoopsPartition_sum loops 0 segs.length hPart).2; omega
                have hEndLenS := profRevCap_len_pp loops loops.length (Nat.le_refl _)
                  (capStFn loops segs rev)
                rw [hlEnd] at hInvM; unfold capShL capEhL capFixed Sep2 Hold at hInvM
                rw [hCurEnd] at hInvM; simp only [Nat.sub_self, ProfHeSlots, sep_emp] at hInvM
                unfold capStFn at hEndLenS; unfold capStFn capEnFn at hInvM
                simp only [hf0, (by decide : (0 : Nat) ≠ 1), ite_false, profRevCapHes]
                rw [profHeArrayAt_append, hEndLenS, hCurEnd]
                exact sep_eq_to_pred_pp hRm (Eq.mp (congrFun (by sep_perm!) ml) hInvM)
/-! ## 3. `emit_band_seg` (`12e`) & `emit_bands` (`12`) -/
private def bandSfL (p : BitVec 64) (ls : List ProfLoopModel) (ss : List ProfSegModel)
    (r : ProfRevolveParamsModel) (l : Nat) : Mem 64 → Prop :=
  let cc := if r.full360 = 1 then 0 else 2; let c := ((ls.take l).map ProfLoopModel.segCount).sum
  let a := profRevActivePrefix ss c; let nA := profRevActivePrefix ss ss.length
  ProfSurfArrayAt (p + BitVec.ofNat 64 (64 * cc)) ((ss.take c).flatMap bandSurfFn) ⋆
  ProfSurfSlots (p + BitVec.ofNat 64 (64 * (cc + a))) (nA - a)
private def bandFaL (p : BitVec 64) (ls : List ProfLoopModel) (ss : List ProfSegModel)
    (r : ProfRevolveParamsModel) (l : Nat) : Mem 64 → Prop :=
  let cc := if r.full360 = 1 then 0 else 2; let nS := profRevNumSectors r
  let c := ((ls.take l).map ProfLoopModel.segCount).sum
  let a := profRevActivePrefix ss c; let nA := profRevActivePrefix ss ss.length
  ProfFaceArrayAt (p + BitVec.ofNat 64 (32 * cc)) ((ls.take l).flatMap fun lp =>
    (List.range lp.segCount).flatMap fun j => bandSegFaces ss r lp.loopId (lp.segStart + j)) ⋆
  ProfFaceSlots (p + BitVec.ofNat 64 (32 * (cc + nS * a))) (nS * nA - nS * a)
private def bandHeL (p : BitVec 64) (ls : List ProfLoopModel) (ss : List ProfSegModel)
    (r : ProfRevolveParamsModel) (l : Nat) : Mem 64 → Prop :=
  let ch := if r.full360 = 1 then 0 else 2 * ss.length; let nS := profRevNumSectors r
  let c := ((ls.take l).map ProfLoopModel.segCount).sum
  let h := profRevHePrefix nS ss c; let tot := profRevHePrefix nS ss ss.length
  ProfHeArrayAt (p + BitVec.ofNat 64 (64 * ch)) ((ls.take l).flatMap fun lp =>
    (List.range lp.segCount).flatMap (bandSegHes ss r lp)) ⋆
  ProfHeSlots (p + BitVec.ofNat 64 (64 * (ch + h))) (tot - h)
private def bandSfJ (p : BitVec 64) (ss : List ProfSegModel) (r : ProfRevolveParamsModel)
    (st j : Nat) : Mem 64 → Prop :=
  let cc := if r.full360 = 1 then 0 else 2
  let a := profRevActivePrefix ss (st + j); let nA := profRevActivePrefix ss ss.length
  ProfSurfArrayAt (p + BitVec.ofNat 64 (64 * cc)) ((ss.take (st + j)).flatMap bandSurfFn) ⋆
  ProfSurfSlots (p + BitVec.ofNat 64 (64 * (cc + a))) (nA - a)
private def bandFaJ (p : BitVec 64) (ls : List ProfLoopModel) (ss : List ProfSegModel)
    (r : ProfRevolveParamsModel) (l : Nat) (lp : ProfLoopModel) (j : Nat) : Mem 64 → Prop :=
  let cc := if r.full360 = 1 then 0 else 2; let nS := profRevNumSectors r
  let a := profRevActivePrefix ss (lp.segStart + j); let nA := profRevActivePrefix ss ss.length
  ProfFaceArrayAt (p + BitVec.ofNat 64 (32 * cc)) (((ls.take l).flatMap fun q =>
    (List.range q.segCount).flatMap fun i => bandSegFaces ss r q.loopId (q.segStart + i)) ++
    (List.range j).flatMap fun i => bandSegFaces ss r lp.loopId (lp.segStart + i)) ⋆
  ProfFaceSlots (p + BitVec.ofNat 64 (32 * (cc + nS * a))) (nS * nA - nS * a)
private def bandHeJ (p : BitVec 64) (ls : List ProfLoopModel) (ss : List ProfSegModel)
    (r : ProfRevolveParamsModel) (l : Nat) (lp : ProfLoopModel) (j : Nat) : Mem 64 → Prop :=
  let ch := if r.full360 = 1 then 0 else 2 * ss.length; let nS := profRevNumSectors r
  let h := profRevHePrefix nS ss (lp.segStart + j); let tot := profRevHePrefix nS ss ss.length
  ProfHeArrayAt (p + BitVec.ofNat 64 (64 * ch)) (((ls.take l).flatMap fun q =>
    (List.range q.segCount).flatMap (bandSegHes ss r q)) ++
    (List.range j).flatMap (bandSegHes ss r lp)) ⋆
  ProfHeSlots (p + BitVec.ofNat 64 (64 * (ch + h))) (tot - h)
private theorem band_emit_finish {surfsPtr facesPtr hesPtr : BitVec 64}
    {loops : List ProfLoopModel} {segs : List ProfSegModel} {rev : ProfRevolveParamsModel}
    {mR ml : Mem 64} {R : Mem 64 → Prop}
    (hPart : profLoopsPartition loops 0 segs.length) (hRm : R mR)
    (hInv : (Sep3 (bandSfL surfsPtr loops segs rev loops.length)
      (bandFaL facesPtr loops segs rev loops.length)
      (bandHeL hesPtr loops segs rev loops.length) ⋆ Eq mR) ml) :
    let capCnt := if rev.full360 = 1 then 0 else 2
    let capHes := if rev.full360 = 1 then 0 else 2 * segs.length
    let bandSurfs := segs.flatMap fun s =>
      if profRevSegActive s = 0 then [] else [profRevClassifySeg s]
    (ProfSurfArrayAt (surfsPtr + BitVec.ofNat 64 (64 * capCnt)) bandSurfs ⋆
     ProfFaceArrayAt (facesPtr + BitVec.ofNat 64 (32 * capCnt))
       ((profRevFaces loops segs rev).drop capCnt) ⋆
     ProfHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * capHes)) (profRevBandHes loops segs rev) ⋆
     R) ml := by
  have hCur : ((loops.take loops.length).map ProfLoopModel.segCount).sum = segs.length := by
    rw [List.take_length]; have := (profLoopsPartition_sum loops 0 segs.length hPart).2; omega
  have hCFL : (if rev.full360 = 1 then ([] : List ProfFaceModel)
      else [⟨0, 0, loops.length, profPackOriginTag profTagCap0 0 0⟩,
            ⟨1, segs.length, loops.length, profPackOriginTag profTagCap1 0 0⟩]).length =
      (if rev.full360 = 1 then 0 else 2) := by split <;> rfl
  have hDrop : (profRevFaces loops segs rev).drop (if rev.full360 = 1 then 0 else 2) =
      loops.flatMap fun lp => (List.range lp.segCount).flatMap fun j =>
        bandSegFaces segs rev lp.loopId (lp.segStart + j) := by
    unfold profRevFaces
    rw [List.drop_append_of_le_length (by rw [hCFL]; exact Nat.le_refl _),
      List.drop_eq_nil_of_le (by rw [hCFL]; exact Nat.le_refl _), List.nil_append]; rfl
  unfold bandSfL bandFaL bandHeL Sep3 at hInv; dsimp only at hInv; rw [hCur] at hInv
  simp only [List.take_length, Nat.sub_self, ProfSurfSlots, ProfFaceSlots, ProfHeSlots, sep_emp]
    at hInv
  dsimp only; rw [hDrop]; unfold bandSurfFn bandSegHes at hInv; unfold profRevBandHes
  exact sep_eq_to_pred_pp hRm (Eq.mp (congrFun (by sep_perm!) ml) hInv)
private theorem bandSeg_call_tri {Γ : Env} {X : Sym → (cs : List Ty) → Cont cs}
    {p hb a b c d : BitVec 64} {m : Mem 64} {J R : Mem 64 → Prop}
    {v0 v1 v2 fid tw0 tw1 tw2 fl0 fl1 fl2 : Nat}
    (hT : Γ.Has "brep_prof_revolve_write_band_tri" brepProfRevolveWriteBandTriSpec)
    (hHb : hb.toNat + 3 < 2 ^ 64) (hv0 : v0 < 2 ^ 32) (hv1 : v1 < 2 ^ 32) (hv2 : v2 < 2 ^ 32)
    (hf : fid < 2 ^ 32) (ht0 : tw0 < 2 ^ 32) (ht1 : tw1 < 2 ^ 32) (ht2 : tw2 < 2 ^ 32)
    (hf0 : fl0 < 16) (hf1 : fl1 < 16) (hf2 : fl2 < 16)
    (h01 : a = BitVec.ofNat 64 (v0 * 2 ^ 32 + v1)) (h2f : b = BitVec.ofNat 64 (v2 * 2 ^ 32 + fid))
    (ht01 : c = BitVec.ofNat 64 (tw0 * 2 ^ 32 + tw1))
    (ht2f : d = BitVec.ofNat 64 (tw2 * 2 ^ 32 + fl0 * 256 + fl1 * 16 + fl2))
    (hm : (ProfHeSlots (p + hb * (64 : BitVec 64)) 3 ⋆ R) m)
    (hP : ∀ m', (ProfHeArrayAt (p + hb * (64 : BitVec 64))
      [⟨v0, v1, tw0, hb.toNat + 1, hb.toNat + 2, fid, 0, fl0⟩,
       ⟨v1, v2, tw1, hb.toNat + 2, hb.toNat, fid, 0, fl1⟩,
       ⟨v2, v0, tw2, hb.toNat, hb.toNat + 1, fid, 0, fl2⟩] ⋆ R) m' → J m') :
    ∃ P E, Γ "brep_prof_revolve_write_band_tri" [i64, i64, i64, i64, i64, i64] [i64]
      (p, hb, a, b, c, d, ()) m P E ∧ (∀ r m', P r m' → J m') ∧
      (∀ g cs xs m', E g cs xs m' → X g cs xs m') :=
  ⟨fun _ m' => J m', X, hT _ _ _ _ ⟨v0, v1, v2, fid, tw0, tw1, tw2, fl0, fl1, fl2, R, hHb, hv0,
    hv1, hv2, hf, ht0, ht1, ht2, hf0, hf1, hf2, h01, h2f, ht01, ht2f, hm, hP⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩
private theorem bandSeg_call_quad {Γ : Env} {X : Sym → (cs : List Ty) → Cont cs}
    {p hb a b c d : BitVec 64} {m : Mem 64} {J R : Mem 64 → Prop}
    {a0 b0 b1 a1 twB twR twT twL fid af : Nat}
    (hQ : Γ.Has "brep_prof_revolve_write_band_quad" brepProfRevolveWriteBandQuadSpec)
    (hHb : hb.toNat + 4 < 2 ^ 64) (ha0 : a0 < 2 ^ 32) (hb0 : b0 < 2 ^ 32) (hb1 : b1 < 2 ^ 32)
    (ha1 : a1 < 2 ^ 32) (htB : twB < 2 ^ 32) (htR : twR < 2 ^ 32) (htT : twT < 2 ^ 21)
    (htL : twL < 2 ^ 21) (hf : fid < 2 ^ 20) (haf : af < 2)
    (hab : a = BitVec.ofNat 64 (a0 * 2 ^ 32 + b0)) (hba : b = BitVec.ofNat 64 (b1 * 2 ^ 32 + a1))
    (htBR : c = BitVec.ofNat 64 (twB * 2 ^ 32 + twR))
    (htTL : d = BitVec.ofNat 64 (twT * 2 ^ 42 + twL * 2 ^ 21 + fid * 2 + af))
    (hm : (ProfHeSlots (p + hb * (64 : BitVec 64)) 4 ⋆ R) m)
    (hP : ∀ m', (ProfHeArrayAt (p + hb * (64 : BitVec 64))
      [⟨a0, b0, twB, hb.toNat + 1, hb.toNat + 3, fid, 0, profHeFlagSeam⟩,
       ⟨b0, b1, twR, hb.toNat + 2, hb.toNat, fid, 0, af⟩,
       ⟨b1, a1, twT, hb.toNat + 3, hb.toNat + 1, fid, 0, profHeFlagSeam⟩,
       ⟨a1, a0, twL, hb.toNat, hb.toNat + 2, fid, 0, af⟩] ⋆ R) m' → J m') :
    ∃ P E, Γ "brep_prof_revolve_write_band_quad" [i64, i64, i64, i64, i64, i64] [i64]
      (p, hb, a, b, c, d, ()) m P E ∧ (∀ r m', P r m' → J m') ∧
      (∀ g cs xs m', E g cs xs m' → X g cs xs m') :=
  ⟨fun _ m' => J m', X, hQ _ _ _ _ ⟨a0, b0, b1, a1, twB, twR, twT, twL, fid, af, R, hHb, ha0,
    hb0, hb1, ha1, htB, htR, htT, htL, hf, haf, hab, hba, htBR, htTL, hm, hP⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩
private def bandSegFaP (faBase : BitVec 64) (nSec : Nat) (faFn : Nat → ProfFaceModel)
    (k : Nat) : Mem 64 → Prop :=
  ProfFaceArrayAt faBase ((List.range k).map faFn) ⋆
    ProfFaceSlots (faBase + BitVec.ofNat 64 (32 * k)) (nSec - k)
private def bandSegHeP (hBase : BitVec 64) (nSec hc : Nat) (heFn : Nat → List ProfHeModel)
    (k : Nat) : Mem 64 → Prop :=
  ProfHeArrayAt hBase ((List.range k).flatMap heFn) ⋆
    ProfHeSlots (hBase + BitVec.ofNat 64 (64 * (k * hc))) ((nSec - k) * hc)
private abbrev bandSegFaHold (faBase hBase : BitVec 64) (nSec hc k : Nat)
    (faFn : Nat → ProfFaceModel) (heFn : Nat → List ProfHeModel) (mR : Mem 64) : Mem 64 → Prop :=
  Hold (ProfFaceArrayAt faBase ((List.range k).map faFn) ⋆
    ProfFaceSlots (faBase + BitVec.ofNat 64 (32 * (k + 1))) (nSec - (k + 1)) ⋆
    Hold (bandSegHeP hBase nSec hc heFn k ⋆ Eq mR))
private abbrev bandSegHeHold (faBase hBase : BitVec 64) (nSec hc k : Nat)
    (faFn : Nat → ProfFaceModel) (heFn : Nat → List ProfHeModel) (mR : Mem 64) : Mem 64 → Prop :=
  Hold (ProfHeArrayAt hBase ((List.range k).flatMap heFn) ⋆
    ProfHeSlots (hBase + BitVec.ofNat 64 (64 * ((k + 1) * hc))) ((nSec - (k + 1)) * hc) ⋆
    Hold (bandSegFaP faBase nSec faFn (k + 1) ⋆ Eq mR))
private abbrev bandSegState (faBase hesPtr : BitVec 64) (segs : List ProfSegModel)
    (rev : ProfRevolveParamsModel) (lp : ProfLoopModel) (j kF kH : Nat)
    (faFn : Nat → ProfFaceModel) (mR : Mem 64) : Mem 64 → Prop :=
  let sIdx := lp.segStart + j; let sPrev := profLoopPrevIdx lp.segStart lp.segCount j
  let sNext := profLoopNextIdx lp.segStart lp.segCount j; let nSec := profRevNumSectors rev
  let hCur := profRevSegHeBase rev segs sIdx; let hc := profRevSegHeCnt (segs.getD sIdx default)
  let heFn := fun i => profRevBandSectorHes rev segs sIdx sPrev sNext i
    (profRevBandFaceId rev segs sIdx i)
  Sep2 (bandSegFaP faBase nSec faFn kF)
    (bandSegHeP (hesPtr + BitVec.ofNat 64 (64 * hCur)) nSec hc heFn kH) ⋆ Eq mR
private theorem bandSeg_fa_pull_pp {fp hB kBv : BitVec 64} {faC nS hc : Nat}
    {faFn : Nat → ProfFaceModel} {heFn : Nat → List ProfHeModel} {mR mk : Mem 64}
    (hkLt : kBv.toNat < nS) (hFidN : (BitVec.ofNat 64 faC + kBv).toNat = faC + kBv.toNat)
    (hI : (Sep2 (bandSegFaP (fp + BitVec.ofNat 64 (32 * faC)) nS faFn kBv.toNat)
      (bandSegHeP hB nS hc heFn kBv.toNat) ⋆ Eq mR) mk) :
    (ProfFaceSlot (fp + (BitVec.ofNat 64 faC + kBv) * 32#64) ⋆
      bandSegFaHold (fp + BitVec.ofNat 64 (32 * faC)) hB nS hc kBv.toNat faFn heFn mR) mk := by
  have hP := sep2_pull1 hI; unfold bandSegFaP at hP
  rw [show nS - kBv.toNat = 1 + (nS - (kBv.toNat + 1)) by omega, profFaceSlots_split,
    bv64_ptr_shift_pp (fp + BitVec.ofNat 64 (32 * faC))] at hP
  simp only [ProfFaceSlots, sep_emp] at hP
  change (ProfFaceSlot (fp + (BitVec.ofNat 64 faC + kBv) * (32 : BitVec 64)) ⋆ _) mk
  rw [bv64_idx32_pp _ _ _ hFidN, (bv64_ptr_shift_pp fp 32 faC kBv.toNat).symm]; exact sep_pull_fa hP
private theorem bandSeg_fa_put_pp {fp hB kBv : BitVec 64} {faC sfC hC nS hc lid sIdx : Nat}
    {heFn : Nat → List ProfHeModel} {mR mkF : Mem 64} (hsf64 : sfC < 2 ^ 64)
    (hsIdx64 : sIdx * 4 + kBv.toNat < 2 ^ 64)
    (hFidN : (BitVec.ofNat 64 faC + kBv).toNat = faC + kBv.toNat)
    (hHbN : (BitVec.ofNat 64 hC + kBv * BitVec.ofNat 64 hc).toNat = hC + kBv.toNat * hc)
    (hLidN : (BitVec.ofNat 64 lid &&& (16777215 : BitVec 64)).toNat = lid % 2 ^ 24)
    (hmkF : (ProfFaceAt (fp + (BitVec.ofNat 64 faC + kBv) * (32 : BitVec 64))
        ⟨(BitVec.ofNat 64 sfC).toNat, (BitVec.ofNat 64 hC + kBv * BitVec.ofNat 64 hc).toNat, 1,
          profPackOriginTag profTagWall (BitVec.ofNat 64 lid &&& (16777215 : BitVec 64)).toNat
            (BitVec.ofNat 64 sIdx * (4 : BitVec 64) + kBv).toNat⟩ ⋆
        bandSegFaHold (fp + BitVec.ofNat 64 (32 * faC)) hB nS hc kBv.toNat
          (fun k => ⟨sfC, hC + k * hc, 1, profPackOriginTag profTagWall lid (sIdx * 4 + k)⟩)
          heFn mR) mkF) :
    (Sep2 (bandSegFaP (fp + BitVec.ofNat 64 (32 * faC)) nS
        (fun k => ⟨sfC, hC + k * hc, 1, profPackOriginTag profTagWall lid (sIdx * 4 + k)⟩)
        (kBv.toNat + 1)) (bandSegHeP hB nS hc heFn kBv.toNat) ⋆ Eq mR) mkF := by
  have hSkN : (BitVec.ofNat 64 sIdx * (4 : BitVec 64) + kBv).toNat = sIdx * 4 + kBv.toNat := by
    change BitVec.toNat (_ * BitVec.ofNat 64 4 + _) = _
    rw [bv64_mul_eq_ofNat_pp, bv64_add_bv]; exact bv64_ofNat_toNat_pp hsIdx64
  rw [bv64_idx32_pp _ _ _ hFidN, (bv64_ptr_shift_pp fp 32 faC kBv.toNat).symm,
    bv64_ofNat_toNat_pp hsf64, hHbN, hLidN, hSkN, band_originTag_mod] at hmkF
  unfold Sep2 bandSegFaP
  rw [list_range_succ_map_pp, profFaceArrayAt_append, List.length_map, List.length_range]
  simp only [ProfFaceArrayAt, sep_emp]; exact sep_put_fa hmkF
private theorem bandSeg_he_pull_pp {faB hB : BitVec 64} {nS hc k : Nat}
    {faFn : Nat → ProfFaceModel} {heFn : Nat → List ProfHeModel} {mR mkF : Mem 64} (hkLt : k < nS)
    (hF : (Sep2 (bandSegFaP faB nS faFn (k + 1)) (bandSegHeP hB nS hc heFn k) ⋆ Eq mR) mkF) :
    (ProfHeSlots (hB + BitVec.ofNat 64 (64 * (k * hc))) hc ⋆
      bandSegHeHold faB hB nS hc k faFn heFn mR) mkF := by
  have hP := sep2_pull2 hF; unfold bandSegHeP at hP
  rw [show (nS - k) * hc = hc + (nS - (k + 1)) * hc by
      rw [show nS - k = 1 + (nS - (k + 1)) by omega, Nat.add_mul, Nat.one_mul],
    profHeSlots_split, bv64_ptr_shift_pp hB,
    show k * hc + hc = (k + 1) * hc by rw [Nat.succ_mul]] at hP; exact sep_pull_fa hP
private theorem bandSeg_he_put_pp {faB hB : BitVec 64} {rev : ProfRevolveParamsModel}
    {segs : List ProfSegModel} {sIdx sP sN nS hc k : Nat} {faFn : Nat → ProfFaceModel}
    {es : List ProfHeModel} {mR m9 : Mem 64}
    (hHcEq : hc = profRevSegHeCnt (segs.getD sIdx default))
    (hes : profRevBandSectorHes rev segs sIdx sP sN k (profRevBandFaceId rev segs sIdx k) = es)
    (hm9 : (ProfHeArrayAt (hB + BitVec.ofNat 64 (64 * (k * hc))) es ⋆
      bandSegHeHold faB hB nS hc k faFn (fun i =>
        profRevBandSectorHes rev segs sIdx sP sN i (profRevBandFaceId rev segs sIdx i)) mR) m9) :
    (Sep2 (bandSegFaP faB nS faFn (k + 1)) (bandSegHeP hB nS hc (fun i =>
      profRevBandSectorHes rev segs sIdx sP sN i (profRevBandFaceId rev segs sIdx i))
      (k + 1)) ⋆ Eq mR) m9 := by
  refine sep2_put2 ?_; unfold bandSegHeP
  rw [list_range_succ_flatMap_pp, profHeArrayAt_append,
    bandSecHes_range_len rev segs sIdx sP sN k, ← hHcEq, hes]; exact sep_put_he hm9
private theorem bandSeg_he_branches_pp {Γ : Env} {X : Sym → (cs : List Ty) → Cont cs}
    {hesPtr faBase kBv : BitVec 64} {segs : List ProfSegModel} {rev : ProfRevolveParamsModel}
    {lp : ProfLoopModel} {j : Nat} {faFn : Nat → ProfFaceModel} {mR mkF : Mem 64}
    {J0 J1 J2 : Mem 64 → Prop}
    (hWriteTri : Γ.Has "brep_prof_revolve_write_band_tri" brepProfRevolveWriteBandTriSpec)
    (hWriteQuad : Γ.Has "brep_prof_revolve_write_band_quad" brepProfRevolveWriteBandQuadSpec)
    (hSMax : segs.length ≤ profMaxSegs) (hRevWf : ProfRevolveParamsWf rev)
    (hLpWf : ProfLoopWf 1 segs lp) (hStCnt : lp.segStart + lp.segCount ≤ segs.length)
    (hjLt : j < lp.segCount) (hkLt : kBv.toNat < profRevNumSectors rev)
    (hFaNext : bandSegState faBase hesPtr segs rev lp j (kBv.toNat + 1) kBv.toNat faFn mR mkF)
    (hJ0 : ∀ m9,
      bandSegState faBase hesPtr segs rev lp j (kBv.toNat + 1) (kBv.toNat + 1) faFn mR m9 → J0 m9)
    (hJ1 : ∀ m9,
      bandSegState faBase hesPtr segs rev lp j (kBv.toNat + 1) (kBv.toNat + 1) faFn mR m9 → J1 m9)
    (hJ2 : ∀ m9,
      bandSegState faBase hesPtr segs rev lp j (kBv.toNat + 1) (kBv.toNat + 1) faFn mR m9 → J2 m9) :
    let sIdx := lp.segStart + j; let sPrev := profLoopPrevIdx lp.segStart lp.segCount j
    let sNext := profLoopNextIdx lp.segStart lp.segCount j; let nSec := profRevNumSectors rev
    let nSt := profRevNumStations rev; let capCnt := if rev.full360 = 1 then 0 else 2
    let faCur := capCnt + nSec * profRevActivePrefix segs sIdx
    let hCur := profRevSegHeBase rev segs sIdx; let hc := profRevSegHeCnt (segs.getD sIdx default)
    let curS := segs.getD sIdx default; let segP := segs.getD sPrev default
    let segN := segs.getD sNext default
    let hPrev := if curS.x0 = 0 then 0 else profRevSegHeBase rev segs sPrev
    let kNext := if rev.full360 = 1 then (kBv.toNat + 1) % nSec else kBv.toNat + 1
    let af := BitVec.ofNat 64 (if curS.kind = 0 then 0 else profHeFlagArc)
    let twR := if rev.full360 = 1 then hCur + (kBv.toNat + 1) % nSec * hc + (hc - 1)
      else if kBv.toNat + 1 < nSec then hCur + (kBv.toNat + 1) * hc + (hc - 1)
      else segs.length + sIdx
    let twL := if rev.full360 = 1 then hCur + (kBv.toNat + nSec - 1) % nSec * hc +
        (if curS.x0 = 0 then 0 else 1)
      else if 0 < kBv.toNat then hCur + (kBv.toNat - 1) * hc + (if curS.x0 = 0 then 0 else 1)
      else sIdx
    let hbBv := BitVec.ofNat 64 hCur + kBv * BitVec.ofNat 64 hc
    let fidBv := BitVec.ofNat 64 faCur + kBv
    let va0 := BitVec.ofNat 64 (profRevVertAt nSt segs sIdx kBv.toNat)
    let vb0 := BitVec.ofNat 64 (profRevVertAt nSt segs sIdx kNext)
    let va1 := BitVec.ofNat 64 (profRevVertAt nSt segs sNext kBv.toNat)
    let vb1 := BitVec.ofNat 64 (profRevVertAt nSt segs sNext kNext)
    let twBBv := BitVec.ofNat 64 hPrev + kBv * BitVec.ofNat 64 (if segP.x0 = 0 then 3 else 4) +
      BitVec.ofNat 64 (if segP.x0 = 0 then 1 else 2)
    let twTBv := BitVec.ofNat 64 (profRevSegHeBase rev segs sNext) +
      kBv * BitVec.ofNat 64 (if segN.x1 = 0 then 3 else 4)
    (curS.x0 = 0 → curS.x1 ≠ 0 →
      ∃ P E, Γ "brep_prof_revolve_write_band_tri" [i64, i64, i64, i64, i64, i64] [i64]
        (hesPtr, hbBv, (va0 <<< (32 : Nat)) ||| vb1, (va1 <<< (32 : Nat)) ||| fidBv,
         (BitVec.ofNat 64 twR <<< (32 : Nat)) ||| twTBv,
         (((BitVec.ofNat 64 twL <<< (32 : Nat)) ||| ((af + (4 : BitVec 64)) <<< (8 : Nat))) |||
           ((2 : BitVec 64) <<< (4 : Nat))) ||| (af + (4 : BitVec 64)), ()) mkF P E ∧
        (∀ r m', P r m' → J0 m') ∧ (∀ g cs xs m', E g cs xs m' → X g cs xs m')) ∧
    (curS.x0 ≠ 0 → curS.x1 = 0 →
      ∃ P E, Γ "brep_prof_revolve_write_band_tri" [i64, i64, i64, i64, i64, i64] [i64]
        (hesPtr, hbBv, (va0 <<< (32 : Nat)) ||| vb0, (va1 <<< (32 : Nat)) ||| fidBv,
         (twBBv <<< (32 : Nat)) ||| BitVec.ofNat 64 twR,
         (((BitVec.ofNat 64 twL <<< (32 : Nat)) ||| ((2 : BitVec 64) <<< (8 : Nat))) |||
           ((af + (4 : BitVec 64)) <<< (4 : Nat))) ||| (af + (4 : BitVec 64)), ()) mkF P E ∧
        (∀ r m', P r m' → J1 m') ∧ (∀ g cs xs m', E g cs xs m' → X g cs xs m')) ∧
    (curS.x0 ≠ 0 → curS.x1 ≠ 0 →
      ∃ P E, Γ "brep_prof_revolve_write_band_quad" [i64, i64, i64, i64, i64, i64] [i64]
        (hesPtr, hbBv, (va0 <<< (32 : Nat)) ||| vb0, (vb1 <<< (32 : Nat)) ||| va1,
         (twBBv <<< (32 : Nat)) ||| BitVec.ofNat 64 twR,
         (((twTBv <<< (42 : Nat)) ||| (BitVec.ofNat 64 twL <<< (21 : Nat))) |||
           (fidBv <<< (1 : Nat))) ||| af, ()) mkF P E ∧
        (∀ r m', P r m' → J2 m') ∧ (∀ g cs xs m', E g cs xs m' → X g cs xs m')) := by
  dsimp only
  let sIdx := lp.segStart + j; let sPrev := profLoopPrevIdx lp.segStart lp.segCount j
  let sNext := profLoopNextIdx lp.segStart lp.segCount j; let nSec := profRevNumSectors rev
  let hCur := profRevSegHeBase rev segs sIdx; let curS := segs.getD sIdx default
  let segP := segs.getD sPrev default; let segN := segs.getD sNext default
  let hc := profRevSegHeCnt curS
  have ⟨hHb4, hFid20, hVa0, hVb0, hVa1, hVb1, hTwB32, hTwT21, hTwR32, hTwL21⟩ :=
    band_sector_bounds hSMax hRevWf hStCnt hjLt hkLt
  have hPN := band_prev_next_ok (rev := rev) hLpWf hjLt
  dsimp only at hHb4 hFid20 hVa0 hVb0 hVa1 hVb1 hTwB32 hTwT21 hTwR32 hTwL21 hPN
  have hFid32 : profRevBandFaceId rev segs sIdx kBv.toNat < 2 ^ 32 := by
    dsimp only [sIdx]; omega
  have hTwT32 : profRevSegHeBase rev segs sNext + kBv.toNat * profRevSegHeCnt segN < 2 ^ 32 := by
    dsimp only [sNext, segN]; omega
  have hTwL32 := Nat.lt_trans hTwL21 (by decide : 2 ^ 21 < 2 ^ 32)
  have hTwR32' : (if rev.full360 = 1 then hCur + (kBv.toNat + 1) % nSec * hc + (hc - 1)
      else if kBv.toNat + 1 < nSec then hCur + (kBv.toNat + 1) * hc + (hc - 1)
      else segs.length + sIdx) < 2 ^ 32 := by
    dsimp only [hCur, nSec, hc, curS, sIdx]
    by_cases hf1 : rev.full360 = 1 <;>
      simp only [hf1, ite_true, ite_false] at hTwR32 ⊢ <;> exact hTwR32
  have hFidBv : BitVec.ofNat 64 ((if rev.full360 = 1 then 0 else 2) +
      nSec * profRevActivePrefix segs sIdx) + kBv =
      BitVec.ofNat 64 (profRevBandFaceId rev segs sIdx kBv.toNat) := by
    rw [bv64_add_bv]; unfold profRevBandFaceId; dsimp only [nSec]; rw [Nat.mul_comm]
  have hHb64 : hCur + kBv.toNat * hc + 4 < 2 ^ 64 := by dsimp only [hCur, hc, curS, sIdx]; omega
  have hHbN : (BitVec.ofNat 64 hCur + kBv * BitVec.ofNat 64 hc).toNat =
      hCur + kBv.toNat * hc := by
    rw [bv64_bv_mul, bv64_add_eq_ofNat_pp]; exact bv64_ofNat_toNat_pp (by omega)
  have hHePtr : hesPtr + (BitVec.ofNat 64 hCur + kBv * BitVec.ofNat 64 hc) * (64 : BitVec 64) =
      hesPtr + BitVec.ofNat 64 (64 * hCur) + BitVec.ofNat 64 (64 * (kBv.toNat * hc)) := by
    rw [bv64_idx64_pp _ _ _ hHbN]; exact (bv64_ptr_shift_pp _ _ _ _).symm
  let fp := (if curS.kind = 0 then 0 else profHeFlagArc) + profHeFlagPole
  have hfp16 : fp < 16 := by dsimp only [fp]; unfold profHeFlagArc profHeFlagPole; split <;> omega
  have hTwBOf : curS.x0 ≠ 0 →
      BitVec.ofNat 64 (if curS.x0 = 0 then 0 else profRevSegHeBase rev segs sPrev) +
      kBv * BitVec.ofNat 64 (if segP.x0 = 0 then 3 else 4) +
      BitVec.ofNat 64 (if segP.x0 = 0 then 1 else 2) =
      BitVec.ofNat 64 (profRevSegHeBase rev segs sPrev + kBv.toNat * profRevSegHeCnt segP +
        (if segP.x0 = 0 then 1 else 2)) := fun hr0 => by
    simp only [hr0, ite_false]
    rw [← (hPN.1 hr0).1, bv64_bv_mul, bv64_add_eq_ofNat_pp, bv64_add_eq_ofNat_pp]
  have hTwTOf : curS.x1 ≠ 0 →
      BitVec.ofNat 64 (profRevSegHeBase rev segs sNext) +
      kBv * BitVec.ofNat 64 (if segN.x1 = 0 then 3 else 4) =
      BitVec.ofNat 64 (profRevSegHeBase rev segs sNext + kBv.toNat * profRevSegHeCnt segN) :=
    fun hr1 => by rw [← hPN.2.1 hr1, bv64_bv_mul, bv64_add_eq_ofNat_pp]
  refine ⟨fun hr0 hr1 => ?_, fun hr0 hr1 => ?_, fun hr0 hr1 => ?_⟩
  · have hHc3 : profRevSegHeCnt (segs.getD (lp.segStart + j) default) = 3 := by
      unfold profRevSegHeCnt; simp only [hr0, hr1, and_false, ite_false, true_or, ite_true]
    exact bandSeg_call_tri (J := J0) (fl1 := 2) hWriteTri (by rw [hHbN]; omega)
      hVa0 hVb1 hVa1 hFid32 hTwR32' hTwT32 hTwL32 hfp16 (by omega) hfp16 (bv64_pack2_eq hVa0 hVb1)
      (by rw [hFidBv]; exact bv64_pack2_eq hVa1 hFid32)
      (by rw [hTwTOf hr1]; exact bv64_pack2_eq hTwR32' hTwT32)
      (by rw [show (4 : BitVec 64) = BitVec.ofNat 64 profHeFlagPole from rfl, bv64_add_eq_ofNat_pp]
          exact bv64_pack4_eq (s1 := 4) (s2 := 8) (s3 := 32) (by omega) (by omega) (by omega)
            hfp16 (by decide) (Nat.lt_trans hfp16 (by decide)) hTwL32)
      (by rw [hHePtr]; exact (congrArg (fun n => (ProfHeSlots _ n ⋆ _) mkF) hHc3).mp
            (bandSeg_he_pull_pp hkLt hFaNext))
      fun m9 hm9 => hJ0 m9 (by
        rw [hHePtr, hHbN] at hm9
        exact bandSeg_he_put_pp rfl (by
          unfold profRevBandSectorHes
          dsimp only [hCur, nSec, hc, curS, segP, segN, sIdx, sPrev, sNext]; rw [hHc3]
          simp only [(by decide : (3 : Nat) ≠ 0), hr0, ne_eq, not_true_eq_false, false_and,
            ite_false, ite_true]; rfl) hm9)
  · have hHc3 : profRevSegHeCnt (segs.getD (lp.segStart + j) default) = 3 := by
      unfold profRevSegHeCnt; simp only [hr0, hr1, false_and, ite_false, or_true, ite_true]
    exact bandSeg_call_tri (J := J1) (fl0 := 2) hWriteTri (by rw [hHbN]; omega)
      hVa0 hVb0 hVa1 hFid32 hTwB32 hTwR32' hTwL32 (by omega) hfp16 hfp16 (bv64_pack2_eq hVa0 hVb0)
      (by rw [hFidBv]; exact bv64_pack2_eq hVa1 hFid32)
      (by rw [hTwBOf hr0]; exact bv64_pack2_eq hTwB32 hTwR32')
      (by rw [show (4 : BitVec 64) = BitVec.ofNat 64 profHeFlagPole from rfl, bv64_add_eq_ofNat_pp]
          exact bv64_pack4_eq (s1 := 4) (s2 := 8) (s3 := 32) (by omega) (by omega) (by omega)
            hfp16 hfp16 (by decide) hTwL32)
      (by rw [hHePtr]; exact (congrArg (fun n => (ProfHeSlots _ n ⋆ _) mkF) hHc3).mp
            (bandSeg_he_pull_pp hkLt hFaNext))
      fun m9 hm9 => hJ1 m9 (by
        rw [hHePtr, hHbN] at hm9
        exact bandSeg_he_put_pp rfl (by
          unfold profRevBandSectorHes
          dsimp only [hCur, nSec, hc, curS, segP, segN, sIdx, sPrev, sNext]; rw [hHc3]
          simp only [(by decide : (3 : Nat) ≠ 0), hr0, hr1, ne_eq, not_true_eq_false, and_false,
            ite_false]; rfl) hm9)
  · have hHc4 : profRevSegHeCnt (segs.getD (lp.segStart + j) default) = 4 := by
      unfold profRevSegHeCnt; simp only [hr0, hr1, and_self, or_self, ite_false]
    have harc2 : (if curS.kind = 0 then 0 else profHeFlagArc) < 2 := by
      unfold profHeFlagArc; split <;> omega
    exact bandSeg_call_quad (J := J2) hWriteQuad (by rw [hHbN]; omega)
      hVa0 hVb0 hVb1 hVa1 hTwB32 hTwR32' hTwT21 hTwL21 hFid20 harc2 (bv64_pack2_eq hVa0 hVb0)
      (bv64_pack2_eq hVb1 hVa1) (by rw [hTwBOf hr0]; exact bv64_pack2_eq hTwB32 hTwR32')
      (by rw [hTwTOf hr1, hFidBv]
          exact bv64_pack4_eq (s1 := 1) (s2 := 21) (s3 := 42) (by omega) (by omega) (by omega)
            harc2 hFid20 hTwL21 (Nat.lt_trans hTwT21 (by decide)))
      (by rw [hHePtr]; exact (congrArg (fun n => (ProfHeSlots _ n ⋆ _) mkF) hHc4).mp
            (bandSeg_he_pull_pp hkLt hFaNext))
      fun m9 hm9 => hJ2 m9 (by
        rw [hHePtr, hHbN] at hm9
        exact bandSeg_he_put_pp rfl (by
          unfold profRevBandSectorHes
          dsimp only [hCur, nSec, hc, curS, segP, segN, sIdx, sPrev, sNext]; rw [hHc4]
          simp only [(by decide : (4 : Nat) ≠ 0), ne_eq, hr0, hr1, not_false_eq_true, and_self,
            ite_false, ite_true]) hm9)
public theorem brep_prof_revolve_emit_band_seg_wp (Γ : Env)
    (hWriteFace : Γ.Has "brep_prof_revolve_write_band_face" brepProfRevolveWriteBandFaceSpec)
    (hWriteTri : Γ.Has "brep_prof_revolve_write_band_tri" brepProfRevolveWriteBandTriSpec)
    (hWriteQuad : Γ.Has "brep_prof_revolve_write_band_quad" brepProfRevolveWriteBandQuadSpec) :
    ∀ xs m Q X, brepProfRevolveEmitBandSegSpec xs m Q X →
      Func.wp Γ brep_prof_revolve_emit_band_seg.body xs m Q X := by
  dsimp [brep_prof_revolve_emit_band_seg]
  rintro ⟨inpPtr, revPtr, bufsPtr, ljBv, sfVBv, hPackBv, ⟨⟩⟩ m Q X
    ⟨loops, segs, rev, vertsPtr, surfsPtr, facesPtr, hesPtr, vCap, sCap, fCap, hCap, l, j, R,
     hInpWf, hRevWf, hl, hjLt, hAct1, hlj, hsfV, hhPk, hm0, hRro, hQ⟩
  let lp := loops[l]'hl; let sIdx := lp.segStart + j
  let sPrev := profLoopPrevIdx lp.segStart lp.segCount j
  let sNext := profLoopNextIdx lp.segStart lp.segCount j
  let nSec := profRevNumSectors rev; let nSt := profRevNumStations rev
  let capCnt := if rev.full360 = 1 then 0 else 2
  let sfCur := capCnt + profRevActivePrefix segs sIdx
  let faCur := capCnt + nSec * profRevActivePrefix segs sIdx
  let hCur := profRevSegHeBase rev segs sIdx; let hc := profRevSegHeCnt (segs.getD sIdx default)
  let hPrev := if (segs.getD sIdx default).x0 = 0 then 0 else profRevSegHeBase rev segs sPrev
  obtain ⟨mW, mR, hu0, hdj0, hW0, hRm⟩ := sep_iff.mp hm0
  have hmEq0 : (Sep2 (ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * faCur)) nSec)
      (ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * hCur)) (nSec * hc)) ⋆ Eq mR) m := by
    have h0 : ((ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * faCur)) nSec ⋆
        ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * hCur)) (nSec * hc)) ⋆ Eq mR) m :=
      sep_iff.mpr ⟨mW, mR, hu0, hdj0, hW0, rfl⟩
    unfold Sep2; fperm h0
  obtain ⟨hInpR, hRevR, hBufsR⟩ := hRro mR hRm
  rcases hInpR with ⟨loopsPtr, segsPtr, lLpP, _, lSgP, lNSg, hLArrR, hSArrR⟩
  rcases hRevR with ⟨hf64, _, htnr, _, _, _, _, _, lfR, lqR, ltnR, _, _, _, _, _⟩
  rcases hBufsR with ⟨_, _, _, _, _, _, _, _, lfpR, _, lhpR, _⟩
  rcases hInpWf with ⟨_, hL1, hLMax, hS2, hSMax, hPart, hLpAll⟩
  have hLpWf := (hLpAll l hl).2.2; clear hLpAll
  have ⟨hBV, hBA, hBH⟩ := profRevPrefix_bounds_pp segs rev hRevWf segs.length
  unfold profMaxSegs at hSMax hLMax
  have hStCnt : lp.segStart + lp.segCount ≤ segs.length :=
    (profLoopsPartition_getElem loops 0 segs.length hPart l hl).2.1
  have hjLt' : j < lp.segCount := hjLt
  have hSLt : sIdx < segs.length := by dsimp only [sIdx]; omega
  have hsPLt : sPrev < segs.length := by dsimp only [sPrev]; unfold profLoopPrevIdx; split <;> omega
  have hsNLt : sNext < segs.length := by dsimp only [sNext]; unfold profLoopNextIdx; split <;> omega
  let curS := segs[sIdx]'hSLt; let segP := segs[sPrev]'hsPLt; let segN := segs[sNext]'hsNLt
  have hCurD : segs.getD sIdx default = curS := list_getD_eq_pp segs _ hSLt
  have hPD : segs.getD sPrev default = segP := list_getD_eq_pp segs _ hsPLt
  have hND : segs.getD sNext default = segN := list_getD_eq_pp segs _ hsNLt
  have hCurChain := hLpWf.2.2.2.2.2.2.1 j hjLt
  have hSecB : 1 ≤ nSec ∧ nSec ≤ 4 := by
    dsimp only [nSec]; unfold profRevNumSectors; rcases hRevWf with ⟨hf, h0⟩
    by_cases h1 : rev.full360 = 1
    · simp [h1]
    · have := h0 (by omega); simp [h1]; split <;> omega
  have hSecN : (BitVec.ofNat 64 nSec).toNat = nSec := bv64_ofNat_toNat_pp (by omega)
  have hfN := bv64_ofNat_toNat_pp hf64; have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h0r : profProdInI64Range 0 := by unfold profProdInI64Range; omega
  have hMV := (profRevPrefix_mono_pp nSt segs (by omega : sIdx ≤ segs.length)).1
  have hMVN := (profRevPrefix_mono_pp nSt segs (by omega : sNext ≤ segs.length)).1
  have hMA := (profRevPrefix_mono_pp nSt segs (by omega : sIdx ≤ segs.length)).2.1
  dsimp only [nSt] at hMV hMVN
  have hHcNe : hc ≠ 0 := by
    dsimp only [hc]; unfold profRevSegHeCnt; unfold profRevSegActive at hAct1
    split at hAct1
    · omega
    · rename_i hne; rw [hCurD] at hne ⊢; simp only [hne, ite_false]; split <;> omega
  have hHcLe : hc ≤ 4 := by dsimp only [hc]; unfold profRevSegHeCnt; split <;> (try split) <;> omega
  have hPN := band_prev_next_ok (rev := rev) hLpWf hjLt
  dsimp only at hPN; rw [hCurD, hPD, hND] at hPN
  have hHBaseB : ∀ x, x ≤ segs.length → profRevSegHeBase rev segs x < 2 ^ 21 := fun x hx => by
    unfold profRevSegHeBase; dsimp only
    have := (profRevPrefix_mono_pp nSt segs hx).2.2 (profRevNumSectors rev); split <;> omega
  have hHBc := hHBaseB sIdx (by omega); have hHBp := hHBaseB sPrev (by omega)
  have hHBn := hHBaseB sNext (by omega)
  have hHpLt : hPrev < 2 ^ 21 := by dsimp only [hPrev]; split <;> omega
  have hSfLt : sfCur < 2 ^ 17 := by dsimp only [sfCur, capCnt]; split <;> omega
  have ⟨huL, huJ, huSf, huVc, huVn, huHc, huHp, huHn⟩ := bandSeg_unpack_pp (by omega) (by omega)
    hSfLt (by change profRevVertPrefix (profRevNumStations rev) segs sIdx < 2 ^ 19; omega)
    (by change profRevVertPrefix (profRevNumStations rev) segs sNext < 2 ^ 19; omega)
    hHBc hHpLt hHBn hlj hsfV hhPk
  have lLp := loadVal_sep_right_pp hmEq0 lLpP; have lSg := loadVal_sep_right_pp hmEq0 lSgP
  have lNS := loadVal_sep_right_pp hmEq0 lNSg; have lfp := loadVal_sep_right_pp hmEq0 lfpR
  have lhp := loadVal_sep_right_pp hmEq0 lhpR; have lf := loadVal_sep_right_pp hmEq0 lfR
  have lq := loadVal_sep_right_pp hmEq0 lqR; have ltn := loadVal_sep_right_pp hmEq0 ltnR
  have hLpRo : ProfLoopRoAt (loopsPtr + BitVec.ofNat 64 l * (32 : BitVec 64)) lp m := by
    simpa only [lp, bv64_ofNat_toNat_pp (by omega : l < 2 ^ 64)] using loopRoArr_at_bv_pp
      (profLoopRoArr_lift_eq hmEq0 hLArrR) (BitVec.ofNat 64 l)
      (by rw [bv64_ofNat_toNat_pp (by omega)]; exact hl)
  rcases hLpRo with ⟨hst64, hcnt64, _, hlid64, lst, lcnt, _, llid⟩
  have hstN := bv64_ofNat_toNat_pp hst64; have hcntN := bv64_ofNat_toNat_pp hcnt64
  have hLidN : (BitVec.ofNat 64 lp.loopId &&& (16777215 : BitVec 64)).toNat =
      lp.loopId % 2 ^ 24 := by
    rw [show (16777215 : BitVec 64) = BitVec.ofNat 64 (2 ^ 24 - 1) from rfl,
      bv64_and_mask_eq hlid64 (by omega),
      bv64_ofNat_toNat_pp (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlid64)]
  have hSArr := profSegRoArr_lift_eq hmEq0 hSArrR
  have hSAdd : BitVec.ofNat 64 lp.segStart + BitVec.ofNat 64 j = BitVec.ofNat 64 sIdx :=
    bv64_add_eq_ofNat_pp _ _
  have hCurRo : ProfSegRoAt (segsPtr + BitVec.ofNat 64 sIdx * (64 : BitVec 64)) curS m := by
    simpa only [curS, bv64_ofNat_toNat_pp (by omega : sIdx < 2 ^ 64)] using segRoArr_at_bv_pp hSArr
      (BitVec.ofNat 64 sIdx) (by rw [bv64_ofNat_toNat_pp (by omega)]; exact hSLt)
  rcases hCurRo with ⟨hk64, hx0r, _, hx1r, _, _, _, _, lk, lx0, _, lx1, _, _, _, _⟩
  have hkN := bv64_ofNat_toNat_pp hk64
  have hFaCurEq : BitVec.ofNat 64 capCnt + (BitVec.ofNat 64 sfCur - BitVec.ofNat 64 capCnt) *
      BitVec.ofNat 64 nSec = BitVec.ofNat 64 faCur := by
    rw [bv64_sub_ofNat_pp (by dsimp only [sfCur]; omega)
      (by dsimp only [sfCur, capCnt]; split <;> omega),
      show sfCur - capCnt = profRevActivePrefix segs sIdx by dsimp only [sfCur]; omega,
      bv64_mul_eq_ofNat_pp, bv64_add_eq_ofNat_pp, Nat.mul_comm]
  unfold Func.wp brep_prof_revolve_emit_band_seg_body
  fstep_loads6 lLp lSg lNS lfp lhp lf =>
  apply wp_join_group (ts := [i64, i64])
    (P := fun (nsBv, ccBv, ()) m1 => m = m1 ∧ nsBv = BitVec.ofNat 64 nSec ∧
      ccBv = BitVec.ofNat 64 capCnt)
  rotate_left
  · intro Jp hJp; fwp_dsimp; constructor
    · intro hc0; have hf0 : rev.full360 = 0 := by
        have h := congrArg BitVec.toNat (of_decide_eq_true hc0); rwa [hfN] at h
      refine ⟨_, lq, fun Js hJs => ⟨_, ltn, ?_, ?_⟩⟩
      · intro hc1; apply hJs.1; apply hJp; have hpos := (bv64_ofInt_slt_true_iff_pp h0r htnr).mp hc1
        refine ⟨rfl, ?_, by simp [capCnt, hf0]⟩
        change _ + BitVec.ofNat 64 1 = _; rw [bv64_add_eq_ofNat_pp]
        simp [nSec, profRevNumSectors, hf0, hpos]
      · intro hc1; apply hJs.1; apply hJp; have hle := (bv64_ofInt_slt_false_iff_pp h0r htnr).mp hc1
        exact ⟨rfl, by simp [nSec, profRevNumSectors, hf0, show ¬ (0 < rev.tNum) by omega],
          by simp [capCnt, hf0]⟩
    · intro hc0; apply hJp; have hf1 : rev.full360 = 1 := by
        have hne : rev.full360 ≠ 0 := fun h => of_decide_eq_false hc0 (by simp [h])
        have := hRevWf.1; omega
      exact ⟨rfl, by simp [nSec, profRevNumSectors, hf1], by simp [capCnt, hf1]⟩
  rintro _Jp ⟨nsBv, ccBv, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl⟩
  fstep_loads3_rw (rw [huL, huJ, huSf, huVc, huVn, huHc, huHp, huHn, hFaCurEq]) lst lcnt llid
    (rw [hSAdd]) =>
  apply wp_join_group (ts := [i64]) (P := fun (jpBv, ()) m1 => m = m1 ∧
    jpBv = BitVec.ofNat 64 (if j = 0 then lp.segCount - 1 else j - 1))
  rotate_left
  · intro Jp hJp; fwp_dsimp; constructor
    · intro hc; apply hJp; have hj0 : 0 < j := by
        have := of_decide_eq_true hc; rwa [bv64_ofNat_toNat_pp (by omega)] at this
      exact ⟨rfl, by rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        bv64_sub_ofNat_pp (by omega) (by omega), ite_eq_right_iff.mpr (fun _ => by omega)]⟩
    · intro hc; apply hJp; have hj0 : j = 0 := by
        have := of_decide_eq_false hc; rw [bv64_ofNat_toNat_pp (by omega)] at this
        change ¬ 0 < j at this; omega
      exact ⟨rfl, by rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        bv64_sub_ofNat_pp (by omega) hcnt64]; simp only [hj0, ite_true]⟩
  rintro _Jp ⟨jpBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
  apply wp_join_group (ts := [i64]) (P := fun (jnBv, ()) m1 => m = m1 ∧
    jnBv = BitVec.ofNat 64 (if j + 1 = lp.segCount then 0 else j + 1))
  rotate_left
  · intro Jn hJn; fwp_dsimp; constructor
    · intro hc; apply hJn; have heq : j + 1 = lp.segCount := by
        have := congrArg BitVec.toNat (of_decide_eq_true hc)
        rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_eq_ofNat_pp,
          bv64_ofNat_toNat_pp (by omega), hcntN] at this; exact this
      exact ⟨rfl, by simp only [heq, ite_true]; rfl⟩
    · intro hc; apply hJn; have hne : j + 1 ≠ lp.segCount := fun heq => of_decide_eq_false hc
        (by rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_eq_ofNat_pp, heq])
      exact ⟨rfl, by rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_eq_ofNat_pp]
                     simp only [hne, ite_false]⟩
  rintro _Jn ⟨jnBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
  fstep_loads2 lx0 lx1 =>
  have hOrNe : (BitVec.ofInt 64 curS.x0 ||| BitVec.ofInt 64 curS.x1) ≠ 0#64 := fun h => by
    have ⟨h0b, h1b⟩ := (bv64_or_eq_zero_iff_pp _ _).mp h
    have h0 := (bv64_ofInt_eq_zero_iff_pp hx0r).mp h0b
    have h1 := (bv64_ofInt_eq_zero_iff_pp hx1r).mp h1b
    unfold profRevSegActive at hAct1; rw [hCurD] at hAct1
    simp only [h0, h1, and_self, ite_true] at hAct1; omega
  apply wp_join_group (ts := [i64]) (P := fun (afBv, ()) m1 => m = m1 ∧
    afBv = BitVec.ofNat 64 (if curS.kind = 0 then 0 else profHeFlagArc))
  rotate_left
  · intro Ja hJa; fwp_dsimp; refine ⟨_, lk, ?_, ?_⟩
    · intro hc; exact hJa _ _ ⟨rfl, (profLoop_kind_arc hkN).1 (of_decide_eq_true hc)⟩
    · intro hc; exact hJa _ _ ⟨rfl, (profLoop_kind_arc hkN).2
        (Classical.byContradiction fun h => of_decide_eq_false hc h)⟩
  rintro _Ja ⟨afBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
  apply wp_join_group (ts := [i64]) (P := fun (hcBv, ()) m1 => m = m1 ∧ hcBv = BitVec.ofNat 64 hc)
  rotate_left
  · intro Jhc hJhc; fwp_dsimp; constructor
    · intro hc1; exact hJhc _ _ ⟨rfl, by dsimp only [hc]; rw [hCurD]
                                         exact profRevSegHeCnt_bv_3l hx0r hx1r hOrNe
                                           (of_decide_eq_true hc1)⟩
    · intro hc1 Js hJs; constructor
      · intro hc2; apply hJs.1; exact hJhc _ _ ⟨rfl, by dsimp only [hc]; rw [hCurD]
                                                        exact profRevSegHeCnt_bv_3r hx0r hx1r hOrNe
                                                          (of_decide_eq_true hc2)⟩
      · intro hc2; apply hJs.1; exact hJhc _ _ ⟨rfl, by dsimp only [hc]; rw [hCurD]
                                                        exact profRevSegHeCnt_bv_4 hx0r hx1r
                                                          (of_decide_eq_false hc1)
                                                          (of_decide_eq_false hc2)⟩
  rintro _Jhc ⟨hcBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
  apply wp_join_group (ts := [i64]) (P := fun (rfBv, ()) m1 => m = m1 ∧
    rfBv = BitVec.ofNat 64 (if curS.x0 = 0 then 0 else 1))
  rotate_left
  · intro Jrf hJrf; fwp_dsimp; constructor
    · intro hc1; have h0 := (bv64_ofInt_eq_zero_iff_pp hx0r).mp (of_decide_eq_true hc1)
      exact hJrf _ _ ⟨rfl, by simp only [h0, ite_true]; rfl⟩
    · intro hc1; have hn0 : curS.x0 ≠ 0 := fun h =>
        of_decide_eq_false hc1 ((bv64_ofInt_eq_zero_iff_pp hx0r).mpr h)
      exact hJrf _ _ ⟨rfl, by simp only [hn0, ite_false]; rfl⟩
  rintro _Jrf ⟨rfBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
  have ⟨_, hpx0r, _, _, _, _, _, _, _, lpx0, _, _, _, _, _, _⟩ : ProfSegRoAt
      (segsPtr + (BitVec.ofNat 64 lp.segStart + BitVec.ofNat 64
        (if j = 0 then lp.segCount - 1 else j - 1)) * (64 : BitVec 64)) segP m := by
    rw [bv64_add_eq_ofNat_pp, show lp.segStart + (if j = 0 then lp.segCount - 1 else j - 1) = sPrev
      by dsimp only [sPrev]; unfold profLoopPrevIdx; split <;> omega]
    simpa only [segP, bv64_ofNat_toNat_pp (by omega : sPrev < 2 ^ 64)] using segRoArr_at_bv_pp hSArr
      (BitVec.ofNat 64 sPrev) (by rw [bv64_ofNat_toNat_pp (by omega)]; exact hsPLt)
  have ⟨_, _, _, hnx1r, _, _, _, _, _, _, _, lnx1, _, _, _, _⟩ : ProfSegRoAt
      (segsPtr + (BitVec.ofNat 64 lp.segStart + BitVec.ofNat 64
        (if j + 1 = lp.segCount then 0 else j + 1)) * (64 : BitVec 64)) segN m := by
    rw [bv64_add_eq_ofNat_pp, show lp.segStart + (if j + 1 = lp.segCount then 0 else j + 1) = sNext
      by dsimp only [sNext]; unfold profLoopNextIdx; split <;> omega]
    simpa only [segN, bv64_ofNat_toNat_pp (by omega : sNext < 2 ^ 64)] using segRoArr_at_bv_pp hSArr
      (BitVec.ofNat 64 sNext) (by rw [bv64_ofNat_toNat_pp (by omega)]; exact hsNLt)
  apply wp_join_group (ts := [i64, i64]) (P := fun (hcpBv, ptoBv, ()) m1 => m = m1 ∧
    hcpBv = BitVec.ofNat 64 (if segP.x0 = 0 then 3 else 4) ∧
    ptoBv = BitVec.ofNat 64 (if segP.x0 = 0 then 1 else 2))
  rotate_left
  · intro Jhp hJhp; fwp_dsimp; refine ⟨_, lpx0, ?_, ?_⟩
    · intro hc1; have h0 := (bv64_ofInt_eq_zero_iff_pp hpx0r).mp (of_decide_eq_true hc1)
      exact hJhp _ _ ⟨rfl, by simp only [h0, ite_true]; rfl, by simp only [h0, ite_true]; rfl⟩
    · intro hc1; have hn0 : segP.x0 ≠ 0 := fun h =>
        of_decide_eq_false hc1 ((bv64_ofInt_eq_zero_iff_pp hpx0r).mpr h)
      exact hJhp _ _ ⟨rfl, by simp only [hn0, ite_false]; rfl, by simp only [hn0, ite_false]; rfl⟩
  rintro _Jhp ⟨hcpBv, ptoBv, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl⟩
  apply wp_join_group (ts := [i64]) (P := fun (hcnBv, ()) m1 => m = m1 ∧
    hcnBv = BitVec.ofNat 64 (if segN.x1 = 0 then 3 else 4))
  rotate_left
  · intro Jhn hJhn; fwp_dsimp; refine ⟨_, lnx1, ?_, ?_⟩
    · intro hc1; have h0 := (bv64_ofInt_eq_zero_iff_pp hnx1r).mp (of_decide_eq_true hc1)
      exact hJhn _ _ ⟨rfl, by simp only [h0, ite_true]; rfl⟩
    · intro hc1; have hn0 : segN.x1 ≠ 0 := fun h =>
        of_decide_eq_false hc1 ((bv64_ofInt_eq_zero_iff_pp hnx1r).mpr h)
      exact hJhn _ _ ⟨rfl, by simp only [hn0, ite_false]; rfl⟩
  rintro _Jhn ⟨hcnBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
  let faBase := facesPtr + BitVec.ofNat 64 (32 * faCur)
  let hBase := hesPtr + BitVec.ofNat 64 (64 * hCur)
  let faFn := fun k => ProfFaceModel.mk sfCur (hCur + k * hc) 1
    (profPackOriginTag profTagWall lp.loopId (sIdx * 4 + k))
  let heFn := fun k => profRevBandSectorHes rev segs sIdx sPrev sNext k
    (profRevBandFaceId rev segs sIdx k)
  have hHcSub1 : BitVec.ofNat 64 hc - (1 : BitVec 64) = BitVec.ofNat 64 (hc - 1) := by
    rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl]
    exact bv64_sub_ofNat_pp (by omega) (by omega)
  clear lLp lSg lNS lfp lhp lf lq ltn lst lcnt llid lk lx0 lx1 lpx0 lnx1 hLArrR hSArrR hSArr
    hPart lLpP lSgP lNSg lfpR lhpR lfR lqR ltnR
  sym =>
    fsteps_nogrp; ftactic =>
    floop_inv
      (inv := fun (kBv, ()) mk => kBv.toNat ≤ nSec ∧
        (Sep2 (bandSegFaP faBase nSec faFn kBv.toNat)
          (bandSegHeP hBase nSec hc heFn kBv.toNat) ⋆ Eq mR) mk)
      (μ := fun (kBv, ()) => nSec - kBv.toNat)
    · fjump; refine ⟨by omega, ?_⟩; rw [h0N]; unfold bandSegFaP bandSegHeP
      simp only [List.range_zero, List.map_nil, List.flatMap_nil, Nat.zero_mul, Nat.mul_zero,
        Nat.sub_zero, BitVec.add_zero, ProfFaceArrayAt, ProfHeArrayAt, emp_sep]; exact hmEq0
    · rename_i mk ihK hkLe hInvK
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hkLt : kBv.toNat < nSec := by
            have := Nat.mod_eq_of_lt (by omega : nSec < 2 ^ 64); omega
          clear hc
          have hk1N := bv64_add1_toNat_pp (x := kBv) (by omega)
          let kNext := if rev.full360 = 1 then (kBv.toNat + 1) % nSec else kBv.toNat + 1
          have hBnd := band_sector_bounds hSMax hRevWf hStCnt hjLt hkLt
          dsimp only at hBnd
          have hHb4 := hBnd.1; have hFid20 := hBnd.2.1
          apply wp_join_group (ts := [i64]) (P := fun (knBv, ()) m7 => mk = m7 ∧
            knBv = BitVec.ofNat 64 kNext)
          rotate_left
          · intro Jkn hJkn; fwp_dsimp; constructor
            · intro hc1; have hf1 : rev.full360 = 1 := by
                have := congrArg BitVec.toNat (of_decide_eq_true hc1); rwa [hfN] at this
              intro Js hJs; constructor
              · intro hc2; apply hJs.1; apply hJkn; have heq : kBv.toNat + 1 = nSec := by
                  have := congrArg BitVec.toNat (of_decide_eq_true hc2); rwa [hk1N, hSecN] at this
                exact ⟨rfl, by dsimp only [kNext]; simp [hf1, heq]⟩
              · intro hc2; apply hJs.1; apply hJkn
                have hne : kBv.toNat + 1 ≠ nSec := fun heq => of_decide_eq_false hc2
                  (BitVec.eq_of_toNat_eq (by rw [hk1N, hSecN, heq]))
                refine ⟨rfl, ?_⟩; dsimp only [Arg.val, Prod.fst, kNext]; rw [bv64_bv_add1]
                simp only [hf1, ite_true]; rw [Nat.mod_eq_of_lt (by omega)]
            · intro hc1; apply hJkn; have hf0 : rev.full360 ≠ 1 := fun h =>
                of_decide_eq_false hc1 (by simp [h])
              exact ⟨rfl, by rw [bv64_bv_add1]; dsimp only [kNext]; simp only [hf0, ite_false]⟩
          rintro _Jkn ⟨knBv, ⟨⟩⟩ m7 ⟨rfl, rfl⟩
          apply wp_join_group (ts := [i64, i64]) (P := fun (a0Bv, b0Bv, ()) m7 => mk = m7 ∧
            a0Bv = BitVec.ofNat 64 (profRevVertAt nSt segs sIdx kBv.toNat) ∧
            b0Bv = BitVec.ofNat 64 (profRevVertAt nSt segs sIdx kNext))
          rotate_left
          · intro Jab0 hJab0; fwp_dsimp; constructor
            · intro hc1; apply hJab0
              have hr0 := (bv64_ofInt_eq_zero_iff_pp hx0r).mp (of_decide_eq_true hc1)
              refine ⟨rfl, ?_, ?_⟩ <;>
                (unfold profRevVertAt; dsimp only; rw [hCurD]; simp only [hr0, ite_true]; rfl)
            · intro hc1; apply hJab0
              have hr0 : curS.x0 ≠ 0 := fun h =>
                of_decide_eq_false hc1 ((bv64_ofInt_eq_zero_iff_pp hx0r).mpr h)
              refine ⟨rfl, ?_, ?_⟩
              · rw [bv64_add_bv]; unfold profRevVertAt; dsimp only; rw [hCurD]
                simp only [hr0, ite_false]; rfl
              · rw [bv64_add_eq_ofNat_pp]; unfold profRevVertAt; dsimp only; rw [hCurD]
                simp only [hr0, ite_false]; rfl
          rintro _Jab0 ⟨a0Bv, b0Bv, ⟨⟩⟩ m7 ⟨rfl, rfl, rfl⟩
          apply wp_join_group (ts := [i64, i64]) (P := fun (a1Bv, b1Bv, ()) m7 => mk = m7 ∧
            a1Bv = BitVec.ofNat 64 (profRevVertAt nSt segs sNext kBv.toNat) ∧
            b1Bv = BitVec.ofNat 64 (profRevVertAt nSt segs sNext kNext))
          rotate_left
          · intro Jab1 hJab1; fwp_dsimp; constructor
            · intro hc1; apply hJab1
              have hnx0 : segN.x0 = 0 := by
                have hc1' := hCurChain.2.1; rw [hCurD, hND] at hc1'
                exact hc1'.symm.trans ((bv64_ofInt_eq_zero_iff_pp hx1r).mp (of_decide_eq_true hc1))
              refine ⟨rfl, ?_, ?_⟩ <;>
                (unfold profRevVertAt; dsimp only; rw [hND]; simp only [hnx0, ite_true]; rfl)
            · intro hc1; apply hJab1
              have hnx0 : segN.x0 ≠ 0 := by
                have hc1' := hCurChain.2.1; rw [hCurD, hND] at hc1'
                exact fun h => of_decide_eq_false hc1
                  ((bv64_ofInt_eq_zero_iff_pp hx1r).mpr (hc1'.trans h))
              refine ⟨rfl, ?_, ?_⟩
              · rw [bv64_add_bv]; unfold profRevVertAt; dsimp only; rw [hND]
                simp only [hnx0, ite_false]; rfl
              · rw [bv64_add_eq_ofNat_pp]; unfold profRevVertAt; dsimp only; rw [hND]
                simp only [hnx0, ite_false]; rfl
          rintro _Jab1 ⟨a1Bv, b1Bv, ⟨⟩⟩ m7 ⟨rfl, rfl, rfl⟩
          have hFidEq : profRevBandFaceId rev segs sIdx kBv.toNat = faCur + kBv.toNat := by
            unfold profRevBandFaceId; dsimp only [faCur, capCnt, nSec]; rw [Nat.mul_comm]
          have hFidN : (BitVec.ofNat 64 faCur + kBv).toNat = faCur + kBv.toNat := by
            rw [bv64_add_bv]; exact bv64_ofNat_toNat_pp (by rw [hFidEq] at hFid20; omega)
          have hHbN : (BitVec.ofNat 64 hCur + kBv * BitVec.ofNat 64 hc).toNat =
              hCur + kBv.toNat * hc := by
            rw [bv64_bv_mul, bv64_add_eq_ofNat_pp]
            exact bv64_ofNat_toNat_pp (by dsimp only [hCur, hc, sIdx]; omega)
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hWriteFace
          dsimp only [vals, Arg.val, lift2, brepProfRevolveWriteBandFaceSpec]
          refine ⟨_, bandSeg_fa_pull_pp hkLt hFidN hInvK, fun mkF hmkF => ?_⟩
          have hFaNext := bandSeg_fa_put_pp (by omega) (by dsimp only [sIdx]; omega) hFidN hHbN
            hLidN hmkF
          let twR := if rev.full360 = 1 then hCur + (kBv.toNat + 1) % nSec * hc + (hc - 1)
            else if kBv.toNat + 1 < nSec then hCur + (kBv.toNat + 1) * hc + (hc - 1)
            else segs.length + sIdx
          let twL := if rev.full360 = 1 then hCur + (kBv.toNat + nSec - 1) % nSec * hc +
              (if curS.x0 = 0 then 0 else 1)
            else if 0 < kBv.toNat then hCur + (kBv.toNat - 1) * hc +
              (if curS.x0 = 0 then 0 else 1) else sIdx
          sym => fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := [i64]) (P := fun (trBv, ()) m8 => mkF = m8 ∧
            trBv = BitVec.ofNat 64 twR)
          rotate_left
          · intro Jtr hJtr; fwp_dsimp; constructor
            · intro hc1; apply hJtr; have hf1 : rev.full360 = 1 := by
                have := congrArg BitVec.toNat (of_decide_eq_true hc1); rwa [hfN] at this
              exact ⟨rfl, by rw [hHcSub1, bv64_mul_eq_ofNat_pp, bv64_add_eq_ofNat_pp,
                bv64_add_eq_ofNat_pp]; dsimp only [twR, kNext]; simp only [hf1, ite_true]; rfl⟩
            · intro hc1; have hf0 : rev.full360 ≠ 1 := fun h => of_decide_eq_false hc1 (by simp [h])
              intro Js hJs; constructor
              · intro hc2; apply hJs.1; apply hJtr
                have hlt : kBv.toNat + 1 < nSec := by
                  have := of_decide_eq_true hc2; rwa [hk1N, hSecN] at this
                refine ⟨rfl, ?_⟩; dsimp only [Arg.val, Prod.fst, twR]
                rw [bv64_bv_add1, hHcSub1, bv64_mul_eq_ofNat_pp, bv64_add_eq_ofNat_pp,
                  bv64_add_eq_ofNat_pp]; simp only [hf0, hlt, ite_false, ite_true]; rfl
              · intro hc2; apply hJs.1; apply hJtr
                have hnlt : ¬ kBv.toNat + 1 < nSec := by
                  have := of_decide_eq_false hc2; rwa [hk1N, hSecN] at this
                refine ⟨rfl, ?_⟩; dsimp only [Arg.val, Prod.fst, twR]
                rw [bv64_add_eq_ofNat_pp]; simp only [hf0, hnlt, ite_false]
          rintro _Jtr ⟨trBv, ⟨⟩⟩ m8 ⟨rfl, rfl⟩
          apply wp_join_group (ts := [i64]) (P := fun (tlBv, ()) m8 => mkF = m8 ∧
            tlBv = BitVec.ofNat 64 twL)
          rotate_left
          · intro Jtl hJtl; fwp_dsimp; constructor
            · intro hc1; have hf1 : rev.full360 = 1 := by
                have := congrArg BitVec.toNat (of_decide_eq_true hc1); rwa [hfN] at this
              intro Js hJs; constructor
              · intro hc2; apply hJs.1; fwp_dsimp; apply hJtl
                have hk0 : 0 < kBv.toNat := of_decide_eq_true hc2
                refine ⟨rfl, ?_⟩; dsimp only [Prod.fst, twL]
                rw [bv64_bv_sub1 kBv (by omega), bv64_mul_eq_ofNat_pp, bv64_add_eq_ofNat_pp,
                  bv64_add_eq_ofNat_pp]; simp only [hf1, ite_true]
                rw [show kBv.toNat + nSec - 1 = nSec + (kBv.toNat - 1) by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              · intro hc2; apply hJs.1; fwp_dsimp; apply hJtl
                have hk0 : kBv.toNat = 0 := by
                  have := of_decide_eq_false hc2; change ¬ 0 < _ at this; omega
                refine ⟨rfl, ?_⟩; dsimp only [Prod.fst, twL]
                rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                  bv64_sub_ofNat_pp hSecB.1 (by omega), bv64_mul_eq_ofNat_pp, bv64_add_eq_ofNat_pp,
                  bv64_add_eq_ofNat_pp]
                simp only [hf1, ite_true, hk0, Nat.zero_add]; rw [Nat.mod_eq_of_lt (by omega)]
            · intro hc1; have hf0 : rev.full360 ≠ 1 := fun h => of_decide_eq_false hc1 (by simp [h])
              intro Js hJs; constructor
              · intro hc2; apply hJs.1; apply hJtl
                have hk0 : 0 < kBv.toNat := of_decide_eq_true hc2
                refine ⟨rfl, ?_⟩; dsimp only [Arg.val, Prod.fst, twL]
                rw [bv64_bv_sub1 kBv (by omega), bv64_mul_eq_ofNat_pp, bv64_add_eq_ofNat_pp,
                  bv64_add_eq_ofNat_pp]; simp only [hf0, hk0, ite_false, ite_true]; rfl
              · intro hc2; apply hJs.1; apply hJtl
                have hk0 : ¬ 0 < kBv.toNat := of_decide_eq_false hc2
                refine ⟨rfl, ?_⟩; dsimp only [Arg.val, Prod.fst, twL]; simp [hf0, hk0]
          rintro _Jtl ⟨tlBv, ⟨⟩⟩ m8 ⟨rfl, rfl⟩
          apply wp_join_group (ts := []) (P := fun _ m9 =>
            (Sep2 (bandSegFaP faBase nSec faFn (kBv.toNat + 1))
              (bandSegHeP hBase nSec hc heFn (kBv.toNat + 1)) ⋆ Eq mR) m9)
          rotate_left
          · intro Jhe hJhe; fwp_dsimp; constructor
            · intro hc0
              have hr0 := (bv64_ofInt_eq_zero_iff_pp hx0r).mp (of_decide_eq_true hc0)
              have hr1 : curS.x1 ≠ 0 := fun h1 => hOrNe ((bv64_or_eq_zero_iff_pp _ _).mpr
                ⟨of_decide_eq_true hc0, (bv64_ofInt_eq_zero_iff_pp hx1r).mpr h1⟩)
              have hB := (bandSeg_he_branches_pp (X := X) (J0 := fun m9 => Jhe () m9)
                (J1 := fun _ => True) (J2 := fun _ => True) hWriteTri hWriteQuad hSMax hRevWf hLpWf
                hStCnt hjLt hkLt hFaNext (fun m9 h => hJhe () m9 h) (fun _ _ => trivial)
                (fun _ _ => trivial)).1
              dsimp only [hc, twR, twL, hCur, faCur, nSec, nSt, capCnt, kNext, sIdx, sPrev, sNext]
              rw [hCurD] at hB ⊢; rw [hND] at hB; exact hB hr0 hr1
            · intro hc0
              have hr0 : curS.x0 ≠ 0 := fun h0 => of_decide_eq_false hc0
                ((bv64_ofInt_eq_zero_iff_pp hx0r).mpr h0)
              intro Js hJs
              have hB := (bandSeg_he_branches_pp (X := X) (J0 := fun _ => True)
                (J1 := fun m9 => Js.fst () m9) (J2 := fun m9 => Js.fst () m9)
                hWriteTri hWriteQuad hSMax hRevWf hLpWf hStCnt hjLt hkLt hFaNext
                (fun _ _ => trivial) (fun m9 h => hJs.1 () m9 (hJhe () m9 h))
                (fun m9 h => hJs.1 () m9 (hJhe () m9 h))).2
              dsimp only [hc, twR, twL, hPrev, hCur, faCur, nSec, nSt, capCnt, kNext, sIdx, sPrev,
                sNext]
              rw [hCurD] at hB ⊢; rw [hPD, hND] at hB; constructor
              · intro hc1; exact hB.1 hr0 ((bv64_ofInt_eq_zero_iff_pp hx1r).mp
                  (of_decide_eq_true hc1))
              · intro hc1; exact hB.2 hr0 (fun h1 => of_decide_eq_false hc1
                  ((bv64_ofInt_eq_zero_iff_pp hx1r).mpr h1))
          rintro _Jhe ⟨⟩ m9 hm9
          sym =>
            fsteps_nogrp
            · ftactic => omega
            · ftactic => rw [hk1N]; exact ⟨by omega, hm9⟩
        · ftactic =>
          have hkEnd : kBv.toNat = nSec := by
            have := Nat.mod_eq_of_lt (by omega : nSec < 2 ^ 64); omega
          rw [hkEnd] at hInvK; unfold bandSegFaP bandSegHeP at hInvK
          dsimp only [faFn, heFn] at hInvK
          simp only [Nat.sub_self, Nat.zero_mul, ProfFaceSlots, ProfHeSlots, sep_emp, Sep2] at hInvK
          exact sep_eq_to_pred_pp hRm (Eq.mp (congrFun (by sep_perm!) mk) hInvK)
private abbrev bandClsHold (surfsPtr facesPtr hesPtr : BitVec 64)
    (loops : List ProfLoopModel) (segs : List ProfSegModel) (rev : ProfRevolveParamsModel)
    (l : Nat) (lp : ProfLoopModel) (j : Nat) (mR : Mem 64) : Mem 64 → Prop :=
  let sIdx := lp.segStart + j; let capCnt := if rev.full360 = 1 then 0 else 2
  let nAct := profRevActivePrefix segs segs.length
  Hold (ProfSurfArrayAt (surfsPtr + BitVec.ofNat 64 (64 * capCnt))
      ((segs.take sIdx).flatMap bandSurfFn) ⋆
    ProfSurfSlots (surfsPtr + BitVec.ofNat 64 (64 * (capCnt +
      (profRevActivePrefix segs sIdx + 1)))) (nAct - (profRevActivePrefix segs sIdx + 1)) ⋆
    Hold (bandFaJ facesPtr loops segs rev l lp j ⋆ bandHeJ hesPtr loops segs rev l lp j ⋆ Eq mR))
private abbrev bandSegHold (surfsPtr facesPtr hesPtr : BitVec 64)
    (loops : List ProfLoopModel) (segs : List ProfSegModel) (rev : ProfRevolveParamsModel)
    (l : Nat) (lp : ProfLoopModel) (j : Nat) (mR : Mem 64) : Mem 64 → Prop :=
  let sIdx := lp.segStart + j; let nSec := profRevNumSectors rev
  let capCnt := if rev.full360 = 1 then 0 else 2
  let capHes := if rev.full360 = 1 then 0 else 2 * segs.length
  let nAct := profRevActivePrefix segs segs.length
  let bandHes := profRevHePrefix nSec segs segs.length
  Hold (bandSfJ surfsPtr segs rev lp.segStart (j + 1) ⋆
    ProfFaceArrayAt (facesPtr + BitVec.ofNat 64 (32 * capCnt))
      (((loops.take l).flatMap fun q => (List.range q.segCount).flatMap fun i =>
          bandSegFaces segs rev q.loopId (q.segStart + i)) ++
        (List.range j).flatMap fun i => bandSegFaces segs rev lp.loopId (lp.segStart + i)) ⋆
    ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * (capCnt +
      nSec * (profRevActivePrefix segs sIdx + 1))))
      (nSec * nAct - nSec * (profRevActivePrefix segs sIdx + 1)) ⋆
    ProfHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * capHes))
      (((loops.take l).flatMap fun q => (List.range q.segCount).flatMap (bandSegHes segs rev q)) ++
        (List.range j).flatMap (bandSegHes segs rev lp)) ⋆
    ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * (capHes + profRevHePrefix nSec segs (sIdx + 1))))
      (bandHes - profRevHePrefix nSec segs (sIdx + 1)) ⋆ Eq mR)
private abbrev bandStJ (surfsPtr facesPtr hesPtr : BitVec 64) (loops : List ProfLoopModel)
    (segs : List ProfSegModel) (rev : ProfRevolveParamsModel) (l : Nat) (lp : ProfLoopModel)
    (jS jFH : Nat) (mR : Mem 64) : Mem 64 → Prop :=
  Sep3 (bandSfJ surfsPtr segs rev lp.segStart jS) (bandFaJ facesPtr loops segs rev l lp jFH)
    (bandHeJ hesPtr loops segs rev l lp jFH) ⋆ Eq mR
private theorem band_classify_pull_pp {surfsPtr facesPtr hesPtr sfJ : BitVec 64}
    {loops : List ProfLoopModel} {segs : List ProfSegModel} {rev : ProfRevolveParamsModel}
    {l j : Nat} {lp : ProfLoopModel} {mR ml2 : Mem 64}
    (hSMax : segs.length ≤ profMaxSegs) (hRevWf : ProfRevolveParamsWf rev)
    (hSLt : lp.segStart + j < segs.length)
    (hAct1 : profRevSegActive (segs[lp.segStart + j]'hSLt) = 1)
    (hsfJ : sfJ = BitVec.ofNat 64
      ((if rev.full360 = 1 then 0 else 2) + profRevActivePrefix segs (lp.segStart + j)))
    (hInvJ : bandStJ surfsPtr facesPtr hesPtr loops segs rev l lp j j mR ml2) :
    (ProfSurfSlot (surfsPtr + sfJ * 64#64) ⋆
      bandClsHold surfsPtr facesPtr hesPtr loops segs rev l lp j mR) ml2 := by
  let sIdx := lp.segStart + j
  have ⟨_, hBA, _⟩ := profRevPrefix_bounds_pp segs rev hRevWf segs.length
  unfold profMaxSegs at hSMax
  have hMoA := (profRevPrefix_mono_pp (profRevNumStations rev) segs
    (by omega : sIdx + 1 ≤ segs.length)).2.1
  have hMoA0 := (profRevPrefix_mono_pp (profRevNumStations rev) segs
    (by omega : sIdx ≤ segs.length)).2.1
  have hAStep : profRevActivePrefix segs (sIdx + 1) = profRevActivePrefix segs sIdx + 1 := by
    dsimp only [sIdx]; simp only [profRevActivePrefix, list_getD_eq_pp segs _ hSLt, hAct1]
  have hSfPtr : surfsPtr + sfJ * 64#64 = surfsPtr + BitVec.ofNat 64
      (64 * ((if rev.full360 = 1 then 0 else 2) + profRevActivePrefix segs sIdx)) := by
    change surfsPtr + sfJ * (64 : BitVec 64) = _
    rw [hsfJ, bv64_idx64_pp _ _ _
      (bv64_ofNat_toNat_pp (by dsimp only [sIdx] at hMoA0 ⊢; split <;> omega))]
  have hP := sep3_pull1 hInvJ; unfold bandSfJ at hP; dsimp only at hP
  rw [show profRevActivePrefix segs segs.length - profRevActivePrefix segs sIdx =
    1 + (profRevActivePrefix segs segs.length - (profRevActivePrefix segs sIdx + 1)) by omega,
    profSurfSlots_split, bv64_ptr_shift_pp, Nat.add_assoc] at hP
  simp only [ProfSurfSlots, sep_emp] at hP
  rw [hSfPtr]; unfold Hold at hP; unfold bandClsHold Hold
  exact Eq.mp (congrFun (by sep_perm!) ml2) hP
private theorem band_classify_put_pp {surfsPtr facesPtr hesPtr sfJ : BitVec 64}
    {loops : List ProfLoopModel} {segs : List ProfSegModel} {rev : ProfRevolveParamsModel}
    {l j : Nat} {lp : ProfLoopModel} {mR mSf : Mem 64}
    (hSMax : segs.length ≤ profMaxSegs) (hRevWf : ProfRevolveParamsWf rev)
    (hSLt : lp.segStart + j < segs.length)
    (hAct1 : profRevSegActive (segs[lp.segStart + j]'hSLt) = 1)
    (hsfJ : sfJ = BitVec.ofNat 64
      ((if rev.full360 = 1 then 0 else 2) + profRevActivePrefix segs (lp.segStart + j)))
    (hmSf0 : (ProfSurfAt (surfsPtr + sfJ * 64#64)
        (profRevClassifySeg (segs[lp.segStart + j]'hSLt)) ⋆
      bandClsHold surfsPtr facesPtr hesPtr loops segs rev l lp j mR) mSf) :
    bandStJ surfsPtr facesPtr hesPtr loops segs rev l lp (j + 1) j mR mSf := by
  let sIdx := lp.segStart + j
  have ⟨_, hBA, _⟩ := profRevPrefix_bounds_pp segs rev hRevWf segs.length
  unfold profMaxSegs at hSMax
  have hMoA0 := (profRevPrefix_mono_pp (profRevNumStations rev) segs
    (by omega : sIdx ≤ segs.length)).2.1
  have hAStep : profRevActivePrefix segs (sIdx + 1) = profRevActivePrefix segs sIdx + 1 := by
    dsimp only [sIdx]; simp only [profRevActivePrefix, list_getD_eq_pp segs _ hSLt, hAct1]
  have hSfPtr : surfsPtr + sfJ * 64#64 = surfsPtr + BitVec.ofNat 64
      (64 * ((if rev.full360 = 1 then 0 else 2) + profRevActivePrefix segs sIdx)) := by
    change surfsPtr + sfJ * (64 : BitVec 64) = _
    rw [hsfJ, bv64_idx64_pp _ _ _
      (bv64_ofNat_toNat_pp (by dsimp only [sIdx] at hMoA0 ⊢; split <;> omega))]
  have hLenS := profRevBandSurfs_take_len segs sIdx (by omega)
  unfold bandStJ bandSfJ Sep3; dsimp only; unfold bandClsHold Hold at hmSf0
  rw [show lp.segStart + (j + 1) = sIdx + 1 by omega, hAStep,
    List.take_succ_eq_append_getElem hSLt, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, profSurfArrayAt_append,
    show (segs.take sIdx).flatMap bandSurfFn = (segs.take sIdx).flatMap
      fun s => if profRevSegActive s = 0 then [] else [profRevClassifySeg s] from rfl,
    hLenS, bv64_ptr_shift_pp]
  have hB1 : bandSurfFn (segs[sIdx]'hSLt) = [profRevClassifySeg (segs[sIdx]'hSLt)] := by
    dsimp only [sIdx]; unfold bandSurfFn; simp only [hAct1, (by decide : (1 : Nat) ≠ 0), ite_false]
  rw [hB1]; simp only [ProfSurfArrayAt, sep_emp]
  rw [hSfPtr] at hmSf0; exact Eq.mp (congrFun (by sep_perm!) mSf) hmSf0
private theorem band_seg_split_pp {surfsPtr facesPtr hesPtr : BitVec 64}
    {loops : List ProfLoopModel} {segs : List ProfSegModel} {rev : ProfRevolveParamsModel}
    {l j : Nat} {lp : ProfLoopModel} {mR mSf : Mem 64}
    (hSLt : lp.segStart + j < segs.length)
    (hAct1 : profRevSegActive (segs[lp.segStart + j]'hSLt) = 1)
    (hmSf : bandStJ surfsPtr facesPtr hesPtr loops segs rev l lp (j + 1) j mR mSf) :
    let sIdx := lp.segStart + j; let nSec := profRevNumSectors rev
    let capCnt := if rev.full360 = 1 then 0 else 2
    (ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * (capCnt + nSec *
        profRevActivePrefix segs sIdx))) nSec ⋆
      ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * profRevSegHeBase rev segs sIdx))
        (nSec * profRevSegHeCnt (segs.getD sIdx default)) ⋆
      bandSegHold surfsPtr facesPtr hesPtr loops segs rev l lp j mR) mSf := by
  let sIdx := lp.segStart + j; let nSec := profRevNumSectors rev
  have hMo := profRevPrefix_mono_pp (profRevNumStations rev) segs
    (by omega : sIdx + 1 ≤ segs.length)
  have hAStep : profRevActivePrefix segs (sIdx + 1) = profRevActivePrefix segs sIdx + 1 := by
    dsimp only [sIdx]; simp only [profRevActivePrefix, list_getD_eq_pp segs _ hSLt, hAct1]
  have hHStep : profRevHePrefix nSec segs (sIdx + 1) =
      profRevHePrefix nSec segs sIdx + nSec * profRevSegHeCnt (segs.getD sIdx default) := rfl
  have hMoH := hMo.2.2 nSec
  have hFLe := Nat.mul_le_mul_left nSec
    (by rw [← hAStep]; exact hMo.2.1 : profRevActivePrefix segs sIdx + 1 ≤ _)
  rw [Nat.mul_add, Nat.mul_one] at hFLe
  unfold bandStJ Sep3 bandFaJ bandHeJ at hmSf; dsimp only at hmSf
  rw [show nSec * profRevActivePrefix segs segs.length - nSec * profRevActivePrefix segs sIdx =
      nSec + (nSec * profRevActivePrefix segs segs.length -
        nSec * (profRevActivePrefix segs sIdx + 1)) by rw [Nat.mul_add, Nat.mul_one]; omega,
    profFaceSlots_split, bv64_ptr_shift_pp,
    show (if rev.full360 = 1 then 0 else 2) + nSec * profRevActivePrefix segs sIdx + nSec =
      (if rev.full360 = 1 then 0 else 2) + nSec * (profRevActivePrefix segs sIdx + 1)
      by rw [Nat.mul_add, Nat.mul_one]; omega,
    show profRevHePrefix nSec segs segs.length - profRevHePrefix nSec segs sIdx =
      nSec * profRevSegHeCnt (segs.getD sIdx default) +
      (profRevHePrefix nSec segs segs.length - profRevHePrefix nSec segs (sIdx + 1)) by omega,
    profHeSlots_split, bv64_ptr_shift_pp,
    show (if rev.full360 = 1 then 0 else 2 * segs.length) + profRevHePrefix nSec segs sIdx +
      nSec * profRevSegHeCnt (segs.getD sIdx default) =
      (if rev.full360 = 1 then 0 else 2 * segs.length) + profRevHePrefix nSec segs (sIdx + 1)
      by omega] at hmSf
  unfold bandSegHold Hold profRevSegHeBase; exact Eq.mp (congrFun (by sep_perm!) mSf) hmSf
private theorem band_seg_join_pp {surfsPtr facesPtr hesPtr : BitVec 64}
    {loops : List ProfLoopModel} {segs : List ProfSegModel} {rev : ProfRevolveParamsModel}
    {l j : Nat} {lp : ProfLoopModel} {mR mSeg : Mem 64}
    (hPart : profLoopsPartition loops 0 segs.length) (hlLe : l ≤ loops.length)
    (hCurEq : ((loops.take l).map ProfLoopModel.segCount).sum = lp.segStart)
    (hSLt : lp.segStart + j < segs.length)
    (hAct1 : profRevSegActive (segs[lp.segStart + j]'hSLt) = 1)
    (hmSeg : let sIdx := lp.segStart + j; let nSec := profRevNumSectors rev
      let capCnt := if rev.full360 = 1 then 0 else 2
      (ProfFaceArrayAt (facesPtr + BitVec.ofNat 64 (32 * (capCnt + nSec *
          profRevActivePrefix segs sIdx))) ((List.range nSec).map fun k =>
            ⟨capCnt + profRevActivePrefix segs sIdx,
             profRevSegHeBase rev segs sIdx + k * profRevSegHeCnt (segs.getD sIdx default), 1,
             profPackOriginTag profTagWall lp.loopId (sIdx * 4 + k)⟩) ⋆
       ProfHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * profRevSegHeBase rev segs sIdx))
         ((List.range nSec).flatMap fun k => profRevBandSectorHes rev segs sIdx
           (profLoopPrevIdx lp.segStart lp.segCount j) (profLoopNextIdx lp.segStart lp.segCount j)
           k (profRevBandFaceId rev segs sIdx k)) ⋆
       bandSegHold surfsPtr facesPtr hesPtr loops segs rev l lp j mR) mSeg) :
    bandStJ surfsPtr facesPtr hesPtr loops segs rev l lp (j + 1) (j + 1) mR mSeg := by
  let sIdx := lp.segStart + j; let nSec := profRevNumSectors rev
  have hCurD := list_getD_eq_pp segs sIdx hSLt
  have hAStep : profRevActivePrefix segs (sIdx + 1) = profRevActivePrefix segs sIdx + 1 := by
    dsimp only [sIdx] at hCurD ⊢; simp only [profRevActivePrefix, hCurD, hAct1]
  have hHcNe : profRevSegHeCnt (segs[sIdx]'hSLt) ≠ 0 := by
    dsimp only [sIdx]; unfold profRevSegHeCnt; unfold profRevSegActive at hAct1
    split at hAct1
    · omega
    · rename_i hne; simp only [hne, ite_false]; split <;> omega
  have hFLen1 := profRevBandFaces_loop_len loops segs rev hPart l hlLe
  have hFLen2 := profRevBandFaces_seg_len segs rev lp.segStart lp.loopId j
  have hHLen1 := bandHes_loop_len loops segs rev hPart l hlLe
  have hHLen2 := bandHes_seg_len segs rev lp j
  have hMo0 := profRevPrefix_mono_pp (profRevNumStations rev) segs (by omega : lp.segStart ≤ sIdx)
  unfold bandStJ Sep3 bandFaJ bandHeJ; dsimp only; unfold bandSegHold Hold at hmSeg
  rw [show lp.segStart + (j + 1) = sIdx + 1 by omega, hAStep,
    list_range_succ_flatMap_pp, list_range_succ_flatMap_pp, ← List.append_assoc,
    ← List.append_assoc, profFaceArrayAt_append, profHeArrayAt_append, List.length_append,
    List.length_append]
  dsimp only [bandSegFaces] at *
  rw [hFLen1, hFLen2, hHLen1, hHLen2, hCurEq,
    show nSec * profRevActivePrefix segs lp.segStart +
      nSec * (profRevActivePrefix segs sIdx - profRevActivePrefix segs lp.segStart) =
      nSec * profRevActivePrefix segs sIdx by
      have _ := hMo0.2.1; rw [← Nat.mul_add]; congr 1; omega,
    show profRevHePrefix nSec segs lp.segStart +
      (profRevHePrefix nSec segs sIdx - profRevHePrefix nSec segs lp.segStart) =
      profRevHePrefix nSec segs sIdx by have := hMo0.2.2 nSec; omega,
    bv64_ptr_shift_pp, bv64_ptr_shift_pp]
  rw [hCurD] at hmSeg ⊢; simp only [hHcNe, ite_false]
  unfold bandSegHes; unfold profRevSegHeBase at hmSeg; dsimp only at hmSeg ⊢
  exact Eq.mp (congrFun (by sep_perm!) mSeg) hmSeg
private theorem band_inactive_step_pp {surfsPtr facesPtr hesPtr : BitVec 64}
    {loops : List ProfLoopModel} {segs : List ProfSegModel} {rev : ProfRevolveParamsModel}
    {l j : Nat} {lp : ProfLoopModel} {mR ml2 : Mem 64}
    (hSLt : lp.segStart + j < segs.length)
    (h0 : (segs[lp.segStart + j]'hSLt).x0 = 0) (h1 : (segs[lp.segStart + j]'hSLt).x1 = 0)
    (hInvJ : bandStJ surfsPtr facesPtr hesPtr loops segs rev l lp j j mR ml2) :
    profRevActivePrefix segs (lp.segStart + j + 1) = profRevActivePrefix segs (lp.segStart + j) ∧
    profRevHePrefix (profRevNumSectors rev) segs (lp.segStart + j + 1) =
      profRevHePrefix (profRevNumSectors rev) segs (lp.segStart + j) ∧
    bandStJ surfsPtr facesPtr hesPtr loops segs rev l lp (j + 1) (j + 1) mR ml2 := by
  have hCurD := list_getD_eq_pp segs (lp.segStart + j) hSLt
  have hA0 : profRevSegActive (segs[lp.segStart + j]'hSLt) = 0 := by
    unfold profRevSegActive; simp only [h0, h1, and_self, ite_true]
  have hHc0 : profRevSegHeCnt (segs[lp.segStart + j]'hSLt) = 0 := by
    unfold profRevSegHeCnt; simp only [h0, h1, and_self, ite_true]
  have hAS : profRevActivePrefix segs (lp.segStart + j + 1) =
      profRevActivePrefix segs (lp.segStart + j) := by
    simp only [profRevActivePrefix, hCurD, hA0, Nat.add_zero]
  have hHS : profRevHePrefix (profRevNumSectors rev) segs (lp.segStart + j + 1) =
      profRevHePrefix (profRevNumSectors rev) segs (lp.segStart + j) := by
    simp only [profRevHePrefix, hCurD, hHc0, Nat.mul_zero, Nat.add_zero]
  refine ⟨hAS, hHS, ?_⟩
  unfold bandStJ bandSfJ bandFaJ bandHeJ at hInvJ ⊢; dsimp only at hInvJ ⊢
  rw [show lp.segStart + (j + 1) = lp.segStart + j + 1 by omega, hAS, hHS,
    List.take_succ_eq_append_getElem hSLt, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, list_range_succ_flatMap_pp, list_range_succ_flatMap_pp]
  have hS0 : bandSurfFn (segs[lp.segStart + j]'hSLt) = [] := by
    unfold bandSurfFn; simp only [hA0, ite_true]
  have hF0 : bandSegFaces segs rev lp.loopId (lp.segStart + j) = [] := by
    unfold bandSegFaces; simp only [hCurD, hHc0, ite_true]
  have hH0 : bandSegHes segs rev lp j = [] := by
    unfold bandSegHes; apply List.eq_nil_of_length_eq_zero
    rw [bandSecHes_range_len, hCurD, hHc0, Nat.mul_zero]
  rw [hS0, hF0, hH0]; simp only [List.append_nil]; exact hInvJ
public theorem brep_prof_revolve_emit_bands_wp (Γ : Env)
    (hHeSpan : Γ.Has "brep_prof_revolve_loop_he_span" brepProfRevolveLoopHeSpanSpec)
    (hClassify : Γ.Has "brep_prof_revolve_classify_seg" brepProfRevolveClassifySegSpec)
    (hEmitSeg : Γ.Has "brep_prof_revolve_emit_band_seg" brepProfRevolveEmitBandSegSpec) :
    ∀ xs m Q X, brepProfRevolveEmitBandsSpec xs m Q X →
      Func.wp Γ brep_prof_revolve_emit_bands.body xs m Q X := by
  dsimp [brep_prof_revolve_emit_bands]
  rintro ⟨inpPtr, revPtr, bufsPtr, ⟨⟩⟩ m Q X
    ⟨loops, segs, rev, vertsPtr, surfsPtr, facesPtr, hesPtr, vCap, sCap, fCap, hCap, R,
     hInpWf, hRevWf, hm0, hRro, hQ⟩
  obtain ⟨mW, mR, hu0, hdj0, hW0, hRm⟩ := sep_iff.mp hm0
  let nSec := profRevNumSectors rev; let nSt := profRevNumStations rev
  let capCnt := if rev.full360 = 1 then 0 else 2
  let capHes := if rev.full360 = 1 then 0 else 2 * segs.length
  let nAct := profRevActivePrefix segs segs.length
  let bandHes := profRevHePrefix nSec segs segs.length
  have hmEq0 : (Sep3 (ProfSurfSlots (surfsPtr + BitVec.ofNat 64 (64 * capCnt)) nAct)
      (ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * capCnt)) (nSec * nAct))
      (ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * capHes)) bandHes) ⋆ Eq mR) m := by
    have h0 : ((ProfSurfSlots (surfsPtr + BitVec.ofNat 64 (64 * capCnt)) nAct ⋆
        ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * capCnt)) (nSec * nAct) ⋆
        ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * capHes)) bandHes) ⋆ Eq mR) m :=
      sep_iff.mpr ⟨mW, mR, hu0, hdj0, hW0, rfl⟩
    unfold Sep3; fperm h0
  obtain ⟨hInpR, hRevR, hBufsR⟩ := hRro mR hRm
  have ⟨loopsPtr, segsPtr, lLpP, lNLp, lSgP, lNSg, hLArrR, hSArrR⟩ := hInpR
  have hL64 : loops.length < 2 ^ 64 := by have := hLArrR.1; omega
  have hS64 : segs.length < 2 ^ 64 := by have := hSArrR.1; omega
  have ⟨hf64, _, htnr, _, _, _, _, _, lfR, lqR, ltnR, _, _, _, _, _⟩ := hRevR
  have ⟨_, _, _, _, _, _, lspR, _, _, _, _, _⟩ := hBufsR
  have ⟨_, hL1, hLMax, hS2, hSMax, hPart, hLpAll⟩ := hInpWf
  have hLpAllO : OpaqueProp (∀ l (hl : l < loops.length), let lp := loops[l]'hl
    (l = 0 → lp.isHole = 0) ∧ (0 < l → lp.isHole = 1) ∧ ProfLoopWf 1 segs lp) := ⟨hLpAll⟩
  clear hLpAll
  have ⟨hBV, hBA, hBH⟩ := profRevPrefix_bounds_pp segs rev hRevWf segs.length
  unfold profMaxSegs at hSMax hLMax
  have hSecB : 1 ≤ nSec ∧ nSec ≤ 4 := by
    dsimp only [nSec]; unfold profRevNumSectors; rcases hRevWf with ⟨hf, h0⟩
    by_cases h1 : rev.full360 = 1
    · simp [h1]
    · have := h0 (by omega); simp [h1]; split <;> omega
  have hNLN := bv64_ofNat_toNat_pp hL64; have hNSN := bv64_ofNat_toNat_pp hS64
  have hfN := bv64_ofNat_toNat_pp hf64; have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h0r : profProdInI64Range 0 := by unfold profProdInI64Range; omega
  have hSecN : (BitVec.ofNat 64 nSec).toNat = nSec := bv64_ofNat_toNat_pp (by omega)
  have lLp := loadVal_sep_right_pp hmEq0 lLpP; have lNL := loadVal_sep_right_pp hmEq0 lNLp
  have lSg := loadVal_sep_right_pp hmEq0 lSgP; have lNS := loadVal_sep_right_pp hmEq0 lNSg
  have lsp := loadVal_sep_right_pp hmEq0 lspR; have lf := loadVal_sep_right_pp hmEq0 lfR
  have lq := loadVal_sep_right_pp hmEq0 lqR; have ltn := loadVal_sep_right_pp hmEq0 ltnR
  unfold Func.wp brep_prof_revolve_emit_bands_body
  fstep_loads6 lLp lNL lSg lNS lsp lf =>
  apply wp_join_group (ts := [i64, i64, i64, i64])
    (P := fun (nsBv, nstBv, sf0, h0, ()) m1 => m = m1 ∧ nsBv = BitVec.ofNat 64 nSec ∧
      nstBv = BitVec.ofNat 64 nSt ∧ sf0 = BitVec.ofNat 64 capCnt ∧ h0 = BitVec.ofNat 64 capHes)
  rotate_left
  · intro Jp hJp; fwp_dsimp; constructor
    · intro hc0; have hf0 : rev.full360 = 0 := by
        have h := congrArg BitVec.toNat (of_decide_eq_true hc0); rwa [hfN] at h
      refine ⟨_, lq, fun Js hJs => ⟨_, ltn, ?_, ?_⟩⟩
      · intro hc1; apply hJs.1; apply hJp; dsimp only [vals, Arg.val, Prod.fst, lift2]
        have hpos := (bv64_ofInt_slt_true_iff_pp h0r htnr).mp hc1
        have hns : BitVec.ofNat 64 rev.qQuads + (1 : BitVec 64) = BitVec.ofNat 64 nSec := by
          change _ + BitVec.ofNat 64 1 = _; rw [bv64_add_eq_ofNat_pp]
          simp [nSec, profRevNumSectors, hf0, hpos]
        refine ⟨rfl, hns, ?_, by simp [capCnt, hf0], ?_⟩
        · rw [hns]; change _ + BitVec.ofNat 64 1 = _; rw [bv64_add_eq_ofNat_pp]
          simp [nSt, nSec, profRevNumStations, hf0]
        · change BitVec.ofNat 64 2 * _ = _; rw [bv64_mul_eq_ofNat_pp]; simp [capHes, hf0]
      · intro hc1; apply hJs.1; apply hJp; dsimp only [vals, Arg.val, Prod.fst, lift2]
        have hle := (bv64_ofInt_slt_false_iff_pp h0r htnr).mp hc1
        have hns : BitVec.ofNat 64 rev.qQuads = BitVec.ofNat 64 nSec := by
          simp [nSec, profRevNumSectors, hf0, show ¬ (0 < rev.tNum) by omega]
        refine ⟨rfl, hns, ?_, by simp [capCnt, hf0], ?_⟩
        · rw [hns]; change _ + BitVec.ofNat 64 1 = _; rw [bv64_add_eq_ofNat_pp]
          simp [nSt, nSec, profRevNumStations, hf0]
        · change BitVec.ofNat 64 2 * _ = _; rw [bv64_mul_eq_ofNat_pp]; simp [capHes, hf0]
    · intro hc0; apply hJp; have hf1 : rev.full360 = 1 := by
        have hne : rev.full360 ≠ 0 := fun h => of_decide_eq_false hc0 (by simp [h])
        have := hRevWf.1; omega
      exact ⟨rfl, by simp [nSec, profRevNumSectors, hf1], by simp [nSt, profRevNumStations, hf1],
        by simp [capCnt, hf1], by simp [capHes, hf1]⟩
  rintro _Jp ⟨nsBv, nstBv, sf0, h0, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hmL0 : (Sep3 (bandSfL surfsPtr loops segs rev 0) (bandFaL facesPtr loops segs rev 0)
      (bandHeL hesPtr loops segs rev 0) ⋆ Eq mR) m := by
    unfold bandSfL bandFaL bandHeL; dsimp only
    simp only [List.take_zero, List.map_nil, List.sum_nil, List.flatMap_nil, profRevActivePrefix,
      profRevHePrefix, Nat.mul_zero, Nat.add_zero, Nat.sub_zero, ProfSurfArrayAt, ProfFaceArrayAt,
      ProfHeArrayAt, emp_sep]; exact hmEq0
  clear hm0 hmEq0 lLp lNL lSg lNS lsp lf lq ltn lLpP lNLp lSgP lNSg lspR lfR lqR ltnR
  sym =>
    fsteps_nogrp; ftactic =>
    floop_inv
      (inv := fun (sfL, hL, vL, lBv, ()) ml => lBv.toNat ≤ loops.length ∧
        let cur := ((loops.take lBv.toNat).map ProfLoopModel.segCount).sum
        sfL = BitVec.ofNat 64 (capCnt + profRevActivePrefix segs cur) ∧
        hL = BitVec.ofNat 64 (capHes + profRevHePrefix nSec segs cur) ∧
        vL = BitVec.ofNat 64 (profRevVertPrefix nSt segs cur) ∧
        (Sep3 (bandSfL surfsPtr loops segs rev lBv.toNat)
          (bandFaL facesPtr loops segs rev lBv.toNat)
          (bandHeL hesPtr loops segs rev lBv.toNat) ⋆ Eq mR) ml)
      (μ := fun (_, _, _, lBv, ()) => loops.length - lBv.toNat)
    · fjump; refine ⟨by omega, by rw [h0N]; simp [profRevActivePrefix],
        by rw [h0N]; simp [profRevHePrefix], by rw [h0N]; rfl, by rw [h0N]; exact hmL0⟩
    · rename_i ml ih hlLe hsfL hhL hvL hInvL
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hlLt : lBv.toNat < loops.length := by have := Nat.mod_eq_of_lt hL64; omega
            let lp := loops[lBv.toNat]'hlLt
            have hLpWf := (hLpAllO.val lBv.toNat hlLt).2.2
            have hPG := profLoopsPartition_getElem loops 0 segs.length hPart lBv.toNat hlLt
            have hCurEq : ((loops.take lBv.toNat).map ProfLoopModel.segCount).sum = lp.segStart :=
              by dsimp only [lp]; omega
            have hCurNext : ((loops.take (lBv.toNat + 1)).map ProfLoopModel.segCount).sum =
                lp.segStart + lp.segCount := by
              rw [List.take_succ_eq_append_getElem hlLt, List.map_append, List.sum_append]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
              exact congrArg (· + lp.segCount) hCurEq
            have hStCnt : lp.segStart + lp.segCount ≤ segs.length := hPG.2.1
            rcases loopRoArr_at_bv_pp (profLoopRoArr_lift_eq hInvL hLArrR) lBv hlLt with
              ⟨hst64, hcnt64, _, _, lst, lcnt, _, _⟩
            have hstN := bv64_ofNat_toNat_pp hst64; have hcntN := bv64_ofNat_toNat_pp hcnt64
            fstep_loads2 lst lcnt =>
            apply wp_call_of_spec; apply hHeSpan
            dsimp only [vals, Arg.val, brepProfRevolveLoopHeSpanSpec]
            refine ⟨segs, hSMax, by rw [hstN, hcntN]; exact hStCnt, by rw [hSecN]; exact hSecB.2,
              profSegRoArr_lift_eq hInvL hSArrR, ?_⟩
            rw [hstN, hcntN, hSecN]
            have hSpanMo := (profRevPrefix_mono_pp nSt segs
              (by omega : lp.segStart ≤ lp.segStart + lp.segCount)).2.2 nSec
            have hLoopEndEq : hL + BitVec.ofNat 64 (profRevHePrefix nSec segs
                (lp.segStart + lp.segCount) - profRevHePrefix nSec segs lp.segStart) =
                BitVec.ofNat 64 (capHes + profRevHePrefix nSec segs (lp.segStart + lp.segCount)) :=
              by rw [hhL, hCurEq, bv64_add_eq_ofNat_pp]; congr 1; omega
            sym =>
              fsteps_nogrp; ftactic =>
              floop_inv
                (inv := fun (sfJ, hJ, vJ, jBv, ()) ml2 => jBv.toNat ≤ lp.segCount ∧
                  sfJ = BitVec.ofNat 64 (capCnt + profRevActivePrefix segs
                    (lp.segStart + jBv.toNat)) ∧
                  hJ = BitVec.ofNat 64 (capHes + profRevHePrefix nSec segs
                    (lp.segStart + jBv.toNat)) ∧
                  vJ = BitVec.ofNat 64 (profRevVertPrefix nSt segs (lp.segStart + jBv.toNat)) ∧
                  (Sep3 (bandSfJ surfsPtr segs rev lp.segStart jBv.toNat)
                    (bandFaJ facesPtr loops segs rev lBv.toNat lp jBv.toNat)
                    (bandHeJ hesPtr loops segs rev lBv.toNat lp jBv.toNat) ⋆ Eq mR) ml2)
                (μ := fun (_, _, _, jBv, ()) => lp.segCount - jBv.toNat)
              · fjump; refine ⟨by omega, by rw [h0N, Nat.add_zero, ← hCurEq]; exact hsfL,
                  by rw [h0N, Nat.add_zero, ← hCurEq]; exact hhL,
                  by rw [h0N, Nat.add_zero, ← hCurEq]; exact hvL, ?_⟩
                unfold bandSfJ bandFaJ bandHeJ; rw [h0N]
                simp only [List.range_zero, List.flatMap_nil, List.append_nil, Nat.add_zero]
                unfold bandSfL bandFaL bandHeL at hInvL; rw [hCurEq] at hInvL; exact hInvL
              · rename_i ml2 ih2 hjLe hsfJ hhJ hvJ hInvJ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hjLt : jBv.toNat < lp.segCount := by
                        have := Nat.mod_eq_of_lt hcnt64; dsimp only [lp] at *; omega
                      have hj1N := bv64_add1_toNat_pp (x := jBv) (by omega)
                      have hSAddN : (BitVec.ofNat 64 lp.segStart + jBv).toNat =
                          lp.segStart + jBv.toNat := by
                        rw [bv64_add_toNat_pp (by rw [hstN]; omega), hstN]
                      have hSLt : lp.segStart + jBv.toNat < segs.length := by omega
                      let sIdx := lp.segStart + jBv.toNat; let curS := segs[sIdx]'hSLt
                      have hCurD : segs.getD sIdx default = curS := list_getD_eq_pp segs _ hSLt
                      have hCurWf : ProfSegWf 1 curS := by
                        rw [← hCurD]; exact (hLpWf.2.2.2.2.2.2.1 jBv.toNat hjLt).1
                      have hCurRo : ProfSegRoAt (segsPtr + (BitVec.ofNat 64 lp.segStart + jBv) *
                          (64 : BitVec 64)) curS ml2 := by
                        simpa only [curS, sIdx, hSAddN] using segRoArr_at_bv_pp
                          (profSegRoArr_lift_eq hInvJ hSArrR) (BitVec.ofNat 64 lp.segStart + jBv)
                          (by rw [hSAddN]; exact hSLt)
                      rcases hCurRo with ⟨_, hx0r, _, hx1r, _, _, _, _, _, lx0, _, lx1, _, _, _, _⟩
                      let sPrev := profLoopPrevIdx lp.segStart lp.segCount jBv.toNat
                      let sNext := profLoopNextIdx lp.segStart lp.segCount jBv.toNat
                      apply wp_join_group (ts := [i64]) (P := fun (jpBv, ()) m3 => ml2 = m3 ∧
                        jpBv.toNat = if jBv.toNat = 0 then lp.segCount - 1 else jBv.toNat - 1)
                      rotate_left
                      · intro Jp hJp; fwp_dsimp; constructor
                        · intro hc; exact hJp _ _ ⟨rfl, (profLoop_jp_cases hcntN hjLt).1
                            (of_decide_eq_true hc)⟩
                        · intro hc; exact hJp _ _ ⟨rfl, (profLoop_jp_cases hcntN hjLt).2
                            (of_decide_eq_false hc)⟩
                      rintro _Jp ⟨jpBv, ⟨⟩⟩ m3 ⟨rfl, hJpN⟩
                      have hSpN : (BitVec.ofNat 64 lp.segStart + jpBv).toNat = sPrev := by
                        rw [bv64_add_toNat_pp (by rw [hstN]; split at hJpN <;> omega), hstN, hJpN]
                        rfl
                      fstep_loads2 lx0 lx1 =>
                      apply wp_join_group (ts := [i64]) (P := fun (vsBv, ()) m5 => ml2 = m5 ∧
                        vsBv = BitVec.ofNat 64 (profRevVertStride nSt curS))
                      rotate_left
                      · intro Jvs hJvs; fwp_dsimp; constructor
                        · intro hc; have h0 := (bv64_ofInt_eq_zero_iff_pp hx0r).mp
                            (of_decide_eq_true hc)
                          exact hJvs _ _ ⟨rfl, by unfold profRevVertStride; simp [h0]⟩
                        · intro hc; have hn0 : curS.x0 ≠ 0 := fun h =>
                            of_decide_eq_false hc ((bv64_ofInt_eq_zero_iff_pp hx0r).mpr h)
                          exact hJvs _ _ ⟨rfl, by unfold profRevVertStride; simp [hn0]⟩
                      rintro _Jvs ⟨vsBv, ⟨⟩⟩ m5 ⟨rfl, rfl⟩
                      apply wp_join_group (ts := [i64]) (P := fun (vnBv, ()) m5 => ml2 = m5 ∧
                        vnBv = BitVec.ofNat 64 (profRevVertPrefix nSt segs sNext))
                      rotate_left
                      · intro Jvn hJvn; fwp_dsimp; constructor
                        · intro hc; have heq : jBv.toNat + 1 = lp.segCount := by
                            have h := congrArg BitVec.toNat (of_decide_eq_true hc)
                            rwa [hj1N, hcntN] at h
                          exact hJvn _ _ ⟨rfl, by rw [hvL, hCurEq]; dsimp only [sNext]
                                                  unfold profLoopNextIdx
                                                  simp only [heq, ite_true, Nat.add_zero]⟩
                        · intro hc; have hne : jBv.toNat + 1 ≠ lp.segCount := fun h =>
                            of_decide_eq_false hc (BitVec.eq_of_toNat_eq (by rw [hj1N, hcntN, h]))
                          exact hJvn _ _ ⟨rfl, by rw [hvJ, bv64_add_eq_ofNat_pp]; dsimp only [sNext]
                                                  unfold profLoopNextIdx; simp only [hne, ite_false]
                                                  rw [show lp.segStart + (jBv.toNat + 1) = sIdx + 1
                                                    by omega]; simp only [profRevVertPrefix, hCurD]
                                                  rfl⟩
                      rintro _Jvn ⟨vnBv, ⟨⟩⟩ m5 ⟨rfl, rfl⟩
                      apply wp_join_group (ts := [i64, i64])
                        (P := fun (sf', h', ()) m5 =>
                          sf' = BitVec.ofNat 64 (capCnt + profRevActivePrefix segs (sIdx + 1)) ∧
                          h' = BitVec.ofNat 64 (capHes + profRevHePrefix nSec segs (sIdx + 1)) ∧
                          (Sep3 (bandSfJ surfsPtr segs rev lp.segStart (jBv.toNat + 1))
                            (bandFaJ facesPtr loops segs rev lBv.toNat lp (jBv.toNat + 1))
                            (bandHeJ hesPtr loops segs rev lBv.toNat lp (jBv.toNat + 1)) ⋆
                            Eq mR) m5)
                      rotate_left
                      · intro Jact hJact; sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hOrNe : (BitVec.ofInt 64 curS.x0 ||| BitVec.ofInt 64 curS.x1) ≠
                                  0#64 := by assumption
                              have hAct1 : profRevSegActive curS = 1 := by
                                unfold profRevSegActive
                                have hNe : ¬ (curS.x0 = 0 ∧ curS.x1 = 0) := fun ⟨h0, h1⟩ => hOrNe
                                  ((bv64_or_eq_zero_iff_pp _ _).mpr
                                    ⟨(bv64_ofInt_eq_zero_iff_pp hx0r).mpr h0,
                                     (bv64_ofInt_eq_zero_iff_pp hx1r).mpr h1⟩)
                                simp only [hNe, ite_false]
                              apply wp_call_of_spec; apply hClassify
                              dsimp only [vals, Arg.val, brepProfRevolveClassifySegSpec]
                              refine ⟨curS, _, hCurWf, Or.inr ⟨hAct1, band_classify_pull_pp hSMax
                                hRevWf hSLt hAct1 hsfJ hInvJ⟩, fun mH hH => by
                                  unfold bandClsHold Hold at hH
                                  have hE : (_ ⋆ Eq mR) mH := Eq.mp (congrFun (by sep_perm!) mH) hH
                                  simpa only [curS, sIdx, hSAddN] using segRoArr_at_bv_pp
                                    (profSegRoArr_lift_eq hE hSArrR)
                                    (BitVec.ofNat 64 lp.segStart + jBv)
                                    (by rw [hSAddN]; exact hSLt),
                                fun _ mSf _ _ hOkSf => ?_⟩
                              have hmSf := band_classify_put_pp hSMax hRevWf hSLt hAct1 hsfJ
                                (hOkSf hAct1)
                              have hsPLt : sPrev < segs.length := by
                                dsimp only [sPrev]; unfold profLoopPrevIdx; split <;> omega
                              let segP := segs[sPrev]'hsPLt
                              have hPD : segs.getD sPrev default = segP :=
                                list_getD_eq_pp segs _ hsPLt
                              have ⟨_, hpx0r, _, _, _, _, _, _, _, lpx0, _, _, _, _, _, _⟩ :
                                  ProfSegRoAt (segsPtr + (BitVec.ofNat 64 lp.segStart + jpBv) *
                                    (64 : BitVec 64)) segP mSf := by
                                simpa only [segP, hSpN] using segRoArr_at_bv_pp
                                  (profSegRoArr_lift_eq hmSf hSArrR)
                                  (BitVec.ofNat 64 lp.segStart + jpBv) (by rw [hSpN]; exact hsPLt)
                              have hPN := band_prev_next_ok (rev := rev) hLpWf hjLt
                              dsimp only at hPN; rw [hCurD, hPD] at hPN
                              sym => fsteps_nogrp; ftactic =>
                              apply wp_join_group (ts := [i64]) (P := fun (hcBv, ()) m6 =>
                                mSf = m6 ∧ hcBv = BitVec.ofNat 64 (profRevSegHeCnt curS))
                              rotate_left
                              · intro Jhc hJhc; fwp_dsimp; constructor
                                · intro hc1; exact hJhc _ _ ⟨rfl, profRevSegHeCnt_bv_3l hx0r hx1r
                                    hOrNe (of_decide_eq_true hc1)⟩
                                · intro hc1 Js hJs; constructor
                                  · intro hc2; apply hJs.1; exact hJhc _ _ ⟨rfl,
                                      profRevSegHeCnt_bv_3r hx0r hx1r hOrNe (of_decide_eq_true hc2)⟩
                                  · intro hc2; apply hJs.1; exact hJhc _ _ ⟨rfl,
                                      profRevSegHeCnt_bv_4 hx0r hx1r (of_decide_eq_false hc1)
                                        (of_decide_eq_false hc2)⟩
                              rintro _Jhc ⟨hcBv, ⟨⟩⟩ m6 ⟨rfl, rfl⟩
                              apply wp_join_group (ts := [i64]) (P := fun (hcpBv, ()) m6 =>
                                mSf = m6 ∧ hcpBv = BitVec.ofNat 64 (if segP.x0 = 0 then 3 else 4))
                              rotate_left
                              · intro Jhp hJhp; fwp_dsimp; refine ⟨_, lpx0, ?_, ?_⟩
                                · intro hc1; have h0 := (bv64_ofInt_eq_zero_iff_pp hpx0r).mp
                                    (of_decide_eq_true hc1)
                                  exact hJhp _ _ ⟨rfl, by simp [h0]⟩
                                · intro hc1; have hn0 : segP.x0 ≠ 0 := fun h =>
                                    of_decide_eq_false hc1 ((bv64_ofInt_eq_zero_iff_pp hpx0r).mpr h)
                                  exact hJhp _ _ ⟨rfl, by simp [hn0]⟩
                              rintro _Jhp ⟨hcpBv, ⟨⟩⟩ m6 ⟨rfl, rfl⟩
                              let hPrev := if curS.x0 = 0 then 0
                                else profRevSegHeBase rev segs sPrev
                              apply wp_join_group (ts := [i64]) (P := fun (hpsBv, ()) m6 =>
                                mSf = m6 ∧ hpsBv = BitVec.ofNat 64 hPrev)
                              rotate_left
                              · intro Jhps hJhps; fwp_dsimp; constructor
                                · intro hc1; have hr0 : curS.x0 ≠ 0 := fun h =>
                                    of_decide_eq_true hc1 ((bv64_ofInt_eq_zero_iff_pp hx0r).mpr h)
                                  have hHcp := (hPN.1 hr0).1; intro Js hJs; constructor
                                  · intro hc2; apply hJs.1; apply hJhps
                                    have hj0 : 0 < jBv.toNat := of_decide_eq_true hc2
                                    refine ⟨rfl, ?_⟩
                                    rw [hhJ, ← hHcp, bv64_mul_eq_ofNat_pp, (hPN.1 hr0).2.1 hj0,
                                      ← Nat.add_assoc,
                                      bv64_sub_ofNat_pp (by dsimp only [nSec]; omega)
                                        (by dsimp only [capHes, nSec]
                                            have := (profRevPrefix_mono_pp nSt segs
                                              (by omega : sIdx ≤ segs.length)).2.2
                                              (profRevNumSectors rev)
                                            dsimp only [sIdx, lp] at this
                                            rw [(hPN.1 hr0).2.1 hj0] at this; split <;> omega),
                                      Nat.add_sub_cancel]; dsimp only [hPrev]; simp [hr0]; rfl
                                  · intro hc2; apply hJs.1; apply hJhps
                                    have hj0 : jBv.toNat = 0 := by
                                      have := of_decide_eq_false hc2; change ¬ 0 < _ at this; omega
                                    refine ⟨rfl, ?_⟩
                                    rw [hLoopEndEq, ← hHcp, bv64_mul_eq_ofNat_pp,
                                      (hPN.1 hr0).2.2 hj0, ← Nat.add_assoc,
                                      bv64_sub_ofNat_pp (by dsimp only [nSec]; omega)
                                        (by dsimp only [capHes, nSec]
                                            have := (profRevPrefix_mono_pp nSt segs hStCnt).2.2
                                              (profRevNumSectors rev)
                                            dsimp only [lp] at this
                                            rw [(hPN.1 hr0).2.2 hj0] at this; split <;> omega),
                                      Nat.add_sub_cancel]; dsimp only [hPrev]; simp [hr0]; rfl
                                · intro hc1; apply hJhps
                                  have hr0 : curS.x0 = 0 := (bv64_ofInt_eq_zero_iff_pp hx0r).mp
                                    (Classical.byContradiction fun h => of_decide_eq_false hc1 h)
                                  exact ⟨rfl, by dsimp only [hPrev]; simp [hr0]⟩
                              rintro _Jhps ⟨hpsBv, ⟨⟩⟩ m6 ⟨rfl, rfl⟩
                              apply wp_join_group (ts := [i64]) (P := fun (hnsBv, ()) m6 =>
                                mSf = m6 ∧
                                hnsBv = BitVec.ofNat 64 (profRevSegHeBase rev segs sNext))
                              rotate_left
                              · intro Jhns hJhns; fwp_dsimp; constructor
                                · intro hc1; have hlt : jBv.toNat + 1 < lp.segCount := by
                                    have := of_decide_eq_true hc1; rwa [hj1N, hcntN] at this
                                  exact hJhns _ _ ⟨rfl, by rw [hhJ, bv64_mul_eq_ofNat_pp,
                                    bv64_add_eq_ofNat_pp, Nat.add_assoc, ← hPN.2.2.1 hlt]; rfl⟩
                                · intro hc1; have heq : jBv.toNat + 1 = lp.segCount := by
                                    have := of_decide_eq_false hc1
                                    change ¬ (jBv + (1 : BitVec 64)).toNat <
                                      (BitVec.ofNat 64 lp.segCount).toNat at this
                                    rw [hj1N, hcntN] at this; dsimp only [lp] at hjLt this ⊢; omega
                                  exact hJhns _ _ ⟨rfl, by rw [hhL, hCurEq]; unfold profRevSegHeBase
                                                           dsimp only [sNext]; rw [hPN.2.2.2 heq]⟩
                              rintro _Jhns ⟨hnsBv, ⟨⟩⟩ m6 ⟨rfl, rfl⟩
                              sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hEmitSeg
                              dsimp only [vals, Arg.val, lift2, brepProfRevolveEmitBandSegSpec]
                              have hMV := (profRevPrefix_mono_pp nSt segs
                                (by omega : sIdx ≤ segs.length)).1
                              have hsNLt : sNext < segs.length := by
                                dsimp only [sNext]; unfold profLoopNextIdx; split <;> omega
                              have hMVN := (profRevPrefix_mono_pp nSt segs
                                (by omega : sNext ≤ segs.length)).1
                              have hMoA0 := (profRevPrefix_mono_pp nSt segs
                                (by omega : sIdx ≤ segs.length)).2.1
                              dsimp only [nSt, sIdx, sNext, lp] at hMV hMVN hMoA0
                              have hHB : ∀ x, x ≤ segs.length →
                                  profRevSegHeBase rev segs x < 2 ^ 21 := fun x hx => by
                                unfold profRevSegHeBase; dsimp only
                                have := (profRevPrefix_mono_pp nSt segs hx).2.2
                                  (profRevNumSectors rev); split <;> omega
                              have hBn := hHB sNext (by omega)
                              have hBc : profRevSegHeBase rev segs sIdx < 2 ^ 22 := by
                                have := hHB sIdx (by omega); omega
                              have hBp : hPrev < 2 ^ 21 := by
                                dsimp only [hPrev]; split
                                · omega
                                · exact hHB sPrev (by omega)
                              refine ⟨loops, segs, rev, vertsPtr, surfsPtr, facesPtr, hesPtr,
                                vCap, sCap, fCap, hCap, lBv.toNat, jBv.toNat, _, hInpWf, hRevWf,
                                hlLt, hjLt, by rw [hCurD]; exact hAct1,
                                by have h := bv64_pack2_eq (x := lBv.toNat) (y := jBv.toNat)
                                     (by omega) (by omega)
                                   rw [bv64_ofNat_toNat_eq_pp, bv64_ofNat_toNat_eq_pp] at h
                                   exact h,
                                by rw [hsfJ, hvJ]; dsimp only [capCnt, nSt, sIdx, sNext, lp]
                                   exact bv64_pack3_eq (s1 := 19) (s2 := 38) (by omega) (by omega)
                                     (by omega) (by omega) (by split <;> omega),
                                by rw [hhJ]; dsimp only [capHes, nSec, sIdx, sPrev, sNext, lp,
                                     hPrev] at hBn hBp hBc ⊢
                                   rw [hCurD]; unfold profRevSegHeBase at hBn hBp hBc ⊢
                                   dsimp only at hBn hBp hBc ⊢
                                   exact bv64_pack3_eq (s1 := 21) (s2 := 42) (by omega) (by omega)
                                     hBn hBp hBc,
                                band_seg_split_pp hSLt hAct1 hmSf, fun mH hH => by
                                  unfold bandSegHold Hold at hH
                                  have hE : (_ ⋆ Eq mR) mH := Eq.mp (congrFun (by sep_perm!) mH) hH
                                  exact ⟨profInputRo_lift_eq hE hInpR,
                                    profRevolveParamsRo_lift_eq hE hRevR,
                                    profOutBufsRo_lift_eq hE hBufsR⟩,
                                fun mSeg hmSeg => ?_⟩
                              sym => fsteps_nogrp; ftactic =>
                              have hAStep : profRevActivePrefix segs (sIdx + 1) =
                                  profRevActivePrefix segs sIdx + 1 := by
                                simp only [profRevActivePrefix, hCurD, hAct1]
                              have hHStep : profRevHePrefix nSec segs (sIdx + 1) =
                                  profRevHePrefix nSec segs sIdx + nSec * profRevSegHeCnt curS := by
                                simp only [profRevHePrefix, hCurD]
                              exact ⟨by rw [hsfJ, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                                  bv64_add_eq_ofNat_pp, Nat.add_assoc, ← hAStep],
                                by rw [hhJ, bv64_mul_eq_ofNat_pp, bv64_add_eq_ofNat_pp, hHStep]
                                   congr 1; dsimp only [sIdx]; omega,
                                band_seg_join_pp hPart hlLe hCurEq hSLt hAct1 hmSeg⟩
                          · ftactic =>
                              have ⟨h0b, h1b⟩ := (bv64_or_eq_zero_iff_pp
                                (BitVec.ofInt 64 curS.x0) (BitVec.ofInt 64 curS.x1)).mp
                                (by assumption)
                              have ⟨hAS, hHS, hM⟩ := band_inactive_step_pp hSLt
                                ((bv64_ofInt_eq_zero_iff_pp hx0r).mp h0b)
                                ((bv64_ofInt_eq_zero_iff_pp hx1r).mp h1b) hInvJ
                              exact ⟨by rw [hAS]; exact hsfJ, by rw [hHS]; exact hhJ, hM⟩
                      rintro _Jact ⟨sf', h', ⟨⟩⟩ m5 ⟨hsf', hh', hInv'⟩
                      have hvN : vJ + BitVec.ofNat 64 (profRevVertStride nSt curS) =
                          BitVec.ofNat 64 (profRevVertPrefix nSt segs
                            (lp.segStart + (jBv.toNat + 1))) := by
                        rw [hvJ, bv64_add_eq_ofNat_pp,
                          show lp.segStart + (jBv.toNat + 1) = sIdx + 1 by omega]
                        simp only [profRevVertPrefix, hCurD]; rfl
                      have hEqS : lp.segStart + (jBv.toNat + 1) = sIdx + 1 := by omega
                      sym =>
                        fsteps_nogrp
                        · ftactic => omega
                        · ftactic => rw [hj1N, hEqS]; exact ⟨by omega, hsf', hh',
                            by rw [← hEqS]; exact hvN, hInv'⟩
                  · ftactic =>
                      have hl1N := bv64_add1_toNat_pp (x := lBv) (by omega); rw [hl1N]; omega
                  · ftactic =>
                      have hjEnd : jBv.toNat = lp.segCount := by
                        have := Nat.mod_eq_of_lt hcnt64; dsimp only [lp] at *; omega
                      have hl1N := bv64_add1_toNat_pp (x := lBv) (by omega)
                      rw [hjEnd, ← hCurNext] at hsfJ hhJ hvJ; rw [hjEnd] at hInvJ
                      have hInvNext : (Sep3 (bandSfL surfsPtr loops segs rev (lBv.toNat + 1))
                          (bandFaL facesPtr loops segs rev (lBv.toNat + 1))
                          (bandHeL hesPtr loops segs rev (lBv.toNat + 1)) ⋆ Eq mR) ml2 := by
                        unfold bandSfL bandFaL bandHeL; rw [hCurNext]
                        rw [List.take_succ_eq_append_getElem hlLt, List.flatMap_append,
                          List.flatMap_cons, List.flatMap_nil, List.append_nil,
                          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                        exact hInvJ
                      rw [hl1N]; exact ⟨by omega, hsfJ, hhJ, hvJ, hInvNext⟩
        · ftactic =>
            have hlEnd : lBv.toNat = loops.length := by have := Nat.mod_eq_of_lt hL64; omega
            rw [hlEnd] at hInvL; exact band_emit_finish hPart hRm hInvL
/-! ## 5. `brep_prof_produce_revolve_wp` (`13`) -/
private abbrev revOutTail (cntPtr vertsPtr surfsPtr facesPtr hesPtr : BitVec 64)
    (vCap sCap fCap hCap : Nat) (cnt : ProfCountsModel) (mR : Mem 64) : Mem 64 → Prop :=
  ProfCountsAt cntPtr cnt ⋆
  ProfVert3Slots (vertsPtr + BitVec.ofNat 64 (32 * cnt.nVerts)) (vCap - cnt.nVerts) ⋆
  ProfSurfSlots (surfsPtr + BitVec.ofNat 64 (64 * cnt.nSurfs)) (sCap - cnt.nSurfs) ⋆
  ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * cnt.nFaces)) (fCap - cnt.nFaces) ⋆
  ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * cnt.nHes)) (hCap - cnt.nHes) ⋆ Eq mR
private theorem produce_revolve_finish_pp {cP vP sP fP hP : BitVec 64} {vC sC fC hC : Nat}
    {ls : List ProfLoopModel} {ss : List ProfSegModel} {r : ProfRevolveParamsModel}
    {mR m4 : Mem 64} {R : Mem 64 → Prop} (hPart : profLoopsPartition ls 0 ss.length) (hRm : R mR)
    (hm4 : let cnt := profRevCounts ls.length ss r; let cc := if r.full360 = 1 then 0 else 2
      let ch := if r.full360 = 1 then 0 else 2 * ss.length
      (ProfSurfArrayAt (sP + BitVec.ofNat 64 (64 * cc))
          (ss.flatMap fun s => if profRevSegActive s = 0 then [] else [profRevClassifySeg s]) ⋆
       ProfFaceArrayAt (fP + BitVec.ofNat 64 (32 * cc)) ((profRevFaces ls ss r).drop cc) ⋆
       ProfHeArrayAt (hP + BitVec.ofNat 64 (64 * ch)) (profRevBandHes ls ss r) ⋆
       Hold (ProfVert3ArrayAt vP (profRevVerts ss r) ⋆
         ProfSurfArrayAt sP (if r.full360 = 1 then []
           else [profRevStartCapSurf r, profRevEndCapSurf r]) ⋆
         ProfFaceArrayAt fP (if r.full360 = 1 then []
           else [⟨0, 0, ls.length, profPackOriginTag profTagCap0 0 0⟩,
                 ⟨1, ss.length, ls.length, profPackOriginTag profTagCap1 0 0⟩]) ⋆
         ProfHeArrayAt hP (profRevCapHes ls ss r) ⋆ revOutTail cP vP sP fP hP vC sC fC hC cnt mR))
      m4) :
    (ProfCountsAt cP (profRevCounts ls.length ss r) ⋆ ProfOutWritten vP sP fP hP vC sC fC hC
      (profRevVerts ss r) (profRevSurfs ss r) (profRevFaces ls ss r) (profRevHes ls ss r) ⋆
      R) m4 := by
  let cnt := profRevCounts ls.length ss r; let cc := if r.full360 = 1 then 0 else 2
  have hVL : (profRevVerts ss r).length = cnt.nVerts := by
    have h := profRevVerts_take_len_pp ss r ss.length (Nat.le_refl _); rwa [List.take_length] at h
  have hCSL : (if r.full360 = 1 then ([] : List ProfSurfModel)
      else [profRevStartCapSurf r, profRevEndCapSurf r]).length = cc := by
    dsimp only [cc]; split <;> rfl
  have hBSL : (ss.flatMap fun s => if profRevSegActive s = 0 then []
      else [profRevClassifySeg s]).length = profRevActivePrefix ss ss.length := by
    have h := profRevBandSurfs_take_len ss ss.length (Nat.le_refl _); rwa [List.take_length] at h
  have hCFL : (if r.full360 = 1 then ([] : List ProfFaceModel)
      else [⟨0, 0, ls.length, profPackOriginTag profTagCap0 0 0⟩,
            ⟨1, ss.length, ls.length, profPackOriginTag profTagCap1 0 0⟩]).length = cc := by
    dsimp only [cc]; split <;> rfl
  have hSL : (profRevSurfs ss r).length = cnt.nSurfs := by
    unfold profRevSurfs; rw [List.length_append, hCSL, hBSL]; rfl
  have hFL : (profRevFaces ls ss r).length = cnt.nFaces := by
    have hBL := profRevBandFaces_loop_len ls ss r hPart ls.length (Nat.le_refl _)
    rw [List.take_length, (profLoopsPartition_sum ls 0 ss.length hPart).2, Nat.sub_zero] at hBL
    unfold profRevFaces; rw [List.length_append, hCFL, hBL]; rfl
  have hCHL : (profRevCapHes ls ss r).length = (if r.full360 = 1 then 0 else 2 * ss.length) := by
    unfold profRevCapHes; by_cases h1 : r.full360 = 1
    · simp [h1]
    · simp only [h1, ite_false, List.length_append]
      rw [profRevCap_len_pp ls ls.length (Nat.le_refl _),
        profRevCap_len_pp ls ls.length (Nat.le_refl _), List.take_length]
      have := (profLoopsPartition_sum ls 0 ss.length hPart).2; omega
  have hHL : (profRevHes ls ss r).length = cnt.nHes := profRevHes_length hPart r
  have hFD : profRevFaces ls ss r = (if r.full360 = 1 then []
      else [⟨0, 0, ls.length, profPackOriginTag profTagCap0 0 0⟩,
            ⟨1, ss.length, ls.length, profPackOriginTag profTagCap1 0 0⟩]) ++
      (profRevFaces ls ss r).drop cc := by
    unfold profRevFaces
    rw [List.drop_append_of_le_length (by rw [hCFL]; exact Nat.le_refl _),
      List.drop_eq_nil_of_le (by rw [hCFL]; exact Nat.le_refl _), List.nil_append]
  unfold ProfOutWritten; rw [hVL, hSL, hFL, hHL]; unfold profRevSurfs profRevHes
  rw [hFD, profSurfArrayAt_append, profFaceArrayAt_append, profHeArrayAt_append, hCSL, hCFL, hCHL]
  dsimp only [revOutTail, cnt, cc] at hm4 ⊢; unfold Hold at hm4
  exact sep_eq_to_pred_pp hRm (Eq.mp (congrFun (by sep_perm!) m4) hm4)
public theorem brep_prof_produce_revolve_wp (Γ : Env)
    (hMeas : Γ.Has "brep_prof_revolve_measure" brepProfRevolveMeasureSpec)
    (hVerts : Γ.Has "brep_prof_revolve_emit_verts" brepProfRevolveEmitVertsSpec)
    (hCaps : Γ.Has "brep_prof_revolve_emit_caps" brepProfRevolveEmitCapsSpec)
    (hBands : Γ.Has "brep_prof_revolve_emit_bands" brepProfRevolveEmitBandsSpec) :
    ∀ xs m Q X, brepProfProduceRevolveSpec xs m Q X →
      Func.wp Γ brep_prof_produce_revolve.body xs m Q X := by
  dsimp [brep_prof_produce_revolve]
  rintro ⟨inpPtr, revPtr, bufsPtr, cntPtr, ⟨⟩⟩ m Q X
    ⟨loops, segs, rev, vertsPtr, surfsPtr, facesPtr, hesPtr, vCap, sCap, fCap, hCap, R,
     hm0, hRro, hQ⟩
  obtain ⟨mW, mR, hu0, hdj0, hW0, hRm⟩ := sep_iff.mp hm0
  have hmEq0 : (ProfCountsSlot cntPtr ⋆
      Hold (ProfOutMem vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap ⋆ Eq mR)) m := by
    have h0 : ((ProfCountsSlot cntPtr ⋆
        ProfOutMem vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap) ⋆ Eq mR) m :=
      sep_iff.mpr ⟨mW, mR, hu0, hdj0, hW0, rfl⟩
    unfold Hold; exact Eq.mp (congrFun (by sep_perm!) m) h0
  obtain ⟨hInpR, hRevR, hBufsR⟩ := hRro mR hRm
  rcases hBufsR with ⟨hvC64, hsC64, hfC64, hhC64, lvpR, lvCR, lspR, lsCR, lfpR, lfCR, lhpR, lhCR⟩
  have hQ0 : OpaqueProp (∀ (rc : BitVec 64) m',
      let cnt := profRevCounts loops.length segs rev
      let valid := ProfInputWf 1 loops segs ∧ ProfRevolveParamsWf rev
      let capOk := cnt.nVerts ≤ vCap ∧ cnt.nSurfs ≤ sCap ∧ cnt.nFaces ≤ fCap ∧ cnt.nHes ≤ hCap
      (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ (valid ∧ capOk)) →
      (rc = 5#64 ↔ (valid ∧ ¬ capOk)) → (rc = 6#64 ↔ ¬ valid) →
      (rc = 1#64 → (ProfCountsAt cntPtr cnt ⋆ ProfOutWritten vertsPtr surfsPtr facesPtr hesPtr
        vCap sCap fCap hCap (profRevVerts segs rev) (profRevSurfs segs rev)
        (profRevFaces loops segs rev) (profRevHes loops segs rev) ⋆ R) m') →
      (rc = 5#64 → (ProfCountsAt cntPtr cnt ⋆
        ProfOutMem vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap ⋆ R) m') →
      (rc = 6#64 → (ProfCountsSlot cntPtr ⋆
        ProfOutMem vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap ⋆ R) m') →
      Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  unfold Func.wp brep_prof_produce_revolve_body
  sym =>
    fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMeas
    dsimp only [vals, Arg.val, brepProfRevolveMeasureSpec]
    refine ⟨loops, segs, rev, _, hmEq0, fun mH hH => by
      unfold Hold at hH
      exact ⟨profInputRo_lift_eq hH hInpR, profRevolveParamsRo_lift_eq hH hRevR⟩,
      fun rc m1 hRc hIff hOk1 hBad6 => ?_⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hNe1 : rc ≠ 1#64 := by assumption
          have hNV : ¬ (ProfInputWf 1 loops segs ∧ ProfRevolveParamsWf rev) := fun hv =>
            hNe1 (hIff.mpr hv)
          have hm6 := hBad6 (hRc.resolve_left hNe1)
          exact hQ0.val 6#64 m1 (Or.inr (Or.inr rfl))
            ⟨(fun h => by cases h), fun h => absurd h.1 hNV⟩
            ⟨(fun h => by cases h), fun h => absurd h.1 hNV⟩ ⟨(fun _ => hNV), fun _ => rfl⟩
            (fun h => by cases h) (fun h => by cases h) (fun _ => by
              unfold Hold at hm6
              exact sep_eq_to_pred_pp hRm (Eq.mp (congrFun (by sep_perm!) m1) hm6))
      ftactic =>
        have hEq1 : rc = 1#64 := by assumption
        have hValid : ProfInputWf 1 loops segs ∧ ProfRevolveParamsWf rev := hIff.mp hEq1
        have hm1 := hOk1 hEq1; unfold Hold at hm1
        let cnt := profRevCounts loops.length segs rev
        have hm1Eq : ((ProfCountsAt cntPtr cnt ⋆
            ProfOutMem vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap) ⋆ Eq mR) m1 := by
          fperm hm1
        have hB := profRevPrefix_bounds_pp segs rev hValid.2 segs.length
        have hSMax := hValid.1.2.2.2.2.1; unfold profMaxSegs at hSMax
        have hV64 : cnt.nVerts < 2 ^ 64 := by dsimp only [cnt, profRevCounts]; omega
        have hS64 : cnt.nSurfs < 2 ^ 64 := by dsimp only [cnt, profRevCounts]; split <;> omega
        have hF64 : cnt.nFaces < 2 ^ 64 := by
          dsimp only [cnt, profRevCounts]
          have hSec : profRevNumSectors rev ≤ 4 := by
            unfold profRevNumSectors; rcases hValid.2 with ⟨hf, h0⟩
            by_cases h1 : rev.full360 = 1
            · simp [h1]
            · have := h0 (by omega); simp [h1]; split <;> omega
          have hMulB := Nat.mul_le_mul hSec hB.2.1; split <;> omega
        have hH64 : cnt.nHes < 2 ^ 64 := by dsimp only [cnt, profRevCounts]; split <;> omega
        obtain ⟨lcv, lcs, lcf, lch⟩ := profCountsAt_loads_pp hm1
        have lvC := loadVal_sep_right_pp hm1Eq lvCR; have lsC := loadVal_sep_right_pp hm1Eq lsCR
        have lfC := loadVal_sep_right_pp hm1Eq lfCR; have lhC := loadVal_sep_right_pp hm1Eq lhCR
        have lvp := loadVal_sep_right_pp hm1Eq lvpR
        let fail5 := fun (hNC : ¬ (cnt.nVerts ≤ vCap ∧ cnt.nSurfs ≤ sCap ∧
            cnt.nFaces ≤ fCap ∧ cnt.nHes ≤ hCap)) =>
          hQ0.val 5#64 m1 (Or.inr (Or.inl rfl)) ⟨(fun h => by cases h), fun h => absurd h.2 hNC⟩
            ⟨(fun _ => ⟨hValid, hNC⟩), fun _ => rfl⟩
            ⟨(fun h => by cases h), fun h => absurd hValid h⟩
            (fun h => by cases h) (fun _ => sep_eq_to_pred_pp hRm hm1Eq) (fun h => by cases h)
        have hmV := Nat.mod_eq_of_lt hvC64; have hmV' := Nat.mod_eq_of_lt hV64
        have hmS := Nat.mod_eq_of_lt hsC64; have hmS' := Nat.mod_eq_of_lt hS64
        have hmF := Nat.mod_eq_of_lt hfC64; have hmF' := Nat.mod_eq_of_lt hF64
        have hmH := Nat.mod_eq_of_lt hhC64; have hmH' := Nat.mod_eq_of_lt hH64
        sym =>
          fsteps_nogrp; ftactic => apply wp_load64_pp lvC
          fsteps_nogrp; ftactic => apply wp_load64_pp lcv
          fsteps_nogrp
          · ftactic => exact fun h => by dsimp only [cnt] at *; omega
          ftactic => apply wp_load64_pp lsC
          fsteps_nogrp; ftactic => apply wp_load64_pp lcs
          fsteps_nogrp
          · ftactic => exact fun h => by dsimp only [cnt] at *; omega
          ftactic => apply wp_load64_pp lfC
          fsteps_nogrp; ftactic => apply wp_load64_pp lcf
          fsteps_nogrp
          · ftactic => exact fun h => by dsimp only [cnt] at *; omega
          ftactic => apply wp_load64_pp lhC
          fsteps_nogrp; ftactic => apply wp_load64_pp lch
          fsteps_nogrp
          · ftactic => exact fun h => by dsimp only [cnt] at *; omega
          ftactic => apply wp_load64_pp lvp
          fsteps_nogrp; ftactic =>
            have hCapOk : cnt.nVerts ≤ vCap ∧ cnt.nSurfs ≤ sCap ∧
                cnt.nFaces ≤ fCap ∧ cnt.nHes ≤ hCap := by dsimp only [cnt] at *; omega
            let nSec := profRevNumSectors rev; let capCnt := if rev.full360 = 1 then 0 else 2
            let capHes := if rev.full360 = 1 then 0 else 2 * segs.length
            let nAct := profRevActivePrefix segs segs.length
            let bandHes := profRevHePrefix nSec segs segs.length
            let Tail := revOutTail cntPtr vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap
              cnt mR
            have hLift3 : ∀ {P : Mem 64 → Prop} {mH}, Hold (P ⋆ Tail) mH →
                ProfInputRoAt inpPtr loops segs mH ∧ ProfRevolveParamsRoAt revPtr rev mH ∧
                ProfOutBufsRoAt bufsPtr vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap mH :=
              fun {P mH} hH => by
                dsimp only [Tail, revOutTail] at hH; unfold Hold at hH
                have hE : (_ ⋆ Eq mR) mH := Eq.mp (congrFun (by sep_perm!) mH) hH
                exact ⟨profInputRo_lift_eq hE hInpR, profRevolveParamsRo_lift_eq hE hRevR,
                  profOutBufsRo_lift_eq hE ⟨hvC64, hsC64, hfC64, hhC64, lvpR, lvCR, lspR, lsCR,
                    lfpR, lfCR, lhpR, lhCR⟩⟩
            have hmV0 : (ProfVert3Slots vertsPtr cnt.nVerts ⋆
                Hold (ProfSurfSlots surfsPtr capCnt ⋆
                  ProfSurfSlots (surfsPtr + BitVec.ofNat 64 (64 * capCnt)) nAct ⋆
                  ProfFaceSlots facesPtr capCnt ⋆
                  ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * capCnt)) (nSec * nAct) ⋆
                  ProfHeSlots hesPtr capHes ⋆
                  ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * capHes)) bandHes ⋆ Tail)) m1 := by
              unfold ProfOutMem at hm1Eq; dsimp only [Tail, revOutTail]
              have hSDef : capCnt + nAct = cnt.nSurfs := rfl
              have hFDef : capCnt + nSec * nAct = cnt.nFaces := rfl
              have hHDef : capHes + bandHes = cnt.nHes := rfl
              rw [show vCap = cnt.nVerts + (vCap - cnt.nVerts) by omega, profVert3Slots_split,
                show sCap = (capCnt + nAct) + (sCap - cnt.nSurfs) by omega, profSurfSlots_split,
                profSurfSlots_split, hSDef,
                show fCap = (capCnt + nSec * nAct) + (fCap - cnt.nFaces) by omega,
                profFaceSlots_split, profFaceSlots_split, hFDef,
                show hCap = (capHes + bandHes) + (hCap - cnt.nHes) by omega, profHeSlots_split,
                profHeSlots_split, hHDef] at hm1Eq
              unfold Hold; exact Eq.mp (congrFun (by sep_perm!) m1) hm1Eq
            apply wp_call_of_spec; apply hVerts
            dsimp only [vals, Arg.val, brepProfRevolveEmitVertsSpec]
            refine ⟨loops, segs, rev, _, hValid.1, hValid.2, hmV0,
              fun _ hH => ⟨(hLift3 hH).1, (hLift3 hH).2.1⟩, fun m2 hm2 => ?_⟩
            sym => fsteps_nogrp; ftactic =>
            have hmC0 : (ProfSurfSlots surfsPtr capCnt ⋆ ProfFaceSlots facesPtr capCnt ⋆
                ProfHeSlots hesPtr capHes ⋆
                Hold (ProfVert3ArrayAt vertsPtr (profRevVerts segs rev) ⋆
                  ProfSurfSlots (surfsPtr + BitVec.ofNat 64 (64 * capCnt)) nAct ⋆
                  ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * capCnt)) (nSec * nAct) ⋆
                  ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * capHes)) bandHes ⋆ Tail)) m2 := by
              unfold Hold at hm2 ⊢; exact Eq.mp (congrFun (by sep_perm!) m2) hm2
            apply wp_call_of_spec; apply hCaps
            dsimp only [vals, Arg.val, brepProfRevolveEmitCapsSpec]
            refine ⟨loops, segs, rev, vertsPtr, surfsPtr, facesPtr, hesPtr,
              vCap, sCap, fCap, hCap, _, hValid.1, hValid.2, hmC0, fun _ hH => hLift3 hH,
              fun m3 hm3 => ?_⟩
            sym => fsteps_nogrp; ftactic =>
            have hmB0 : (ProfSurfSlots (surfsPtr + BitVec.ofNat 64 (64 * capCnt)) nAct ⋆
                ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * capCnt)) (nSec * nAct) ⋆
                ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * capHes)) bandHes ⋆
                Hold (ProfVert3ArrayAt vertsPtr (profRevVerts segs rev) ⋆
                  ProfSurfArrayAt surfsPtr (if rev.full360 = 1 then []
                    else [profRevStartCapSurf rev, profRevEndCapSurf rev]) ⋆
                  ProfFaceArrayAt facesPtr (if rev.full360 = 1 then []
                    else [⟨0, 0, loops.length, profPackOriginTag profTagCap0 0 0⟩,
                          ⟨1, segs.length, loops.length, profPackOriginTag profTagCap1 0 0⟩]) ⋆
                  ProfHeArrayAt hesPtr (profRevCapHes loops segs rev) ⋆ Tail)) m3 := by
              unfold Hold at hm3 ⊢; exact Eq.mp (congrFun (by sep_perm!) m3) hm3
            apply wp_call_of_spec; apply hBands
            dsimp only [vals, Arg.val, brepProfRevolveEmitBandsSpec]
            refine ⟨loops, segs, rev, vertsPtr, surfsPtr, facesPtr, hesPtr,
              vCap, sCap, fCap, hCap, _, hValid.1, hValid.2, hmB0, fun _ hH => hLift3 hH,
              fun m4 hm4 => ?_⟩
            sym => fsteps_nogrp; ftactic =>
              exact hQ0.val 1#64 m4 (Or.inl rfl) ⟨(fun _ => ⟨hValid, hCapOk⟩), fun _ => rfl⟩
                ⟨(fun h => by cases h), fun h => absurd hCapOk h.2⟩
                ⟨(fun h => by cases h), fun h => absurd hValid h⟩
                (fun _ => produce_revolve_finish_pp hValid.1.2.2.2.2.2.1 hRm hm4)
                (fun h => by cases h) (fun h => by cases h)
/-! ## 6. Closed `ModuleOk` & `QbeUnit` (`brepProfileProdUnit`, `100%` `#assert_std3`) -/
@[expose] public def brepProfileProdEnv : Env := Env.ofTable brepProfileProdSpecs
local macro "fh " hOwn:ident nm:str sp:term:arg : term =>
  `(($hOwn).has (e := ⟨$nm, _, _, $sp, false⟩) (by simp [brepProfileProdSpecs]) (by xfree))
public theorem brepProfileProdSegCert :
    SegCert [] brepProfileProd_fns brepProfileProdSpecs := by
  intro Γ _ hOwn
  have hChkProf := fh hOwn "brep_prof_check_profile_2d" brepProfCheckProfile2DSpec
  simp only [TableImpl, brepProfileProd_fns, brepProfileProdSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, brep_prof_check_seg_2d_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_check_loop_2d_wp Γ
      (fh hOwn "brep_prof_check_seg_2d" brepProfCheckSeg2DSpec)⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_check_profile_2d_wp Γ
      (fh hOwn "brep_prof_check_loop_2d" brepProfCheckLoop2DSpec)⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_extrude_emit_quad_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_extrude_emit_loop_wp Γ
      (fh hOwn "brep_prof_extrude_emit_quad" brepProfExtrudeEmitQuadSpec)⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_produce_extrude_wp Γ hChkProf
      (fh hOwn "brep_prof_extrude_emit_loop" brepProfExtrudeEmitLoopSpec)⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_check_revolve_params_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_revolve_station_xy_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_revolve_classify_seg_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_revolve_measure_wp Γ hChkProf
      (fh hOwn "brep_prof_check_revolve_params" brepProfCheckRevolveParamsSpec)⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_revolve_emit_verts_wp Γ
      (fh hOwn "brep_prof_revolve_station_xy" brepProfRevolveStationXySpec)⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_revolve_emit_cap_surfs_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_revolve_emit_caps_wp Γ
      (fh hOwn "brep_prof_revolve_emit_cap_surfs" brepProfRevolveEmitCapSurfsSpec)⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_revolve_loop_he_span_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_revolve_write_band_face_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_revolve_write_band_tri_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_revolve_write_band_quad_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_revolve_emit_band_seg_wp Γ
      (fh hOwn "brep_prof_revolve_write_band_face" brepProfRevolveWriteBandFaceSpec)
      (fh hOwn "brep_prof_revolve_write_band_tri" brepProfRevolveWriteBandTriSpec)
      (fh hOwn "brep_prof_revolve_write_band_quad" brepProfRevolveWriteBandQuadSpec)⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_revolve_emit_bands_wp Γ
      (fh hOwn "brep_prof_revolve_loop_he_span" brepProfRevolveLoopHeSpanSpec)
      (fh hOwn "brep_prof_revolve_classify_seg" brepProfRevolveClassifySegSpec)
      (fh hOwn "brep_prof_revolve_emit_band_seg" brepProfRevolveEmitBandSegSpec)⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_produce_revolve_wp Γ
      (fh hOwn "brep_prof_revolve_measure" brepProfRevolveMeasureSpec)
      (fh hOwn "brep_prof_revolve_emit_verts" brepProfRevolveEmitVertsSpec)
      (fh hOwn "brep_prof_revolve_emit_caps" brepProfRevolveEmitCapsSpec)
      (fh hOwn "brep_prof_revolve_emit_bands" brepProfRevolveEmitBandsSpec)⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_check_shell_watertight_wp Γ⟩, trivial⟩
public theorem brepProfileProdMod_checkAcyclic : brepProfileProdMod.checkAcyclic = true := by
  decide +kernel
public theorem brepProfileProd_allFns_wf : AllFns Fn.Wf brepProfileProdMod.fns := by
  simp only [AllFns, brepProfileProdMod, brepProfileProd_fns]
  exact ⟨brep_prof_check_seg_2d_wf, brep_prof_check_loop_2d_wf, brep_prof_check_profile_2d_wf,
    brep_prof_extrude_emit_quad_wf, brep_prof_extrude_emit_loop_wf, brep_prof_produce_extrude_wf,
    brep_prof_check_revolve_params_wf, brep_prof_revolve_station_xy_wf,
    brep_prof_revolve_classify_seg_wf, brep_prof_revolve_measure_wf,
    brep_prof_revolve_emit_verts_wf, brep_prof_revolve_emit_cap_surfs_wf,
    brep_prof_revolve_emit_caps_wf, brep_prof_revolve_loop_he_span_wf,
    brep_prof_revolve_write_band_face_wf, brep_prof_revolve_write_band_tri_wf,
    brep_prof_revolve_write_band_quad_wf, brep_prof_revolve_emit_band_seg_wf,
    brep_prof_revolve_emit_bands_wf, brep_prof_produce_revolve_wf,
    brep_prof_check_shell_watertight_wf, trivial⟩
public theorem brepProfileProdSpecs_sigs :
    brepProfileProdSpecs.map SpecEntry.sig = brepProfileProdMod.fns.map Fn.sig := rfl
public theorem brepProfileProdMod_ok : ModuleOk brepProfileProdEnv brepProfileProdMod :=
  ModuleOk.ofCanonicalSigs brepProfileProdMod_checkAcyclic brepProfileProd_allFns_wf
    brepProfileProdSpecs_sigs fun Γ hSat => brepProfileProdSegCert Γ (Env.Sat.nil Γ) hSat
@[expose] public def brepProfileProdUnit : QbeUnit :=
  ⟨brepProfileProdMod, brepProfileProdEnv, brepProfileProdMod_ok⟩
#assert_std3 brep_prof_revolve_emit_caps_wp
#assert_std3 brep_prof_revolve_emit_band_seg_wp
#assert_std3 brep_prof_revolve_emit_bands_wp
#assert_std3 brep_prof_produce_revolve_wp
#assert_std3 brepProfileProdEnv
#assert_std3 brepProfileProdSegCert
#assert_std3 brepProfileProdMod_checkAcyclic
#assert_std3 brepProfileProd_allFns_wf
#assert_std3 brepProfileProdSpecs_sigs
#assert_std3 brepProfileProdMod_ok
#assert_std3 brepProfileProdUnit
end LeanQbe.T.Examples.BRep.Proofs
