/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Crp
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Shared `CRP1` Top-Level Dispatcher WP Proof (`Cpc.CheckCore.Proofs.Sub.CrpCheck`)

FrameCalc WP soundness proof (`<= std3`, `set_option framecalc.check true`, `0` `maxHeartbeats`
overrides) for `cpc_check_sub_crp` in `Cpc.CheckCore.Src.SubAcCrpLia`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std.ExtHashMap Lean.Grind LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.GrindCheckers.CommRing
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 1. `cpc_check_sub_crp` Pure & Memory Helpers -/

private theorem bytesOf_i64_eq_bytes64 :
    ∀ ws : List (BitVec 64), bytesOf (t := i64) ws = bytes64 ws
  | [] => rfl
  | w :: ws => by
    change Int.toBytes 8 w.toInt ++ bytesOf (t := i64) ws =
      Int.toBytes 8 w.toInt ++ bytes64 ws
    rw [bytesOf_i64_eq_bytes64 ws]

private theorem cpcWorkAt_eq_crp (workPtr : BitVec 64) (wl : WorkLayout) (remScr : Nat)
    (ws : CpcWork) :
    CpcWork.At workPtr wl remScr ws =
      (bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr) := by
  funext m; apply propext
  dsimp only [CpcWork.At, Ws.Schema.At, Ws.At, Ws.Schema.toSetLens, SetLens.toStateLens,
    cpcWorkSchema, List.map, Ws.sepL, Ws.Store.get, CpcWork.state, CpcWork.fact,
    CpcWork.scope, CpcWork.mark]
  constructor <;> intro hm <;> framecalc using hm

private theorem bytes_split_two_ordered_crp (a : BitVec 64) (bs : List UInt8)
    (o1 l1 o2 l2 : Nat) (h12 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ bs.length)
    (hfit : bs.length ≤ 2 ^ 64) :
    ∃ F : Mem 64 → Prop,
      bytes a bs =
        (bytes (a + BitVec.ofNat 64 o1) ((bs.drop o1).take l1) ⋆
         bytes (a + BitVec.ofNat 64 o2) ((bs.drop o2).take l2) ⋆ F) := by
  have hs1 := bytes_slice a bs o1 l1 (by omega) hfit
  have hs2 := bytes_slice (a + BitVec.ofNat 64 (o1 + l1)) (bs.drop (o1 + l1))
    (o2 - (o1 + l1)) l2 (by simp only [List.length_drop]; omega)
    (by simp only [List.length_drop]; omega)
  have hp2 : a + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1)) =
      a + BitVec.ofNat 64 o2 := by rw [ptr_add_ofNat_assoc]; congr 1; congr 1; omega
  have hd2 : ((bs.drop (o1 + l1)).drop (o2 - (o1 + l1))).take l2 = (bs.drop o2).take l2 := by
    rw [List.drop_drop, show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega]
  rw [hp2, hd2] at hs2
  refine ⟨bytes a (bs.take o1) ⋆
    bytes (a + BitVec.ofNat 64 (o1 + l1)) ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ⋆
    bytes (a + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1) + l2))
      ((bs.drop (o1 + l1)).drop (o2 - (o1 + l1) + l2)), ?_⟩
  rw [hs1, hs2]; funext m; apply propext
  exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

private theorem bytes_split_two_crp (a : BitVec 64) (bs : List UInt8)
    (o1 l1 o2 l2 : Nat) (he1 : o1 + l1 ≤ bs.length) (he2 : o2 + l2 ≤ bs.length)
    (hdisj : l2 = 0 ∨ o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1) (hfit : bs.length ≤ 2 ^ 64) :
    ∃ F : Mem 64 → Prop,
      bytes a bs =
        (bytes (a + BitVec.ofNat 64 o1) ((bs.drop o1).take l1) ⋆
         bytes (a + BitVec.ofNat 64 o2) ((bs.drop o2).take l2) ⋆ F) := by
  rcases hdisj with rfl | h12 | h21
  · have hs1 := bytes_slice a bs o1 l1 he1 hfit
    refine ⟨bytes a (bs.take o1) ⋆ bytes (a + BitVec.ofNat 64 (o1 + l1)) (bs.drop (o1 + l1)), ?_⟩
    simp only [List.take_zero, bytes_nil]; rw [hs1]; funext m; apply propext
    exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩
  · exact bytes_split_two_ordered_crp a bs o1 l1 o2 l2 h12 he2 hfit
  · rcases bytes_split_two_ordered_crp a bs o2 l2 o1 l1 h21 he1 hfit with ⟨F, hF⟩
    refine ⟨F, ?_⟩; rw [hF]; funext m; apply propext
    exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

private theorem crp_mem_pack {in0Ptr certPtr workPtr cpPtr ccPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {ws : CpcWork}
    {auxOff cpOff cpLen ccOff ccLen swLen remScr : Nat} {F : Mem 64 → Prop} {m1 : Mem 64}
    (hcpPtr : cpPtr = certPtr + BitVec.ofNat 64 (auxOff + cpOff))
    (hccPtr : ccPtr = certPtr + BitVec.ofNat 64 (auxOff + ccOff))
    (hcpEnd : auxOff + cpOff + cpLen ≤ cert.length)
    (hccEnd : auxOff + ccOff + ccLen ≤ cert.length)
    (hdisj : ccLen = 0 ∨ cpOff + cpLen ≤ ccOff ∨ ccOff + ccLen ≤ cpOff)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hscrFit : (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat + remScr < 2 ^ 64)
    (hswLe : swLen ≤ remScr)
    (hm1 : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m1) :
    let pb := (cert.drop (auxOff + cpOff)).take cpLen
    let cb := (cert.drop (auxOff + ccOff)).take ccLen
    let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
    ∃ (wb : List UInt8) (Rcrp : Mem 64 → Prop),
      pb.length = cpLen ∧ cb.length = ccLen ∧ wb.length = swLen ∧
      (bytes cpPtr pb ⋆ bytes ccPtr cb ⋆ bytes scrBase wb ⋆ Rcrp) m1 ∧
      ∀ (wb' : List UInt8) (mF : Mem 64), wb'.length = wb.length →
        (bytes cpPtr pb ⋆ bytes ccPtr cb ⋆ bytes scrBase wb' ⋆ Rcrp) mF →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) mF := by
  dsimp only
  let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  have hdisj' : ccLen = 0 ∨ (auxOff + cpOff) + cpLen ≤ auxOff + ccOff ∨
      (auxOff + ccOff) + ccLen ≤ auxOff + cpOff := by omega
  rcases bytes_split_two_crp certPtr cert (auxOff + cpOff) cpLen (auxOff + ccOff) ccLen
    hcpEnd hccEnd hdisj' (by omega) with ⟨Fc0, hcert2⟩
  rw [← hcpPtr, ← hccPtr] at hcert2
  let Rws := array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark
  have hspSw := region_split_eq (a := scrBase) (n1 := swLen) (n2 := remScr - swLen)
    (n := remScr) (by omega) (by dsimp [scrBase] at *; omega)
  have hmRegSw : (region scrBase swLen ⋆
      (bytes cpPtr ((cert.drop (auxOff + cpOff)).take cpLen) ⋆
       bytes ccPtr ((cert.drop (auxOff + ccOff)).take ccLen) ⋆ Fc0 ⋆
       region (scrBase + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆
       bytes workPtr ws.state.toBytes ⋆ Rws ⋆ bytes in0Ptr in0 ⋆ F)) m1 := by
    have h1 := hm1; rw [cpcWorkAt_eq_crp, hspSw, hcert2] at h1
    dsimp only [Rws, scrBase]; framecalc using h1
  obtain ⟨wb, hwbL, hmWb0⟩ := region_to_byteArr_frame (by dsimp [scrBase] at *; omega) hmRegSw
  have hmWb := byteArr_to_bytes_frame (by dsimp [scrBase] at *; omega) hmWb0
  have hpbL : ((cert.drop (auxOff + cpOff)).take cpLen).length = cpLen :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  have hcbL : ((cert.drop (auxOff + ccOff)).take ccLen).length = ccLen :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  refine ⟨wb, Fc0 ⋆ region (scrBase + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆
      bytes workPtr ws.state.toBytes ⋆ Rws ⋆ bytes in0Ptr in0 ⋆ F,
    hpbL, hcbL, hwbL, by framecalc using hmWb, fun wb' mF hwb'L hmF => ?_⟩
  let pTail := scrBase + BitVec.ofNat 64 swLen
  have hmF' : (bytes scrBase wb' ⋆
      (bytes cpPtr ((cert.drop (auxOff + cpOff)).take cpLen) ⋆
       bytes ccPtr ((cert.drop (auxOff + ccOff)).take ccLen) ⋆ Fc0 ⋆
       region pTail (remScr - swLen) ⋆ bytes workPtr ws.state.toBytes ⋆ Rws ⋆
       bytes in0Ptr in0 ⋆ F)) mF := by dsimp only [pTail]; framecalc using hmF
  have hreg := byteArr_to_region_frame (by rw [hwb'L, hwbL]; dsimp [scrBase] at *; omega)
    (bytes_to_byteArr_frame (by rw [hwb'L, hwbL]; dsimp [scrBase] at *; omega) hmF')
  rw [hwb'L, hwbL] at hreg
  have h1 : (bytes workPtr ws.state.toBytes ⋆
      ((region scrBase swLen ⋆ region pTail (remScr - swLen)) ⋆
       (bytes cpPtr ((cert.drop (auxOff + cpOff)).take cpLen) ⋆
        bytes ccPtr ((cert.drop (auxOff + ccOff)).take ccLen) ⋆ Fc0) ⋆
       Rws ⋆ bytes in0Ptr in0 ⋆ F)) mF := sep_cast hreg (by ac_rfl)
  dsimp only [pTail] at h1; rw [← hspSw, ← hcert2] at h1
  rw [cpcWorkAt_eq_crp]; exact sep_cast h1 (by dsimp only [scrBase, Rws]; ac_rfl)

private theorem crp_step_arg_bounds {auxBytesVal : BitVec 32}
    {cpOffBv cpLenBv ccOffBv ccLenBv certPtr : BitVec 64} {auxOff : Nat}
    (hcpOLeB : (BitVec.setWidth 64 auxBytesVal).ult cpOffBv = false)
    (hcpLLeB : (BitVec.setWidth 64 auxBytesVal - cpOffBv).ult cpLenBv = false)
    (hccOLeB : (BitVec.setWidth 64 auxBytesVal).ult ccOffBv = false)
    (hccLLeB : (BitVec.setWidth 64 auxBytesVal - ccOffBv).ult ccLenBv = false)
    (hcpL8B : ((cpLenBv &&& 7#64) != 0#64) = false)
    (hccL8B : ((ccLenBv &&& 7#64) != 0#64) = false)
    (hcpGe16B : cpLenBv.ult 16#64 = false) :
    let auxB := auxBytesVal.toNat
    cpOffBv.toNat ≤ auxB ∧ cpLenBv.toNat ≤ auxB - cpOffBv.toNat ∧
    ccOffBv.toNat ≤ auxB ∧ ccLenBv.toNat ≤ auxB - ccOffBv.toNat ∧
    cpLenBv.toNat % 8 = 0 ∧ ccLenBv.toNat % 8 = 0 ∧ 16 ≤ cpLenBv.toNat ∧
    certPtr + BitVec.ofNat 64 auxOff + cpOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + cpOffBv.toNat) ∧
    certPtr + BitVec.ofNat 64 auxOff + ccOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + ccOffBv.toNat) := by
  intro auxB
  have hauxN : (BitVec.setWidth 64 auxBytesVal).toNat = auxB := bv32_setWidth64_toNat _
  have hcpOLe : cpOffBv.toNat ≤ auxB := by
    have : ¬ auxB < cpOffBv.toNat := by rw [← hauxN]; simpa [BitVec.ult] using hcpOLeB
    omega
  have hcpLLe : cpLenBv.toNat ≤ auxB - cpOffBv.toNat := by
    have hsub : (BitVec.setWidth 64 auxBytesVal - cpOffBv).toNat = auxB - cpOffBv.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hauxN]; exact hcpOLe)), hauxN]
    have : ¬ (BitVec.setWidth 64 auxBytesVal - cpOffBv).toNat < cpLenBv.toNat := by
      simpa [BitVec.ult] using hcpLLeB
    omega
  have hccOLe : ccOffBv.toNat ≤ auxB := by
    have : ¬ auxB < ccOffBv.toNat := by rw [← hauxN]; simpa [BitVec.ult] using hccOLeB
    omega
  have hccLLe : ccLenBv.toNat ≤ auxB - ccOffBv.toNat := by
    have hsub : (BitVec.setWidth 64 auxBytesVal - ccOffBv).toNat = auxB - ccOffBv.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hauxN]; exact hccOLe)), hauxN]
    have : ¬ (BitVec.setWidth 64 auxBytesVal - ccOffBv).toNat < ccLenBv.toNat := by
      simpa [BitVec.ult] using hccLLeB
    omega
  have hcpL8 : cpLenBv.toNat % 8 = 0 :=
    Common.toNat_mod8_of_and7 cpLenBv (bne_eq_false_iff_eq.mp hcpL8B)
  have hccL8 : ccLenBv.toNat % 8 = 0 :=
    Common.toNat_mod8_of_and7 ccLenBv (bne_eq_false_iff_eq.mp hccL8B)
  have hcpGe16 : 16 ≤ cpLenBv.toNat := by
    have : ¬ cpLenBv.toNat < 16 := by simpa [BitVec.ult] using hcpGe16B
    omega
  have heqOfNat : ∀ x : BitVec 64, x = BitVec.ofNat 64 x.toNat := fun x =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
  exact ⟨hcpOLe, hcpLLe, hccOLe, hccLLe, hcpL8, hccL8, hcpGe16,
    by rw [← ptr_add_ofNat_assoc, ← heqOfNat cpOffBv],
    by rw [← ptr_add_ofNat_assoc, ← heqOfNat ccOffBv]⟩

private theorem crp_pack_nv_prof {nVars prof : BitVec 64}
    (hnv : nVars.toNat < 2 ^ 32) (hp : prof.toNat < 2 ^ 32) :
    let pk := nVars ||| (prof <<< 32)
    (pk &&& 0xFFFFFFFF#64).toNat = nVars.toNat ∧ (pk >>> 32).toNat = prof.toNat := by
  intro pk
  have hand : (nVars &&& (prof <<< 32)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi : i < 32
    · rw [BitVec.getLsbD_shiftLeft]; simp [hi]
    · have hf : nVars.getLsbD i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hnv
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hf, Bool.false_and]
  have hsh : (prof <<< 32).toNat = prof.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have htot : pk.toNat = nVars.toNat + prof.toNat * 2 ^ 32 := by
    dsimp only [pk]; rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, hsh]
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rw [BitVec.toNat_and, htot, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [BitVec.toNat_ushiftRight, htot, Nat.shiftRight_eq_div_pow]; omega

private theorem list_take_add_crp {α : Type} (xs : List α) (a b : Nat) :
    xs.take (a + b) = xs.take a ++ (xs.drop a).take b := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    cases a with
    | zero => simp
    | succ a => simp [Nat.succ_add, ih a]

private theorem crp_block_at {pwords : List (BitVec 64)} {posW len : Nat}
    (hfit : posW + 1 + len ≤ pwords.length)
    (hlen : (pwords[posW]'(by omega)).toNat = len) :
    let b := (pwords.drop (posW + 1)).take len
    b.length = len ∧
    (pwords.drop posW).take (1 + len) = BitVec.ofNat 64 b.length :: b := by
  intro b
  have hbL : b.length = len := by simp [b]; omega
  have hlt64 : len < 2 ^ 64 := hlen ▸ (pwords[posW]'(by omega)).isLt
  have hwEq : BitVec.ofNat 64 len = pwords[posW]'(by omega) :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, hlen])
  refine ⟨hbL, ?_⟩
  rw [List.drop_eq_getElem_cons (by omega : posW < pwords.length), Nat.one_add,
    List.take_succ_cons, hbL, hwEq]

private theorem crp_hyp_list_snoc {pwords : List (BitVec 64)}
    {hypBlocks : List (List (BitVec 64))} {posW lenH : Nat}
    (hge2 : 2 ≤ posW) (hfit : posW + 1 + lenH ≤ pwords.length)
    (hlen : (pwords[posW]'(by omega)).toNat = lenH)
    (hpre : (pwords.drop 2).take (posW - 2) =
      hypBlocks.flatMap (fun b => BitVec.ofNat 64 b.length :: b)) :
    let hb := (pwords.drop (posW + 1)).take lenH
    (pwords.drop 2).take (posW + 1 + lenH - 2) =
      (hypBlocks ++ [hb]).flatMap (fun b => BitVec.ofNat 64 b.length :: b) := by
  intro hb
  rcases crp_block_at hfit hlen with ⟨_, hblk⟩
  rw [show posW + 1 + lenH - 2 = (posW - 2) + (1 + lenH) by omega,
    list_take_add_crp, hpre, List.drop_drop, show 2 + (posW - 2) = posW by omega,
    hblk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem crp_goal_split {pwords : List (BitVec 64)}
    {hypBlocks : List (List (BitVec 64))} {posW len0 len1 : Nat}
    (hge2 : 2 ≤ posW)
    (hfit0 : posW + 1 + len0 < pwords.length)
    (hlen0 : (pwords[posW]'(by omega)).toNat = len0)
    (hfit1 : (posW + 1 + len0) + 1 + len1 = pwords.length)
    (hlen1 : (pwords[posW + 1 + len0]'hfit0).toNat = len1)
    (hpre : (pwords.drop 2).take (posW - 2) =
      hypBlocks.flatMap (fun b => BitVec.ofNat 64 b.length :: b)) :
    let goal0 := (pwords.drop (posW + 1)).take len0
    let goal1 := (pwords.drop ((posW + 1 + len0) + 1)).take len1
    pwords.drop 2 =
      hypBlocks.flatMap (fun b => BitVec.ofNat 64 b.length :: b) ++
        (BitVec.ofNat 64 goal0.length :: goal0) ++
        (BitVec.ofNat 64 goal1.length :: goal1) ∧
    (pwords.drop posW).take ((1 + len0) + (1 + len1)) =
      (BitVec.ofNat 64 goal0.length :: goal0) ++ (BitVec.ofNat 64 goal1.length :: goal1) := by
  intro goal0 goal1
  rcases crp_block_at (Nat.le_of_lt hfit0) hlen0 with ⟨_, hblk0⟩
  rcases crp_block_at (Nat.le_of_eq hfit1) hlen1 with ⟨_, hblk1⟩
  have hpair : (pwords.drop posW).take ((1 + len0) + (1 + len1)) =
      (BitVec.ofNat 64 goal0.length :: goal0) ++ (BitVec.ofNat 64 goal1.length :: goal1) := by
    rw [list_take_add_crp, hblk0, List.drop_drop, show posW + (1 + len0) = posW + 1 + len0 by omega,
      hblk1]
  refine ⟨?_, hpair⟩
  have hall : (pwords.drop 2).take (pwords.length - 2) = pwords.drop 2 :=
    List.take_of_length_le (by simp)
  rw [← hall, show pwords.length - 2 = (posW - 2) + ((1 + len0) + (1 + len1)) by omega,
    list_take_add_crp, hpre, List.drop_drop, show 2 + (posW - 2) = posW by omega,
    hpair, ← List.append_assoc]

local macro "guard_crp0" herr:term "," h:ident : tactic =>
  `(tactic| (c0_hstraight; refine wp_jnz_err_crp $herr fun $h => ?_))

/-! ## 2. Factored Engine & Hypotheses/Goal Continuation Lemmas -/

private theorem wp_sub_crp_engine {Γ : Env} {Q : Post [i64]} {X : XPost} {mx : Mem 64}
    (hAgree : AgreesSharedSubs Γ)
    {in0Ptr in0Len certPtr certLen workPtr workLen modeFlags : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {c : Cert}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {F : Mem 64 → Prop}
    {flagsBv : BitVec 32}
    {cpPtr cpLenBv ccPtr ccLenBv crpModeBv nHypsBv profBv pwordsBv endPos : BitVec 64}
    {cpOff ccOff : Nat} {pwords : List (BitVec 64)} {vmapTids : List UInt32}
    {hypBlocks : List (List (BitVec 64))} {goal0 goal1 : List (BitVec 64)}
    (hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hscrOffLe : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ workLen.toNat)
    (hstEq : ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c
      ws.state.cur_depth)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hopcCrp : s.header.opc = StepOp.subCrp.toUInt16)
    (hflagsEq : s.header.flags.toNat = flagsBv.toNat)
    (hflagsLe1 : flagsBv.toNat ≤ 1)
    (hSubExtOk : s.header.flags = 1 → modeAllowSubExt modeFlags = true)
    (hprofFlags : (flagsBv = 0#32 ∧ profBv.toNat = 0) ∨
      (flagsBv = 1#32 ∧ (profBv.toNat = 1 ∨
        (profBv.toNat = 2 ∧ modeAllowReal modeFlags = true))))
    (hcpPtr : cpPtr = certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + cpOff))
    (hccPtr : ccPtr = certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + ccOff))
    (hcpEnd : c.header.layout.auxOff + cpOff + cpLenBv.toNat ≤ cert.length)
    (hccEnd : c.header.layout.auxOff + ccOff + ccLenBv.toNat ≤ cert.length)
    (hdisj : ccLenBv.toNat = 0 ∨ cpOff + cpLenBv.toNat ≤ ccOff ∨ ccOff + ccLenBv.toNat ≤ cpOff)
    (hcp60 : cpLenBv.toNat < 2 ^ 60) (hcc60 : ccLenBv.toNat < 2 ^ 60)
    (hpwords2 : 2 ≤ pwords.length)
    (hpwordsBo : bytes64 pwords = (cert.drop (c.header.layout.auxOff + cpOff)).take cpLenBv.toNat)
    (hpwordsBv : pwordsBv.toNat = pwords.length)
    (hmodeEq : (pwords.getD 0 0#64 >>> 32).toNat = crpModeBv.toNat)
    (hmodeLe2 : crpModeBv.toNat ≤ 2)
    (hnExprsPos : 0 < (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat)
    (hnHypsEq : nHypsBv.toNat =
      if crpModeBv.toNat = 0 then 0
      else if crpModeBv.toNat = 1 then (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat - 2
      else (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat)
    (hhbLen : hypBlocks.length = nHypsBv.toNat)
    (hvmapOk : ∀ vt ∈ vmapTids, vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
      (⟨p, c⟩ : DagView).nodeSortExt vt.toNat =
        (if profBv.toNat = 0 then .bv 64 else if profBv.toNat = 1 then .int else .real))
    (hhbOk : ∀ hb ∈ hypBlocks,
      DagClauseJustifies ⟨p, c⟩ premTerms s.header.concl
        (fun ft => DagAtomMatchesCrpItem ⟨p, c⟩ profBv.toNat vmapTids false false ft hb [])
        (fun ct => DagAtomMatchesCrpItem ⟨p, c⟩ profBv.toNat vmapTids true false ct hb []))
    (hgoalClose : endPos.toNat = pwords.length →
      if crpModeBv.toNat = 2 then
        pwords.drop 2 = hypBlocks.flatMap (fun b => BitVec.ofNat 64 b.length :: b)
      else
        (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat = nHypsBv.toNat + 2 ∧
        pwords.drop 2 =
          hypBlocks.flatMap (fun b => BitVec.ofNat 64 b.length :: b) ++
            (BitVec.ofNat 64 goal0.length :: goal0) ++
            (BitVec.ofNat 64 goal1.length :: goal1) ∧
        DagClauseJustifies ⟨p, c⟩ premTerms s.header.concl
          (fun ft => DagAtomMatchesCrpItem ⟨p, c⟩ profBv.toNat vmapTids true true ft goal0 goal1)
          (fun ct => DagAtomMatchesCrpItem ⟨p, c⟩ profBv.toNat vmapTids false true ct goal0 goal1))
    (hmx : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) mx)
    (hQ : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
        F) m' →
      (r = 1#64 → RawSubCrpStepOk modeFlags p c s premTerms) → Q (r, ()) m') :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var endPos, Arg.var pwordsBv, ())) fun p89 =>
        .jnz (Arg.var p89.1) (.ret (Arg.imm 0, ()))
          (.let_ (Op.mk (.add i64) (Arg.var workPtr, Arg.imm 40, ())) fun p90 =>
            .load i64 (Arg.var p90.1) fun ldW =>
              .let_ (Op.mk (.add i64) (Arg.var workPtr, Arg.imm 72, ())) fun p91 =>
                .load i64 (Arg.var p91.1) fun ldS =>
                  .let_ (Op.mk (.sub i64) (Arg.var ldW, Arg.var ldS, ())) fun p92 =>
                    .let_ (Op.mk (.lshr i64) (Arg.var p92.1, Arg.imm 3, ())) fun p93 =>
                      .let_ (Op.mk (.shl i64) (Arg.var p93.1, Arg.imm 3, ())) fun p94 =>
                        .group (sig := [[i64]])
                          (fun _ => .cons (fun (p95 : Tup Val [i64]) =>
                            .let_ (Op.mk (.cmp .eq i32 .bool rfl)
                              (Arg.var flagsBv, Arg.imm 0, ())) fun p96 =>
                              .jnz (Arg.var p96.1)
                                (.let_ (Op.mk (.add i64)
                                  (Arg.var workPtr, Arg.imm 72, ())) fun p97 =>
                                  .load i64 (Arg.var p97.1) fun ld0 =>
                                    .let_ (Op.mk (.add i64)
                                      (Arg.var workPtr, Arg.var ld0, ())) fun ps0 =>
                                      .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                                        "crp_bv64_check"
                                        (Arg.var cpPtr, Arg.var cpLenBv, Arg.var ccPtr,
                                         Arg.var ccLenBv, Arg.var ps0.1, Arg.var p95.1, ())
                                        fun cr0 =>
                                        .group (sig := [[i64]])
                                          (fun _ => .cons (fun r => .ret (Arg.var r.1, ())) .nil)
                                          fun Js0 =>
                                            .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                              (Arg.var cr0.1, Arg.imm 1, ())) fun c0 =>
                                              .jnz (Arg.var c0.1) (.jump Js0.1 (Arg.imm 1, ()))
                                                (.jump Js0.1 (Arg.imm 0, ())))
                                (.let_ (Op.mk (.add i64)
                                  (Arg.var workPtr, Arg.imm 72, ())) fun p97 =>
                                  .load i64 (Arg.var p97.1) fun ld1 =>
                                    .let_ (Op.mk (.add i64)
                                      (Arg.var workPtr, Arg.var ld1, ())) fun ps1 =>
                                      .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                                        "crp_int_check"
                                        (Arg.var cpPtr, Arg.var cpLenBv, Arg.var ccPtr,
                                         Arg.var ccLenBv, Arg.var ps1.1, Arg.var p95.1, ())
                                        fun cr1 =>
                                        .group (sig := [[i64]])
                                          (fun _ => .cons (fun r => .ret (Arg.var r.1, ())) .nil)
                                          fun Js1 =>
                                            .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                              (Arg.var cr1.1, Arg.imm 1, ())) fun c1 =>
                                              .jnz (Arg.var c1.1) (.jump Js1.1 (Arg.imm 1, ()))
                                                (.jump Js1.1 (Arg.imm 0, ()))))
                          .nil)
                          fun JsSw =>
                            .let_ (Op.mk (.cmp .ugt i64 .bool rfl)
                              (Arg.var p94.1, Arg.imm 1073741824, ())) fun cSw =>
                              .jnz (Arg.var cSw.1) (.jump JsSw.1 (Arg.imm 1073741824, ()))
                                (.jump JsSw.1 (Arg.var p94.1, ())))) mx := by
  have hBv64 := has_crp_bv64_check hAgree
  have hInt := has_crp_int_check hAgree
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have herr0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  guard_crp0 (herr0 mx hmx), hendEqB
  have hendEq : endPos.toNat = pwords.length := by
    have h1 : endPos = pwordsBv :=
      bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hendEqB; exact hendEqB)
    rw [h1, hpwordsBv]
  have hgClose := hgoalClose hendEq
  obtain ⟨_, hmStX⟩ := cpcWork_state_sep_crp hmx
  have hstWLen : ws.state.work_len = workLen := by rw [hstEq]; rfl
  have hstScr : ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff := by rw [hstEq]; rfl
  c0_hstraight
  refine wp_load_state_u64 40 hmStX (congrArg (_ + ·) rfl) (by decide) ws.state.slice_work_len ?_
  c0_hstraight
  refine wp_load_state_u64 72 hmStX (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  c0_hstraight; rw [hstWLen, hstScr]
  have hrawSw : (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : Nat)) <<< (3 : Nat)).toNat =
      (remScr / 8) * 8 := by
    have hltScr : wl.scratchOff < 2 ^ 64 := Nat.lt_of_le_of_lt hscrOffLe workLen.isLt
    have hsub : (workLen - BitVec.ofNat 64 wl.scratchOff).toNat = remScr := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by rw [bv64_ofNat_toNat_of_lt hltScr]; exact hscrOffLe))]
      dsimp [remScr]; rw [bv64_ofNat_toNat_of_lt hltScr]
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hsub, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  refine wp_join_state (fun sw : BitVec 64 => (sw, ()))
    (fun sw msw => msw = mx ∧ sw.toNat ≤ remScr ∧ sw.toNat ≤ 0x40000000)
    (fun _ swBv msw ⟨hmsw, hswLe, hswCap⟩ => ?_)
    (fun _ hJsw => by
      refine wp_jnz_split'
        (fun hgtB => by
          c0_hfast_nogrp_nobound
          have h : 0x40000000 <
              (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : Nat)) <<< (3 : Nat)).toNat := by
            dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hgtB
            simpa [BitVec.ult] using hgtB
          rw [hrawSw] at h
          exact hJsw 0x40000000#64 mx
            ⟨rfl, Nat.le_of_lt (Nat.lt_of_lt_of_le h (Nat.div_mul_le_self remScr 8)),
             Nat.le_refl _⟩)
        (fun hleB => by
          c0_hfast_nogrp_nobound
          have h : ¬ 0x40000000 <
              (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : Nat)) <<< (3 : Nat)).toNat := by
            dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hleB
            simpa [BitVec.ult] using hleB
          exact hJsw _ mx
            ⟨rfl, by rw [hrawSw]; exact Nat.div_mul_le_self remScr 8, Nat.le_of_not_lt h⟩))
  subst msw; (try dsimp only [Blocks.get_here]); c0_hstraight
  have hscrFit : (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat + remScr < 2 ^ 64 := by
    have := workPtr.isLt; have := workLen.isLt
    have hscrLe : wl.scratchOff ≤ workLen.toNat := hscrOffLe
    change (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat + (workLen.toNat - wl.scratchOff) < _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨wb, Rcrp, hpbL, hcbL, hwbL, hmCrp, hUnfCrp⟩ :=
    crp_mem_pack hcpPtr hccPtr hcpEnd hccEnd hdisj hcertFit hscrFit hswLe hmx
  refine wp_jnz_split' (fun hfl0B => ?_) (fun hflNe0B => ?_)
  · have hfl0 : flagsBv = 0#32 :=
      of_decide_eq_true (by dsimp only [Arg.val] at hfl0B; exact hfl0B)
    have hsFl0 : s.header.flags = 0 := UInt16.toNat_inj.mp (by rw [hflagsEq, hfl0]; rfl)
    have hprof0 : profBv.toNat = 0 := by
      rcases hprofFlags with ⟨_, hp0⟩ | ⟨hbad, _⟩
      · exact hp0
      · rw [hfl0] at hbad; cases hbad
    c0_hstraight
    refine wp_load_state_u64 72 hmStX (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_scratch_off ?_
    c0_hstraight; rw [hstScr]; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBv64
    refine ⟨_, _, wb, Rcrp, hmCrp, hpbL.symm, hcbL.symm, hwbL.symm,
      by rw [hpbL]; exact hcp60, by rw [hcbL]; exact hcc60, by rw [hwbL]; omega,
      fun cr0 wb' mF hwb'L hmF hcr0Ok => ?_⟩
    have hmFinal : InvMem mF := hUnfCrp wb' mF hwb'L hmF
    c0_hfast_nobound
    · refine hQ 1#64 mF (Or.inr rfl) hmFinal fun _ => ?_
      obtain ⟨ps', hps'Bo, hbvValid⟩ := hcr0Ok (by bv_omega : cr0 = 1#64)
      have hpsEq : ps' = pwords := by
        apply bytesOf64_inj_crp
        rw [bytesOf_i64_eq_bytes64, bytesOf_i64_eq_bytes64, hps'Bo, hpwordsBo]
      rw [hpsEq] at hbvValid
      exact ⟨hopcCrp, profBv.toNat, pwords, vmapTids, hpwords2, hpwordsBv ▸ pwordsBv.isLt,
        Or.inl ⟨hsFl0, hprof0, hbvValid⟩, hvmapOk, by rw [hmodeEq]; exact hmodeLe2, hnExprsPos,
        hypBlocks, goal0, goal1, by rw [hhbLen, hnHypsEq, hmodeEq],
        by simpa only [hmodeEq, ← hnHypsEq] using hgClose, hhbOk⟩
    · exact herr0 mF hmFinal
  · have hfl1 : flagsBv = 1#32 := by
      have hne : flagsBv ≠ 0#32 :=
        of_decide_eq_false (by dsimp only [Arg.val] at hflNe0B; exact hflNe0B)
      have : flagsBv.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
      exact BitVec.eq_of_toNat_eq (by change flagsBv.toNat = 1; omega)
    have hsFl1 : s.header.flags = 1 := UInt16.toNat_inj.mp (by rw [hflagsEq, hfl1]; rfl)
    have hprof12 : profBv.toNat = 1 ∨ (profBv.toNat = 2 ∧ modeAllowReal modeFlags = true) := by
      rcases hprofFlags with ⟨hbad, _⟩ | ⟨_, hp12⟩
      · rw [hfl1] at hbad; cases hbad
      · exact hp12
    c0_hstraight
    refine wp_load_state_u64 72 hmStX (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_scratch_off ?_
    c0_hstraight; rw [hstScr]; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hInt
    refine ⟨_, _, wb, Rcrp, hmCrp, hpbL.symm, hcbL.symm, hwbL.symm,
      by rw [hpbL]; exact hcp60, by rw [hcbL]; exact hcc60, by rw [hwbL]; omega,
      fun cr1 wb' mF hwb'L hmF hcr1Ok => ?_⟩
    have hmFinal : InvMem mF := hUnfCrp wb' mF hwb'L hmF
    c0_hfast_nobound
    · refine hQ 1#64 mF (Or.inr rfl) hmFinal fun _ => ?_
      obtain ⟨ps', hps'Bo, hintValid⟩ := hcr1Ok (by bv_omega : cr1 = 1#64)
      have hpsEq : ps' = pwords := by
        apply bytesOf64_inj_crp
        rw [bytesOf_i64_eq_bytes64, bytesOf_i64_eq_bytes64, hps'Bo, hpwordsBo]
      rw [hpsEq] at hintValid
      exact ⟨hopcCrp, profBv.toNat, pwords, vmapTids, hpwords2, hpwordsBv ▸ pwordsBv.isLt,
        Or.inr ⟨hsFl1, hSubExtOk hsFl1, hprof12, hintValid⟩, hvmapOk,
        by rw [hmodeEq]; exact hmodeLe2, hnExprsPos, hypBlocks, goal0, goal1,
        by rw [hhbLen, hnHypsEq, hmodeEq],
        by simpa only [hmodeEq, ← hnHypsEq] using hgClose, hhbOk⟩
    · exact herr0 mF hmFinal

/-- After-loop QBE tail expression for checking `crp_bv64_check`/`crp_int_check` and
    justifying `crpMode != 2` goal blocks in `wp_sub_crp_tail`. -/
private def crpTailAfterLoopExpr
    (workPtr stepPtr cpPtr cpLenBv ccPtr ccLenBv crpModeBv vmapBasePtr pwordsBv
     nvProfBv : Val i64) (flagsBv : Val i32) (posW : Val i64) : Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun _ => .cons (fun (p88 : Tup Val [i64]) =>
    .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var p88.1, Arg.var pwordsBv, ())) fun p89 =>
    .jnz (Arg.var p89.1) (.ret (Arg.imm 0, ()))
    (.let_ (Op.mk (.add i64) (Arg.var workPtr, Arg.imm 40, ())) fun p90 =>
    .load i64 (Arg.var p90.1) fun ldW =>
    .let_ (Op.mk (.add i64) (Arg.var workPtr, Arg.imm 72, ())) fun p91 =>
    .load i64 (Arg.var p91.1) fun ldS =>
    .let_ (Op.mk (.sub i64) (Arg.var ldW, Arg.var ldS, ())) fun p92 =>
    .let_ (Op.mk (.lshr i64) (Arg.var p92.1, Arg.imm 3, ())) fun p93 =>
    .let_ (Op.mk (.shl i64) (Arg.var p93.1, Arg.imm 3, ())) fun p94 =>
    .group (sig := [[i64]]) (fun _ => .cons (fun (p95 : Tup Val [i64]) =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var flagsBv, Arg.imm 0, ())) fun p96 =>
      .jnz (Arg.var p96.1) (.let_ (Op.mk (.add i64) (Arg.var workPtr, Arg.imm 72, ())) fun p97 =>
        .load i64 (Arg.var p97.1) fun ld0 =>
        .let_ (Op.mk (.add i64) (Arg.var workPtr, Arg.var ld0, ())) fun ps0 =>
        .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "crp_bv64_check"
          (Arg.var cpPtr, Arg.var cpLenBv, Arg.var ccPtr, Arg.var ccLenBv,
           Arg.var ps0.1, Arg.var p95.1, ()) fun cr0 =>
        .group (sig := [[i64]]) (fun _ => .cons (fun r => .ret (Arg.var r.1, ())) .nil)
          fun Js0 =>
        .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var cr0.1, Arg.imm 1, ())) fun c0 =>
        .jnz (Arg.var c0.1) (.jump Js0.1 (Arg.imm 1, ())) (.jump Js0.1 (Arg.imm 0, ())))
        (.let_ (Op.mk (.add i64) (Arg.var workPtr, Arg.imm 72, ())) fun p97 =>
        .load i64 (Arg.var p97.1) fun ld1 =>
        .let_ (Op.mk (.add i64) (Arg.var workPtr, Arg.var ld1, ())) fun ps1 =>
        .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "crp_int_check"
          (Arg.var cpPtr, Arg.var cpLenBv, Arg.var ccPtr, Arg.var ccLenBv,
           Arg.var ps1.1, Arg.var p95.1, ()) fun cr1 =>
        .group (sig := [[i64]]) (fun _ => .cons (fun r => .ret (Arg.var r.1, ())) .nil)
          fun Js1 =>
        .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var cr1.1, Arg.imm 1, ())) fun c1 =>
        .jnz (Arg.var c1.1) (.jump Js1.1 (Arg.imm 1, ())) (.jump Js1.1 (Arg.imm 0, ())))) .nil)
      fun JsSw =>
    .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var p94.1, Arg.imm 1073741824, ())) fun cSw =>
    .jnz (Arg.var cSw.1) (.jump JsSw.1 (Arg.imm 1073741824, ()))
      (.jump JsSw.1 (Arg.var p94.1, ())))) .nil)
  fun JsG =>
  .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var crpModeBv, Arg.imm 2, ())) fun p88 =>
  .jnz (Arg.var p88.1)
    (.let_ (Op.mk (.cmp .uge i64 .bool rfl) (Arg.var posW, Arg.var pwordsBv, ())) fun p89 =>
    .jnz (Arg.var p89.1) (.ret (Arg.imm 0, ()))
    (.let_ (Op.mk (.shl i64) (Arg.var posW, Arg.imm 3, ())) fun p90 =>
    .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64" (Arg.var cpPtr, Arg.var p90.1, ())
      fun p91 =>
    .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p91.1, Arg.imm 0, ())) fun p92 =>
    .jnz (Arg.var p92.1) (.ret (Arg.imm 0, ()))
    (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var p91.1, Arg.var pwordsBv, ())) fun p93 =>
    .jnz (Arg.var p93.1) (.ret (Arg.imm 0, ()))
    (.let_ (Op.mk (.add i64) (Arg.var posW, Arg.imm 1, ())) fun p94 =>
    .let_ (Op.mk (.add i64) (Arg.var p94.1, Arg.var p91.1, ())) fun p95 =>
    .let_ (Op.mk (.cmp .uge i64 .bool rfl) (Arg.var p95.1, Arg.var pwordsBv, ())) fun p96 =>
    .jnz (Arg.var p96.1) (.ret (Arg.imm 0, ()))
    (.let_ (Op.mk (.add i64) (Arg.var posW, Arg.imm 1, ())) fun p97 =>
    .let_ (Op.mk (.add i64) (Arg.var p97.1, Arg.var p91.1, ())) fun p98 =>
    .let_ (Op.mk (.shl i64) (Arg.var p98.1, Arg.imm 3, ())) fun p99 =>
    .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64" (Arg.var cpPtr, Arg.var p99.1, ())
      fun p100 =>
    .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p100.1, Arg.imm 0, ())) fun p101 =>
    .jnz (Arg.var p101.1) (.ret (Arg.imm 0, ()))
    (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var p100.1, Arg.var pwordsBv, ())) fun p102 =>
    .jnz (Arg.var p102.1) (.ret (Arg.imm 0, ()))
    (.let_ (Op.mk (.add i64) (Arg.var p98.1, Arg.imm 1, ())) fun p103 =>
    .let_ (Op.mk (.add i64) (Arg.var p103.1, Arg.var p100.1, ())) fun p104 =>
    .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var p104.1, Arg.var pwordsBv, ())) fun p105 =>
    .jnz (Arg.var p105.1) (.ret (Arg.imm 0, ()))
    (.let_ (Op.mk (.add i64) (Arg.var p98.1, Arg.imm 1, ())) fun p106 =>
    .let_ (Op.mk (.add i64) (Arg.var p106.1, Arg.var p100.1, ())) fun p107 =>
    .let_ (Op.mk (.shl i64) (Arg.var posW, Arg.imm 3, ())) fun p108 =>
    .let_ (Op.mk (.add i64) (Arg.var cpPtr, Arg.var p108.1, ())) fun p109 =>
    .call (as := [i64, i64, i32, i64, i64, i64]) (bs := [i64]) "cpc_crp_justify_item"
      (Arg.var workPtr, Arg.var stepPtr, Arg.imm 1, Arg.var p109.1, Arg.var vmapBasePtr,
       Arg.var nvProfBv, ()) fun rg =>
    .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var rg.1, Arg.imm 0, ())) fun rgc =>
    .jnz (Arg.var rgc.1) (.ret (Arg.imm 0, ())) (.jump JsG.1 (Arg.var p107.1, ()))))))))))
    (.jump JsG.1 (Arg.var posW, ()))

/-- Full QBE tail expression (hypothesis loop + goal branch + engine) for `cpc_check_sub_crp`. -/
private def crpTailExpr
    (workPtr stepPtr cpPtr cpLenBv ccPtr ccLenBv crpModeBv nHypsBv vmapBasePtr
     pwordsBv nvProfBv : Val i64) (flagsBv : Val i32) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i64]]) (fun Js => .cons (fun (q : Tup Val [i64, i64]) =>
    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var q.2.1, Arg.var nHypsBv, ())) fun p87 =>
    .jnz (Arg.var p87.1) (.let_ (Op.mk (.cmp .uge i64 .bool rfl)
    (Arg.var q.1, Arg.var pwordsBv, ())) fun p88 =>
    .jnz (Arg.var p88.1) (.ret (Arg.imm 0, ()))
    (.let_ (Op.mk (.shl i64) (Arg.var q.1, Arg.imm 3, ())) fun p89 =>
    .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64"
    (Arg.var cpPtr, Arg.var p89.1, ()) fun p90 => .let_ (Op.mk (.cmp .eq i64 .bool rfl)
    (Arg.var p90.1, Arg.imm 0, ())) fun p91 => .jnz (Arg.var p91.1) (.ret (Arg.imm 0, ()))
    (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var p90.1, Arg.var pwordsBv, ())) fun p92 =>
    .jnz (Arg.var p92.1) (.ret (Arg.imm 0, ()))
    (.let_ (Op.mk (.add i64) (Arg.var q.1, Arg.imm 1, ())) fun p93 => .let_ (Op.mk (.add i64)
    (Arg.var p93.1, Arg.var p90.1, ())) fun p94 => .let_ (Op.mk (.cmp .ugt i64 .bool rfl)
    (Arg.var p94.1, Arg.var pwordsBv, ())) fun p95 =>
    .jnz (Arg.var p95.1) (.ret (Arg.imm 0, ())) (.let_ (Op.mk (.shl i64)
    (Arg.var q.1, Arg.imm 3, ())) fun p96 => .let_ (Op.mk (.add i64)
    (Arg.var cpPtr, Arg.var p96.1, ())) fun p97 =>
    .call (as := [i64, i64, i32, i64, i64, i64]) (bs := [i64]) "cpc_crp_justify_item"
    (Arg.var workPtr, Arg.var stepPtr, Arg.imm 0, Arg.var p97.1, Arg.var vmapBasePtr,
    Arg.var nvProfBv, ()) fun rj => .let_ (Op.mk (.cmp .eq i64 .bool rfl)
    (Arg.var rj.1, Arg.imm 0, ())) fun rjc => .jnz (Arg.var rjc.1) (.ret (Arg.imm 0, ()))
    (.let_ (Op.mk (.add i64) (Arg.var q.1, Arg.imm 1, ())) fun n1 => .let_ (Op.mk (.add i64)
    (Arg.var n1.1, Arg.var p90.1, ())) fun n2 => .let_ (Op.mk (.add i64)
    (Arg.var q.2.1, Arg.imm 1, ())) fun n3 => .jump Js.1
    (Arg.var n2.1, Arg.var n3.1, ())))))))
    (crpTailAfterLoopExpr workPtr stepPtr cpPtr cpLenBv ccPtr ccLenBv crpModeBv vmapBasePtr
      pwordsBv nvProfBv flagsBv q.1)) .nil)
    fun Js => .jump Js.1 (Arg.imm 2, Arg.imm 0, ())

/-- WP helper for the post-hypothesis goal justification and checker dispatch branch of
    `wp_sub_crp_tail`. -/
private theorem wp_sub_crp_goal_branch {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (hAgree : AgreesSharedSubs Γ)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hJust : Γ.Has "cpc_crp_justify_item" cpcCrpJustifyItemSpec)
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen stepPtr modeFlags : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx pos vmapBaseOff cpOff ccOff : Nat}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {F : Mem 64 → Prop}
    {flagsBv : BitVec 32}
    {cpPtr cpLenBv ccPtr ccLenBv crpModeBv nHypsBv vmapBasePtr nVarsBv profBv
     pwordsBv nvProfBv posW hi : BitVec 64}
    {pwords : List (BitVec 64)} {hypBlocks : List (List (BitVec 64))}
    (hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hscrOffLe : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ workLen.toNat)
    (hstEq : ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c
      ws.state.cur_depth)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hstepPtr : stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hactCopy : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms)
    (hopcCrp : s.header.opc = StepOp.subCrp.toUInt16)
    (hflagsEq : s.header.flags.toNat = flagsBv.toNat) (hflagsLe1 : flagsBv.toNat ≤ 1)
    (hSubExtOk : s.header.flags = 1 → modeAllowSubExt modeFlags = true)
    (hprofFlags : (flagsBv = 0#32 ∧ profBv.toNat = 0) ∨
      (flagsBv = 1#32 ∧ (profBv.toNat = 1 ∨
        (profBv.toNat = 2 ∧ modeAllowReal modeFlags = true))))
    (hcpPtr : cpPtr = certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + cpOff))
    (hccPtr : ccPtr = certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + ccOff))
    (hcpEnd : c.header.layout.auxOff + cpOff + cpLenBv.toNat ≤ cert.length)
    (hccEnd : c.header.layout.auxOff + ccOff + ccLenBv.toNat ≤ cert.length)
    (hdisj : ccLenBv.toNat = 0 ∨ cpOff + cpLenBv.toNat ≤ ccOff ∨ ccOff + ccLenBv.toNat ≤ cpOff)
    (hcp60 : cpLenBv.toNat < 2 ^ 60) (hcc60 : ccLenBv.toNat < 2 ^ 60)
    (hpwords2 : 2 ≤ pwords.length)
    (hpwordsBo : bytes64 pwords = (cert.drop (c.header.layout.auxOff + cpOff)).take cpLenBv.toNat)
    (hpwordsBv : pwordsBv.toNat = pwords.length)
    (hmodeEq : (pwords.getD 0 0#64 >>> 32).toNat = crpModeBv.toNat) (hmodeLe2 : crpModeBv.toNat ≤ 2)
    (hnExprsPos : 0 < (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat)
    (hnHypsEq : nHypsBv.toNat =
      if crpModeBv.toNat = 0 then 0
      else if crpModeBv.toNat = 1 then (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat - 2
      else (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat)
    (hnExprsMode : crpModeBv.toNat ≠ 2 →
      (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat = nHypsBv.toNat + 2)
    (hnVarsMax : nVarsBv.toNat ≤ 0x04000000) (hprofLe2 : profBv.toNat ≤ 2)
    (hnvLo : (nvProfBv &&& 0xFFFFFFFF#64).toNat = nVarsBv.toNat)
    (hprofHi : (nvProfBv >>> 32).toNat = profBv.toNat)
    (hpwordsBo' : bytesOf (t := i64) pwords =
      (cert.drop (c.header.layout.auxOff + cpOff)).take (8 * pwords.length))
    (hpwordsBnd : c.header.layout.auxOff + cpOff + 8 * pwords.length ≤ cert.length)
    (hvmapPtr : vmapBasePtr = certPtr + BitVec.ofNat 64 vmapBaseOff)
    (hvmapBnd : vmapBaseOff + 4 * (1 + nVarsBv.toNat) ≤ cert.length)
    (hvmapOk : ∀ vt ∈ auxVmapTids (cert.drop vmapBaseOff) 0 nVarsBv.toNat,
      vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
      (⟨p, c⟩ : DagView).nodeSortExt vt.toNat =
        (if profBv.toNat = 0 then .bv 64 else if profBv.toNat = 1 then .int else .real))
    (hposGe2 : 2 ≤ posW.toNat) (hhbLen : hypBlocks.length = hi.toNat)
    (hhbPre : (pwords.drop 2).take (posW.toNat - 2) =
      hypBlocks.flatMap (fun b => BitVec.ofNat 64 b.length :: b))
    (hhbOk : ∀ hb ∈ hypBlocks,
      DagClauseJustifies ⟨p, c⟩ premTerms s.header.concl
        (fun ft => DagAtomMatchesCrpItem ⟨p, c⟩ profBv.toNat
          (auxVmapTids (cert.drop vmapBaseOff) 0 nVarsBv.toNat) false false ft hb [])
        (fun ct => DagAtomMatchesCrpItem ⟨p, c⟩ profBv.toNat
          (auxVmapTids (cert.drop vmapBaseOff) 0 nVarsBv.toNat) true false ct hb []))
    (hhiEq : hi.toNat = nHypsBv.toNat)
    (hmL : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) ml)
    (hQ : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
        F) m' →
      (r = 1#64 → RawSubCrpStepOk modeFlags p c s premTerms) → Q (r, ()) m')
    (herr0 : ∀ m', (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
        F) m' → Q (0#64, ()) m') :
    wp Γ Q X (crpTailAfterLoopExpr workPtr stepPtr cpPtr cpLenBv ccPtr ccLenBv crpModeBv
      vmapBasePtr pwordsBv nvProfBv flagsBv posW) ml := by
  let d : DagView := ⟨p, c⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let auxOff := c.header.layout.auxOff
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  let vmapTids := auxVmapTids (cert.drop vmapBaseOff) 0 nVarsBv.toNat
  refine wp_join_state (fun endPos : BitVec 64 => (endPos, ()))
    (fun endPos mx =>
      InvMem mx ∧
      ∃ goal0 goal1 : List (BitVec 64),
        (if crpModeBv.toNat = 2 then endPos = posW
         else
          ∃ (len0 len1 : Nat) (hf0 : posW.toNat + 1 + len0 < pwords.length),
            (pwords[posW.toNat]'(Nat.lt_of_le_of_lt (by omega) hf0)).toNat = len0 ∧
            endPos.toNat = (posW.toNat + 1 + len0) + 1 + len1 ∧
            endPos.toNat ≤ pwords.length ∧
            (pwords[posW.toNat + 1 + len0]'hf0).toNat = len1 ∧
            goal0 = (pwords.drop (posW.toNat + 1)).take len0 ∧
            goal1 = (pwords.drop ((posW.toNat + 1 + len0) + 1)).take len1 ∧
            DagClauseJustifies d premTerms s.header.concl
              (fun ft => DagAtomMatchesCrpItem d profBv.toNat vmapTids true true ft goal0 goal1)
              (fun ct =>
                DagAtomMatchesCrpItem d profBv.toNat vmapTids false true ct goal0 goal1)))
    (fun _ endPos mx ⟨hmx, goal0, goal1, hgoalSpec⟩ => by
      (try dsimp only [Blocks.get_here])
      refine wp_sub_crp_engine (goal0 := goal0) (goal1 := goal1) hAgree hworkFit hscrOffLe
        hstEq hcertFit hopcCrp hflagsEq
        hflagsLe1 hSubExtOk hprofFlags hcpPtr hccPtr hcpEnd hccEnd hdisj hcp60 hcc60 hpwords2
        hpwordsBo hpwordsBv hmodeEq hmodeLe2 hnExprsPos hnHypsEq (hhbLen.trans hhiEq) hvmapOk
        hhbOk (fun hendEq => ?_) hmx hQ
      by_cases hm2 : crpModeBv.toNat = 2
      · simp only [hm2, ↓reduceIte] at hgoalSpec ⊢
        rw [← hhbPre, ← hgoalSpec, hendEq, List.take_of_length_le (by simp)]
      · simp only [hm2, ↓reduceIte] at hgoalSpec ⊢
        rcases hgoalSpec with ⟨l0, l1, hf0, hl0, he2, _, hl1, rfl, rfl, hjG⟩
        exact ⟨hnExprsMode hm2,
          (crp_goal_split hposGe2 hf0 hl0 (he2.symm.trans hendEq) hl1 hhbPre).1, hjG⟩)
    (fun _ hJg => ?_)
  c0_hstraight; refine wp_jnz_split' (fun hmNe2B => ?_) (fun hmEq2B => ?_)
  · have hmNe2 : crpModeBv.toNat ≠ 2 := fun h =>
      (bne_iff_ne.mp (by dsimp only [Arg.val] at hmNe2B; exact hmNe2B))
        (BitVec.eq_of_toNat_eq h)
    have herr0L : Q (0#64, ()) ml := herr0 ml hmL
    guard_crp0 herr0L, hposLtB
    have hposLt : posW.toNat < pwords.length := by
      dsimp only [Arg.val] at hposLtB
      have : ¬ pwordsBv.toNat ≤ posW.toNat := by simpa [BitVec.ule] using hposLtB
      omega
    have hmCertL : (bytes certPtr cert ⋆
        (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) ml :=
      sep_cast hmL (by ac_rfl)
    have hp8 : (posW <<< (3 : Nat)).toNat = 8 * posW.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
    refine ⟨certPtr, cert, auxOff + cpOff, _, hcpPtr, hcertFit,
      by rw [hp8]; omega, hmCertL, ?_⟩
    rw [hp8, auxRd64_slice_i64_crp hpwordsBnd hpwordsBo' hposLt]
    let len0Bv := pwords[posW.toNat]'hposLt
    guard_crp0 herr0L, hl0NzB; guard_crp0 herr0L, hl0LeB; guard_crp0 herr0L, hf0LtB
    have hl0Pos : 1 ≤ len0Bv.toNat := by
      have hne : len0Bv ≠ 0#64 :=
        of_decide_eq_false (by dsimp only [Arg.val] at hl0NzB; exact hl0NzB)
      have : len0Bv.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
    have hl0Le : len0Bv.toNat ≤ pwords.length := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hl0LeB
      have : ¬ pwordsBv.toNat < len0Bv.toNat := by simpa [BitVec.ult] using hl0LeB
      omega
    have hpos1N : ((posW + 1#64) + len0Bv).toNat = posW.toNat + 1 + len0Bv.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hf0Lt : posW.toNat + 1 + len0Bv.toNat < pwords.length := by
      dsimp only [Arg.val] at hf0LtB
      have : ¬ pwordsBv.toNat ≤ ((posW + 1#64) + len0Bv).toNat := by
        simpa [BitVec.ule] using hf0LtB
      omega
    let pos1Bv : Val i64 := (posW + (1 : Val i64)) + len0Bv
    have hp1_8 : (pos1Bv <<< (OfNat.ofNat 3 : Nat)).toNat =
        8 * (posW.toNat + 1 + len0Bv.toNat) := by
      change (((posW + 1#64) + len0Bv) <<< (3 : Nat)).toNat = _
      rw [BitVec.toNat_shiftLeft, hpos1N, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega)]; omega
    c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
    refine ⟨certPtr, cert, auxOff + cpOff, _, hcpPtr, hcertFit,
      by rw [hp1_8]; omega, hmCertL, ?_⟩
    rw [hp1_8, auxRd64_slice_i64_crp hpwordsBnd hpwordsBo' hf0Lt]
    let len1Bv := pwords[posW.toNat + 1 + len0Bv.toNat]'hf0Lt
    guard_crp0 herr0L, hl1NzB; guard_crp0 herr0L, hl1LeB; guard_crp0 herr0L, hf1LeB
    have hl1Pos : 1 ≤ len1Bv.toNat := by
      have hne : len1Bv ≠ 0#64 :=
        of_decide_eq_false (by dsimp only [Arg.val] at hl1NzB; exact hl1NzB)
      have : len1Bv.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
    have hl1Le : len1Bv.toNat ≤ pwords.length := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hl1LeB
      have : ¬ pwordsBv.toNat < len1Bv.toNat := by simpa [BitVec.ult] using hl1LeB
      omega
    have hpos2N : ((pos1Bv + (1 : Val i64)) + len1Bv).toNat =
        (posW.toNat + 1 + len0Bv.toNat) + 1 + len1Bv.toNat := by
      change ((((posW + 1#64) + len0Bv) + 1#64) + len1Bv).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_add, hpos1N,
        show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hf1Le : (posW.toNat + 1 + len0Bv.toNat) + 1 + len1Bv.toNat ≤ pwords.length := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hf1LeB
      rw [BitVec.ult, decide_eq_false_iff_not] at hf1LeB
      rw [hpos2N, hpwordsBv] at hf1LeB; omega
    let goal0 := (pwords.drop (posW.toNat + 1)).take len0Bv.toNat
    let goal1 := (pwords.drop ((posW.toNat + 1 + len0Bv.toNat) + 1)).take len1Bv.toNat
    rcases crp_block_at (Nat.le_of_lt hf0Lt) (rfl : len0Bv.toNat = len0Bv.toNat) with
      ⟨hg0L, hblk0⟩
    rcases crp_block_at hf1Le (rfl : len1Bv.toNat = len1Bv.toNat) with ⟨hg1L, hblk1⟩
    have hpairBlk : (pwords.drop posW.toNat).take ((1 + len0Bv.toNat) + (1 + len1Bv.toNat)) =
        (BitVec.ofNat 64 goal0.length :: goal0) ++ (BitVec.ofNat 64 goal1.length :: goal1) := by
      rw [list_take_add_crp, hblk0, List.drop_drop,
        show posW.toNat + (1 + len0Bv.toNat) = posW.toNat + 1 + len0Bv.toNat by omega, hblk1]
    rcases bytesOf64_subslice_crp hpwordsBnd hpwordsBo' posW.toNat
      ((1 + len0Bv.toNat) + (1 + len1Bv.toNat)) (by omega) with ⟨_, hsubBoG⟩
    rw [hpairBlk] at hsubBoG
    have hitemPtrG : cpPtr + (posW <<< (3 : Nat)) =
        certPtr + BitVec.ofNat 64 (auxOff + cpOff + 8 * posW.toNat) := by
      rw [hcpPtr, show (posW <<< (3 : Nat)) = BitVec.ofNat 64 (8 * posW.toNat) from
        BitVec.eq_of_toNat_eq (by rw [hp8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]),
        ptr_add_ofNat_assoc]
    c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hJust
    refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
      auxOff + cpOff + 8 * posW.toNat, vmapBaseOff, goal0, goal1, F,
      hstepPtr, hactCopy, Or.inr rfl,
      by rw [hnvLo]; exact hnVarsMax, by rw [hprofHi]; exact hprofLe2,
      by rw [hg0L]; exact hl0Pos, fun _ => by rw [hg1L]; exact hl1Pos,
      hitemPtrG,
      by change auxOff + cpOff + 8 * posW.toNat +
           8 * ((BitVec.ofNat 64 goal0.length :: goal0) ++
             (BitVec.ofNat 64 goal1.length :: goal1)).length ≤ cert.length
         rw [List.length_append, List.length_cons, List.length_cons, hg0L, hg1L]; omega,
      by change bytesOf (t := i64) ((BitVec.ofNat 64 goal0.length :: goal0) ++
           (BitVec.ofNat 64 goal1.length :: goal1)) =
           (cert.drop (auxOff + cpOff + 8 * posW.toNat)).take
             (8 * ((BitVec.ofNat 64 goal0.length :: goal0) ++
               (BitVec.ofNat 64 goal1.length :: goal1)).length)
         conv => rhs; rw [List.length_append, List.length_cons, List.length_cons, hg0L, hg1L,
           show 8 * (len0Bv.toNat + 1 + (len1Bv.toNat + 1)) =
             8 * ((1 + len0Bv.toNat) + (1 + len1Bv.toNat)) by omega]
         exact hsubBoG,
      hvmapPtr, by rw [hnvLo]; exact hvmapBnd,
      by rw [hnvLo, hprofHi]; exact hvmapOk, hmL, fun rg mlG hrg01 hmG hrgOk => ?_⟩
    guard_crp0 (herr0 mlG hmG), hrgNzB
    c0_hfast_nogrp_nobound
    have hgOk := hrgOk (hrg01.resolve_left
      (of_decide_eq_false (by dsimp only [Arg.val] at hrgNzB; exact hrgNzB)))
    dsimp only at hgOk; rw [hnvLo, hprofHi] at hgOk
    refine hJg ((pos1Bv + (1 : Val i64)) + len1Bv) mlG ⟨hmG, goal0, goal1, ?_⟩
    simp only [hmNe2, ↓reduceIte]
    exact ⟨len0Bv.toNat, len1Bv.toNat, hf0Lt, rfl, hpos2N,
      by rw [hpos2N]; exact hf1Le, rfl, rfl, rfl, hgOk⟩
  · c0_hfast_nogrp_nobound
    have hmEq2 : crpModeBv.toNat = 2 := by
      have h1 : crpModeBv = 2#64 :=
        bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hmEq2B; exact hmEq2B)
      rw [h1]; rfl
    exact hJg posW ml ⟨hmL, [], [], by simp [hmEq2]⟩

private theorem wp_sub_crp_tail {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAgree : AgreesSharedSubs Γ)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hJust : Γ.Has "cpc_crp_justify_item" cpcCrpJustifyItemSpec)
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen stepPtr modeFlags : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx pos vmapBaseOff : Nat}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {F : Mem 64 → Prop}
    {flagsBv : BitVec 32}
    {cpPtr cpLenBv ccPtr ccLenBv crpModeBv nHypsBv vmapBasePtr nVarsBv profBv
     pwordsBv nvProfBv : BitVec 64}
    {cpOff ccOff : Nat} {pwords : List (BitVec 64)}
    (hstepPtr : stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms)
    (hopcCrp : s.header.opc = StepOp.subCrp.toUInt16)
    (hflagsEq : s.header.flags.toNat = flagsBv.toNat) (hflagsLe1 : flagsBv.toNat ≤ 1)
    (hSubExtOk : s.header.flags = 1 → modeAllowSubExt modeFlags = true)
    (hprofFlags : (flagsBv = 0#32 ∧ profBv.toNat = 0) ∨
      (flagsBv = 1#32 ∧ (profBv.toNat = 1 ∨
        (profBv.toNat = 2 ∧ modeAllowReal modeFlags = true))))
    (hcpPtr : cpPtr = certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + cpOff))
    (hccPtr : ccPtr = certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + ccOff))
    (hcpEnd : c.header.layout.auxOff + cpOff + cpLenBv.toNat ≤ cert.length)
    (hccEnd : c.header.layout.auxOff + ccOff + ccLenBv.toNat ≤ cert.length)
    (hdisj : ccLenBv.toNat = 0 ∨ cpOff + cpLenBv.toNat ≤ ccOff ∨ ccOff + ccLenBv.toNat ≤ cpOff)
    (hcp60 : cpLenBv.toNat < 2 ^ 60) (hcc60 : ccLenBv.toNat < 2 ^ 60)
    (hpwords8 : 8 * pwords.length = cpLenBv.toNat) (hpwords2 : 2 ≤ pwords.length)
    (hpwordsBo : bytes64 pwords = (cert.drop (c.header.layout.auxOff + cpOff)).take cpLenBv.toNat)
    (hpwordsBv : pwordsBv.toNat = pwords.length)
    (hmodeEq : (pwords.getD 0 0#64 >>> 32).toNat = crpModeBv.toNat) (hmodeLe2 : crpModeBv.toNat ≤ 2)
    (hnExprsPos : 0 < (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat)
    (hnHypsEq : nHypsBv.toNat =
      if crpModeBv.toNat = 0 then 0
      else if crpModeBv.toNat = 1 then (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat - 2
      else (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat)
    (hnExprsMode : crpModeBv.toNat ≠ 2 →
      (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat = nHypsBv.toNat + 2)
    (hnHypsMax : nHypsBv.toNat ≤ 256) (hnVarsMax : nVarsBv.toNat ≤ 0x04000000)
    (hvmapPtr : vmapBasePtr = certPtr + BitVec.ofNat 64 vmapBaseOff)
    (hvmapBnd : vmapBaseOff + 4 * (1 + nVarsBv.toNat) ≤ cert.length)
    (hvmapOk : ∀ vt ∈ auxVmapTids (cert.drop vmapBaseOff) 0 nVarsBv.toNat,
      vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
      (⟨p, c⟩ : DagView).nodeSortExt vt.toNat =
        (if profBv.toNat = 0 then .bv 64 else if profBv.toNat = 1 then .int else .real))
    (hnvProfEq : nvProfBv = nVarsBv ||| (profBv <<< 32))
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hQ : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
        F) m' →
      (r = 1#64 → RawSubCrpStepOk modeFlags p c s premTerms) → Q (r, ()) m') :
    wp Γ Q X (crpTailExpr workPtr stepPtr cpPtr cpLenBv ccPtr ccLenBv crpModeBv nHypsBv
      vmapBasePtr pwordsBv nvProfBv flagsBv) m := by
  let d : DagView := ⟨p, c⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let auxOff := c.header.layout.auxOff
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have herr0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hactCopy := hact
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, _⟩
  have hinv := rawDagCtx_inv hctx; have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨hcf, hcertFit, _, _, htotNLt⟩
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    rw [← hinv.2.2.1, ← hinv.2.2.2.1] at htotNLt; exact Nat.lt_trans htotNLt (by decide)
  have hscrOffLe : wl.scratchOff ≤ workLen.toNat :=
    Nat.le_trans (workLayout_props p.header.nNodes.toNat c.header htotN32).2.2.2.2.2.2.2.2.2.2.2.1
      hwlLe
  have hpwordsBo' : bytesOf (t := i64) pwords =
      (cert.drop (auxOff + cpOff)).take (8 * pwords.length) := by
    rw [bytesOf_i64_eq_bytes64, hpwords8]; exact hpwordsBo
  have hpwordsBnd : auxOff + cpOff + 8 * pwords.length ≤ cert.length := by
    dsimp [auxOff]; rw [hpwords8]; exact hcpEnd
  have hprofLe2 : profBv.toNat ≤ 2 := by
    rcases hprofFlags with ⟨_, h0⟩ | ⟨_, h1 | ⟨h2, _⟩⟩ <;> omega
  rcases crp_pack_nv_prof (nVars := nVarsBv) (prof := profBv) (by omega) (by omega) with
    ⟨hnvLo, hprofHi⟩
  rw [← hnvProfEq] at hnvLo hprofHi
  let vmapTids := auxVmapTids (cert.drop vmapBaseOff) 0 nVarsBv.toNat
  refine wp_loop_inv (ts := [i64, i64])
    (fun (posW, hi, ()) ml =>
      2 ≤ posW.toNat ∧ posW.toNat ≤ pwords.length ∧ hi.toNat ≤ nHypsBv.toNat ∧ InvMem ml ∧
      ∃ hypBlocks : List (List (BitVec 64)),
        hypBlocks.length = hi.toNat ∧
        (pwords.drop 2).take (posW.toNat - 2) =
          hypBlocks.flatMap (fun b => BitVec.ofNat 64 b.length :: b) ∧
        ∀ hb ∈ hypBlocks,
          DagClauseJustifies d premTerms s.header.concl
            (fun ft => DagAtomMatchesCrpItem d profBv.toNat vmapTids false false ft hb [])
            (fun ct => DagAtomMatchesCrpItem d profBv.toNat vmapTids true false ct hb []))
    (fun (_, hi, ()) _ => nHypsBv.toNat - hi.toNat)
    (fun _ hJ0 => by
      c0_hfast_nogrp_nobound
      exact hJ0 (2#64, 0#64, ()) m
        ⟨by decide, hpwords2, Nat.zero_le _, hm, [], rfl, rfl, fun _ h => by cases h⟩)
    (fun _ ⟨posW, hi, ⟨⟩⟩ ml ⟨hposGe2, hposLe, hhiLe, hmL, hypBlocks, hhbLen, hhbPre, hhbOk⟩
      ihH => ?_)
  (try dsimp only [Blocks.get_here]); c0_hstraight
  refine wp_jnz_split' (fun hhiLtB => ?_) (fun hhiGeB => ?_)
  · have hhiLt : hi.toNat < nHypsBv.toNat := by
      dsimp only [Arg.val] at hhiLtB; simpa [BitVec.ult] using hhiLtB
    have herr0L : Q (0#64, ()) ml := herr0 ml hmL
    guard_crp0 herr0L, hposLtB
    have hposLt : posW.toNat < pwords.length := by
      dsimp only [Arg.val] at hposLtB
      have : ¬ pwordsBv.toNat ≤ posW.toNat := by simpa [BitVec.ule] using hposLtB
      omega
    have hmCertL : (bytes certPtr cert ⋆
        (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) ml :=
      sep_cast hmL (by dsimp [InvMem]; ac_rfl)
    have hp8 : (posW <<< (3 : Nat)).toNat = 8 * posW.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
    refine ⟨certPtr, cert, auxOff + cpOff, _, hcpPtr, hcertFit, by rw [hp8]; omega, hmCertL, ?_⟩
    rw [hp8, auxRd64_slice_i64_crp hpwordsBnd hpwordsBo' hposLt]
    let lenHBv := pwords[posW.toNat]'hposLt
    guard_crp0 herr0L, hlenHNzB; guard_crp0 herr0L, hlenHLeB; guard_crp0 herr0L, hfitHB
    have hlenHPos : 1 ≤ lenHBv.toNat := by
      have hne : lenHBv ≠ 0#64 :=
        of_decide_eq_false (by dsimp only [Arg.val] at hlenHNzB; exact hlenHNzB)
      have : lenHBv.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
    have hlenHLe : lenHBv.toNat ≤ pwords.length := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hlenHLeB
      have : ¬ pwordsBv.toNat < lenHBv.toNat := by simpa [BitVec.ult] using hlenHLeB
      omega
    have hnextH : ((posW + 1#64) + lenHBv).toNat = posW.toNat + 1 + lenHBv.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hfitH : posW.toNat + 1 + lenHBv.toNat ≤ pwords.length := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hfitHB
      have : ¬ pwordsBv.toNat < ((posW + 1#64) + lenHBv).toNat := by
        simpa [BitVec.ult] using hfitHB
      omega
    let hb := (pwords.drop (posW.toNat + 1)).take lenHBv.toNat
    rcases crp_block_at hfitH (rfl : (pwords[posW.toNat]'hposLt).toNat = lenHBv.toNat) with
      ⟨hhbL, hblkH⟩
    rcases bytesOf64_subslice_crp hpwordsBnd hpwordsBo' posW.toNat (1 + lenHBv.toNat) (by omega)
      with ⟨_, hsubBoH⟩
    rw [hblkH] at hsubBoH
    have hitemPtrH : cpPtr + (posW <<< (3 : Nat)) =
        certPtr + BitVec.ofNat 64 (auxOff + cpOff + 8 * posW.toNat) := by
      rw [hcpPtr, show (posW <<< (3 : Nat)) = BitVec.ofNat 64 (8 * posW.toNat) from
        BitVec.eq_of_toNat_eq (by rw [hp8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]),
        ptr_add_ofNat_assoc]
    c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hJust
    refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
      auxOff + cpOff + 8 * posW.toNat, vmapBaseOff, hb, [], F,
      hstepPtr, hactCopy, Or.inl rfl,
      by rw [hnvLo]; exact hnVarsMax, by rw [hprofHi]; exact hprofLe2,
      by rw [hhbL]; exact hlenHPos, (fun h => by cases h),
      hitemPtrH,
      by change _ + 8 * (BitVec.ofNat 64 hb.length :: hb).length ≤ _
         rw [List.length_cons, hhbL]; omega,
      by change bytesOf (t := i64) (BitVec.ofNat 64 hb.length :: hb) =
           (cert.drop (auxOff + cpOff + 8 * posW.toNat)).take
             (8 * (BitVec.ofNat 64 hb.length :: hb).length)
         conv => rhs; rw [List.length_cons, hhbL,
           show 8 * (lenHBv.toNat + 1) = 8 * (1 + lenHBv.toNat) by omega]
         exact hsubBoH,
      hvmapPtr, by rw [hnvLo]; exact hvmapBnd,
      by rw [hnvLo, hprofHi]; exact hvmapOk, hmL, fun rj mlJ hrj01 hmJ hrjOk => ?_⟩
    guard_crp0 (herr0 mlJ hmJ), hrjNzB
    c0_hfast_nogrp_nobound
    have hjOk := hrjOk (hrj01.resolve_left
      (of_decide_eq_false (by dsimp only [Arg.val] at hrjNzB; exact hrjNzB)))
    dsimp only at hjOk; rw [hnvLo, hprofHi] at hjOk
    have hhi1 : (hi + 1#64).toNat = hi.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    refine ihH ((posW + 1#64) + lenHBv, hi + 1#64, ()) mlJ
      (by dsimp only; rw [hhi1]; omega)
      ⟨by rw [hnextH]; omega, by rw [hnextH]; exact hfitH, by rw [hhi1]; omega, hmJ,
       hypBlocks ++ [hb], by rw [List.length_append, hhbLen, hhi1]; rfl,
       by rw [hnextH]; exact crp_hyp_list_snoc hposGe2 hfitH rfl hhbPre,
       fun b hbMem => (List.mem_append.mp hbMem).elim (hhbOk b)
         (fun h1 => by rw [List.mem_singleton.mp h1]; exact hjOk)⟩
  · have hhiEq : hi.toNat = nHypsBv.toNat := by
      dsimp only [Arg.val] at hhiGeB
      have : ¬ hi.toNat < nHypsBv.toNat := by simpa [BitVec.ult] using hhiGeB
      omega
    exact wp_sub_crp_goal_branch hAgree hAux64 hJust hworkFit hscrOffLe hstEq hcertFit hstepPtr
      hactCopy hopcCrp hflagsEq hflagsLe1 hSubExtOk hprofFlags hcpPtr hccPtr hcpEnd hccEnd hdisj
      hcp60 hcc60 hpwords2 hpwordsBo hpwordsBv hmodeEq hmodeLe2 hnExprsPos hnHypsEq hnExprsMode
      hnVarsMax hprofLe2 hnvLo hprofHi hpwordsBo' hpwordsBnd hvmapPtr hvmapBnd hvmapOk hposGe2
      hhbLen hhbPre hhbOk hhiEq hmL hQ herr0

local macro "step_crp_prof_and_vmap" m:ident "," sh:ident "," modeFlags:ident ","
    arithKindBv:ident "," nVarsBv:ident "," vmapBaseOff:ident "," auxOff:ident ","
    vmapOffBv:ident "," hdrWords:ident "," in0:ident "," cert:ident "," certPtr:ident ","
    d:ident "," hAux32:ident "," hSpack:ident "," hvbPtr:ident "," hcertFit:ident ","
    hmCert0:ident "," hmSt0:ident "," ws:ident "," herr0M:ident "," hstTotN:ident ","
    hnodePack:ident "," haNodesSz:ident "," hdag:ident "," hnbEq:ident "," hmBufs0:ident ","
    profBv:ident "," hprofFlags:ident "," hvmapOk:ident : tactic =>
  `(tactic| (
    refine wp_join_same (ts := [i64, i64])
      (fun (pB, wsB, ()) =>
        wsB = crpWantSpack pB.toNat ∧
        (((($sh).opc_flags >>> 16) = 0#32 ∧ pB.toNat = 0) ∨
         ((($sh).opc_flags >>> 16) = 1#32 ∧
           (pB.toNat = 1 ∨ (pB.toNat = 2 ∧ modeAllowReal $modeFlags = true)))))
      (fun _ ⟨$profBv, wantSpBv, ⟨⟩⟩ ⟨hwantSpEq, $hprofFlags⟩ => ?_)
      (fun _ hJprof => by
        refine wp_jnz_split' (fun hfl1B => ?_) (fun hflNe1B => ?_)
        · have hfl1 : (($sh).opc_flags >>> 16) = 1#32 :=
            of_decide_eq_true (by dsimp only [Arg.val] at hfl1B; exact hfl1B)
          guard_crp0 $herr0M, hakLe1B
          have hakLe1 : ($arithKindBv).toNat ≤ 1 := by
            dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hakLe1B
            have : ¬ 1 < ($arithKindBv).toNat := by simpa [BitVec.ult] using hakLe1B
            omega
          refine wp_join_same (ts := [])
            (fun _ => ($arithKindBv).toNat = 1 → modeAllowReal $modeFlags = true)
            (fun _ _ hrealOk => ?_)
            (fun _ hJreal => by
              c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun hakNe1B => ?_)
              · guard_crp0 $herr0M, hmRealB; c0_hfast_nogrp_nobound
                exact hJreal () fun _ => bne_iff_ne.mpr
                  (of_decide_eq_false (by dsimp only [Arg.val] at hmRealB; exact hmRealB))
              · c0_hfast_nogrp_nobound; exact hJreal () fun h1 =>
                  absurd (BitVec.eq_of_toNat_eq h1)
                    (of_decide_eq_false (by dsimp only [Arg.val] at hakNe1B; exact hakNe1B)))
          (try dsimp only [Blocks.get_here])
          refine wp_join_same (ts := [i64])
            (fun (pBv, ()) => pBv.toNat = if ($arithKindBv).toNat = 0 then 1 else 2)
            (fun _ ⟨pBv, ⟨⟩⟩ hpDef => ?_)
            (fun _ hJp => by
              c0_hstraight; refine wp_jnz_split'
                (fun h0B => by
                  c0_hfast_nogrp_nobound; apply hJp
                  have h0 : $arithKindBv = 0#64 :=
                    of_decide_eq_true (by dsimp only [Arg.val] at h0B; exact h0B)
                  simp [h0])
                (fun hn0B => by
                  c0_hfast_nogrp_nobound; apply hJp
                  have hn0 : ($arithKindBv).toNat ≠ 0 := fun h =>
                    of_decide_eq_false (by dsimp only [Arg.val] at hn0B; exact hn0B)
                      (BitVec.eq_of_toNat_eq h)
                  simp [hn0]))
          (try dsimp only [Blocks.get_here])
          refine wp_join_same (ts := [i64])
            (fun (wsBv, ()) => wsBv = crpWantSpack pBv.toNat)
            (fun _ ⟨wsBv, ⟨⟩⟩ hwsDef => by
              dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
              refine hJprof (pBv, wsBv, ()) ⟨hwsDef, Or.inr ⟨hfl1, ?_⟩⟩
              by_cases h0 : ($arithKindBv).toNat = 0
              · left; simp [hpDef, h0]
              · right; have h1 : ($arithKindBv).toNat = 1 := by omega
                exact ⟨by simp [hpDef, h0], hrealOk h1⟩)
            (fun _ hJws => by
              c0_hstraight; refine wp_jnz_split'
                (fun h0B => by
                  c0_hfast_nogrp_nobound; apply hJws
                  have h0 : $arithKindBv = 0#64 :=
                    of_decide_eq_true (by dsimp only [Arg.val] at h0B; exact h0B)
                  rw [hpDef]; simp [h0, crpWantSpack])
                (fun hn0B => by
                  c0_hfast_nogrp_nobound; apply hJws
                  have hn0 : ($arithKindBv).toNat ≠ 0 := fun h =>
                    of_decide_eq_false (by dsimp only [Arg.val] at hn0B; exact hn0B)
                      (BitVec.eq_of_toNat_eq h)
                  have hp2 : pBv.toNat = 2 := by simp [hpDef, hn0]
                  rw [hp2]; rfl))
        · c0_hfast_nogrp_nobound
          have hfl0 : (($sh).opc_flags >>> 16) = 0#32 := by
            have hne : (($sh).opc_flags >>> 16) ≠ 1#32 :=
              of_decide_eq_false (by dsimp only [Arg.val] at hflNe1B; exact hflNe1B)
            have : (($sh).opc_flags >>> 16).toNat ≠ 1 := fun h => hne (BitVec.eq_of_toNat_eq h)
            exact BitVec.eq_of_toNat_eq (by change (($sh).opc_flags >>> 16).toNat = 0; omega)
          exact hJprof _ ⟨rfl, Or.inl ⟨hfl0, rfl⟩⟩)
    (try dsimp only [Blocks.get_here])
    have hprofLe2 : ($profBv).toNat ≤ 2 := by
      rcases ($hprofFlags) with ⟨_, h0⟩ | ⟨_, h1 | ⟨h2, _⟩⟩ <;> omega
    let $vmapBaseOff := $auxOff + ($vmapOffBv).toNat + 4 * ($hdrWords - 1)
    refine wp_loop_inv (ts := [i64])
      (fun (vBv, ()) ml => ml = $m ∧ vBv.toNat ≤ ($nVarsBv).toNat ∧
        ∀ k < vBv.toNat,
          let vt := UInt32.ofNat (auxRd32 (($cert).drop $vmapBaseOff) (4 * (1 + k))).toNat
          vt.toNat < ($d).nNodes ∧
          ($d).nodeSortExt vt.toNat =
            (if ($profBv).toNat = 0 then .bv 64 else if ($profBv).toNat = 1 then .int else .real))
      (fun (vBv, ()) _ => ($nVarsBv).toNat - vBv.toNat)
      (fun _ hJv0 => by
        c0_hfast_nogrp_nobound
        exact hJv0 (0#64, ()) $m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
      (fun _ ⟨vBv, ⟨⟩⟩ ml ⟨hmlEq, hvLe, hvOk⟩ ihV => ?_)
    subst ml; (try dsimp only [Blocks.get_here]); c0_hstraight
    refine wp_jnz_split' (fun hvLtB => ?_) (fun hvGeB => ?_)
    · have hvLt : vBv.toNat < ($nVarsBv).toNat := by
        dsimp only [Arg.val] at hvLtB; simpa [BitVec.ult] using hvLtB
      have hvOff : (((1 : Val i64) + vBv) <<< (OfNat.ofNat 2 : Nat)).toNat =
          4 * (1 + vBv.toNat) := by
        change ((1#64 + vBv) <<< (2 : Nat)).toNat = _
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hAux32
      refine ⟨$certPtr, $cert, $vmapBaseOff, _, $hvbPtr, $hcertFit, by rw [hvOff]; omega,
        $hmCert0, ?_⟩
      rw [hvOff]; c0_hstraight
      refine wp_load_state_u32 108 $hmSt0 (congrArg (_ + ·) rfl) (by decide)
        ($ws).state.slice_total_nodes ?_
      guard_crp0 $herr0M, hvtLtB
      let vtid64 := auxRd32 $cert ($vmapBaseOff + 4 * (1 + vBv.toNat))
      have hvtLt : vtid64.toNat < ($d).nNodes := by
        dsimp only [Arg.val] at hvtLtB
        have : ¬ (BitVec.setWidth 64 ($ws).state.total_nodes).toNat ≤ vtid64.toNat := by
          simpa [BitVec.ule] using hvtLtB
        rw [bv32_setWidth64_toNat, ($hstTotN)] at this; omega
      have hvt32 : (BitVec.setWidth 32 vtid64).toNat = vtid64.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (auxRd32_lt _ _)]
      have hnpVt := $hnodePack vtid64.toNat (by rw [($haNodesSz)]; exact hvtLt)
      c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hSpack
      refine ⟨true, $in0, $cert, _, $hdag, by rw [hvt32, ($hnbEq)]; exact hvtLt,
        by rw [hvt32]; exact hnpVt.1, $hmBufs0, ?_⟩
      rw [hvt32]; guard_crp0 $herr0M, hvtSpB
      have hvtSpEq : rawNodeSpack $in0 $cert vtid64.toNat = crpWantSpack ($profBv).toNat := by
        rw [← (hwantSpEq)]
        exact bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hvtSpB; exact hvtSpB)
      have hvtSort : ($d).nodeSortExt vtid64.toNat =
          (if ($profBv).toNat = 0 then .bv 64
           else if ($profBv).toNat = 1 then .int else .real) := by
        have hvtM := hnpVt.2.2; rw [hvtSpEq] at hvtM
        exact crp_sort_of_wantSpack hprofLe2 hvtM
      c0_hfast_nogrp_nobound
      have hv1 : (vBv + 1#64).toNat = vBv.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine ihV (vBv + 1#64, ()) $m (by dsimp only; rw [hv1]; omega)
        ⟨rfl, by rw [hv1]; omega, fun k hk => ?_⟩
      rw [hv1] at hk
      by_cases hlt : k < vBv.toNat
      · exact hvOk k hlt
      · have hkEq : k = vBv.toNat := by omega
        subst hkEq; dsimp only
        rw [auxRd32_drop, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _)]
        exact ⟨hvtLt, hvtSort⟩
    have hvEq : vBv.toNat = ($nVarsBv).toNat := by
      dsimp only [Arg.val] at hvGeB
      have : ¬ vBv.toNat < ($nVarsBv).toNat := by simpa [BitVec.ult] using hvGeB
      omega
    have $hvmapOk : ∀ vt ∈ auxVmapTids (($cert).drop $vmapBaseOff) 0 ($nVarsBv).toNat,
        vt.toNat < ($d).nNodes ∧
        ($d).nodeSortExt vt.toNat =
          (if ($profBv).toNat = 0 then .bv 64
           else if ($profBv).toNat = 1 then .int else .real) := by
      intro vt hvt; unfold auxVmapTids at hvt
      rcases List.mem_map.mp hvt with ⟨k, hk, hvtEq⟩
      rw [List.mem_range, ← hvEq] at hk; rw [← hvtEq]; exact hvOk k hk))

/-- Extract verified step index bounds, step header fields, and `flags` from
    `RawStepRuleActiveCtx` and `decodeCert` step encoding invariants. -/
private theorem crp_step_hdr_facts {wfMode : WfMode}
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx pos : Nat} {ws : CpcWork} {s : StepRec}
    {premTerms : List TermId}
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms) :
    stepIdx < c.steps.size ∧
    (let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
     stepOff + 4 * c.header.stepWords.toNat ≤ cert.length ∧
     pos + 4 + s.header.nPrem.toNat + s.header.nArg.toNat ≤ c.header.stepWords.toNat ∧
     s.header.opc.toNat = (sh.opc_flags &&& 0xFFFF#32).toNat ∧
     s.header.nPrem = UInt32.ofBitVec sh.n_prem ∧
     s.header.nArg = UInt32.ofBitVec sh.n_arg ∧
     s.header.flags.toNat = (sh.opc_flags >>> 16).toNat) := by
  rcases hact with ⟨hctx, _, _, _, _, _, _, _, hstepLt, hsAt, hposEnc, _⟩
  have hinv := rawDagCtx_inv hctx
  have hstepLtA : stepIdx < c.steps.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hstepLt
  have hsEq : c.steps[stepIdx]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    simpa [hsEq, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEncCons with
    ⟨_, _, _, _, _, hstepBnd, hnextLe, hhdrMatch, _⟩
  let sh := stepHdrAt cert (c.header.layout.stepOff + 4 * pos)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with ⟨_, hopcW, _, _, hnPremW, hnArgW⟩
  have hflagsNat : s.header.flags.toNat = (sh.opc_flags >>> 16).toNat := by
    rw [← hhdrMatch]; dsimp only [CpcStepHdr.toWire, StepHeader.ofRaw]
    change (sh.opc_flags >>> 16).toNat % 2 ^ 16 = (sh.opc_flags >>> 16).toNat
    have := sh.opc_flags.isLt; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at *
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨hstepLtA, hstepBnd, hnextLe, hopcW, hnPremW, hnArgW, hflagsNat⟩

/-- WP helper for reading one 32-bit step argument word via `cpc_rd_u32`. -/
private theorem wp_crp_rd_u32_arg {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {stepPtr certPtr : Val i64} {cert : List UInt8} {hmCertR : Mem 64 → Prop}
    {baseOff : Nat} (kOff : Nat) {aIdx : Arg Val i64} {cont : Tup Val [i32] → Expr Val Cont [i64]}
    (hstepSub : stepPtr = certPtr + BitVec.ofNat 64 (4 * baseOff))
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hm : (bytes certPtr cert ⋆ hmCertR) m)
    (ha : aIdx.val.toNat = kOff)
    (hbound : 4 * (baseOff + kOff) + 4 ≤ cert.length)
    (hk : wp Γ Q X (cont (BitVec.ofNat 32 (u32AtBytes cert (baseOff + kOff)), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
      (Arg.var stepPtr, aIdx, ()) cont) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hRd32
  exact ⟨certPtr, cert, baseOff, _, hstepSub, hcertFit, by rw [ha]; exact hbound, hm,
    by rwa [ha]⟩

/-- QBE expression for profile validation, variable map checking, and tail dispatch. -/
private def crpProfVmapExpr
    (in0Ptr certPtr workPtr stepPtr modeFlags cpPtr cpLenBv ccPtr ccLenBv
     crpModeBv nHypsBv arithKindBv nVarsBv vmapBasePtr : Val i64)
    (shOpcFlags : Val i32) (initWantSp : Arg Val i64) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i64]])
    (fun _ => .cons (fun (p : Tup Val [i64, i64]) =>
      .group (sig := [[i64]])
        (fun Js => .cons (fun (v : Tup Val [i64]) =>
          .let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
              (Arg.var v.1, Arg.var nVarsBv, ())⟩ fun p2 =>
          .jnz (Arg.var p2.1)
            (.let_ ⟨OpCode.add i64, (Arg.imm 1, Arg.var v.1, ())⟩ fun p3 =>
             .let_ ⟨OpCode.shl i64, (Arg.var p3.1, Arg.imm 2, ())⟩ fun p4 =>
             .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32"
               (Arg.var vmapBasePtr, Arg.var p4.1, ()) fun p5 =>
             .let_ ⟨OpCode.add i64, (Arg.var workPtr, Arg.imm 108, ())⟩ fun p6 =>
             .load i32 (Arg.var p6.1) fun ld =>
             .let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p7 =>
             .let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool (by decide),
                 (Arg.var p5.1, Arg.var p7.1, ())⟩ fun p8 =>
             .jnz (Arg.var p8.1) (.ret (Arg.imm 0, ()))
               (.let_ ⟨OpCode.trunc 64 32, (Arg.var p5.1, ())⟩ fun p9 =>
                .call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_spack"
                  (Arg.var in0Ptr, Arg.var certPtr, Arg.var p9.1, ()) fun p10 =>
                .let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                    (Arg.var p10.1, Arg.var p.2.1, ())⟩ fun p11 =>
                .jnz (Arg.var p11.1) (.ret (Arg.imm 0, ()))
                  (.let_ ⟨OpCode.add i64, (Arg.var v.1, Arg.imm 1, ())⟩ fun p12 =>
                   .jump Js.1 (Arg.var p12.1, ()))))
            (.let_ ⟨OpCode.lshr i64, (Arg.var cpLenBv, Arg.imm 3, ())⟩ fun p3 =>
             .let_ ⟨OpCode.shl i64, (Arg.var p.1, Arg.imm 32, ())⟩ fun p4 =>
             .let_ ⟨OpCode.or i64, (Arg.var nVarsBv, Arg.var p4.1, ())⟩ fun p5 =>
             crpTailExpr workPtr stepPtr cpPtr cpLenBv ccPtr ccLenBv crpModeBv nHypsBv
               vmapBasePtr p3.1 p5.1 (shOpcFlags >>> OfNat.ofNat 16))) .nil)
        fun Js => .jump Js.1 (Arg.imm 0, ())) .nil)
    fun Js =>
    .let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
        (Arg.var (shOpcFlags >>> OfNat.ofNat 16), Arg.imm 1, ())⟩ fun p =>
    .jnz (Arg.var p.1)
      (.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
          (Arg.var arithKindBv, Arg.imm 1, ())⟩ fun p =>
       .jnz (Arg.var p.1) (.ret (Arg.imm 0, ()))
         (.group (sig := [[]])
           (fun _ => .cons (fun _ =>
             .group (sig := [[i64]])
               (fun _ => .cons (fun pBv =>
                 .group (sig := [[i64]])
                   (fun _ => .cons (fun wsBv =>
                     .jump Js.1 (Arg.var pBv.1, Arg.var wsBv.1, ())) .nil)
                   fun JsWs =>
                   .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                       (Arg.var arithKindBv, Arg.imm 0, ())⟩ fun p =>
                   .jnz (Arg.var p.1) (.jump JsWs.1 (Arg.imm 4294967296, ()))
                     (.jump JsWs.1 (Arg.imm 8589934592, ()))) .nil)
               fun JsP =>
               .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                   (Arg.var arithKindBv, Arg.imm 0, ())⟩ fun p =>
               .jnz (Arg.var p.1) (.jump JsP.1 (Arg.imm 1, ())) (.jump JsP.1 (Arg.imm 2, ())))
             .nil)
           fun JsR =>
           .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
               (Arg.var arithKindBv, Arg.imm 1, ())⟩ fun p =>
           .jnz (Arg.var p.1)
             (.let_ ⟨OpCode.and i64, (Arg.var modeFlags, Arg.imm 1, ())⟩ fun p =>
              .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                  (Arg.var p.1, Arg.imm 0, ())⟩ fun p =>
              .jnz (Arg.var p.1) (.ret (Arg.imm 0, ())) (.jump JsR.1 ()))
             (.jump JsR.1 ())))
      (.jump Js.1 (Arg.imm 0, initWantSp, ()))

/-- WP helper for profile verification, variable map validation, and `wp_sub_crp_tail`. -/
private theorem wp_sub_crp_prof_and_tail {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAgree : AgreesSharedSubs Γ)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hJust : Γ.Has "cpc_crp_justify_item" cpcCrpJustifyItemSpec)
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen stepPtr modeFlags : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx pos hdrWords auxOff : Nat}
    {d : DagView} {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {F : Mem 64 → Prop}
    {sh : CpcStepHdr} {cpOffBv cpLenBv ccOffBv ccLenBv cpPtr ccPtr crpModeBv nHypsBv
     vmapOffBv nVarsBv arithKindBv vmapBasePtr : BitVec 64}
    {pwords : List (BitVec 64)} {hmStR : Mem 64 → Prop}
    (hstepPtr : stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hactCopy : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms)
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hd : d = ⟨p, c⟩)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hnbEq : rawNodeBound true in0 cert = d.nNodes)
    (haNodesSz : allNodes.size = d.nNodes)
    (hnodePack : ∀ (nid : Nat) (_hn : nid < allNodes.size),
      (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧
      allNodes[nid].sort = d.nodeSortExt nid ∧
      SortPackMatches (d.nodeSortExt nid) (rawNodeSpack in0 cert nid))
    (hauxFit : c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length)
    (haux32 : c.header.auxBytes.toNat < 2 ^ 32)
    (hflagsNat : s.header.flags.toNat = (sh.opc_flags >>> 16).toNat)
    (hopcCrp : s.header.opc = StepOp.subCrp.toUInt16)
    (hflLe1 : (sh.opc_flags >>> 16).toNat ≤ 1)
    (hSubExtOk : s.header.flags = 1 → modeAllowSubExt modeFlags = true)
    (hcpOLe : cpOffBv.toNat ≤ c.header.auxBytes.toNat)
    (hcpLLe : cpLenBv.toNat ≤ c.header.auxBytes.toNat - cpOffBv.toNat)
    (hccOLe : ccOffBv.toNat ≤ c.header.auxBytes.toNat)
    (hccLLe : ccLenBv.toNat ≤ c.header.auxBytes.toNat - ccOffBv.toNat)
    (hcpPtrEq : cpPtr = certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + cpOffBv.toNat))
    (hccPtrEq : ccPtr = certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + ccOffBv.toNat))
    (hdisj : ccLenBv.toNat = 0 ∨ cpOffBv.toNat + cpLenBv.toNat ≤ ccOffBv.toNat ∨
      ccOffBv.toNat + ccLenBv.toNat ≤ cpOffBv.toNat)
    (hpwords8 : 8 * pwords.length = cpLenBv.toNat) (hpwords2 : 2 ≤ pwords.length)
    (hpwordsBo : bytes64 pwords =
      (cert.drop (c.header.layout.auxOff + cpOffBv.toNat)).take cpLenBv.toNat)
    (hgd0 : (pwords.getD 0 0#64 >>> 32).toNat = crpModeBv.toNat)
    (hmodeLe2 : crpModeBv.toNat ≤ 2)
    (hnExprsPos : 0 < (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat)
    (hnHypsEq : nHypsBv.toNat =
      if crpModeBv.toNat = 0 then 0
      else if crpModeBv.toNat = 1 then (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat - 2
      else (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat)
    (hnExprsMode : crpModeBv.toNat ≠ 2 →
      (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat = nHypsBv.toNat + 2)
    (hnHypsMax : nHypsBv.toNat ≤ 256) (hnVarsMax : nVarsBv.toNat ≤ 0x04000000)
    (hvbPtr : vmapBasePtr =
      certPtr + BitVec.ofNat 64 (auxOff + vmapOffBv.toNat + 4 * (hdrWords - 1)))
    (hvmapBaseBnd :
      (auxOff + vmapOffBv.toNat + 4 * (hdrWords - 1)) +
        4 * (1 + nVarsBv.toNat) ≤ cert.length)
    (hstTotN : ws.state.total_nodes.toNat = d.nNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
       F)) m)
    (hmSt0 : (bytes workPtr ws.state.toBytes ⋆ hmStR) m)
    (hmBufs0 : (cpcBufs true in0Ptr in0 certPtr cert ⋆
      (CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F)) m)
    (herr0M : Q (0#64, ()) m)
    (hQ : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
        F) m' →
      (r = 1#64 → RawSubCrpStepOk modeFlags p c s premTerms) → Q (r, ()) m') :
    wp Γ Q X (crpProfVmapExpr in0Ptr certPtr workPtr stepPtr modeFlags cpPtr cpLenBv ccPtr ccLenBv
      crpModeBv nHypsBv arithKindBv nVarsBv vmapBasePtr sh.opc_flags
      (Arg.var ((3 <<< OfNat.ofNat 32 ||| 64 : Val i64), ()).1)) m := by
  let auxBytes := c.header.auxBytes.toNat
  step_crp_prof_and_vmap m, sh, modeFlags, arithKindBv, nVarsBv, vmapBaseOff, auxOff,
    vmapOffBv, hdrWords, in0, cert, certPtr, d, hAux32, hSpack, hvbPtr, hcertFit, hmCert0,
    hmSt0, ws, herr0M, hstTotN, hnodePack, haNodesSz, hdag, hnbEq, hmBufs0,
    profBv, hprofFlags, hvmapOk
  rw [hd] at hvmapOk
  have hpwordsBvN : (cpLenBv >>> (OfNat.ofNat 3 : Nat)).toNat = pwords.length := by
    change (cpLenBv >>> (3 : Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  c0_hstraight
  have hcp60 : cpLenBv.toNat < 2 ^ 60 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hcpLLe (Nat.sub_le _ _)) haux32) (by decide)
  have hcc60 : ccLenBv.toNat < 2 ^ 60 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hccLLe (Nat.sub_le _ _)) haux32) (by decide)
  have hcpEnd : c.header.layout.auxOff + cpOffBv.toNat + cpLenBv.toNat ≤ cert.length :=
    Nat.le_trans (by
      rw [Nat.add_assoc, Nat.add_comm cpOffBv.toNat]
      exact Nat.add_le_add_left (Nat.add_le_of_le_sub hcpOLe hcpLLe) c.header.layout.auxOff)
      hauxFit
  have hccEnd : c.header.layout.auxOff + ccOffBv.toNat + ccLenBv.toNat ≤ cert.length :=
    Nat.le_trans (by
      rw [Nat.add_assoc, Nat.add_comm ccOffBv.toNat]
      exact Nat.add_le_add_left (Nat.add_le_of_le_sub hccOLe hccLLe) c.header.layout.auxOff)
      hauxFit
  exact wp_sub_crp_tail (wfMode := wfMode) (in0Ptr := in0Ptr) (in0Len := in0Len)
    (certPtr := certPtr) (certLen := certLen) (workLen := workLen) (modeFlags := modeFlags)
    (in0 := in0) (cert := cert) (p := p) (rom := rom) (c := c)
    (allSorts := allSorts) (allSyms := allSyms) (allNodes := allNodes)
    (stepIdx := stepIdx) (pos := pos) (vmapBaseOff := vmapBaseOff)
    (ws := ws) (s := s) (premTerms := premTerms) (F := F)
    (nVarsBv := nVarsBv) (profBv := profBv)
    (cpOff := cpOffBv.toNat) (ccOff := ccOffBv.toNat) (pwords := pwords)
    hAgree hAux64 hJust hstepPtr hactCopy hopcCrp hflagsNat hflLe1
    hSubExtOk hprofFlags hcpPtrEq hccPtrEq hcpEnd hccEnd
    hdisj hcp60 hcc60 hpwords8 hpwords2 hpwordsBo hpwordsBvN
    hgd0 hmodeLe2 hnExprsPos hnHypsEq hnExprsMode
    hnHypsMax hnVarsMax hvbPtr hvmapBaseBnd hvmapOk rfl hm hQ

/-- WP helper for aligning `end_ab` to `vmap` header and dispatching
    `wp_sub_crp_prof_and_tail`. -/
private theorem wp_sub_crp_vmap_and_tail {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAgree : AgreesSharedSubs Γ)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hJust : Γ.Has "cpc_crp_justify_item" cpcCrpJustifyItemSpec)
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen stepPtr modeFlags : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx pos : Nat}
    {d : DagView} {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {F : Mem 64 → Prop}
    {ch : CpcCertHdr} {sh : CpcStepHdr} {cpOffBv cpLenBv ccOffBv ccLenBv cpPtr ccPtr crpModeBv
     nHypsBv : BitVec 64} {pwords : List (BitVec 64)} {hmStR : Mem 64 → Prop}
    (hstepPtr : stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hactCopy : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms)
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hd : d = ⟨p, c⟩)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hnbEq : rawNodeBound true in0 cert = d.nNodes)
    (haNodesSz : allNodes.size = d.nNodes)
    (hnodePack : ∀ (nid : Nat) (_hn : nid < allNodes.size),
      (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧
      allNodes[nid].sort = d.nodeSortExt nid ∧
      SortPackMatches (d.nodeSortExt nid) (rawNodeSpack in0 cert nid))
    (hauxFit : c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length)
    (haux32 : c.header.auxBytes.toNat < 2 ^ 32)
    (hauxEq : ch.aux_bytes.toNat = c.header.auxBytes.toNat)
    (hflagsNat : s.header.flags.toNat = (sh.opc_flags >>> 16).toNat)
    (hopcCrp : s.header.opc = StepOp.subCrp.toUInt16)
    (hflLe1 : (sh.opc_flags >>> 16).toNat ≤ 1)
    (hSubExtOk : s.header.flags = 1 → modeAllowSubExt modeFlags = true)
    (hcpOLe : cpOffBv.toNat ≤ c.header.auxBytes.toNat)
    (hcpLLe : cpLenBv.toNat ≤ c.header.auxBytes.toNat - cpOffBv.toNat)
    (hccOLe : ccOffBv.toNat ≤ c.header.auxBytes.toNat)
    (hccLLe : ccLenBv.toNat ≤ c.header.auxBytes.toNat - ccOffBv.toNat)
    (hcpPtrEq : cpPtr = certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + cpOffBv.toNat))
    (hccPtrEq : ccPtr = certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + ccOffBv.toNat))
    (hdisj : ccLenBv.toNat = 0 ∨ cpOffBv.toNat + cpLenBv.toNat ≤ ccOffBv.toNat ∨
      ccOffBv.toNat + ccLenBv.toNat ≤ cpOffBv.toNat)
    (hcpAddN : (cpOffBv + cpLenBv).toNat = cpOffBv.toNat + cpLenBv.toNat)
    (hccAddN : (ccOffBv + ccLenBv).toNat = ccOffBv.toNat + ccLenBv.toNat)
    (hpwords8 : 8 * pwords.length = cpLenBv.toNat) (hpwords2 : 2 ≤ pwords.length)
    (hpwordsBo : bytes64 pwords =
      (cert.drop (c.header.layout.auxOff + cpOffBv.toNat)).take cpLenBv.toNat)
    (hgd0 : (pwords.getD 0 0#64 >>> 32).toNat = crpModeBv.toNat) (hmodeLe2 : crpModeBv.toNat ≤ 2)
    (hnExprsPos : 0 < (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat)
    (hnHypsEq : nHypsBv.toNat =
      if crpModeBv.toNat = 0 then 0
      else if crpModeBv.toNat = 1 then (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat - 2
      else (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat)
    (hnExprsMode : crpModeBv.toNat ≠ 2 →
      (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat = nHypsBv.toNat + 2)
    (hnHypsMax : nHypsBv.toNat ≤ 256)
    (hstTotN : ws.state.total_nodes.toNat = d.nNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
       F)) m)
    (hmSt0 : (bytes workPtr ws.state.toBytes ⋆ hmStR) m)
    (hmBufs0 : (cpcBufs true in0Ptr in0 certPtr cert ⋆
      (CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F)) m)
    (herr0M : Q (0#64, ()) m)
    (hQ : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
        F) m' →
      (r = 1#64 → RawSubCrpStepOk modeFlags p c s premTerms) → Q (r, ()) m') :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun _ => .cons (fun (eAb : Tup Val [i64]) =>
          .let_ ⟨OpCode.add i64, (Arg.var eAb.1, Arg.imm 7, ())⟩ fun p3 =>
          .let_ ⟨OpCode.not i64, (Arg.imm 7, ())⟩ fun p4 =>
          .let_ ⟨OpCode.and i64, (Arg.var p3.1, Arg.var p4.1, ())⟩ fun vmOff =>
          .let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
              (Arg.var vmOff.1, Arg.var (BitVec.setWidth 64 ch.aux_bytes), ())⟩ fun p6 =>
          .jnz (Arg.var p6.1) (.ret (Arg.imm 0, ()))
            (.let_ ⟨OpCode.sub i64,
                (Arg.var (BitVec.setWidth 64 ch.aux_bytes), Arg.var vmOff.1, ())⟩ fun p7 =>
             .let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
                 (Arg.imm 4, Arg.var p7.1, ())⟩ fun p8 =>
             .jnz (Arg.var p8.1) (.ret (Arg.imm 0, ()))
               (.let_ ⟨OpCode.add i64,
                   (Arg.var (certPtr + BitVec.ofNat 64 c.header.layout.auxOff),
                    Arg.var vmOff.1, ())⟩ fun vmPtr =>
                .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32"
                  (Arg.var vmPtr.1, Arg.imm 0, ()) fun ptag =>
                .let_ ⟨OpCode.lshr i64, (Arg.var ptag.1, Arg.imm 16, ())⟩ fun nv0 =>
                .let_ ⟨OpCode.and i64, (Arg.var ptag.1, Arg.imm 65535, ())⟩ fun ak0 =>
                .group (sig := [[i64, i64, i64]])
                  (fun _ => .cons (fun (q : Tup Val [i64, i64, i64]) =>
                    .let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
                        (Arg.var q.1, Arg.imm 67108864, ())⟩ fun p10 =>
                    .jnz (Arg.var p10.1) (.ret (Arg.imm 0, ()))
                      (.group (sig := [[i64]])
                        (fun _ => .cons (fun (hw : Tup Val [i64]) =>
                          .let_ ⟨OpCode.add i64, (Arg.var hw.1, Arg.var q.1, ())⟩ fun p12 =>
                          .let_ ⟨OpCode.shl i64, (Arg.var p12.1, Arg.imm 2, ())⟩ fun p13 =>
                          .let_ ⟨OpCode.sub i64,
                              (Arg.var (BitVec.setWidth 64 ch.aux_bytes), Arg.var vmOff.1, ())⟩
                              fun p14 =>
                          .let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
                              (Arg.var p13.1, Arg.var p14.1, ())⟩ fun p15 =>
                          .jnz (Arg.var p15.1) (.ret (Arg.imm 0, ()))
                            (.let_ ⟨OpCode.shl i64, (Arg.imm 3, Arg.imm 32, ())⟩ fun wsp1 =>
                             .let_ ⟨OpCode.or i64, (Arg.var wsp1.1, Arg.imm 64, ())⟩ fun wsp2 =>
                             crpProfVmapExpr in0Ptr certPtr workPtr stepPtr modeFlags cpPtr cpLenBv
                               ccPtr ccLenBv crpModeBv nHypsBv q.2.1 q.1 q.2.2.1 sh.opc_flags
                               (Arg.var wsp2.1))) .nil)
                        fun Js =>
                        .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                            (Arg.var q.2.2.1, Arg.var vmPtr.1, ())⟩ fun p =>
                        .jnz (Arg.var p.1) (.jump Js.1 (Arg.imm 1, ()))
                          (.jump Js.1 (Arg.imm 2, ())))) .nil)
                  fun Js =>
                  .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                      (Arg.var nv0.1, Arg.imm 0, ())⟩ fun p9 =>
                  .jnz (Arg.var p9.1)
                    (.group (sig := [[i64, i64, i64]])
                      (fun _ => .cons (fun r =>
                        .jump Js.1 (Arg.var r.1, Arg.var r.2.1, Arg.var r.2.2.1, ())) .nil)
                      fun Js =>
                      .let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                          (Arg.var (sh.opc_flags >>> OfNat.ofNat 16), Arg.imm 0, ())⟩ fun p10 =>
                      .jnz (Arg.var p10.1)
                        (.jump Js.1 (Arg.var ak0.1, Arg.imm 0, Arg.var vmPtr.1, ()))
                        (.let_ ⟨OpCode.sub i64,
                             (Arg.var (BitVec.setWidth 64 ch.aux_bytes), Arg.var vmOff.1, ())⟩
                             fun p11 =>
                         .let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
                             (Arg.imm 8, Arg.var p11.1, ())⟩ fun p12 =>
                         .jnz (Arg.var p12.1) (.ret (Arg.imm 0, ()))
                           (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32"
                              (Arg.var vmPtr.1, Arg.imm 4, ()) fun nv1 =>
                            .let_ ⟨OpCode.add i64, (Arg.var vmPtr.1, Arg.imm 4, ())⟩ fun vb1 =>
                            .jump Js.1 (Arg.var nv1.1, Arg.var ak0.1, Arg.var vb1.1, ()))))
                    (.jump Js.1 (Arg.var nv0.1, Arg.var ak0.1, Arg.var vmPtr.1, ()))))) .nil)
        fun Js =>
        .let_ ⟨OpCode.add i64, (Arg.var cpOffBv, Arg.var cpLenBv, ())⟩ fun p0 =>
        .let_ ⟨OpCode.add i64, (Arg.var ccOffBv, Arg.var ccLenBv, ())⟩ fun p1 =>
        .let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
            (Arg.var p0.1, Arg.var p1.1, ())⟩ fun p2 =>
        .jnz (Arg.var p2.1)
          (.let_ ⟨OpCode.add i64, (Arg.var cpOffBv, Arg.var cpLenBv, ())⟩ fun p =>
           .jump Js.1 (Arg.var p.1, ()))
          (.let_ ⟨OpCode.add i64, (Arg.var ccOffBv, Arg.var ccLenBv, ())⟩ fun p =>
           .jump Js.1 (Arg.var p.1, ()))) m := by
  let auxOff := c.header.layout.auxOff; let auxBytes := c.header.auxBytes.toNat
  refine wp_join_same (ts := [i64]) (fun (endAb, ()) => endAb.toNat ≤ auxBytes)
    (fun _ ⟨endAb, ⟨⟩⟩ hendLe => ?_)
    (fun _ hJend => by
      c0_hstraight; refine wp_jnz_split'
        (fun _ => by
          c0_hfast_nogrp_nobound
          exact hJend (cpOffBv + cpLenBv, ()) (by dsimp only; rw [hcpAddN]; omega))
        (fun _ => by
          c0_hfast_nogrp_nobound
          exact hJend (ccOffBv + ccLenBv, ()) (by dsimp only; rw [hccAddN]; omega)))
  (try dsimp only [Blocks.get_here]); c0_hstraight
  generalize hvmDef : ((endAb + (7 : Val i64)) &&& ~~~(7 : Val i64)) = vmapOffBv
  have hvmapOff32 : vmapOffBv.toNat ≤ auxBytes + 8 := by
    rw [← hvmDef]
    have : ((endAb + 7#64) &&& ~~~(7#64)).toNat ≤ (endAb + 7#64).toNat :=
      Common.bv64_and_mask_le _ _
    have : (endAb + 7#64).toNat = endAb.toNat + 7 := by
      rw [BitVec.toNat_add, show (7#64 : BitVec 64).toNat = 7 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    change ((endAb + 7#64) &&& ~~~(7#64)).toNat ≤ _; omega
  guard_crp0 herr0M, hvmapOLeB; guard_crp0 herr0M, hvmap4LeB
  have hvmapOLe : vmapOffBv.toNat ≤ auxBytes := by
    dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hvmapOLeB
    have : ¬ (BitVec.setWidth 64 ch.aux_bytes).toNat < vmapOffBv.toNat := by
      simpa [BitVec.ult] using hvmapOLeB
    rw [bv32_setWidth64_toNat, hauxEq] at this; omega
  have hvmap4Le : 4 ≤ auxBytes - vmapOffBv.toNat := by
    dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hvmap4LeB
    have hsub : (BitVec.setWidth 64 ch.aux_bytes - vmapOffBv).toNat = auxBytes - vmapOffBv.toNat :=
      by rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
           (by rw [bv32_setWidth64_toNat, hauxEq]; exact hvmapOLe)), bv32_setWidth64_toNat, hauxEq]
    have : ¬ (BitVec.setWidth 64 ch.aux_bytes - vmapOffBv).toNat < 4 := by
      simpa [BitVec.ult] using hvmap4LeB
    omega
  have hvmapPtrEq : certPtr + BitVec.ofNat 64 c.header.layout.auxOff + vmapOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + vmapOffBv.toNat) := by
    dsimp only [auxOff]; rw [← ptr_add_ofNat_assoc, Common.bv64_ofNat_toNat]
  c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
  refine ⟨certPtr, cert, auxOff + vmapOffBv.toNat, _, hvmapPtrEq, hcertFit,
    by change _ + 0 + 4 ≤ _; omega, hmCert0, ?_⟩
  let vmapPtr : Val i64 := certPtr + BitVec.ofNat 64 c.header.layout.auxOff + vmapOffBv
  refine wp_join_same (ts := [i64, i64, i64])
    (fun (_nvBv, _akBv, vbPtr, ()) =>
      ∃ hdrWords : Nat, (hdrWords = 1 ∨ hdrWords = 2) ∧
        vbPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOffBv.toNat + 4 * (hdrWords - 1)) ∧
        (if vbPtr == vmapPtr then 1 else 2) = hdrWords)
    (fun _ ⟨nVarsBv, arithKindBv, vmapBasePtr, ⟨⟩⟩ ⟨hdrWords, hhdr12, hvbPtr, hvbTag⟩ => ?_)
    (fun _ hJvb => by
      c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun _ => ?_)
      · refine wp_join_same (ts := [i64, i64, i64])
          (fun (_nvBv, _akBv, vbPtr, ()) =>
            ∃ hdrWords : Nat, (hdrWords = 1 ∨ hdrWords = 2) ∧
              vbPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOffBv.toNat + 4 * (hdrWords - 1)) ∧
              (if vbPtr == vmapPtr then 1 else 2) = hdrWords)
          (fun _ ⟨nv, ak, vb, ⟨⟩⟩ hP => by
            dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound; exact hJvb (nv, ak, vb, ()) hP)
          (fun _ hJvb1 => ?_)
        c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun _ => ?_)
        · c0_hfast_nogrp_nobound
          exact hJvb1 _ ⟨1, Or.inl rfl, by simpa using hvmapPtrEq, by simp [vmapPtr]⟩
        · guard_crp0 herr0M, hvmap8LeB
          have hvmap8Le : 8 ≤ auxBytes - vmapOffBv.toNat := by
            dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hvmap8LeB
            have hsub : (BitVec.setWidth 64 ch.aux_bytes - vmapOffBv).toNat =
                auxBytes - vmapOffBv.toNat := by
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                (by rw [bv32_setWidth64_toNat, hauxEq]; exact hvmapOLe)),
                bv32_setWidth64_toNat, hauxEq]
            have : ¬ (BitVec.setWidth 64 ch.aux_bytes - vmapOffBv).toNat < 8 := by
              simpa [BitVec.ult] using hvmap8LeB
            omega
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
          refine ⟨certPtr, cert, auxOff + vmapOffBv.toNat, _, hvmapPtrEq, hcertFit,
            by change _ + 4 + 4 ≤ _; omega, hmCert0, ?_⟩
          c0_hfast_nogrp_nobound
          have hne4 : ((vmapPtr + (4 : Val i64)) == vmapPtr) = false := by
            apply beq_eq_false_iff_ne.mpr; intro hbad
            have h40 : (4 : BitVec 64) = 0#64 := by
              change vmapPtr + 4#64 = vmapPtr at hbad; bv_omega
            cases h40
          refine hJvb1 _ ⟨2, Or.inr rfl, ?_, ?_⟩
          · change (certPtr + BitVec.ofNat 64 c.header.layout.auxOff + vmapOffBv) +
                BitVec.ofNat 64 4 = _
            rw [hvmapPtrEq, ptr_add_ofNat_assoc]
          · change (if (vmapPtr + (4 : Val i64)) == vmapPtr then 1 else 2) = 2
            rw [hne4]; rfl
      · c0_hfast_nogrp_nobound
        exact hJvb _ ⟨1, Or.inl rfl, by simpa using hvmapPtrEq, by simp [vmapPtr]⟩)
  (try dsimp only [Blocks.get_here])
  guard_crp0 herr0M, hnvMaxB
  have hnVarsMax : nVarsBv.toNat ≤ 0x04000000 := by
    dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hnvMaxB
    have : ¬ 0x04000000 < nVarsBv.toNat := by simpa [BitVec.ult] using hnvMaxB
    omega
  refine wp_join_same (ts := [i64]) (fun (hwBv, ()) => hwBv.toNat = hdrWords)
    (fun _ ⟨hwBv, ⟨⟩⟩ hhwEq => ?_)
    (fun _ hJhw => by
      c0_hstraight; refine wp_jnz_split'
        (fun hEqB => by
          c0_hfast_nogrp_nobound; apply hJhw
          have h1 : (vmapBasePtr == vmapPtr) = true := by dsimp only [Arg.val] at hEqB; exact hEqB
          rw [← hvbTag, h1]; rfl)
        (fun hNeB => by
          c0_hfast_nogrp_nobound; apply hJhw
          have h1 : (vmapBasePtr == vmapPtr) = false := by dsimp only [Arg.val] at hNeB; exact hNeB
          rw [← hvbTag, h1]; rfl))
  (try dsimp only [Blocks.get_here])
  guard_crp0 herr0M, hvmapBndB
  have hvmapBaseBnd :
      (auxOff + vmapOffBv.toNat + 4 * (hdrWords - 1)) + 4 * (1 + nVarsBv.toNat) ≤ cert.length := by
    dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hvmapBndB
    have hsub : (BitVec.setWidth 64 ch.aux_bytes - vmapOffBv).toNat =
        auxBytes - vmapOffBv.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by rw [bv32_setWidth64_toNat, hauxEq]; exact hvmapOLe)), bv32_setWidth64_toNat, hauxEq]
    have hsh : ((hwBv + nVarsBv) <<< (OfNat.ofNat 2 : Nat)).toNat =
        4 * (hdrWords + nVarsBv.toNat) := by
      change ((hwBv + nVarsBv) <<< (2 : Nat)).toNat = _
      rcases hhdr12 with h1 | h2 <;>
        (rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, hhwEq, Nat.shiftLeft_eq,
           Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
    have : ¬ (BitVec.setWidth 64 ch.aux_bytes - vmapOffBv).toNat <
        ((hwBv + nVarsBv) <<< (OfNat.ofNat 2 : Nat)).toNat := by simpa [BitVec.ult] using hvmapBndB
    rcases hhdr12 with rfl | rfl <;> omega
  c0_hstraight
  exact wp_sub_crp_prof_and_tail hAgree hSpack hAux32 hAux64 hJust hstepPtr hactCopy hdag
    hd hcertFit hnbEq haNodesSz hnodePack hauxFit haux32 hflagsNat hopcCrp hflLe1
    hSubExtOk hcpOLe hcpLLe hccOLe hccLLe hcpPtrEq hccPtrEq hdisj hpwords8 hpwords2 hpwordsBo
    hgd0 hmodeLe2 hnExprsPos hnHypsEq hnExprsMode hnHypsMax hnVarsMax hvbPtr hvmapBaseBnd
    hstTotN hm hmCert0 hmSt0 hmBufs0 herr0M hQ

/-! ## 3. Top-Level `cpc_check_sub_crp_wp` -/

public section

theorem cpc_check_sub_crp_wp (Γ : Env)
    (hAgree : AgreesSharedSubs Γ)
    (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hJust : Γ.Has "cpc_crp_justify_item" cpcCrpJustifyItemSpec) :
    ∀ xs m Q X, cpcCheckSubCrpSpec xs m Q X → Func.wp Γ cpc_check_sub_crp_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, modeFlags, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let auxOff := c.header.layout.auxOff
  let auxBytes := c.header.auxBytes.toNat
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have herr0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have herr0M : Q (0#64, ()) m := herr0 m hm
  have hactCopy := hact
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, _, _, _, _, hstepLt, hsAt, hposEnc, _⟩
  have hinv := rawDagCtx_inv hctx; have hdag := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨hcf, hcertFit, _, _, htotNLt⟩
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    rw [← hinv.2.2.1, ← hinv.2.2.2.1] at htotNLt; exact Nat.lt_trans htotNLt (by decide)
  have htotEq : p.header.nNodes.toNat + c.header.nNodesX.toNat = d.nNodes := by
    dsimp [d, DagView.nNodes]; rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hnbEq : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; simp only [↓reduceIte, ← hinv.2.2.1, ← hinv.2.2.2.1]; exact htotEq
  have haNodesSz : allNodes.size = d.nNodes := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnodePack := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hcb := certLayout_bounds hcf; dsimp only at hcb; rw [← hinv.2.2.2.1] at hcb
  have hauxFit : auxOff + auxBytes ≤ cert.length := by dsimp only [auxOff, auxBytes]; omega
  have haux32 : auxBytes < 2 ^ 32 := c.header.auxBytes.toBitVec.isLt
  rcases crp_step_hdr_facts hactCopy with
    ⟨hstepLtA, hstepBnd, hnextLe, hopcW, hnPremW, hnArgW, hflagsNat⟩
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
  let ch := certHdrAt cert; obtain ⟨_, hmSt0⟩ := cpcWork_state_sep_crp hm
  have hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) m := sep_cast hm (by ac_rfl)
  have hmBufs0 : (cpcBufs true in0Ptr in0 certPtr cert ⋆
      (CpcWork.At workPtr wl remScr ws ⋆ F)) m := by
    unfold cpcBufs; simp only [↓reduceIte]; exact sep_cast hm (by ac_rfl)
  have hmCh := bytes_focus_certHdr hcf.1 (by omega) hmCert0
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos) (by omega) (by omega) hmCert0
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstTotN : ws.state.total_nodes.toNat = d.nNodes := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]; rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt htotN32, htotEq]
  have hauxEq : ch.aux_bytes.toNat = auxBytes := by
    have : ch.toWire.auxBytes.toNat = ch.aux_bytes.toNat := rfl; rw [← this, ← hinv.2.2.2.1]
  unfold Func.wp cpc_check_sub_crp_body
  refine wp_load_state_0 hmSt0 rfl ?_; c0_hstraight
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  c0_hstraight; rw [hstIn0, hstCert]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAuxOff
  refine ⟨cert, _, hcf, hcertFit, hmCert0, ?_⟩; rw [← hinv.2.2.2.1]; c0_hstraight
  refine wp_load_hdr64_u32 44 hmCh (congrArg (_ + ·) rfl) ch.toBytes_length (by decide)
    ch.slice_aux_bytes ?_; c0_hstraight
  refine wp_load_bytes_zero rfl (by decide) hmSh hstepPtr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0_hstraight; refine wp_load_bytes_zero rfl (by decide) hmSh hstepPtr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0_hstraight; refine wp_load_bytes_off 8 rfl (by decide) hmSh (congrArg (· + 8#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  c0_hstraight; refine wp_load_bytes_off 12 rfl (by decide) hmSh (congrArg (· + 12#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_arg ?_
  guard_crp0 herr0M, hopcB; guard_crp0 herr0M, hflLe1B; guard_crp0 herr0M, hna4B
  have hopcCrp : s.header.opc = StepOp.subCrp.toUInt16 := by
    have h1 := congrArg BitVec.toNat
      (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hopcB; exact hopcB))
    change (sh.opc_flags &&& 0xFFFF#32).toNat = _ at h1
    apply UInt16.toNat_inj.mp; rw [hopcW, h1]; rfl
  have hflLe1 : (sh.opc_flags >>> 16).toNat ≤ 1 := by
    dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hflLe1B
    have : ¬ 1 < (sh.opc_flags >>> 16).toNat := by simpa [BitVec.ult] using hflLe1B
    omega
  have hsArg4 : s.header.nArg.toNat = 4 := by
    have h1 : sh.n_arg = 4#32 :=
      bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hna4B; exact hna4B)
    rw [hnArgW, UInt32.toNat_ofBitVec, h1]; rfl
  have hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat := by rw [hnPremW]; rfl
  refine wp_join_same (ts := [])
    (fun _ => s.header.flags = 1 → modeAllowSubExt modeFlags = true)
    (fun _ _ hSubExtOk => ?_)
    (fun _ hJext => by
      c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun hflNe1B => ?_)
      · guard_crp0 herr0M, hmodeB; c0_hfast_nogrp_nobound
        exact hJext () fun _ =>
          bne_iff_ne.mpr (of_decide_eq_false (by dsimp only [Arg.val] at hmodeB; exact hmodeB))
      · c0_hfast_nogrp_nobound; refine hJext () fun hf1 => ?_
        have hne : (sh.opc_flags >>> 16) ≠ 1#32 :=
          of_decide_eq_false (by dsimp only [Arg.val] at hflNe1B; exact hflNe1B)
        exact absurd (BitVec.eq_of_toNat_eq (by rw [← hflagsNat, hf1]; rfl)) hne)
  (try dsimp only [Blocks.get_here])
  have hstepSub : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    rw [hstepPtr]; congr 1; congr 1; omega
  have haidxN : ((4 : Val i64) + BitVec.setWidth 64 sh.n_prem).toNat =
      4 + s.header.nPrem.toNat := by
    have := sh.n_prem.isLt; change (4#64 + BitVec.setWidth 64 sh.n_prem).toNat = _
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
      bv32_setWidth64_toNat, hnPremEq, Nat.mod_eq_of_lt (by omega)]
  c0_hstraight
  refine wp_crp_rd_u32_arg hRd32 (4 + s.header.nPrem.toNat + 0) hstepSub hcertFit hmCert0
    (by dsimp only [Arg.val]; rw [haidxN]; omega) (by omega) ?_
  c0_hstraight
  refine wp_crp_rd_u32_arg hRd32 (4 + s.header.nPrem.toNat + 1) hstepSub hcertFit hmCert0
    (by dsimp only [Arg.val]; rw [BitVec.toNat_add, haidxN,
      show (1 : Val i64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]) (by omega) ?_
  c0_hstraight
  refine wp_crp_rd_u32_arg hRd32 (4 + s.header.nPrem.toNat + 2) hstepSub hcertFit hmCert0
    (by dsimp only [Arg.val]; rw [BitVec.toNat_add, haidxN,
      show (2 : Val i64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]) (by omega) ?_
  c0_hstraight
  refine wp_crp_rd_u32_arg hRd32 (4 + s.header.nPrem.toNat + 3) hstepSub hcertFit hmCert0
    (by dsimp only [Arg.val]; rw [BitVec.toNat_add, haidxN,
      show (3 : Val i64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]) (by omega) ?_
  c0_hstraight
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 0)))) = cpOffBv
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 1)))) = cpLenBv
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 2)))) = ccOffBv
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 3)))) = ccLenBv
  guard_crp0 herr0M, _hcpO8B; guard_crp0 herr0M, _hccO8B
  guard_crp0 herr0M, hcpOLeB; guard_crp0 herr0M, hcpLLeB
  guard_crp0 herr0M, hccOLeB; guard_crp0 herr0M, hccLLeB
  guard_crp0 herr0M, hcpL8B; guard_crp0 herr0M, hccL8B; guard_crp0 herr0M, hcpGe16B
  rcases crp_step_arg_bounds (certPtr := certPtr) (auxOff := auxOff)
    (by dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hcpOLeB; exact hcpOLeB)
    (by dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hcpLLeB; exact hcpLLeB)
    (by dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hccOLeB; exact hccOLeB)
    (by dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hccLLeB; exact hccLLeB)
    (by dsimp only [Arg.val] at hcpL8B; exact hcpL8B)
    (by dsimp only [Arg.val] at hccL8B; exact hccL8B)
    (by dsimp only [Arg.val] at hcpGe16B; exact hcpGe16B) with
    ⟨hcpOLe, hcpLLe, hccOLe, hccLLe, hcpL8, hccL8, hcpGe16, hcpPtrEq, hccPtrEq⟩
  rw [hauxEq] at hcpOLe hcpLLe hccOLe hccLLe
  have hcpAddN : (cpOffBv + cpLenBv).toNat = cpOffBv.toNat + cpLenBv.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hccAddN : (ccOffBv + ccLenBv).toNat = ccOffBv.toNat + ccLenBv.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  refine wp_join_same (ts := [])
    (fun _ => ccLenBv.toNat = 0 ∨ cpOffBv.toNat + cpLenBv.toNat ≤ ccOffBv.toNat ∨
      ccOffBv.toNat + ccLenBv.toNat ≤ cpOffBv.toNat)
    (fun _ _ hdisj => ?_)
    (fun _ hJdisj => by
      c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun hcc0B => ?_)
      · c0_hstraight; refine wp_jnz_split' (fun h1B => ?_) (fun _ => ?_)
        · c0_hfast_nogrp_nobound; refine hJdisj () (Or.inr (Or.inl ?_))
          dsimp only [Arg.val] at h1B; simpa [BitVec.ule, hcpAddN] using h1B
        · c0_hstraight; refine wp_jnz_split' (fun h2B => ?_)
            (fun _ => by c0_hfast_nogrp_nobound; exact herr0M)
          c0_hfast_nogrp_nobound; refine hJdisj () (Or.inr (Or.inr ?_))
          dsimp only [Arg.val] at h2B; simpa [BitVec.ule, hccAddN] using h2B
      · c0_hfast_nogrp_nobound; refine hJdisj () (Or.inl ?_)
        dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hcc0B
        have : ¬ 0 < ccLenBv.toNat := by simpa [BitVec.ult] using hcc0B
        omega)
  (try dsimp only [Blocks.get_here])
  let cpBytes := (cert.drop (auxOff + cpOffBv.toNat)).take cpLenBv.toNat
  have hcpBytesLen : cpBytes.length = 8 * (cpLenBv.toNat / 8) := by
    dsimp [cpBytes]; rw [List.length_take_of_le (by simp; omega)]; omega
  obtain ⟨pwords, hpwordsLen, hpwordsBo⟩ := Common.exists_words (cpLenBv.toNat / 8) cpBytes
    hcpBytesLen
  have hpwords8 : 8 * pwords.length = cpLenBv.toNat := by rw [hpwordsLen]; omega
  have hpwords2 : 2 ≤ pwords.length := by omega
  have hpwordsBo' : bytesOf (t := i64) pwords =
      (cert.drop (auxOff + cpOffBv.toNat)).take (8 * pwords.length) := by
    rw [bytesOf_i64_eq_bytes64, hpwords8]; exact hpwordsBo
  have hpwordsBnd : auxOff + cpOffBv.toNat + 8 * pwords.length ≤ cert.length := by omega
  c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
  refine ⟨certPtr, cert, auxOff + cpOffBv.toNat, _, hcpPtrEq, hcertFit,
    by change _ + 0 + 8 ≤ _; omega, hmCert0, ?_⟩
  rw [show auxOff + cpOffBv.toNat + (0 : Val i64).toNat = auxOff + cpOffBv.toNat + 8 * 0 by rfl,
    auxRd64_slice_i64_crp hpwordsBnd hpwordsBo' (by omega : 0 < pwords.length)]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
  refine ⟨certPtr, cert, auxOff + cpOffBv.toNat, _, hcpPtrEq, hcertFit,
    by change _ + 8 + 8 ≤ _; omega, hmCert0, ?_⟩
  rw [show auxOff + cpOffBv.toNat + (8 : Val i64).toNat = auxOff + cpOffBv.toNat + 8 * 1 by rfl,
    auxRd64_slice_i64_crp hpwordsBnd hpwordsBo' (by omega : 1 < pwords.length)]
  guard_crp0 herr0M, _hmagB; guard_crp0 herr0M, _hw1HiB
  c0_hstraight
  generalize hw0m : (pwords[0]'(by omega) >>> (OfNat.ofNat 32 : Nat)) = crpModeBv
  generalize hw1e : (pwords[1]'(by omega) &&& (4294967295 : Val i64)) = nExprsBv
  guard_crp0 herr0M, hmodeLe2B; guard_crp0 herr0M, hnExprsNzB
  have hgd0 : (pwords.getD 0 0#64 >>> 32).toNat = crpModeBv.toNat := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, ← hw0m]
  have hgd1 : (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64) = nExprsBv := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, ← hw1e]
    rfl
  have hmodeLe2 : crpModeBv.toNat ≤ 2 := by
    dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hmodeLe2B
    have : ¬ 2 < crpModeBv.toNat := by simpa [BitVec.ult] using hmodeLe2B
    omega
  have hnExprsPos : 0 < nExprsBv.toNat := by
    have hne : nExprsBv ≠ 0#64 :=
      of_decide_eq_false (by dsimp only [Arg.val] at hnExprsNzB; exact hnExprsNzB)
    have : nExprsBv.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
  refine wp_join_same (ts := []) (fun _ => crpModeBv.toNat = 0 → nExprsBv.toNat = 2)
    (fun _ _ hm0Ne2 => ?_)
    (fun _ hJm0 => by
      c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun hmNe0B => ?_)
      · guard_crp0 herr0M, hne2B; guard_crp0 herr0M, _hcc0B; c0_hfast_nogrp_nobound
        have h1 : nExprsBv = 2#64 :=
          bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hne2B; exact hne2B)
        exact hJm0 () fun _ => by rw [h1]; rfl
      · c0_hfast_nogrp_nobound; exact hJm0 () fun h0 =>
          absurd (BitVec.eq_of_toNat_eq h0)
            (of_decide_eq_false (by dsimp only [Arg.val] at hmNe0B; exact hmNe0B)))
  (try dsimp only [Blocks.get_here])
  refine wp_join_same (ts := []) (fun _ => crpModeBv.toNat = 1 → 2 ≤ nExprsBv.toNat)
    (fun _ _ hm1Ge2 => ?_)
    (fun _ hJm1 => by
      c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun hmNe1B => ?_)
      · guard_crp0 herr0M, hge2B; c0_hfast_nogrp_nobound
        refine hJm1 () fun _ => ?_
        dsimp only [Arg.val] at hge2B
        have : ¬ nExprsBv.toNat < 2 := by simpa [BitVec.ult] using hge2B
        omega
      · c0_hfast_nogrp_nobound; exact hJm1 () fun h1 =>
          absurd (BitVec.eq_of_toNat_eq h1)
            (of_decide_eq_false (by dsimp only [Arg.val] at hmNe1B; exact hmNe1B)))
  (try dsimp only [Blocks.get_here])
  refine wp_ternary3_u64_crp 0 1 0#64 (nExprsBv - 2#64) nExprsBv fun _ nHypsBv hnHypsDef => ?_
  (try dsimp only [Blocks.get_here])
  guard_crp0 herr0M, hnHypsMaxB
  have hnHypsMax : nHypsBv.toNat ≤ 256 := by
    dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hnHypsMaxB
    have : ¬ 256 < nHypsBv.toNat := by simpa [BitVec.ult] using hnHypsMaxB
    omega
  have hnHypsEq : nHypsBv.toNat =
      if crpModeBv.toNat = 0 then 0
      else if crpModeBv.toNat = 1 then nExprsBv.toNat - 2 else nExprsBv.toNat := by
    by_cases h0 : crpModeBv.toNat = 0
    · simp [hnHypsDef, h0]
    · by_cases h1 : crpModeBv.toNat = 1
      · simp only [hnHypsDef, h1, ↓reduceIte]
        exact BitVec.toNat_sub_of_le
          (BitVec.le_def.mpr (show (2#64).toNat ≤ nExprsBv.toNat from hm1Ge2 h1))
      · simp [hnHypsDef, h0, h1]
  have hnExprsMode : crpModeBv.toNat ≠ 2 → nExprsBv.toNat = nHypsBv.toNat + 2 := by
    intro hne2; rw [hnHypsEq]
    rcases (by omega : crpModeBv.toNat = 0 ∨ crpModeBv.toNat = 1) with h0 | h1
    · simp [h0, hm0Ne2 h0]
    · have := hm1Ge2 h1; simp [h1]; omega
  exact wp_sub_crp_vmap_and_tail hAgree hSpack hAux32 hAux64 hJust hstepPtr hactCopy hdag
    rfl hcertFit hnbEq haNodesSz hnodePack hauxFit haux32 hauxEq hflagsNat hopcCrp hflLe1
    hSubExtOk hcpOLe hcpLLe hccOLe hccLLe hcpPtrEq hccPtrEq hdisj hcpAddN hccAddN hpwords8
    hpwords2 hpwordsBo hgd0 hmodeLe2 (by rw [hgd1]; exact hnExprsPos)
    (by rw [hgd1]; exact hnHypsEq) (by rw [hgd1]; exact hnExprsMode)
    hnHypsMax hstTotN hm hmCert0 hmSt0 hmBufs0 herr0M hQ

#assert_std3 cpc_check_sub_crp_wp

end -- public section

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
