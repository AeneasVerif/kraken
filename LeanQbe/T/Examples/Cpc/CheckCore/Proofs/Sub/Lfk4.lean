/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lfk3
import LeanQbe.T.Examples.GrindCheckers.Linarith.Bytes
import LeanQbe.T.FlatLemmas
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
import Init.GrindInstances.Ring.Int
import Init.Grind.Ordered.Int
import Init.Omega
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Linear Arithmetic (`LFK1` / `ORD1`) Sub-Checker WP Proofs, Part 4 (`Sub.Lfk4`)

FrameCalc `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` overrides) WP proof for `cpc_check_sub_lfk` (`cpc_check_sub_lfk_wp`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 7. `cpc_check_sub_lfk_wp` (`LFK1` & `ORD1`) -/

private theorem eq_of_bne_false {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a != b) = false) : a = b := bne_eq_false_iff_eq.mp h
private theorem lt_of_bv_ult_true {n : Nat} {a b : BitVec n} (h : a.ult b = true) :
    a.toNat < b.toNat := by simpa [BitVec.ult] using h
private theorem le_of_bv_ult_false {n : Nat} {a b : BitVec n} (h : a.ult b = false) :
    b.toNat ≤ a.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h
private theorem lt_of_bv_ule_false {n : Nat} {a b : BitVec n} (h : b.ule a = false) :
    a.toNat < b.toNat := by
  simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le] at h; exact h
private theorem gen_bv64_of_ult_false {x c : BitVec 64} (h : c.ult x = false) :
    ∃ y : BitVec 64, x = y ∧ y.toNat ≤ c.toNat := ⟨x, rfl, le_of_bv_ult_false h⟩
private theorem gen_bv64_of_ule_false {x c : BitVec 64} (h : c.ule x = false) :
    ∃ y : BitVec 64, x = y ∧ y.toNat < c.toNat := ⟨x, rfl, lt_of_bv_ule_false h⟩
private theorem bv64_eq_ofNat_toNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]
private theorem bv64_sub_le_of_ult_false {a b c : BitVec 64}
    (hcb : c.toNat ≤ b.toNat) (h : (b - c).ult a = false) : a.toNat ≤ b.toNat - c.toNat := by
  have h1 := le_of_bv_ult_false h; rwa [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hcb)] at h1

private theorem wp_call_aux_rd32_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hAux : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {base : BitVec 64} {bs : List UInt8} {baseByte offN : Nat} {R : Mem 64 → Prop}
    (hsub : a0.val = base + BitVec.ofNat 64 baseByte) (hoff : a1.val.toNat = offN)
    (hfit : base.toNat + bs.length < 2 ^ 64) (hlen : baseByte + offN + 4 ≤ bs.length)
    (hm : (bytes base bs ⋆ R) m) (hk : wp Γ Q X (k (auxRd32 bs (baseByte + offN), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (a0, a1, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hAux
  refine ⟨base, bs, baseByte, R, hsub, hfit, by rw [hoff]; exact hlen, hm, ?_⟩; rwa [hoff]

private theorem wp_call_aux_rd64_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hAux : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {base : BitVec 64} {bs : List UInt8} {baseByte offN : Nat} {R : Mem 64 → Prop}
    (hsub : a0.val = base + BitVec.ofNat 64 baseByte) (hoff : a1.val.toNat = offN)
    (hfit : base.toNat + bs.length < 2 ^ 64) (hlen : baseByte + offN + 8 ≤ bs.length)
    (hm : (bytes base bs ⋆ R) m) (hk : wp Γ Q X (k (auxRd64 bs (baseByte + offN), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64" (a0, a1, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hAux
  refine ⟨base, bs, baseByte, R, hsub, hfit, by rw [hoff]; exact hlen, hm, ?_⟩; rwa [hoff]

private theorem wp_call_rd_u32_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hRd : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    {base : BitVec 64} {bs : List UInt8} {baseWord wN : Nat} {R : Mem 64 → Prop}
    (hsub : a0.val = base + BitVec.ofNat 64 (4 * baseWord)) (hoff : a1.val.toNat = wN)
    (hfit : base.toNat + bs.length < 2 ^ 64) (hlen : 4 * (baseWord + wN) + 4 ≤ bs.length)
    (hm : (bytes base bs ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32AtBytes bs (baseWord + wN)), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (a0, a1, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hRd
  refine ⟨base, bs, baseWord, R, hsub, hfit, by rw [hoff]; exact hlen, hm, ?_⟩; rwa [hoff]

local macro "guard_ret0" herr:ident h:ident : tactic =>
  `(tactic|
    first
    | c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr) (fun $h => ?_)
    | refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr) (fun $h => ?_))
local macro "srefine " e:term : tactic => `(tactic| ((try c0_hstraight); refine $e))
local macro "sapply " e:term : tactic => `(tactic| ((try c0_hstraight); apply $e))

private theorem bytes64_inj_eq {w1 w2 : List (BitVec 64)} (h : bytes64 w1 = bytes64 w2) :
    w1 = w2 := by
  have hlen : w1.length = w2.length := by
    have h1 := congrArg List.length h
    rw [Common.bytes64_length_eq, Common.bytes64_length_eq] at h1; omega
  apply List.ext_getElem hlen; intro k hk1 hk2
  have hr1 := bytes64_getD_auxRd64 w1 k hk1
  have hr2 := bytes64_getD_auxRd64 w2 k hk2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some] at hr1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some, ← h] at hr2
  exact hr1.symm.trans hr2

private theorem bytes_split_two_ordered (a : BitVec 64) (bs : List UInt8)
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
      a + BitVec.ofNat 64 o2 := by
    rw [ptr_add_ofNat_assoc]; congr 1; congr 1; omega
  have hd2 : ((bs.drop (o1 + l1)).drop (o2 - (o1 + l1))).take l2 = (bs.drop o2).take l2 := by
    rw [List.drop_drop, show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega]
  rw [hp2, hd2] at hs2
  refine ⟨bytes a (bs.take o1) ⋆
    bytes (a + BitVec.ofNat 64 (o1 + l1)) ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ⋆
    bytes (a + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1) + l2))
      ((bs.drop (o1 + l1)).drop (o2 - (o1 + l1) + l2)), ?_⟩
  rw [hs1, hs2]; funext m; apply propext
  exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

private theorem bytes_split_two_disjoint (a : BitVec 64) (bs : List UInt8)
    (o1 l1 o2 l2 : Nat) (he1 : o1 + l1 ≤ bs.length) (he2 : o2 + l2 ≤ bs.length)
    (hdisj : o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1) (hfit : bs.length ≤ 2 ^ 64) :
    ∃ F : Mem 64 → Prop,
      bytes a bs =
        (bytes (a + BitVec.ofNat 64 o1) ((bs.drop o1).take l1) ⋆
         bytes (a + BitVec.ofNat 64 o2) ((bs.drop o2).take l2) ⋆ F) := by
  rcases hdisj with h12 | h21
  · exact bytes_split_two_ordered a bs o1 l1 o2 l2 h12 he2 hfit
  · rcases bytes_split_two_ordered a bs o2 l2 o1 l1 h21 he1 hfit with ⟨F, hF⟩
    refine ⟨F, ?_⟩; rw [hF]; funext m; apply propext
    exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

private theorem sub_lfk_mem_pack {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {ws : CpcWork}
    {auxOff lpOff lpLen lcOff lcLen subWlen scrLen : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hlpEnd : auxOff + lpOff + lpLen ≤ cert.length)
    (hlcEnd : auxOff + lcOff + lcLen ≤ cert.length)
    (hdisj : lpOff + lpLen ≤ lcOff ∨ lcOff + lcLen ≤ lpOff)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hscrFit : (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat + scrLen < 2 ^ 64)
    (hwLe : subWlen ≤ scrLen)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl scrLen ws ⋆ F) m) :
    let pb := (cert.drop (auxOff + lpOff)).take lpLen
    let cb := (cert.drop (auxOff + lcOff)).take lcLen
    let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
    ∃ (wb : List UInt8) (Flfk : Mem 64 → Prop),
      pb.length = lpLen ∧ cb.length = lcLen ∧ wb.length = subWlen ∧
      (bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff)) pb ⋆
        bytes (certPtr + BitVec.ofNat 64 (auxOff + lcOff)) cb ⋆
        bytes scrBase wb ⋆ Flfk) m ∧
      ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff)) pb ⋆
          bytes (certPtr + BitVec.ofNat 64 (auxOff + lcOff)) cb ⋆
          bytes scrBase wb' ⋆ Flfk) m' →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl scrLen ws ⋆ F) m' := by
  dsimp only
  let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  rcases bytes_split_two_disjoint certPtr cert (auxOff + lpOff) lpLen (auxOff + lcOff) lcLen
    hlpEnd hlcEnd (by omega) (by omega) with ⟨Fc0, hcert2⟩
  have hregSp := region_split_eq (a := scrBase) (n1 := subWlen) (n2 := scrLen - subWlen)
    (n := scrLen) (by omega) (by omega)
  have hm1 : (region scrBase subWlen ⋆
      (region (scrBase + BitVec.ofNat 64 subWlen) (scrLen - subWlen) ⋆
       bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)) m := by
    rw [cpcWorkAt_eq_loc] at hm; dsimp only [scrBase] at hregSp ⊢
    rw [hregSp] at hm; framecalc using hm
  obtain ⟨wb, hwbLen, hmWb⟩ := region_sep_elim hm1; change (bytes scrBase wb ⋆ _) m at hmWb
  have hpbL : ((cert.drop (auxOff + lpOff)).take lpLen).length = lpLen :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  have hcbL : ((cert.drop (auxOff + lcOff)).take lcLen).length = lcLen :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  let Flfk : Mem 64 → Prop :=
    Fc0 ⋆ region (scrBase + BitVec.ofNat 64 subWlen) (scrLen - subWlen) ⋆
    bytes in0Ptr in0 ⋆ bytes workPtr ws.state.toBytes ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F
  refine ⟨wb, Flfk, hpbL, hcbL, hwbLen, ?_, fun wb' m' hwb'L hm' => ?_⟩
  · rw [hcert2] at hmWb; dsimp only [Flfk]; framecalc using hmWb
  · have hmWb' : (bytes scrBase wb' ⋆
        (region (scrBase + BitVec.ofNat 64 subWlen) (scrLen - subWlen) ⋆
         (bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff))
            ((cert.drop (auxOff + lpOff)).take lpLen) ⋆
          bytes (certPtr + BitVec.ofNat 64 (auxOff + lcOff))
            ((cert.drop (auxOff + lcOff)).take lcLen) ⋆ Fc0) ⋆
         bytes in0Ptr in0 ⋆ bytes workPtr ws.state.toBytes ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)) m' := by
      dsimp only [Flfk] at hm'; framecalc using hm'
    have hmReg' := sep_mono (P := bytes scrBase wb') (P' := region scrBase subWlen)
      (fun _ hb => (hwb'L.trans hwbLen) ▸ bytes_to_region hb) hmWb'
    have hmM : ((region scrBase subWlen ⋆
         region (scrBase + BitVec.ofNat 64 subWlen) (scrLen - subWlen)) ⋆
        ((bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff))
            ((cert.drop (auxOff + lpOff)).take lpLen) ⋆
          bytes (certPtr + BitVec.ofNat 64 (auxOff + lcOff))
            ((cert.drop (auxOff + lcOff)).take lcLen) ⋆ Fc0) ⋆
         bytes in0Ptr in0 ⋆ bytes workPtr ws.state.toBytes ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)) m' := by
      framecalc using hmReg'
    rw [← hregSp, ← hcert2] at hmM
    rw [cpcWorkAt_eq_loc]; dsimp only [scrBase] at hmM; framecalc using hmM

private theorem sub_ord_mem_pack {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {ws : CpcWork}
    {auxOff lpOff lpLen subWlen scrLen : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hlpEnd : auxOff + lpOff + lpLen ≤ cert.length)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hscrFit : (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat + scrLen < 2 ^ 64)
    (hwLe : subWlen ≤ scrLen)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl scrLen ws ⋆ F) m) :
    let pb := (cert.drop (auxOff + lpOff)).take lpLen
    let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
    ∃ (wb : List UInt8) (Ford : Mem 64 → Prop),
      pb.length = lpLen ∧ wb.length = subWlen ∧
      (bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff)) pb ⋆
        bytes 0#64 [] ⋆ bytes scrBase wb ⋆ Ford) m ∧
      ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff)) pb ⋆
          bytes 0#64 [] ⋆ bytes scrBase wb' ⋆ Ford) m' →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl scrLen ws ⋆ F) m' := by
  dsimp only
  let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  have hcert1 := bytes_slice certPtr cert (auxOff + lpOff) lpLen hlpEnd (by omega)
  have hregSp := region_split_eq (a := scrBase) (n1 := subWlen) (n2 := scrLen - subWlen)
    (n := scrLen) (by omega) (by omega)
  have hm1 : (region scrBase subWlen ⋆
      (region (scrBase + BitVec.ofNat 64 subWlen) (scrLen - subWlen) ⋆
       bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)) m := by
    rw [cpcWorkAt_eq_loc] at hm; dsimp only [scrBase] at hregSp ⊢
    rw [hregSp] at hm; framecalc using hm
  obtain ⟨wb, hwbLen, hmWb⟩ := region_sep_elim hm1; change (bytes scrBase wb ⋆ _) m at hmWb
  have hpbL : ((cert.drop (auxOff + lpOff)).take lpLen).length = lpLen :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  let Fc0 : Mem 64 → Prop :=
    bytes certPtr (cert.take (auxOff + lpOff)) ⋆
    bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff + lpLen)) (cert.drop (auxOff + lpOff + lpLen))
  let Ford : Mem 64 → Prop :=
    Fc0 ⋆ region (scrBase + BitVec.ofNat 64 subWlen) (scrLen - subWlen) ⋆
    bytes in0Ptr in0 ⋆ bytes workPtr ws.state.toBytes ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F
  refine ⟨wb, Ford, hpbL, hwbLen, ?_, fun wb' m' hwb'L hm' => ?_⟩
  · rw [hcert1] at hmWb; rw [bytes_nil 0#64]
    dsimp only [Ford, Fc0]; framecalc using hmWb
  · rw [bytes_nil 0#64] at hm'
    have hmWb' : (bytes scrBase wb' ⋆
        (region (scrBase + BitVec.ofNat 64 subWlen) (scrLen - subWlen) ⋆
         (bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff))
            ((cert.drop (auxOff + lpOff)).take lpLen) ⋆
          (bytes certPtr (cert.take (auxOff + lpOff)) ⋆
           bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff + lpLen))
            (cert.drop (auxOff + lpOff + lpLen)))) ⋆
         bytes in0Ptr in0 ⋆ bytes workPtr ws.state.toBytes ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)) m' := by
      dsimp only [Ford, Fc0] at hm'; framecalc using hm'
    have hmReg' := sep_mono (P := bytes scrBase wb') (P' := region scrBase subWlen)
      (fun _ hb => (hwb'L.trans hwbLen) ▸ bytes_to_region hb) hmWb'
    have hmM : ((region scrBase subWlen ⋆
         region (scrBase + BitVec.ofNat 64 subWlen) (scrLen - subWlen)) ⋆
        ((bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff))
            ((cert.drop (auxOff + lpOff)).take lpLen) ⋆
          (bytes certPtr (cert.take (auxOff + lpOff)) ⋆
           bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff + lpLen))
            (cert.drop (auxOff + lpOff + lpLen)))) ⋆
         bytes in0Ptr in0 ⋆ bytes workPtr ws.state.toBytes ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)) m' := by
      framecalc using hmReg'
    rw [← hregSp, ← hcert1] at hmM
    rw [cpcWorkAt_eq_loc]; dsimp only [scrBase] at hmM; framecalc using hmM

private theorem sub_work_st_mem {p0 pC pW : BitVec 64} {in0 cert : List UInt8}
    {wl : WorkLayout} {scrLen : Nat} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (bytes p0 in0 ⋆ bytes pC cert ⋆ CpcWork.At pW wl scrLen ws ⋆ F) m) :
    (bytes pW ws.state.toBytes ⋆
      (bytes p0 in0 ⋆ bytes pC cert ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region (pW + BitVec.ofNat 64 wl.scratchOff) scrLen ⋆ F)) m := by
  rw [cpcWorkAt_eq_loc] at h; framecalc using h

private theorem sub_work_vmap_mem {p0 pC pW : BitVec 64} {in0 cert : List UInt8}
    {wl : WorkLayout} {scrLen : Nat} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (bytes p0 in0 ⋆ bytes pC cert ⋆ CpcWork.At pW wl scrLen ws ⋆ F) m) :
    (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW ws.state.toBytes ⋆
      (array (t := i32) (pW + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region (pW + BitVec.ofNat 64 wl.scratchOff) scrLen ⋆ F)) m := by
  rw [cpcWorkAt_eq_loc] at h; framecalc using h

private theorem sub_work_just_mem {p0 pC pW : BitVec 64} {in0 cert : List UInt8}
    {wl : WorkLayout} {scrLen : Nat} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64} :
    (bytes p0 in0 ⋆ bytes pC cert ⋆ CpcWork.At pW wl scrLen ws ⋆ F) m ↔
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW ws.state.toBytes ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        emp ⋆ region (pW + BitVec.ofNat 64 wl.scratchOff) scrLen ⋆
        (array (t := i32) (pW + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
          array (t := i32) (pW + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)) m := by
  rw [cpcWorkAt_eq_loc]
  exact ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩

private def lfkLoopStart (hs : List (Nat × Nat)) (posW : Nat) : Prop :=
  match hs with | [] => posW = 2 | (p, _) :: _ => p = 2
private def lfkLoopHeadEq (hs : List (Nat × Nat)) (off : Nat) : Prop :=
  match hs with | [] => True | (p, _) :: _ => p = off

private theorem decodeKind_of_le2 {k : Nat} (hk : k ≤ 2) :
    ∃ kd, Linarith.decodeKind k = some kd := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact ⟨.le, rfl⟩
  · exact ⟨.lt, rfl⟩
  · exact ⟨.eq, rfl⟩

private theorem decodeOneLfkHyp_of_slice {cert : List UInt8} {baseOff posW plenW : Nat}
    (hfitCert : baseOff + 8 * plenW ≤ cert.length)
    (hkindLe : (auxRd64 cert (baseOff + 8 * posW)).toNat % 256 ≤ 2)
    (hposFit : posW + 1 + 2 * ((auxRd64 cert (baseOff + 8 * posW)).toNat / 256) ≤ plenW) :
    let nt := (auxRd64 cert (baseOff + 8 * posW)).toNat / 256
    let hypBs := (cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))
    ∃ h : Linarith.LinHyp,
      hypBs.length = 8 * (1 + 2 * nt) ∧ decodeOneLfkHyp? hypBs = some h := by
  dsimp only; generalize hntDef : (auxRd64 cert (baseOff + 8 * posW)).toNat / 256 = nt at hposFit ⊢
  have hhLen : ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))).length =
      8 * (1 + 2 * nt) := List.length_take_of_le (by simp only [List.length_drop]; omega)
  have hrd0 : auxRd64 ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))) 0 =
      auxRd64 cert (baseOff + 8 * posW) := by
    rw [auxRd64_take (by omega), auxRd64_drop, Nat.add_zero]
  rcases decodeKind_of_le2 hkindLe with ⟨kd, hkd⟩
  refine ⟨⟨kd, (List.range nt).map fun j =>
      { var := (auxRd64 ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt)))
          (8 * (1 + 2 * j))).toNat
        coeff := (auxRd64 ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt)))
          (8 * (2 + 2 * j))).toInt }⟩, hhLen, ?_⟩
  unfold decodeOneLfkHyp?
  have hnot8 : ¬ ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))).length < 8 := by
    rw [hhLen]; omega
  have hfitH : 8 * (1 + 2 * nt) ≤
      ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))).length := by
    rw [hhLen]; exact Nat.le_refl _
  simp only [hnot8, ↓reduceIte, hrd0, hkd, hntDef, hfitH]

private theorem lfk_decodeTerms_eq_aux {pws : List (BitVec 64)} {cert : List UInt8}
    {baseOff lpLen : Nat} (hfit : baseOff + lpLen ≤ cert.length)
    (hbo : bytes64 pws = (cert.drop baseOff).take lpLen) {off : Nat} :
    ∀ (nt j : Nat), off + 1 + 2 * (j + nt) ≤ pws.length →
      Linarith.decodeTerms pws (off + 1 + 2 * j) nt =
        ((List.range nt).map fun i =>
          let hypBs := (cert.drop (baseOff + 8 * off)).take (8 * (1 + 2 * (j + nt)))
          { var := (auxRd64 hypBs (8 * (1 + 2 * (j + i)))).toNat
            coeff := (auxRd64 hypBs (8 * (2 + 2 * (j + i)))).toInt })
  | 0, _, _ => rfl
  | nt + 1, j, hle => by
    have hpwsLen : 8 * pws.length = lpLen := by
      have h1 := congrArg List.length hbo
      rw [Common.bytes64_length_eq, List.length_take_of_le (by simp; omega)] at h1; exact h1
    have hwEq : ∀ w < pws.length, pws.getD w 0#64 = auxRd64 cert (baseOff + 8 * w) := by
      intro w hw; rw [← bytes64_getD_auxRd64 pws w hw, hbo, auxRd64_take (by omega), auxRd64_drop]
    unfold Linarith.decodeTerms; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hvar : (pws.getD (off + 1 + 2 * j) 0#64).toNat =
        (auxRd64 ((cert.drop (baseOff + 8 * off)).take (8 * (1 + 2 * (j + (nt + 1)))))
          (8 * (1 + 2 * (j + 0)))).toNat := by
      simp only [Nat.add_zero]
      rw [auxRd64_take (by omega), auxRd64_drop,
        show baseOff + 8 * off + 8 * (1 + 2 * j) = baseOff + 8 * (off + 1 + 2 * j) by omega,
        hwEq _ (by omega)]
    have hcoef : (pws.getD (off + 1 + 2 * j + 1) 0#64).toInt =
        (auxRd64 ((cert.drop (baseOff + 8 * off)).take (8 * (1 + 2 * (j + (nt + 1)))))
          (8 * (2 + 2 * (j + 0)))).toInt := by
      simp only [Nat.add_zero]
      rw [auxRd64_take (by omega), auxRd64_drop,
        show baseOff + 8 * off + 8 * (2 + 2 * j) = baseOff + 8 * (off + 1 + 2 * j + 1) by omega,
        hwEq _ (by omega)]
    dsimp only; rw [List.cons.injEq]; refine ⟨by simp only [hvar, hcoef], ?_⟩
    have ih := lfk_decodeTerms_eq_aux hfit hbo (off := off) nt (j + 1) (by omega)
    rw [show j + 1 + nt = j + (nt + 1) by omega] at ih
    rw [show off + 1 + 2 * j + 2 = off + 1 + 2 * (j + 1) by omega, ih]
    apply List.map_congr_left; intro i _; dsimp only [Function.comp_apply]
    rw [show j + 1 + i = j + (i + 1) by omega]

private theorem lfk_decodeHyps_of_loop {pws : List (BitVec 64)} {cert : List UInt8}
    {baseOff lpLen : Nat} (hfit : baseOff + lpLen ≤ cert.length)
    (hbo : bytes64 pws = (cert.drop baseOff).take lpLen) (hs : List (Nat × Nat)) :
    ∀ (off : Nat),
      (∀ (idx p nt : Nat), hs[idx]? = some (p, nt) →
        p < pws.length ∧ nt < 2 ^ 24 ∧ nt = (pws.getD p 0#64).toNat / 256 ∧
        p + 1 + 2 * nt ≤ pws.length ∧
        ∃ k, Linarith.decodeKind ((pws.getD p 0#64).toNat % 256) = some k) →
      lfkLoopHeadEq hs off →
      (∀ idx, idx + 1 < hs.length →
        match hs[idx]?, hs[idx + 1]? with
        | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
        | _, _ => True) →
      let endOff := match hs.getLast? with | none => off | some (p, nt) => p + 1 + 2 * nt
      ∃ (hyps : List Linarith.LinHyp),
        Linarith.decodeHyps pws hs.length off = some (hyps, endOff) ∧ hyps.length = hs.length ∧
        ∀ (idx p nt : Nat) (h : Linarith.LinHyp),
          hs[idx]? = some (p, nt) → hyps[idx]? = some h →
          decodeOneLfkHyp? ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))) = some h := by
  have hpwsLen : 8 * pws.length = lpLen := by
    have h1 := congrArg List.length hbo
    rw [Common.bytes64_length_eq, List.length_take_of_le (by simp; omega)] at h1; exact h1
  induction hs with
  | nil => intro off _ _ _; exact ⟨[], rfl, rfl, fun _ _ _ _ h => by cases h⟩
  | cons hd tl ih =>
    intro off hall hhd hchain; rcases hd with ⟨p, nt⟩; dsimp only [lfkLoopHeadEq] at hhd; subst hhd
    obtain ⟨hpLt, hntLt, hntEq, hfitP, hk, hkDec⟩ := hall 0 p nt rfl
    have hntMod : ((pws.getD p 0#64).toNat / 256) % 2 ^ 24 = nt := by
      rw [← hntEq, Nat.mod_eq_of_lt hntLt]
    have htlHd : lfkLoopHeadEq tl (p + 1 + 2 * nt) := by
      cases tl with | nil => trivial | cons _ _ => exact hchain 0 (by simp)
    obtain ⟨rest, hdecR, hlenR, hmemR⟩ := ih (p + 1 + 2 * nt)
      (fun idx p' nt' hg => hall (idx + 1) p' nt' hg) htlHd
      (fun idx hi => hchain (idx + 1) (by simp at hi ⊢; omega))
    have hdec : Linarith.decodeHyps pws (tl.length + 1) p =
        some (⟨hk, Linarith.decodeTerms pws (p + 1) nt⟩ :: rest,
          match tl.getLast? with
          | none => p + 1 + 2 * nt | some (p', nt') => p' + 1 + 2 * nt') := by
      unfold Linarith.decodeHyps; dsimp only
      simp only [hpLt, ↓reduceIte, hkDec, hntMod, hfitP, hdecR]
    have hend : (match ((p, nt) :: tl).getLast? with
        | none => p | some (p', nt') => p' + 1 + 2 * nt') =
        (match tl.getLast? with
        | none => p + 1 + 2 * nt | some (p', nt') => p' + 1 + 2 * nt') := by cases tl <;> rfl
    rw [hend]
    refine ⟨⟨hk, Linarith.decodeTerms pws (p + 1) nt⟩ :: rest, hdec, by simp [hlenR], ?_⟩
    intro idx p' nt' h' hget1 hget2
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget1 hget2
      obtain ⟨rfl, rfl⟩ := hget1; subst hget2
      have htkLen : ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))).length =
          8 * (1 + 2 * nt) :=
        List.length_take_of_le (by simp only [List.length_drop]; omega)
      have hrd0 : auxRd64 ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))) 0 =
          pws.getD p 0#64 := by
        rw [auxRd64_take (by omega), auxRd64_drop, Nat.add_zero,
          ← bytes64_getD_auxRd64 pws p hpLt, hbo, auxRd64_take (by omega), auxRd64_drop]
      unfold decodeOneLfkHyp?
      have hnot8 : ¬ ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))).length < 8 := by
        rw [htkLen]; omega
      have hleTk : 8 * (1 + 2 * nt) ≤
          ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))).length := by
        rw [htkLen]; exact Nat.le_refl _
      simp only [hnot8, ↓reduceIte, hrd0, hkDec, ← hntEq, hleTk, Option.some.injEq]; congr 1
      have hdt := lfk_decodeTerms_eq_aux hfit hbo (off := p) nt 0 (by omega)
      simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] using hdt.symm
    | succ idx' => exact hmemR idx' p' nt' h' hget1 hget2

private theorem lfk_hyp_list_snoc {hs : List (Nat × Nat)} {posW nt : Nat}
    (hstart : lfkLoopStart hs posW)
    (hend : match hs.getLast? with | none => posW = 2 | some (pl, ntl) => posW = pl + 1 + 2 * ntl)
    (hchain : ∀ i, i + 1 < hs.length →
      match hs[i]?, hs[i + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
      | _, _ => True) :
    lfkLoopStart (hs ++ [(posW, nt)]) (posW + 1 + 2 * nt) ∧
    (match (hs ++ [(posW, nt)]).getLast? with
      | none => posW + 1 + 2 * nt = 2
      | some (pl, ntl) => posW + 1 + 2 * nt = pl + 1 + 2 * ntl) ∧
    (∀ i, i + 1 < (hs ++ [(posW, nt)]).length →
      match (hs ++ [(posW, nt)])[i]?, (hs ++ [(posW, nt)])[i + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
      | _, _ => True) := by
  refine ⟨?_, ?_, ?_⟩
  · cases hs with
    | nil => dsimp only [lfkLoopStart] at hstart ⊢; exact hstart
    | cons _ _ => dsimp only [lfkLoopStart, List.cons_append] at hstart ⊢; exact hstart
  · rw [List.getLast?_eq_getElem?, List.length_append, List.length_singleton,
      Nat.add_sub_cancel, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero]
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi; by_cases h1 : i + 1 < hs.length
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left h1]
      exact hchain i h1
    · have hiEq : i + 1 = hs.length := by omega
      have hiLt : i < hs.length := by omega
      have hlast : hs.getLast? = hs[i]? := by
        rw [List.getLast?_eq_getElem?, show hs.length - 1 = i by omega]
      rw [hlast, List.getElem?_eq_getElem hiLt] at hend
      rw [List.getElem?_append_left hiLt, List.getElem?_append_right (by omega),
        hiEq, Nat.sub_self, List.getElem?_cons_zero, List.getElem?_eq_getElem hiLt]
      rcases hsi : hs[i] with ⟨pl, ntl⟩; rw [hsi] at hend; exact hend

private theorem sub_lfk_flag0_close {modeFlags : BitVec 64}
    {p : Prob} {c : Cert} {s : StepRec} {premTerms : List TermId}
    {cert : List UInt8} {pws : List (BitVec 64)}
    {auxOff lpOff lpLen vmapOff nVars arithSort : Nat} {hs : List (Nat × Nat)}
    (hsArgs : s.args.size = 4) (hflags0 : s.header.flags = 0)
    (hlpOEq : lpOff = (s.args[0]'(by omega)).toNat)
    (hlpLEq : lpLen = (s.args[1]'(by omega)).toNat)
    (hasLe : arithSort ≤ 1) (hasRealOk : arithSort = 1 → modeAllowReal modeFlags = true)
    (hlpEnd : auxOff + lpOff + lpLen ≤ cert.length) (hlpGe16 : 16 ≤ lpLen)
    (hbo : bytes64 pws = (cert.drop (auxOff + lpOff)).take lpLen)
    (hwit : Linarith.LfkUnsatWitness pws) (hnvPos : 1 ≤ nVars)
    (hnvHdr : (auxRd64 cert (auxOff + lpOff) >>> 32).toNat = nVars)
    (hnhHdr : hs.length = (auxRd64 cert (auxOff + lpOff + 8) &&& 0xFFFFFFFF#64).toNat)
    (hvmapOk : ∀ vt ∈ auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1),
      vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
      (if arithSort = 0 then (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .int
       else (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .int ∨
         (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .real))
    (hstart : lfkLoopStart hs (lpLen / 8)) (hnhPos : 0 < hs.length)
    (hchain : ∀ i, i + 1 < hs.length →
      match hs[i]?, hs[i + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
      | _, _ => True)
    (hall : ∀ (i pIdx nt : Nat), hs[i]? = some (pIdx, nt) →
      pIdx < lpLen / 8 ∧ nt < 2 ^ 24 ∧
      nt = (auxRd64 cert (auxOff + lpOff + 8 * pIdx)).toNat / 256 ∧
      (auxRd64 cert (auxOff + lpOff + 8 * pIdx)).toNat % 256 ≤ 2 ∧
      pIdx + 1 + 2 * nt ≤ lpLen / 8 ∧
      ∃ h, decodeOneLfkHyp?
          ((cert.drop (auxOff + lpOff + 8 * pIdx)).take (8 * (1 + 2 * nt))) = some h ∧
        DagLinHypJustified ⟨p, c⟩ premTerms s.header.concl arithSort
          (auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)) h) :
    RawSubLfkStepOk modeFlags p c s premTerms := by
  have hpwsLen8 : 8 * pws.length = lpLen := by
    have h1 := congrArg List.length hbo
    rw [Common.bytes64_length_eq, List.length_take_of_le (by simp; omega)] at h1; exact h1
  have hwEq : ∀ w < pws.length, pws.getD w 0#64 = auxRd64 cert (auxOff + lpOff + 8 * w) := by
    intro w hw; rw [← bytes64_getD_auxRd64 pws w hw, hbo, auxRd64_take (by omega), auxRd64_drop]
  have hhd2 : lfkLoopHeadEq hs 2 := by
    cases hs with | nil => simp at hnhPos | cons _ _ => exact hstart
  obtain ⟨hyps, hdecH, hlenH, hlink⟩ := lfk_decodeHyps_of_loop hlpEnd hbo hs 2
    (fun i pIdx nt hg => by
      obtain ⟨hp, hnt, hntE, hkLe, hfi, _⟩ := hall i pIdx nt hg
      have hpPws : pIdx < pws.length := by omega
      rw [← hwEq pIdx hpPws] at hntE hkLe
      exact ⟨hpPws, hnt, hntE, by omega, decodeKind_of_le2 hkLe⟩)
    hhd2 hchain
  have hnhEq : hs.length = (pws.getD 1 0#64).toNat % 2 ^ 32 := by
    rw [hnhHdr, hwEq 1 (by omega), show auxOff + lpOff + 8 * 1 = auxOff + lpOff + 8 by omega,
      BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)
  have hnvEq : (pws.getD 0 0#64 >>> 32).toNat = 1 + vmapTids.length := by
    rw [hwEq 0 (by omega), Nat.mul_zero, Nat.add_zero, hnvHdr]
    simp only [vmapTids, auxVmapTids, List.length_map, List.length_range]; omega
  have hsLfk : s.subLfkArgs? = some ⟨(s.args[0]'(by omega)).toNat, (s.args[1]'(by omega)).toNat,
      (s.args[2]'(by omega)).toNat, (s.args[3]'(by omega)).toNat, false⟩ := by
    unfold StepRec.subLfkArgs?; simp [hsArgs, hflags0]
  have _ := hlpOEq; have _ := hlpLEq
  refine ⟨_, arithSort, vmapTids, hsLfk, hasLe, hasRealOk, hvmapOk,
    Or.inl ⟨rfl, pws, hyps, _, hwit, hnvEq, by rwa [← hnhEq], fun h hhMem => ?_⟩⟩
  rcases List.mem_iff_getElem.mp hhMem with ⟨i, hiLt, rfl⟩
  have hiHs : i < hs.length := by omega
  have hhyGet : hyps[i]? = some (hyps[i]'hiLt) := List.getElem?_eq_getElem hiLt
  obtain ⟨⟨pIdx, nt⟩, hhsGet⟩ : ∃ pr, hs[i]? = some pr :=
    ⟨hs[i]'hiHs, List.getElem?_eq_getElem hiHs⟩
  obtain ⟨_, _, _, _, _, h', hh'Dec, hh'Ok⟩ := hall i pIdx nt hhsGet
  have hEq : h' = hyps[i]'hiLt :=
    Option.some.inj (hh'Dec.symm.trans (hlink i pIdx nt _ hhsGet hhyGet))
  rwa [← hEq]

private abbrev SubWorkMem (p0 pC pW : BitVec 64) (in0 cert : List UInt8)
    (wl : WorkLayout) (scrLen : Nat) (ws : CpcWork) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes p0 in0 ⋆ bytes pC cert ⋆ CpcWork.At pW wl scrLen ws ⋆ F

private abbrev SubWorkMemScr (p0 pC pW : BitVec 64) (in0 cert : List UInt8)
    (wl : WorkLayout) (ws : CpcWork) (ScrPred F : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW ws.state.toBytes ⋆
    array (t := i32) (pW + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
    array (t := i32) (pW + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (pW + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
    ScrPred ⋆ F

private theorem wp_sub_vmap_call {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hVmap : Γ.Has "cpc_validate_vmap" cpcValidateVmapSpec)
    {wfMode : WfMode} {p0 l0 pC lC lW pW : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    {wl : WorkLayout} {ws : CpcWork} {vmapOff scrLen : Nat} {F : Mem 64 → Prop}
    {aW aVm aNv aSt aAs : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    (hstEq : ws.state = mkExpectedCpcState p0 l0 pC lC pW lW p c ws.state.cur_depth)
    (haW : aW.val = pW) (haSt : aSt.val = 1#64)
    (hvmPtr : aVm.val = pC + BitVec.ofNat 64 (c.header.layout.auxOff + vmapOff))
    (hnvPos : 1 ≤ aNv.val.toNat) (hnvLe : aNv.val.toNat ≤ 0x04000001)
    (hasLe : aAs.val.toNat ≤ 1)
    (hvmBnd : c.header.layout.auxOff + vmapOff + 4 * (1 + aNv.val.toNat) ≤ cert.length)
    (hm : SubWorkMem p0 pC pW in0 cert wl scrLen ws F m)
    (hk : ∀ rVm : BitVec 64, (rVm = 0#64 ∨ rVm = 1#64) →
      (rVm = 1#64 →
        ∀ vt ∈ auxVmapTids (cert.drop (c.header.layout.auxOff + vmapOff)) 1 (aNv.val.toNat - 1),
          vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
          (if aAs.val.toNat = 0 then (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .int
           else (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .int ∨
             (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .real)) →
      wp Γ Q X (k (rVm, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) "cpc_validate_vmap"
      (aW, aVm, aNv, aSt, aAs, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haW, haSt]
  refine hVmap _ m _ X ⟨wfMode, p0, l0, pC, lC, lW, in0, cert, p, rom, c,
    aSr, aSy, aNd, ws.state, vmapOff, _, hctx, hstEq,
    by show 1 ≤ aNv.val.toNat; exact hnvPos, hnvLe, hasLe, hvmPtr, hvmBnd,
    sub_work_vmap_mem hm, fun rVm hr01 hrOk => hk rVm hr01 fun hr1 vt hvt => ?_⟩
  rcases hrOk hr1 vt hvt with ⟨hL, hS⟩
  refine ⟨hL, ?_⟩
  by_cases ha0 : aAs.val.toNat = 0
  · have h0 : aAs.val = 0#64 := BitVec.eq_of_toNat_eq ha0; simpa [ha0, h0] using hS
  · have hne : aAs.val ≠ 0#64 := fun h0 => ha0 (by rw [h0]; rfl); simpa [ha0, hne] using hS

private theorem wp_sub_just_call {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (hJust : Γ.Has "cpc_justify_lfk_hyp" cpcJustifyLfkHypSpec)
    {wfMode : WfMode} {p0 l0 pC lC lW pW stepPtr fmBv : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    {stepIdx pos vmapOff lpOff lpLen posW nt nVars arithSort : Nat}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {ScrPred F : Mem 64 → Prop}
    {aW aStp aVm aNvs aHyp aScr : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hstepPtr : stepPtr = pC + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode p0 l0 pC lC pW lW in0 cert p rom c aSr aSy aNd
      stepIdx pos ws s premTerms)
    (hscrOffLe : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ lW.toNat)
    (hscrBaseNat : (pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff).toNat =
      pW.toNat + (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (haW : aW.val = pW) (haStp : aStp.val = stepPtr)
    (haVm : aVm.val = pC + BitVec.ofNat 64 (c.header.layout.auxOff + vmapOff))
    (haHyp : aHyp.val = pC + BitVec.ofNat 64 (c.header.layout.auxOff + (lpOff + 8 * posW)))
    (haScr : aScr.val = pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hnvsLo : (aNvs.val &&& 0xFFFFFFFF#64).toNat = nVars)
    (hnvsHi : ((aNvs.val >>> 32) &&& 1#64).toNat = arithSort)
    (hnvsFm : ((aNvs.val >>> 33) &&& 1#64) = fmBv)
    (hfm0 : fmBv = 0#64 → ScrPred = region (pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
      (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff))
    (hfm1 : fmBv ≠ 0#64 → ∃ htCap remB htWs,
      ScrPred = LfkFastReady (pW + BitVec.ofNat 64
        (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) nVars htCap remB htWs ∧
      LfkFastReadyWf pW lW (pW + BitVec.ofNat 64
        (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) nVars htCap remB htWs)
    (hnvPos : 1 ≤ nVars) (hnvMax : nVars ≤ 0x04000000) (hasLe1 : arithSort ≤ 1)
    (hvmapBnd : c.header.layout.auxOff + vmapOff + 4 * (1 + nVars) ≤ cert.length)
    (hscrGe : 8 * nVars + 64 ≤ lW.toNat -
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hposFitCert : (c.header.layout.auxOff + lpOff) + 8 * (lpLen / 8) ≤ cert.length)
    (hkindLe : (auxRd64 cert (c.header.layout.auxOff + lpOff + 8 * posW)).toNat % 256 ≤ 2)
    (hntEq : nt = (auxRd64 cert (c.header.layout.auxOff + lpOff + 8 * posW)).toNat / 256)
    (hfitPlen : posW + 1 + 2 * nt ≤ lpLen / 8)
    (hmL : SubWorkMemScr p0 pC pW in0 cert
      (computeWorkLayout p.header.nNodes.toNat c.header) ws ScrPred F ml)
    (hk : ∀ (rJ : BitVec 64) (mlJ : Mem 64) (hyp : Linarith.LinHyp),
      (rJ = 0#64 ∨ rJ = 1#64) →
      SubWorkMemScr p0 pC pW in0 cert
        (computeWorkLayout p.header.nNodes.toNat c.header) ws ScrPred F mlJ →
      decodeOneLfkHyp?
        ((cert.drop (c.header.layout.auxOff + lpOff + 8 * posW)).take (8 * (1 + 2 * nt))) =
        some hyp →
      (rJ = 1#64 → DagLinHypJustified ⟨p, c⟩ premTerms s.header.concl arithSort
        (auxVmapTids (cert.drop (c.header.layout.auxOff + vmapOff)) 1 (nVars - 1)) hyp) →
      wp Γ Q X (k (rJ, ())) mlJ) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) "cpc_justify_lfk_hyp"
      (aW, aStp, aVm, aNvs, aHyp, aScr, ()) k) ml := by
  rcases decodeOneLfkHyp_of_slice (cert := cert) (baseOff := c.header.layout.auxOff + lpOff)
    (posW := posW) (plenW := lpLen / 8) hposFitCert hkindLe
    (by rw [← hntEq]; exact hfitPlen) with ⟨hyp, hhypLen, hhypDec⟩
  rw [← hntEq] at hhypLen hhypDec
  apply wp_call_of_spec; dsimp only [vals]; rw [haW, haStp, haScr]
  apply hJust; unfold cpcJustifyLfkHypSpec; dsimp only; rw [hnvsFm]
  by_cases hfm : fmBv = 0#64
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hfm)]
    have hScrEq := hfm0 hfm
    have hmIn : (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW ws.state.toBytes ⋆
        array (t := i32) (pW + BitVec.ofNat 64
          (computeWorkLayout p.header.nNodes.toNat c.header).factOff) ws.fact ⋆
        emp ⋆ region (pW + BitVec.ofNat 64
          (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
          (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ⋆
        (array (t := i32) (pW + BitVec.ofNat 64
          (computeWorkLayout p.header.nNodes.toNat c.header).scopeOff) ws.scope ⋆
         array (t := i32) (pW + BitVec.ofNat 64
          (computeWorkLayout p.header.nNodes.toNat c.header).markOff) ws.mark ⋆ F)) ml := by
      dsimp only [SubWorkMemScr] at hmL; rw [hScrEq] at hmL; framecalc using hmL
    refine ⟨wfMode, p0, l0, pC, lC, lW, in0, cert, p, rom, c,
      aSr, aSy, aNd, stepIdx, pos, ws, s, premTerms, vmapOff,
      (cert.drop (c.header.layout.auxOff + lpOff + 8 * posW)).take (8 * (1 + 2 * nt)),
      hyp, lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff, emp, _,
      hstepPtr, hact,
      by rw [hnvsLo]; exact hnvPos,
      by rw [hnvsLo]; exact Nat.le_trans hnvMax (by decide),
      by rw [hnvsHi]; exact hasLe1,
      haVm, by rw [hnvsLo]; exact hvmapBnd, hhypDec, by rw [hnvsLo]; exact hscrGe,
      by rw [hscrBaseNat]; exact Nat.le_refl _,
      by rw [hscrBaseNat, Nat.add_assoc, Nat.add_sub_of_le hscrOffLe],
      Or.inr ⟨lpOff + 8 * posW, rfl, haHyp,
        by rw [hhypLen]; omega, by rw [hhypLen, ← Nat.add_assoc]⟩,
      hmIn, fun rJ mlJ hr01 hmJ' hrOk => ?_⟩
    have hmOut : SubWorkMemScr p0 pC pW in0 cert
        (computeWorkLayout p.header.nNodes.toNat c.header) ws ScrPred F mlJ := by
      dsimp only [SubWorkMemScr]; rw [hScrEq]; framecalc using hmJ'
    refine hk rJ mlJ hyp hr01 hmOut hhypDec fun hr1 => ?_
    have hj := hrOk hr1; dsimp only at hj; rwa [hnvsLo, hnvsHi] at hj
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hfm)]
    rcases hfm1 hfm with ⟨htCap, remB, htWs, hScrEq, hreadyWf⟩
    have hmIn : (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW ws.state.toBytes ⋆
        array (t := i32) (pW + BitVec.ofNat 64
          (computeWorkLayout p.header.nNodes.toNat c.header).factOff) ws.fact ⋆
        emp ⋆ LfkFastReady (pW + BitVec.ofNat 64
          (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
          (aNvs.val &&& 0xFFFFFFFF#64).toNat htCap remB htWs ⋆
        (array (t := i32) (pW + BitVec.ofNat 64
          (computeWorkLayout p.header.nNodes.toNat c.header).scopeOff) ws.scope ⋆
         array (t := i32) (pW + BitVec.ofNat 64
          (computeWorkLayout p.header.nNodes.toNat c.header).markOff) ws.mark ⋆ F)) ml := by
      dsimp only [SubWorkMemScr] at hmL; rw [hScrEq] at hmL; rw [hnvsLo]; framecalc using hmL
    refine ⟨wfMode, p0, l0, pC, lC, lW, in0, cert, p, rom, c,
      aSr, aSy, aNd, stepIdx, pos, ws, s, premTerms, vmapOff,
      (cert.drop (c.header.layout.auxOff + lpOff + 8 * posW)).take (8 * (1 + 2 * nt)),
      hyp, htCap, remB, htWs, emp, _,
      hstepPtr, hact,
      by rw [hnvsLo]; exact hnvPos,
      by rw [hnvsLo]; exact Nat.le_trans hnvMax (by decide),
      by rw [hnvsHi]; exact hasLe1,
      haVm, by rw [hnvsLo]; exact hvmapBnd, hhypDec, by rw [hnvsLo]; exact hreadyWf,
      Or.inr ⟨lpOff + 8 * posW, rfl, haHyp,
        by rw [hhypLen]; omega, by rw [hhypLen, ← Nat.add_assoc]⟩,
      hmIn, fun rJ mlJ hr01 hmJ' hrOk => ?_⟩
    have hmOut : SubWorkMemScr p0 pC pW in0 cert
        (computeWorkLayout p.header.nNodes.toNat c.header) ws ScrPred F mlJ := by
      dsimp only [SubWorkMemScr]; rw [hScrEq]; rw [hnvsLo] at hmJ'; framecalc using hmJ'
    refine hk rJ mlJ hyp hr01 hmOut hhypDec fun hr1 => ?_
    have hj := hrOk hr1; dsimp only at hj; rwa [hnvsLo, hnvsHi] at hj

private theorem wp_sub_lfk_bytes_call {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (hLfk : Γ.Has "lfk_check_bytes" lfkCheckBytesSpec)
    {p0 pC pW : BitVec 64} {in0 cert : List UInt8}
    {wl : WorkLayout} {ws : CpcWork}
    {auxOff lpOff lpLen lcOff lcLen subWlen scrLen : Nat} {F : Mem 64 → Prop}
    {aLp aLpL aLc aLcL aScr aSw : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hlpEnd : auxOff + lpOff + lpLen ≤ cert.length)
    (hlcEnd : auxOff + lcOff + lcLen ≤ cert.length)
    (hdisj : lpOff + lpLen ≤ lcOff ∨ lcOff + lcLen ≤ lpOff)
    (hcertFit : pC.toNat + cert.length < 2 ^ 64)
    (hscrFit : (pW + BitVec.ofNat 64 wl.scratchOff).toNat + scrLen < 2 ^ 64)
    (hwLe : subWlen ≤ scrLen)
    (hlp60 : lpLen < 2 ^ 60) (hlc60 : lcLen < 2 ^ 60) (hsw60 : subWlen < 2 ^ 60)
    (haLp : aLp.val = pC + BitVec.ofNat 64 (auxOff + lpOff))
    (haLpL : aLpL.val.toNat = lpLen)
    (haLc : aLc.val = pC + BitVec.ofNat 64 (auxOff + lcOff))
    (haLcL : aLcL.val.toNat = lcLen)
    (haScr : aScr.val = pW + BitVec.ofNat 64 wl.scratchOff)
    (haSw : aSw.val.toNat = subWlen)
    (hmL : SubWorkMem p0 pC pW in0 cert wl scrLen ws F ml)
    (hk : ∀ (lr : BitVec 64) (mlF : Mem 64),
      SubWorkMem p0 pC pW in0 cert wl scrLen ws F mlF →
      (lr = 1#64 → ∃ pws : List (BitVec 64),
        bytes64 pws = (cert.drop (auxOff + lpOff)).take lpLen ∧
        Linarith.LfkUnsatWitness pws) →
      wp Γ Q X (k (lr, ())) mlF) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) "lfk_check_bytes"
      (aLp, aLpL, aLc, aLcL, aScr, aSw, ()) k) ml := by
  rcases sub_lfk_mem_pack hlpEnd hlcEnd hdisj hcertFit hscrFit hwLe hmL
    with ⟨wb, Flfk, hpbL, hcbL, hwbL, hmLfk, hUnfLfk⟩
  apply wp_call_of_spec; dsimp only [vals]; rw [haLp, haLc, haScr]
  refine hLfk _ ml _ X ⟨_, _, wb, Flfk, hmLfk,
    haLpL.trans hpbL.symm, haLcL.trans hcbL.symm, haSw.trans hwbL.symm,
    by rw [hpbL]; exact hlp60, by rw [hcbL]; exact hlc60, by rw [hwbL]; exact hsw60,
    fun lr wb' mlF hwb'L hmF hlrOk => hk lr mlF (hUnfLfk wb' mlF hwb'L hmF) hlrOk⟩

private theorem wp_sub_ord_edges_and_bytes {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hOrdE : Γ.Has "cpc_check_ord_edges" cpcCheckOrdEdgesSpec)
    (hOrdB : Γ.Has "order_check_unsat_bytes" orderCheckBytesSpec)
    {wfMode : WfMode} {p0 l0 pC lC lW pW stepPtr modeFlags : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    {stepIdx pos lpOff lpLen vmapOff nVars nEdges arithSort subWlen : Nat}
    {oh0Bv nEdgesBv : BitVec 64}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {F : Mem 64 → Prop}
    {aW aStp aLp aVm aNvs aScr aLpL aSw : Arg Val i64}
    (hstepPtr : stepPtr = pC + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode p0 l0 pC lC pW lW in0 cert p rom c aSr aSy aNd
      stepIdx pos ws s premTerms)
    (hcertFit : pC.toNat + cert.length < 2 ^ 64)
    (hscrFit : (pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff).toNat +
      (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) < 2 ^ 64)
    (hsArgs4 : s.args.size = 4) (hflags1 : s.header.flags = 1)
    (hlc0 : (s.args[3]'(by omega)) = 0)
    (hSubExt : modeAllowSubExt modeFlags = true)
    (hasLe1 : arithSort ≤ 1) (hasRealOk : arithSort = 1 → modeAllowReal modeFlags = true)
    (hvmapOk : ∀ vt ∈ auxVmapTids (cert.drop (c.header.layout.auxOff + vmapOff)) 1 nVars,
      vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
      (if arithSort = 0 then (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .int
       else (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .int ∨
         (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .real))
    (hnvPos : 1 ≤ nVars) (hnvMax : nVars ≤ 0x04000000) (hneMax : nEdges ≤ 0x04000000)
    (hoh0Def : auxRd64 cert (c.header.layout.auxOff + lpOff) = oh0Bv)
    (hnvHdr : (oh0Bv >>> 32).toNat = nVars)
    (hneDef : auxRd64 cert (c.header.layout.auxOff + lpOff + 8) = nEdgesBv)
    (hneBvN : nEdgesBv.toNat = nEdges)
    (hlpLenEq : lpLen = 8 * (2 + 2 * nEdges))
    (hlpEnd : c.header.layout.auxOff + lpOff + lpLen ≤ cert.length)
    (hvmapEnd : c.header.layout.auxOff + vmapOff + 4 * (nVars + 2) ≤ cert.length)
    (hscrGeOrd : 8 * (nVars + 1) + 128 ≤
      lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hswLeScr : subWlen ≤
      lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hsw60 : subWlen < 2 ^ 60)
    (haW : aW.val = pW) (haStp : aStp.val = stepPtr)
    (haLp : aLp.val = pC + BitVec.ofNat 64 (c.header.layout.auxOff + lpOff))
    (haVm : aVm.val = pC + BitVec.ofNat 64 (c.header.layout.auxOff + vmapOff))
    (haScr : aScr.val = pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (haLpL : aLpL.val.toNat = lpLen) (haSw : aSw.val.toNat = subWlen)
    (hnvsLo : (aNvs.val &&& 0xFFFFFFFF#64).toNat = nVars)
    (hnvsHi : (aNvs.val >>> 32).toNat = arithSort)
    (hm : SubWorkMem p0 pC pW in0 cert
      (computeWorkLayout p.header.nNodes.toNat c.header)
      (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws F m)
    (hQ : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
      SubWorkMem p0 pC pW in0 cert
        (computeWorkLayout p.header.nNodes.toNat c.header)
        (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws F m' →
      (r = 1#64 → RawSubLfkStepOk modeFlags p c s premTerms) → Q (r, ()) m')
    {heq0 heq1 : _} :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "cpc_check_ord_edges"
        (aW, aStp, aLp, aVm, aNvs, aScr, ()) fun p1 =>
        .let_ (Op.mk (.cmp .eq i64 .bool heq0) (Arg.var p1.1, Arg.imm 0, ())) fun p2 =>
          .jnz (Arg.var p2.1) (.ret (Arg.imm 0, ()))
            (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "order_check_unsat_bytes"
              (aLp, aLpL, Arg.imm 0, Arg.imm 0, aScr, aSw, ()) fun p3 =>
              .group (sig := [[i64]])
                (fun _ => .cons (fun q => .ret (Arg.var q.1, ())) .nil)
                fun ⟨J, ⟨⟩⟩ =>
                  .let_ (Op.mk (.cmp .eq i64 .bool heq1) (Arg.var p3.1, Arg.imm 1, ())) fun c1 =>
                    .jnz (Arg.var c1.1)
                      (.jump J (Arg.imm 1, ())) (.jump J (Arg.imm 0, ())))) m := by
  let auxOff := c.header.layout.auxOff
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let scrLen := lW.toNat - wl.scratchOff
  let pb := (cert.drop (auxOff + lpOff)).take lpLen
  have hpbLen : pb.length = 8 * (2 + 2 * nEdges) := by
    dsimp only [pb]; rw [List.length_take_of_le (by simp only [List.length_drop]; omega), hlpLenEq]
  obtain ⟨ordWs, hordLen, hordBo⟩ := Common.exists_words (2 + 2 * nEdges) pb hpbLen
  have hordGet0 : ordWs.getD 0 0#64 = oh0Bv := by
    rw [← bytes64_getD_auxRd64 ordWs 0 (by omega), hordBo]; dsimp only [pb]
    rw [Nat.mul_zero, auxRd64_take (by omega), auxRd64_drop, Nat.add_zero, hoh0Def]
  have hordGet1 : ordWs.getD 1 0#64 = nEdgesBv := by
    rw [← bytes64_getD_auxRd64 ordWs 1 (by omega), hordBo]; dsimp only [pb]
    rw [show 8 * 1 = 8 from rfl, auxRd64_take (by omega), auxRd64_drop, hneDef]
  apply wp_call_of_spec; dsimp only [vals]; rw [haW, haStp, haScr]
  refine hOrdE _ m _ X ⟨wfMode, p0, l0, pC, lC, lW, in0, cert, p, rom, c,
    aSr, aSy, aNd, stepIdx, pos, ws, s, premTerms, lpOff, vmapOff, ordWs, scrLen, F,
    hstepPtr, hact,
    by rw [hnvsLo]; exact hnvPos,
    by rw [hnvsLo]; exact hnvMax,
    by rw [hnvsHi]; exact hasLe1,
    by rw [hordGet1, hneBvN]; exact hneMax,
    haLp,
    by rw [hordGet1, hneBvN]; exact hordLen,
    by rw [hordLen, ← hlpLenEq]; exact hlpEnd,
    by rw [hordLen, ← hlpLenEq]; exact hordBo,
    haVm,
    by rw [hnvsLo]; exact hvmapEnd,
    rfl, rfl,
    by rw [hnvsLo]; exact hscrGeOrd,
    hm, fun rOE mOE hrOE01 hmOE hrOEOk => ?_⟩
  c0_hstraight
  refine wp_jnz_split'
    (fun _ => by
      c0_hfast_nobound
      exact hQ 0#64 mOE (Or.inl rfl) hmOE (fun hc => absurd hc (by decide)))
    (fun hrOENe0 => ?_)
  have hEdgesJust := hrOEOk (hrOE01.resolve_left (of_decide_eq_false hrOENe0))
  dsimp only at hEdgesJust; rw [hnvsLo, hnvsHi, hordGet1, hneBvN] at hEdgesJust
  rcases sub_ord_mem_pack hlpEnd hcertFit hscrFit hswLeScr hmOE
    with ⟨wb, Ford, hpbL, hwbL, hmOrd, hUnfOrd⟩
  apply wp_call_of_spec; dsimp only [vals]; rw [haLp, haScr]
  refine hOrdB _ mOE _ X ⟨_, [], wb, Ford, hmOrd,
    haLpL.trans hpbL.symm, rfl, haSw.trans hwbL.symm,
    by rw [hpbL]; omega, by decide, by rw [hwbL]; exact hsw60,
    fun orR wb' mlO hwb'L hmO horOk => ?_⟩
  have hmO' := hUnfOrd wb' mlO hwb'L hmO
  refine wp_join_grp_mem (ts := [i64])
    (fun (retV, ()) => (retV = 0#64 ∨ retV = 1#64) ∧ (retV = 1#64 → orR = 1#64))
    (fun ⟨retV, ⟨⟩⟩ ⟨hr01, hrImp⟩ => by
      c0_hfast_nogrp_nobound
      refine hQ retV mlO hr01 hmO' fun hr1 => ?_
      rcases horOk (hrImp hr1) with ⟨pws, hboPws, hwitOrd⟩
      have hpwsEq : pws = ordWs := bytes64_inj_eq (hboPws.trans hordBo.symm)
      subst hpwsEq
      let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 nVars
      have hvmapL : vmapTids.length = nVars := by simp [vmapTids, auxVmapTids]
      have hsLfk1 : s.subLfkArgs? = some ⟨(s.args[0]'(by omega)).toNat,
          (s.args[1]'(by omega)).toNat, (s.args[2]'(by omega)).toNat, 0, true⟩ := by
        unfold StepRec.subLfkArgs?; simp [hsArgs4, hflags1, hlc0]
      refine ⟨_, arithSort, vmapTids, hsLfk1, hasLe1, hasRealOk, hvmapOk,
        Or.inr ⟨rfl, hSubExt, pws, nEdges, hwitOrd,
          by rw [hordGet0, hnvHdr, hvmapL],
          by rw [hordGet1, hneBvN],
          by rw [hvmapL]; exact hEdgesJust⟩⟩)
    (fun _ hJRet => by
      c0_hstraight
      refine wp_jnz_split' (fun hor1B => ?_) (fun _ => ?_)
      · c0_hfast_nogrp_nobound
        exact hJRet (1#64, ()) ⟨Or.inr rfl, fun _ => of_decide_eq_true hor1B⟩
      · c0_hfast_nogrp_nobound
        exact hJRet (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩)

private theorem wp_sub_lfk_hyps_and_bytes {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hJust : Γ.Has "cpc_justify_lfk_hyp" cpcJustifyLfkHypSpec)
    (hLfk : Γ.Has "lfk_check_bytes" lfkCheckBytesSpec)
    {wfMode : WfMode} {p0 l0 pC lC lW pW stepPtr modeFlags : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    {stepIdx pos : Nat} {ws : CpcWork} {s : StepRec} {premTerms : List TermId}
    {ScrPred F : Mem 64 → Prop}
    {lpOffBv lpLenBv lcOffBv lcLenBv vmapOffBv nVarsBv nHypsBv asBv swBv fmBv : BitVec 64}
    {aW aStp aAuxB aLp aLpL aPlenW aLcO aLcL aVm aNh aNv aAs aFm aScr aSw : Arg Val i64}
    (hstepPtr : stepPtr = pC + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode p0 l0 pC lC pW lW in0 cert p rom c aSr aSy aNd
      stepIdx pos ws s premTerms)
    (hcertFit : pC.toNat + cert.length < 2 ^ 64)
    (hscrOffLe : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ lW.toNat)
    (hscrBaseNat : (pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff).toNat =
      pW.toNat + (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hscrFit : (pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff).toNat +
      (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) < 2 ^ 64)
    (hsArgs4 : s.args.size = 4) (hflags0 : s.header.flags = 0)
    (harg0Eq : lpOffBv.toNat = (s.args[0]'(by omega)).toNat)
    (harg1Eq : lpLenBv.toNat = (s.args[1]'(by omega)).toNat)
    (hlpEnd : c.header.layout.auxOff + lpOffBv.toNat + lpLenBv.toNat ≤ cert.length)
    (hlcEnd : c.header.layout.auxOff + lcOffBv.toNat + lcLenBv.toNat ≤ cert.length)
    (hvmapEnd : c.header.layout.auxOff + vmapOffBv.toNat + 4 * (1 + nVarsBv.toNat) ≤ cert.length)
    (hdisj : lpOffBv.toNat + lpLenBv.toNat ≤ lcOffBv.toNat ∨
      lcOffBv.toNat + lcLenBv.toNat ≤ lpOffBv.toNat)
    (hlpGe16 : 16 ≤ lpLenBv.toNat)
    (hlp60 : lpLenBv.toNat < 2 ^ 60) (hlc60 : lcLenBv.toNat < 2 ^ 60)
    (hnvPos : 1 ≤ nVarsBv.toNat) (hnvMax : nVarsBv.toNat ≤ 0x04000000)
    (hnhPos : 1 ≤ nHypsBv.toNat) (hnh32 : nHypsBv.toNat < 2 ^ 32)
    (hasLe1 : asBv.toNat ≤ 1) (hasRealOk : asBv.toNat = 1 → modeAllowReal modeFlags = true)
    (hnvHdrEq : (auxRd64 cert (c.header.layout.auxOff + lpOffBv.toNat) >>> 32).toNat =
      nVarsBv.toNat)
    (hnhHdrEq : (auxRd64 cert (c.header.layout.auxOff + lpOffBv.toNat + 8) &&& 0xFFFFFFFF#64) =
      nHypsBv)
    (hvmapOk : ∀ vt ∈ auxVmapTids
        (cert.drop (c.header.layout.auxOff + vmapOffBv.toNat)) 1 (nVarsBv.toNat - 1),
      vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
      (if asBv.toNat = 0 then (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .int
       else (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .int ∨
         (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .real))
    (hscrGe : 8 * nVarsBv.toNat + 64 ≤
      lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hswLeScr : swBv.toNat ≤
      lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hswCap : swBv.toNat ≤ 0x40000000)
    (haW : aW.val = pW) (haStp : aStp.val = stepPtr)
    (haAuxB : aAuxB.val = pC + BitVec.ofNat 64 c.header.layout.auxOff)
    (haLp : aLp.val = pC + BitVec.ofNat 64 (c.header.layout.auxOff + lpOffBv.toNat))
    (haLpL : aLpL.val = lpLenBv) (haPlenW : aPlenW.val = lpLenBv >>> (3 : Nat))
    (haLcO : aLcO.val = lcOffBv) (haLcL : aLcL.val = lcLenBv)
    (haVm : aVm.val = pC + BitVec.ofNat 64 (c.header.layout.auxOff + vmapOffBv.toNat))
    (haNh : aNh.val = nHypsBv) (haNv : aNv.val = nVarsBv) (haAs : aAs.val = asBv)
    (haFm : aFm.val = fmBv)
    (haScr : aScr.val = pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (haSw : aSw.val = swBv)
    (hfm01 : fmBv = 0#64 ∨ fmBv = 1#64)
    (hfm0 : fmBv = 0#64 → ScrPred = region (pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
      (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff))
    (hfm1 : fmBv ≠ 0#64 → ∃ htCap remB htWs,
      ScrPred = LfkFastReady (pW + BitVec.ofNat 64
        (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
        nVarsBv.toNat htCap remB htWs ∧
      LfkFastReadyWf pW lW (pW + BitVec.ofNat 64
        (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
        nVarsBv.toNat htCap remB htWs)
    (hUncarve : ∀ (m2 : Mem 64) (R2 : Mem 64 → Prop), (ScrPred ⋆ R2) m2 →
      (region (pW + BitVec.ofNat 64
        (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
        (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ⋆ R2) m2)
    (hm : SubWorkMemScr p0 pC pW in0 cert
      (computeWorkLayout p.header.nNodes.toNat c.header) ws ScrPred F m)
    (hQ : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
      SubWorkMem p0 pC pW in0 cert
        (computeWorkLayout p.header.nNodes.toNat c.header)
        (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws F m' →
      (r = 1#64 → RawSubLfkStepOk modeFlags p c s premTerms) → Q (r, ()) m')
    {hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 : _} :
    wp Γ Q X
      (.group (sig := [[i64, i64]])
        (fun Js => .cons (fun (q : Tup Val [i64, i64]) =>
          .let_ (Op.mk (.cmp .ult i64 .bool hc0) (Arg.var q.2.1, aNh, ())) fun p1 =>
            .jnz (Arg.var p1.1)
              (.let_ (Op.mk (.cmp .uge i64 .bool hc1) (Arg.var q.1, aPlenW, ())) fun p2 =>
                .jnz (Arg.var p2.1) (.ret (Arg.imm 0, ()))
                  (.let_ (Op.mk (.shl i64) (Arg.var q.1, Arg.imm 3, ())) fun p3 =>
                    .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64"
                      (aLp, Arg.var p3.1, ()) fun p4 =>
                      .let_ (Op.mk (.lshr i64) (Arg.var p4.1, Arg.imm 8, ())) fun p5 =>
                        .let_ (Op.mk (.and i64) (Arg.var p4.1, Arg.imm 255, ())) fun p6 =>
                          .let_ (Op.mk (.cmp .ugt i64 .bool hc2)
                            (Arg.var p6.1, Arg.imm 2, ())) fun p7 =>
                            .jnz (Arg.var p7.1) (.ret (Arg.imm 0, ()))
                              (.let_ (Op.mk (.cmp .uge i64 .bool hc3)
                                (Arg.var p5.1, Arg.imm 16777216, ())) fun p8 =>
                                .jnz (Arg.var p8.1) (.ret (Arg.imm 0, ()))
                                  (.let_ (Op.mk (.cmp .ugt i64 .bool hc4)
                                    (Arg.var p5.1, aPlenW, ())) fun p9 =>
                                    .jnz (Arg.var p9.1) (.ret (Arg.imm 0, ()))
                                      (.let_ (Op.mk (.add i64)
                                        (Arg.var q.1, Arg.imm 1, ())) fun p10 =>
                                        .let_ (Op.mk (.shl i64)
                                          (Arg.var p5.1, Arg.imm 1, ())) fun p11 =>
                                          .let_ (Op.mk (.add i64)
                                            (Arg.var p10.1, Arg.var p11.1, ())) fun p12 =>
                                            .let_ (Op.mk (.cmp .ugt i64 .bool hc5)
                                              (Arg.var p12.1, aPlenW, ())) fun p13 =>
                                              .jnz (Arg.var p13.1) (.ret (Arg.imm 0, ()))
                                                (.let_ (Op.mk (.shl i64)
                                                  (aAs, Arg.imm 32, ())) fun p14 =>
                                                  .let_ (Op.mk (.or i64)
                                                    (aNv, Arg.var p14.1, ())) fun p15 =>
                                                    .let_ (Op.mk (.shl i64)
                                                      (aFm, Arg.imm 33, ())) fun p15a =>
                                                      .let_ (Op.mk (.or i64)
          (Arg.var p15.1, Arg.var p15a.1, ())) fun p15b =>
                                                        .let_ (Op.mk (.shl i64)
          (Arg.var q.2.1, Arg.imm 34, ())) fun p15c =>
                                                          .let_ (Op.mk (.or i64)
          (Arg.var p15b.1, Arg.var p15c.1, ())) fun p15d =>
                                                            .let_ (Op.mk (.shl i64)
          (Arg.var q.1, Arg.imm 3, ())) fun p16 =>
                                                              .let_ (Op.mk (.add i64)
          (aLp, Arg.var p16.1, ())) fun p17 =>
          .call (as := [i64, i64, i64, i64, i64, i64])
          (bs := [i64]) "cpc_justify_lfk_hyp"
                                                                  (aW, aStp, aVm, Arg.var p15d.1,
          Arg.var p17.1, aScr, ()) fun p18 =>
                                                          .let_ (Op.mk (.cmp .eq i64 .bool hc6)
                                                            (Arg.var p18.1, Arg.imm 0, ()))
                                                            fun p19 =>
                                                            .jnz (Arg.var p19.1)
                                                              (.ret (Arg.imm 0, ()))
                                                              (.let_ (Op.mk (.add i64)
                                                                (Arg.var q.1, Arg.imm 1, ()))
                                                                fun p20 =>
                                                                .let_ (Op.mk (.shl i64)
                                                                  (Arg.var p5.1, Arg.imm 1, ()))
                                                                  fun p21 =>
                                                                  .let_ (Op.mk (.add i64)
                                                                    (Arg.var p20.1, Arg.var p21.1,
                                                                     ())) fun p22 =>
                                                                    .let_ (Op.mk (.add i64)
                                                                      (Arg.var q.2.1, Arg.imm 1,
                                                                       ())) fun p23 =>
                                                                      .jump Js.1
                                                                        (Arg.var p22.1,
                                                                         Arg.var p23.1, ()))))))))
              (.let_ (Op.mk (.cmp .ne i64 .bool hc7) (Arg.var q.1, aPlenW, ())) fun q1 =>
                .jnz (Arg.var q1.1) (.ret (Arg.imm 0, ()))
                  (.let_ (Op.mk (.add i64) (aAuxB, aLcO, ())) fun q2 =>
                    .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lfk_check_bytes"
                      (aLp, aLpL, Arg.var q2.1, aLcL, aScr, aSw, ()) fun q3 =>
                      .group (sig := [[i64]])
                        (fun _ => .cons (fun r => .ret (Arg.var r.1, ())) .nil)
                        fun Js =>
                          .let_ (Op.mk (.cmp .eq i64 .bool hc8)
                            (Arg.var q3.1, Arg.imm 1, ())) fun c1 =>
                            .jnz (Arg.var c1.1)
                              (.jump Js.1 (Arg.imm 1, ())) (.jump Js.1 (Arg.imm 0, ())))))
        .nil)
        fun Js => .jump Js.1 (Arg.imm 2, Arg.imm 0, ())) m := by
  let d : DagView := ⟨p, c⟩
  let auxOff := c.header.layout.auxOff
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let scrLen := lW.toNat - wl.scratchOff
  let MemInv := SubWorkMemScr p0 pC pW in0 cert wl ws ScrPred F
  have hUnc : ∀ m', MemInv m' → SubWorkMem p0 pC pW in0 cert wl scrLen ws F m' := by
    intro m' hm'
    have h1 := hUncarve m'
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW ws.state.toBytes ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)
      (sep_cast hm' (by dsimp only [MemInv, SubWorkMemScr]; ac_rfl))
    dsimp only [SubWorkMem]; rw [cpcWorkAt_eq_loc]; exact sep_cast h1 (by ac_rfl)
  have herr0 : ∀ m', MemInv m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) (hUnc m' hm') (fun hc => absurd hc (by decide))
  have hfmLe : fmBv.toNat ≤ 1 := by rcases hfm01 with rfl | rfl <;> decide
  let plenWBv := lpLenBv >>> (3 : Nat)
  have hplenWN : plenWBv.toNat = lpLenBv.toNat / 8 := by
    dsimp only [plenWBv]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine wp_loop_inv (ts := [i64, i64])
    (fun (posW, hi, ()) ml =>
      hi.toNat ≤ nHypsBv.toNat ∧ posW.toNat ≤ plenWBv.toNat ∧ MemInv ml ∧
      ∃ hs : List (Nat × Nat), hs.length = hi.toNat ∧
        lfkLoopStart hs posW.toNat ∧
        (match hs.getLast? with
          | none => posW.toNat = 2 | some (pl, ntl) => posW.toNat = pl + 1 + 2 * ntl) ∧
        (∀ idx, idx + 1 < hs.length →
          match hs[idx]?, hs[idx + 1]? with
          | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
          | _, _ => True) ∧
        (∀ (idx pIdx nt : Nat), hs[idx]? = some (pIdx, nt) →
          pIdx < lpLenBv.toNat / 8 ∧ nt < 2 ^ 24 ∧
          nt = (auxRd64 cert (auxOff + lpOffBv.toNat + 8 * pIdx)).toNat / 256 ∧
          (auxRd64 cert (auxOff + lpOffBv.toNat + 8 * pIdx)).toNat % 256 ≤ 2 ∧
          pIdx + 1 + 2 * nt ≤ lpLenBv.toNat / 8 ∧
          ∃ h, decodeOneLfkHyp?
              ((cert.drop (auxOff + lpOffBv.toNat + 8 * pIdx)).take (8 * (1 + 2 * nt))) = some h ∧
            DagLinHypJustified d premTerms s.header.concl asBv.toNat
              (auxVmapTids (cert.drop (auxOff + vmapOffBv.toNat)) 1 (nVarsBv.toNat - 1)) h))
    (fun (_, hi, ()) _ => nHypsBv.toNat - hi.toNat)
    (fun _ hJh => by
      c0_hfast_nogrp_nobound
      exact hJh (2#64, 0#64, ()) m
        ⟨Nat.zero_le _, by rw [hplenWN]; change 2 ≤ _; omega, hm,
         [], rfl, rfl, rfl, fun _ h => by simp at h, fun _ _ _ h => by cases h⟩)
    (fun _ ⟨posW, hi, ⟨⟩⟩ ml ⟨hhiLe, _hposLe, hmL, hs, hhsLen, hhsStart, hhsEnd,
      hhsChain, hhsAll⟩ ihH => ?_)
  try dsimp only [Blocks.get]; c0_hstraight
  refine wp_jnz_split' (fun hhiLtB => ?_) (fun hhiGeB => ?_)
  · have hhiLt : hi.toNat < nHypsBv.toNat := by
      have h1 := lt_of_bv_ult_true hhiLtB; rwa [haNh] at h1
    have herr0L : Q (0#64, ()) ml := herr0 ml hmL
    guard_ret0 herr0L hposLtB
    have hposLt : posW.toNat < lpLenBv.toNat / 8 := by
      have h1 := lt_of_bv_ule_false hposLtB; rwa [haPlenW, hplenWN] at h1
    have hmCertL : (bytes pC cert ⋆
        (bytes p0 in0 ⋆ bytes pW ws.state.toBytes ⋆
          array (t := i32) (pW + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          array (t := i32) (pW + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
          array (t := i32) (pW + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
          ScrPred ⋆ F)) ml :=
      sep_cast hmL (by dsimp only [MemInv, SubWorkMemScr]; ac_rfl)
    have hposFitCert : (auxOff + lpOffBv.toNat) + 8 * (lpLenBv.toNat / 8) ≤ cert.length := by
      dsimp only [auxOff]; omega
    have hposBnd : (auxOff + lpOffBv.toNat) + 8 * posW.toNat + 8 ≤ cert.length := by omega
    have hp8 : (posW <<< (3 : Nat)).toNat = 8 * posW.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega)]; omega
    c0_hstraight
    refine wp_call_aux_rd64_off hAux64 haLp hp8 hcertFit hposBnd hmCertL ?_
    generalize hhhDef : auxRd64 cert (auxOff + lpOffBv.toNat + 8 * posW.toNat) = hhdrBv
    guard_ret0 herr0L hkindB; guard_ret0 herr0L hnt24B
    guard_ret0 herr0L _hntPlenB; guard_ret0 herr0L hfitPlenB
    rcases gen_bv64_of_ule_false hnt24B with ⟨ntBv, hntDef, hntLt24⟩
    change ntBv.toNat < 0x1000000 at hntLt24; rw [hntDef] at hfitPlenB ⊢
    have hntEq : ntBv.toNat =
        (auxRd64 cert (auxOff + lpOffBv.toNat + 8 * posW.toNat)).toNat / 256 := by
      have h1 : ntBv = hhdrBv >>> (8 : Nat) := hntDef.symm
      rw [h1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hhhDef]
    have hkindLe : (auxRd64 cert (auxOff + lpOffBv.toNat + 8 * posW.toNat)).toNat % 256 ≤ 2 := by
      have h1 := le_of_bv_ult_false hkindB
      rw [BitVec.toNat_and, show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, ← hhhDef] at h1; exact h1
    have hposNext : ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat =
        posW.toNat + 1 + 2 * ntBv.toNat := by
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
    have hfitPlen : posW.toNat + 1 + 2 * ntBv.toNat ≤ lpLenBv.toNat / 8 := by
      have h1 := le_of_bv_ult_false hfitPlenB; rw [haPlenW] at h1
      change ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat ≤ plenWBv.toNat at h1
      rwa [hposNext, hplenWN] at h1
    have hhypPtrEq : aLp.val + (posW <<< (3 : Nat)) =
        pC + BitVec.ofNat 64 (auxOff + (lpOffBv.toNat + 8 * posW.toNat)) := by
      rw [haLp, show (posW <<< (3 : Nat)) = BitVec.ofNat 64 (8 * posW.toNat) by
        apply BitVec.eq_of_toNat_eq
        rw [hp8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]
      rw [ptr_add_ofNat_assoc]; congr 1; congr 1; omega
    rcases bv64_pack_nv_as_fm_hint (nv := nVarsBv) (asBv := asBv) (fmBv := fmBv) (hintBv := hi)
      (Nat.lt_of_le_of_lt hnvMax (by decide)) hasLe1 hfmLe with ⟨hnvsLo, hnvsHi, hnvsFm⟩
    srefine wp_sub_just_call hJust hstepPtr hact hscrOffLe hscrBaseNat
      haW haStp haVm hhypPtrEq haScr
      (by change (((((aNv.val ||| (aAs.val <<< 32)) ||| (aFm.val <<< 33)) |||
            (hi <<< 34)) &&& 0xFFFFFFFF#64).toNat) = _
          rw [haNv, haAs, haFm]; exact hnvsLo)
      (by change ((((((aNv.val ||| (aAs.val <<< 32)) ||| (aFm.val <<< 33)) |||
            (hi <<< 34)) >>> 32) &&& 1#64).toNat) = _
          rw [haNv, haAs, haFm]; exact hnvsHi)
      (by change ((((((aNv.val ||| (aAs.val <<< 32)) ||| (aFm.val <<< 33)) |||
            (hi <<< 34)) >>> 33) &&& 1#64)) = _
          rw [haNv, haAs, haFm]; exact hnvsFm)
      hfm0 hfm1
      hnvPos hnvMax hasLe1 hvmapEnd hscrGe hposFitCert hkindLe hntEq hfitPlen
      hmL fun rJ mlJ hyp hrJ01 hmJ hhypDec hrJOk => ?_
    have herr0J : Q (0#64, ()) mlJ := herr0 mlJ hmJ
    guard_ret0 herr0J hrJNe0
    c0_hfast_nogrp_nobound
    have hj := hrJOk (hrJ01.resolve_left (of_decide_eq_false hrJNe0))
    have hhi1 : (hi + 1#64).toNat = hi.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    obtain ⟨hs1, hs2, hs3⟩ := lfk_hyp_list_snoc (nt := ntBv.toNat) hhsStart hhsEnd hhsChain
    refine ihH _ mlJ (by dsimp only; change _ - (hi + 1#64).toNat < _; rw [hhi1]; omega)
      ⟨by change (hi + 1#64).toNat ≤ _; rw [hhi1]; omega,
       by show ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat ≤ plenWBv.toNat
          rw [hposNext, hplenWN]; exact hfitPlen,
       hmJ, hs ++ [(posW.toNat, ntBv.toNat)],
       by change _ = (hi + 1#64).toNat; rw [List.length_append, hhsLen, hhi1]; rfl,
       by show lfkLoopStart _ ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat
          rw [hposNext]; exact hs1,
       by show (match (hs ++ [(posW.toNat, ntBv.toNat)]).getLast? with
            | none => ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat = 2
            | some (pl, ntl) => ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat = pl + 1 + 2 * ntl)
          rw [hposNext]; exact hs2,
       hs3, fun i p' nt' hget => ?_⟩
    by_cases hilt : i < hs.length
    · rw [List.getElem?_append_left hilt] at hget; exact hhsAll i p' nt' hget
    · have hiEq : i = hs.length := by
        cases Nat.lt_or_ge i (hs ++ [(posW.toNat, ntBv.toNat)]).length with
        | inl hlt2 => simp at hlt2; omega
        | inr hge2 => rw [List.getElem?_eq_none hge2] at hget; cases hget
      rw [List.getElem?_append_right (by omega), hiEq, Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
      rcases hget with ⟨rfl, rfl⟩
      exact ⟨hposLt, hntLt24, hntEq, hkindLe, hfitPlen, hyp, hhypDec, hj⟩
  · have hhiEq : hi.toNat = nHypsBv.toNat := by
      have h1 := le_of_bv_ult_false hhiGeB; rw [haNh] at h1; omega
    have herr0L : Q (0#64, ()) ml := herr0 ml hmL
    guard_ret0 herr0L hposEqB
    have hposEq : posW.toNat = lpLenBv.toNat / 8 := by
      have h1 := eq_of_bne_false hposEqB; rw [haPlenW] at h1; rw [h1, hplenWN]
    have hlcPtrEq : aAuxB.val + aLcO.val = pC + BitVec.ofNat 64 (auxOff + lcOffBv.toNat) := by
      rw [haAuxB, haLcO]; conv => lhs; rw [bv64_eq_ofNat_toNat lcOffBv]
      exact ptr_add_ofNat_assoc pC auxOff lcOffBv.toNat
    srefine wp_sub_lfk_bytes_call hLfk hlpEnd hlcEnd hdisj hcertFit hscrFit hswLeScr
      hlp60 hlc60
      (Nat.lt_of_le_of_lt hswCap (by decide)) haLp (by rw [haLpL]) hlcPtrEq (by rw [haLcL])
      haScr (by rw [haSw]) (hUnc ml hmL) fun lr mlF hmF' hlrOk => ?_
    refine wp_join_grp_mem (ts := [i64])
      (fun (retV, ()) => (retV = 0#64 ∨ retV = 1#64) ∧ (retV = 1#64 → lr = 1#64))
      (fun ⟨retV, ⟨⟩⟩ ⟨hr01, hrImp⟩ => by
        c0_hfast_nogrp_nobound
        refine hQ retV mlF hr01 hmF' fun hr1 => ?_
        rcases hlrOk (hrImp hr1) with ⟨pws, hbo, hwit⟩
        exact sub_lfk_flag0_close hsArgs4 hflags0 harg0Eq harg1Eq hasLe1 hasRealOk
          hlpEnd hlpGe16 hbo hwit hnvPos hnvHdrEq
          (by rw [hhsLen, hhiEq, hnhHdrEq]) hvmapOk (by rwa [← hposEq])
          (by rw [hhsLen, hhiEq]; omega) hhsChain hhsAll)
      (fun _ hJRet => by
        c0_hstraight
        refine wp_jnz_split' (fun hlr1B => ?_) (fun _ => ?_)
        · c0_hfast_nogrp_nobound
          exact hJRet (1#64, ()) ⟨Or.inr rfl, fun _ => of_decide_eq_true hlr1B⟩
        · c0_hfast_nogrp_nobound
          exact hJRet (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩)

private theorem wp_sub_lfk_flag0_run {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hJust : Γ.Has "cpc_justify_lfk_hyp" cpcJustifyLfkHypSpec)
    (hLfk : Γ.Has "lfk_check_bytes" lfkCheckBytesSpec)
    {wfMode : WfMode} {p0 l0 pC lC lW pW stepPtr modeFlags : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    {stepIdx pos : Nat} {ws : CpcWork} {s : StepRec} {premTerms : List TermId}
    {F : Mem 64 → Prop}
    {lpOffBv lpLenBv lcOffBv lcLenBv vmapOffBv nVarsBv nHypsBv asBv swBv : BitVec 64}
    {aW aStp aAuxB aLp aLpL aLcO aLcL aVm aNh aNv aAs aScr aSw : Arg Val i64}
    (hstepPtr : stepPtr = pC + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode p0 l0 pC lC pW lW in0 cert p rom c aSr aSy aNd
      stepIdx pos ws s premTerms)
    (hcertFit : pC.toNat + cert.length < 2 ^ 64) (hworkFit : pW.toNat + lW.toNat < 2 ^ 64)
    (hscrOffLe : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ lW.toNat)
    (hscrBaseNat : (pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff).toNat =
      pW.toNat + (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hscrFit : (pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff).toNat +
      (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) < 2 ^ 64)
    (hsArgs4 : s.args.size = 4) (hflags0 : s.header.flags = 0)
    (harg0Eq : lpOffBv.toNat = (s.args[0]'(by omega)).toNat)
    (harg1Eq : lpLenBv.toNat = (s.args[1]'(by omega)).toNat)
    (hlpEnd : c.header.layout.auxOff + lpOffBv.toNat + lpLenBv.toNat ≤ cert.length)
    (hlcEnd : c.header.layout.auxOff + lcOffBv.toNat + lcLenBv.toNat ≤ cert.length)
    (hvmapEnd : c.header.layout.auxOff + vmapOffBv.toNat + 4 * (1 + nVarsBv.toNat) ≤ cert.length)
    (hdisj : lpOffBv.toNat + lpLenBv.toNat ≤ lcOffBv.toNat ∨
      lcOffBv.toNat + lcLenBv.toNat ≤ lpOffBv.toNat)
    (hlpGe16 : 16 ≤ lpLenBv.toNat)
    (hlp60 : lpLenBv.toNat < 2 ^ 60) (hlc60 : lcLenBv.toNat < 2 ^ 60)
    (hnvPos : 1 ≤ nVarsBv.toNat) (hnvMax : nVarsBv.toNat ≤ 0x04000000)
    (hnhPos : 1 ≤ nHypsBv.toNat) (hnh32 : nHypsBv.toNat < 2 ^ 32)
    (hasLe1 : asBv.toNat ≤ 1) (hasRealOk : asBv.toNat = 1 → modeAllowReal modeFlags = true)
    (hnvHdrEq : (auxRd64 cert (c.header.layout.auxOff + lpOffBv.toNat) >>> 32).toNat =
      nVarsBv.toNat)
    (hnhHdrEq : (auxRd64 cert (c.header.layout.auxOff + lpOffBv.toNat + 8) &&& 0xFFFFFFFF#64) =
      nHypsBv)
    (hvmapOk : ∀ vt ∈ auxVmapTids
        (cert.drop (c.header.layout.auxOff + vmapOffBv.toNat)) 1 (nVarsBv.toNat - 1),
      vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
      (if asBv.toNat = 0 then (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .int
       else (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .int ∨
         (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .real))
    (hscrGe : 8 * nVarsBv.toNat + 64 ≤
      lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hswLeScr : swBv.toNat ≤
      lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hswCap : swBv.toNat ≤ 0x40000000)
    (haW : aW.val = pW) (haStp : aStp.val = stepPtr)
    (haAuxB : aAuxB.val = pC + BitVec.ofNat 64 c.header.layout.auxOff)
    (haLp : aLp.val = pC + BitVec.ofNat 64 (c.header.layout.auxOff + lpOffBv.toNat))
    (haLpL : aLpL.val = lpLenBv)
    (haLcO : aLcO.val = lcOffBv) (haLcL : aLcL.val = lcLenBv)
    (haVm : aVm.val = pC + BitVec.ofNat 64 (c.header.layout.auxOff + vmapOffBv.toNat))
    (haNh : aNh.val = nHypsBv) (haNv : aNv.val = nVarsBv) (haAs : aAs.val = asBv)
    (haScr : aScr.val = pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (haSw : aSw.val = swBv)
    (hm : SubWorkMem p0 pC pW in0 cert
      (computeWorkLayout p.header.nNodes.toNat c.header)
      (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws F m)
    (hQ : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
      SubWorkMem p0 pC pW in0 cert
        (computeWorkLayout p.header.nNodes.toNat c.header)
        (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws F m' →
      (r = 1#64 → RawSubLfkStepOk modeFlags p c s premTerms) → Q (r, ()) m')
    {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 : _} :
    let scrBase :=
      pW + BitVec.ofNat 64 (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff
    let vmPtr := pC + BitVec.ofNat 64 (c.header.layout.auxOff + vmapOffBv.toNat)
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun Jh => .cons (fun (qh : Tup Val [i64]) =>
          .group (sig := [[]])
            (fun _ => .cons (fun _ =>
              .let_ (Op.mk (.shl i64) (Arg.var qh.1, Arg.imm 2, ())) fun qh4 =>
              .let_ (Op.mk (.add i64) (Arg.imm 1056, Arg.var qh4.1, ())) fun accO =>
              .group (sig := [[i64]]) (fun _ => .cons (fun (qfm : Tup Val [i64]) =>
                .let_ (Op.mk (.lshr i64) (aLpL, Arg.imm 3, ())) fun pPlen =>
                .group (sig := [[i64, i64]])
                  (fun Js => .cons (fun (q : Tup Val [i64, i64]) =>
                    .let_ (Op.mk (.cmp .ult i64 .bool hc0) (Arg.var q.2.1, aNh, ())) fun p1 =>
                      .jnz (Arg.var p1.1)
          (.let_ (Op.mk (.cmp .uge i64 .bool hc1) (Arg.var q.1, Arg.var pPlen.1, ())) fun p2 =>
                          .jnz (Arg.var p2.1) (.ret (Arg.imm 0, ()))
                            (.let_ (Op.mk (.shl i64) (Arg.var q.1, Arg.imm 3, ())) fun p3 =>
                              .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64"
                                (aLp, Arg.var p3.1, ()) fun p4 =>
                                .let_ (Op.mk (.lshr i64) (Arg.var p4.1, Arg.imm 8, ())) fun p5 =>
          .let_ (Op.mk (.and i64) (Arg.var p4.1, Arg.imm 255, ())) fun p6 =>
                                    .let_ (Op.mk (.cmp .ugt i64 .bool hc2)
                                      (Arg.var p6.1, Arg.imm 2, ())) fun p7 =>
                                      .jnz (Arg.var p7.1) (.ret (Arg.imm 0, ()))
                                        (.let_ (Op.mk (.cmp .uge i64 .bool hc3)
                                          (Arg.var p5.1, Arg.imm 16777216, ())) fun p8 =>
                                          .jnz (Arg.var p8.1) (.ret (Arg.imm 0, ()))
                                            (.let_ (Op.mk (.cmp .ugt i64 .bool hc4)
                                              (Arg.var p5.1, Arg.var pPlen.1, ())) fun p9 =>
                                              .jnz (Arg.var p9.1) (.ret (Arg.imm 0, ()))
                                                (.let_ (Op.mk (.add i64)
                                                  (Arg.var q.1, Arg.imm 1, ())) fun p10 =>
                                                  .let_ (Op.mk (.shl i64)
                                                    (Arg.var p5.1, Arg.imm 1, ())) fun p11 =>
                                                    .let_ (Op.mk (.add i64)
          (Arg.var p10.1, Arg.var p11.1, ())) fun p12 =>
                                                      .let_ (Op.mk (.cmp .ugt i64 .bool hc5)
          (Arg.var p12.1, Arg.var pPlen.1, ())) fun p13 =>
          .jnz (Arg.var p13.1) (.ret (Arg.imm 0, ()))
                                                          (.let_ (Op.mk (.shl i64)
                                                            (aAs, Arg.imm 32, ())) fun p14 =>
                                                            .let_ (Op.mk (.or i64)
                                                              (aNv, Arg.var p14.1, ())) fun p15 =>
                                                              .let_ (Op.mk (.shl i64)
          (Arg.var qfm.1, Arg.imm 33, ())) fun p15a =>
                                                                .let_ (Op.mk (.or i64)
          (Arg.var p15.1, Arg.var p15a.1, ())) fun p15b =>
                                                                  .let_ (Op.mk (.shl i64)
          (Arg.var q.2.1, Arg.imm 34, ())) fun p15c =>
                                                                    .let_ (Op.mk (.or i64)
          (Arg.var p15b.1, Arg.var p15c.1, ())) fun p15d =>
                                                                      .let_ (Op.mk (.shl i64)
          (Arg.var q.1, Arg.imm 3, ())) fun p16 =>
                                                                        .let_ (Op.mk (.add i64)
          (aLp, Arg.var p16.1, ())) fun p17 =>
          .call (as := [i64, i64, i64, i64, i64, i64])
          (bs := [i64]) "cpc_justify_lfk_hyp"
          (aW, aStp, aVm, Arg.var p15d.1,
          Arg.var p17.1, aScr, ()) fun p18 =>
          .let_ (Op.mk (.cmp .eq i64 .bool hc6)
          (Arg.var p18.1, Arg.imm 0, ()))
                                                                              fun p19 =>
                                                                              .jnz (Arg.var p19.1)
          (.ret (Arg.imm 0, ()))
          (.let_ (Op.mk (.add i64)
          (Arg.var q.1, Arg.imm 1, ()))
                                                                                  fun p20 =>
          .let_ (Op.mk (.shl i64)
          (Arg.var p5.1, Arg.imm 1, ()))
                                                                                    fun p21 =>
          .let_ (Op.mk (.add i64)
          (Arg.var p20.1, Arg.var p21.1,
          ())) fun p22 =>
          .let_ (Op.mk (.add i64)
          (Arg.var q.2.1, Arg.imm 1,
          ())) fun p23 =>
                                                                                        .jump Js.1
          (Arg.var p22.1,
          Arg.var p23.1, ()))))))))
          (.let_ (Op.mk (.cmp .ne i64 .bool hc7) (Arg.var q.1, Arg.var pPlen.1, ())) fun q1 =>
                          .jnz (Arg.var q1.1) (.ret (Arg.imm 0, ()))
                            (.let_ (Op.mk (.add i64) (aAuxB, aLcO, ())) fun q2 =>
          .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lfk_check_bytes"
                                (aLp, aLpL, Arg.var q2.1, aLcL, aScr, aSw, ()) fun q3 =>
                                .group (sig := [[i64]])
                                  (fun _ => .cons (fun r => .ret (Arg.var r.1, ())) .nil)
                                  fun Js =>
                                    .let_ (Op.mk (.cmp .eq i64 .bool hc8)
                                      (Arg.var q3.1, Arg.imm 1, ())) fun c1 =>
                                      .jnz (Arg.var c1.1)
          (.jump Js.1 (Arg.imm 1, ())) (.jump Js.1 (Arg.imm 0, ())))))
                  .nil)
                  fun Js => .jump Js.1 (Arg.imm 2, Arg.imm 0, ())) .nil) fun Jfm =>
                .let_ (Op.mk (.shl i64) (Arg.var nVarsBv, Arg.imm 1, ())) fun nv2b =>
          .let_ (Op.mk (.cmp .uge i64 .bool h3) (Arg.var qh.1, Arg.var nv2b.1, ())) fun c3 =>
                .jnz (Arg.var c3.1)
                  (.let_ (Op.mk (.shl i64) (Arg.var nVarsBv, Arg.imm 3, ())) fun nv8 =>
                   .let_ (Op.mk (.add i64) (Arg.var accO.1, Arg.var nv8.1, ())) fun s1 =>
                   .let_ (Op.mk (.add i64) (Arg.var s1.1, Arg.imm 64, ())) fun s2 =>
          .let_ (Op.mk (.cmp .ule i64 .bool h4) (Arg.var s2.1, Arg.var swBv, ())) fun c4 =>
                   .jnz (Arg.var c4.1)
                     (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun z0 =>
                      .let_ (Op.mk (.mul i64) (Arg.var z0.1, Arg.imm 8, ())) fun o0 =>
                      .let_ (Op.mk (.add i64) (Arg.var scrBase, Arg.var o0.1, ())) fun p0 =>
                      .store (Arg.imm (t := i64) 0) (Arg.var p0.1)
                        (.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun z1 =>
                         .let_ (Op.mk (.mul i64) (Arg.var z1.1, Arg.imm 8, ())) fun o1 =>
                         .let_ (Op.mk (.add i64) (Arg.var scrBase, Arg.var o1.1, ())) fun p1 =>
                         .store (Arg.imm (t := i64) 0) (Arg.var p1.1)
                           (.let_ (Op.mk (.sext 32 64) (Arg.imm 2, ())) fun z2 =>
                            .let_ (Op.mk (.mul i64) (Arg.var z2.1, Arg.imm 8, ())) fun o2 =>
                            .let_ (Op.mk (.add i64) (Arg.var scrBase, Arg.var o2.1, ())) fun p2 =>
                            .let_ (Op.mk (.sub i64) (Arg.var qh.1, Arg.imm 1, ())) fun htm =>
                            .store (Arg.var htm.1) (Arg.var p2.1)
                              (.let_ (Op.mk (.sext 32 64) (Arg.imm 3, ())) fun z3 =>
                               .let_ (Op.mk (.mul i64) (Arg.var z3.1, Arg.imm 8, ())) fun o3 =>
          .let_ (Op.mk (.add i64) (Arg.var scrBase, Arg.var o3.1, ())) fun p3 =>
                               .store (Arg.var accO.1) (Arg.var p3.1)
          (.let_ (Op.mk (.add i64) (Arg.var scrBase, Arg.imm 1056, ())) fun htP =>
                                  .group (sig := [[i64]])
                                    (fun Jz => .cons (fun qz =>
                                      .let_ (Op.mk (.cmp .ult i64 .bool h5)
                                        (Arg.var qz.1, Arg.var qh.1, ())) fun cz =>
                                      .jnz (Arg.var cz.1)
          (.let_ (Op.mk (.mul i64) (Arg.var qz.1, Arg.imm 4, ())) fun ho =>
          .let_ (Op.mk (.add i64) (Arg.var htP.1, Arg.var ho.1, ())) fun hp =>
                                         .store (Arg.imm (t := i32) 0) (Arg.var hp.1)
          (.let_ (Op.mk (.add i64) (Arg.var qz.1, Arg.imm 1, ())) fun qz1 =>
                                            .jump Jz.1 (Arg.var qz1.1, ())))
          (.let_ (Op.mk (.sub i64) (Arg.var qh.1, Arg.imm 1, ())) fun htm2 =>
                                         .group (sig := [[i64]])
                                           (fun Jv => .cons (fun qv =>
                                             .let_ (Op.mk (.cmp .ult i64 .bool h6)
                                               (Arg.var qv.1, Arg.var nVarsBv, ())) fun cv =>
                                             .jnz (Arg.var cv.1)
          (.let_ (Op.mk (.add i64) (Arg.imm 1, Arg.var qv.1, ())) fun v1 =>
          .let_ (Op.mk (.shl i64) (Arg.var v1.1, Arg.imm 2, ())) fun vo =>
          .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32"
                                                  (Arg.var vmPtr, Arg.var vo.1, ()) fun vtid =>
                                                .let_ (Op.mk (.mul i64)
          (Arg.var vtid.1, Arg.imm 2654435761, ())) fun hsh =>
          .let_ (Op.mk (.lshr i64) (Arg.var hsh.1, Arg.imm 16, ())) fun hsh2 =>
          .let_ (Op.mk (.and i64) (Arg.var hsh2.1, Arg.var htm2.1, ())) fun sl0 =>
                                                .group (sig := [[i64, i64]])
                                                  (fun Jp => .cons (fun qp =>
                                                    .group (sig := [[]])
                                                      (fun _ => .cons (fun _ =>
                                                        .group (sig := [[]])
                                                          (fun _ => .cons (fun _ =>
          .let_ (Op.mk (.add i64) (Arg.var qv.1, Arg.imm 1, ())) fun qv1 =>
                                                            .jump Jv.1 (Arg.var qv1.1, ())) .nil)
                                                          fun Ji =>
                                                            .let_ (Op.mk (.cmp .ult i64 .bool h9)
          (Arg.var qp.2.1, Arg.var qh.1, ())) fun ci =>
                                                            .jnz (Arg.var ci.1)
          (.let_ (Op.mk (.mul i64) (Arg.var qp.1, Arg.imm 4, ())) fun io =>
          .let_ (Op.mk (.add i64) (Arg.var htP.1, Arg.var io.1, ())) fun ip =>
          .let_ (Op.mk (.trunc 64 32) (Arg.var qv.1, ())) fun vi32 =>
          .store (Arg.var vi32.1) (Arg.var ip.1) (.jump Ji.1 ()))
                                                              (.jump Ji.1 ())) .nil)
                                                      fun Jpe =>
                                                        .let_ (Op.mk (.cmp .ult i64 .bool h7)
          (Arg.var qp.2.1, Arg.var qh.1, ())) fun cp1 =>
                                                        .jnz (Arg.var cp1.1)
          (.let_ (Op.mk (.mul i64) (Arg.var qp.1, Arg.imm 4, ())) fun so =>
          .let_ (Op.mk (.add i64) (Arg.var htP.1, Arg.var so.1, ())) fun sp =>
                                                           .load i32 (Arg.var sp.1) fun hv =>
          .let_ (Op.mk (.cmp .ne i32 .bool h8) (Arg.var hv, Arg.imm 0, ())) fun cp2 =>
                                                           .jnz (Arg.var cp2.1)
          (.let_ (Op.mk (.add i64) (Arg.var qp.1, Arg.imm 1, ())) fun s1 =>
          .let_ (Op.mk (.and i64) (Arg.var s1.1, Arg.var htm2.1, ())) fun s2 =>
          .let_ (Op.mk (.add i64) (Arg.var qp.2.1, Arg.imm 1, ())) fun pr1 =>
          .jump Jp.1 (Arg.var s2.1, Arg.var pr1.1, ()))
                                                             (.jump Jpe.1 ()))
                                                          (.jump Jpe.1 ())) .nil)
          (fun Jp => .jump Jp.1 (Arg.var sl0.1, Arg.imm 0, ())))
          (.let_ (Op.mk (.add i64) (Arg.var scrBase, Arg.var accO.1, ())) fun accP =>
                                                .group (sig := [[i64]])
                                                  (fun Ja => .cons (fun qa =>
                                                    .let_ (Op.mk (.cmp .ult i64 .bool h10)
          (Arg.var qa.1, Arg.var nVarsBv, ())) fun ca =>
                                                    .jnz (Arg.var ca.1)
          (.let_ (Op.mk (.mul i64) (Arg.var qa.1, Arg.imm 8, ())) fun ao =>
          .let_ (Op.mk (.add i64) (Arg.var accP.1, Arg.var ao.1, ())) fun ap =>
          .store (Arg.imm (t := i64) 0) (Arg.var ap.1)
          (.let_ (Op.mk (.add i64) (Arg.var qa.1, Arg.imm 1, ())) fun qa1 =>
                                                          .jump Ja.1 (Arg.var qa1.1, ())))
                                                      (.jump Jfm.1 (Arg.imm 1, ()))) .nil)
                                                  (fun Ja => .jump Ja.1 (Arg.imm 0, ())))) .nil)
                                           (fun Jv => .jump Jv.1 (Arg.imm 1, ())))) .nil)
                                    (fun Jz => .jump Jz.1 (Arg.imm 0, ())))))))
                     (.jump Jfm.1 (Arg.imm 0, ())))
                  (.jump Jfm.1 (Arg.imm 0, ()))) .nil)
            fun Jex =>
              .let_ (Op.mk (.shl i64) (Arg.var nVarsBv, Arg.imm 1, ())) fun nv2 =>
              .let_ (Op.mk (.cmp .ult i64 .bool h1) (Arg.var qh.1, Arg.var nv2.1, ())) fun c1 =>
              .jnz (Arg.var c1.1)
          (.let_ (Op.mk (.cmp .ult i64 .bool h2) (Arg.var qh.1, Arg.imm 16777216, ())) fun c2 =>
                 .jnz (Arg.var c2.1)
                   (.let_ (Op.mk (.shl i64) (Arg.var qh.1, Arg.imm 1, ())) fun qh2 =>
                    .jump Jh.1 (Arg.var qh2.1, ()))
                   (.jump Jex.1 ()))
                (.jump Jex.1 ())) .nil)
        (fun Jh => .jump Jh.1 (Arg.imm 16, ()))) m := by
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let scrLen := lW.toNat - wl.scratchOff
  let scrBase := pW + BitVec.ofNat 64 wl.scratchOff
  have hmInitCarve : (bytes pC cert ⋆ region scrBase scrLen ⋆
      (bytes p0 in0 ⋆ bytes pW ws.state.toBytes ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)) m := by
    dsimp only [SubWorkMem] at hm; rw [cpcWorkAt_eq_loc] at hm
    exact sep_cast hm (by dsimp only [scrBase]; ac_rfl)
  refine wp_lfk_fast_init hAux32 (pW := pW) (workLen := lW) (pC := pC)
    (vmapBase := c.header.layout.auxOff + vmapOffBv.toNat) (scrLen := scrLen)
    hcertFit rfl hvmapEnd hnvPos (Nat.le_trans hnvMax (by decide)) hswLeScr
    (by rw [hscrBaseNat]; exact Nat.le_add_right _ _)
    (by rw [hscrBaseNat]; dsimp only [scrLen, wl]; omega)
    hworkFit hmInitCarve
    fun fmBv ScrPred mInit hfm01 hfm0 hfm1 hUncarve hmInit => ?_
  c0_hstraight
  exact wp_sub_lfk_hyps_and_bytes (fmBv := fmBv) (ScrPred := ScrPred)
    hAux64 hJust hLfk hstepPtr hact hcertFit
    hscrOffLe hscrBaseNat hscrFit hsArgs4 hflags0 harg0Eq harg1Eq
    hlpEnd hlcEnd hvmapEnd hdisj hlpGe16 hlp60 hlc60 hnvPos hnvMax hnhPos hnh32
    hasLe1 hasRealOk hnvHdrEq hnhHdrEq hvmapOk hscrGe hswLeScr hswCap
    haW haStp haAuxB haLp haLpL
    (by change (aLpL.val >>> (3 : Nat)) = _; rw [haLpL])
    haLcO haLcL haVm
    haNh haNv haAs rfl haScr haSw hfm01 hfm0 hfm1 hUncarve
    (sep_cast hmInit (by dsimp only [SubWorkMemScr]; ac_rfl)) hQ

public section

theorem cpc_check_sub_lfk_wp (Γ : Env)
    (hAgree : AgreesSharedSubs Γ)
    (hCertAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hVmap : Γ.Has "cpc_validate_vmap" cpcValidateVmapSpec)
    (hJust : Γ.Has "cpc_justify_lfk_hyp" cpcJustifyLfkHypSpec)
    (hOrdE : Γ.Has "cpc_check_ord_edges" cpcCheckOrdEdgesSpec) :
    ∀ xs m Q X, cpcCheckSubLfkSpec xs m Q X →
      Func.wp Γ cpc_check_sub_lfk_body xs m Q X := by
  have hLfk := has_lfk_check_bytes hAgree
  have hOrdB := has_order_check_unsat_bytes hAgree
  rintro ⟨workPtr, stepPtr, modeFlags, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  let d : DagView := ⟨p, c⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let auxOff := c.header.layout.auxOff
  let auxBytes := c.header.auxBytes.toNat
  let scrLen := workLen.toNat - wl.scratchOff
  let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  let MemInv : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl scrLen ws ⋆ F
  have herr0 : ∀ m', MemInv m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun hc => absurd hc (by decide))
  have herr0M : Q (0#64, ()) m := herr0 m hm
  have hactCopy := hact
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, _, _, _, _, hstepLt, hsAt,
    hposEnc, _, _, _⟩
  have hinv := rawDagCtx_inv hctx; have hdag := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨hcf, hcertFit, _, _, htotNLt⟩
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    rw [← hinv.2.2.1, ← hinv.2.2.2.1] at htotNLt; exact Nat.lt_trans htotNLt (by decide)
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  have hscrOffLe : wl.scratchOff ≤ workLen.toNat :=
    Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have hscrBaseNat : scrBase.toNat = workPtr.toNat + wl.scratchOff := by
    dsimp only [scrBase]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hscrFit : scrBase.toNat + scrLen < 2 ^ 64 := by
    dsimp only [scrLen]; rw [hscrBaseNat, Nat.add_assoc, Nat.add_sub_of_le hscrOffLe]
    exact hworkFit
  have hcb := certLayout_bounds hcf; dsimp only at hcb; rw [← hinv.2.2.2.1] at hcb
  have hauxFit : auxOff + auxBytes ≤ cert.length := by dsimp only [auxOff, auxBytes]; omega
  have haux32 : auxBytes < 2 ^ 32 := c.header.auxBytes.toBitVec.isLt
  have hstepLtA : stepIdx < c.steps.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hstepLt
  have hsEq : c.steps[stepIdx]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    simpa [hsEq, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEncCons with
    ⟨_, _, hsPremSz, hsArgSz, hstep4, hstepBnd, hnextLe, hhdrMatch, _, hargAt, _⟩
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with
    ⟨_, _, _, _, hnPremW, hnArgW⟩
  have hflagsNat : s.header.flags.toNat = (sh.opc_flags >>> 16).toNat := by
    rw [← hhdrMatch]; dsimp only [CpcStepHdr.toWire, StepHeader.ofRaw]
    change (sh.opc_flags >>> 16).toNat % 2 ^ 16 = (sh.opc_flags >>> 16).toNat
    have := sh.opc_flags.isLt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at *
    exact Nat.mod_eq_of_lt (by omega)
  let ch := certHdrAt cert
  have hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl scrLen ws ⋆ F)) m := sep_cast hm (by ac_rfl)
  have hmSt0 := sub_work_st_mem hm
  have hmCh := bytes_focus_certHdr hcf.1 (by omega) hmCert0
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos) (by omega) (by omega) hmCert0
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstWorkLen : ws.state.work_len = workLen := by rw [hstEq]; rfl
  have hstScrOff : ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff := by rw [hstEq]; rfl
  have hauxBytesBvN : (BitVec.setWidth 64 ch.aux_bytes).toNat = auxBytes := by
    have : ch.toWire.auxBytes.toNat = ch.aux_bytes.toNat := rfl
    rw [bv32_setWidth64_toNat, ← this, ← hinv.2.2.2.1]
  unfold Func.wp cpc_check_sub_lfk_body
  c0_hstraight
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  rw [hstCert]
  sapply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCertAuxOff
  refine ⟨cert, _, hcf, hcertFit, hmCert0, ?_⟩; rw [← hinv.2.2.2.1]; c0_hstraight
  refine wp_load_hdr64_u32 44 hmCh (congrArg (_ + ·) rfl) ch.toBytes_length (by decide)
    ch.slice_aux_bytes ?_
  c0_hstraight
  refine wp_load_bytes_zero rfl (by decide) hmSh hstepPtr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0_hstraight
  refine wp_load_bytes_zero rfl (by decide) hmSh hstepPtr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0_hstraight
  refine wp_load_bytes_off 8 rfl (by decide) hmSh (congrArg (· + 8#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  c0_hstraight
  refine wp_load_bytes_off 12 rfl (by decide) hmSh (congrArg (· + 12#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_arg ?_
  guard_ret0 herr0M _hopcB; guard_ret0 herr0M hflLe1B; guard_ret0 herr0M hna4B
  have hflagsLe1 : s.header.flags.toNat ≤ 1 := by
    rw [hflagsNat]; exact le_of_bv_ult_false hflLe1B
  have hsArgs4 : s.args.size = 4 := by
    have h1 : sh.n_arg = 4#32 := eq_of_bne_false hna4B
    rw [hsArgSz, hnArgW, UInt32.toNat_ofBitVec, h1]; rfl
  have hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat := by rw [hnPremW]; rfl
  refine wp_join_grp_mem
    (fun _ => s.header.flags = 1 → modeAllowSubExt modeFlags = true)
    (fun _ hSubExtOk => ?_)
    (fun _ hJext => by
      c0_hstraight; refine wp_jnz_split' (fun hfl1B => ?_) (fun hflNe1B => ?_)
      · guard_ret0 herr0M hmodeExtB; c0_hfast_nogrp_nobound
        exact hJext () fun _ => bne_iff_ne.mpr (of_decide_eq_false hmodeExtB)
      · c0_hfast_nogrp_nobound; refine hJext () fun hf1 => ?_
        have hne : (sh.opc_flags >>> 16) ≠ 1#32 := of_decide_eq_false hflNe1B
        apply absurd _ hne
        have h2 : (sh.opc_flags >>> 16).toNat = 1 := by
          rw [← hflagsNat, hf1]; rfl
        exact BitVec.eq_of_toNat_eq h2)
  c0_hstraight
  have haidxN : ((4 : Val i64) + BitVec.setWidth 64 sh.n_prem).toNat =
      4 + s.header.nPrem.toNat := by
    have := sh.n_prem.isLt
    change (4#64 + BitVec.setWidth 64 sh.n_prem).toNat = _
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
      bv32_setWidth64_toNat, hnPremEq, Nat.mod_eq_of_lt (by omega)]
  have haidxK : ∀ (k : Nat) (hk : k < 4),
      (((4 : Val i64) + BitVec.setWidth 64 sh.n_prem) + BitVec.ofNat 64 k).toNat =
        4 + s.header.nPrem.toNat + k := by
    intro k hk; rw [BitVec.toNat_add, haidxN, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hstepSub : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    rw [hstepPtr]; congr 1; congr 1; omega
  srefine wp_call_rd_u32_off hRd32 hstepSub haidxN hcertFit (by omega) hmCert0 ?_
  srefine wp_call_rd_u32_off hRd32 hstepSub (haidxK 1 (by decide)) hcertFit (by omega) hmCert0 ?_
  srefine wp_call_rd_u32_off hRd32 hstepSub (haidxK 2 (by decide)) hcertFit (by omega) hmCert0 ?_
  srefine wp_call_rd_u32_off hRd32 hstepSub (haidxK 3 (by decide)) hcertFit (by omega) hmCert0 ?_
  c0_hstraight
  generalize hlpODef :
    BitVec.setWidth 64 (BitVec.ofNat 32
      (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat)))) = lpOffBv
  generalize hlpLDef :
    BitVec.setWidth 64 (BitVec.ofNat 32
      (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 1)))) = lpLenBv
  generalize hlcODef :
    BitVec.setWidth 64 (BitVec.ofNat 32
      (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 2)))) = lcOffBv
  generalize hlcLDef :
    BitVec.setWidth 64 (BitVec.ofNat 32
      (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 3)))) = lcLenBv
  have harg0Eq : lpOffBv.toNat = (s.args[0]'(by omega)).toNat := by
    rw [← hlpODef, hargAt 0 (by omega), bv32_setWidth64_toNat, BitVec.toNat_ofNat,
      UInt32.toNat_ofNat', show stepOff / 4 + pos + (4 + s.header.nPrem.toNat) =
        stepOff / 4 + pos + 4 + s.header.nPrem.toNat + 0 by omega]
  have harg1Eq : lpLenBv.toNat = (s.args[1]'(by omega)).toNat := by
    rw [← hlpLDef, hargAt 1 (by omega), bv32_setWidth64_toNat, BitVec.toNat_ofNat,
      UInt32.toNat_ofNat', show stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 1) =
        stepOff / 4 + pos + 4 + s.header.nPrem.toNat + 1 by omega]
  have harg2Eq : lcOffBv.toNat = (s.args[2]'(by omega)).toNat := by
    rw [← hlcODef, hargAt 2 (by omega), bv32_setWidth64_toNat, BitVec.toNat_ofNat,
      UInt32.toNat_ofNat', show stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 2) =
        stepOff / 4 + pos + 4 + s.header.nPrem.toNat + 2 by omega]
  have harg3Eq : lcLenBv.toNat = (s.args[3]'(by omega)).toNat := by
    rw [← hlcLDef, hargAt 3 (by omega), bv32_setWidth64_toNat, BitVec.toNat_ofNat,
      UInt32.toNat_ofNat', show stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 3) =
        stepOff / 4 + pos + 4 + s.header.nPrem.toNat + 3 by omega]
  clear hlpODef hlpLDef hlcODef hlcLDef
  guard_ret0 herr0M _hlpO8; guard_ret0 herr0M hlpOLeB; guard_ret0 herr0M hlpLLeB
  guard_ret0 herr0M hlpL8B; guard_ret0 herr0M hlpGe16B
  have hlpOLe : lpOffBv.toNat ≤ auxBytes := by
    have h1 := le_of_bv_ult_false hlpOLeB; rwa [hauxBytesBvN] at h1
  have hlpLLe : lpLenBv.toNat ≤ auxBytes - lpOffBv.toNat := by
    have h1 := bv64_sub_le_of_ult_false (by rw [hauxBytesBvN]; exact hlpOLe) hlpLLeB
    rwa [hauxBytesBvN] at h1
  have hlpMod8 : lpLenBv.toNat % 8 = 0 := bv64_mod8_zero_of_and7 (eq_of_bne_false hlpL8B)
  have hlpGe16 : 16 ≤ lpLenBv.toNat := le_of_bv_ult_false hlpGe16B
  have hlpPtrEq : certPtr + BitVec.ofNat 64 c.header.layout.auxOff + lpOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + lpOffBv.toNat) := by
    conv => lhs; rw [bv64_eq_ofNat_toNat lpOffBv]
    exact ptr_add_ofNat_assoc certPtr auxOff lpOffBv.toNat
  c0_hstraight
  refine wp_load_state_u64 72 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  c0_hstraight
  refine wp_load_state_u64 40 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_work_len ?_
  c0_hstraight
  refine wp_load_state_u64 72 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  c0_hstraight; rw [hstScrOff, hstWorkLen]
  have hrawSubWlenLe :
      (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : Nat)) <<< (3 : Nat)).toNat ≤ scrLen := by
    have hsubN : (workLen - BitVec.ofNat 64 wl.scratchOff).toNat = scrLen := by
      have hwlt : wl.scratchOff < 2 ^ 64 := by omega
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwlt]; exact hscrOffLe)),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwlt]
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hsubN,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  refine wp_join_grp_mem (ts := [i64])
    (fun (swBv, ()) => swBv.toNat ≤ scrLen ∧ swBv.toNat ≤ 0x40000000)
    (fun ⟨swBv, ⟨⟩⟩ ⟨hswLeScr, hswCap⟩ => ?_)
    (fun _ hJsw => by
      refine wp_jnz_split' (fun hgtB => ?_) (fun hleB => ?_)
      · c0_hfast_nogrp_nobound; apply hJsw
        have hgt := lt_of_bv_ult_true hgtB
        change 0x40000000 <
          (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : Nat)) <<< (3 : Nat)).toNat at hgt
        exact ⟨by change 0x40000000 ≤ scrLen; omega, Nat.le_refl _⟩
      · c0_hfast_nogrp_nobound; exact hJsw _ ⟨hrawSubWlenLe, le_of_bv_ult_false hleB⟩)
  c0_hstraight
  refine wp_jnz_split' (fun hfl0B => ?_) (fun hflNe0B => ?_)
  · have hflags0 : s.header.flags = 0 := by
      have h1 : (sh.opc_flags >>> 16).toNat = 0 :=
        congrArg BitVec.toNat (of_decide_eq_true hfl0B)
      apply UInt16.toNat_inj.mp; rw [hflagsNat]; exact h1
    guard_ret0 herr0M _hlcO8; guard_ret0 herr0M hlcOLeB; guard_ret0 herr0M hlcLLeB
    guard_ret0 herr0M _hlcL8; guard_ret0 herr0M _hlcGe16
    have hlcOLe : lcOffBv.toNat ≤ auxBytes := by
      have h1 := le_of_bv_ult_false hlcOLeB; rwa [hauxBytesBvN] at h1
    have hlcLLe : lcLenBv.toNat ≤ auxBytes - lcOffBv.toNat := by
      have h1 := bv64_sub_le_of_ult_false (by rw [hauxBytesBvN]; exact hlcOLe) hlcLLeB
      rwa [hauxBytesBvN] at h1
    have hlpAddN : (lpOffBv + lpLenBv).toNat = lpOffBv.toNat + lpLenBv.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hlcAddN : (lcOffBv + lcLenBv).toNat = lcOffBv.toNat + lcLenBv.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    refine wp_join_grp_mem
      (fun _ => lpOffBv.toNat + lpLenBv.toNat ≤ lcOffBv.toNat ∨
        lcOffBv.toNat + lcLenBv.toNat ≤ lpOffBv.toNat)
      (fun _ hdisj => ?_)
      (fun _ hJDisj => by
        c0_hstraight; refine wp_jnz_split' (fun h1B => ?_) (fun _ => ?_)
        · c0_hfast_nogrp_nobound; apply hJDisj; left
          have h1 : (lpOffBv + lpLenBv).ule lcOffBv = true := h1B
          simp only [BitVec.ule, decide_eq_true_eq, hlpAddN] at h1; exact h1
        · c0_hstraight
          refine wp_jnz_split' (fun h2B => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0M)
          c0_hfast_nogrp_nobound; apply hJDisj; right
          have h2 : (lcOffBv + lcLenBv).ule lpOffBv = true := h2B
          simp only [BitVec.ule, decide_eq_true_eq, hlcAddN] at h2; exact h2)
    have hlcPtrEq : certPtr + BitVec.ofNat 64 c.header.layout.auxOff + lcOffBv =
        certPtr + BitVec.ofNat 64 (auxOff + lcOffBv.toNat) := by
      conv => lhs; rw [bv64_eq_ofNat_toNat lcOffBv]
      exact ptr_add_ofNat_assoc certPtr auxOff lcOffBv.toNat
    srefine wp_call_aux_rd64_off hAux64 hlpPtrEq (offN := 0) rfl hcertFit (by omega) hmCert0 ?_
    srefine wp_call_aux_rd64_off hAux64 hlpPtrEq (offN := 8) rfl hcertFit (by omega) hmCert0 ?_
    rw [Nat.add_zero]
    generalize hh0Def : auxRd64 cert (auxOff + lpOffBv.toNat) = h0Bv
    generalize hh1Def : auxRd64 cert (auxOff + lpOffBv.toNat + 8) = h1Bv
    guard_ret0 herr0M _hmagicB; guard_ret0 herr0M hnvNzB
    guard_ret0 herr0M hnvMaxB; guard_ret0 herr0M hnhNzB
    rcases gen_bv64_of_ult_false hnvMaxB with ⟨nVarsBv, hnvDef, hnvMax⟩
    change nVarsBv.toNat ≤ 0x04000000 at hnvMax; rw [hnvDef] at hnvNzB ⊢
    generalize hnhDef : h1Bv &&& 0xFFFFFFFF#64 = nHypsBv at hnhNzB ⊢
    have hnvPos : 1 ≤ nVarsBv.toNat := by
      have hne : nVarsBv ≠ 0#64 := of_decide_eq_false hnvNzB
      have : nVarsBv.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz); omega
    have hnhPos : 1 ≤ nHypsBv.toNat := by
      have hne : nHypsBv ≠ 0#64 := of_decide_eq_false hnhNzB
      have : nHypsBv.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz); omega
    have hnh32 : nHypsBv.toNat < 2 ^ 32 := by
      rw [← hnhDef, BitVec.toNat_and,
        show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    c0_hstraight
    refine wp_join_grp_mem (ts := [i64])
      (fun (endAb, ()) => endAb.toNat ≤ auxBytes)
      (fun ⟨endAb, ⟨⟩⟩ hendLe => ?_)
      (fun _ hJEnd => by
        refine wp_jnz_split' (fun _ => ?_) (fun _ => ?_)
        · c0_hfast_nogrp_nobound; apply hJEnd; dsimp only; rw [hlpAddN]; omega
        · c0_hfast_nogrp_nobound; apply hJEnd; dsimp only; rw [hlcAddN]; omega)
    c0_hstraight
    have hvmapAlign : ((endAb + (7 : BitVec 64)) &&& ~~~(7 : BitVec 64)) =
        BitVec.ofNat 64 (Wire.align8 endAb.toNat) := by
      have hnot7 : (~~~(7 : BitVec 64)) = 0xFFFFFFFFFFFFFFF8#64 := by decide
      change (endAb + 7#64) &&& ~~~(7 : BitVec 64) = _; rw [hnot7, bv64_align8_eq (by omega)]
    generalize ((endAb + (7 : BitVec 64)) &&& ~~~(7 : BitVec 64)) = vmapOffBv at hvmapAlign ⊢
    have hvmapOffN : vmapOffBv.toNat = Wire.align8 endAb.toNat := by
      rw [hvmapAlign, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Wire.align8; omega)]
    guard_ret0 herr0M hvmapOLeB; guard_ret0 herr0M hvmapLLeB
    have hvmapOLe : vmapOffBv.toNat ≤ auxBytes := by
      have h1 := le_of_bv_ult_false hvmapOLeB; rwa [hauxBytesBvN] at h1
    have hvmapLLe : 4 * (1 + nVarsBv.toNat) ≤ auxBytes - vmapOffBv.toNat := by
      have h1 := bv64_sub_le_of_ult_false (by rw [hauxBytesBvN]; exact hvmapOLe) hvmapLLeB
      have hsh : ((nVarsBv + 1#64) <<< (2 : Nat)).toNat = 4 * (1 + nVarsBv.toNat) := by
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq,
          show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
      change ((nVarsBv + 1#64) <<< (2 : Nat)).toNat ≤ _ at h1; rw [hsh, hauxBytesBvN] at h1
      exact h1
    have hvmapPtrEq : certPtr + BitVec.ofNat 64 c.header.layout.auxOff + vmapOffBv =
        certPtr + BitVec.ofNat 64 (auxOff + vmapOffBv.toNat) := by
      conv => lhs; rw [bv64_eq_ofNat_toNat vmapOffBv]
      exact ptr_add_ofNat_assoc certPtr auxOff vmapOffBv.toNat
    srefine wp_call_aux_rd32_off hAux32 hvmapPtrEq (offN := 0) rfl hcertFit (by omega) hmCert0 ?_
    generalize auxRd32 cert (auxOff + vmapOffBv.toNat + 0) = asBv
    guard_ret0 herr0M hasLe1B
    have hasLe1 : asBv.toNat ≤ 1 := le_of_bv_ult_false hasLe1B
    refine wp_join_grp_mem
      (fun _ => asBv.toNat = 1 → modeAllowReal modeFlags = true)
      (fun _ hasRealOk => ?_)
      (fun _ hJreal => by
        c0_hstraight; refine wp_jnz_split' (fun has1B => ?_) (fun hasNe1B => ?_)
        · guard_ret0 herr0M hmodeRealB; c0_hfast_nogrp_nobound
          exact hJreal () fun _ => bne_iff_ne.mpr (of_decide_eq_false hmodeRealB)
        · c0_hfast_nogrp_nobound
          exact hJreal () fun h1 => absurd (BitVec.eq_of_toNat_eq h1) (of_decide_eq_false hasNe1B))
    srefine wp_sub_vmap_call hVmap hctx hstEq rfl rfl hvmapPtrEq hnvPos
      (Nat.le_trans hnvMax (by decide)) hasLe1
      (by dsimp only [Arg.val, auxOff, auxBytes] at *; omega) hm fun rVm hrVm01 hrVmOk => ?_
    guard_ret0 herr0M hrVmNe0
    have hvmapOk := hrVmOk (hrVm01.resolve_left (of_decide_eq_false hrVmNe0))
    dsimp only [Arg.val] at hvmapOk
    guard_ret0 herr0M hswMinB
    have hscrGe : 8 * nVarsBv.toNat + 64 ≤ scrLen := by
      have h1 := le_of_bv_ult_false hswMinB
      have hsh : ((nVarsBv <<< (3 : Nat)) + 64#64).toNat = 8 * nVarsBv.toNat + 64 := by
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          show (64#64 : BitVec 64).toNat = 64 from rfl]; omega
      change ((nVarsBv <<< (3 : Nat)) + 64#64).toNat ≤ _ at h1; rw [hsh] at h1; omega
    c0_hstraight
    have hnvHdrEq : (auxRd64 cert (auxOff + lpOffBv.toNat) >>> 32).toNat = nVarsBv.toNat :=
      congrArg BitVec.toNat (by rw [hh0Def, ← hnvDef])
    rw [hvmapPtrEq]
    refine wp_sub_lfk_flag0_run hAux32 hAux64 hJust hLfk hstepPtr hactCopy hcertFit hworkFit
      hscrOffLe hscrBaseNat hscrFit hsArgs4 hflags0 harg0Eq harg1Eq
      (by dsimp only [auxOff, auxBytes] at *; omega)
      (by dsimp only [auxOff, auxBytes] at *; omega)
      (by dsimp only [auxOff, auxBytes] at *; omega)
      hdisj hlpGe16 (by omega) (by omega) hnvPos hnvMax hnhPos hnh32 hasLe1 hasRealOk hnvHdrEq
      (by rw [hh1Def, hnhDef]) hvmapOk hscrGe hswLeScr hswCap
      rfl rfl rfl (by dsimp only [Arg.val]; exact hlpPtrEq) rfl rfl rfl
      rfl rfl rfl rfl rfl rfl hm hQ
  · have hflags1 : s.header.flags = 1 := by
      have hne0 : s.header.flags.toNat ≠ 0 := by
        intro hz
        apply (of_decide_eq_false hflNe0B)
        rw [hflagsNat] at hz
        exact BitVec.eq_of_toNat_eq hz
      apply UInt16.toNat_inj.mp; change s.header.flags.toNat = 1; omega
    guard_ret0 herr0M hlc0B
    have hlc0 : (s.args[3]'(by omega)) = 0 := by
      have h1 : lcLenBv.toNat = 0 := congrArg BitVec.toNat (eq_of_bne_false hlc0B)
      apply UInt32.toNat_inj.mp; change (s.args[3]'(by omega)).toNat = 0; omega
    srefine wp_call_aux_rd64_off hAux64 hlpPtrEq (offN := 0) rfl hcertFit (by omega) hmCert0 ?_
    srefine wp_call_aux_rd64_off hAux64 hlpPtrEq (offN := 8) rfl hcertFit (by omega) hmCert0 ?_
    rw [Nat.add_zero]
    generalize hoh0Def : auxRd64 cert (auxOff + lpOffBv.toNat) = oh0Bv
    generalize hneDef : auxRd64 cert (auxOff + lpOffBv.toNat + 8) = nEdgesBv
    guard_ret0 herr0M _hordMagicB; guard_ret0 herr0M hnvNzB
    guard_ret0 herr0M hnvMaxB; guard_ret0 herr0M hneMaxB; guard_ret0 herr0M hlpLenEqB
    rcases gen_bv64_of_ult_false hnvMaxB with ⟨nVarsBv, hnvDef, hnvMax⟩
    change nVarsBv.toNat ≤ 0x04000000 at hnvMax; rw [hnvDef] at hnvNzB ⊢
    have hneMax : nEdgesBv.toNat ≤ 0x04000000 := le_of_bv_ult_false hneMaxB
    have hnvPos : 1 ≤ nVarsBv.toNat := by
      have hne : nVarsBv ≠ 0#64 := of_decide_eq_false hnvNzB
      have : nVarsBv.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz); omega
    have hlpLenEq : lpLenBv.toNat = 8 * (2 + 2 * nEdgesBv.toNat) := by
      have h1 := congrArg BitVec.toNat (eq_of_bne_false hlpLenEqB)
      change lpLenBv.toNat = ((2#64 + (nEdgesBv <<< (1 : Nat))) <<< (3 : Nat)).toNat at h1
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_shiftLeft,
        Nat.shiftLeft_eq, Nat.shiftLeft_eq, show (2#64 : BitVec 64).toNat = 2 from rfl] at h1
      omega
    c0_hstraight
    have hlpAddN : (lpOffBv + lpLenBv).toNat = lpOffBv.toNat + lpLenBv.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hvmapAlign : (((lpOffBv + lpLenBv) + (7 : BitVec 64)) &&& ~~~(7 : BitVec 64)) =
        BitVec.ofNat 64 (Wire.align8 (lpOffBv + lpLenBv).toNat) := by
      have hnot7 : (~~~(7 : BitVec 64)) = 0xFFFFFFFFFFFFFFF8#64 := by decide
      change ((lpOffBv + lpLenBv) + 7#64) &&& ~~~(7 : BitVec 64) = _
      rw [hnot7, bv64_align8_eq (by omega)]
    generalize (((lpOffBv + lpLenBv) + (7 : BitVec 64)) &&& ~~~(7 : BitVec 64)) = vmapOffBv
      at hvmapAlign ⊢
    guard_ret0 herr0M hvmapOLeB; guard_ret0 herr0M hvmapLLeB
    have hvmapOLe : vmapOffBv.toNat ≤ auxBytes := by
      have h1 := le_of_bv_ult_false hvmapOLeB; rwa [hauxBytesBvN] at h1
    have hvmapLLe : 4 * (nVarsBv.toNat + 2) ≤ auxBytes - vmapOffBv.toNat := by
      have h1 := bv64_sub_le_of_ult_false (by rw [hauxBytesBvN]; exact hvmapOLe) hvmapLLeB
      have hsh : ((nVarsBv + 2#64) <<< (2 : Nat)).toNat = 4 * (nVarsBv.toNat + 2) := by
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq,
          show (2#64 : BitVec 64).toNat = 2 from rfl]; omega
      change ((nVarsBv + 2#64) <<< (2 : Nat)).toNat ≤ _ at h1; rw [hsh, hauxBytesBvN] at h1
      exact h1
    have hvmapPtrEq : certPtr + BitVec.ofNat 64 c.header.layout.auxOff + vmapOffBv =
        certPtr + BitVec.ofNat 64 (auxOff + vmapOffBv.toNat) := by
      conv => lhs; rw [bv64_eq_ofNat_toNat vmapOffBv]
      exact ptr_add_ofNat_assoc certPtr auxOff vmapOffBv.toNat
    srefine wp_call_aux_rd32_off hAux32 hvmapPtrEq (offN := 0) rfl hcertFit (by omega) hmCert0 ?_
    generalize auxRd32 cert (auxOff + vmapOffBv.toNat + 0) = asBv
    guard_ret0 herr0M hasLe1B
    have hasLe1 : asBv.toNat ≤ 1 := le_of_bv_ult_false hasLe1B
    refine wp_join_grp_mem
      (fun _ => asBv.toNat = 1 → modeAllowReal modeFlags = true)
      (fun _ hasRealOk => ?_)
      (fun _ hJreal => by
        c0_hstraight; refine wp_jnz_split' (fun has1B => ?_) (fun hasNe1B => ?_)
        · guard_ret0 herr0M hmodeRealB; c0_hfast_nogrp_nobound
          exact hJreal () fun _ => bne_iff_ne.mpr (of_decide_eq_false hmodeRealB)
        · c0_hfast_nogrp_nobound
          exact hJreal () fun h1 => absurd (BitVec.eq_of_toNat_eq h1) (of_decide_eq_false hasNe1B))
    have hnv1N : (nVarsBv + (1 : Val i64)).toNat = nVarsBv.toNat + 1 := by
      change (nVarsBv + 1#64).toNat = _
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    srefine wp_sub_vmap_call hVmap hctx hstEq rfl rfl hvmapPtrEq
      (by dsimp only [Arg.val]; rw [hnv1N]; omega)
      (by dsimp only [Arg.val]; rw [hnv1N]; omega)
      hasLe1 (by dsimp only [Arg.val]; rw [hnv1N]; dsimp only [auxOff, auxBytes] at *; omega)
      hm fun rVm hrVm01 hrVmOk => ?_
    guard_ret0 herr0M hrVmNe0
    have hvmapOk : ∀ vt ∈ auxVmapTids (cert.drop (auxOff + vmapOffBv.toNat)) 1 nVarsBv.toNat,
        vt.toNat < d.nNodes ∧
        (if asBv.toNat = 0 then d.nodeSortExt vt.toNat = .int
         else d.nodeSortExt vt.toNat = .int ∨ d.nodeSortExt vt.toNat = .real) := by
      have h1 := hrVmOk (hrVm01.resolve_left (of_decide_eq_false hrVmNe0))
      dsimp only [Arg.val] at h1; rw [hnv1N, Nat.add_sub_cancel] at h1; exact h1
    guard_ret0 herr0M hswMinB
    have hscrGeOrd : 8 * (nVarsBv.toNat + 1) + 128 ≤ scrLen := by
      have h1 := le_of_bv_ult_false hswMinB
      have hsh : (((nVarsBv + (1 : Val i64)) <<< (3 : Nat)) + 128#64).toNat =
          8 * (nVarsBv.toNat + 1) + 128 := by
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, hnv1N, Nat.shiftLeft_eq,
          show (128#64 : BitVec 64).toNat = 128 from rfl]; omega
      change (((nVarsBv + (1 : Val i64)) <<< (3 : Nat)) + 128#64).toNat ≤ _ at h1
      rw [hsh] at h1; exact Nat.le_trans h1 hswLeScr
    rcases bv64_pack32_lo_hi (a := nVarsBv) (b := asBv)
      (Nat.lt_of_le_of_lt hnvMax (by decide)) hasLe1 with ⟨hnvsLo, hnvsHi⟩
    c0_hstraight
    refine wp_sub_ord_edges_and_bytes hOrdE hOrdB hstepPtr hactCopy hcertFit hscrFit
      hsArgs4 hflags1 hlc0 (hSubExtOk hflags1) hasLe1 hasRealOk hvmapOk
      hnvPos hnvMax hneMax hoh0Def (by rw [← hnvDef]) hneDef rfl hlpLenEq
      (by dsimp only [auxOff, auxBytes] at *; omega)
      (by dsimp only [auxOff, auxBytes] at *; omega)
      hscrGeOrd hswLeScr (by omega)
      rfl rfl (by dsimp only [Arg.val]; exact hlpPtrEq)
      (by dsimp only [Arg.val]; exact hvmapPtrEq) rfl rfl rfl
      (by dsimp only [Arg.val]; exact hnvsLo)
      (by dsimp only [Arg.val]; exact hnvsHi) hm hQ


#assert_std3 cpc_check_sub_lfk_wp

end -- public section

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
