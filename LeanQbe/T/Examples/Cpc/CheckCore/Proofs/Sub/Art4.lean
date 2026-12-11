/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Art3
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagBridges
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges1
import LeanQbe.T.Logic.Bytes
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
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Shared `StepOp.subArt` (`0x0088`) WP Proofs Part 4 (`Cpc.CheckCore.Proofs.Sub.Art4`)

FrameCalc WP soundness proofs (`set_option framecalc.check true`, `<= std3`, `0` sorry,
`0` `maxHeartbeats` overrides) for C0 functions `23..28` in `Cpc.CheckCore.Src.SubArt`:
- `cpc_bvp_check_sdiv_branch` (`23`)
- `cpc_bvp_check_smod_branch` (`24`)
- `cpc_bvp_check_signed_div_conj` (`25`)
- `cpc_bvp_extract_def_z` (`26`)
- `cpc_bvp_check_def_conj` (`27`)
- `cpc_bvp_justify_conj` (`28`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std Std.Sat Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.SubArt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

local macro "c0s" : tactic => `(tactic| (try c0_hstraight))
local macro "c0fg" : tactic => `(tactic| c0_hfast_nogrp_nobound)
local macro "c0call " h:ident : tactic =>
  `(tactic| ((try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $h))
local macro "jzr " e:term:max "," h:ident : tactic =>
  `(tactic| ((try c0_hstraight); refine wp_jnz_split' (fun _ => by c0fg; exact $e) fun $h => ?_))

/-! ## 1. Signed Division, Tail Slicing, & Premise Helpers (`<= std3`) -/

public theorem cpcWorkAt_art_eq (workPtr : BitVec 64) (wl : WorkLayout) (remScr : Nat)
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

public theorem cpcWork_state_sep_art {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {rem : Nat}
    {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl rem ws ⋆ F) m) :
    ∃ R : Mem 64 → Prop, (bytes workPtr ws.state.toBytes ⋆ R) m := by
  rw [cpcWorkAt_art_eq] at hm; exact ⟨_, by framecalc using hm⟩

public theorem cpcWork_fact_sep_art {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {rem : Nat}
    {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl rem ws ⋆ F) m) :
    ∃ R : Mem 64 → Prop,
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ R) m := by
  rw [cpcWorkAt_art_eq] at hm; exact ⟨_, by framecalc using hm⟩

private theorem wp_load_u32_arr_art {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (i32.bytes * i)) (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X (.load i32 a k) m :=
  FC.C0Stepper.wp_load_of Γ Q X i32 a k m (xs[i]'hi)
    (ha ▸ loadVal_array (t := i32) (by decide) hi hm) hk

public theorem art_rawResolvePrems?_mem {stepIdx : Nat} {fw : List (BitVec 32)}
    (hstepLe : stepIdx ≤ fw.length) :
    ∀ {prems : List FactId} {premTerms : List TermId} {pf : FactId},
      rawResolvePrems? stepIdx (decodeRawFacts fw stepIdx) prems = some premTerms → pf ∈ prems →
      ∃ (hpfLt : pf.toNat < fw.length),
        pf.toNat < stepIdx ∧ UInt32.ofBitVec (fw[pf.toNat]'hpfLt) ∈ premTerms
  | [], _, _, _, hmem => nomatch hmem
  | q :: rest, premTerms, pf, hres, hmem => by
    unfold rawResolvePrems? at hres; by_cases hqLt : q.toNat < stepIdx
    · simp only [hqLt, ↓reduceIte] at hres
      have hqF : q.toNat < fw.length := Nat.lt_of_lt_of_le hqLt hstepLe
      rw [decodeRawFacts_getElem? fw stepIdx q.toNat hqLt] at hres
      have hgd : fw.getD q.toNat 0xFFFFFFFF#32 = fw[q.toNat]'hqF := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqF, Option.getD_some]
      rw [hgd] at hres; by_cases hnone : fw[q.toNat]'hqF = 0xFFFFFFFF#32
      · simp [hnone] at hres
      · simp only [hnone, ↓reduceIte] at hres
        cases htail : rawResolvePrems? stepIdx (decodeRawFacts fw stepIdx) rest with
        | none => simp [htail] at hres
        | some tids =>
          simp only [htail, Option.some.injEq] at hres; subst hres
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact ⟨hqF, hqLt, List.mem_cons_self ..⟩
          · rcases art_rawResolvePrems?_mem hstepLe htail hrest with ⟨h1, h2, h3⟩
            exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩
    · simp [hqLt] at hres

public theorem tail_split_vmap_tmap_art {tailPtr : BitVec 64} {tailBytes : List UInt8}
    {nVmap nTmap : Nat} {Rt : Mem 64 → Prop} {m : Mem 64}
    (htLen : tailBytes.length = 16 + 4 * nVmap + 4 * nTmap)
    (ht60 : tailBytes.length < 2 ^ 60)
    (htFit : tailPtr.toNat + tailBytes.length < 2 ^ 64)
    (hmTail : (bytes tailPtr tailBytes ⋆ Rt) m) :
    let vmapPtr := tailPtr + 16#64
    let tmapPtr := vmapPtr + BitVec.ofNat 64 nVmap * 4#64
    let vmapBs := sliceBytes tailBytes 16 (4 * nVmap)
    let tmapBs := sliceBytes tailBytes (16 + 4 * nVmap) (4 * nTmap)
    vmapBs.length = 4 * nVmap ∧
    tmapBs.length = 4 * nTmap ∧
    vmapPtr.toNat + vmapBs.length < 2 ^ 64 ∧
    tmapPtr.toNat + tmapBs.length < 2 ^ 64 ∧
    (∃ Rv : Mem 64 → Prop, (bytes vmapPtr vmapBs ⋆ Rv) m) ∧
    (∃ Rtm : Mem 64 → Prop, (bytes tmapPtr tmapBs ⋆ Rtm) m) := by
  intro vmapPtr tmapPtr vmapBs tmapBs
  have hvLen : vmapBs.length = 4 * nVmap := by
    dsimp only [vmapBs, sliceBytes]; simp [List.length_take, List.length_drop, htLen]; omega
  have htmapLen : tmapBs.length = 4 * nTmap := by
    dsimp only [tmapBs, sliceBytes]; simp [List.length_take, List.length_drop, htLen]
  have hvPtrNat : vmapPtr.toNat = tailPtr.toNat + 16 := by
    dsimp only [vmapPtr]
    rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hmulNv : (BitVec.ofNat 64 nVmap * 4#64).toNat = 4 * nVmap := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have htPtrNat : tmapPtr.toNat = tailPtr.toNat + 16 + 4 * nVmap := by
    dsimp only [tmapPtr]
    rw [BitVec.toNat_add, hvPtrNat, hmulNv, Nat.mod_eq_of_lt (by omega)]
  have hspV := bytes_slice tailPtr tailBytes 16 (4 * nVmap) (by omega) (by omega)
  have hspT := bytes_slice tailPtr tailBytes (16 + 4 * nVmap) (4 * nTmap) (by omega) (by omega)
  have hvPtrEq : tailPtr + BitVec.ofNat 64 16 = vmapPtr := rfl
  have htPtrEq : tailPtr + BitVec.ofNat 64 (16 + 4 * nVmap) = tmapPtr := by
    apply BitVec.eq_of_toNat_eq
    rw [htPtrNat, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨hvLen, htmapLen, by omega, by omega, ?_, ?_⟩
  · have hm1 := hmTail; rw [hspV, hvPtrEq] at hm1
    exact ⟨_, by dsimp only [vmapBs, sliceBytes]; framecalc using hm1⟩
  · have hm2 := hmTail; rw [hspT, htPtrEq] at hm2
    exact ⟨_, by dsimp only [tmapBs, sliceBytes]; framecalc using hm2⟩

public theorem bv_shl2_or_props {wBv b : Val i64} {bn : Nat}
    (hw60 : wBv.toNat < 2 ^ 60) (hb : b.toNat = bn) (hbn : bn < 4) :
    let packed : Val i64 := (wBv <<< (OfNat.ofNat 2 : Nat)) ||| b
    (packed >>> 2).toNat = wBv.toNat ∧
    (packed &&& 3#64).toNat = bn := by
  intro packed
  have hsh : (wBv <<< (OfNat.ofNat 2 : Nat)).toNat = 4 * wBv.toNat := by
    change (wBv <<< (2 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hand : ((wBv <<< (OfNat.ofNat 2 : Nat)) &&& b) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
      hi, decide_true, Bool.true_and]
    change (!decide (i < 2) && wBv.getLsbD (i - 2) && b.getLsbD i) = false
    by_cases hi2 : i < 2
    · simp [hi2]
    · have hb0 : b.getLsbD i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ i)))
      simp [hb0]
  have hpNat : packed.toNat = 4 * wBv.toNat + bn := by
    dsimp only [packed]
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, hsh, hb,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_ushiftRight, hpNat, Nat.shiftRight_eq_div_pow]; omega
  · rw [BitVec.toNat_and, hpNat, show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; omega

private theorem bv_neg_allOnes_eq_one {w : Nat} (hw : 0 < w) :
    -(BitVec.allOnes w) = BitVec.ofNat w 1 := by
  have h1 : BitVec.allOnes w = -(BitVec.ofNat w 1) := by
    apply BitVec.eq_of_toNat_eq
    have h2 : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.ne_of_gt hw)
    rw [BitVec.toNat_allOnes, BitVec.toNat_neg, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega)]
  rw [h1, BitVec.neg_neg]

private theorem bvpDagMatches_bnot_true {d : DagView}
    {bval : (w : Nat) → Nat → BitVec w} {holds : Nat → Prop}
    {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bc cj : Nat} {assign : BVExpr.Assignment}
    (hm : BvpDagNodeMatches d bval holds assign nodes tid bc)
    (hL : cj < u32At progBytes 3) (hO : bvpNodeField progBytes cj 0 = opBNot)
    (hW : bvpNodeField progBytes cj 1 = 1) (hA : bvpNodeField progBytes cj 2 = bc)
    (hfalse : ¬ holds tid) :
    BvpEvalBool nodes assign cj True := by
  obtain ⟨nd, _, hdec, _, _⟩ := hp.nodes_step cj hL
  change decodeNode vars cwords nodes (bvpNodeField progBytes cj 0) (bvpNodeField progBytes cj 1)
    (bvpNodeField progBytes cj 2) (bvpNodeField progBytes cj 3) (bvpNodeField progBytes cj 4) =
    some nd at hdec
  rw [hO, hW, hA] at hdec; unfold decodeNode at hdec
  simp only [opBNot, Nat.blt, Nat.beq] at hdec
  cases hg : nodes.get? bc with
  | none => simp [hg] at hdec
  | some pnd =>
    cases pnd with
    | bv _ _ => simp [hg] at hdec
    | bool _ =>
      rcases hm.2 with ⟨_, _, _, hgetBv, _⟩ | ⟨_, hbb⟩
      · rw [hg] at hgetBv; cases hgetBv
      · exact bvpEvalBool_iff_congr (bvpEvalBool_bnot hp hL hO hW hA hbb)
          ⟨fun _ => trivial, fun _ => hfalse⟩

/-! ## 2. WP Proofs for `cpc_bvp_check_sdiv_branch` (`23`) & `cpc_bvp_check_smod_branch` (`24`) -/

public theorem cpc_bvp_check_sdiv_branch_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec)
    (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hC32 : Γ.Has "cpc_bvp_check_u32_const" cpcBvpCheckU32ConstSpec)
    (hCS : Γ.Has "cpc_bvp_check_const_special" cpcBvpCheckConstSpecialSpec)
    (hNeg : Γ.Has "cpc_bvp_check_neg" cpcBvpCheckNegSpec) :
    ∀ xs m Q X, cpcBvpCheckSdivBranchSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_sdiv_branch_body xs m Q X := by
  rintro ⟨progPtr, br, a, b, z, wAndNeg, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hwPos, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let w := (wAndNeg >>> 1).toNat
  unfold Func.wp cpc_bvp_check_sdiv_branch_body
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun cond hcond => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun bt hbt => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun bf hbf => ?_⟩
  c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun z0 hz0 => ?_⟩
  c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun zval hzval => ?_⟩
  c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun qval hqval => ?_⟩
  c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, by decide, hm,
    fun rc0 hrc0 hok0 => ?_⟩
  jzr hret0, hrc0B; obtain ⟨hz0Lt, _, hz0Ev⟩ := hok0 (hrc0.resolve_left (jnz_ne hrc0B))
  c0s; refine wp_jnz_split' (fun hneg0B => ?_) (fun hnegNeB => ?_)
  · have hnegF : ((wAndNeg &&& 1#64) != 0#64) = false := by
      have h := jnz_eq_t hneg0B; change (wAndNeg &&& 1#64) = 0#64 at h
      exact bne_eq_false_iff_eq.mpr h
    c0call hCS; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
      fun rc1 hrc1 hok1 => ?_⟩
    jzr hret0, hrc1B; obtain ⟨hzvLt, _, hzvEv⟩ := hok1 (hrc1.resolve_left (jnz_ne hrc1B))
    c0call hMB; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun rc2 hrc2 hok2 => ?_⟩
    c0fg; refine hQ rc2 hrc2 fun h2 => ?_
    obtain ⟨hqvL, hqvO, hqvW, hqvA, hqvB⟩ := hok2 h2
    rcases hz0 with rfl | ⟨hCL, hCO, hCW, hCA, hCB⟩; · exact absurd hz0Lt bvp_none_lt_absurd
    rcases hzval with rfl | ⟨hTL, hTO, hTW, hTA, hTB⟩; · exact absurd hzvLt bvp_none_lt_absurd
    rcases hqval with rfl | ⟨hFL, hFO, hFW, hFA, hFB⟩; · exact absurd hqvL bvp_none_lt_absurd
    rcases hcond with ⟨rfl, _⟩ | ⟨hIL, hIO, hIW, hIA⟩; · exact absurd hCL bvp_none_lt_absurd
    rcases hbt with ⟨_, hNot⟩ | ⟨_, _, _, hIB⟩; · exact absurd ⟨hIL, hIO, hIW⟩ hNot
    rcases hbf with ⟨_, hNot⟩ | ⟨_, _, _, hIC⟩; · exact absurd ⟨hIL, hIO, hIW⟩ hNot
    refine ⟨hIL, fun assign va vb vz hva hvb hvz => ?_⟩
    have hz0V : BvpEvalBv nodes assign z0.toNat w 0#w := hz0Ev assign
    have hzvV : BvpEvalBv nodes assign zval.toNat w (BitVec.allOnes w) := by
      have h := hzvEv assign; simp only [show (0 : Val i64) = 0#64 from rfl, ↓reduceIte] at h
      exact h
    have hqvV := (bvpEvalBv_bin hp hqvL hqvO hqvW hqvA hqvB hva hvb).2.2.2.2.2.1 rfl
    have hite := bvpEvalBool_ite hp hIL hIO hIW hIA.symm hIB.symm hIC.symm
      ((bvpEvalBool_pred hp hCL hCO hCW hCA hCB.symm hvb hz0V).1 rfl)
      ((bvpEvalBool_pred hp hTL hTO hTW hTA hTB.symm hvz hzvV).1 rfl)
      ((bvpEvalBool_pred hp hFL hFO hFW hFA hFB.symm hvz hqvV).1 rfl)
    refine bvpEvalBool_iff_congr hite ?_
    dsimp only [w]
    simp only [hnegF, Bool.false_eq_true, ↓reduceIte, Core.smtIte]
    by_cases hb0 : vb = 0#(wAndNeg >>> 1).toNat <;> simp [hb0]
  · have hnegT : ((wAndNeg &&& 1#64) != 0#64) = true := by
      have h := jnz_ne hnegNeB; change (wAndNeg &&& 1#64) ≠ 0#64 at h
      exact bne_iff_ne.mpr h
    c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, by decide, hm,
      fun rc1 hrc1 hok1 => ?_⟩
    jzr hret0, hrc1B; obtain ⟨hzvLt, _, hzvEv⟩ := hok1 (hrc1.resolve_left (jnz_ne hrc1B))
    c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun nq _ => ?_⟩
    c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun qraw _ => ?_⟩
    c0call hNeg; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
      fun rc2 hrc2 hok2 => ?_⟩
    jzr hret0, hrc2B; obtain ⟨hqvLt, _, hqvNeg⟩ := hok2 (hrc2.resolve_left (jnz_ne hrc2B))
    c0call hMB; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun rc3 hrc3 hok3 => ?_⟩
    c0fg; refine hQ rc3 hrc3 fun h3 => ?_
    obtain ⟨hqrL, hqrO, hqrW, hqrA, hqrB⟩ := hok3 h3
    rcases hz0 with rfl | ⟨hCL, hCO, hCW, hCA, hCB⟩; · exact absurd hz0Lt bvp_none_lt_absurd
    rcases hzval with rfl | ⟨hTL, hTO, hTW, hTA, hTB⟩; · exact absurd hzvLt bvp_none_lt_absurd
    rcases hqval with rfl | ⟨hFL, hFO, hFW, hFA, hFB⟩; · exact absurd hqvLt bvp_none_lt_absurd
    rcases hcond with ⟨rfl, _⟩ | ⟨hIL, hIO, hIW, hIA⟩; · exact absurd hCL bvp_none_lt_absurd
    rcases hbt with ⟨_, hNot⟩ | ⟨_, _, _, hIB⟩; · exact absurd ⟨hIL, hIO, hIW⟩ hNot
    rcases hbf with ⟨_, hNot⟩ | ⟨_, _, _, hIC⟩; · exact absurd ⟨hIL, hIO, hIW⟩ hNot
    refine ⟨hIL, fun assign va vb vz hva hvb hvz => ?_⟩
    have hz0V : BvpEvalBv nodes assign z0.toNat w 0#w := hz0Ev assign
    have hzvV : BvpEvalBv nodes assign zval.toNat w (BitVec.ofNat w 1) := hzvEv assign
    have hqrV := (bvpEvalBv_bin hp hqrL hqrO hqrW hqrA hqrB hva hvb).2.2.2.2.2.1 rfl
    have hqvV : BvpEvalBv nodes assign qval.toNat w (-(va / vb)) := hqvNeg assign _ hqrV
    have hite := bvpEvalBool_ite hp hIL hIO hIW hIA.symm hIB.symm hIC.symm
      ((bvpEvalBool_pred hp hCL hCO hCW hCA hCB.symm hvb hz0V).1 rfl)
      ((bvpEvalBool_pred hp hTL hTO hTW hTA hTB.symm hvz hzvV).1 rfl)
      ((bvpEvalBool_pred hp hFL hFO hFW hFA hFB.symm hvz hqvV).1 rfl)
    refine bvpEvalBool_iff_congr hite ?_
    dsimp only [w]
    simp only [hnegT, ↓reduceIte, Core.smtIte]
    by_cases hb0 : vb = 0#(wAndNeg >>> 1).toNat <;> simp [hb0]

public theorem cpc_bvp_check_smod_branch_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec)
    (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hC32 : Γ.Has "cpc_bvp_check_u32_const" cpcBvpCheckU32ConstSpec)
    (hNeg : Γ.Has "cpc_bvp_check_neg" cpcBvpCheckNegSpec) :
    ∀ xs m Q X, cpcBvpCheckSmodBranchSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_smod_branch_body xs m Q X := by
  rintro ⟨progPtr, br, u, y, z, wAndSub, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, _hwPos, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let w := (wAndSub >>> 1).toNat
  unfold Func.wp cpc_bvp_check_smod_branch_body
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun cond hcond => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun bt hbt => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun bf hbf => ?_⟩
  c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun z0 hz0 => ?_⟩
  c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, by decide, hm,
    fun rc0 hrc0 hok0 => ?_⟩
  jzr hret0, hrc0B; obtain ⟨hz0Lt, _, hz0Ev⟩ := hok0 (hrc0.resolve_left (jnz_ne hrc0B))
  c0call hMB; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun rc1 hrc1 hok1 => ?_⟩
  jzr hret0, hrc1B; obtain ⟨hTL, hTO, hTW, hTA, hTB⟩ := hok1 (hrc1.resolve_left (jnz_ne hrc1B))
  c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun rhs hrhs => ?_⟩
  c0s; refine wp_jnz_split' (fun hsub0B => ?_) (fun hsubNeB => ?_)
  · have hsubF : ((wAndSub &&& 1#64) != 0#64) = false := by
      have h := jnz_eq_t hsub0B; change (wAndSub &&& 1#64) = 0#64 at h
      exact bne_eq_false_iff_eq.mpr h
    c0call hMB; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun rc2 hrc2 hok2 => ?_⟩
    c0fg; refine hQ rc2 hrc2 fun h2 => ?_
    obtain ⟨hRL, hRO, hRW, hRA, hRB⟩ := hok2 h2
    rcases hz0 with rfl | ⟨hCL, hCO, hCW, hCA, hCB⟩; · exact absurd hz0Lt bvp_none_lt_absurd
    rcases hrhs with rfl | ⟨hFL, hFO, hFW, hFA, hFB⟩; · exact absurd hRL bvp_none_lt_absurd
    rcases hcond with ⟨rfl, _⟩ | ⟨hIL, hIO, hIW, hIA⟩; · exact absurd hCL bvp_none_lt_absurd
    rcases hbt with ⟨_, hNot⟩ | ⟨_, _, _, hIB⟩; · exact absurd ⟨hIL, hIO, hIW⟩ hNot
    rcases hbf with ⟨_, hNot⟩ | ⟨_, _, _, hIC⟩; · exact absurd ⟨hIL, hIO, hIW⟩ hNot
    refine ⟨hIL, fun assign vu vy vz hvu hvy hvz => ?_⟩
    have hz0V : BvpEvalBv nodes assign z0.toNat w 0#w := hz0Ev assign
    have haddV := (bvpEvalBv_bin hp hRL hRO hRW hRA hRB hvu hvy).2.2.2.1 rfl
    have hite := bvpEvalBool_ite hp hIL hIO hIW hIA.symm hIB.symm hIC.symm
      ((bvpEvalBool_pred hp hCL hCO hCW hCA hCB.symm hvu hz0V).1 rfl)
      ((bvpEvalBool_pred hp hTL hTO hTW hTA hTB hvz hvu).1 rfl)
      ((bvpEvalBool_pred hp hFL hFO hFW hFA hFB.symm hvz haddV).1 rfl)
    refine bvpEvalBool_iff_congr hite ?_
    dsimp only [w]
    simp only [hsubF, Bool.false_eq_true, ↓reduceIte, Core.smtIte]
    by_cases hu0 : vu = 0#(wAndSub >>> 1).toNat <;> simp [hu0]
  · have hsubT : ((wAndSub &&& 1#64) != 0#64) = true := by
      have h := jnz_ne hsubNeB; change (wAndSub &&& 1#64) ≠ 0#64 at h
      exact bne_iff_ne.mpr h
    c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun nu hnu => ?_⟩
    c0call hNeg; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
      fun rc2 hrc2 hok2 => ?_⟩
    c0fg; refine hQ rc2 hrc2 fun h2 => ?_
    obtain ⟨hnuLt, _, hnuNeg⟩ := hok2 h2
    rcases hz0 with rfl | ⟨hCL, hCO, hCW, hCA, hCB⟩; · exact absurd hz0Lt bvp_none_lt_absurd
    rcases hnu with rfl | ⟨hRL, hRO, hRW, hRA, hRB⟩; · exact absurd hnuLt bvp_none_lt_absurd
    rcases hrhs with rfl | ⟨hFL, hFO, hFW, hFA, hFB⟩; · exact absurd hRL bvp_none_lt_absurd
    rcases hcond with ⟨rfl, _⟩ | ⟨hIL, hIO, hIW, hIA⟩; · exact absurd hCL bvp_none_lt_absurd
    rcases hbt with ⟨_, hNot⟩ | ⟨_, _, _, hIB⟩; · exact absurd ⟨hIL, hIO, hIW⟩ hNot
    rcases hbf with ⟨_, hNot⟩ | ⟨_, _, _, hIC⟩; · exact absurd ⟨hIL, hIO, hIW⟩ hNot
    refine ⟨hIL, fun assign vu vy vz hvu hvy hvz => ?_⟩
    have hz0V : BvpEvalBv nodes assign z0.toNat w 0#w := hz0Ev assign
    have hnuV : BvpEvalBv nodes assign nu.toNat w (-vu) := hnuNeg assign _ hvu
    have hsubV := (bvpEvalBv_bin hp hRL hRO hRW hRA hRB.symm hvy hnuV).2.2.2.1 rfl
    have hite := bvpEvalBool_ite hp hIL hIO hIW hIA.symm hIB.symm hIC.symm
      ((bvpEvalBool_pred hp hCL hCO hCW hCA hCB.symm hvu hz0V).1 rfl)
      ((bvpEvalBool_pred hp hTL hTO hTW hTA hTB hvz hvu).1 rfl)
      ((bvpEvalBool_pred hp hFL hFO hFW hFA hFB.symm hvz hsubV).1 rfl)
    refine bvpEvalBool_iff_congr hite ?_
    dsimp only [w]
    simp only [hsubT, ↓reduceIte, Core.smtIte, BitVec.sub_eq_add_neg]
    by_cases hu0 : vu = 0#(wAndSub >>> 1).toNat <;> simp [hu0]

/-! ## 3. WP Proofs for `cpc_bvp_check_signed_div_conj` (`25`) & `cpc_bvp_extract_def_z` (`26`) -/

public theorem cpc_bvp_check_signed_div_conj_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec)
    (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hNeg : Γ.Has "cpc_bvp_check_neg" cpcBvpCheckNegSpec)
    (hSdiv : Γ.Has "cpc_bvp_check_sdiv_branch" cpcBvpCheckSdivBranchSpec)
    (hSmod : Γ.Has "cpc_bvp_check_smod_branch" cpcBvpCheckSmodBranchSpec) :
    ∀ xs m Q X, cpcBvpCheckSignedDivConjSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_signed_div_conj_body xs m Q X := by
  rintro ⟨progPtr, cj, x, y, z, wAndKind, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hwPos, hw60, hkLt3, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let wBv : Val i64 := wAndKind >>> (OfNat.ofNat 2 : Nat)
  let w := (wAndKind >>> 2).toNat
  let kind := (wAndKind &&& 3#64).toNat
  have hwEq : wBv.toNat = w := rfl
  have hwSub1 : (wBv - (1 : Val i64)).toNat = w - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [hwEq, show (1 : Val i64).toNat = 1 from rfl]; omega)),
      hwEq, show (1 : Val i64).toNat = 1 from rfl]
  have hshW := bv_shl1_props (d := wBv) hw60
  unfold Func.wp cpc_bvp_check_signed_div_conj_body
  jzr hret0, _hwNeB
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun sx hsx => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun bt hbt => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun bf hbf => ?_⟩
  c0call hMB; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun rc0 hrc0 hok0 => ?_⟩
  jzr hret0, hrc0B; obtain ⟨hsxL, hsxO, hsxW, hsxA, hsxB⟩ := hok0 (hrc0.resolve_left (jnz_ne hrc0B))
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun sy1 hsy1 => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun btt hbtt => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun btf hbtf => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun sy2 hsy2 => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun bft hbft => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun bff hbff => ?_⟩
  c0call hMB; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun rc1 hrc1 hok1 => ?_⟩
  jzr hret0, hrc1B; obtain ⟨hs1L, hs1O, hs1W, hs1A, hs1B⟩ := hok1 (hrc1.resolve_left (jnz_ne hrc1B))
  c0call hMB; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun rc2 hrc2 hok2 => ?_⟩
  jzr hret0, hrc2B; obtain ⟨hs2L, hs2O, hs2W, hs2A, hs2B⟩ := hok2 (hrc2.resolve_left (jnz_ne hrc2B))
  rcases hsx with ⟨rfl, _⟩ | ⟨hCL, hCO, hCW, hCA⟩; · exact absurd hsxL bvp_none_lt_absurd
  rcases hbt with ⟨_, hNot⟩ | ⟨_, _, _, hCB⟩; · exact absurd ⟨hCL, hCO, hCW⟩ hNot
  rcases hbf with ⟨_, hNot⟩ | ⟨_, _, _, hCC⟩; · exact absurd ⟨hCL, hCO, hCW⟩ hNot
  rcases hsy1 with ⟨rfl, _⟩ | ⟨hTL, hTO, hTW, hTA⟩; · exact absurd hs1L bvp_none_lt_absurd
  rcases hbtt with ⟨_, hNot⟩ | ⟨_, _, _, hTB⟩; · exact absurd ⟨hTL, hTO, hTW⟩ hNot
  rcases hbtf with ⟨_, hNot⟩ | ⟨_, _, _, hTC⟩; · exact absurd ⟨hTL, hTO, hTW⟩ hNot
  rcases hsy2 with ⟨rfl, _⟩ | ⟨hFL, hFO, hFW, hFA⟩; · exact absurd hs2L bvp_none_lt_absurd
  rcases hbft with ⟨_, hNot⟩ | ⟨_, _, _, hFB⟩; · exact absurd ⟨hFL, hFO, hFW⟩ hNot
  rcases hbff with ⟨_, hNot⟩ | ⟨_, _, _, hFC⟩; · exact absurd ⟨hFL, hFO, hFW⟩ hNot
  rw [hwSub1] at hsxB hs1B hs2B
  have mk4way {assign : BVExpr.Assignment} {vx vy : BitVec w} {PTT PTF PFT PFF : Prop}
      (hvx : BvpEvalBv nodes assign x.toNat w vx) (hvy : BvpEvalBv nodes assign y.toNat w vy)
      (htt : BvpEvalBool nodes assign btt.toNat PTT)
      (htf : BvpEvalBool nodes assign btf.toNat PTF)
      (hft : BvpEvalBool nodes assign bft.toNat PFT)
      (hff : BvpEvalBool nodes assign bff.toNat PFF)
      (hgoal : if !vx.msb && !vy.msb then PFF
               else if vx.msb && !vy.msb then PTF
               else if !vx.msb && vy.msb then PFT else PTT) :
      BvpEvalBool nodes assign cj.toNat True :=
    bvpEval_signed_div_4way_true hwPos
      (bvpEvalBool_ite hp hCL hCO hCW hCA.symm hCB.symm hCC.symm
        (bvpEvalBool_getLsbD hp hsxL hsxO hsxW hsxA hsxB hvx)
        (bvpEvalBool_ite hp hTL hTO hTW hTA.symm hTB.symm hTC.symm
          (bvpEvalBool_getLsbD hp hs1L hs1O hs1W hs1A hs1B hvy) htt htf)
        (bvpEvalBool_ite hp hFL hFO hFW hFA.symm hFB.symm hFC.symm
          (bvpEvalBool_getLsbD hp hs2L hs2O hs2W hs2A hs2B hvy) hft hff))
      hgoal
  c0s; refine wp_jnz_split' (fun hk0B => ?_) (fun _hkNe0B => ?_)
  · have hk0 : kind = 0 := congrArg BitVec.toNat (jnz_eq_t hk0B)
    c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun ttc _ => ?_⟩
    c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun ttf _ => ?_⟩
    c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun ny _ => ?_⟩
    c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun utt _ => ?_⟩
    c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun nx _ => ?_⟩
    c0call hNeg; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
      fun r1 hr1 ho1 => ?_⟩
    jzr hret0, hr1B; have hnxOk := (ho1 (hr1.resolve_left (jnz_ne hr1B))).2.2
    c0call hNeg; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
      fun r2 hr2 ho2 => ?_⟩
    jzr hret0, hr2B; have hnyOk := (ho2 (hr2.resolve_left (jnz_ne hr2B))).2.2
    c0call hSdiv; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit,
      by change 0 < ((wBv <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat; rw [hshW.1]; exact hwPos,
      hm, fun r3 hr3 ho3 => ?_⟩
    jzr hret0, hr3B; have hffOk := (ho3 (hr3.resolve_left (jnz_ne hr3B))).2
    c0call hSdiv; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit,
      by change 0 < (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat
         rw [hshW.2.2.1]; exact hwPos,
      hm, fun r4 hr4 ho4 => ?_⟩
    jzr hret0, hr4B; have hftOk := (ho4 (hr4.resolve_left (jnz_ne hr4B))).2
    c0call hSdiv; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit,
      by change 0 < (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat
         rw [hshW.2.2.1]; exact hwPos,
      hm, fun r5 hr5 ho5 => ?_⟩
    jzr hret0, hr5B; have htfOk := (ho5 (hr5.resolve_left (jnz_ne hr5B))).2
    c0call hSdiv; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit,
      by change 0 < ((wBv <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat; rw [hshW.1]; exact hwPos,
      hm, fun r6 hr6 ho6 => ?_⟩
    c0fg; refine hQ r6 hr6 fun h6 assign vx vy vz hvx hvy hvz hvzEq => ?_
    change vz = (if kind = 0 then Bv.bvsdiv vx vy
      else if kind = 1 then Bv.bvsrem vx vy else Bv.bvsmod vx vy) at hvzEq
    simp only [hk0, ↓reduceIte] at hvzEq
    have hnxV : BvpEvalBv nodes assign nx.toNat w (-vx) := hnxOk assign _ hvx
    have hnyV : BvpEvalBv nodes assign ny.toNat w (-vy) := hnyOk assign _ hvy
    have sdivPos {brN aN bN : Nat} {va vb : BitVec w}
        (ha : BvpEvalBv nodes assign aN w va) (hb : BvpEvalBv nodes assign bN w vb)
        (hf : ∀ va' vb' vz' : BitVec ((wBv <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat,
          BvpEvalBv nodes assign aN _ va' → BvpEvalBv nodes assign bN _ vb' →
          BvpEvalBv nodes assign z.toNat _ vz' →
          BvpEvalBool nodes assign brN
            (vz' = (if vb' == 0#_ then
                      if ((wBv <<< (OfNat.ofNat 1 : Nat)) &&& 1#64) != 0#64
                      then BitVec.ofNat _ 1 else BitVec.allOnes _
                    else
                      if ((wBv <<< (OfNat.ofNat 1 : Nat)) &&& 1#64) != 0#64
                      then -(va' / vb') else va' / vb'))) :
        BvpEvalBool nodes assign brN (vz = BitVec.smtUDiv va vb) := by
      have hc : ∀ (wn : Nat) (hw' : wn = w) (ng : Bool) (hng : ng = false),
          (∀ va' vb' vz' : BitVec wn, BvpEvalBv nodes assign aN wn va' →
            BvpEvalBv nodes assign bN wn vb' → BvpEvalBv nodes assign z.toNat wn vz' →
            BvpEvalBool nodes assign brN
              (vz' = (if vb' == 0#wn then (if ng then BitVec.ofNat wn 1 else BitVec.allOnes wn)
                      else (if ng then -(va' / vb') else va' / vb')))) →
          BvpEvalBool nodes assign brN (vz = BitVec.smtUDiv va vb) := by
        rintro _ rfl _ rfl hg
        exact bvpEvalBool_iff_congr (hg va vb vz ha hb hvz) (by unfold BitVec.smtUDiv; simp)
      exact hc _ hshW.1 _ hshW.2.1 hf
    have sdivNeg {brN aN bN : Nat} {va vb : BitVec w}
        (ha : BvpEvalBv nodes assign aN w va) (hb : BvpEvalBv nodes assign bN w vb)
        (hf : ∀ va' vb' vz' :
            BitVec (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat,
          BvpEvalBv nodes assign aN _ va' → BvpEvalBv nodes assign bN _ vb' →
          BvpEvalBv nodes assign z.toNat _ vz' →
          BvpEvalBool nodes assign brN
            (vz' = (if vb' == 0#_ then
                      if (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) &&& 1#64) != 0#64
                      then BitVec.ofNat _ 1 else BitVec.allOnes _
                    else
                      if (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) &&& 1#64) != 0#64
                      then -(va' / vb') else va' / vb'))) :
        BvpEvalBool nodes assign brN (vz = -(BitVec.smtUDiv va vb)) := by
      have hc : ∀ (wn : Nat) (hw' : wn = w) (ng : Bool) (hng : ng = true),
          (∀ va' vb' vz' : BitVec wn, BvpEvalBv nodes assign aN wn va' →
            BvpEvalBv nodes assign bN wn vb' → BvpEvalBv nodes assign z.toNat wn vz' →
            BvpEvalBool nodes assign brN
              (vz' = (if vb' == 0#wn then (if ng then BitVec.ofNat wn 1 else BitVec.allOnes wn)
                      else (if ng then -(va' / vb') else va' / vb')))) →
          BvpEvalBool nodes assign brN (vz = -(BitVec.smtUDiv va vb)) := by
        rintro _ rfl _ rfl hg
        refine bvpEvalBool_iff_congr (hg va vb vz ha hb hvz) ?_
        unfold BitVec.smtUDiv
        change (_ ↔ vz = -(if vb = 0#w then BitVec.allOnes w else va / vb))
        dsimp only [w]
        by_cases hb0 : vb = 0#(wAndKind >>> 2).toNat
        · simp [hb0, bv_neg_allOnes_eq_one hwPos]
        · simp [hb0]
      exact hc _ hshW.2.2.1 _ hshW.2.2.2 hf
    refine mk4way hvx hvy (sdivPos hnxV hnyV ((ho6 h6).2 assign))
      (sdivNeg hnxV hvy (htfOk assign)) (sdivNeg hvx hnyV (hftOk assign))
      (sdivPos hvx hvy (hffOk assign)) ?_
    change _ at hvzEq; unfold Bv.bvsdiv at hvzEq
    rw [bv_smtSDiv_eq_4way] at hvzEq
    cases hx : vx.msb <;> cases hy : vy.msb <;> simpa [hx, hy] using hvzEq
  -- `kind == 1` (`bvsrem`) or `kind == 2` (`bvsmod`)
  c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun nutt hnutt => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun nutt0 _ => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun utt _ => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun nx hnx => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun ny hny => ?_⟩
  c0call hNeg; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
    fun r1 hr1 ho1 => ?_⟩
  jzr hret0, hr1B; obtain ⟨hnxLt, _, hnxOk⟩ := ho1 (hr1.resolve_left (jnz_ne hr1B))
  c0call hNeg; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
    fun r2 hr2 ho2 => ?_⟩
  jzr hret0, hr2B; have hnyOk := (ho2 (hr2.resolve_left (jnz_ne hr2B))).2.2
  c0call hNeg; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
    fun r3 hr3 ho3 => ?_⟩
  jzr hret0, hr3B; obtain ⟨hnuttLt, _, hnuttOk⟩ := ho3 (hr3.resolve_left (jnz_ne hr3B))
  c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun uff huff => ?_⟩
  c0call hMB; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun r4 hr4 ho4 => ?_⟩
  jzr hret0, hr4B; obtain ⟨hFFL, hFFO, hFFW, hFFA, hFFB⟩ := ho4 (hr4.resolve_left (jnz_ne hr4B))
  rcases hnutt with rfl | ⟨hTTL, hTTO, hTTW, hTTA, hTTB⟩; · exact absurd hnuttLt bvp_none_lt_absurd
  rcases huff with rfl | ⟨hBFL, hBFO, hBFW, hBFA, hBFB⟩; · exact absurd hFFL bvp_none_lt_absurd
  rcases hnx with ⟨rfl, _⟩ | ⟨hUL, hUO, hUW, hUA⟩; · exact absurd hnxLt bvp_none_lt_absurd
  rcases hny with ⟨_, hNot⟩ | ⟨_, _, _, hUB⟩; · exact absurd ⟨hUL, hUO, hUW⟩ hNot
  c0s; refine wp_jnz_split' (fun hk1B => ?_) (fun _hkNe1B => ?_)
  · have hk1 : kind = 1 := congrArg BitVec.toNat (jnz_eq_t hk1B)
    c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun uft huft => ?_⟩
    c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun nutf hnutf => ?_⟩
    c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun nutf0 _ => ?_⟩
    c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun utf _ => ?_⟩
    c0call hMB; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun r5 hr5 ho5 => ?_⟩
    jzr hret0, hr5B; obtain ⟨hFTL, hFTO, hFTW, hFTA, hFTB⟩ := ho5 (hr5.resolve_left (jnz_ne hr5B))
    c0call hNeg; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
      fun r6 hr6 ho6 => ?_⟩
    jzr hret0, hr6B; obtain ⟨hnutfLt, _, hnutfOk⟩ := ho6 (hr6.resolve_left (jnz_ne hr6B))
    c0call hMB; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun r7 hr7 ho7 => ?_⟩
    c0fg; refine hQ r7 hr7 fun h7 assign vx vy vz hvx hvy hvz hvzEq => ?_
    obtain ⟨hTFL, hTFO, hTFW, hTFA, hTFB⟩ := ho7 h7
    rcases huft with rfl | ⟨hB1L, hB1O, hB1W, hB1A, hB1B⟩; · exact absurd hFTL bvp_none_lt_absurd
    rcases hnutf with rfl | ⟨hB2L, hB2O, hB2W, hB2A, hB2B⟩
    · exact absurd hnutfLt bvp_none_lt_absurd
    have hnxV : BvpEvalBv nodes assign nx.toNat w (-vx) := hnxOk assign _ hvx
    have hnyV : BvpEvalBv nodes assign ny.toNat w (-vy) := hnyOk assign _ hvy
    have huttV := (bvpEvalBv_bin hp hUL hUO hUW hUA.symm hUB.symm hnxV hnyV).2.2.2.2.2.2.1 rfl
    have hnuttV : BvpEvalBv nodes assign nutt.toNat w (-((-vx) % (-vy))) := hnuttOk assign _ huttV
    have huffV := (bvpEvalBv_bin hp hFFL hFFO hFFW hFFA hFFB hvx hvy).2.2.2.2.2.2.1 rfl
    have huftV := (bvpEvalBv_bin hp hFTL hFTO hFTW hFTA hFTB hvx hnyV).2.2.2.2.2.2.1 rfl
    have hutfV := (bvpEvalBv_bin hp hTFL hTFO hTFW hTFA hTFB hnxV hvy).2.2.2.2.2.2.1 rfl
    have hnutfV : BvpEvalBv nodes assign nutf.toNat w (-((-vx) % vy)) := hnutfOk assign _ hutfV
    refine mk4way hvx hvy
      ((bvpEvalBool_pred hp hTTL hTTO hTTW hTTA hTTB.symm hvz hnuttV).1 rfl)
      ((bvpEvalBool_pred hp hB2L hB2O hB2W hB2A hB2B.symm hvz hnutfV).1 rfl)
      ((bvpEvalBool_pred hp hB1L hB1O hB1W hB1A hB1B.symm hvz huftV).1 rfl)
      ((bvpEvalBool_pred hp hBFL hBFO hBFW hBFA hBFB.symm hvz huffV).1 rfl) ?_
    change vz = (if kind = 0 then Bv.bvsdiv vx vy
      else if kind = 1 then Bv.bvsrem vx vy else Bv.bvsmod vx vy) at hvzEq
    simp only [hk1, show (1 = 0) = False by decide, ↓reduceIte] at hvzEq
    unfold Bv.bvsrem at hvzEq; rw [bv_srem_eq_4way] at hvzEq
    cases hx : vx.msb <;> cases hy : vy.msb <;> simpa [hx, hy] using hvzEq
  c0s; refine wp_jnz_split' (fun hk2B => ?_) (fun _ => by c0fg; exact hret0)
  have hk2 : kind = 2 := congrArg BitVec.toNat (jnz_eq_t hk2B)
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun ftc _ => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun uft _ => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun tfc _ => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun utf _ => ?_⟩
  c0call hMB; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun r5 hr5 ho5 => ?_⟩
  jzr hret0, hr5B; obtain ⟨hFTL, hFTO, hFTW, hFTA, hFTB⟩ := ho5 (hr5.resolve_left (jnz_ne hr5B))
  c0call hMB; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun r6 hr6 ho6 => ?_⟩
  jzr hret0, hr6B; obtain ⟨hTFL, hTFO, hTFW, hTFA, hTFB⟩ := ho6 (hr6.resolve_left (jnz_ne hr6B))
  c0call hSmod; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit,
    by change 0 < ((wBv <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat; rw [hshW.1]; exact hwPos,
    hm, fun r7 hr7 ho7 => ?_⟩
  jzr hret0, hr7B; have hftOk := (ho7 (hr7.resolve_left (jnz_ne hr7B))).2
  c0call hSmod; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit,
    by change 0 < (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat
       rw [hshW.2.2.1]; exact hwPos,
    hm, fun r8 hr8 ho8 => ?_⟩
  c0fg; refine hQ r8 hr8 fun h8 assign vx vy vz hvx hvy hvz hvzEq => ?_
  have hnxV : BvpEvalBv nodes assign nx.toNat w (-vx) := hnxOk assign _ hvx
  have hnyV : BvpEvalBv nodes assign ny.toNat w (-vy) := hnyOk assign _ hvy
  have huttV := (bvpEvalBv_bin hp hUL hUO hUW hUA.symm hUB.symm hnxV hnyV).2.2.2.2.2.2.1 rfl
  have hnuttV : BvpEvalBv nodes assign nutt.toNat w (-((-vx) % (-vy))) := hnuttOk assign _ huttV
  have huffV := (bvpEvalBv_bin hp hFFL hFFO hFFW hFFA hFFB hvx hvy).2.2.2.2.2.2.1 rfl
  have huftV := (bvpEvalBv_bin hp hFTL hFTO hFTW hFTA hFTB hvx hnyV).2.2.2.2.2.2.1 rfl
  have hutfV := (bvpEvalBv_bin hp hTFL hTFO hTFW hTFA hTFB hnxV hvy).2.2.2.2.2.2.1 rfl
  have smodPos {brN uN : Nat} {vu : BitVec w} (hu : BvpEvalBv nodes assign uN w vu)
      (hf : ∀ vu' vy' vz' : BitVec ((wBv <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat,
        BvpEvalBv nodes assign uN _ vu' → BvpEvalBv nodes assign y.toNat _ vy' →
        BvpEvalBv nodes assign z.toNat _ vz' →
        BvpEvalBool nodes assign brN
          (vz' = (if vu' == 0#_ then 0#_ else
                    if ((wBv <<< (OfNat.ofNat 1 : Nat)) &&& 1#64) != 0#64
                    then vy' - vu' else vu' + vy'))) :
      BvpEvalBool nodes assign brN (vz = if vu = 0#w then vu else vu + vy) := by
    have hc : ∀ (wn : Nat) (hw' : wn = w) (sb : Bool) (hsb : sb = false),
        (∀ vu' vy' vz' : BitVec wn, BvpEvalBv nodes assign uN wn vu' →
          BvpEvalBv nodes assign y.toNat wn vy' → BvpEvalBv nodes assign z.toNat wn vz' →
          BvpEvalBool nodes assign brN
            (vz' = (if vu' == 0#wn then 0#wn else (if sb then vy' - vu' else vu' + vy')))) →
        BvpEvalBool nodes assign brN (vz = if vu = 0#w then vu else vu + vy) := by
      rintro _ rfl _ rfl hg
      refine bvpEvalBool_iff_congr (hg vu vy vz hu hvy hvz) ?_
      dsimp only [w]
      by_cases hu0 : vu = 0#(wAndKind >>> 2).toNat <;> simp [hu0]
    exact hc _ hshW.1 _ hshW.2.1 hf
  have smodSub {brN uN : Nat} {vu : BitVec w} (hu : BvpEvalBv nodes assign uN w vu)
      (hf : ∀ vu' vy' vz' :
          BitVec (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat,
        BvpEvalBv nodes assign uN _ vu' → BvpEvalBv nodes assign y.toNat _ vy' →
        BvpEvalBv nodes assign z.toNat _ vz' →
        BvpEvalBool nodes assign brN
          (vz' = (if vu' == 0#_ then 0#_ else
                    if (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) &&& 1#64) != 0#64
                    then vy' - vu' else vu' + vy'))) :
      BvpEvalBool nodes assign brN (vz = if vu = 0#w then vu else vy - vu) := by
    have hc : ∀ (wn : Nat) (hw' : wn = w) (sb : Bool) (hsb : sb = true),
        (∀ vu' vy' vz' : BitVec wn, BvpEvalBv nodes assign uN wn vu' →
          BvpEvalBv nodes assign y.toNat wn vy' → BvpEvalBv nodes assign z.toNat wn vz' →
          BvpEvalBool nodes assign brN
            (vz' = (if vu' == 0#wn then 0#wn else (if sb then vy' - vu' else vu' + vy')))) →
        BvpEvalBool nodes assign brN (vz = if vu = 0#w then vu else vy - vu) := by
      rintro _ rfl _ rfl hg
      refine bvpEvalBool_iff_congr (hg vu vy vz hu hvy hvz) ?_
      dsimp only [w]
      by_cases hu0 : vu = 0#(wAndKind >>> 2).toNat <;> simp [hu0]
    exact hc _ hshW.2.2.1 _ hshW.2.2.2 hf
  refine mk4way hvx hvy
    ((bvpEvalBool_pred hp hTTL hTTO hTTW hTTA hTTB.symm hvz hnuttV).1 rfl)
    (smodSub hutfV ((ho8 h8).2 assign))
    (smodPos huftV (hftOk assign))
    ((bvpEvalBool_pred hp hBFL hBFO hBFW hBFA hBFB.symm hvz huffV).1 rfl) ?_
  change vz = (if kind = 0 then Bv.bvsdiv vx vy
    else if kind = 1 then Bv.bvsrem vx vy else Bv.bvsmod vx vy) at hvzEq
  simp only [hk2, show (2 = 0) = False by decide, show (2 = 1) = False by decide,
    ↓reduceIte] at hvzEq
  unfold Bv.bvsmod at hvzEq; rw [bv_smod_eq_4way] at hvzEq
  cases hx : vx.msb <;> cases hy : vy.msb <;> simpa [hx, hy] using hvzEq

public theorem cpc_bvp_extract_def_z_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hMR : Γ.Has "cpc_bvp_match_r" cpcBvpMatchRSpec) :
    ∀ xs m Q X, cpcBvpExtractDefZSpec xs m Q X →
      Func.wp Γ cpc_bvp_extract_def_z_body xs m Q X := by
  rintro ⟨progPtr, cj, ⟨⟩⟩ m Q X ⟨progBytes, R, hv, h60, hfit, hm, hQ⟩
  unfold Func.wp cpc_bvp_extract_def_z_body
  c0call hGet; refine ⟨progBytes, R, hv, h60, hfit, by decide, hm, fun gl _ => ?_⟩
  c0s; refine wp_jnz_split' (fun _ => ?_) (fun _ => ?_)
  · c0call hMR; refine ⟨progBytes, R, hv, h60, hfit, hm, fun r _ => by c0fg; exact hQ r⟩
  · c0call hGet; refine ⟨progBytes, R, hv, h60, hfit, by decide, hm, fun bt _ => ?_⟩
    c0call hGet; refine ⟨progBytes, R, hv, h60, hfit, by decide, hm, fun z1 _ => ?_⟩
    c0s; refine wp_jnz_split' (fun _ => by c0fg; exact hQ z1) (fun _ => ?_)
    c0call hGet; refine ⟨progBytes, R, hv, h60, hfit, by decide, hm, fun bf _ => ?_⟩
    c0call hGet; refine ⟨progBytes, R, hv, h60, hfit, by decide, hm, fun ff _ => ?_⟩
    c0call hGet; refine ⟨progBytes, R, hv, h60, hfit, by decide, hm, fun z2 _ => ?_⟩
    c0s; refine wp_jnz_split' (fun _ => by c0fg; exact hQ z2) (fun _ => ?_)
    c0call hGet; refine ⟨progBytes, R, hv, h60, hfit, by decide, hm, fun fbt _ => ?_⟩
    c0call hGet; refine ⟨progBytes, R, hv, h60, hfit, by decide, hm, fun z3 _ => by
      c0fg; exact hQ z3⟩

/-! ## 4. WP Proofs for `cpc_bvp_check_def_conj` (`27`) & `cpc_bvp_justify_conj` (`28`) -/

public theorem cpc_bvp_check_def_conj_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hPool : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hNoff : Γ.Has "cpc_bvp_node_off" cpcBvpNodeOffSpec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hMU : Γ.Has "cpc_bvp_match_un" cpcBvpMatchUnSpec)
    (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hSdiv : Γ.Has "cpc_bvp_check_sdiv_branch" cpcBvpCheckSdivBranchSpec)
    (hSgn : Γ.Has "cpc_bvp_check_signed_div_conj" cpcBvpCheckSignedDivConjSpec)
    (hExtZ : Γ.Has "cpc_bvp_extract_def_z" cpcBvpExtractDefZSpec) :
    ∀ xs m Q X, cpcBvpCheckDefConjSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_def_conj_body xs m Q X := by
  rintro ⟨workPtr, progPtr, tmapPtr, vmapPtr, cj, nTmapBv, ⟨⟩⟩ m Q X
    ⟨d, progBytes, tmapBs, vmapBs, vars, cwords, nodes, prog, nVmap,
     hP, hvmap, hvLen, hvFit, ⟨Rv, hmVmap⟩, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, rom,
    allSorts, allSyms, allNodes, ws, F, hctx, _, _, hstEq, hmFull⟩ := hP.dag
  obtain ⟨bval₀, ival₀, holds₀, hHom₀⟩ := artDagHom_exists_of_rawDagCtx hctx
  obtain ⟨hdag, hnbEq, _, hstIn0, hstCert, _, ⟨Rst, hmSt⟩, ⟨Rdag, hmDag⟩, hspAll⟩ :=
    artDag_setup hctx hstEq hmFull
  obtain ⟨Rp, hmProg⟩ := hP.progMem
  obtain ⟨Rt, hmTmap⟩ := hP.tmapMem
  obtain ⟨h32, htot, _, _, _⟩ := bvp_valid_bounds hP.parsed.valid
  unfold Func.wp cpc_bvp_check_def_conj_body
  c0call hExtZ; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
    fun z => ?_⟩
  c0call hAux32; refine ⟨progPtr, progBytes, 0, Rp, by simp, hP.progFit.2, by simp; omega,
    hmProg, ?_⟩
  jzr hret0, hzLtB
  have hzLt : z.toNat < u32At progBytes 3 := by
    have h := jnz_lt_of_ule_f hzLtB
    change z.toNat < (auxRd32 progBytes (4 * 3)).toNat at h
    rwa [bvp_aux_hdr progBytes 3] at h
  c0call hNoff; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hzLt, hmProg,
    fun zo hzo => ?_⟩
  have hb0 := bvp_node_in_bounds hP.parsed.valid hzLt (f := 0) (by decide)
  have hb2 := bvp_node_in_bounds hP.parsed.valid hzLt (f := 2) (by decide)
  c0call hAux32; refine ⟨progPtr, progBytes, 0, Rp, by simp, hP.progFit.2,
    by rw [Nat.zero_add, hzo]; simpa using hb0, hmProg, ?_⟩
  jzr hret0, hzOpB
  have hzOp : bvpNodeField progBytes z.toNat 0 = opVar := by
    have := congrArg BitVec.toNat (jnz_eq hzOpB)
    rw [Nat.zero_add, hzo, ← Nat.add_zero (bvpNodeByteOff progBytes z.toNat),
      bvp_aux_field progBytes z.toNat 0] at this
    exact this
  have hzo8 : (zo + (8 : Val i64)).toNat = bvpNodeByteOff progBytes z.toNat + 4 * 2 := by
    rw [BitVec.toNat_add, hzo, show (8 : Val i64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  c0call hAux32; refine ⟨progPtr, progBytes, 0, Rp, by simp, hP.progFit.2,
    by rw [Nat.zero_add, hzo8]; exact hb2, hmProg, ?_⟩
  let slot := auxRd32 progBytes (0 + (zo + (8 : Val i64)).toNat)
  have hslotF : slot.toNat = bvpNodeField progBytes z.toNat 2 := by
    dsimp only [slot]; rw [Nat.zero_add, hzo8]; exact bvp_aux_field progBytes z.toNat 2
  c0call hAux32; refine ⟨progPtr, progBytes, 0, Rp, by simp, hP.progFit.2, by simp; omega,
    hmProg, ?_⟩
  jzr hret0, hslotLtB
  have hslotLt : slot.toNat < u32At progBytes 2 := by
    have h := jnz_lt_of_ule_f hslotLtB
    change slot.toNat < (auxRd32 progBytes (4 * 2)).toNat at h
    rwa [bvp_aux_hdr progBytes 2] at h
  have hslotV : slot.toNat < nVmap := hvmap.1 ▸ hslotLt
  c0s; refine wp_vmap_rd32 hAux32 hvLen hvFit hmVmap rfl rfl hslotV ?_
  let tid64 := auxRd32 vmapBs (4 * slot.toNat)
  jzr hret0, htidTB; have htidT : tid64.toNat < nTmapBv.toNat := jnz_lt_of_ule_f htidTB
  have htidD : tid64.toNat < d.nNodes := Nat.lt_of_lt_of_le htidT hP.tmapBound.1
  have htid32 : tid64.toNat < 2 ^ 32 := auxRd32_lt _ _
  have htidMul4 : (tid64 * (4 : Val i64)).toNat = 4 * tid64.toNat := by
    rw [BitVec.toNat_mul, show (4 : Val i64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  c0call hAux32; refine ⟨tmapPtr, tmapBs, 0, Rt, by simp, hP.tmapBound.2.2,
    by rw [Nat.zero_add, htidMul4, hP.tmapBound.2.1]; omega, hmTmap, ?_⟩
  jzr hret0, _htvalZB
  c0s; refine wp_st_in0 hmSt rfl hstIn0 ?_
  c0s; refine wp_st_cert hmSt rfl hstCert ?_
  have htidTrunc : (BitVec.setWidth 32 tid64).toNat = tid64.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt htid32]
  c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
    (by dsimp only [Arg.val]; rw [htidTrunc]; exact htidD) fun hspTid => ?_
  dsimp only [Arg.val] at hspTid; rw [htidTrunc] at hspTid
  jzr hret0, hspBvB
  have htag3 : (rawNodeSpack in0 cert tid64.toNat >>> (OfNat.ofNat 32 : Nat)) =
      (3 : Val i64) := by
    have h := jnz_eq hspBvB
    change (rawNodeSpack in0 cert (BitVec.setWidth 32 tid64).toNat >>>
      (OfNat.ofNat 32 : Nat)) = (3 : Val i64) at h
    rwa [htidTrunc] at h
  obtain ⟨wNat, hwPos, hw28, hsTidBv, hwEq0⟩ := spack_bv_tag_inv hspTid htag3
  let wBv := rawNodeSpack in0 cert tid64.toNat &&& (0xFFFFFFFF : Val i64)
  have hwEq : wBv.toNat = wNat := hwEq0
  obtain ⟨nr, hnr⟩ := art_dagView_nodeRec?_of_lt htidD
  have hnb := nodeRec_bounds_of_rawDagCtx hctx htidD hnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, hPoolB, _, _, _⟩
  c0s; refine wp_dag_naddr hAddr hdag hmDag rfl rfl
    (by dsimp only [Arg.val]; rw [htidTrunc, hnbEq]; exact htidD) fun ⟨Rn, hmNode⟩ => ?_
  dsimp only [Arg.val] at hmNode ⊢; rw [htidTrunc] at hmNode ⊢; c0s
  refine wp_nr_a0 hmNode rfl ?_; rw [ha0Eq]; c0s
  refine wp_nr_a1 hmNode rfl ?_; rw [ha1Eq]; c0s
  refine wp_nr_opar hmNode rfl ?_; c0s
  refine wp_nr_opar hmNode rfl ?_; c0s
  refine wp_jnz_split' (fun harPB => ?_) (fun _ => ?_)
  · have harP : nr.ar = .pooled := arity_eq_of_bv32 harEq (jnz_eq_t harPB) rfl
    jzr hret0, hopIteB
    have hopIte : nr.op = NodeOp.ite.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq hopIteB) rfl
    jzr hret0, ha13B
    have ha13 : nr.a1 = 3 := UInt32.eq_of_toBitVec_eq (jnz_eq ha13B)
    have hpoolLe : nr.a0.toNat + 3 ≤ (d.poolForNode tid64.toNat).size :=
      ((hHom₀.pooled tid64.toNat htidD nr hnr harP).2.1 hopIte ha13).1
    c0call hPool; refine ⟨in0, cert, Rdag, hdag, hmDag, ?_⟩
    rw [htidTrunc]
    have ha00 : (BitVec.setWidth 64 nr.a0.toBitVec).toNat = nr.a0.toNat := by
      rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]
    have ha01 : (BitVec.setWidth 64 nr.a0.toBitVec + (1 : Val i64)).toNat = nr.a0.toNat + 1 := by
      have := nr.a0.toNat_lt
      rw [BitVec.toNat_add, ha00, show (1 : Val i64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have ha02 : (BitVec.setWidth 64 nr.a0.toBitVec + (2 : Val i64)).toNat = nr.a0.toNat + 2 := by
      have := nr.a0.toNat_lt
      rw [BitVec.toNat_add, ha00, show (2 : Val i64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have h0LtP : nr.a0.toNat < (d.poolForNode tid64.toNat).size := by omega
    have h1LtP : nr.a0.toNat + 1 < (d.poolForNode tid64.toNat).size := by omega
    have h2LtP : nr.a0.toNat + 2 < (d.poolForNode tid64.toNat).size := by omega
    c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl ha00 h0LtP ?_
    let c0 := (d.poolForNode tid64.toNat)[nr.a0.toNat]'h0LtP
    c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl ha01 h1LtP ?_
    let c1 := (d.poolForNode tid64.toNat)[nr.a0.toNat + 1]'h1LtP
    c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl ha02 h2LtP ?_
    let c2 := (d.poolForNode tid64.toNat)[nr.a0.toNat + 2]'h2LtP
    have ⟨hc0Lt, hc1Lt, hc2Lt⟩ :
        c0.toNat < tid64.toNat ∧ c1.toNat < tid64.toNat ∧ c2.toNat < tid64.toNat := by
      rcases (hPoolB harP).2 with ⟨hdt, _⟩ | ⟨_, _, hch⟩
      · rw [hopIte] at hdt; cases hdt
      · exact ⟨by simpa [c0, Nat.add_zero] using hch 0 (by rw [ha13]; decide) h0LtP,
               hch 1 (by rw [ha13]; decide) h1LtP,
               hch 2 (by rw [ha13]; decide) h2LtP⟩
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec c0) (Nat.lt_trans hc0Lt htidT) ?_
    let bc := auxRd32 tmapBs (4 * c0.toNat)
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec c1) (Nat.lt_trans hc1Lt htidT) ?_
    let bt := auxRd32 tmapBs (4 * c1.toNat)
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec c2) (Nat.lt_trans hc2Lt htidT) ?_
    let be := auxRd32 tmapBs (4 * c2.toNat)
    c0call hMU; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc0 hrc0 hok0 => ?_⟩
    jzr hret0, hrc0B; obtain ⟨hIL, hIO, hIW, hIA⟩ := hok0 (hrc0.resolve_left (jnz_ne hrc0B))
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun cjt hcjt => ?_⟩
    c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc1 hrc1 hok1 => ?_⟩
    jzr hret0, hrc1B; obtain ⟨h1L, h1O, h1W, h1A, h1B⟩ := hok1 (hrc1.resolve_left (jnz_ne hrc1B))
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun cje hcje => ?_⟩
    c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc2 hrc2 hok2 => ?_⟩
    c0fg; refine hQ rc2 hrc2 fun h2 bval _ holds hHom htmap => ?_
    obtain ⟨h2L, h2O, h2W, h2A, h2B⟩ := hok2 h2
    rcases hcjt with ⟨_, hNot⟩ | ⟨_, _, _, hIB⟩; · exact absurd ⟨hIL, hIO, hIW⟩ hNot
    rcases hcje with ⟨_, hNot⟩ | ⟨_, _, _, hIC⟩; · exact absurd ⟨hIL, hIO, hIW⟩ hNot
    have hbcNe : bc.toNat ≠ 0xFFFFFFFF :=
      child_ne_none_of_lt hIL (hIA ▸ ((bvp_child_lt_nid hP.parsed.valid hIL).2.2.2.2.2.2 hIO).1)
    have hbtNe : bt.toNat ≠ 0xFFFFFFFF := child_ne_none_of_lt h1L
      (h1B ▸ ((bvp_child_lt_nid hP.parsed.valid h1L).2.2.2.2.2.1
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl h1O))))))))))))).2)
    have hbeNe : be.toNat ≠ 0xFFFFFFFF := child_ne_none_of_lt h2L
      (h2B ▸ ((bvp_child_lt_nid hP.parsed.valid h2L).2.2.2.2.2.1
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl h2O))))))))))))).2)
    obtain ⟨_, c0', c1', c2', hp0', hp1', hp2', _, _, _, hs0, hs1, hs2, _, hevBv⟩ :=
      (hHom.pooled tid64.toNat htidD nr hnr harP).2.1 hopIte ha13
    cases Option.some.inj (hp0'.symm.trans (Array.getElem?_eq_getElem h0LtP))
    cases Option.some.inj (hp1'.symm.trans (Array.getElem?_eq_getElem h1LtP))
    cases Option.some.inj (hp2'.symm.trans (Array.getElem?_eq_getElem h2LtP))
    have hvz := artVmap_eval_var_bv hP.parsed hvmap hzLt hzOp hslotF.symm rfl hsTidBv bval holds
    have hvc := artTmap_get_bool htmap (Nat.lt_trans hc0Lt htidT) rfl hbcNe hs0
    have hvt := artTmap_get_bv htmap (Nat.lt_trans hc1Lt htidT) rfl hbtNe (hs1.trans hsTidBv)
    have hve := artTmap_get_bv htmap (Nat.lt_trans hc2Lt htidT) rfl hbeNe (hs2.trans hsTidBv)
    have hite := bvpEvalBool_ite hP.parsed hIL hIO hIW hIA hIB.symm hIC.symm hvc
      ((bvpEvalBool_pred hP.parsed h1L h1O h1W h1A h1B hvz hvt).1 rfl)
      ((bvpEvalBool_pred hP.parsed h2L h2O h2W h2A h2B hvz hve).1 rfl)
    refine bvpEvalBool_iff_congr hite ⟨fun _ => trivial, fun _ => ?_⟩
    rw [hevBv wNat hsTidBv]; unfold Core.smtIte; dsimp only [c0, c1, c2]
    by_cases hc : holds (d.poolForNode tid64.toNat)[nr.a0.toNat].toNat <;> simp [hc]
  jzr hret0, har2B
  have har2 : nr.ar = .inline2 := arity_eq_of_bv32 harEq (jnz_eq har2B) rfl
  have hshW := bv_shl1_props (d := wBv) (by rw [hwEq]; omega)
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · have hopUdiv : nr.op = NodeOp.bvudiv.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
    obtain ⟨ha0Lt, ha1Lt, hs0Bv, hs1Bv, _⟩ :=
      hHom₀.in2Bv tid64.toNat htidD nr wNat _ hnr har2 hsTidBv (by rw [hopUdiv]; rfl)
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
    let bx := auxRd32 tmapBs (4 * nr.a0.toNat)
    jzr hret0, hbxNeB; have hbxNe : bx.toNat ≠ 0xFFFFFFFF := fun h =>
      jnz_ne hbxNeB (BitVec.eq_of_toNat_eq h)
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a1) (Nat.lt_trans ha1Lt htidT) ?_
    let byN := auxRd32 tmapBs (4 * nr.a1.toNat)
    jzr hret0, hbyNeB; have hbyNe : byN.toNat ≠ 0xFFFFFFFF := fun h =>
      jnz_ne hbyNeB (BitVec.eq_of_toNat_eq h)
    c0call hSdiv; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
      hP.progFit.2,
      by change 0 < ((wBv <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat; rw [hshW.1, hwEq]; exact hwPos,
      hmProg, fun rc hrc hok => ?_⟩
    c0fg; refine hQ rc hrc fun h1 bval _ holds hHom htmap => ?_
    have hvz := artVmap_eval_var_bv hP.parsed hvmap hzLt hzOp hslotF.symm rfl hsTidBv bval holds
    have hvx := artTmap_get_bv htmap (Nat.lt_trans ha0Lt htidT) rfl hbxNe hs0Bv
    have hvy := artTmap_get_bv htmap (Nat.lt_trans ha1Lt htidT) rfl hbyNe hs1Bv
    have hev := (hHom.in2Bv tid64.toNat htidD nr wNat _ hnr har2 hsTidBv
      (by rw [hopUdiv]; rfl)).2.2.2.2
    let assign := mkArtDagAssign d bval holds vmapBs nVmap
    have hc : ∀ (wn : Nat) (hw' : wn = wNat) (ng : Bool) (hng : ng = false),
        (∀ va vb vz : BitVec wn, BvpEvalBv nodes assign bx.toNat wn va →
          BvpEvalBv nodes assign byN.toNat wn vb → BvpEvalBv nodes assign z.toNat wn vz →
          BvpEvalBool nodes assign cj.toNat
            (vz = (if vb == 0#wn then (if ng then BitVec.ofNat wn 1 else BitVec.allOnes wn)
                   else (if ng then -(va / vb) else va / vb)))) →
        BvpEvalBool nodes assign cj.toNat True := by
      rintro _ rfl _ rfl hg
      refine bvpEvalBool_iff_congr (hg _ _ _ hvx hvy hvz) ⟨fun _ => trivial, fun _ => ?_⟩
      rw [hev]; unfold Bv.bvudiv BitVec.smtUDiv; simp
    exact hc _ (hshW.1.trans hwEq) _ hshW.2.1 ((hok h1).2 assign)
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · have hopComp : nr.op = NodeOp.bvcomp.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
    jzr hret0, hw1B
    have hw1 : wNat = 1 := hwEq.symm.trans (congrArg BitVec.toNat (jnz_eq hw1B))
    obtain ⟨cw, _, ha0Lt, ha1Lt, hs0Cw, hs1Cw, _, _⟩ :=
      (hHom₀.in2ConcatComp tid64.toNat htidD nr hnr har2).2 hopComp
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
    let bx := auxRd32 tmapBs (4 * nr.a0.toNat)
    jzr hret0, hbxNeB; have hbxNe : bx.toNat ≠ 0xFFFFFFFF := fun h =>
      jnz_ne hbxNeB (BitVec.eq_of_toNat_eq h)
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a1) (Nat.lt_trans ha1Lt htidT) ?_
    let byN := auxRd32 tmapBs (4 * nr.a1.toNat)
    jzr hret0, hbyNeB; have hbyNe : byN.toNat ≠ 0xFFFFFFFF := fun h =>
      jnz_ne hbyNeB (BitVec.eq_of_toNat_eq h)
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun gl hgl => ?_⟩
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun eqN heqN => ?_⟩
    c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc1 hrc1 hok1 => ?_⟩
    jzr hret0, hrc1B; obtain ⟨hGL, hGO, hGW, hGA, hGB⟩ := hok1 (hrc1.resolve_left (jnz_ne hrc1B))
    c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc2 hrc2 hok2 => ?_⟩
    c0fg; refine hQ rc2 hrc2 fun h2 bval _ holds hHom htmap => ?_
    obtain ⟨hEL, hEO, hEW, hEA, hEB⟩ := hok2 h2
    rcases hgl with ⟨rfl, _⟩ | ⟨hBL, hBO, hBW, hBA⟩; · exact absurd hGL bvp_none_lt_absurd
    rcases heqN with ⟨rfl, _⟩ | ⟨_, _, _, hBB⟩; · exact absurd hEL bvp_none_lt_absurd
    obtain ⟨cw', _, _, _, hs0', _, _, hevComp⟩ :=
      (hHom.in2ConcatComp tid64.toNat htidD nr hnr har2).2 hopComp
    cases SmtSort.bv.inj (hs0Cw.symm.trans hs0')
    have hsTid1 : d.nodeSortExt tid64.toNat = .bv 1 := hw1 ▸ hsTidBv
    have hvz := artVmap_eval_var_bv hP.parsed hvmap hzLt hzOp hslotF.symm rfl hsTid1 bval holds
    rw [hevComp] at hvz
    have hvx := artTmap_get_bv htmap (Nat.lt_trans ha0Lt htidT) rfl hbxNe hs0Cw
    have hvy := artTmap_get_bv htmap (Nat.lt_trans ha1Lt htidT) rfl hbyNe hs1Cw
    have hbeq := (bvpEvalBool_gate hP.parsed hBL hBO hBW hBA.symm hBB.symm
      (bvpEvalBool_getLsbD hP.parsed hGL hGO hGW hGA hGB hvz)
      ((bvpEvalBool_pred hP.parsed hEL hEO hEW hEA hEB hvx hvy).1 rfl)).2.2.2 rfl
    refine bvpEvalBool_iff_congr hbeq ⟨fun _ => trivial, fun _ => ?_⟩
    unfold Bv.bvcomp
    by_cases hxy : bval cw nr.a0.toNat = bval cw nr.a1.toNat <;> simp [hxy]
  have runSigned (hopC : NodeOp) (hEqOp : nr.op = hopC.toUInt16)
      (packed : Val i64) (kn : Nat) (hkn : kn < 3)
      (hpW : (packed >>> 2).toNat = wNat) (hpK : (packed &&& 3#64).toNat = kn)
      (hevOp : ∀ x y : BitVec wNat,
        evalArtBvBinOp? hopC.toUInt16 x y =
          some (if kn = 0 then Bv.bvsdiv x y else if kn = 1 then Bv.bvsrem x y else Bv.bvsmod x y))
      {bx byN : Val i64} (hbx : bx = auxRd32 tmapBs (4 * nr.a0.toNat))
      (hby : byN = auxRd32 tmapBs (4 * nr.a1.toNat))
      (hbxNe : bx.toNat ≠ 0xFFFFFFFF) (hbyNe : byN.toNat ≠ 0xFFFFFFFF)
      {rc : Val i64} (hrc : rc = 0#64 ∨ rc = 1#64)
      (hok : rc = 1#64 → ∀ assign (vx vy vz : BitVec (packed >>> 2).toNat),
        BvpEvalBv nodes assign bx.toNat _ vx → BvpEvalBv nodes assign byN.toNat _ vy →
        BvpEvalBv nodes assign z.toNat _ vz →
        vz = (if (packed &&& 3#64).toNat = 0 then Bv.bvsdiv vx vy
              else if (packed &&& 3#64).toNat = 1 then Bv.bvsrem vx vy else Bv.bvsmod vx vy) →
        BvpEvalBool nodes assign cj.toNat True) :
      Q (rc, ()) m := by
    refine hQ rc hrc fun h1 bval _ holds hHom htmap => ?_
    obtain ⟨ha0Lt, ha1Lt, hs0Bv, hs1Bv, hev⟩ :=
      hHom.in2Bv tid64.toNat htidD nr wNat _ hnr har2 hsTidBv (hEqOp ▸ hevOp _ _)
    have hvz := artVmap_eval_var_bv hP.parsed hvmap hzLt hzOp hslotF.symm rfl hsTidBv bval holds
    have hvx := artTmap_get_bv htmap (Nat.lt_trans ha0Lt htidT) rfl (hbx ▸ hbxNe) hs0Bv
    have hvy := artTmap_get_bv htmap (Nat.lt_trans ha1Lt htidT) rfl (hby ▸ hbyNe) hs1Bv
    rw [← hbx] at hvx; rw [← hby] at hvy
    let assign := mkArtDagAssign d bval holds vmapBs nVmap
    have hc : ∀ (wn : Nat) (hw' : wn = wNat) (k' : Nat) (hk' : k' = kn),
        (∀ vx vy vz : BitVec wn, BvpEvalBv nodes assign bx.toNat wn vx →
          BvpEvalBv nodes assign byN.toNat wn vy → BvpEvalBv nodes assign z.toNat wn vz →
          vz = (if k' = 0 then Bv.bvsdiv vx vy else if k' = 1 then Bv.bvsrem vx vy
                else Bv.bvsmod vx vy) →
          BvpEvalBool nodes assign cj.toNat True) →
        BvpEvalBool nodes assign cj.toNat True := by
      rintro _ rfl _ rfl hg; exact hg _ _ _ hvx hvy hvz hev
    exact hc _ hpW _ hpK ((hok h1) assign)
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · have hopSdiv : nr.op = NodeOp.bvsdiv.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
    obtain ⟨ha0Lt, ha1Lt, _, _, _⟩ := hHom₀.in2Bv tid64.toNat htidD nr wNat _ hnr har2 hsTidBv
      (by rw [hopSdiv]; rfl)
    have hp0 := bv_shl2_or_props (wBv := wBv) (b := 0#64) (bn := 0) (by rw [hwEq]; omega)
      rfl (by decide)
    rw [BitVec.or_zero] at hp0
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
    jzr hret0, hbxNeB; have hbxNe : (auxRd32 tmapBs (4 * nr.a0.toNat)).toNat ≠ 0xFFFFFFFF :=
      fun h => jnz_ne hbxNeB (BitVec.eq_of_toNat_eq h)
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a1) (Nat.lt_trans ha1Lt htidT) ?_
    jzr hret0, hbyNeB; have hbyNe : (auxRd32 tmapBs (4 * nr.a1.toNat)).toNat ≠ 0xFFFFFFFF :=
      fun h => jnz_ne hbyNeB (BitVec.eq_of_toNat_eq h)
    c0call hSgn; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
      hP.progFit.2, by rw [hp0.1, hwEq]; exact hwPos, by rw [hp0.1, hwEq]; omega,
      by rw [hp0.2]; decide, hmProg, fun rc hrc hok => by
        c0fg; exact runSigned .bvsdiv hopSdiv _ 0 (by decide) (hp0.1.trans hwEq) hp0.2
          (fun _ _ => rfl) rfl rfl hbxNe hbyNe hrc hok⟩
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · have hopSrem : nr.op = NodeOp.bvsrem.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
    obtain ⟨ha0Lt, ha1Lt, _, _, _⟩ := hHom₀.in2Bv tid64.toNat htidD nr wNat _ hnr har2 hsTidBv
      (by rw [hopSrem]; rfl)
    have hp1 := bv_shl2_or_props (wBv := wBv) (b := (1 : Val i64)) (bn := 1) (by rw [hwEq]; omega)
      rfl (by decide)
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
    jzr hret0, hbxNeB; have hbxNe : (auxRd32 tmapBs (4 * nr.a0.toNat)).toNat ≠ 0xFFFFFFFF :=
      fun h => jnz_ne hbxNeB (BitVec.eq_of_toNat_eq h)
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a1) (Nat.lt_trans ha1Lt htidT) ?_
    jzr hret0, hbyNeB; have hbyNe : (auxRd32 tmapBs (4 * nr.a1.toNat)).toNat ≠ 0xFFFFFFFF :=
      fun h => jnz_ne hbyNeB (BitVec.eq_of_toNat_eq h)
    c0call hSgn; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
      hP.progFit.2, by rw [hp1.1, hwEq]; exact hwPos, by rw [hp1.1, hwEq]; omega,
      by rw [hp1.2]; decide, hmProg, fun rc hrc hok => by
        c0fg; exact runSigned .bvsrem hopSrem _ 1 (by decide) (hp1.1.trans hwEq) hp1.2
          (fun _ _ => rfl) rfl rfl hbxNe hbyNe hrc hok⟩
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => by c0fg; exact hret0)
  have hopSmod : nr.op = NodeOp.bvsmod.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
  obtain ⟨ha0Lt, ha1Lt, _, _, _⟩ := hHom₀.in2Bv tid64.toNat htidD nr wNat _ hnr har2 hsTidBv
    (by rw [hopSmod]; rfl)
  have hp2 := bv_shl2_or_props (wBv := wBv) (b := (2 : Val i64)) (bn := 2) (by rw [hwEq]; omega)
    rfl (by decide)
  c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
    (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
  jzr hret0, hbxNeB; have hbxNe : (auxRd32 tmapBs (4 * nr.a0.toNat)).toNat ≠ 0xFFFFFFFF :=
    fun h => jnz_ne hbxNeB (BitVec.eq_of_toNat_eq h)
  c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
    (UInt32.toNat_toBitVec nr.a1) (Nat.lt_trans ha1Lt htidT) ?_
  jzr hret0, hbyNeB; have hbyNe : (auxRd32 tmapBs (4 * nr.a1.toNat)).toNat ≠ 0xFFFFFFFF :=
    fun h => jnz_ne hbyNeB (BitVec.eq_of_toNat_eq h)
  c0call hSgn; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
    hP.progFit.2, by rw [hp2.1, hwEq]; exact hwPos, by rw [hp2.1, hwEq]; omega,
    by rw [hp2.2]; decide, hmProg, fun rc hrc hok => by
      c0fg; exact runSigned .bvsmod hopSmod _ 2 (by decide) (hp2.1.trans hwEq) hp2.2
        (fun _ _ => rfl) rfl rfl hbxNe hbyNe hrc hok⟩

public theorem cpc_bvp_justify_conj_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hMU : Γ.Has "cpc_bvp_match_un" cpcBvpMatchUnSpec)
    (hDef : Γ.Has "cpc_bvp_check_def_conj" cpcBvpCheckDefConjSpec) :
    ∀ xs m Q X, cpcBvpJustifyConjSpec xs m Q X →
      Func.wp Γ cpc_bvp_justify_conj_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, progPtr, tailPtr, cj, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
     progBytes, tailBytes, vars, cwords, nodes, prog, nVmap, nTmap, F,
     hstepPtr, hact, hp, hprog60, hprogFit, ⟨Rp, hmProg⟩,
     htailLen, htail60, htailFit, hnvTail, hntTail, hntLe, hvmap, ⟨Rt, hmTail⟩, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, hfactLen, _, _, _, hstepLt, hsAt,
    hposEnc, _, _, hresPrems⟩
  have hinv := rawDagCtx_inv hctx; have hdag := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    have ht := hdagC.2.2.2.2; rw [← hinv.2.2.1, ← hinv.2.2.2.1] at ht
    exact Nat.lt_trans ht (by decide)
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  have hstepLeFact : stepIdx ≤ ws.fact.length := by
    rw [hfactLen]; exact Nat.le_trans (Nat.le_of_lt hstepLt) hwp.2.2.2.2.1
  have hstepLtA : stepIdx < c.steps.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hstepLt
  have hsEq : c.steps[stepIdx]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    simpa [hsEq, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEncCons with
    ⟨_, _, hsPremSz, _, _, hstepBnd, _, hhdrMatch, hpremAt, _, _⟩
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with ⟨_, _, _, hconclW, hnPremW, _⟩
  have hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat := by rw [hnPremW]; rfl
  have hconclEq : sh.concl.toNat = s.header.concl.toNat := by rw [hconclW]; rfl
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  have hstFact : ws.state.fact_off = BitVec.ofNat 64 wl.factOff := by rw [hstEq]; rfl
  obtain ⟨Rst0, hmSt0⟩ := cpcWork_state_sep_art hm
  obtain ⟨Rfact0, hmFact0⟩ := cpcWork_fact_sep_art hm
  have hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hmSh0 := bytes_focus_stepHdr (off := stepOff + 4 * pos) (by omega) (by omega) hmCert0
  obtain ⟨hvLen, htmapLen, hvFit, htmapFit, ⟨Rv, hmVmap⟩, ⟨Rtm, hmTmap⟩⟩ :=
    tail_split_vmap_tmap_art htailLen htail60 htailFit hmTail
  unfold Func.wp cpc_bvp_justify_conj_body
  jzr hret0, hcjNeB; have hcjNe : cj.toNat ≠ 0xFFFFFFFF := fun h =>
    jnz_ne hcjNeB (BitVec.eq_of_toNat_eq h)
  c0call hMU; refine ⟨progBytes, Rp, hp.valid, hprog60, hprogFit, hmProg, fun rcB _ hokB => ?_⟩
  c0s; refine wp_jnz_split'
    (fun hrcBB => by
      c0fg; refine hQ 1#64 (Or.inr rfl) fun _ _ bval _ holds _ _ _ _ => ?_
      obtain ⟨hL, hO, hW, hA⟩ := hokB (jnz_eq_t hrcBB)
      exact (bvpEvalBool_bconst hp hL hO hW hA
        (mkArtDagAssign ⟨p, c⟩ bval holds (sliceBytes tailBytes 16 (4 * nVmap)) nVmap)).1 rfl)
    (fun _ => ?_)
  c0call hAux32; refine ⟨tailPtr, tailBytes, 0, Rt, by simp, htailFit, by simp; omega, hmTail, ?_⟩
  c0call hAux32; refine ⟨tailPtr, tailBytes, 0, Rt, by simp, htailFit, by simp; omega, hmTail, ?_⟩
  have hnvmEq : auxRd32 tailBytes (0 + (0 : Val i64).toNat) = BitVec.ofNat 64 nVmap :=
    BitVec.eq_of_toNat_eq (by
      change (auxRd32 tailBytes 0).toNat = (BitVec.ofNat 64 nVmap).toNat
      rw [hnvTail, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hntmNat : (auxRd32 tailBytes (0 + (4 : Val i64).toNat)).toNat = nTmap := by
    simpa using hntTail
  rw [hnvmEq]
  c0s; refine wp_load_bytes_off 4 rfl (by decide) hmSh0 (congrArg (· + 4#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  c0s; refine art_wp_join_grp_mem (ts := []) (fun () => True)
    (fun ⟨⟩ _ => ?_)
    (fun _ hJconcl => by
      c0s; refine wp_jnz_split' (fun hconclLtB => ?_) (fun _ => by c0fg; exact hJconcl () trivial)
      have hconclLt : sh.concl.toNat < nTmap := by
        have := jnz_lt_of_ult_t hconclLtB; rwa [bv32_setWidth64_toNat, hntmNat] at this
      c0s; refine wp_tmap_rd32 hAux32 htmapLen htmapFit hmTmap rfl rfl hconclLt ?_
      let bc := auxRd32 (sliceBytes tailBytes (16 + 4 * nVmap) (4 * nTmap)) (4 * sh.concl.toNat)
      c0call hMU; refine ⟨progBytes, Rp, hp.valid, hprog60, hprogFit, hmProg,
        fun rcN _ hokN => ?_⟩
      c0s; refine wp_jnz_split' (fun hrcNB => ?_) (fun _ => by c0fg; exact hJconcl () trivial)
      c0fg; refine hQ 1#64 (Or.inr rfl) fun _ _ bval _ holds _ htmap _ hnotConcl => ?_
      obtain ⟨hNL, hNO, hNW, hNA⟩ := hokN (jnz_eq_t hrcNB)
      have hbcNe : bc.toNat ≠ 0xFFFFFFFF :=
        child_ne_none_of_lt hNL (hNA ▸ (bvp_child_lt_nid hp.valid hNL).2.2.1 hNO)
      exact bvpDagMatches_bnot_true hp (htmap.2.2 sh.concl.toNat hconclLt hbcNe)
        hNL hNO hNW hNA (hconclEq.symm ▸ hnotConcl))
  c0s; refine wp_load_bytes_off 8 rfl (by decide) hmSh0 (congrArg (· + 8#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  c0s; refine wp_load_state_u64 48 hmSt0 (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_fact_off ?_
  rw [hstFact]; c0s
  refine wp_loop_inv (ts := [i64])
    (fun (pIdx, ()) ml => ml = m ∧ pIdx.toNat ≤ sh.n_prem.toNat)
    (fun (pIdx, ()) _ => sh.n_prem.toNat - pIdx.toNat)
    (fun _ hJ0 => by c0fg; exact hJ0 (0#64, ()) m ⟨rfl, Nat.zero_le _⟩)
    (fun _ ⟨pIdx, ⟨⟩⟩ ml ⟨hml, hpLe⟩ ihP => ?_)
  subst ml; (try dsimp only [Blocks.get_here]); c0s
  refine wp_jnz_split' (fun hpLtB => ?_) (fun _ => ?_)
  · have hpLt : pIdx.toNat < sh.n_prem.toNat := by
      have := jnz_lt_of_ult_t hpLtB; rwa [bv32_setWidth64_toNat] at this
    have hpLtSz : pIdx.toNat < s.prems.size := by omega
    have h4pNat : ((4 : Val i64) + pIdx).toNat = 4 + pIdx.toNat := by
      have := sh.n_prem.isLt
      rw [BitVec.toNat_add, show (4 : Val i64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
    c0call hRd32; refine ⟨certPtr, cert, stepOff / 4 + pos, _,
      by rw [hstepPtr]; congr 1; congr 1; omega, hcertFit, by rw [h4pNat]; omega, hmCert0, ?_⟩
    rw [h4pNat]
    let pid := BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + pos + (4 + pIdx.toNat)))
    have hpidEq : UInt32.ofBitVec pid = s.prems[pIdx.toNat]'hpLtSz := by
      rw [hpremAt pIdx.toNat hpLtSz, show stepOff / 4 + pos + 4 + pIdx.toNat =
        stepOff / 4 + pos + (4 + pIdx.toNat) by omega]
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_ofBitVec, UInt32.toNat_ofNat', BitVec.toNat_ofNat]
    have hpidMem : UInt32.ofBitVec pid ∈ s.prems.toList := by
      rw [hpidEq]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hpLtSz)
    rcases art_rawResolvePrems?_mem hstepLeFact hresPrems hpidMem with ⟨hpidLtF, _, hftidMem⟩
    c0s; refine wp_load_u32_arr_art _ pid.toNat hpidLtF hmFact0
      (by dsimp only [Arg.val]; exact u32_idx_addr _ pid) ?_
    let ftid := ws.fact[pid.toNat]'hpidLtF
    have hp1Nat : (pIdx + (1 : Val i64)).toNat = pIdx.toNat + 1 := by
      have := sh.n_prem.isLt
      rw [BitVec.toNat_add, show (1 : Val i64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    c0s; refine art_wp_join_grp_mem (ts := []) (fun () => True)
      (fun ⟨⟩ _ => by
        c0fg; exact ihP (pIdx + (1 : Val i64), ()) m (by dsimp only; omega) ⟨rfl, by omega⟩)
      (fun _ hJnext => ?_)
    c0s; refine wp_jnz_split' (fun hftLtB => ?_) (fun _ => by c0fg; exact hJnext () trivial)
    have hftLt : ftid.toNat < nTmap := by
      have := jnz_lt_of_ult_t hftLtB; rwa [bv32_setWidth64_toNat, hntmNat] at this
    c0s; refine wp_tmap_rd32 hAux32 htmapLen htmapFit hmTmap rfl rfl hftLt ?_
    c0s; refine wp_jnz_split' (fun hftCjB => ?_) (fun _ => by c0fg; exact hJnext () trivial)
    c0fg; refine hQ 1#64 (Or.inr rfl) fun _ ⟨eBool, heBool⟩ bval _ holds _ htmap hprems _ => ?_
    have hftCj := congrArg BitVec.toNat (jnz_eq_t hftCjB)
    have hmFt := htmap.2.2 ftid.toNat hftLt (hftCj.symm ▸ hcjNe)
    rw [hftCj] at hmFt
    rcases hmFt.2 with ⟨_, _, _, hgetBv, _⟩ | ⟨_, hbb⟩
    · rw [heBool] at hgetBv; cases hgetBv
    · exact bvpEvalBool_iff_congr hbb
        ⟨fun _ => trivial, fun _ => by simpa [UInt32.toNat_ofBitVec] using hprems _ hftidMem⟩
  · have hP : ArtDagProgCtx workPtr progPtr
        ((tailPtr + (16 : Val i64)) + BitVec.ofNat 64 nVmap * (4 : Val i64))
        ⟨p, c⟩ progBytes (sliceBytes tailBytes (16 + 4 * nVmap) (4 * nTmap))
        vars cwords nodes prog
        (auxRd32 tailBytes (0 + (4 : Val i64).toNat)).toNat m :=
      { dag := ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, rom,
          allSorts, allSyms, allNodes, ws, F, hctx, hworkFit, hwlLe, hstEq, hm⟩
        parsed := hp
        progFit := ⟨hprog60, hprogFit⟩
        progMem := ⟨Rp, hmProg⟩
        tmapBound := ⟨hntmNat.symm ▸ hntLe, hntmNat.symm ▸ htmapLen, htmapFit⟩
        tmapMem := ⟨Rtm, hmTmap⟩ }
    c0call hDef; refine ⟨⟨p, c⟩, progBytes, _, _, vars, cwords, nodes, prog, nVmap,
      hP, hvmap, hvLen, hvFit, ⟨Rv, hmVmap⟩, fun rc hrc hok => ?_⟩
    c0fg; refine hQ rc hrc fun h1 _ bval ival holds hHom htmap _ _ =>
      hok h1 bval ival holds hHom (hntmNat.symm ▸ htmap)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
