/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Art2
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
# Shared `StepOp.subArt` (`0x0088`) WP Proofs Part 3 (`Cpc.CheckCore.Proofs.Sub.Art3`)

FrameCalc WP soundness proofs (`set_option framecalc.check true`, `<= std3`, `0` sorry,
`0` `maxHeartbeats` overrides) for C0 functions `18..22` in `Cpc.CheckCore.Src.SubArt`:
- `cpc_bvp_check_int_slt` (`18`)
- `cpc_bvp_check_int_cmp` (`19`)
- `cpc_bvp_check_bool_core` (`20`)
- `cpc_bvp_check_bv_slt_node` (`21`)
- `cpc_bvp_check_bv_pred` (`22`)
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
local macro "jzr_ " e:term:max : tactic =>
  `(tactic| ((try c0_hstraight); refine wp_jnz_split' (fun _ => by c0fg; exact $e) fun _ => ?_))

/-! ## 1. `ArtDagTmapValid` Monotonicity & Comparison Helpers (`<= std3`) -/

private theorem artTmap_mono {d : DagView} {bval : (w : Nat) → Nat → BitVec w}
    {holds : Nat → Prop} {assign : BVExpr.Assignment} {nodes : BinTree ProgNode}
    {tmapBs : List UInt8} {u1 u2 : Nat} (hle : u1 ≤ u2)
    (ht : ArtDagTmapValid d bval holds assign nodes tmapBs u2) :
    ArtDagTmapValid d bval holds assign nodes tmapBs u1 :=
  ⟨Nat.le_trans hle ht.1, Nat.le_trans (Nat.mul_le_mul_left 4 hle) ht.2.1,
   fun k hk => ht.2.2 k (Nat.lt_of_lt_of_le hk hle)⟩

private theorem bv_ule_iff_not_ult {w : Nat} (x y : BitVec w) :
    Bv.bvule x y ↔ ¬ Bv.bvult y x := by
  unfold Bv.bvule Bv.bvult BitVec.ule BitVec.ult
  simp

private theorem bv_sle_iff_not_slt {w : Nat} (x y : BitVec w) :
    Bv.bvsle x y ↔ ¬ Bv.bvslt y x := by
  unfold Bv.bvsle Bv.bvslt
  rw [BitVec.sle_iff_toInt_le, BitVec.slt_iff_toInt_lt]
  omega

/-! ## 2. WP Proofs for `cpc_bvp_check_int_slt` (`18`) & `cpc_bvp_check_int_cmp` (`19`) -/

public theorem cpc_bvp_check_int_slt_wp (Γ : Env)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hNoff : Γ.Has "cpc_bvp_node_off" cpcBvpNodeOffSpec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hCS : Γ.Has "cpc_bvp_check_const_special" cpcBvpCheckConstSpecialSpec)
    (hIntProj : Γ.Has "cpc_bvp_check_int_proj" cpcBvpCheckIntProjSpec) :
    ∀ xs m Q X, cpcBvpCheckIntSltSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_int_slt_body xs m Q X := by
  rintro ⟨workPtr, progPtr, tmapPtr, cmpNid, t0, t1, ⟨⟩⟩ m Q X
    ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, bound,
     hP, hbndLe, ht0B, ht1B, hs0Int, hs1Int, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨Rp, hmProg⟩ := hP.progMem
  obtain ⟨h32, htot, _, _, _⟩ := bvp_valid_bounds hP.parsed.valid
  unfold Func.wp cpc_bvp_check_int_slt_body
  c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
    hmProg, fun fx hfx => ?_⟩
  c0call hAux32; refine ⟨progPtr, progBytes, 0, Rp, by simp, hP.progFit.2, by simp; omega,
    hmProg, ?_⟩
  have hnnHdr : (auxRd32 progBytes (0 + (12 : Val i64).toNat)).toNat = u32At progBytes 3 :=
    bvp_aux_hdr progBytes 3
  jzr hret0, hfxLtB
  have hfxLt : fx.toNat < u32At progBytes 3 := by
    have := jnz_lt_of_ule_f hfxLtB; rwa [hnnHdr] at this
  rcases hfx with ⟨rfl, _⟩ | ⟨hCL, hCO, hCW, hCA⟩
  · exact absurd hfxLt bvp_none_lt_absurd
  c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
    hmProg, fun fy hfy => ?_⟩
  c0call hAux32; refine ⟨progPtr, progBytes, 0, Rp, by simp, hP.progFit.2, by simp; omega,
    hmProg, ?_⟩
  jzr hret0, hfyLtB
  have hfyLt : fy.toNat < u32At progBytes 3 := by
    have := jnz_lt_of_ule_f hfyLtB; rwa [hnnHdr] at this
  rcases hfy with ⟨rfl, _⟩ | ⟨_, _, _, hCB⟩
  · exact absurd hfyLt bvp_none_lt_absurd
  c0call hNoff; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hfxLt,
    hmProg, fun noff hnoff => ?_⟩
  have hb1 := bvp_node_in_bounds hP.parsed.valid hfxLt (f := 1) (by decide)
  have hnoff4 : (noff + (4 : Val i64)).toNat = bvpNodeByteOff progBytes fx.toNat + 4 * 1 := by
    rw [BitVec.toNat_add, hnoff, show (4 : Val i64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  c0call hAux32; refine ⟨progPtr, progBytes, 0, Rp, by simp, hP.progFit.2,
    by rw [Nat.zero_add, hnoff4]; exact hb1, hmProg, ?_⟩
  let wBv := auxRd32 progBytes (0 + (noff + (4 : Val i64)).toNat)
  have hw32 : wBv.toNat < 2 ^ 32 := auxRd32_lt _ _
  c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
    hmProg, fun b0 hb0 => ?_⟩
  c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
    hmProg, fun im0 him0 => ?_⟩
  c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
    hmProg, fun b1 hb1 => ?_⟩
  c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
    hmProg, fun im1 him1 => ?_⟩
  c0call hCS; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
    hP.progFit.2, hmProg, fun rc0 hrc0 hok0 => ?_⟩
  jzr hret0, hrc0B; obtain ⟨him0Lt, hwPos, him0Ev⟩ := hok0 (hrc0.resolve_left (jnz_ne hrc0B))
  c0call hCS; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
    hP.progFit.2, hmProg, fun rc1 hrc1 hok1 => ?_⟩
  jzr hret0, hrc1B; obtain ⟨him1Lt, _, him1Ev⟩ := hok1 (hrc1.resolve_left (jnz_ne hrc1B))
  rcases him0 with ⟨rfl, _⟩ | ⟨hXL, hXO, hXW, hXB⟩
  · exact absurd him0Lt bvp_none_lt_absurd
  rcases hb0 with ⟨_, hNot0⟩ | ⟨_, _, _, hXA⟩
  · exact absurd ⟨hXL, hXO, hXW⟩ hNot0
  rcases him1 with ⟨rfl, _⟩ | ⟨hYL, hYO, hYW, hYB⟩
  · exact absurd him1Lt bvp_none_lt_absurd
  rcases hb1 with ⟨_, hNot1⟩ | ⟨_, _, _, hYA⟩
  · exact absurd ⟨hYL, hYO, hYW⟩ hNot1
  have hshW := bv_shl1_props (d := wBv) (by omega)
  c0call hIntProj; refine ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, hP,
    Nat.lt_of_lt_of_le ht0B hbndLe, hs0Int,
    by change (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat < 2 ^ 32
       rw [hshW.2.2.1]; exact hw32,
    fun rc2 hrc2 hok2 => ?_⟩
  jzr hret0, hrc2B; have hp0 := (hok2 (hrc2.resolve_left (jnz_ne hrc2B))).2
  c0call hIntProj; refine ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, hP,
    Nat.lt_of_lt_of_le ht1B hbndLe, hs1Int,
    by change (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat < 2 ^ 32
       rw [hshW.2.2.1]; exact hw32,
    fun rc3 hrc3 hok3 => ?_⟩
  c0fg; refine hQ rc3 hrc3 fun h3 => ⟨hCL, fun bval ival holds assign hHom htmap => ?_⟩
  have ⟨hev0, hsafe0⟩ := hp0 bval ival holds assign hHom (artTmap_mono (Nat.le_of_lt ht0B) htmap)
  have ⟨hev1, hsafe1⟩ := (hok3 h3).2 bval ival holds assign hHom
    (artTmap_mono (Nat.le_of_lt ht1B) htmap)
  have h0' : BvpEvalBv nodes assign b0.toNat wBv.toNat (BitVec.ofInt wBv.toNat (ival t0.toNat)) ∧
      (BitVec.ofInt wBv.toNat (ival t0.toNat)).toInt = ival t0.toNat := by
    have hs0 := hsafe0 hshW.2.2.2
    have hcast : ∀ (w' : Nat) (hw' : w' = wBv.toNat),
        BvpEvalBv nodes assign b0.toNat w' (BitVec.ofInt w' (ival t0.toNat)) →
        (BitVec.ofInt w' (ival t0.toNat)).toInt = ival t0.toNat →
        BvpEvalBv nodes assign b0.toNat wBv.toNat (BitVec.ofInt wBv.toNat (ival t0.toNat)) ∧
        (BitVec.ofInt wBv.toNat (ival t0.toNat)).toInt = ival t0.toNat := by
      rintro _ rfl h1 h2; exact ⟨h1, h2⟩
    exact hcast _ hshW.2.2.1 hev0 hs0
  have h1' : BvpEvalBv nodes assign b1.toNat wBv.toNat (BitVec.ofInt wBv.toNat (ival t1.toNat)) ∧
      (BitVec.ofInt wBv.toNat (ival t1.toNat)).toInt = ival t1.toNat := by
    have hs1 := hsafe1 hshW.2.2.2
    have hcast : ∀ (w' : Nat) (hw' : w' = wBv.toNat),
        BvpEvalBv nodes assign b1.toNat w' (BitVec.ofInt w' (ival t1.toNat)) →
        (BitVec.ofInt w' (ival t1.toNat)).toInt = ival t1.toNat →
        BvpEvalBv nodes assign b1.toNat wBv.toNat (BitVec.ofInt wBv.toNat (ival t1.toNat)) ∧
        (BitVec.ofInt wBv.toNat (ival t1.toNat)).toInt = ival t1.toNat := by
      rintro _ rfl h1 h2; exact ⟨h1, h2⟩
    exact hcast _ hshW.2.2.1 hev1 hs1
  have him0' : BvpEvalBv nodes assign im0.toNat wBv.toNat (BitVec.intMin wBv.toNat) := by
    have h := him0Ev assign; simp only [show (1 : Val i64) ≠ 0#64 by decide, ↓reduceIte] at h
    exact h
  have him1' : BvpEvalBv nodes assign im1.toNat wBv.toNat (BitVec.intMin wBv.toNat) := by
    have h := him1Ev assign; simp only [show (1 : Val i64) ≠ 0#64 by decide, ↓reduceIte] at h
    exact h
  have hfxEv := (bvpEvalBv_bin hP.parsed hXL hXO hXW hXA.symm hXB.symm h0'.1 him0').2.2.1 rfl
  have hfyEv := (bvpEvalBv_bin hP.parsed hYL hYO hYW hYA.symm hYB.symm h1'.1 him1').2.2.1 rfl
  have hult := (bvpEvalBool_pred hP.parsed hCL hCO hCW hCA.symm hCB.symm hfxEv hfyEv).2 rfl
  exact bvpEval_int_slt_of_bv (bvpEval_bv_slt hwPos hult) h0'.2 h1'.2

public theorem cpc_bvp_check_int_cmp_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hNoff : Γ.Has "cpc_bvp_node_off" cpcBvpNodeOffSpec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hIntProj : Γ.Has "cpc_bvp_check_int_proj" cpcBvpCheckIntProjSpec)
    (hIntSlt : Γ.Has "cpc_bvp_check_int_slt" cpcBvpCheckIntSltSpec) :
    ∀ xs m Q X, cpcBvpCheckIntCmpSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_int_cmp_body xs m Q X := by
  rintro ⟨workPtr, progPtr, tmapPtr, tid, bvpNid, ⟨⟩⟩ m Q X
    ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, nr,
     hP, htidT, hsTid, hnr, hEqInt, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, rom,
    allSorts, allSyms, allNodes, ws, F, hctx, _, _, hstEq, hmFull⟩ := hP.dag
  obtain ⟨bval₀, ival₀, holds₀, hHom₀⟩ := artDagHom_exists_of_rawDagCtx hctx
  obtain ⟨hdag, hnbEq, _, hstIn0, hstCert, _, ⟨Rst, hmSt⟩, ⟨Rdag, hmDag⟩, _⟩ :=
    artDag_setup hctx hstEq hmFull
  obtain ⟨Rp, hmProg⟩ := hP.progMem
  obtain ⟨h32, _, _, _, _⟩ := bvp_valid_bounds hP.parsed.valid
  have htidD : tid.toNat < d.nNodes := Nat.lt_of_lt_of_le htidT hP.tmapBound.1
  have hnb := nodeRec_bounds_of_rawDagCtx hctx htidD hnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, _, _, _, _⟩
  unfold Func.wp cpc_bvp_check_int_cmp_body; c0s
  refine wp_st_in0 hmSt rfl hstIn0 ?_; c0s
  refine wp_st_cert hmSt rfl hstCert ?_; c0s
  refine wp_dag_naddr hAddr hdag hmDag rfl rfl (hnbEq.symm ▸ htidD) fun ⟨Rn, hmNode⟩ => ?_
  dsimp only [Arg.val] at hmNode ⊢; c0s
  refine wp_nr_a0 hmNode rfl ?_; rw [ha0Eq]; c0s
  refine wp_nr_a1 hmNode rfl ?_; rw [ha1Eq]; c0s
  refine wp_nr_opar hmNode rfl ?_; c0s
  refine wp_nr_opar hmNode rfl ?_; c0s
  jzr hret0, har2B
  have har2 : nr.ar = .inline2 := arity_eq_of_bv32 harEq (jnz_eq har2B) rfl
  c0s; refine wp_jnz_split' (fun hopEqB => ?_) (fun _ => ?_)
  · have hopEqOp : nr.op = NodeOp.eq.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopEqB) rfl
    have hs0Int : d.nodeSortExt nr.a0.toNat = .int := hEqInt har2 hopEqOp
    obtain ⟨ha0Lt, ha1Lt, hsEq, _, _, _⟩ :=
      (hHom₀.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.2.1 hopEqOp
    have hs1Int : d.nodeSortExt nr.a1.toNat = .int := hsEq.symm.trans hs0Int
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun lhs hlhs => ?_⟩
    c0call hAux32; refine ⟨progPtr, progBytes, 0, Rp, by simp, hP.progFit.2, by simp; omega,
      hmProg, ?_⟩
    have hnnHdr : (auxRd32 progBytes (0 + (12 : Val i64).toNat)).toNat = u32At progBytes 3 :=
      bvp_aux_hdr progBytes 3
    jzr hret0, hlhsLtB
    have hlhsLt : lhs.toNat < u32At progBytes 3 := by
      have := jnz_lt_of_ule_f hlhsLtB; rwa [hnnHdr] at this
    rcases hlhs with ⟨rfl, _⟩ | ⟨hEL, hEO, hEW, hEA⟩
    · exact absurd hlhsLt bvp_none_lt_absurd
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun rhs hrhs => ?_⟩
    jzr hret0, hrhsNeB
    rcases hrhs with ⟨rfl, _⟩ | ⟨_, _, _, hEB⟩
    · exact absurd rfl (jnz_ne hrhsNeB)
    c0call hNoff; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hlhsLt,
      hmProg, fun noff hnoff => ?_⟩
    have hb1 := bvp_node_in_bounds hP.parsed.valid hlhsLt (f := 1) (by decide)
    have hnoff4 : (noff + (4 : Val i64)).toNat = bvpNodeByteOff progBytes lhs.toNat + 4 * 1 := by
      rw [BitVec.toNat_add, hnoff, show (4 : Val i64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    c0call hAux32; refine ⟨progPtr, progBytes, 0, Rp, by simp, hP.progFit.2,
      by rw [Nat.zero_add, hnoff4]; exact hb1, hmProg, ?_⟩
    let wBv := auxRd32 progBytes (0 + (noff + (4 : Val i64)).toNat)
    have hw32 : wBv.toNat < 2 ^ 32 := auxRd32_lt _ _
    have hshW := bv_shl1_props (d := wBv) (by omega)
    c0call hIntProj; refine ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, hP,
      by rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha0Lt htidT,
      by rw [UInt32.toNat_toBitVec]; exact hs0Int,
      by change (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat < 2 ^ 32
         rw [hshW.2.2.1]; exact hw32,
      fun rc1 hrc1 hok1 => ?_⟩
    jzr hret0, hrc1B; have hp0 := (hok1 (hrc1.resolve_left (jnz_ne hrc1B))).2
    c0call hIntProj; refine ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, hP,
      by rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha1Lt htidT,
      by rw [UInt32.toNat_toBitVec]; exact hs1Int,
      by change (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat < 2 ^ 32
         rw [hshW.2.2.1]; exact hw32,
      fun rc2 hrc2 hok2 => ?_⟩
    c0fg; refine hQ rc2 hrc2 fun h2 bval ival holds assign hHom htmap =>
      ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
    have ha0Lt' : nr.a0.toBitVec.toNat < tid.toNat := by rw [UInt32.toNat_toBitVec]; exact ha0Lt
    have ha1Lt' : nr.a1.toBitVec.toNat < tid.toNat := by rw [UInt32.toNat_toBitVec]; exact ha1Lt
    have ⟨hev0, hsafe0⟩ := hp0 bval ival holds assign hHom
      (artTmap_mono (Nat.le_of_lt ha0Lt') htmap)
    have ⟨hev1, hsafe1⟩ := (hok2 h2).2 bval ival holds assign hHom
      (artTmap_mono (Nat.le_of_lt ha1Lt') htmap)
    rw [UInt32.toNat_toBitVec] at hev0 hsafe0 hev1 hsafe1
    have h0' : BvpEvalBv nodes assign lhs.toNat wBv.toNat
        (BitVec.ofInt wBv.toNat (ival nr.a0.toNat)) ∧
        (BitVec.ofInt wBv.toNat (ival nr.a0.toNat)).toInt = ival nr.a0.toNat := by
      have hs := hsafe0 hshW.2.2.2
      have hcast : ∀ (w' : Nat) (hw' : w' = wBv.toNat),
          BvpEvalBv nodes assign lhs.toNat w' (BitVec.ofInt w' (ival nr.a0.toNat)) →
          (BitVec.ofInt w' (ival nr.a0.toNat)).toInt = ival nr.a0.toNat →
          BvpEvalBv nodes assign lhs.toNat wBv.toNat
            (BitVec.ofInt wBv.toNat (ival nr.a0.toNat)) ∧
          (BitVec.ofInt wBv.toNat (ival nr.a0.toNat)).toInt = ival nr.a0.toNat := by
        rintro _ rfl h1 h2'; exact ⟨h1, h2'⟩
      exact hcast _ hshW.2.2.1 hev0 hs
    have h1' : BvpEvalBv nodes assign rhs.toNat wBv.toNat
        (BitVec.ofInt wBv.toNat (ival nr.a1.toNat)) ∧
        (BitVec.ofInt wBv.toNat (ival nr.a1.toNat)).toInt = ival nr.a1.toNat := by
      have hs := hsafe1 hshW.2.2.2
      have hcast : ∀ (w' : Nat) (hw' : w' = wBv.toNat),
          BvpEvalBv nodes assign rhs.toNat w' (BitVec.ofInt w' (ival nr.a1.toNat)) →
          (BitVec.ofInt w' (ival nr.a1.toNat)).toInt = ival nr.a1.toNat →
          BvpEvalBv nodes assign rhs.toNat wBv.toNat
            (BitVec.ofInt wBv.toNat (ival nr.a1.toNat)) ∧
          (BitVec.ofInt wBv.toNat (ival nr.a1.toNat)).toInt = ival nr.a1.toNat := by
        rintro _ rfl h1 h2'; exact ⟨h1, h2'⟩
      exact hcast _ hshW.2.2.1 hev1 hs
    have heqEv := (bvpEvalBool_pred hP.parsed hEL hEO hEW hEA.symm hEB.symm h0'.1 h1'.1).1 rfl
    have hintEq := bvpEval_int_eq_of_bv heqEv h0'.2 h1'.2
    have hiff := ((hHom.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.2.1 hopEqOp).2.2.2.1 hs0Int
    exact bvpEvalBool_iff_congr hintEq hiff.symm
  c0s; refine wp_jnz_split' (fun hopLtB => ?_) (fun _ => ?_)
  · have hopLt : nr.op = NodeOp.intLt.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopLtB) rfl
    obtain ⟨ha0Lt, ha1Lt, hs0, hs1, _⟩ :=
      (hHom₀.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.2.2.2.1
        (by unfold IsIntCmpOp; rw [hopLt]; decide) (by rw [hopLt]; decide)
    c0call hIntSlt; refine ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, tid.toNat,
      hP, Nat.le_of_lt htidT,
      by rw [UInt32.toNat_toBitVec]; exact ha0Lt,
      by rw [UInt32.toNat_toBitVec]; exact ha1Lt,
      by rw [UInt32.toNat_toBitVec]; exact hs0,
      by rw [UInt32.toNat_toBitVec]; exact hs1,
      fun rc hrc hok => ?_⟩
    c0fg; refine hQ rc hrc fun h1 bval ival holds assign hHom htmap =>
      ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
    have hslt := (hok h1).2 bval ival holds assign hHom htmap
    rw [UInt32.toNat_toBitVec, UInt32.toNat_toBitVec] at hslt
    have hiff := ((hHom.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.2.2.2.1
      (by unfold IsIntCmpOp; rw [hopLt]; decide) (by rw [hopLt]; decide)).2.2.2.2.2.1 hopLt
    exact bvpEvalBool_iff_congr hslt hiff.symm
  c0s; refine wp_jnz_split' (fun hopGtB => ?_) (fun _ => ?_)
  · have hopGt : nr.op = NodeOp.intGt.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopGtB) rfl
    obtain ⟨ha0Lt, ha1Lt, hs0, hs1, _⟩ :=
      (hHom₀.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.2.2.2.1
        (by unfold IsIntCmpOp; rw [hopGt]; decide) (by rw [hopGt]; decide)
    c0call hIntSlt; refine ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, tid.toNat,
      hP, Nat.le_of_lt htidT,
      by rw [UInt32.toNat_toBitVec]; exact ha1Lt,
      by rw [UInt32.toNat_toBitVec]; exact ha0Lt,
      by rw [UInt32.toNat_toBitVec]; exact hs1,
      by rw [UInt32.toNat_toBitVec]; exact hs0,
      fun rc hrc hok => ?_⟩
    c0fg; refine hQ rc hrc fun h1 bval ival holds assign hHom htmap =>
      ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
    have hslt := (hok h1).2 bval ival holds assign hHom htmap
    rw [UInt32.toNat_toBitVec, UInt32.toNat_toBitVec] at hslt
    have hiff := ((hHom.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.2.2.2.1
      (by unfold IsIntCmpOp; rw [hopGt]; decide) (by rw [hopGt]; decide)).2.2.2.2.2.2.2 hopGt
    exact bvpEvalBool_iff_congr hslt hiff.symm
  c0s; refine wp_jnz_split' (fun hopLeB => ?_) (fun _ => ?_)
  · have hopLe : nr.op = NodeOp.intLe.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopLeB) rfl
    obtain ⟨ha0Lt, ha1Lt, hs0, hs1, _⟩ :=
      (hHom₀.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.2.2.2.1
        (by unfold IsIntCmpOp; rw [hopLe]; decide) (by rw [hopLe]; decide)
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun cmp hcmp => ?_⟩
    c0call hIntSlt; refine ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, tid.toNat,
      hP, Nat.le_of_lt htidT,
      by rw [UInt32.toNat_toBitVec]; exact ha1Lt,
      by rw [UInt32.toNat_toBitVec]; exact ha0Lt,
      by rw [UInt32.toNat_toBitVec]; exact hs1,
      by rw [UInt32.toNat_toBitVec]; exact hs0,
      fun rc hrc hok => ?_⟩
    c0fg; refine hQ rc hrc fun h1 bval ival holds assign hHom htmap =>
      ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
    rcases hcmp with ⟨rfl, _⟩ | ⟨hBL, hBO, hBW, hBA⟩
    · exact absurd (hok h1).1 bvp_none_lt_absurd
    have hslt := (hok h1).2 bval ival holds assign hHom htmap
    rw [UInt32.toNat_toBitVec, UInt32.toNat_toBitVec] at hslt
    have hnot := bvpEvalBool_bnot hP.parsed hBL hBO hBW hBA.symm hslt
    have hiff := ((hHom.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.2.2.2.1
      (by unfold IsIntCmpOp; rw [hopLe]; decide) (by rw [hopLe]; decide)).2.2.2.2.1 hopLe
    exact bvpEvalBool_iff_congr hnot (Iff.trans (by omega) hiff.symm)
  c0s; refine wp_jnz_split' (fun hopGeB => ?_) (fun _ => by c0fg; exact hret0)
  have hopGe : nr.op = NodeOp.intGe.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopGeB) rfl
  obtain ⟨ha0Lt, ha1Lt, hs0, hs1, _⟩ :=
    (hHom₀.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.2.2.2.1
      (by unfold IsIntCmpOp; rw [hopGe]; decide) (by rw [hopGe]; decide)
  c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
    hmProg, fun cmp hcmp => ?_⟩
  c0call hIntSlt; refine ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, tid.toNat,
    hP, Nat.le_of_lt htidT,
    by rw [UInt32.toNat_toBitVec]; exact ha0Lt,
    by rw [UInt32.toNat_toBitVec]; exact ha1Lt,
    by rw [UInt32.toNat_toBitVec]; exact hs0,
    by rw [UInt32.toNat_toBitVec]; exact hs1,
    fun rc hrc hok => ?_⟩
  c0fg; refine hQ rc hrc fun h1 bval ival holds assign hHom htmap =>
    ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
  rcases hcmp with ⟨rfl, _⟩ | ⟨hBL, hBO, hBW, hBA⟩
  · exact absurd (hok h1).1 bvp_none_lt_absurd
  have hslt := (hok h1).2 bval ival holds assign hHom htmap
  rw [UInt32.toNat_toBitVec, UInt32.toNat_toBitVec] at hslt
  have hnot := bvpEvalBool_bnot hP.parsed hBL hBO hBW hBA.symm hslt
  have hiff := ((hHom.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.2.2.2.1
    (by unfold IsIntCmpOp; rw [hopGe]; decide) (by rw [hopGe]; decide)).2.2.2.2.2.2.1 hopGe
  exact bvpEvalBool_iff_congr hnot (Iff.trans (by omega) hiff.symm)

/-! ## 3. WP Proof for `cpc_bvp_check_bool_core` (`20`) -/

public theorem cpc_bvp_check_bool_core_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hPool : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hMR : Γ.Has "cpc_bvp_match_r" cpcBvpMatchRSpec)
    (hMU : Γ.Has "cpc_bvp_match_un" cpcBvpMatchUnSpec)
    (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hFold : Γ.Has "cpc_bvp_check_fold" cpcBvpCheckFoldSpec)
    (hIntCmp : Γ.Has "cpc_bvp_check_int_cmp" cpcBvpCheckIntCmpSpec) :
    ∀ xs m Q X, cpcBvpCheckBoolCoreSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_bool_core_body xs m Q X := by
  rintro ⟨workPtr, progPtr, tmapPtr, vmapPtr, tid, bvpNid, ⟨⟩⟩ m Q X
    ⟨d, progBytes, tmapBs, vmapBs, vars, cwords, nodes, prog, nVmap, nTmap,
     hP, htidT, hsTid, hvmap, hvLen, hvFit, ⟨Rv, hmVmap⟩, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, rom,
    allSorts, allSyms, allNodes, ws, F, hctx, _, _, hstEq, hmFull⟩ := hP.dag
  obtain ⟨bval₀, ival₀, holds₀, hHom₀⟩ := artDagHom_exists_of_rawDagCtx hctx
  obtain ⟨hdag, hnbEq, _, hstIn0, hstCert, _, ⟨Rst, hmSt⟩, ⟨Rdag, hmDag⟩, hspAll⟩ :=
    artDag_setup hctx hstEq hmFull
  obtain ⟨Rp, hmProg⟩ := hP.progMem
  obtain ⟨Rt, hmTmap⟩ := hP.tmapMem
  obtain ⟨h32, _, _, _, _⟩ := bvp_valid_bounds hP.parsed.valid
  have htidD : tid.toNat < d.nNodes := Nat.lt_of_lt_of_le htidT hP.tmapBound.1
  obtain ⟨nr, hnr⟩ := art_dagView_nodeRec?_of_lt htidD
  have hnb := nodeRec_bounds_of_rawDagCtx hctx htidD hnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, hIn1B, hIn2B, hPoolB, _, _, _⟩
  unfold Func.wp cpc_bvp_check_bool_core_body; c0s
  refine wp_st_in0 hmSt rfl hstIn0 ?_; c0s
  refine wp_st_cert hmSt rfl hstCert ?_; c0s
  refine wp_dag_naddr hAddr hdag hmDag rfl rfl (hnbEq.symm ▸ htidD) fun ⟨Rn, hmNode⟩ => ?_
  dsimp only [Arg.val] at hmNode ⊢; c0s
  refine wp_nr_a0 hmNode rfl ?_; rw [ha0Eq]; c0s
  refine wp_nr_a1 hmNode rfl ?_; rw [ha1Eq]; c0s
  refine wp_nr_opar hmNode rfl ?_; c0s
  refine wp_nr_opar hmNode rfl ?_; c0s
  c0call hMR; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
    fun vn hvn => ?_⟩
  c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
    hmProg, fun slot hslot => ?_⟩
  refine art_wp_join_grp_mem (ts := []) (fun () => True)
    (fun ⟨⟩ _ => ?_)
    (fun _ hJvar => by
      c0call hAux32; refine ⟨progPtr, progBytes, 0, Rp, by simp, hP.progFit.2, by simp; omega,
        hmProg, ?_⟩
      have hnvHdr : (auxRd32 progBytes (0 + (8 : Val i64).toNat)).toNat = u32At progBytes 2 :=
        bvp_aux_hdr progBytes 2
      c0s; refine wp_jnz_split' (fun hslotLtB => ?_) (fun _ => by c0fg; exact hJvar () trivial)
      have hslotLt : slot.toNat < u32At progBytes 2 := by
        have := jnz_lt_of_ult_t hslotLtB; rwa [hnvHdr] at this
      have hslotV : slot.toNat < nVmap := hvmap.1 ▸ hslotLt
      c0s; refine wp_vmap_rd32 hAux32 hvLen hvFit hmVmap rfl rfl hslotV ?_
      c0s; refine wp_jnz_split' (fun hvtidEqB => ?_) (fun _ => by c0fg; exact hJvar () trivial)
      c0fg; refine hQ 1#64 (Or.inr rfl) fun _ bval _ holds _ _ => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
      rcases hslot with ⟨rfl, _⟩ | ⟨hvnL, hvnO, _, hvnA⟩
      · have := u32At_lt progBytes 2
        rw [show (0xFFFFFFFF#64).toNat = 2 ^ 32 - 1 from rfl] at hslotLt
        dsimp only [u32Bound] at this; omega
      rcases hvn with rfl | ⟨hbL, hbO, hbW, hbB, hbA⟩
      · exact absurd hvnL bvp_none_lt_absurd
      have hvtid : (auxRd32 vmapBs (4 * slot.toNat)).toNat = tid.toNat := by
        have := congrArg BitVec.toNat (jnz_eq_t hvtidEqB)
        rwa [bv32_setWidth64_toNat] at this
      exact artVmap_eval_bool hP.parsed hvmap hbL hbO hbW hbA.symm hbB hvnL hvnO hvnA.symm
        hvtid hsTid bval holds)
  c0s; refine wp_jnz_split' (fun har0B => ?_) (fun _ => ?_)
  · have har0 : nr.ar = .inline0 := arity_eq_of_bv32 harEq (jnz_eq_t har0B) rfl
    c0s; refine wp_jnz_split' (fun hopTB => ?_) (fun _ => ?_)
    · have hopT : nr.op = NodeOp.boolTrue.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopTB) rfl
      c0call hMU; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
        fun rc hrc hok => ?_⟩
      c0fg; refine hQ rc hrc fun h1 bval _ holds hHom _ => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
      obtain ⟨hL, hO, hW, hA⟩ := hok h1
      have hbc := (bvpEvalBool_bconst hP.parsed hL hO hW hA
        (mkArtDagAssign d bval holds vmapBs nVmap)).1 rfl
      have htr := (hHom.boolConst tid.toNat htidD nr hnr har0).1 hopT
      exact bvpEvalBool_iff_congr hbc ⟨fun _ => htr, fun _ => trivial⟩
    · c0s; refine wp_jnz_split' (fun hopFB => ?_) (fun _ => by c0fg; exact hret0)
      have hopF : nr.op = NodeOp.boolFalse.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopFB) rfl
      c0call hMU; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
        fun rc hrc hok => ?_⟩
      c0fg; refine hQ rc hrc fun h1 bval _ holds hHom _ => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
      obtain ⟨hL, hO, hW, hA⟩ := hok h1
      have hbc := (bvpEvalBool_bconst hP.parsed hL hO hW hA
        (mkArtDagAssign d bval holds vmapBs nVmap)).2 rfl
      have hfl := (hHom.boolConst tid.toNat htidD nr hnr har0).2 hopF
      exact bvpEvalBool_iff_congr hbc ⟨False.elim, fun h => hfl h⟩
  c0s; refine wp_jnz_split' (fun har1B => ?_) (fun _ => ?_)
  · have har1 : nr.ar = .inline1 := arity_eq_of_bv32 harEq (jnz_eq_t har1B) rfl
    have ha0Lt : nr.a0.toNat < tid.toNat := (hIn1B har1).1
    c0s; refine wp_jnz_split' (fun hopPurB => ?_) (fun _ => ?_)
    · have hopPur : nr.op = NodeOp.purify.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopPurB) rfl
      c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
        (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
      let b0 := auxRd32 tmapBs (4 * nr.a0.toNat)
      jzr hret0, hb0NeB; have hb0Ne := jnz_ne hb0NeB
      jzr hret0, hnidB0B; have hnidB0 := jnz_eq hnidB0B
      c0fg; refine hQ 1#64 (Or.inr rfl) fun _ _ _ _ hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
      obtain ⟨hs0, hiff⟩ := ((hHom.in1 tid.toNat htidD nr hnr har1).2.1 hopPur).2 hsTid
      have hb0Ev := artTmap_get_bool htmap ha0Lt rfl
        (fun h => hb0Ne (BitVec.eq_of_toNat_eq h)) hs0
      rw [← congrArg BitVec.toNat hnidB0] at hb0Ev
      exact bvpEvalBool_iff_congr hb0Ev hiff.symm
    · c0s; refine wp_jnz_split' (fun hopNotB => ?_) (fun _ => by c0fg; exact hret0)
      have hopNot : nr.op = NodeOp.not.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopNotB) rfl
      c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
        (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
      let b0 := auxRd32 tmapBs (4 * nr.a0.toNat)
      c0call hMU; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
        fun rc hrc hok => ?_⟩
      c0fg; refine hQ rc hrc fun h1 _ _ _ hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
      obtain ⟨hL, hO, hW, hA⟩ := hok h1
      obtain ⟨hs0, hiff⟩ := (hHom.in1 tid.toNat htidD nr hnr har1).2.2.1 hopNot
      have hb0Ne : b0.toNat ≠ 0xFFFFFFFF :=
        child_ne_none_of_lt hL (hA ▸ (bvp_child_lt_nid hP.parsed.valid hL).2.2.1 hO)
      have hb0Ev := artTmap_get_bool htmap ha0Lt rfl hb0Ne hs0
      exact bvpEvalBool_iff_congr (bvpEvalBool_bnot hP.parsed hL hO hW hA hb0Ev) hiff.symm
  c0s; refine wp_jnz_split' (fun harPB => ?_) (fun _ => ?_)
  · have harP : nr.ar = .pooled := arity_eq_of_bv32 harEq (jnz_eq_t harPB) rfl
    c0s; refine wp_jnz_split' (fun hopIteB => ?_) (fun _ => ?_)
    · have hopIte : nr.op = NodeOp.ite.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopIteB) rfl
      jzr hret0, ha13B
      have ha13 : nr.a1 = 3 := UInt32.eq_of_toBitVec_eq (jnz_eq ha13B)
      have hpoolLe : nr.a0.toNat + 3 ≤ (d.poolForNode tid.toNat).size :=
        ((hHom₀.pooled tid.toNat htidD nr hnr harP).2.1 hopIte ha13).1
      c0call hPool; refine ⟨in0, cert, Rdag, hdag, hmDag, ?_⟩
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
      have h0LtP : nr.a0.toNat < (d.poolForNode tid.toNat).size := by omega
      have h1LtP : nr.a0.toNat + 1 < (d.poolForNode tid.toNat).size := by omega
      have h2LtP : nr.a0.toNat + 2 < (d.poolForNode tid.toNat).size := by omega
      c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl ha00 h0LtP ?_
      let c0 := (d.poolForNode tid.toNat)[nr.a0.toNat]'h0LtP
      c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl ha01 h1LtP ?_
      let c1 := (d.poolForNode tid.toNat)[nr.a0.toNat + 1]'h1LtP
      c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl ha02 h2LtP ?_
      let c2 := (d.poolForNode tid.toNat)[nr.a0.toNat + 2]'h2LtP
      have ⟨hc0Lt, hc1Lt, hc2Lt⟩ :
          c0.toNat < tid.toNat ∧ c1.toNat < tid.toNat ∧ c2.toNat < tid.toNat := by
        rcases (hPoolB harP).2 with ⟨hdt, _⟩ | ⟨_, _, hch⟩
        · rw [hopIte] at hdt; cases hdt
        · exact ⟨by simpa [c0, Nat.add_zero] using hch 0 (by rw [ha13]; decide) h0LtP,
                 hch 1 (by rw [ha13]; decide) h1LtP,
                 hch 2 (by rw [ha13]; decide) h2LtP⟩
      c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
        (UInt32.toNat_toBitVec c0) (Nat.lt_trans hc0Lt htidT) ?_
      let b0 := auxRd32 tmapBs (4 * c0.toNat)
      c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
        (UInt32.toNat_toBitVec c1) (Nat.lt_trans hc1Lt htidT) ?_
      let b1 := auxRd32 tmapBs (4 * c1.toNat)
      c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
        (UInt32.toNat_toBitVec c2) (Nat.lt_trans hc2Lt htidT) ?_
      let b2 := auxRd32 tmapBs (4 * c2.toNat)
      jzr hret0, hb0NeB; have hb0Ne : b0.toNat ≠ 0xFFFFFFFF := fun h =>
        jnz_ne hb0NeB (BitVec.eq_of_toNat_eq h)
      jzr hret0, hb2NeB; have hb2Ne : b2.toNat ≠ 0xFFFFFFFF := fun h =>
        jnz_ne hb2NeB (BitVec.eq_of_toNat_eq h)
      c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
        fun rcM hrcM hokM => ?_⟩
      jzr hret0, hrcMB; obtain ⟨hIL, hIO, hIW, hIA, hIB⟩ := hokM (hrcM.resolve_left (jnz_ne hrcMB))
      c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
        hmProg, fun r2 hr2 => ?_⟩
      jzr hret0, hr2EqB; have hr2Eq := jnz_eq hr2EqB
      rcases hr2 with ⟨_, hNot⟩ | ⟨_, _, _, hIC⟩
      · exact absurd ⟨hIL, hIO, hIW⟩ hNot
      rw [hr2Eq] at hIC
      c0fg; refine hQ 1#64 (Or.inr rfl) fun _ _ _ holds hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
      obtain ⟨_, c0', c1', c2', hp0', hp1', hp2', _, _, _, hs0, hs1, hs2, hiffB, _⟩ :=
        (hHom.pooled tid.toNat htidD nr hnr harP).2.1 hopIte ha13
      have hc0Eq : c0' = c0 := Option.some.inj (hp0'.symm.trans (Array.getElem?_eq_getElem h0LtP))
      have hc1Eq : c1' = c1 := Option.some.inj (hp1'.symm.trans (Array.getElem?_eq_getElem h1LtP))
      have hc2Eq : c2' = c2 := Option.some.inj (hp2'.symm.trans (Array.getElem?_eq_getElem h2LtP))
      subst hc0Eq hc1Eq hc2Eq
      have hb1Ne : b1.toNat ≠ 0xFFFFFFFF :=
        child_ne_none_of_lt hIL (hIB ▸ ((bvp_child_lt_nid hP.parsed.valid hIL).2.2.2.2.2.2 hIO).2.1)
      have hite := bvpEvalBool_ite hP.parsed hIL hIO hIW hIA hIB hIC.symm
        (artTmap_get_bool htmap hc0Lt rfl hb0Ne hs0)
        (artTmap_get_bool htmap hc1Lt rfl hb1Ne (hs1.trans hsTid))
        (artTmap_get_bool htmap hc2Lt rfl hb2Ne (hs2.trans hsTid))
      refine bvpEvalBool_iff_congr hite (Iff.trans ?_ (hiffB hsTid).symm)
      unfold Core.smtIte
      by_cases hc : holds c0.toNat <;> simp [hc]
    c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
    · c0call hFold; exact ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, nr,
        hP, htidT, hnr, harP, Or.inl ⟨u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl, rfl, hsTid⟩,
        fun rc hrc hok => by c0fg; exact hQ rc hrc fun h1 b i ho => hok h1 b i ho _⟩
    c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
    · c0call hFold; exact ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, nr,
        hP, htidT, hnr, harP, Or.inr (Or.inl ⟨u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl, rfl, hsTid⟩),
        fun rc hrc hok => by c0fg; exact hQ rc hrc fun h1 b i ho => hok h1 b i ho _⟩
    c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => by c0fg; exact hret0)
    c0call hFold; exact ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, nr,
      hP, htidT, hnr, harP,
      Or.inr (Or.inr (Or.inl ⟨u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl, rfl, hsTid⟩)),
      fun rc hrc hok => by c0fg; exact hQ rc hrc fun h1 b i ho => hok h1 b i ho _⟩
  jzr hret0, har2B
  have har2 : nr.ar = .inline2 := arity_eq_of_bv32 harEq (jnz_eq har2B) rfl
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · have hopAnd : nr.op = NodeOp.and.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
    obtain ⟨ha0Lt, ha1Lt, _, _, _⟩ := (hHom₀.in2BoolCmp tid.toNat htidD nr hnr har2).1 hopAnd
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
    let b0 := auxRd32 tmapBs (4 * nr.a0.toNat)
    jzr hret0, hb0NeB; have hb0Ne : b0.toNat ≠ 0xFFFFFFFF := fun h =>
      jnz_ne hb0NeB (BitVec.eq_of_toNat_eq h)
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a1) (Nat.lt_trans ha1Lt htidT) ?_
    let b1 := auxRd32 tmapBs (4 * nr.a1.toNat)
    c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc hrc hok => ?_⟩
    c0fg; refine hQ rc hrc fun h1 _ _ _ hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
    obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1
    have hb1Ne : b1.toNat ≠ 0xFFFFFFFF := child_ne_none_of_lt hL
      (hB' ▸ ((bvp_child_lt_nid hP.parsed.valid hL).2.2.2.2.2.1
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hO))))))))))))))))).2)
    obtain ⟨_, _, hs0, hs1, hiff⟩ := (hHom.in2BoolCmp tid.toNat htidD nr hnr har2).1 hopAnd
    exact bvpEvalBool_iff_congr ((bvpEvalBool_gate hP.parsed hL hO hW hA hB'
      (artTmap_get_bool htmap ha0Lt rfl hb0Ne hs0)
      (artTmap_get_bool htmap ha1Lt rfl hb1Ne hs1)).1 rfl) hiff.symm
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · have hopOr : nr.op = NodeOp.or.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
    obtain ⟨ha0Lt, ha1Lt, _, _, _⟩ := (hHom₀.in2BoolCmp tid.toNat htidD nr hnr har2).2.1 hopOr
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
    let b0 := auxRd32 tmapBs (4 * nr.a0.toNat)
    jzr hret0, hb0NeB; have hb0Ne : b0.toNat ≠ 0xFFFFFFFF := fun h =>
      jnz_ne hb0NeB (BitVec.eq_of_toNat_eq h)
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a1) (Nat.lt_trans ha1Lt htidT) ?_
    let b1 := auxRd32 tmapBs (4 * nr.a1.toNat)
    c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc hrc hok => ?_⟩
    c0fg; refine hQ rc hrc fun h1 _ _ _ hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
    obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1
    have hb1Ne : b1.toNat ≠ 0xFFFFFFFF := child_ne_none_of_lt hL
      (hB' ▸ ((bvp_child_lt_nid hP.parsed.valid hL).2.2.2.2.2.1
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hO))))))))))))))))).2)
    obtain ⟨_, _, hs0, hs1, hiff⟩ := (hHom.in2BoolCmp tid.toNat htidD nr hnr har2).2.1 hopOr
    exact bvpEvalBool_iff_congr ((bvpEvalBool_gate hP.parsed hL hO hW hA hB'
      (artTmap_get_bool htmap ha0Lt rfl hb0Ne hs0)
      (artTmap_get_bool htmap ha1Lt rfl hb1Ne hs1)).2.1 rfl) hiff.symm
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · have hopXor : nr.op = NodeOp.xor.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
    obtain ⟨ha0Lt, ha1Lt, _, _, _⟩ := (hHom₀.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.1 hopXor
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
    let b0 := auxRd32 tmapBs (4 * nr.a0.toNat)
    jzr hret0, hb0NeB; have hb0Ne : b0.toNat ≠ 0xFFFFFFFF := fun h =>
      jnz_ne hb0NeB (BitVec.eq_of_toNat_eq h)
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a1) (Nat.lt_trans ha1Lt htidT) ?_
    let b1 := auxRd32 tmapBs (4 * nr.a1.toNat)
    c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc hrc hok => ?_⟩
    c0fg; refine hQ rc hrc fun h1 _ _ _ hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
    obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1
    have hb1Ne : b1.toNat ≠ 0xFFFFFFFF := child_ne_none_of_lt hL
      (hB' ▸ ((bvp_child_lt_nid hP.parsed.valid hL).2.2.2.2.2.1
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl hO)))))))))))))))).2)
    obtain ⟨_, _, hs0, hs1, hiff⟩ := (hHom.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.1 hopXor
    exact bvpEvalBool_iff_congr ((bvpEvalBool_gate hP.parsed hL hO hW hA hB'
      (artTmap_get_bool htmap ha0Lt rfl hb0Ne hs0)
      (artTmap_get_bool htmap ha1Lt rfl hb1Ne hs1)).2.2.1 rfl) hiff.symm
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · have hopImp : nr.op = NodeOp.implies.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
    obtain ⟨ha0Lt, ha1Lt, _, _, _⟩ :=
      (hHom₀.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.1 hopImp
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
    let b0 := auxRd32 tmapBs (4 * nr.a0.toNat)
    jzr hret0, hb0NeB; have hb0Ne : b0.toNat ≠ 0xFFFFFFFF := fun h =>
      jnz_ne hb0NeB (BitVec.eq_of_toNat_eq h)
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a1) (Nat.lt_trans ha1Lt htidT) ?_
    let b1 := auxRd32 tmapBs (4 * nr.a1.toNat)
    jzr hret0, hb1NeB; have hb1Ne : b1.toNat ≠ 0xFFFFFFFF := fun h =>
      jnz_ne hb1NeB (BitVec.eq_of_toNat_eq h)
    c0call hMR; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun nb0 hnb0 => ?_⟩
    c0call hMU; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc hrc hok => ?_⟩
    c0fg; refine hQ rc hrc fun h1 _ _ holds hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
    obtain ⟨hNL, hNO, hNW, hNA⟩ := hok h1
    rcases hnb0 with rfl | ⟨hOL, hOO, hOW, hOB, hOA⟩
    · exact absurd hNL bvp_none_lt_absurd
    obtain ⟨_, _, hs0, hs1, hiff⟩ :=
      (hHom.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.1 hopImp
    have hnbEv := bvpEvalBool_bnot hP.parsed hNL hNO hNW hNA
      (artTmap_get_bool htmap ha0Lt rfl hb0Ne hs0)
    have horEv := (bvpEvalBool_gate hP.parsed hOL hOO hOW hOA.symm hOB hnbEv
      (artTmap_get_bool htmap ha1Lt rfl hb1Ne hs1)).2.1 rfl
    refine bvpEvalBool_iff_congr horEv (Iff.trans ?_ hiff.symm)
    exact ⟨fun h ha => h.elim (fun hna => absurd ha hna) id,
      fun h => (Classical.em (holds nr.a0.toNat)).elim (fun ha => Or.inr (h ha)) Or.inl⟩
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · have hopEqOp : nr.op = NodeOp.eq.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
    obtain ⟨ha0Lt, ha1Lt, hsEq0, _⟩ :=
      (hHom₀.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.2.1 hopEqOp
    c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
      (by dsimp only [Arg.val]; rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha0Lt htidD)
      fun hsp0 => ?_
    dsimp only [Arg.val] at hsp0; rw [UInt32.toNat_toBitVec] at hsp0
    c0s; refine wp_jnz_split' (fun hspIntB => ?_) (fun _ => ?_)
    · have hs0Int : d.nodeSortExt nr.a0.toNat = .int := by
        have h := jnz_eq_t hspIntB; rw [UInt32.toNat_toBitVec] at h
        exact hsp0.2.1.mp h
      c0call hIntCmp; exact ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, nr,
        hP, htidT, hsTid, hnr, fun _ _ => hs0Int,
        fun rc hrc hok => by c0fg; exact hQ rc hrc fun h1 b i ho => hok h1 b i ho _⟩
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
    let b0 := auxRd32 tmapBs (4 * nr.a0.toNat)
    jzr hret0, hb0NeB; have hb0Ne : b0.toNat ≠ 0xFFFFFFFF := fun h =>
      jnz_ne hb0NeB (BitVec.eq_of_toNat_eq h)
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a1) (Nat.lt_trans ha1Lt htidT) ?_
    let b1 := auxRd32 tmapBs (4 * nr.a1.toNat)
    c0s; refine wp_jnz_split' (fun hspBoolB => ?_) (fun _ => ?_)
    · have hs0Bool : d.nodeSortExt nr.a0.toNat = .bool := by
        have h := jnz_eq_t hspBoolB; rw [UInt32.toNat_toBitVec] at h
        exact hsp0.1.mp h
      c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
        fun rc hrc hok => ?_⟩
      c0fg; refine hQ rc hrc fun h1 _ _ _ hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
      obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1
      have hb1Ne : b1.toNat ≠ 0xFFFFFFFF := child_ne_none_of_lt hL
        (hB' ▸ ((bvp_child_lt_nid hP.parsed.valid hL).2.2.2.2.2.1
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inl hO))))))))))))))).2)
      have hiff := ((hHom.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.2.1 hopEqOp).2.2.2.2.1
        hs0Bool
      exact bvpEvalBool_iff_congr ((bvpEvalBool_gate hP.parsed hL hO hW hA hB'
        (artTmap_get_bool htmap ha0Lt rfl hb0Ne hs0Bool)
        (artTmap_get_bool htmap ha1Lt rfl hb1Ne (hsEq0.symm.trans hs0Bool))).2.2.2 rfl) hiff.symm
    c0s; refine wp_jnz_split' (fun hspBvB => ?_) (fun _ => by c0fg; exact hret0)
    have htag3 := jnz_eq_t hspBvB; rw [UInt32.toNat_toBitVec] at htag3
    obtain ⟨w0, _, _, hs0Bv, _⟩ := spack_bv_tag_inv hsp0 htag3
    c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc hrc hok => ?_⟩
    c0fg; refine hQ rc hrc fun h1 _ _ _ hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
    obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1
    have hb1Ne : b1.toNat ≠ 0xFFFFFFFF := child_ne_none_of_lt hL
      (hB' ▸ ((bvp_child_lt_nid hP.parsed.valid hL).2.2.2.2.2.1
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl hO))))))))))))).2)
    have hiff := ((hHom.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.2.1 hopEqOp).2.2.2.2.2
      w0 hs0Bv
    exact bvpEvalBool_iff_congr ((bvpEvalBool_pred hP.parsed hL hO hW hA hB'
      (artTmap_get_bv htmap ha0Lt rfl hb0Ne hs0Bv)
      (artTmap_get_bv htmap ha1Lt rfl hb1Ne (hsEq0.symm.trans hs0Bv))).1 rfl) hiff.symm
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · have hopDist : nr.op = NodeOp.distinct.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
    obtain ⟨ha0Lt, ha1Lt, hsEq0, _⟩ :=
      (hHom₀.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.2.2.1 hopDist
    c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
      (by dsimp only [Arg.val]; rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha0Lt htidD)
      fun hsp0 => ?_
    dsimp only [Arg.val] at hsp0; rw [UInt32.toNat_toBitVec] at hsp0
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
    let b0 := auxRd32 tmapBs (4 * nr.a0.toNat)
    jzr hret0, hb0NeB; have hb0Ne : b0.toNat ≠ 0xFFFFFFFF := fun h =>
      jnz_ne hb0NeB (BitVec.eq_of_toNat_eq h)
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a1) (Nat.lt_trans ha1Lt htidT) ?_
    let b1 := auxRd32 tmapBs (4 * nr.a1.toNat)
    c0s; refine wp_jnz_split' (fun hspBoolB => ?_) (fun _ => ?_)
    · have hs0Bool : d.nodeSortExt nr.a0.toNat = .bool := by
        have h := jnz_eq_t hspBoolB; rw [UInt32.toNat_toBitVec] at h
        exact hsp0.1.mp h
      c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
        fun rc hrc hok => ?_⟩
      c0fg; refine hQ rc hrc fun h1 _ _ holds hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
      obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1
      have hb1Ne : b1.toNat ≠ 0xFFFFFFFF := child_ne_none_of_lt hL
        (hB' ▸ ((bvp_child_lt_nid hP.parsed.valid hL).2.2.2.2.2.1
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl hO)))))))))))))))).2)
      have hiff := ((hHom.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.2.2.1 hopDist).2.2.2.1
        hs0Bool
      have hxor := (bvpEvalBool_gate hP.parsed hL hO hW hA hB'
        (artTmap_get_bool htmap ha0Lt rfl hb0Ne hs0Bool)
        (artTmap_get_bool htmap ha1Lt rfl hb1Ne (hsEq0.symm.trans hs0Bool))).2.2.1 rfl
      refine bvpEvalBool_iff_congr hxor (Iff.trans ?_ hiff.symm)
      unfold Core.smtXor
      constructor
      · rintro (⟨h0, hn1⟩ | ⟨hn0, h1'⟩) heq
        · exact hn1 (heq.mp h0)
        · exact hn0 (heq.mpr h1')
      · intro hne
        by_cases h0 : holds nr.a0.toNat
        · by_cases h1' : holds nr.a1.toNat
          · exact absurd ⟨fun _ => h1', fun _ => h0⟩ hne
          · exact Or.inl ⟨h0, h1'⟩
        · by_cases h1' : holds nr.a1.toNat
          · exact Or.inr ⟨h0, h1'⟩
          · exact absurd ⟨fun h => absurd h h0, fun h => absurd h h1'⟩ hne
    c0s; refine wp_jnz_split' (fun hspBvB => ?_) (fun _ => by c0fg; exact hret0)
    have htag3 := jnz_eq_t hspBvB; rw [UInt32.toNat_toBitVec] at htag3
    obtain ⟨w0, _, _, hs0Bv, _⟩ := spack_bv_tag_inv hsp0 htag3
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun eqN heqN => ?_⟩
    c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc hrc hok => ?_⟩
    c0fg; refine hQ rc hrc fun h1 _ _ _ hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
    obtain ⟨hEL, hEO, hEW, hEA, hEB⟩ := hok h1
    rcases heqN with ⟨rfl, _⟩ | ⟨hNL, hNO, hNW, hNA⟩
    · exact absurd hEL bvp_none_lt_absurd
    have hb1Ne : b1.toNat ≠ 0xFFFFFFFF := child_ne_none_of_lt hEL
      (hEB ▸ ((bvp_child_lt_nid hP.parsed.valid hEL).2.2.2.2.2.1
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl hEO))))))))))))).2)
    have hiff := ((hHom.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.2.2.1 hopDist).2.2.2.2
      w0 hs0Bv
    have heqEv := (bvpEvalBool_pred hP.parsed hEL hEO hEW hEA hEB
      (artTmap_get_bv htmap ha0Lt rfl hb0Ne hs0Bv)
      (artTmap_get_bv htmap ha1Lt rfl hb1Ne (hsEq0.symm.trans hs0Bv))).1 rfl
    exact bvpEvalBool_iff_congr (bvpEvalBool_bnot hP.parsed hNL hNO hNW hNA.symm heqEv) hiff.symm
  refine art_wp_join_grp_mem (ts := []) (fun () => True)
    (fun ⟨⟩ _ => by c0fg; exact hret0)
    (fun _ hJret => ?_)
  c0s; refine wp_jnz_split' (fun hopGeLeB => ?_) (fun _ => by c0fg; exact hJret () trivial)
  c0s; refine wp_jnz_split' (fun hopLeGtB => ?_) (fun _ => by c0fg; exact hJret () trivial)
  have hopLo : 0x0029 ≤ nr.op.toNat := by
    have := jnz_ge_of_ule_t hopGeLeB
    change 0x0029 ≤ ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32).toNat at this
    rwa [op_u16_toNat_eq hopEq] at this
  have hopHi : nr.op.toNat ≤ 0x002C := by
    have := jnz_ge_of_ule_t hopLeGtB
    change ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32).toNat ≤ 0x002C at this
    rwa [op_u16_toNat_eq hopEq] at this
  have hneEq : nr.op ≠ NodeOp.eq.toUInt16 := fun h => by
    rw [h] at hopLo; exact absurd hopLo (by decide)
  c0call hIntCmp; exact ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, nr,
    hP, htidT, hsTid, hnr, fun _ h => absurd h hneEq,
    fun rc hrc hok => by c0fg; exact hQ rc hrc fun h1 b i ho => hok h1 b i ho _⟩

/-! ## 4. WP Proofs for `cpc_bvp_check_bv_slt_node` (`21`) & `cpc_bvp_check_bv_pred` (`22`) -/

public theorem cpc_bvp_check_bv_slt_node_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec)
    (hCS : Γ.Has "cpc_bvp_check_const_special" cpcBvpCheckConstSpecialSpec) :
    ∀ xs m Q X, cpcBvpCheckBvSltNodeSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_bv_slt_node_body xs m Q X := by
  rintro ⟨progPtr, cmpNid, w, lhs, rhs, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hwPos, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_bvp_check_bv_slt_node_body
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun fx hfx => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun fy hfy => ?_⟩
  c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun im0 him0 => ?_⟩
  c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun im1 him1 => ?_⟩
  c0call hCS; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
    fun rc0 hrc0 hok0 => ?_⟩
  jzr hret0, hrc0B; obtain ⟨him0Lt, _, him0Ev⟩ := hok0 (hrc0.resolve_left (jnz_ne hrc0B))
  c0call hCS; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
    fun rc1 hrc1 hok1 => ?_⟩
  c0fg; refine hQ rc1 hrc1 fun h1 => ?_
  obtain ⟨him1Lt, _, him1Ev⟩ := hok1 h1
  rcases him0 with rfl | ⟨hXL, hXO, hXW, hXA, hXB⟩
  · exact absurd him0Lt bvp_none_lt_absurd
  rcases him1 with rfl | ⟨hYL, hYO, hYW, hYA, hYB⟩
  · exact absurd him1Lt bvp_none_lt_absurd
  rcases hfx with ⟨rfl, _⟩ | ⟨hCL, hCO, hCW, hCA⟩
  · exact absurd hXL bvp_none_lt_absurd
  rcases hfy with ⟨rfl, _⟩ | ⟨_, _, _, hCB⟩
  · exact absurd hYL bvp_none_lt_absurd
  refine ⟨hCL, fun assign vl vr hvl hvr => ?_⟩
  have hi0 : BvpEvalBv nodes assign im0.toNat w.toNat (BitVec.intMin w.toNat) := by
    simpa using him0Ev assign
  have hi1 : BvpEvalBv nodes assign im1.toNat w.toNat (BitVec.intMin w.toNat) := by
    simpa using him1Ev assign
  have hfxEv := (bvpEvalBv_bin hp hXL hXO hXW hXA hXB.symm hvl hi0).2.2.1 rfl
  have hfyEv := (bvpEvalBv_bin hp hYL hYO hYW hYA hYB.symm hvr hi1).2.2.1 rfl
  have hult := (bvpEvalBool_pred hp hCL hCO hCW hCA.symm hCB.symm hfxEv hfyEv).2 rfl
  exact bvpEval_bv_slt hwPos hult

private theorem bvp_saddo_eval_ok {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {w : Nat} (hwPos : 0 < w)
    {bvpNid g0 g1 sx sy sx2 srN res b0 b1 : Nat}
    {assign : BVExpr.Assignment} {x y : BitVec w}
    (h0 : BvpEvalBv nodes assign b0 w x) (h1' : BvpEvalBv nodes assign b1 w y)
    (hNL : bvpNid < u32At progBytes 3) (hNO : bvpNodeField progBytes bvpNid 0 = opGateAnd)
    (hNW : bvpNodeField progBytes bvpNid 1 = 1)
    (hNA : g0 = bvpNodeField progBytes bvpNid 2) (hNB : g1 = bvpNodeField progBytes bvpNid 3)
    (h0L : g0 < u32At progBytes 3) (h0O : bvpNodeField progBytes g0 0 = opGateBeq)
    (h0W : bvpNodeField progBytes g0 1 = 1)
    (h0A : sx = bvpNodeField progBytes g0 2) (h0B : sy = bvpNodeField progBytes g0 3)
    (h1L : g1 < u32At progBytes 3) (h1O : bvpNodeField progBytes g1 0 = opGateXor)
    (h1W : bvpNodeField progBytes g1 1 = 1)
    (h1A : sx2 = bvpNodeField progBytes g1 2) (h1B : srN = bvpNodeField progBytes g1 3)
    (hsxL : sx < u32At progBytes 3) (hsxO : bvpNodeField progBytes sx 0 = opGetLsbD)
    (hsxW : bvpNodeField progBytes sx 1 = 1)
    (hsxA : bvpNodeField progBytes sx 2 = b0) (hsxB : bvpNodeField progBytes sx 3 = w - 1)
    (hsyL : sy < u32At progBytes 3) (hsyO : bvpNodeField progBytes sy 0 = opGetLsbD)
    (hsyW : bvpNodeField progBytes sy 1 = 1)
    (hsyA : bvpNodeField progBytes sy 2 = b1) (hsyB : bvpNodeField progBytes sy 3 = w - 1)
    (hsx2L : sx2 < u32At progBytes 3) (hsx2O : bvpNodeField progBytes sx2 0 = opGetLsbD)
    (hsx2W : bvpNodeField progBytes sx2 1 = 1)
    (hsx2A : bvpNodeField progBytes sx2 2 = b0) (hsx2B : bvpNodeField progBytes sx2 3 = w - 1)
    (hsrL : srN < u32At progBytes 3) (hsrO : bvpNodeField progBytes srN 0 = opGetLsbD)
    (hsrW : bvpNodeField progBytes srN 1 = 1)
    (hsrA : res = bvpNodeField progBytes srN 2) (hsrB : bvpNodeField progBytes srN 3 = w - 1)
    (hRL : res < u32At progBytes 3) (hRO : bvpNodeField progBytes res 0 = opAdd)
    (hRW : bvpNodeField progBytes res 1 = w)
    (hRA : bvpNodeField progBytes res 2 = b0) (hRB : bvpNodeField progBytes res 3 = b1) :
    BvpEvalBool nodes assign bvpNid (Bv.bvsaddo x y) := by
  have hresEv := (bvpEvalBv_bin hp hRL hRO hRW hRA hRB h0 h1').2.2.2.1 rfl
  have hg0Ev := (bvpEvalBool_gate hp h0L h0O h0W h0A.symm h0B.symm
    (bvpEvalBool_getLsbD hp hsxL hsxO hsxW hsxA hsxB h0)
    (bvpEvalBool_getLsbD hp hsyL hsyO hsyW hsyA hsyB h1')).2.2.2 rfl
  have hg1Ev := (bvpEvalBool_gate hp h1L h1O h1W h1A.symm h1B.symm
    (bvpEvalBool_getLsbD hp hsx2L hsx2O hsx2W hsx2A hsx2B h0)
    (bvpEvalBool_getLsbD hp hsrL hsrO hsrW hsrA.symm hsrB hresEv)).2.2.1 rfl
  have handEv := (bvpEvalBool_gate hp hNL hNO hNW hNA.symm hNB.symm hg0Ev hg1Ev).1 rfl
  refine bvpEvalBool_iff_congr handEv ?_
  unfold Bv.bvsaddo Core.smtXor; rw [bv_saddOverflow_eq_msb hwPos]
  cases x.getLsbD (w - 1) <;> cases y.getLsbD (w - 1) <;> cases (x + y).getLsbD (w - 1) <;> simp

private theorem bvp_ssubo_eval_ok {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {w : Nat} (hwPos : 0 < w) {wBv : Val i64} (hwEq : wBv.toNat = w)
    {bvpNid g0 g1 sx sy sx2 srN res ny b0 b1 : Nat}
    {assign : BVExpr.Assignment} {x y : BitVec w}
    (h0 : BvpEvalBv nodes assign b0 w x) (h1' : BvpEvalBv nodes assign b1 w y)
    (hNL : bvpNid < u32At progBytes 3) (hNO : bvpNodeField progBytes bvpNid 0 = opGateAnd)
    (hNW : bvpNodeField progBytes bvpNid 1 = 1)
    (hNA : g0 = bvpNodeField progBytes bvpNid 2) (hNB : g1 = bvpNodeField progBytes bvpNid 3)
    (h0L : g0 < u32At progBytes 3) (h0O : bvpNodeField progBytes g0 0 = opGateXor)
    (h0W : bvpNodeField progBytes g0 1 = 1)
    (h0A : sx = bvpNodeField progBytes g0 2) (h0B : sy = bvpNodeField progBytes g0 3)
    (h1L : g1 < u32At progBytes 3) (h1O : bvpNodeField progBytes g1 0 = opGateXor)
    (h1W : bvpNodeField progBytes g1 1 = 1)
    (h1A : sx2 = bvpNodeField progBytes g1 2) (h1B : srN = bvpNodeField progBytes g1 3)
    (hsxL : sx < u32At progBytes 3) (hsxO : bvpNodeField progBytes sx 0 = opGetLsbD)
    (hsxW : bvpNodeField progBytes sx 1 = 1)
    (hsxA : bvpNodeField progBytes sx 2 = b0) (hsxB : bvpNodeField progBytes sx 3 = w - 1)
    (hsyL : sy < u32At progBytes 3) (hsyO : bvpNodeField progBytes sy 0 = opGetLsbD)
    (hsyW : bvpNodeField progBytes sy 1 = 1)
    (hsyA : bvpNodeField progBytes sy 2 = b1) (hsyB : bvpNodeField progBytes sy 3 = w - 1)
    (hsx2L : sx2 < u32At progBytes 3) (hsx2O : bvpNodeField progBytes sx2 0 = opGetLsbD)
    (hsx2W : bvpNodeField progBytes sx2 1 = 1)
    (hsx2A : bvpNodeField progBytes sx2 2 = b0) (hsx2B : bvpNodeField progBytes sx2 3 = w - 1)
    (hsrL : srN < u32At progBytes 3) (hsrO : bvpNodeField progBytes srN 0 = opGetLsbD)
    (hsrW : bvpNodeField progBytes srN 1 = 1)
    (hsrA : res = bvpNodeField progBytes srN 2) (hsrB : bvpNodeField progBytes srN 3 = w - 1)
    (hRL : res < u32At progBytes 3) (hRO : bvpNodeField progBytes res 0 = opAdd)
    (hRW : bvpNodeField progBytes res 1 = w)
    (hRA : bvpNodeField progBytes res 2 = b0) (hRB : ny = bvpNodeField progBytes res 3)
    (hnyOk : ∀ u : BitVec wBv.toNat, BvpEvalBv nodes assign b1 wBv.toNat u →
      BvpEvalBv nodes assign ny wBv.toNat (-u)) :
    BvpEvalBool nodes assign bvpNid (Bv.bvssubo x y) := by
  have hnyEv : BvpEvalBv nodes assign ny w (-y) := by
    have hc : ∀ (wn : Nat) (_ : wn = w),
        (∀ u : BitVec wn, BvpEvalBv nodes assign b1 wn u → BvpEvalBv nodes assign ny wn (-u)) →
        BvpEvalBv nodes assign ny w (-y) := by rintro _ rfl hf; exact hf y h1'
    exact hc wBv.toNat hwEq hnyOk
  have hresEv : BvpEvalBv nodes assign res w (x - y) := by
    rw [BitVec.sub_eq_add_neg]
    exact (bvpEvalBv_bin hp hRL hRO hRW hRA hRB.symm h0 hnyEv).2.2.2.1 rfl
  have hg0Ev := (bvpEvalBool_gate hp h0L h0O h0W h0A.symm h0B.symm
    (bvpEvalBool_getLsbD hp hsxL hsxO hsxW hsxA hsxB h0)
    (bvpEvalBool_getLsbD hp hsyL hsyO hsyW hsyA hsyB h1')).2.2.1 rfl
  have hg1Ev := (bvpEvalBool_gate hp h1L h1O h1W h1A.symm h1B.symm
    (bvpEvalBool_getLsbD hp hsx2L hsx2O hsx2W hsx2A hsx2B h0)
    (bvpEvalBool_getLsbD hp hsrL hsrO hsrW hsrA.symm hsrB hresEv)).2.2.1 rfl
  have handEv := (bvpEvalBool_gate hp hNL hNO hNW hNA.symm hNB.symm hg0Ev hg1Ev).1 rfl
  refine bvpEvalBool_iff_congr handEv ?_
  unfold Bv.bvssubo Core.smtXor; rw [bv_ssubOverflow_eq_msb hwPos]
  cases x.getLsbD (w - 1) <;> cases y.getLsbD (w - 1) <;> cases (x - y).getLsbD (w - 1) <;> simp

private theorem bvp_umulo_eval_ok {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {w : Nat} {wBv : Val i64} (hwEq : wBv.toNat = w)
    (hwwEq : (wBv + wBv).toNat = w + w)
    (hshW : ((wBv <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat = wBv.toNat ∧
      (((wBv <<< (OfNat.ofNat 1 : Nat)) &&& 1#64) != 0#64) = false)
    {bvpNid eqN hi rhs prod ex ey b0 b1 : Nat} {assign : BVExpr.Assignment} {x y : BitVec w}
    (h0 : BvpEvalBv nodes assign b0 w x) (h1' : BvpEvalBv nodes assign b1 w y)
    (hNL : bvpNid < u32At progBytes 3) (hNO : bvpNodeField progBytes bvpNid 0 = opBNot)
    (hNW : bvpNodeField progBytes bvpNid 1 = 1) (hNA : eqN = bvpNodeField progBytes bvpNid 2)
    (hEL : eqN < u32At progBytes 3) (hEO : bvpNodeField progBytes eqN 0 = opEq)
    (hEW : bvpNodeField progBytes eqN 1 = 1)
    (hEA : hi = bvpNodeField progBytes eqN 2) (hEB : rhs = bvpNodeField progBytes eqN 3)
    (hHL : hi < u32At progBytes 3) (hHO : bvpNodeField progBytes hi 0 = opExtract)
    (hHW : bvpNodeField progBytes hi 1 = wBv.toNat)
    (hHA : bvpNodeField progBytes hi 2 = wBv.toNat) (hHB : prod = bvpNodeField progBytes hi 3)
    (hPL : prod < u32At progBytes 3) (hPO : bvpNodeField progBytes prod 0 = opMul)
    (hPW : bvpNodeField progBytes prod 1 = (wBv + wBv).toNat)
    (hPA : ex = bvpNodeField progBytes prod 2) (hPB : ey = bvpNodeField progBytes prod 3)
    (hexOk : ∀ u : BitVec wBv.toNat, BvpEvalBv nodes assign b0 wBv.toNat u →
      BvpEvalBv nodes assign ex (wBv.toNat + ((wBv <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat)
        (if ((wBv <<< (OfNat.ofNat 1 : Nat)) &&& 1#64) != 0#64
         then BitVec.signExtend _ u else BitVec.zeroExtend _ u))
    (heyOk : ∀ u : BitVec wBv.toNat, BvpEvalBv nodes assign b1 wBv.toNat u →
      BvpEvalBv nodes assign ey (wBv.toNat + ((wBv <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat)
        (if ((wBv <<< (OfNat.ofNat 1 : Nat)) &&& 1#64) != 0#64
         then BitVec.signExtend _ u else BitVec.zeroExtend _ u))
    (hrhsEv : BvpEvalBv nodes assign rhs wBv.toNat (BitVec.ofNat wBv.toNat 0)) :
    BvpEvalBool nodes assign bvpNid (Bv.bvumulo x y) := by
  rw [hwwEq] at hPW; rw [hwEq] at hHW hHA
  have zextCast {bN eN : Nat} {v : BitVec w} (hv : BvpEvalBv nodes assign bN w v)
      (hf : ∀ u : BitVec wBv.toNat, BvpEvalBv nodes assign bN wBv.toNat u →
        BvpEvalBv nodes assign eN (wBv.toNat + ((wBv <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat)
          (if ((wBv <<< (OfNat.ofNat 1 : Nat)) &&& 1#64) != 0#64
           then BitVec.signExtend _ u else BitVec.zeroExtend _ u)) :
      BvpEvalBv nodes assign eN (w + w) (BitVec.zeroExtend (w + w) v) := by
    have h := hf (hwEq.symm ▸ v) (hwEq.symm ▸ hv)
    simp only [hshW.2, Bool.false_eq_true, ↓reduceIte] at h
    have hcast : ∀ (w1 k1 : Nat) (_ : w1 = w) (_ : k1 = w) (u : BitVec w1),
        u = (‹w1 = w› ▸ v) →
        BvpEvalBv nodes assign eN (w1 + k1) (BitVec.zeroExtend (w1 + k1) u) →
        BvpEvalBv nodes assign eN (w + w) (BitVec.zeroExtend (w + w) v) := by
      rintro _ _ rfl rfl _ rfl hu; exact hu
    exact hcast _ _ hwEq (hshW.1.trans hwEq) _ rfl h
  have hpEv := (bvpEvalBv_bin hp hPL hPO hPW hPA.symm hPB.symm
    (zextCast h0 hexOk) (zextCast h1' heyOk)).2.2.2.2.1 rfl
  have hhiEv := bvpEvalBv_extract hp hHL hHO hHW hHA hHB.symm hpEv
  have hzEv : BvpEvalBv nodes assign rhs w 0#w := by
    have hc : ∀ (wn : Nat) (_ : wn = w),
        BvpEvalBv nodes assign rhs wn (BitVec.ofNat wn 0) →
        BvpEvalBv nodes assign rhs w 0#w := by rintro _ rfl hu; exact hu
    exact hc wBv.toNat hwEq hrhsEv
  have heqEv := (bvpEvalBool_pred hp hEL hEO hEW hEA.symm hEB.symm hhiEv hzEv).1 rfl
  refine bvpEvalBool_iff_congr (bvpEvalBool_bnot hp hNL hNO hNW hNA.symm heqEv) ?_
  unfold Bv.bvumulo; rw [bv_umulOverflow_eq_hi, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]

private theorem bvp_smulo_eval_ok {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {w : Nat} (hwPos : 0 < w) {wBv : Val i64} (hwEq : wBv.toNat = w)
    (hwwEq : (wBv + wBv).toNat = w + w)
    (hshW : (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat = wBv.toNat ∧
      ((((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) &&& 1#64) != 0#64) = true)
    {bvpNid eqN hi rhs prod ex ey b0 b1 : Nat} {assign : BVExpr.Assignment} {x y : BitVec w}
    (h0 : BvpEvalBv nodes assign b0 w x) (h1' : BvpEvalBv nodes assign b1 w y)
    (hNL : bvpNid < u32At progBytes 3) (hNO : bvpNodeField progBytes bvpNid 0 = opBNot)
    (hNW : bvpNodeField progBytes bvpNid 1 = 1) (hNA : eqN = bvpNodeField progBytes bvpNid 2)
    (hEL : eqN < u32At progBytes 3) (hEO : bvpNodeField progBytes eqN 0 = opEq)
    (hEW : bvpNodeField progBytes eqN 1 = 1)
    (hEA : hi = bvpNodeField progBytes eqN 2) (hEB : rhs = bvpNodeField progBytes eqN 3)
    (hHL : hi < u32At progBytes 3) (hHO : bvpNodeField progBytes hi 0 = opExtract)
    (hHW : bvpNodeField progBytes hi 1 = wBv.toNat)
    (hHA : bvpNodeField progBytes hi 2 = wBv.toNat) (hHB : prod = bvpNodeField progBytes hi 3)
    (hPL : prod < u32At progBytes 3) (hPO : bvpNodeField progBytes prod 0 = opMul)
    (hPW : bvpNodeField progBytes prod 1 = (wBv + wBv).toNat)
    (hPA : ex = bvpNodeField progBytes prod 2) (hPB : ey = bvpNodeField progBytes prod 3)
    (hexOk : ∀ u : BitVec wBv.toNat, BvpEvalBv nodes assign b0 wBv.toNat u →
      BvpEvalBv nodes assign ex
        (wBv.toNat + (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat)
        (if (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) &&& 1#64) != 0#64
         then BitVec.signExtend _ u else BitVec.zeroExtend _ u))
    (heyOk : ∀ u : BitVec wBv.toNat, BvpEvalBv nodes assign b1 wBv.toNat u →
      BvpEvalBv nodes assign ey
        (wBv.toNat + (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat)
        (if (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) &&& 1#64) != 0#64
         then BitVec.signExtend _ u else BitVec.zeroExtend _ u))
    (hrhsMk : ∀ p : BitVec (w + w), BvpEvalBv nodes assign prod (w + w) p →
      BvpEvalBv nodes assign rhs w
        ((Nat.one_mul w).symm ▸ BitVec.replicate w (BitVec.extractLsb' (w - 1) 1 p))) :
    BvpEvalBool nodes assign bvpNid (Bv.bvsmulo x y) := by
  rw [hwwEq] at hPW; rw [hwEq] at hHW hHA
  have sextCast {bN eN : Nat} {v : BitVec w} (hv : BvpEvalBv nodes assign bN w v)
      (hf : ∀ u : BitVec wBv.toNat, BvpEvalBv nodes assign bN wBv.toNat u →
        BvpEvalBv nodes assign eN
          (wBv.toNat + (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat)
          (if (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) &&& 1#64) != 0#64
           then BitVec.signExtend _ u else BitVec.zeroExtend _ u)) :
      BvpEvalBv nodes assign eN (w + w) (BitVec.signExtend (w + w) v) := by
    have h := hf (hwEq.symm ▸ v) (hwEq.symm ▸ hv)
    simp only [hshW.2, ↓reduceIte] at h
    have hcast : ∀ (w1 k1 : Nat) (_ : w1 = w) (_ : k1 = w) (u : BitVec w1),
        u = (‹w1 = w› ▸ v) →
        BvpEvalBv nodes assign eN (w1 + k1) (BitVec.signExtend (w1 + k1) u) →
        BvpEvalBv nodes assign eN (w + w) (BitVec.signExtend (w + w) v) := by
      rintro _ _ rfl rfl _ rfl hu; exact hu
    exact hcast _ _ hwEq (hshW.1.trans hwEq) _ rfl h
  have hpEv := (bvpEvalBv_bin hp hPL hPO hPW hPA.symm hPB.symm
    (sextCast h0 hexOk) (sextCast h1' heyOk)).2.2.2.2.1 rfl
  have hhiEv := bvpEvalBv_extract hp hHL hHO hHW hHA hHB.symm hpEv
  have heqEv := (bvpEvalBool_pred hp hEL hEO hEW hEA.symm hEB.symm hhiEv (hrhsMk _ hpEv)).1 rfl
  refine bvpEvalBool_iff_congr (bvpEvalBool_bnot hp hNL hNO hNW hNA.symm heqEv) ?_
  unfold Bv.bvsmulo; rw [bv_smulOverflow_eq_hi hwPos, Bool.not_eq_true', beq_eq_false_iff_ne]

private theorem bvp_sdivo_eval_ok {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {w : Nat} (hwPos : 0 < w) {wBv : Val i64} (hwEq : wBv.toNat = w)
    {bvpNid e1 e2 im ao b0 b1 : Nat} {assign : BVExpr.Assignment} {x y : BitVec w}
    (h0 : BvpEvalBv nodes assign b0 w x) (h1' : BvpEvalBv nodes assign b1 w y)
    (hAL : bvpNid < u32At progBytes 3) (hAO : bvpNodeField progBytes bvpNid 0 = opGateAnd)
    (hAW : bvpNodeField progBytes bvpNid 1 = 1)
    (hAA : e1 = bvpNodeField progBytes bvpNid 2) (hAB : e2 = bvpNodeField progBytes bvpNid 3)
    (h1L : e1 < u32At progBytes 3) (h1O : bvpNodeField progBytes e1 0 = opEq)
    (h1W : bvpNodeField progBytes e1 1 = 1)
    (h1A : bvpNodeField progBytes e1 2 = b0) (h1B : im = bvpNodeField progBytes e1 3)
    (h2L : e2 < u32At progBytes 3) (h2O : bvpNodeField progBytes e2 0 = opEq)
    (h2W : bvpNodeField progBytes e2 1 = 1)
    (h2A : bvpNodeField progBytes e2 2 = b1) (h2B : ao = bvpNodeField progBytes e2 3)
    (himEv : BvpEvalBv nodes assign im wBv.toNat
      (if (1 : Val i64) = 0#64 then BitVec.allOnes wBv.toNat else BitVec.intMin wBv.toNat))
    (haoEv : BvpEvalBv nodes assign ao wBv.toNat
      (if (0 : Val i64) = 0#64 then BitVec.allOnes wBv.toNat else BitVec.intMin wBv.toNat)) :
    BvpEvalBool nodes assign bvpNid (Bv.bvsdivo x y) := by
  have him' : BvpEvalBv nodes assign im w (BitVec.intMin w) := by
    have h := himEv; simp only [show (1 : Val i64) ≠ 0#64 by decide, ↓reduceIte] at h
    have hc : ∀ (wn : Nat) (_ : wn = w),
        BvpEvalBv nodes assign im wn (BitVec.intMin wn) →
        BvpEvalBv nodes assign im w (BitVec.intMin w) := by rintro _ rfl hu; exact hu
    exact hc wBv.toNat hwEq h
  have hao' : BvpEvalBv nodes assign ao w (BitVec.allOnes w) := by
    have h := haoEv; simp only [show (0 : Val i64) = 0#64 from rfl, ↓reduceIte] at h
    have hc : ∀ (wn : Nat) (_ : wn = w),
        BvpEvalBv nodes assign ao wn (BitVec.allOnes wn) →
        BvpEvalBv nodes assign ao w (BitVec.allOnes w) := by rintro _ rfl hu; exact hu
    exact hc wBv.toNat hwEq h
  have handEv := (bvpEvalBool_gate hp hAL hAO hAW hAA.symm hAB.symm
    ((bvpEvalBool_pred hp h1L h1O h1W h1A h1B.symm h0 him').1 rfl)
    ((bvpEvalBool_pred hp h2L h2O h2W h2A h2B.symm h1' hao').1 rfl)).1 rfl
  refine bvpEvalBool_iff_congr handEv ?_
  unfold Bv.bvsdivo; rw [bv_sdivOverflow_eq hwPos, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]

private theorem bvp_nego_eval_ok {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {w : Nat} (hwPos : 0 < w) {wBv : Val i64} (hwEq : wBv.toNat = w)
    {bvpNid im b0 : Nat} {assign : BVExpr.Assignment} {x : BitVec w} {P : Prop}
    (hx : BvpEvalBv nodes assign b0 w x) (hiff : P ↔ Bv.bvnego x)
    (hEL : bvpNid < u32At progBytes 3) (hEO : bvpNodeField progBytes bvpNid 0 = opEq)
    (hEW : bvpNodeField progBytes bvpNid 1 = 1)
    (hEA : bvpNodeField progBytes bvpNid 2 = b0) (hEB : im = bvpNodeField progBytes bvpNid 3)
    (himEv : BvpEvalBv nodes assign im wBv.toNat
      (if (1 : Val i64) = 0#64 then BitVec.allOnes wBv.toNat else BitVec.intMin wBv.toNat)) :
    BvpEvalBool nodes assign bvpNid P := by
  have him' : BvpEvalBv nodes assign im w (BitVec.intMin w) := by
    have h := himEv; simp only [show (1 : Val i64) ≠ 0#64 by decide, ↓reduceIte] at h
    have hcast : ∀ (wn : Nat) (_ : wn = w),
        BvpEvalBv nodes assign im wn (BitVec.intMin wn) →
        BvpEvalBv nodes assign im w (BitVec.intMin w) := by rintro _ rfl hv; exact hv
    exact hcast wBv.toNat hwEq h
  have heqEv := (bvpEvalBool_pred hp hEL hEO hEW hEA hEB.symm hx him').1 rfl
  refine bvpEvalBool_iff_congr heqEv (Iff.trans ?_ hiff.symm)
  unfold Bv.bvnego; rw [bv_negOverflow_eq_intMin hwPos, beq_iff_eq]

public theorem cpc_bvp_check_bv_pred_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec)
    (hMR : Γ.Has "cpc_bvp_match_r" cpcBvpMatchRSpec)
    (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hC32 : Γ.Has "cpc_bvp_check_u32_const" cpcBvpCheckU32ConstSpec)
    (hCS : Γ.Has "cpc_bvp_check_const_special" cpcBvpCheckConstSpecialSpec)
    (hNeg : Γ.Has "cpc_bvp_check_neg" cpcBvpCheckNegSpec)
    (hExt : Γ.Has "cpc_bvp_check_ext" cpcBvpCheckExtSpec)
    (hSltN : Γ.Has "cpc_bvp_check_bv_slt_node" cpcBvpCheckBvSltNodeSpec) :
    ∀ xs m Q X, cpcBvpCheckBvPredSpec xs m Q X → Func.wp Γ cpc_bvp_check_bv_pred_body xs m Q X := by
  rintro ⟨workPtr, progPtr, tmapPtr, tid, bvpNid, ⟨⟩⟩ m Q X
    ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, hP, htidT, hsTid, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, rom,
    allSorts, allSyms, allNodes, ws, F, hctx, _, _, hstEq, hmFull⟩ := hP.dag
  obtain ⟨bval₀, ival₀, holds₀, hHom₀⟩ := artDagHom_exists_of_rawDagCtx hctx
  obtain ⟨hdag, hnbEq, _, hstIn0, hstCert, _, ⟨Rst, hmSt⟩, ⟨Rdag, hmDag⟩, hspAll⟩ :=
    artDag_setup hctx hstEq hmFull
  obtain ⟨Rp, hmProg⟩ := hP.progMem; obtain ⟨Rt, hmTmap⟩ := hP.tmapMem
  have htidD : tid.toNat < d.nNodes := Nat.lt_of_lt_of_le htidT hP.tmapBound.1
  obtain ⟨nr, hnr⟩ := art_dagView_nodeRec?_of_lt htidD
  have hnb := nodeRec_bounds_of_rawDagCtx hctx htidD hnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, hIn1B, _, _, _, _, _⟩
  unfold Func.wp cpc_bvp_check_bv_pred_body; c0s
  refine wp_st_in0 hmSt rfl hstIn0 ?_; c0s; refine wp_st_cert hmSt rfl hstCert ?_; c0s
  refine wp_dag_naddr hAddr hdag hmDag rfl rfl (hnbEq.symm ▸ htidD) fun ⟨Rn, hmNode⟩ => ?_
  dsimp only [Arg.val] at hmNode ⊢; c0s
  refine wp_nr_a0 hmNode rfl ?_; rw [ha0Eq]; c0s; refine wp_nr_a1 hmNode rfl ?_; rw [ha1Eq]; c0s
  refine wp_nr_opar hmNode rfl ?_; c0s; refine wp_nr_opar hmNode rfl ?_; c0s
  refine wp_jnz_split' (fun har1B => ?_) (fun _ => ?_)
  · have har1 : nr.ar = .inline1 := arity_eq_of_bv32 harEq (jnz_eq_t har1B) rfl
    jzr hret0, hopNegoB
    have hopNego : nr.op = NodeOp.bvnego.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq hopNegoB) rfl
    have ha0Lt : nr.a0.toNat < tid.toNat := (hIn1B har1).1
    obtain ⟨w, hwPos, hs0₀, _⟩ := (hHom₀.in1 tid.toNat htidD nr hnr har1).2.2.2.2.2.1 hopNego
    c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
      (by dsimp only [Arg.val]; rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha0Lt htidD)
      fun hsp0 => ?_
    dsimp only [Arg.val] at hsp0; rw [UInt32.toNat_toBitVec] at hsp0
    let wBv := rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&& (0xFFFFFFFF : Val i64)
    have hwEq : wBv.toNat = w := by
      simpa only [wBv, UInt32.toNat_toBitVec] using (spack_of_bv hs0₀ hsp0).2.2.2
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
    let b0 := auxRd32 tmapBs (4 * nr.a0.toNat)
    jzr hret0, hb0NeB; have hb0Ne : b0.toNat ≠ 0xFFFFFFFF := fun h =>
      jnz_ne hb0NeB (BitVec.eq_of_toNat_eq h)
    c0call hML; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun im him => ?_⟩
    c0call hCS; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
      hP.progFit.2, hmProg, fun rc hrc hok => ?_⟩
    c0fg; refine hQ rc hrc fun h1 bval _ _ assign hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
    obtain ⟨himLt, _, himEv⟩ := hok h1
    rcases him with rfl | ⟨hEL, hEO, hEW, hEA, hEB⟩
    · exact absurd himLt bvp_none_lt_absurd
    obtain ⟨w', _, hs0, hiff⟩ := (hHom.in1 tid.toNat htidD nr hnr har1).2.2.2.2.2.1 hopNego
    cases SmtSort.bv.inj (hs0₀.symm.trans hs0)
    exact bvp_nego_eval_ok hP.parsed hwPos hwEq (artTmap_get_bv htmap ha0Lt rfl hb0Ne hs0) hiff
      hEL hEO hEW hEA hEB (himEv assign)
  jzr hret0, har2B
  have har2 : nr.ar = .inline2 := arity_eq_of_bv32 harEq (jnz_eq har2B) rfl
  jzr hret0, hopGeUltB
  jzr hret0, hopLeSdivoB
  have hopLo : 0x005C ≤ nr.op.toNat := by
    have := jnz_ge_of_ult_f hopGeUltB
    change 0x005C ≤ ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32).toNat at this
    rwa [op_u16_toNat_eq hopEq] at this
  have hopHi : nr.op.toNat ≤ 0x006A := by
    have := jnz_ge_of_ult_f hopLeSdivoB
    change ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32).toNat ≤ 0x006A at this
    rwa [op_u16_toNat_eq hopEq] at this
  obtain ⟨w, hwPos, ha0Lt, ha1Lt, hs0₀, hs1₀⟩ :=
    (hHom₀.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.2.2.2.2.2 ⟨hopLo, hopHi⟩
  c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
    (by dsimp only [Arg.val]; rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha0Lt htidD)
    fun hsp0 => ?_
  dsimp only [Arg.val] at hsp0; rw [UInt32.toNat_toBitVec] at hsp0
  let wBv := rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&& (0xFFFFFFFF : Val i64)
  have hw28 : w < 2 ^ 28 := (spack_of_bv hs0₀ hsp0).2.1
  have hwEq : wBv.toNat = w := by
    simpa only [wBv, UInt32.toNat_toBitVec] using (spack_of_bv hs0₀ hsp0).2.2.2
  have hwSub1 : (wBv - (1 : Val i64)).toNat = w - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [hwEq, show (1 : Val i64).toNat = 1 from rfl]; omega)),
      hwEq, show (1 : Val i64).toNat = 1 from rfl]
  c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
    (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
  let b0 := auxRd32 tmapBs (4 * nr.a0.toNat)
  jzr hret0, hb0NeB; have hb0Ne : b0.toNat ≠ 0xFFFFFFFF := fun h =>
    jnz_ne hb0NeB (BitVec.eq_of_toNat_eq h)
  c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
    (UInt32.toNat_toBitVec nr.a1) (Nat.lt_trans ha1Lt htidT) ?_
  let b1 := auxRd32 tmapBs (4 * nr.a1.toNat)
  jzr hret0, hb1NeB; have hb1Ne : b1.toNat ≠ 0xFFFFFFFF := fun h =>
    jnz_ne hb1NeB (BitVec.eq_of_toNat_eq h)
  have closePred (hopC : NodeOp) (hEqOp : nr.op = hopC.toUInt16)
      (P : BitVec w → BitVec w → Prop)
      (hEvP : ∀ x y : BitVec w, evalArtBvPredOp? hopC.toUInt16 x y = some (P x y))
      {rc : Val i64} (hrc : rc = 0#64 ∨ rc = 1#64)
      (hmk : rc = 1#64 → ∀ assign (x y : BitVec w),
        BvpEvalBv nodes assign b0.toNat w x → BvpEvalBv nodes assign b1.toNat w y →
        BvpEvalBool nodes assign bvpNid.toNat (P x y)) :
      Q (rc, ()) m := by
    refine hQ rc hrc fun h1 bval _ _ assign hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
    have hiff := ((hHom.in2BoolCmp tid.toNat htidD nr hnr har2).2.2.2.2.2.2.2.1
      (P (bval w nr.a0.toNat) (bval w nr.a1.toNat))
      ⟨w, hwPos, hs0₀, hEqOp ▸ hEvP _ _⟩).2.2.2
    exact bvpEvalBool_iff_congr (hmk h1 assign _ _
      (artTmap_get_bv htmap ha0Lt rfl hb0Ne hs0₀)
      (artTmap_get_bv htmap ha1Lt rfl hb1Ne hs1₀)) hiff.symm
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc hrc hok => ?_⟩
    c0fg; refine closePred .bvult (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl)
      Bv.bvult (fun _ _ => rfl) hrc fun h1 _ _ _ h0 h1' => ?_
    obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1
    exact (bvpEvalBool_pred hP.parsed hL hO hW hA hB' h0 h1').2 rfl
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc hrc hok => ?_⟩
    c0fg; refine closePred .bvugt (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl)
      Bv.bvugt (fun _ _ => rfl) hrc fun h1 _ _ _ h0 h1' => ?_
    obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1
    exact (bvpEvalBool_pred hP.parsed hL hO hW hA hB' h1' h0).2 rfl
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun cmp hcmp => ?_⟩
    c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc hrc hok => ?_⟩
    c0fg; refine closePred .bvule (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl)
      Bv.bvule (fun _ _ => rfl) hrc fun h1 _ x y h0 h1' => ?_
    obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1
    rcases hcmp with ⟨rfl, _⟩ | ⟨hNL, hNO, hNW, hNA⟩
    · exact absurd hL bvp_none_lt_absurd
    have hnot := bvpEvalBool_bnot hP.parsed hNL hNO hNW hNA.symm
      ((bvpEvalBool_pred hP.parsed hL hO hW hA hB' h1' h0).2 rfl)
    exact bvpEvalBool_iff_congr hnot (bv_ule_iff_not_ult x y).symm
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun cmp hcmp => ?_⟩
    c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc hrc hok => ?_⟩
    c0fg; refine closePred .bvuge (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl)
      Bv.bvuge (fun _ _ => rfl) hrc fun h1 _ x y h0 h1' => ?_
    obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1
    rcases hcmp with ⟨rfl, _⟩ | ⟨hNL, hNO, hNW, hNA⟩
    · exact absurd hL bvp_none_lt_absurd
    have hnot := bvpEvalBool_bnot hP.parsed hNL hNO hNW hNA.symm
      ((bvpEvalBool_pred hP.parsed hL hO hW hA hB' h0 h1').2 rfl)
    exact bvpEvalBool_iff_congr hnot (bv_ule_iff_not_ult y x).symm
  have sltCast {cmpN : Nat} {assign : BVExpr.Assignment} {lN rN : Nat} {vl vr : BitVec w}
      (hl : BvpEvalBv nodes assign lN w vl) (hr : BvpEvalBv nodes assign rN w vr)
      (hf : ∀ (ul ur : BitVec wBv.toNat),
        BvpEvalBv nodes assign lN wBv.toNat ul → BvpEvalBv nodes assign rN wBv.toNat ur →
        BvpEvalBool nodes assign cmpN (Bv.bvslt ul ur)) :
      BvpEvalBool nodes assign cmpN (Bv.bvslt vl vr) := by
    have hc : ∀ (wn : Nat) (h : wn = w),
        (∀ ul ur : BitVec wn, BvpEvalBv nodes assign lN wn ul → BvpEvalBv nodes assign rN wn ur →
          BvpEvalBool nodes assign cmpN (Bv.bvslt ul ur)) →
        BvpEvalBool nodes assign cmpN (Bv.bvslt vl vr) := by rintro _ rfl hg; exact hg vl vr hl hr
    exact hc wBv.toNat hwEq hf
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · c0call hSltN; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
      hP.progFit.2, hwEq.symm ▸ hwPos, hmProg, fun rc hrc hok => by
        c0fg; exact closePred .bvslt (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvslt
          (fun _ _ => rfl) hrc fun h1 _ _ _ h0 h1' => sltCast h0 h1' ((hok h1).2 _)⟩
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · c0call hSltN; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
      hP.progFit.2, hwEq.symm ▸ hwPos, hmProg, fun rc hrc hok => by
        c0fg; exact closePred .bvsgt (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvsgt
          (fun _ _ => rfl) hrc fun h1 _ _ _ h0 h1' => sltCast h1' h0 ((hok h1).2 _)⟩
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun cmp hcmp => ?_⟩
    c0call hSltN; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
      hP.progFit.2, hwEq.symm ▸ hwPos, hmProg, fun rc hrc hok => by
        c0fg; refine closePred .bvsle (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvsle
          (fun _ _ => rfl) hrc fun h1 _ x y h0 h1' => ?_
        rcases hcmp with ⟨rfl, _⟩ | ⟨hNL, hNO, hNW, hNA⟩
        · exact absurd (hok h1).1 bvp_none_lt_absurd
        have hnot := bvpEvalBool_bnot hP.parsed hNL hNO hNW hNA.symm (sltCast h1' h0 ((hok h1).2 _))
        exact bvpEvalBool_iff_congr hnot (bv_sle_iff_not_slt x y).symm⟩
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun cmp hcmp => ?_⟩
    c0call hSltN; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
      hP.progFit.2, hwEq.symm ▸ hwPos, hmProg, fun rc hrc hok => by
        c0fg; refine closePred .bvsge (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvsge
          (fun _ _ => rfl) hrc fun h1 _ x y h0 h1' => ?_
        rcases hcmp with ⟨rfl, _⟩ | ⟨hNL, hNO, hNW, hNA⟩
        · exact absurd (hok h1).1 bvp_none_lt_absurd
        have hnot := bvpEvalBool_bnot hP.parsed hNL hNO hNW hNA.symm (sltCast h0 h1' ((hok h1).2 _))
        exact bvpEvalBool_iff_congr hnot (bv_sle_iff_not_slt y x).symm⟩
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc hrc hok => by
        c0fg; refine closePred .bvusubo (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvusubo
          (fun _ _ => rfl) hrc fun h1 _ x y h0 h1' => ?_
        obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1
        exact bvpEvalBool_iff_congr ((bvpEvalBool_pred hP.parsed hL hO hW hA hB' h0 h1').2 rfl)
          (by unfold Bv.bvusubo; rw [bv_usubOverflow_eq_ult])⟩
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · c0call hMR; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun s hs => ?_⟩
    c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc hrc hok => by
        c0fg; refine closePred .bvuaddo (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvuaddo
          (fun _ _ => rfl) hrc fun h1 _ x y h0 h1' => ?_
        obtain ⟨hSL, hSO, hSW, hSA, hSB⟩ := hok h1; rw [hwEq] at hSW
        rcases hs with rfl | ⟨hUL, hUO, hUW, hUB, hUA⟩
        · exact absurd hSL bvp_none_lt_absurd
        have hsEv := (bvpEvalBv_bin hP.parsed hSL hSO hSW hSA hSB h0 h1').2.2.2.1 rfl
        exact bvpEvalBool_iff_congr
          ((bvpEvalBool_pred hP.parsed hUL hUO hUW hUA.symm hUB hsEv h0).2 rfl)
          (by unfold Bv.bvuaddo; rw [bv_uaddOverflow_eq_ult])⟩
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun g0 hg0 => ?_⟩
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun g1 hg1 => ?_⟩
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun sx hsx => ?_⟩
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun sy hsy => ?_⟩
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun sx2 hsx2 => ?_⟩
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun srN hsrN => ?_⟩
    c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc1 hrc1 hok1 => ?_⟩
    jzr hret0, hrc1B
    obtain ⟨hsxL, hsxO, hsxW, hsxA, hsxB⟩ := hok1 (hrc1.resolve_left (jnz_ne hrc1B))
    c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc2 hrc2 hok2 => ?_⟩
    jzr hret0, hrc2B
    obtain ⟨hsyL, hsyO, hsyW, hsyA, hsyB⟩ := hok2 (hrc2.resolve_left (jnz_ne hrc2B))
    c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc3 hrc3 hok3 => ?_⟩
    jzr hret0, hrc3B
    obtain ⟨hsx2L, hsx2O, hsx2W, hsx2A, hsx2B⟩ := hok3 (hrc3.resolve_left (jnz_ne hrc3B))
    c0call hMR; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun res hres => ?_⟩
    c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc hrc hok => ?_⟩
    c0fg; refine closePred .bvsaddo (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvsaddo
      (fun _ _ => rfl) hrc fun h1 _ x y h0 h1' => ?_
    obtain ⟨hRL, hRO, hRW, hRA, hRB⟩ := hok h1; rw [hwEq] at hRW
    rw [hwSub1] at hsxB hsyB hsx2B
    rcases hres with rfl | ⟨hsrL, hsrO, hsrW, hsrB, hsrA⟩; · exact absurd hRL bvp_none_lt_absurd
    rcases hsx with ⟨rfl, _⟩ | ⟨h0L, h0O, h0W, h0A⟩; · exact absurd hsxL bvp_none_lt_absurd
    rcases hsy with ⟨rfl, _⟩ | ⟨_, _, _, h0B⟩; · exact absurd hsyL bvp_none_lt_absurd
    rcases hsx2 with ⟨rfl, _⟩ | ⟨h1L, h1O, h1W, h1A⟩; · exact absurd hsx2L bvp_none_lt_absurd
    rcases hsrN with ⟨rfl, _⟩ | ⟨_, _, _, h1B⟩; · exact absurd hsrL bvp_none_lt_absurd
    rcases hg0 with ⟨rfl, _⟩ | ⟨hNL, hNO, hNW, hNA⟩; · exact absurd h0L bvp_none_lt_absurd
    rcases hg1 with ⟨rfl, _⟩ | ⟨_, _, _, hNB⟩; · exact absurd h1L bvp_none_lt_absurd
    rw [hwSub1] at hsrB
    exact bvp_saddo_eval_ok hP.parsed hwPos h0 h1'
      hNL hNO hNW hNA hNB h0L h0O h0W h0A h0B h1L h1O h1W h1A h1B
      hsxL hsxO hsxW hsxA hsxB hsyL hsyO hsyW hsyA hsyB
      hsx2L hsx2O hsx2W hsx2A hsx2B hsrL hsrO hsrW hsrA hsrB hRL hRO hRW hRA hRB
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun g0 hg0 => ?_⟩
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun g1 hg1 => ?_⟩
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun sx hsx => ?_⟩
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun sy hsy => ?_⟩
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun sx2 hsx2 => ?_⟩
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun srN hsrN => ?_⟩
    c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc1 hrc1 hok1 => ?_⟩
    jzr hret0, hrc1B
    obtain ⟨hsxL, hsxO, hsxW, hsxA, hsxB⟩ := hok1 (hrc1.resolve_left (jnz_ne hrc1B))
    c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc2 hrc2 hok2 => ?_⟩
    jzr hret0, hrc2B
    obtain ⟨hsyL, hsyO, hsyW, hsyA, hsyB⟩ := hok2 (hrc2.resolve_left (jnz_ne hrc2B))
    c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc3 hrc3 hok3 => ?_⟩
    jzr hret0, hrc3B
    obtain ⟨hsx2L, hsx2O, hsx2W, hsx2A, hsx2B⟩ := hok3 (hrc3.resolve_left (jnz_ne hrc3B))
    c0call hMR; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun res hres => ?_⟩
    c0call hML; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun ny hny => ?_⟩
    c0call hNeg; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
      hP.progFit.2, hmProg, fun rc hrc hok => ?_⟩
    c0fg; refine closePred .bvssubo (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvssubo
      (fun _ _ => rfl) hrc fun h1 assign x y h0 h1' => ?_
    rcases hny with rfl | ⟨hRL, hRO, hRW, hRA, hRB⟩
    · exact absurd (hok h1).1 bvp_none_lt_absurd
    rw [hwEq] at hRW; rw [hwSub1] at hsxB hsyB hsx2B
    rcases hres with rfl | ⟨hsrL, hsrO, hsrW, hsrB, hsrA⟩; · exact absurd hRL bvp_none_lt_absurd
    rcases hsx with ⟨rfl, _⟩ | ⟨h0L, h0O, h0W, h0A⟩; · exact absurd hsxL bvp_none_lt_absurd
    rcases hsy with ⟨rfl, _⟩ | ⟨_, _, _, h0B⟩; · exact absurd hsyL bvp_none_lt_absurd
    rcases hsx2 with ⟨rfl, _⟩ | ⟨h1L, h1O, h1W, h1A⟩; · exact absurd hsx2L bvp_none_lt_absurd
    rcases hsrN with ⟨rfl, _⟩ | ⟨_, _, _, h1B⟩; · exact absurd hsrL bvp_none_lt_absurd
    rcases hg0 with ⟨rfl, _⟩ | ⟨hNL, hNO, hNW, hNA⟩; · exact absurd h0L bvp_none_lt_absurd
    rcases hg1 with ⟨rfl, _⟩ | ⟨_, _, _, hNB⟩; · exact absurd h1L bvp_none_lt_absurd
    rw [hwSub1] at hsrB
    exact bvp_ssubo_eval_ok hP.parsed hwPos hwEq h0 h1'
      hNL hNO hNW hNA hNB h0L h0O h0W h0A h0B h1L h1O h1W h1A h1B
      hsxL hsxO hsxW hsxA hsxB hsyL hsyO hsyW hsyA hsyB
      hsx2L hsx2O hsx2W hsx2A hsx2B hsrL hsrO hsrW hsrA hsrB hRL hRO hRW hRA hRB
      ((hok h1).2.2 assign)
  have hwwEq : (wBv + wBv).toNat = w + w := by
    rw [BitVec.toNat_add, hwEq, Nat.mod_eq_of_lt (by omega)]
  have hshW := bv_shl1_props (d := wBv) (by rw [hwEq]; omega)
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun eqN heqN => ?_⟩
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun hi hhi => ?_⟩
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun rhs hrhs => ?_⟩
    c0call hML; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun prod hprod => ?_⟩
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun ex hex => ?_⟩
    jzr hret0, hexNeB
    rcases hex with ⟨rfl, _⟩ | ⟨hPL, hPO, hPW, hPA⟩; · exact absurd rfl (jnz_ne hexNeB)
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun ey hey => ?_⟩
    jzr hret0, heyNeB
    rcases hey with ⟨rfl, _⟩ | ⟨_, _, _, hPB⟩; · exact absurd rfl (jnz_ne heyNeB)
    c0call hExt; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
      hP.progFit.2, hwEq.symm ▸ hwPos,
      by change wBv.toNat + ((wBv <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat < 2 ^ 60
         rw [hshW.1, hwEq]; omega,
      hmProg, fun rc1 hrc1 hok1 => ?_⟩
    jzr hret0, hrc1B; have hexOk := hok1 (hrc1.resolve_left (jnz_ne hrc1B))
    c0call hExt; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
      hP.progFit.2, hwEq.symm ▸ hwPos,
      by change wBv.toNat + ((wBv <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat < 2 ^ 60
         rw [hshW.1, hwEq]; omega,
      hmProg, fun rc2 hrc2 hok2 => ?_⟩
    jzr hret0, hrc2B; have heyOk := hok2 (hrc2.resolve_left (jnz_ne hrc2B))
    c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
      hP.progFit.2, by decide, hmProg, fun rc hrc hok => ?_⟩
    c0fg; refine closePred .bvumulo (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvumulo
      (fun _ _ => rfl) hrc fun h1 assign x y h0 h1' => ?_
    obtain ⟨hrhsLt, _, hrhsEv⟩ := hok h1
    rcases hprod with rfl | ⟨hHL, hHO, hHW, hHA, hHB⟩; · exact absurd hPL bvp_none_lt_absurd
    rcases hhi with ⟨rfl, _⟩ | ⟨hEL, hEO, hEW, hEA⟩; · exact absurd hHL bvp_none_lt_absurd
    rcases hrhs with ⟨rfl, _⟩ | ⟨_, _, _, hEB⟩; · exact absurd hrhsLt bvp_none_lt_absurd
    rcases heqN with ⟨rfl, _⟩ | ⟨hNL, hNO, hNW, hNA⟩; · exact absurd hEL bvp_none_lt_absurd
    exact bvp_umulo_eval_ok hP.parsed hwEq hwwEq ⟨hshW.1, hshW.2.1⟩ h0 h1'
      hNL hNO hNW hNA hEL hEO hEW hEA hEB hHL hHO hHW hHA hHB hPL hPO hPW hPA hPB
      (hexOk assign) (heyOk assign) (hrhsEv assign)
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun eqN heqN => ?_⟩
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun hi hhi => ?_⟩
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun rhs hrhs => ?_⟩
    c0call hML; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun prod hprod => ?_⟩
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun ex hex => ?_⟩
    jzr hret0, hexNeB
    rcases hex with ⟨rfl, _⟩ | ⟨hPL, hPO, hPW, hPA⟩; · exact absurd rfl (jnz_ne hexNeB)
    c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
      hmProg, fun ey hey => ?_⟩
    jzr hret0, heyNeB
    rcases hey with ⟨rfl, _⟩ | ⟨_, _, _, hPB⟩; · exact absurd rfl (jnz_ne heyNeB)
    have hsmulBound :
        wBv.toNat + (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat < 2 ^ 60 := by
      rw [hshW.2.2.1, hwEq]; omega
    c0call hExt; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
      hP.progFit.2, hwEq.symm ▸ hwPos, hsmulBound, hmProg, fun rc1 hrc1 hok1 => ?_⟩
    jzr hret0, hrc1B; have hexOk := hok1 (hrc1.resolve_left (jnz_ne hrc1B))
    c0call hExt; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
      hP.progFit.2, hwEq.symm ▸ hwPos, hsmulBound, hmProg, fun rc2 hrc2 hok2 => ?_⟩
    jzr hret0, hrc2B; have heyOk := hok2 (hrc2.resolve_left (jnz_ne hrc2B))
    have finishSmulo {rc : Val i64} (hrc : rc = 0#64 ∨ rc = 1#64)
        (hRhs : rc = 1#64 → rhs.toNat < u32At progBytes 3 ∧
          ∀ assign (p : BitVec (w + w)),
            BvpEvalBv nodes assign prod.toNat (w + w) p →
            BvpEvalBv nodes assign rhs.toNat w
              ((Nat.one_mul w).symm ▸ BitVec.replicate w (BitVec.extractLsb' (w - 1) 1 p))) :
        Q (rc, ()) m := by
      refine closePred .bvsmulo (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvsmulo
        (fun _ _ => rfl) hrc fun h1 assign x y h0 h1' => ?_
      obtain ⟨hrhsLt, hrhsMk⟩ := hRhs h1
      rcases hprod with rfl | ⟨hHL, hHO, hHW, hHA, hHB⟩; · exact absurd hPL bvp_none_lt_absurd
      rcases hhi with ⟨rfl, _⟩ | ⟨hEL, hEO, hEW, hEA⟩; · exact absurd hHL bvp_none_lt_absurd
      rcases hrhs with ⟨rfl, _⟩ | ⟨_, _, _, hEB⟩; · exact absurd hrhsLt bvp_none_lt_absurd
      rcases heqN with ⟨rfl, _⟩ | ⟨hNL, hNO, hNW, hNA⟩; · exact absurd hEL bvp_none_lt_absurd
      exact bvp_smulo_eval_ok hP.parsed hwPos hwEq hwwEq ⟨hshW.2.2.1, hshW.2.2.2⟩ h0 h1'
        hNL hNO hNW hNA hEL hEO hEW hEA hEB hHL hHO hHW hHA hHB hPL hPO hPW hPA hPB
        (hexOk assign) (heyOk assign) (hrhsMk assign)
    c0s; refine wp_jnz_split' (fun hw1B => ?_) (fun _ => ?_)
    · have hw1 : w = 1 := hwEq.symm.trans (congrArg BitVec.toNat (jnz_eq_t hw1B))
      c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
        fun rc hrc hok => ?_⟩
      c0fg; refine finishSmulo hrc fun h1 => ?_
      obtain ⟨hRL, hRO, hRW, hRA, hRB⟩ := hok h1
      refine ⟨hRL, fun assign p hpEv => ?_⟩
      have hex := bvpEvalBv_extract hP.parsed hRL hRO hRW hRA hRB hpEv
      revert p hpEv hex; generalize w = wn at hw1 ⊢; subst hw1; intro p _ hex
      have hrep1 (z : BitVec 1) : (Nat.one_mul 1).symm ▸ BitVec.replicate 1 z = z := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; have : i = 0 := by omega
        subst this; simp
      rw [Nat.sub_self, hrep1]; exact hex
    · c0call hMR; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
        fun lmsb hlmsb => ?_⟩
      c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
        fun rc hrc hok => ?_⟩
      c0fg; refine finishSmulo hrc fun h1 => ?_
      obtain ⟨hLL, hLO, hLW, hLA, hLB⟩ := hok h1; rw [hwSub1] at hLA
      rcases hlmsb with rfl | ⟨hRL, hRO, hRW, hRB, hRA⟩
      · exact absurd hLL bvp_none_lt_absurd
      rw [hwEq] at hRW hRB
      refine ⟨hRL, fun assign p hpEv => ?_⟩
      exact bvpEvalBv_replicate hP.parsed hRL hRO hRW hRA.symm hRB (Nat.one_mul w).symm
        (bvpEvalBv_extract hP.parsed hLL hLO hLW hLA hLB hpEv)
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => by c0fg; exact hret0)
  c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
    hmProg, fun e1 he1 => ?_⟩
  c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
    hmProg, fun e2 he2 => ?_⟩
  c0call hML; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
    fun im him => ?_⟩
  c0call hML; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
    fun ao hao => ?_⟩
  c0call hCS; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
    hP.progFit.2, hmProg, fun rc1 hrc1 hok1 => ?_⟩
  jzr hret0, hrc1B; obtain ⟨himLt, _, himEv⟩ := hok1 (hrc1.resolve_left (jnz_ne hrc1B))
  c0call hCS; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
    hP.progFit.2, hmProg, fun rc hrc hok2 => ?_⟩
  c0fg; refine closePred .bvsdivo (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvsdivo
    (fun _ _ => rfl) hrc fun h2 assign x y h0 h1' => ?_
  obtain ⟨haoLt, _, haoEv⟩ := hok2 h2
  rcases him with rfl | ⟨h1L, h1O, h1W, h1A, h1B⟩; · exact absurd himLt bvp_none_lt_absurd
  rcases hao with rfl | ⟨h2L, h2O, h2W, h2A, h2B⟩; · exact absurd haoLt bvp_none_lt_absurd
  rcases he1 with ⟨rfl, _⟩ | ⟨hAL, hAO, hAW, hAA⟩; · exact absurd h1L bvp_none_lt_absurd
  rcases he2 with ⟨rfl, _⟩ | ⟨_, _, _, hAB⟩; · exact absurd h2L bvp_none_lt_absurd
  exact bvp_sdivo_eval_ok hP.parsed hwPos hwEq h0 h1'
    hAL hAO hAW hAA hAB h1L h1O h1W h1A h1B h2L h2O h2W h2A h2B (himEv assign) (haoEv assign)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
