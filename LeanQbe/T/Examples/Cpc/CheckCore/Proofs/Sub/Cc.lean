/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
import LeanQbe.T.Examples.GrindCheckers.CC.Proofs3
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
# Congruence Closure (`CC01`) Helper & Dispatcher WP Proofs (`Cpc.CheckCore.Proofs.Sub.Cc`)

FrameCalc WP proofs (`<= std3`, `set_option framecalc.check true`) for the 10 `CC01` and shared
auxiliary helpers in `Cpc.CheckCore.Src.SubCcLfk`:

1. `cpc_aux_rd32_wp` (`cpcAuxRd32Spec`)
2. `cpc_aux_rd64_wp` (`cpcAuxRd64Spec`)
3. `cpc_cert_aux_off_wp` (`cpcCertAuxOffSpec`)
4. `cpc_node_lit_base_wp` (`cpcNodeLitBaseSpec`)
5. `cpc_node_lit_bound_wp` (`cpcNodeLitBoundSpec`)
6. `cpc_sym_addr_wp` (`cpcSymAddrSpec`)
7. `cpc_eq_matches_wp` (`cpcEqMatchesSpec`)
8. `cpc_lit_justifies_eq_wp` (`cpcLitJustifiesEqSpec`)
9. `cpc_justify_eq_wp` (`cpcJustifyEqSpec`)
10. `cpc_check_sub_cc_wp` (`cpcCheckSubCcSpec`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 1. Bit-Packing & Header Layout Arithmetic Helpers -/

private theorem bv64_or_shl_eq_add {a c : BitVec 64} {k : Nat}
    (_hk : k < 64) (ha : a.toNat < 2 ^ k) :
    a ||| (c <<< k) = a + (c <<< k) := by
  have hand : (a &&& (c <<< k)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi64
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]; by_cases hik : i < k
    · rw [BitVec.getLsbD_shiftLeft]; simp [hik]
    · have haBit : a.getLsbD i = false := by
        change a.toNat.testBit i = false
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hik)))
      rw [haBit, Bool.false_and]
  exact (BitVec.add_eq_or_of_and_eq_zero _ _ hand).symm

private theorem pack_u8x4_eq_ofNat {x0 x1 x2 x3 : Nat}
    (h0 : x0 < 256) (h1 : x1 < 256) (h2 : x2 < 256) (h3 : x3 < 256) :
    BitVec.setWidth 64 (BitVec.ofNat 32 x0) |||
      (BitVec.setWidth 64 (BitVec.ofNat 32 x1) <<< (8 : Nat)) |||
      (BitVec.setWidth 64 (BitVec.ofNat 32 x2) <<< (16 : Nat)) |||
      (BitVec.setWidth 64 (BitVec.ofNat 32 x3) <<< (24 : Nat)) =
      BitVec.ofNat 64 (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3) := by
  have hv : ∀ {x : Nat}, x < 256 → (BitVec.setWidth 64 (BitVec.ofNat 32 x)).toNat = x := by
    intro x hx
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))]
  have hs1 : (BitVec.setWidth 64 (BitVec.ofNat 32 x1) <<< (8 : Nat)).toNat = 256 * x1 := by
    rw [BitVec.toNat_shiftLeft, hv h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hs2 : (BitVec.setWidth 64 (BitVec.ofNat 32 x2) <<< (16 : Nat)).toNat = 65536 * x2 := by
    rw [BitVec.toNat_shiftLeft, hv h2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hs3 : (BitVec.setWidth 64 (BitVec.ofNat 32 x3) <<< (24 : Nat)).toNat = 16777216 * x3 := by
    rw [BitVec.toNat_shiftLeft, hv h3, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have he1 := bv64_or_shl_eq_add (a := BitVec.setWidth 64 (BitVec.ofNat 32 x0))
    (c := BitVec.setWidth 64 (BitVec.ofNat 32 x1)) (k := 8) (by decide) (by rw [hv h0]; exact h0)
  have ha01 : (BitVec.setWidth 64 (BitVec.ofNat 32 x0) +
      (BitVec.setWidth 64 (BitVec.ofNat 32 x1) <<< (8 : Nat))).toNat = x0 + 256 * x1 := by
    rw [BitVec.toNat_add, hv h0, hs1, Nat.mod_eq_of_lt (by omega)]
  have he2 := bv64_or_shl_eq_add
    (a := BitVec.setWidth 64 (BitVec.ofNat 32 x0) +
      (BitVec.setWidth 64 (BitVec.ofNat 32 x1) <<< (8 : Nat)))
    (c := BitVec.setWidth 64 (BitVec.ofNat 32 x2)) (k := 16) (by decide) (by rw [ha01]; omega)
  have ha02 : (BitVec.setWidth 64 (BitVec.ofNat 32 x0) +
      (BitVec.setWidth 64 (BitVec.ofNat 32 x1) <<< (8 : Nat)) +
      (BitVec.setWidth 64 (BitVec.ofNat 32 x2) <<< (16 : Nat))).toNat =
      x0 + 256 * x1 + 65536 * x2 := by
    rw [BitVec.toNat_add, ha01, hs2, Nat.mod_eq_of_lt (by omega)]
  have he3 := bv64_or_shl_eq_add
    (a := BitVec.setWidth 64 (BitVec.ofNat 32 x0) +
      (BitVec.setWidth 64 (BitVec.ofNat 32 x1) <<< (8 : Nat)) +
      (BitVec.setWidth 64 (BitVec.ofNat 32 x2) <<< (16 : Nat)))
    (c := BitVec.setWidth 64 (BitVec.ofNat 32 x3)) (k := 24) (by decide) (by rw [ha02]; omega)
  rw [he1, he2, he3]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, ha02, hs3, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

private theorem bv64_align8_add_shl2_loc {off : Nat} (n : BitVec 32) (hoff : off < 2 ^ 44) :
    ((BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< (2 : Nat))) + 7#64) &&& ~~~7#64 =
      BitVec.ofNat 64 (Wire.align8 (off + 4 * n.toNat)) := by
  have hn := n.isLt
  have hsh : BitVec.setWidth 64 n <<< (2 : Nat) = BitVec.ofNat 64 (4 * n.toNat) := by
    rw [← show BitVec.setWidth 64 n <<< 2#64 = BitVec.setWidth 64 n <<< (2 : Nat) from
      BitVec.shiftLeft_eq']
    exact bv32_sw64_shl2_eq n
  rw [hsh]
  have hsum : (BitVec.ofNat 64 off + BitVec.ofNat 64 (4 * n.toNat)).toNat = off + 4 * n.toNat := by
    rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega),
      bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hnot7 : (~~~7#64 : BitVec 64) = 0xFFFFFFFFFFFFFFF8#64 := by decide
  rw [hnot7, bv64_align8_eq (by rw [hsum]; omega), hsum]

private theorem cert_auxOff_bv {cert : List UInt8} (hcf : RawCertFramed cert) :
    let ch := certHdrAt cert
    let cPoolOff : BitVec 64 :=
      64#64 + ((BitVec.setWidth 64 ch.n_sorts_x + BitVec.setWidth 64 ch.n_syms_x +
        BitVec.setWidth 64 ch.n_nodes_x) <<< (4 : Nat))
    let cLitOff : BitVec 64 :=
      ((cPoolOff + (BitVec.setWidth 64 ch.n_pool_x <<< (2 : Nat))) + 7#64) &&& ~~~7#64
    let cStepOff : BitVec 64 := cLitOff + (BitVec.setWidth 64 ch.n_lit_x <<< (3 : Nat))
    (((cStepOff + (BitVec.setWidth 64 ch.step_words <<< (2 : Nat))) + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 ch.toWire.layout.auxOff ∧
    cLitOff = BitVec.ofNat 64 ch.toWire.layout.litXOff := by
  dsimp only; have hcb := certLayout_bounds hcf; dsimp only at hcb
  rcases hcb with ⟨_, _, _, hpool, _, _, hlit, hstep, _, _, haux, _, _, _⟩
  have hS := (certHdrAt cert).n_sorts_x.isLt
  have hSy := (certHdrAt cert).n_syms_x.isLt
  have hN := (certHdrAt cert).n_nodes_x.isLt
  have hP := (certHdrAt cert).n_pool_x.isLt
  have hL := (certHdrAt cert).n_lit_x.isLt
  have hpoolB : (64#64 : BitVec 64) +
      ((BitVec.setWidth 64 (certHdrAt cert).n_sorts_x +
        BitVec.setWidth 64 (certHdrAt cert).n_syms_x +
        BitVec.setWidth 64 (certHdrAt cert).n_nodes_x) <<< (4 : Nat)) =
      BitVec.ofNat 64 (certHdrAt cert).toWire.layout.poolXOff := by
    have h1 := bv64_hdr_off3_eq (certHdrAt cert).n_sorts_x (certHdrAt cert).n_syms_x
      (certHdrAt cert).n_nodes_x
    rw [hpool]; exact h1
  have hpBnd : (certHdrAt cert).toWire.layout.poolXOff < 2 ^ 38 := by
    have : (certHdrAt cert).toWire.nSortsX.toNat < 2 ^ 32 := hS
    have : (certHdrAt cert).toWire.nSymsX.toNat < 2 ^ 32 := hSy
    have : (certHdrAt cert).toWire.nNodesX.toNat < 2 ^ 32 := hN
    omega
  have hlitB : (((BitVec.ofNat 64 (certHdrAt cert).toWire.layout.poolXOff +
      (BitVec.setWidth 64 (certHdrAt cert).n_pool_x <<< (2 : Nat))) + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (certHdrAt cert).toWire.layout.litXOff := by
    rw [bv64_align8_add_shl2_loc (certHdrAt cert).n_pool_x (by omega), hlit]; rfl
  have hlBnd : (certHdrAt cert).toWire.layout.litXOff < 2 ^ 39 := by
    rw [hlit]; unfold Wire.align8
    have : (certHdrAt cert).toWire.nPoolX.toNat = (certHdrAt cert).n_pool_x.toNat := rfl
    omega
  have hstepB : BitVec.ofNat 64 (certHdrAt cert).toWire.layout.litXOff +
      (BitVec.setWidth 64 (certHdrAt cert).n_lit_x <<< (3 : Nat)) =
      BitVec.ofNat 64 (certHdrAt cert).toWire.layout.stepOff := by
    change BitVec.ofNat 64 _ + (BitVec.setWidth 64 (certHdrAt cert).n_lit_x <<< 3#64) = _
    rw [bv32_sw64_shl3_eq]
    have hln : (certHdrAt cert).toWire.nLitX.toNat = (certHdrAt cert).n_lit_x.toNat := rfl
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega),
      hstep, hln, bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsBnd : (certHdrAt cert).toWire.layout.stepOff < 2 ^ 42 := by
    have hln : (certHdrAt cert).toWire.nLitX.toNat = (certHdrAt cert).n_lit_x.toNat := rfl
    omega
  have hauxB : (((BitVec.ofNat 64 (certHdrAt cert).toWire.layout.stepOff +
      (BitVec.setWidth 64 (certHdrAt cert).step_words <<< (2 : Nat))) + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (certHdrAt cert).toWire.layout.auxOff := by
    rw [bv64_align8_add_shl2_loc (certHdrAt cert).step_words (by omega), haux]; rfl
  rw [hpoolB, hlitB, hstepB, hauxB]; exact ⟨rfl, rfl⟩

private theorem prob_litOff_bv {in0 : List UInt8} (hpf : RawProbFramed in0) :
    let ph := probHdrAt in0
    let pPoolOff : BitVec 64 :=
      64#64 + ((BitVec.setWidth 64 ph.n_sorts + BitVec.setWidth 64 ph.n_syms +
        BitVec.setWidth 64 ph.n_nodes) <<< (4 : Nat))
    (((pPoolOff + (BitVec.setWidth 64 ph.n_pool <<< (2 : Nat))) + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 ph.toWire.layout.litOff := by
  dsimp only; have hpb := probLayout_bounds hpf; dsimp only at hpb
  rcases hpb with ⟨_, _, _, hpool, _, _, hlit, _, _, _, _, _, _, _, _⟩
  have hS := (probHdrAt in0).n_sorts.isLt
  have hSy := (probHdrAt in0).n_syms.isLt
  have hN := (probHdrAt in0).n_nodes.isLt
  have hpoolB : (64#64 : BitVec 64) +
      ((BitVec.setWidth 64 (probHdrAt in0).n_sorts +
        BitVec.setWidth 64 (probHdrAt in0).n_syms +
        BitVec.setWidth 64 (probHdrAt in0).n_nodes) <<< (4 : Nat)) =
      BitVec.ofNat 64 (probHdrAt in0).toWire.layout.poolOff := by
    have h1 := bv64_hdr_off3_eq (probHdrAt in0).n_sorts (probHdrAt in0).n_syms
      (probHdrAt in0).n_nodes
    rw [hpool]; exact h1
  have hpBnd : (probHdrAt in0).toWire.layout.poolOff < 2 ^ 38 := by
    have : (probHdrAt in0).toWire.nSorts.toNat < 2 ^ 32 := hS
    have : (probHdrAt in0).toWire.nSyms.toNat < 2 ^ 32 := hSy
    have : (probHdrAt in0).toWire.nNodes.toNat < 2 ^ 32 := hN
    omega
  rw [hpoolB, bv64_align8_add_shl2_loc (probHdrAt in0).n_pool (by omega), hlit]; rfl

local macro "step_ch_cc" ch:ident hm:term : tactic =>
  `(tactic| first
    | refine wp_load_hdr64_u32 8 $hm (congrArg (_ + ·) rfl)
        (CpcCertHdr.toBytes_length $ch) (by decide) (CpcCertHdr.slice_n_sorts_x $ch) ?_
    | refine wp_load_hdr64_u32 12 $hm (congrArg (_ + ·) rfl)
        (CpcCertHdr.toBytes_length $ch) (by decide) (CpcCertHdr.slice_n_syms_x $ch) ?_
    | refine wp_load_hdr64_u32 16 $hm (congrArg (_ + ·) rfl)
        (CpcCertHdr.toBytes_length $ch) (by decide) (CpcCertHdr.slice_n_nodes_x $ch) ?_
    | refine wp_load_hdr64_u32 20 $hm (congrArg (_ + ·) rfl)
        (CpcCertHdr.toBytes_length $ch) (by decide) (CpcCertHdr.slice_n_pool_x $ch) ?_
    | refine wp_load_hdr64_u32 24 $hm (congrArg (_ + ·) rfl)
        (CpcCertHdr.toBytes_length $ch) (by decide) (CpcCertHdr.slice_n_lit_x $ch) ?_
    | refine wp_load_hdr64_u32 32 $hm (congrArg (_ + ·) rfl)
        (CpcCertHdr.toBytes_length $ch) (by decide) (CpcCertHdr.slice_step_words $ch) ?_
    | refine wp_load_hdr64_u32 44 $hm (congrArg (_ + ·) rfl)
        (CpcCertHdr.toBytes_length $ch) (by decide) (CpcCertHdr.slice_aux_bytes $ch) ?_)

local macro "step_ph_cc" ph:ident hm:term : tactic =>
  `(tactic| first
    | refine wp_load_hdr64_u32 8 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_sorts $ph) ?_
    | refine wp_load_hdr64_u32 12 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_syms $ph) ?_
    | refine wp_load_hdr64_u32 16 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_nodes $ph) ?_
    | refine wp_load_hdr64_u32 20 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_pool $ph) ?_
    | refine wp_load_hdr64_u32 24 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_lit $ph) ?_)

/-! ## 2. Auxiliary Readers & Header Offset Helpers (`1..6`) -/

public theorem cpc_aux_rd32_wp (Γ : Env)
    (hRd8 : Γ.Has "cpc_rd_u8" cpcRdU8Spec) :
    ∀ xs m Q X, cpcAuxRd32Spec xs m Q X →
      Func.wp Γ cpc_aux_rd32_body xs m Q X := by
  rintro ⟨subBase, byteOff, ⟨⟩⟩ m Q X ⟨base, bs, baseByte, R, hsub, hfit, hlen, hm, hQ⟩
  have ho1 : (byteOff + (1 : Val i64)).toNat = byteOff.toNat + 1 := by
    change (byteOff + 1#64).toNat = byteOff.toNat + 1
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have ho2 : (byteOff + (2 : Val i64)).toNat = byteOff.toNat + 2 := by
    change (byteOff + 2#64).toNat = byteOff.toNat + 2
    rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  have ho3 : (byteOff + (3 : Val i64)).toNat = byteOff.toNat + 3 := by
    change (byteOff + 3#64).toNat = byteOff.toNat + 3
    rw [BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp cpc_aux_rd32_body
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd8
  refine ⟨base, bs, baseByte, R, hsub, hfit, by omega, hm, ?_⟩
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd8
  refine ⟨base, bs, baseByte, R, hsub, hfit, by rw [ho1]; omega, hm, ?_⟩
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd8
  refine ⟨base, bs, baseByte, R, hsub, hfit, by rw [ho2]; omega, hm, ?_⟩
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd8
  refine ⟨base, bs, baseByte, R, hsub, hfit, by rw [ho3]; omega, hm, ?_⟩
  c0_hfast_nogrp_nobound; rw [ho1, ho2, ho3]
  change Q (BitVec.setWidth 64 (BitVec.ofNat 32 (bs.getD (baseByte + byteOff.toNat) 0).toNat) |||
      (BitVec.setWidth 64 (BitVec.ofNat 32 (bs.getD (baseByte + (byteOff.toNat + 1)) 0).toNat) <<<
        (8 : Nat)) |||
      (BitVec.setWidth 64 (BitVec.ofNat 32 (bs.getD (baseByte + (byteOff.toNat + 2)) 0).toNat) <<<
        (16 : Nat)) |||
      (BitVec.setWidth 64 (BitVec.ofNat 32 (bs.getD (baseByte + (byteOff.toNat + 3)) 0).toNat) <<<
        (24 : Nat)), ()) m
  rw [pack_u8x4_eq_ofNat
    (bs.getD (baseByte + byteOff.toNat) 0).toNat_lt
    (bs.getD (baseByte + (byteOff.toNat + 1)) 0).toNat_lt
    (bs.getD (baseByte + (byteOff.toNat + 2)) 0).toNat_lt
    (bs.getD (baseByte + (byteOff.toNat + 3)) 0).toNat_lt]
  simpa [auxRd32, Nat.add_assoc] using hQ

public theorem cpc_aux_rd64_wp (Γ : Env)
    (hAuxRd32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec) :
    ∀ xs m Q X, cpcAuxRd64Spec xs m Q X →
      Func.wp Γ cpc_aux_rd64_body xs m Q X := by
  rintro ⟨subBase, byteOff, ⟨⟩⟩ m Q X ⟨base, bs, baseByte, R, hsub, hfit, hlen, hm, hQ⟩
  have ho4 : (byteOff + (4 : Val i64)).toNat = byteOff.toNat + 4 := by
    change (byteOff + 4#64).toNat = byteOff.toNat + 4
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp cpc_aux_rd64_body
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAuxRd32
  refine ⟨base, bs, baseByte, R, hsub, hfit, by omega, hm, ?_⟩
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAuxRd32
  refine ⟨base, bs, baseByte, R, hsub, hfit, by rw [ho4]; omega, hm, ?_⟩
  c0_hfast_nogrp_nobound; rw [ho4, ← Nat.add_assoc]
  exact hQ

public theorem cpc_cert_aux_off_wp (Γ : Env) :
    ∀ xs m Q X, cpcCertAuxOffSpec xs m Q X →
      Func.wp Γ cpc_cert_aux_off_body xs m Q X := by
  rintro ⟨certPtr, ⟨⟩⟩ m Q X ⟨cert, R, hcf, hfit, hm, hQ⟩
  let ch := certHdrAt cert
  have hmCh := bytes_focus_certHdr hcf.1 (by omega) hm
  unfold Func.wp cpc_cert_aux_off_body; repeat ((try c0_hstraight); step_ch_cc ch hmCh)
  c0_hfast_nogrp_nobound; dsimp only [Val, i64, i32]
  simp only [show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl,
    show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl]
  rw [(cert_auxOff_bv hcf).1]; exact hQ

public theorem cpc_node_lit_base_wp (Γ : Env) :
    ∀ xs m Q X, cpcNodeLitBaseSpec xs m Q X →
      Func.wp Γ cpc_node_lit_base_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, nid, ⟨⟩⟩ m Q X ⟨in0, cert, R, hdag, hm, hQ⟩
  unfold RawDagFramed at hdag; dsimp only at hdag; simp only [↓reduceIte] at hdag
  rcases hdag with ⟨hpf, hin0Fit, hcf, hcertFit, _, _, _⟩
  let ph := probHdrAt in0
  let ch := certHdrAt cert
  have hmPh := bytes_focus_probHdr hpf.1 (by omega)
    (show (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m by framecalc using hm)
  have hmCh := bytes_focus_certHdr hcf.1 (by omega)
    (show (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m by framecalc using hm)
  unfold Func.wp cpc_node_lit_base_body; (try c0_hstraight); step_ph_cc ph hmPh; c0_hstraight
  have hnN : ph.toWire.nNodes.toNat = ph.n_nodes.toNat := rfl
  refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
  · have hlt : nid.toNat < ph.toWire.nNodes.toNat := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hltB; rw [hnN]; simpa [BitVec.ult] using hltB
    repeat ((try c0_hstraight); step_ph_cc ph hmPh)
    c0_hfast_nogrp_nobound; dsimp only [Val, i64, i32]
    simp only [show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl,
      show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl]
    rw [prob_litOff_bv hpf]; simpa [ph, hlt] using hQ
  · have hnotLt : ¬ nid.toNat < ph.toWire.nNodes.toNat := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hgeB; rw [hnN]; simpa [BitVec.ult] using hgeB
    repeat ((try c0_hstraight); step_ch_cc ch hmCh)
    c0_hfast_nogrp_nobound; dsimp only [Val, i64, i32]
    simp only [show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl,
      show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl]
    rw [(cert_auxOff_bv hcf).2]; simpa [ph, ch, hnotLt] using hQ

public theorem cpc_node_lit_bound_wp (Γ : Env) :
    ∀ xs m Q X, cpcNodeLitBoundSpec xs m Q X →
      Func.wp Γ cpc_node_lit_bound_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, nid, ⟨⟩⟩ m Q X ⟨in0, cert, R, hdag, hm, hQ⟩
  unfold RawDagFramed at hdag; dsimp only at hdag; simp only [↓reduceIte] at hdag
  rcases hdag with ⟨hpf, hin0Fit, hcf, hcertFit, _, _, _⟩
  let ph := probHdrAt in0
  let ch := certHdrAt cert
  have hmPh := bytes_focus_probHdr hpf.1 (by omega)
    (show (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m by framecalc using hm)
  have hmCh := bytes_focus_certHdr hcf.1 (by omega)
    (show (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m by framecalc using hm)
  unfold Func.wp cpc_node_lit_bound_body; (try c0_hstraight); step_ph_cc ph hmPh; c0_hstraight
  have hnN : ph.toWire.nNodes.toNat = ph.n_nodes.toNat := rfl
  refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
  · have hlt : nid.toNat < ph.toWire.nNodes.toNat := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hltB; rw [hnN]; simpa [BitVec.ult] using hltB
    (try c0_hstraight); step_ph_cc ph hmPh; c0_hfast_nogrp_nobound
    have hEq : ph.n_lit = ph.toWire.nLit.toBitVec := rfl
    rw [hEq]; simpa [ph, hlt] using hQ
  · have hnotLt : ¬ nid.toNat < ph.toWire.nNodes.toNat := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hgeB; rw [hnN]; simpa [BitVec.ult] using hgeB
    (try c0_hstraight); step_ch_cc ch hmCh; c0_hfast_nogrp_nobound
    have hEq : ch.n_lit_x = ch.toWire.nLitX.toBitVec := rfl
    rw [hEq]; simpa [ph, ch, hnotLt] using hQ

public theorem cpc_sym_addr_wp (Γ : Env) :
    ∀ xs m Q X, cpcSymAddrSpec xs m Q X →
      Func.wp Γ cpc_sym_addr_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, symId, ⟨⟩⟩ m Q X ⟨in0, cert, R, hdag, _hsymBnd, hm, hQ⟩
  unfold RawDagFramed at hdag; dsimp only at hdag; simp only [↓reduceIte] at hdag
  rcases hdag with ⟨hpf, hin0Fit, hcf, hcertFit, _, _, _⟩
  let ph := probHdrAt in0
  let ch := certHdrAt cert
  have hmPh := bytes_focus_probHdr hpf.1 (by omega)
    (show (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m by framecalc using hm)
  have hmCh := bytes_focus_certHdr hcf.1 (by omega)
    (show (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m by framecalc using hm)
  unfold Func.wp cpc_sym_addr_body; (try c0_hstraight); step_ph_cc ph hmPh; c0_hstraight
  have hnSy : ph.toWire.nSyms.toNat = ph.n_syms.toNat := rfl
  have hnS : ph.toWire.nSorts.toNat = ph.n_sorts.toNat := rfl
  have hnSx : ch.toWire.nSortsX.toNat = ch.n_sorts_x.toNat := rfl
  refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
  · have hlt : symId.toNat < ph.toWire.nSyms.toNat := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hltB
      rw [hnSy]; simpa [BitVec.ult] using hltB
    (try c0_hstraight); step_ph_cc ph hmPh; c0_hfast_nogrp_nobound
    dsimp only [Val, i64, i32]; have hoff : in0Ptr + (64 : BitVec 64) +
        ((BitVec.setWidth 64 ph.n_sorts + BitVec.setWidth 64 symId) <<< (4 : Nat)) =
        in0Ptr + BitVec.ofNat 64 (64 + 16 * (ph.toWire.nSorts.toNat + symId.toNat)) := by
      have hS := ph.n_sorts.isLt
      have hI := symId.isLt
      have hadd : (BitVec.setWidth 64 ph.n_sorts + BitVec.setWidth 64 symId).toNat =
          ph.toWire.nSorts.toNat + symId.toNat := by
        rw [hnS, BitVec.toNat_add, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
          Nat.mod_eq_of_lt (by omega)]
      have hsh : ((BitVec.setWidth 64 ph.n_sorts + BitVec.setWidth 64 symId) <<< (4 : Nat)) =
          BitVec.ofNat 64 (16 * (ph.toWire.nSorts.toNat + symId.toNat)) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, hadd, Nat.shiftLeft_eq,
          bv64_ofNat_toNat_of_lt (by rw [hnS]; omega), Nat.mod_eq_of_lt (by rw [hnS]; omega)]
        omega
      rw [hsh, show (64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ptr_add_ofNat_assoc]
    rw [hoff]; simpa [ph, hlt] using hQ
  · have hnotLt : ¬ symId.toNat < ph.toWire.nSyms.toNat := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hgeB
      rw [hnSy]; simpa [BitVec.ult] using hgeB
    (try c0_hstraight); step_ch_cc ch hmCh
    (try c0_hstraight); step_ph_cc ph hmPh; c0_hfast_nogrp_nobound
    dsimp only [Val, i64, i32]; have hoff : certPtr + (64 : BitVec 64) +
        ((BitVec.setWidth 64 ch.n_sorts_x +
          BitVec.setWidth 64 (symId - ph.n_syms)) <<< (4 : Nat)) =
        certPtr + BitVec.ofNat 64
          (64 + 16 * (ch.toWire.nSortsX.toNat + (symId.toNat - ph.toWire.nSyms.toNat))) := by
      have hSx := ch.n_sorts_x.isLt
      have hI := symId.isLt
      have hsub : (symId - ph.n_syms).toNat = symId.toNat - ph.toWire.nSyms.toNat := by
        rw [hnSy]; exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [← hnSy]; omega))
      have hadd : (BitVec.setWidth 64 ch.n_sorts_x +
          BitVec.setWidth 64 (symId - ph.n_syms)).toNat =
          ch.toWire.nSortsX.toNat + (symId.toNat - ph.toWire.nSyms.toNat) := by
        rw [hnSx, BitVec.toNat_add, bv32_setWidth64_toNat, bv32_setWidth64_toNat, hsub,
          Nat.mod_eq_of_lt (by omega)]
      have hsh : ((BitVec.setWidth 64 ch.n_sorts_x +
          BitVec.setWidth 64 (symId - ph.n_syms)) <<< (4 : Nat)) =
          BitVec.ofNat 64
            (16 * (ch.toWire.nSortsX.toNat + (symId.toNat - ph.toWire.nSyms.toNat))) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, hadd, Nat.shiftLeft_eq,
          bv64_ofNat_toNat_of_lt (by rw [hnSx]; omega), Nat.mod_eq_of_lt (by rw [hnSx]; omega)]
        omega
      rw [hsh, show (64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ptr_add_ofNat_assoc]
    rw [hoff]; simpa [ph, ch, hnotLt] using hQ

/-! ## 3. Equality & Literal Justification Helpers (`7..8`) -/

private theorem op_ar_eq_inline2_iff {rawOpAr wantOp : BitVec 32} {nr : NodeRec}
    (hwant : wantOp.toNat < 2 ^ 16)
    (hlo : (rawOpAr &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat)
    (hhi : (rawOpAr >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat) :
    (rawOpAr = (wantOp ||| (2#32 <<< 16))) ↔
      (nr.ar = .inline2 ∧ nr.op = UInt16.ofNat wantOp.toNat) := by
  have hrhsLo : ((wantOp ||| (2#32 <<< 16)) &&& 0xFFFF#32) = wantOp := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi32
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hi16 : i < 16
    · have hm : (0xFFFF#32 : BitVec 32).getLsbD i = true := by
        simp only [BitVec.getLsbD_ofNat, hi32, decide_true, Bool.true_and]
        change (2 ^ 16 - 1).testBit i = true
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi16
      simp [hi16, hm]
    · have hm : (0xFFFF#32 : BitVec 32).getLsbD i = false := by
        simp only [BitVec.getLsbD_ofNat, hi32, decide_true, Bool.true_and]
        change (2 ^ 16 - 1).testBit i = false
        rw [Nat.testBit_two_pow_sub_one]; simp [hi16]
      have hw : wantOp.getLsbD i = false := by
        change wantOp.toNat.testBit i = false
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hwant (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi16)))
      simp [hm, hw]
  have hrhsHi : ((wantOp ||| (2#32 <<< 16)) >>> 16) = 2#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi32
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hi16 : i < 16
    · have hw : wantOp.getLsbD (16 + i) = false := by
        change wantOp.toNat.testBit (16 + i) = false
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hwant (Nat.pow_le_pow_right (by decide) (by omega)))
      have hsub : 16 + i - 16 = i := by omega
      rw [hw, hsub]; grind
    · have hge32 : ¬ (16 + i < 32) := by omega
      have h2 : (2#32 : BitVec 32).getLsbD i = false := by
        change (2 : Nat).testBit i = false
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega)))
      have hw : wantOp.getLsbD (16 + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [hge32, hw, h2]
  constructor
  · intro heq
    have h1 : BitVec.ofNat 32 nr.op.toNat = wantOp := by rw [← hlo, heq, hrhsLo]
    have h2 : BitVec.ofNat 32 nr.ar.toUInt16.toNat = 2#32 := by rw [← hhi, heq, hrhsHi]
    have hopN : nr.op.toNat = wantOp.toNat := by
      have := congrArg BitVec.toNat h1
      have hlt : nr.op.toNat < 2 ^ 32 := Nat.lt_trans nr.op.toBitVec.isLt (by decide)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; exact this
    have harN : nr.ar.toUInt16.toNat = 2 := by
      have := congrArg BitVec.toNat h2
      have hlt : nr.ar.toUInt16.toNat < 2 ^ 32 :=
        Nat.lt_trans nr.ar.toUInt16.toBitVec.isLt (by decide)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; exact this
    have har : nr.ar = .inline2 := by
      cases hc : nr.ar <;> rw [hc] at harN <;> first | rfl | cases harN
    have hop : nr.op = UInt16.ofNat wantOp.toNat :=
      UInt16.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by
        change nr.op.toNat = wantOp.toNat % 65536
        rw [hopN, Nat.mod_eq_of_lt hwant]))
    exact ⟨har, hop⟩
  · rintro ⟨har, hop⟩
    have hopN : nr.op.toNat = wantOp.toNat := by
      rw [hop]; change wantOp.toNat % 65536 = wantOp.toNat; exact Nat.mod_eq_of_lt hwant
    have hloEq : (rawOpAr &&& 0xFFFF#32) = ((wantOp ||| (2#32 <<< 16)) &&& 0xFFFF#32) := by
      rw [hlo, hrhsLo, hopN, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hhiEq : (rawOpAr >>> 16) = ((wantOp ||| (2#32 <<< 16)) >>> 16) := by
      rw [hhi, hrhsHi, har]; rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi32
    by_cases hi16 : i < 16
    · have h1 := congrArg (fun b : BitVec 32 => b.getLsbD i) hloEq
      have hm : (0xFFFF#32 : BitVec 32).getLsbD i = true := by
        simp only [BitVec.getLsbD_ofNat, hi32, decide_true, Bool.true_and]
        change (2 ^ 16 - 1).testBit i = true
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi16
      simpa [BitVec.getLsbD_and, hm] using h1
    · have h1 := congrArg (fun b : BitVec 32 => b.getLsbD (i - 16)) hhiEq
      have hsub : 16 + (i - 16) = i := by omega
      have hlt16 : i - 16 < 32 := by omega
      simpa [BitVec.getLsbD_ushiftRight, hlt16, hsub] using h1

private theorem nodeRec_of_lt_nNodes {p : Prob} {c : Cert} {tid : Nat}
    (h : tid < p.nodes.size + c.nodesX.size) :
    ∃ nr, (⟨p, c⟩ : DagView).nodeRec? tid = some nr := by
  unfold DagView.nodeRec?; dsimp only; by_cases hlt : tid < p.nodes.size
  · exact ⟨p.nodes[tid], by simp [hlt]⟩
  · have hltX : tid - p.nodes.size < c.nodesX.size := by omega
    exact ⟨c.nodesX[tid - p.nodes.size], by simp [hlt, hltX]⟩

public theorem cpc_eq_matches_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) :
    ∀ xs m Q X, cpcEqMatchesSpec xs m Q X →
      Func.wp Γ cpc_eq_matches_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, tid, t1, t2, wantOp, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, htidLt, hwant16, hm, hQ⟩
  have hinv := rawDagCtx_inv hctx; dsimp only at hinv
  rcases hinv with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _, _,
    _, _, _, _, _, _, _⟩
  have htidBnd : tid.toNat < rawNodeBound true in0 cert := by
    unfold rawNodeBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr, ← hnP, ← hnC]; exact htidLt
  rcases nodeRec_of_lt_nNodes htidLt with ⟨nr, hnr⟩
  have hnb := nodeRec_bounds_of_rawDagCtx hctx (by unfold DagView.nNodes; exact htidLt) hnr
  dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _⟩
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    unfold cpcBufs; simpa [sep_assoc] using hm
  unfold Func.wp cpc_eq_matches_body
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  refine ⟨true, in0, cert, R, hctx.1, htidBnd, hmBufs, ?_⟩
  obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hctx.1 htidBnd hmBufs
  let raw := rawNodeRec in0 cert tid.toNat
  change (bytes (rawNodeAddr in0Ptr certPtr in0 cert tid.toNat) raw.toBytes ⋆ Rnode) m at hmNode
  have hopIff := op_ar_eq_inline2_iff hwant16 hopLo hopHi
  (try c0_hstraight); refine wp_load_bytes_off 8 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
    (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide)
    raw.slice_op_ar ?_
  c0_hstraight; refine wp_jnz_split' (fun hneB => ?_) (fun heqB => ?_)
  · have hne : raw.op_ar ≠ (wantOp ||| (2#32 <<< 16)) := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hneB; exact of_decide_eq_true hneB
    c0_hfast_nogrp_nobound
    have hfalse : subEqMatchesB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
        (UInt16.ofNat wantOp.toNat) = false := by
      unfold subEqMatchesB; rw [hnr]; dsimp only; apply Bool.eq_false_iff.mpr; intro ht
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      have har2 : nr.ar = .inline2 := by
        cases hc : nr.ar <;> rw [hc] at ht <;> first | rfl | cases ht.1.1
      exact hne (hopIff.mpr ⟨har2, ht.1.2⟩)
    simpa [hfalse] using hQ
  · have heq : raw.op_ar = (wantOp ||| (2#32 <<< 16)) := by
      dsimp only [Arg.val] at heqB; change (raw.op_ar != (wantOp ||| (2#32 <<< 16))) = false at heqB
      exact Classical.byContradiction fun h => by
        have htr : (raw.op_ar != (wantOp ||| (2#32 <<< 16))) = true := bne_iff_ne.mpr h
        rw [htr] at heqB; cases heqB
    rcases hopIff.mp heq with ⟨har2, hopW⟩
    have hu32_iff : ∀ (u : UInt32) (v : BitVec 32),
        (u.toBitVec == v) = (u == UInt32.ofBitVec v) := by
      intro u v
      cases h : u == UInt32.ofBitVec v
      · have hne : u ≠ UInt32.ofBitVec v := beq_eq_false_iff_ne.mp h
        exact beq_false_of_ne fun hb => hne (UInt32.toBitVec_inj.mp hb)
      · have he : u = UInt32.ofBitVec v := beq_iff_eq.mp h
        rw [he]; simp
    refine wp_join0_same ((nr.a0 == UInt32.ofBitVec t1 && nr.a1 == UInt32.ofBitVec t2) = false)
      (fun _ hfirstF => ?_)
      (fun _ hJ1 => ?_)
    · dsimp only [Blocks.get]
      refine wp_join_same (ts := [i64])
        (fun (r, ()) =>
          r = if (nr.a0 == UInt32.ofBitVec t2 && nr.a1 == UInt32.ofBitVec t1) then 1#64 else 0#64)
        (fun _ (r, ()) hrEq => ?_)
        (fun _ hJ2 => ?_)
      · subst hrEq
        c0_hfast_nogrp_nobound
        have hsub : subEqMatchesB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
            (UInt16.ofNat wantOp.toNat) =
            (nr.a0 == UInt32.ofBitVec t2 && nr.a1 == UInt32.ofBitVec t1) := by
          unfold subEqMatchesB; rw [hnr]; dsimp only
          rw [har2, hopW, show (ArityCode.inline2 == .inline2) = true from rfl]; simp [hfirstF]
        rw [hsub] at hQ; exact hQ
      · refine wp_load_bytes_zero rfl (by decide) hmNode rfl
          (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide)
          raw.slice_a0 ?_
        c0_hstraight; refine wp_jnz_split' (fun ha0T2 => ?_) (fun ha0NeT2 => ?_)
        · c0_hstraight
          refine wp_load_bytes_off 4 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
            (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide)
            raw.slice_a1 ?_
          c0_hstraight; refine wp_jnz_split' (fun ha1T1 => ?_) (fun ha1NeT1 => ?_)
          · c0_hfast_nogrp_nobound; apply hJ2
            have h0 : (nr.a0 == UInt32.ofBitVec t2) = true := by
              rw [← hu32_iff, ← ha0Eq]; exact ha0T2
            have h1 : (nr.a1 == UInt32.ofBitVec t1) = true := by
              rw [← hu32_iff, ← ha1Eq]; exact ha1T1
            simp [h0, h1]
          · c0_hfast_nogrp_nobound; apply hJ2
            have h1 : (nr.a1 == UInt32.ofBitVec t1) = false := by
              rw [← hu32_iff, ← ha1Eq]; exact ha1NeT1
            simp [h1]
        · c0_hfast_nogrp_nobound; apply hJ2
          have h0 : (nr.a0 == UInt32.ofBitVec t2) = false := by
            rw [← hu32_iff, ← ha0Eq]; exact ha0NeT2
          simp [h0]
    · refine wp_load_bytes_zero rfl (by decide) hmNode rfl
        (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide)
        raw.slice_a0 ?_
      c0_hstraight; refine wp_jnz_split' (fun ha0T1 => ?_) (fun ha0NeT1 => ?_)
      · c0_hstraight
        refine wp_load_bytes_off 4 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
          (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide)
          raw.slice_a1 ?_
        c0_hstraight; refine wp_jnz_split' (fun ha1T2 => ?_) (fun ha1NeT2 => ?_)
        · c0_hfast_nogrp_nobound
          have h0 : (nr.a0 == UInt32.ofBitVec t1) = true := by
            rw [← hu32_iff, ← ha0Eq]; exact ha0T1
          have h1 : (nr.a1 == UInt32.ofBitVec t2) = true := by
            rw [← hu32_iff, ← ha1Eq]; exact ha1T2
          have htrue : subEqMatchesB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
              (UInt16.ofNat wantOp.toNat) = true := by
            unfold subEqMatchesB; rw [hnr]; dsimp only
            rw [har2, hopW, show (ArityCode.inline2 == .inline2) = true from rfl]; simp [h0, h1]
          rw [htrue] at hQ; exact hQ
        · c0_hfast_nogrp_nobound; apply hJ1
          have h1 : (nr.a1 == UInt32.ofBitVec t2) = false := by
            rw [← hu32_iff, ← ha1Eq]; exact ha1NeT2
          simp [h1]
      · c0_hfast_nogrp_nobound; apply hJ1
        have h0 : (nr.a0 == UInt32.ofBitVec t1) = false := by
          rw [← hu32_iff, ← ha0Eq]; exact ha0NeT1
        simp [h0]

public theorem cpc_lit_justifies_eq_wp (Γ : Env)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hEqM : Γ.Has "cpc_eq_matches" cpcEqMatchesSpec) :
    ∀ xs m Q X, cpcLitJustifiesEqSpec xs m Q X →
      Func.wp Γ cpc_lit_justifies_eq_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, tid, t1, t2, isDiseq, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, htidLt, hm, hQ⟩
  unfold Func.wp cpc_lit_justifies_eq_body
  c0_hstraight; refine wp_jnz_split' (fun hd0B => ?_) (fun hdNzB => ?_)
  · have hd0 : (isDiseq != 0#32) = false := by
      dsimp only [Arg.val] at hd0B; have heq : isDiseq = 0#32 := of_decide_eq_true hd0B
      simp [heq]
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hEqM
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
      hctx, htidLt, by decide, hm, ?_⟩
    c0_hfast_nogrp_nobound; simpa [subLitJustifiesEqB, hd0, NodeOp.toUInt16] using hQ
  · have hd1 : (isDiseq != 0#32) = true := by
      dsimp only [Arg.val] at hdNzB; have hne : isDiseq ≠ 0#32 := of_decide_eq_false hdNzB
      exact bne_iff_ne.mpr hne
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hEqM
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
      hctx, htidLt, by decide, hm, ?_⟩
    c0_hstraight; refine wp_jnz_split' (fun hdist1 => ?_) (fun hdist0 => ?_)
    · c0_hfast_nogrp_nobound
      have h14 : UInt16.ofNat (BitVec.toNat (14 : Val i32)) = NodeOp.distinct.toUInt16 := rfl
      have hdistT : subEqMatchesB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
          NodeOp.distinct.toUInt16 = true := by
        dsimp only [Arg.val] at hdist1; rw [h14] at hdist1
        cases h : subEqMatchesB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
            NodeOp.distinct.toUInt16
        · rw [h] at hdist1; cases hdist1
        · rfl
      unfold subLitJustifiesEqB at hQ; rw [hd1, Bool.not_true, hdistT] at hQ
      exact hQ
    · have h14 : UInt16.ofNat (BitVec.toNat (14 : Val i32)) = NodeOp.distinct.toUInt16 := rfl
      have hdistF : subEqMatchesB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
          NodeOp.distinct.toUInt16 = false := by
        dsimp only [Arg.val] at hdist0; rw [h14] at hdist0
        cases h : subEqMatchesB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
            NodeOp.distinct.toUInt16
        · rfl
        · rw [h] at hdist0; cases hdist0
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hUnwrap
      refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
        hctx, htidLt, hm, ?_⟩
      c0_hstraight
      have hunwEq : dagUnwrapNot? ⟨p, c⟩ tid.toNat = subUnwrapNot? ⟨p, c⟩ tid.toNat := rfl
      refine wp_jnz_split' (fun hnoneB => ?_) (fun hsomeB => ?_)
      · c0_hfast_nogrp_nobound
        have hfalse : subLitJustifiesEqB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
            (isDiseq != 0#32) = false := by
          dsimp only [Arg.val] at hnoneB; rw [hunwEq] at hnoneB
          unfold subLitJustifiesEqB; rw [hd1, Bool.not_true, hdistF]
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hs : subUnwrapNot? ⟨p, c⟩ tid.toNat with
          | none => rfl
          | some a =>
            rw [hs] at hnoneB; have haEq : a.toBitVec = 0xFFFFFFFF#32 := of_decide_eq_true hnoneB
            have haNone : a = noneId := UInt32.toBitVec_inj.mp haEq
            simp [haNone]
        rw [hfalse] at hQ; exact hQ
      · dsimp only [Arg.val] at hsomeB
        rw [hunwEq] at hsomeB ⊢; cases hs : subUnwrapNot? ⟨p, c⟩ tid.toNat with
        | none => simp [hs] at hsomeB
        | some inner =>
          rw [hs] at hsomeB
          have hneNone : inner ≠ noneId := fun he => by
            subst he; simp [noneId] at hsomeB
          have hinnerLt : inner.toNat < p.nodes.size + c.nodesX.size := by
            unfold subUnwrapNot? at hs; cases hnr : (⟨p, c⟩ : DagView).nodeRec? tid.toNat with
            | none => simp [hnr] at hs
            | some nr =>
              rw [hnr] at hs; dsimp only at hs
              by_cases hc : (nr.ar == .inline1 && nr.op == NodeOp.not.toUInt16) = true
              · simp only [hc, ↓reduceIte, Option.some.injEq] at hs
                subst hs
                simp only [Bool.and_eq_true] at hc
                have har1 : nr.ar = .inline1 := by
                  cases ha : nr.ar <;> rw [ha] at hc <;> first | rfl | cases hc.1
                have hnb := nodeRec_bounds_of_rawDagCtx hctx
                  (by unfold DagView.nNodes; exact htidLt) hnr
                have ha0Lt := (hnb.2.2.2.2.2.2.2.2.2.2.2.1 har1).1
                omega
              · simp [hc] at hs
          (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hEqM
          refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
            hctx, hinnerLt, by decide, hm, ?_⟩
          c0_hfast_nogrp_nobound
          have h13 : UInt16.ofNat (BitVec.toNat (13 : Val i32)) = NodeOp.eq.toUInt16 := rfl
          have hneB : (inner != noneId) = true := bne_iff_ne.mpr hneNone
          have hinnerN : inner.toBitVec.toNat = inner.toNat := rfl
          have hcond : subLitJustifiesEqB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1)
              (UInt32.ofBitVec t2) (isDiseq != 0#32) =
              subEqMatchesB ⟨p, c⟩ inner.toBitVec.toNat (UInt32.ofBitVec t1)
                (UInt32.ofBitVec t2) (UInt16.ofNat (BitVec.toNat (13 : Val i32))) := by
            unfold subLitJustifiesEqB; rw [hd1, Bool.not_true, hdistF]
            simp only [Bool.false_eq_true, ↓reduceIte, hs, hneB, Bool.true_and, h13, hinnerN]
          rw [hcond] at hQ; exact hQ

/-! ## 4. Clause Equality Justification (`9. cpc_justify_eq_wp`) -/

private theorem rawResolvePrems?_mem_of_mem {stepIdx : Nat} {fw : List (BitVec 32)} :
    ∀ {prems : List FactId} {premTerms : List TermId} {pf : FactId},
      rawResolvePrems? stepIdx (decodeRawFacts fw stepIdx) prems = some premTerms →
      pf ∈ prems →
      pf.toNat < stepIdx ∧
      fw.getD pf.toNat 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
      UInt32.ofBitVec (fw.getD pf.toNat 0xFFFFFFFF#32) ∈ premTerms
  | [], _, _, _, hmem => nomatch hmem
  | q :: rest, premTerms, pf, hres, hmem => by
    unfold rawResolvePrems? at hres; by_cases hlt : q.toNat < stepIdx
    · simp only [hlt, ↓reduceIte] at hres
      rw [decodeRawFacts_getElem? fw stepIdx q.toNat hlt] at hres
      by_cases hne : fw.getD q.toNat 0xFFFFFFFF#32 = 0xFFFFFFFF#32
      · rw [hne] at hres; simp at hres
      · simp only [hne, ↓reduceIte] at hres
        cases htail : rawResolvePrems? stepIdx (decodeRawFacts fw stepIdx) rest with
        | none => simp [htail] at hres
        | some tids =>
          rw [htail, Option.some.injEq] at hres; subst hres
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact ⟨hlt, hne, List.mem_cons_self ..⟩
          · rcases rawResolvePrems?_mem_of_mem htail hrest with ⟨h1, h2, h3⟩
            exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩
    · simp [hlt] at hres

private theorem poolForNode_rd_u32_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {cur idx : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (_hcur : cur < (⟨p, c⟩ : DagView).nNodes)
    (hidx : idx < ((⟨p, c⟩ : DagView).poolForNode cur).size)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) :
    ∃ (base : BitVec 64) (bs : List UInt8) (baseWord : Nat) (Rp : Mem 64 → Prop),
      rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ cur))
        in0Ptr certPtr in0 cert = base + BitVec.ofNat 64 (4 * baseWord) ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      4 * (baseWord + idx) + 4 ≤ bs.length ∧
      (bytes base bs ⋆ Rp) m ∧
      ((⟨p, c⟩ : DagView).poolForNode cur)[idx] =
        UInt32.ofNat (u32AtBytes bs (baseWord + idx)) := by
  have hinv := rawDagCtx_inv hctx; dsimp only at hinv
  rcases hinv with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _⟩
  rcases hctx with ⟨hdag, hsp, hdc, _, _, _⟩
  unfold RawDagFramed at hdag; dsimp only at hdag; simp only [↓reduceIte] at hdag
  rcases hdag with ⟨_, hin0Fit, _, hcertFit, _, _, _⟩
  by_cases hlt : cur < p.nodes.size
  · have hnotLe : ¬ (probHdrAt in0).toWire.nNodes.toNat ≤ cur := by
      rw [← hpHdr, ← hnP]; omega
    have hdecF : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ cur) = false :=
      decide_eq_false hnotLe
    have hidxP : idx < p.pool.size := by simpa [DagView.poolForNode, hlt] using hidx
    rcases prob_pool_eq_u32AtBytes hsp hidxP with ⟨hmod4, hbnd, helem⟩
    refine ⟨in0Ptr, in0, p.header.layout.poolOff / 4, bytes certPtr cert ⋆ R, ?_, hin0Fit,
      by omega, by framecalc using hm, ?_⟩
    · rw [hdecF]; unfold rawLocalPoolBase; simp only [Bool.false_eq_true, ↓reduceIte, ← hpHdr]
      congr 1; congr 1; omega
    · simp only [DagView.poolForNode, hlt, ↓reduceIte]; exact helem
  · have hle : (probHdrAt in0).toWire.nNodes.toNat ≤ cur := by
      rw [← hpHdr, ← hnP]; omega
    have hdecT : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ cur) = true :=
      decide_eq_true hle
    have hidxC : idx < c.poolX.size := by simpa [DagView.poolForNode, hlt] using hidx
    rcases cert_poolX_eq_u32AtBytes hdc hidxC with ⟨hmod4, hbnd, helem⟩
    refine ⟨certPtr, cert, c.header.layout.poolXOff / 4, bytes in0Ptr in0 ⋆ R, ?_, hcertFit,
      by omega, by framecalc using hm, ?_⟩
    · rw [hdecT]; unfold rawLocalPoolBase; simp only [↓reduceIte, ← hcHdr]
      congr 1; congr 1; omega
    · simp only [DagView.poolForNode, hlt, ↓reduceIte]; exact helem

local macro "step_st_cc" hm:term : tactic =>
  `(tactic| first
    | refine wp_load_state_0 $hm rfl ?_
    | refine wp_load_state_u64 16 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_cert_ptr _) ?_
    | refine wp_load_state_u64 40 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_work_len _) ?_
    | refine wp_load_state_u64 48 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_fact_off _) ?_
    | refine wp_load_state_u64 72 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_scratch_off _) ?_
    | refine wp_load_state_u32 104 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_total_syms _) ?_
    | refine wp_load_state_u32 108 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_total_nodes _) ?_)

local macro "step_sh_cc" sh:ident hm:term : tactic =>
  `(tactic| first
    | refine wp_load_bytes_zero rfl (by decide) $hm rfl
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (CpcStepHdr.slice_opc_flags $sh) ?_
    | refine wp_load_bytes_off 4 rfl (by decide) $hm (congrArg (_ + ·) rfl)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (CpcStepHdr.slice_concl $sh) ?_
    | refine wp_load_bytes_off 8 rfl (by decide) $hm (congrArg (_ + ·) rfl)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (CpcStepHdr.slice_n_prem $sh) ?_
    | refine wp_load_bytes_off 12 rfl (by decide) $hm (congrArg (_ + ·) rfl)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (CpcStepHdr.slice_n_arg $sh) ?_)

public theorem cpc_justify_eq_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hLitEq : Γ.Has "cpc_lit_justifies_eq" cpcLitJustifiesEqSpec) :
    ∀ xs m Q X, cpcJustifyEqSpec xs m Q X →
      Func.wp Γ cpc_justify_eq_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, t1, t2, isDiseq, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let d : DagView := ⟨p, c⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let totNodes := p.header.nNodes.toNat + c.header.nNodesX.toNat
  rcases hact with ⟨hctx, _hworkFit, _hwlLe, hstEq, hfactLen, _, _,
    _hfactBnd, hstepLt, hsAt, hposEnc, _hwalk, hconclLt, hresPrems⟩
  have hinv := rawDagCtx_inv hctx; dsimp only at hinv
  rcases hinv with ⟨_, hcWf, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _, hcStepsSz,
    _, _, _, _, _, _, _⟩
  rcases hctx with ⟨hdag, hsp, hdc, hvt, hsb, hdtWf⟩
  have hctxFull : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes :=
    ⟨hdag, hsp, hdc, hvt, hsb, hdtWf⟩
  have hdagCopy := hdag
  unfold RawDagFramed at hdagCopy; dsimp only at hdagCopy; simp only [↓reduceIte] at hdagCopy
  rcases hdagCopy with ⟨_hpf, _hin0Fit, _hcf, hcertFit, _, _, htotNBnd⟩
  rw [← hpHdr, ← hcHdr] at htotNBnd
  have htotN32 : totNodes < 2 ^ 32 := Nat.lt_trans htotNBnd (by decide)
  have htotNEq : p.nodes.size + c.nodesX.size = totNodes := by omega
  have hdNodesEq : d.nNodes = totNodes := by unfold DagView.nNodes; exact htotNEq
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  have hfactCapGe : c.header.nSteps.toNat ≤ ws.fact.length := by
    rw [hfactLen]; exact hwp.2.2.2.2.1
  have hstepLtA : stepIdx < c.steps.size := by omega
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    have hget : c.steps[stepIdx]'hstepLtA = s :=
      Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
    simpa [hget, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  rw [hdrop] at hposEnc; rcases cert_step_at_pos_of_decodeCert hdc hdrop hposEnc with
    ⟨_, _, hpremSz, _, hstep4, hstepBnd, hnextLe, hhdrMatch, hpremAt, _, _⟩
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos)
  rcases stepHdr_fields_of_toWire hhdrMatch with ⟨_, _, _, hshConcl, hshNPrem, _⟩
  have hshConclBv : sh.concl = s.header.concl.toBitVec := by
    rw [hshConcl]
  have hshNPremBv : sh.n_prem = s.header.nPrem.toBitVec := by
    rw [hshNPrem]
  have hstepPtrW : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    rw [hstepPtr]; congr 1; congr 1; omega
  have hmIC : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
         (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
       F)) m :=
    sep_cast hm (by ac_rfl)
  have hmCert : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆
       CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
         (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
       F)) m :=
    sep_cast hm (by ac_rfl)
  have hmSh0 := bytes_focus_stepHdr (off := stepOff + 4 * pos) (by omega) (by omega) hmCert
  rw [← hstepPtr] at hmSh0; have hmWs := hm
  focus_slice .state at hmWs
  focus_slice .fact at hmWs
  dsimp only [Ws.Store.get] at hmWs; have hmSt : (bytes workPtr ws.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
       Ws.Rest (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
         ws [.fact, .state] ⋆
       bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := by
    framecalc using hmWs
  have hmFact : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
      (bytes workPtr ws.state.toBytes ⋆
       Ws.Rest (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
         ws [.fact, .state] ⋆
       bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := by
    framecalc using hmWs
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstFactOff : ws.state.fact_off = BitVec.ofNat 64 wl.factOff := by rw [hstEq]; rfl
  have hstTotN : ws.state.total_nodes = BitVec.ofNat 32 totNodes := by rw [hstEq]; rfl
  have htotNNat : ws.state.total_nodes.toNat = totNodes := by
    rw [hstTotN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32]
  unfold Func.wp cpc_justify_eq_body; (try c0_hstraight); step_st_cc hmSt
  (try c0_hstraight); step_st_cc hmSt
  (try c0_hstraight); step_sh_cc sh hmSh0
  (try c0_hstraight); step_sh_cc sh hmSh0
  (try c0_hstraight); step_st_cc hmSt
  c0_hstraight; rw [hstIn0, hstCert, hshConclBv, hshNPremBv, hstFactOff]
  -- 1. Premise loop `while (p < np)`
  refine wp_loop_inv_same (ts := [i32])
    (fun (pIdx, ()) => pIdx.toNat ≤ s.header.nPrem.toNat)
    (fun (pIdx, ()) => s.header.nPrem.toNat - pIdx.toNat)
    (fun _ hJ => by c0_hfast_nogrp_nobound; exact hJ (0#32, ()) (Nat.zero_le _))
    (fun _ (pIdx, ()) hpLe ih => ?_)
  c0_hstraight; refine wp_jnz_split' (fun hpLtB => ?_) (fun _hpGeB => ?_)
  · have hpLt : pIdx.toNat < s.header.nPrem.toNat := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hpLtB; simpa [BitVec.ult] using hpLtB
    have h4p : ((4 : Val i64) + BitVec.setWidth 64 pIdx).toNat = 4 + pIdx.toNat := by
      change (4#64 + BitVec.setWidth 64 pIdx).toNat = 4 + pIdx.toNat
      have := pIdx.isLt
      rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
        bv32_setWidth64_toNat, Nat.mod_eq_of_lt (by omega)]
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
    refine ⟨certPtr, cert, stepOff / 4 + pos,
      bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F,
      hstepPtrW, hcertFit, by rw [h4p]; omega, hmCert, ?_⟩
    rw [h4p, show stepOff / 4 + pos + (4 + pIdx.toNat) = stepOff / 4 + pos + 4 + pIdx.toNat by
      omega]
    let pidN := u32AtBytes cert (stepOff / 4 + pos + 4 + pIdx.toNat)
    have hpid32 : pidN < 2 ^ 32 := u32AtBytes_lt _ _
    have hpidBvNat : (BitVec.ofNat 32 pidN).toNat = pidN := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpid32]
    have hpLtSz : pIdx.toNat < s.prems.size := by omega
    have hpremEq : s.prems[pIdx.toNat]'hpLtSz = UInt32.ofNat pidN := hpremAt pIdx.toNat hpLtSz
    have hpremMem : UInt32.ofNat pidN ∈ s.prems.toList := by
      rw [← hpremEq]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hpLtSz)
    rcases rawResolvePrems?_mem_of_mem hresPrems hpremMem with ⟨hpidLtStep, _, hftMem⟩
    have hpidUNat : (UInt32.ofNat pidN).toNat = pidN := by
      change pidN % 2 ^ 32 = pidN; exact Nat.mod_eq_of_lt hpid32
    rw [hpidUNat] at hpidLtStep hftMem; have hpidLtFact : pidN < ws.fact.length := by omega
    have haddrFact : (workPtr + BitVec.ofNat 64 wl.factOff) +
        BitVec.setWidth 64 (BitVec.ofNat 32 pidN) * (4 : Val i64) =
        (workPtr + BitVec.ofNat 64 wl.factOff) + BitVec.ofNat 64 (i32.bytes * pidN) := by
      change _ + BitVec.setWidth 64 (BitVec.ofNat 32 pidN) * 4#64 = _ + BitVec.ofNat 64 (4 * pidN)
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, bv32_setWidth64_toNat, hpidBvNat,
        show (4#64 : BitVec 64).toNat = 4 from rfl,
        bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    (try c0_hstraight); refine FC.C0Stepper.wp_load_of Γ _ X i32 _ _ m (ws.fact[pidN]'hpidLtFact)
      (by dsimp only [Arg.val]; rw [haddrFact]
          exact loadVal_array (t := i32) (by decide) hpidLtFact hmFact) ?_
    let ftid := ws.fact[pidN]'hpidLtFact
    have hftGetD : ws.fact.getD pidN 0xFFFFFFFF#32 = ftid := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpidLtFact, Option.getD_some]
    rw [hftGetD] at hftMem; refine wp_join0_same True
      (fun _ _ => by
        (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
        have hpSucc : (pIdx + 1#32).toNat = pIdx.toNat + 1 := by
          have : s.header.nPrem.toNat < 2 ^ 32 := s.header.nPrem.toBitVec.isLt
          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        exact ih (pIdx + 1#32, ()) (by dsimp only; rw [hpSucc]; omega)
          (by (try dsimp only); rw [hpSucc]; omega))
      (fun _ hJNext => ?_)
    (try c0_hstraight); step_st_cc hmSt; c0_hstraight
    refine wp_jnz_split' (fun hftLtB => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJNext trivial)
    have hftLt : ftid.toNat < p.nodes.size + c.nodesX.size := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hftLtB
      have h1 : ftid.toNat < ws.state.total_nodes.toNat := by simpa [BitVec.ult] using hftLtB
      omega
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLitEq
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
      hctxFull, hftLt, hmIC, ?_⟩
    c0_hstraight; refine wp_jnz_split' (fun hlit1 => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJNext trivial)
    c0_hfast_nogrp_nobound
    have hlitT : subLitJustifiesEqB d ftid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
        (isDiseq != 0#32) = true := by
      dsimp only [Arg.val] at hlit1
      cases h : subLitJustifiesEqB d ftid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
          (isDiseq != 0#32)
      · rw [h] at hlit1; cases hlit1
      · rfl
    have hftUNat : (UInt32.ofBitVec ftid).toNat = ftid.toNat := rfl
    exact hQ 1#64 (Or.inr rfl) (fun _ =>
      Or.inl ⟨UInt32.ofBitVec ftid, hftMem, by rw [hftUNat, hdNodesEq, ← htotNEq]; exact hftLt,
        by rw [hftUNat]; exact hlitT⟩)
  · -- 2. Ternary `u32 want_in_concl = (is_diseq == 0u) ? 1u : 0u;` & OR-spine loop
    refine wp_join_same (ts := [i32])
      (fun (wantC, ()) => (wantC != 0#32) = !(isDiseq != 0#32))
      (fun _ (wantC, ()) hwantB => ?_)
      (fun _ hJWant => by
        refine wp_jnz_split' (fun hd0 => ?_) (fun hdNz => ?_)
        · c0_hfast_nogrp_nobound; apply hJWant
          have heq : isDiseq = 0#32 := of_decide_eq_true (by dsimp only [Arg.val] at hd0; exact hd0)
          simp [heq]
        · c0_hfast_nogrp_nobound; apply hJWant
          have hne : isDiseq ≠ 0#32 :=
            of_decide_eq_false (by dsimp only [Arg.val] at hdNz; exact hdNz)
          simp [bne_iff_ne.mpr hne])
    dsimp only [Blocks.get]; (try c0_hstraight); step_st_cc hmSt; c0_hstraight
    let Pconcl (ct : Nat) : Prop :=
      subLitJustifiesEqB d ct (UInt32.ofBitVec t1) (UInt32.ofBitVec t2) (!(isDiseq != 0#32)) = true
    refine wp_loop_inv_same (ts := [i32, i64])
      (fun (cur, _budget, ()) =>
        cur.toNat < totNodes ∧
        (DagOrHasDisjunct d Pconcl cur.toNat → DagOrHasDisjunct d Pconcl s.header.concl.toNat))
      (fun (_, budget, ()) => budget.toNat)
      (fun _ hJOr => by
        c0_hfast_nogrp_nobound; apply hJOr
        exact ⟨hconclLt, fun h => h⟩)
      (fun _ (cur, budget, ()) ⟨hcurLt, hcont⟩ ihOr => ?_)
    c0_hstraight
    refine wp_jnz_split' (fun hbudPosB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
    have hbudPos : 0 < budget.toNat := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hbudPosB; simpa [BitVec.ult] using hbudPosB
    have hbudDec : (budget - (1 : Val i64)).toNat = budget.toNat - 1 := by
      change (budget - 1#64).toNat = budget.toNat - 1
      exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        change 1 ≤ budget.toNat; omega))
    have hcurLtSz : cur.toNat < p.nodes.size + c.nodesX.size := by omega
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLitEq
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
      hctxFull, hcurLtSz, hmIC, ?_⟩
    c0_hstraight; refine wp_jnz_split' (fun hcur1 => ?_) (fun _ => ?_)
    · c0_hfast_nogrp_nobound
      have hcurT : Pconcl cur.toNat := by
        dsimp only [Pconcl]; rw [← hwantB]; dsimp only [Arg.val] at hcur1
        cases h : subLitJustifiesEqB d cur.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
            (wantC != 0#32)
        · rw [h] at hcur1; cases hcur1
        · rfl
      exact hQ 1#64 (Or.inr rfl) (fun _ =>
        Or.inr (hcont (DagOrHasDisjunct.here (by rw [hdNodesEq]; exact hcurLt) hcurT)))
    · have hcurBnd : cur.toNat < rawNodeBound true in0 cert := by
        unfold rawNodeBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr]; exact hcurLt
      have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆
          (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m := by
        unfold cpcBufs; simpa [sep_assoc] using hmIC
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
      refine ⟨true, in0, cert, _, hdag, hcurBnd, hmBufs, ?_⟩
      obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag hcurBnd hmBufs
      let raw := rawNodeRec in0 cert cur.toNat
      change (bytes (rawNodeAddr in0Ptr certPtr in0 cert cur.toNat) raw.toBytes ⋆ Rnode) m at hmNode
      rcases nodeRec_of_lt_nNodes hcurLtSz with ⟨nr, hnr⟩
      have hnb := nodeRec_bounds_of_rawDagCtx hctxFull (by rw [hdNodesEq]; exact hcurLt) hnr
      dsimp only at hnb
      rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _, _, _, hInl2B, hPoolB, _, _, _⟩
      (try c0_hstraight); refine wp_load_bytes_off 8 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
        (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide)
        raw.slice_op_ar ?_
      (try c0_hstraight); refine wp_load_bytes_off 8 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
        (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide)
        raw.slice_op_ar ?_
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hopOrB => ?_)
      have hopOr : nr.op = NodeOp.or.toUInt16 := by
        dsimp only [Arg.val] at hopOrB
        change ((raw.op_ar &&& 0xFFFF#32) != 0x000A#32) = false at hopOrB
        have hEq32 : (raw.op_ar &&& 0xFFFF#32) = 0x000A#32 := bne_eq_false_iff_eq.mp hopOrB
        rw [hopLo] at hEq32; have htn := congrArg BitVec.toNat hEq32
        have hltOp : nr.op.toNat < 2 ^ 32 := Nat.lt_trans nr.op.toBitVec.isLt (by decide)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltOp] at htn
        exact UInt16.toBitVec_inj.mp (BitVec.eq_of_toNat_eq htn)
      c0_hstraight; refine wp_jnz_split' (fun har2B => ?_) (fun harNe2B => ?_)
      · -- `ar == CPC_AR_INLINE2`
        have har2 : nr.ar = .inline2 := by
          dsimp only [Arg.val] at har2B
          have hEq32 : (raw.op_ar >>> 16) = 2#32 := of_decide_eq_true har2B
          rw [hopHi] at hEq32; have htn := congrArg BitVec.toNat hEq32
          have hltAr : nr.ar.toUInt16.toNat < 2 ^ 32 :=
            Nat.lt_trans nr.ar.toUInt16.toBitVec.isLt (by decide)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltAr] at htn
          cases hc : nr.ar <;> rw [hc] at htn <;> first | rfl | cases htn
        have ⟨ha0Lt, ha1Lt⟩ : nr.a0.toNat < cur.toNat ∧ nr.a1.toNat < cur.toNat := by
          rcases hInl2B har2 with ⟨hdt, _, _, _⟩ | ⟨_, h0, h1⟩
          · rw [hopOr] at hdt; exact absurd hdt (by decide)
          · exact ⟨h0, h1⟩
        (try c0_hstraight); refine wp_load_bytes_zero rfl (by decide) hmNode rfl
          (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide)
          raw.slice_a0 ?_
        rw [ha0Eq]
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLitEq
        refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
          hctxFull, by change nr.a0.toNat < _; omega, hmIC, ?_⟩
        c0_hstraight; refine wp_jnz_split' (fun ha0_1 => ?_) (fun _ => ?_)
        · c0_hfast_nogrp_nobound
          have ha0T : Pconcl nr.a0.toNat := by
            dsimp only [Pconcl]; rw [← hwantB]; dsimp only [Arg.val] at ha0_1
            cases h : subLitJustifiesEqB d nr.a0.toBitVec.toNat (UInt32.ofBitVec t1)
                (UInt32.ofBitVec t2) (wantC != 0#32)
            · rw [h] at ha0_1; cases ha0_1
            · exact h
          exact hQ 1#64 (Or.inr rfl) (fun _ =>
            Or.inr (hcont (DagOrHasDisjunct.inline2Left
              (by rw [hdNodesEq]; exact hcurLt) hnr hopOr har2
              (by rw [hdNodesEq]; omega) ha0T)))
        · (try c0_hstraight)
          refine wp_load_bytes_off 4 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
            (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide)
            raw.slice_a1 ?_
          rw [ha1Eq]
          c0_hfast_nogrp_nobound; exact ihOr (nr.a1.toBitVec, budget - (1 : Val i64), ())
            (by dsimp only; rw [hbudDec]; omega)
            ⟨by change nr.a1.toNat < _; omega,
             fun hTail => hcont (DagOrHasDisjunct.inline2Right
               (by rw [hdNodesEq]; exact hcurLt) hnr hopOr har2 hTail)⟩
      · -- `else if (ar == CPC_AR_POOLED)`
        c0_hstraight
        refine wp_jnz_split' (fun har3B => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
        have har3 : nr.ar = .pooled := by
          dsimp only [Arg.val] at har3B
          have hEq32 : (raw.op_ar >>> 16) = 3#32 := of_decide_eq_true har3B
          rw [hopHi] at hEq32; have htn := congrArg BitVec.toNat hEq32
          have hltAr : nr.ar.toUInt16.toNat < 2 ^ 32 :=
            Nat.lt_trans nr.ar.toUInt16.toBitVec.isLt (by decide)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltAr] at htn
          cases hc : nr.ar <;> rw [hc] at htn <;> first | rfl | cases htn
        rcases hPoolB har3 with ⟨hpoolLe, hpoolCh⟩
        have hchLt : ∀ j (_hj : j < nr.a1.toNat)
            (h : nr.a0.toNat + j < (d.poolForNode cur.toNat).size),
            ((d.poolForNode cur.toNat)[nr.a0.toNat + j]'h).toNat < cur.toNat := by
          rcases hpoolCh with ⟨hdtU, _, _, _⟩ | ⟨_, _, hch⟩
          · rw [hopOr] at hdtU; exact absurd hdtU (by decide)
          · exact hch
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
        refine ⟨in0, cert, _, hdag, hmIC, ?_⟩
        c0_hstraight; refine wp_loop_inv_same (ts := [i32])
          (fun (k, ()) => k.toNat ≤ nr.a1.toNat)
          (fun (k, ()) => nr.a1.toNat - k.toNat)
          (fun _ hJK => by c0_hfast_nogrp_nobound; exact hJK (0#32, ()) (Nat.zero_le _))
          (fun _ (k, ()) hkLe ihK => ?_)
        (try c0_hstraight); refine wp_load_bytes_off 4 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
          (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide)
          raw.slice_a1 ?_
        rw [ha1Eq]; c0_hstraight
        refine wp_jnz_split' (fun hkLtB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
        have hkLt : k.toNat < nr.a1.toNat := by
          dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hkLtB; simpa [BitVec.ult] using hkLtB
        (try c0_hstraight); refine wp_load_bytes_zero rfl (by decide) hmNode rfl
          (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide)
          raw.slice_a0 ?_
        rw [ha0Eq]; c0_hstraight
        have ha0kNat : (BitVec.setWidth 64 nr.a0.toBitVec + BitVec.setWidth 64 k).toNat =
            nr.a0.toNat + k.toNat := by
          have ha032 : nr.a0.toBitVec.toNat < 2 ^ 32 := nr.a0.toBitVec.isLt
          have hk32 : k.toNat < 2 ^ 32 := k.isLt
          rw [BitVec.toNat_add, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
            Nat.mod_eq_of_lt (by omega)]
          rfl
        have hidxPool : nr.a0.toNat + k.toNat < (d.poolForNode cur.toNat).size := by
          dsimp only [d] at hpoolLe ⊢; omega
        rcases poolForNode_rd_u32_props hctxFull (by rw [hdNodesEq]; exact hcurLt) hidxPool hmIC
          with ⟨pBase, pBs, pBaseW, Rp, hpBaseEq, hpFit, hpBnd, hmP, hpElem⟩
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
        refine ⟨pBase, pBs, pBaseW, Rp, hpBaseEq, hpFit, by rw [ha0kNat]; exact hpBnd, hmP, ?_⟩
        rw [ha0kNat]; let lk := (d.poolForNode cur.toNat)[nr.a0.toNat + k.toNat]'hidxPool
        have hlkLt : lk.toNat < cur.toNat := hchLt k.toNat hkLt hidxPool
        have hlkBv : BitVec.ofNat 32 (u32AtBytes pBs (pBaseW + (nr.a0.toNat + k.toNat))) =
            lk.toBitVec := by
          have h1 : lk = UInt32.ofNat (u32AtBytes pBs (pBaseW + (nr.a0.toNat + k.toNat))) :=
            hpElem
          rw [h1]; rfl
        rw [hlkBv]
        have hlkLtSz : lk.toBitVec.toNat < p.nodes.size + c.nodesX.size := by
          have : lk.toBitVec.toNat = lk.toNat := rfl
          omega
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLitEq
        refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
          hctxFull, hlkLtSz, hmIC, ?_⟩
        c0_hstraight; refine wp_jnz_split' (fun hlk1 => ?_) (fun _ => ?_)
        · c0_hfast_nogrp_nobound
          have hlkT : Pconcl lk.toNat := by
            dsimp only [Pconcl]; rw [← hwantB]; dsimp only [Arg.val] at hlk1
            cases h : subLitJustifiesEqB d lk.toBitVec.toNat (UInt32.ofBitVec t1)
                (UInt32.ofBitVec t2) (wantC != 0#32)
            · rw [h] at hlk1; cases hlk1
            · exact h
          exact hQ 1#64 (Or.inr rfl) (fun _ =>
            Or.inr (hcont (DagOrHasDisjunct.pooled
              (by rw [hdNodesEq]; exact hcurLt) hnr hopOr har3 hkLt
              (Array.getElem?_eq_getElem hidxPool)
              (by rw [hdNodesEq]; exact Nat.lt_trans hlkLt hcurLt) hlkT)))
        · c0_hfast_nogrp_nobound
          have hkSucc : (k + 1#32).toNat = k.toNat + 1 := by
            have ha132 : nr.a1.toNat < 2 ^ 32 := nr.a1.toBitVec.isLt
            rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          exact ihK (k + 1#32, ()) (by dsimp only; rw [hkSucc]; omega)
            (by (try dsimp only); rw [hkSucc]; omega)

/-! ## 5. Congruence Closure (`CC01`) Dispatcher (`10. cpc_check_sub_cc_wp`) -/

private def ccMapTids (cert : List UInt8) (baseOff nCc : Nat) : List UInt32 :=
  (List.range nCc).map fun u => UInt32.ofNat (auxRd32 cert (baseOff + 4 * u)).toNat

private theorem ccMapTids_length (cert : List UInt8) (baseOff nCc : Nat) :
    (ccMapTids cert baseOff nCc).length = nCc := by
  simp [ccMapTids]

private theorem ccMapTids_getD (cert : List UInt8) (baseOff nCc u : Nat) (hu : u < nCc) :
    (ccMapTids cert baseOff nCc).getD u 0 =
      UInt32.ofNat (auxRd32 cert (baseOff + 4 * u)).toNat := by
  unfold ccMapTids; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu]; rfl

private theorem bytesOf_i32_len_and_getD :
    ∀ (ps : List (BitVec 32)),
      (bytesOf (t := i32) ps).length = 4 * ps.length ∧
      ∀ k < ps.length,
        (ps.getD k 0#32).toNat = (auxRd32 (bytesOf (t := i32) ps) (4 * k)).toNat
  | [] => ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | w :: rest => by
    rcases bytesOf_i32_len_and_getD rest with ⟨hlen, hget⟩
    have hwLen : (Int.toBytes 4 w.toInt).length = 4 := Int.toBytes_length 4 w.toInt
    have hcons : bytesOf (t := i32) (w :: rest) =
        Int.toBytes 4 w.toInt ++ bytesOf (t := i32) rest := rfl
    refine ⟨by rw [hcons, List.length_append, hwLen, hlen, List.length_cons]; omega, ?_⟩
    intro k hk
    cases k with
    | zero =>
      simp only [List.getD_cons_zero, Nat.mul_zero, hcons]
      have htk : (Int.toBytes 4 w.toInt ++ bytesOf (t := i32) rest).take 4 =
          Int.toBytes 4 w.toInt := List.take_left' hwLen
      rw [← auxRd32_take (n := 4) (by decide), htk,
        show (0 : Nat) = 4 * 0 from rfl, auxRd32_eq_u32AtBytes]
      have hwr : Int.toBytes 4 w.toInt = writeU32Bytes [0, 0, 0, 0] 0 w :=
        bytes_store_u32_i32cell (bs := [0, 0, 0, 0]) rfl (by decide) (by simp)
      rw [hwr, u32AtBytes_write_self [0, 0, 0, 0] 0 w (by decide)]
    | succ k' =>
      simp only [List.getD_cons_succ, hcons]
      have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
      rw [hget k' hk', show 4 * (k' + 1) = 4 + 4 * k' by omega,
        ← auxRd32_drop, List.drop_left' hwLen]

private theorem focus_rawSymRec_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {csym : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hcsym : csym < (⟨p, c⟩ : DagView).nSyms)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) :
    let ph := (probHdrAt in0).toWire
    let ch := (certHdrAt cert).toWire
    let addr :=
      if csym < ph.nSyms.toNat then
        in0Ptr + BitVec.ofNat 64 (64 + 16 * (ph.nSorts.toNat + csym))
      else
        certPtr + BitVec.ofNat 64 (64 + 16 * (ch.nSortsX.toNat + (csym - ph.nSyms.toNat)))
    csym < rawSymBound true in0 cert ∧
    (∃ Rsym, (bytes addr (rawSymRec in0 cert csym).toBytes ⋆ Rsym) m) ∧
    (∃ yr, (⟨p, c⟩ : DagView).symRec? csym = some yr ∧
      ((rawSymRec in0 cert csym).kind_arity >>> 8) = yr.arity.toBitVec) := by
  dsimp only; have hinv := rawDagCtx_inv hctx; dsimp only at hinv
  rcases hinv with ⟨_, _, hpHdr, hcHdr, _, hsyP, _, _, _, _, _, hsyC, _, _, _, _,
    _, _, _, _, _, _, _⟩
  rcases hctx with ⟨hdag, hsp, hdc, _, _, _⟩
  have hdagCopy := hdag
  unfold RawDagFramed at hdagCopy; dsimp only at hdagCopy; simp only [↓reduceIte] at hdagCopy
  rcases hdagCopy with ⟨hpf, hin0Fit, hcf, hcertFit, _, _, _⟩
  have hpb := probLayout_bounds hpf; dsimp only at hpb
  have hcb := certLayout_bounds hcf; dsimp only at hcb
  have hcsymSz : csym < p.syms.size + c.symsX.size := by
    unfold DagView.nSyms at hcsym; exact hcsym
  have hcsymBnd : csym < rawSymBound true in0 cert := by
    unfold rawSymBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr, ← hsyP, ← hsyC]; exact hcsymSz
  have hmem : ∃ Rsym,
      (bytes (if csym < (probHdrAt in0).toWire.nSyms.toNat then
          in0Ptr + BitVec.ofNat 64 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat + csym))
        else
          certPtr + BitVec.ofNat 64 (64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat +
            (csym - (probHdrAt in0).toWire.nSyms.toNat))))
        (rawSymRec in0 cert csym).toBytes ⋆ Rsym) m := by
    by_cases hlt : csym < (probHdrAt in0).toWire.nSyms.toNat
    · simp only [hlt, ↓reduceIte, rawSymRec]
      have hmIn0 : (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m := by framecalc using hm
      exact ⟨_, bytes_focus_symRec (by omega) (by omega) hmIn0⟩
    · simp only [hlt, ↓reduceIte, rawSymRec]
      have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m := by framecalc using hm
      unfold rawSymBound at hcsymBnd; simp only [↓reduceIte] at hcsymBnd
      exact ⟨_, bytes_focus_symRec (by omega) (by omega) hmCert⟩
  have hyr : ∃ yr, (⟨p, c⟩ : DagView).symRec? csym = some yr := by
    unfold DagView.symRec?; dsimp only; by_cases hlt : csym < p.syms.size
    · exact ⟨p.syms[csym], by simp [hlt]⟩
    · have hltX : csym - p.syms.size < c.symsX.size := by omega
      exact ⟨c.symsX[csym - p.syms.size], by simp [hlt, hltX]⟩
  rcases hyr with ⟨yr, hyrEq⟩
  have hw := rawSymRec_toWire?_of_decode hsp hdc hcsymSz
  rw [hyrEq] at hw
  have harEq : ((rawSymRec in0 cert csym).kind_arity >>> 8) = yr.arity.toBitVec := by
    unfold CpcSymRec.toWire? SymRec.ofRaw? at hw
    rcases Option.bind_eq_some_iff.mp hw with ⟨_, _, hw'⟩
    cases Option.some.inj hw'; rfl
  exact ⟨hcsymBnd, hmem, yr, hyrEq, harEq⟩

private def CcNodeWireOk (p : Prob) (c : Cert) (cert : List UInt8)
    (auxOff ccOff mapOff nCc u : Nat) : Prop :=
  let d : DagView := ⟨p, c⟩
  let mapTids := ccMapTids cert (auxOff + mapOff) nCc
  let tid := mapTids.getD u 0
  tid.toNat < d.nNodes ∧
  let tag := (auxRd32 cert (auxOff + ccOff + 4 * (6 + 4 * u))).toNat
  let csym := (auxRd32 cert (auxOff + ccOff + 4 * (6 + 4 * u + 1))).toNat
  let ca0 := (auxRd32 cert (auxOff + ccOff + 4 * (6 + 4 * u + 2))).toNat
  let ca1 := (auxRd32 cert (auxOff + ccOff + 4 * (6 + 4 * u + 3))).toNat
  (tag = 0 ∧ csym = tid.toNat) ∨
  (tag = 1 ∧ ca0 < u ∧ csym < d.nSyms ∧
    ∃ yr nr, d.symRec? csym = some yr ∧ yr.arity = 1 ∧
      d.nodeRec? tid.toNat = some nr ∧
      nr.ar = .symApp ∧ nr.op = NodeOp.symApp.toUInt16 ∧ nr.a1 = 2 ∧
      (d.poolForNode tid.toNat)[nr.a0.toNat]? = some (UInt32.ofNat csym) ∧
      (d.poolForNode tid.toNat)[nr.a0.toNat + 1]? = some (mapTids.getD ca0 0)) ∨
  (tag = 2 ∧ ca0 < u ∧ ca1 < u ∧ csym < d.nSyms ∧
    ∃ yr nr, d.symRec? csym = some yr ∧ yr.arity = 2 ∧
      d.nodeRec? tid.toNat = some nr ∧
      nr.ar = .symApp ∧ nr.op = NodeOp.symApp.toUInt16 ∧ nr.a1 = 3 ∧
      (d.poolForNode tid.toNat)[nr.a0.toNat]? = some (UInt32.ofNat csym) ∧
      (d.poolForNode tid.toNat)[nr.a0.toNat + 1]? = some (mapTids.getD ca0 0) ∧
      (d.poolForNode tid.toNat)[nr.a0.toNat + 2]? = some (mapTids.getD ca1 0))


private abbrev CcClauseJustEq (d : DagView) (premTerms : List TermId) (concl : TermId)
    (mapTids : List UInt32) (u v : Nat) (b : Bool) : Prop :=
  DagClauseJustifies d premTerms concl
    (fun ft => subLitJustifiesEqB d ft (mapTids.getD u 0) (mapTids.getD v 0) b = true)
    (fun ct => subLitJustifiesEqB d ct (mapTids.getD u 0) (mapTids.getD v 0) (!b) = true)

private theorem sep_pick_ic4 {P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ P4) m) : ∃ R, (P1 ⋆ P2 ⋆ R) m := ⟨P3 ⋆ P4, by framecalc using h⟩

private theorem sep_pick_cert {P1 P2 P3 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3) m) : ∃ R, (P2 ⋆ R) m := ⟨P1 ⋆ P3, by framecalc using h⟩

private theorem sep_pick_mid4 {P1 P2 P3 P4 P5 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ (P3 ⋆ P4) ⋆ P5) m) : ∃ R, (P3 ⋆ R) m :=
  ⟨P4 ⋆ P5 ⋆ P1 ⋆ P2, by framecalc using h⟩

private theorem cpcWork_focus_cc_solve {in0Ptr certPtr workPtr workLen ccPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {c : Cert} {ws : CpcWork}
    {ccByteOff ccLen swLen : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hccPtr : ccPtr = certPtr + BitVec.ofNat 64 ccByteOff)
    (hccEnd : ccByteOff + ccLen ≤ cert.length)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (_hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hwlLe : (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat)
    (htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32)
    (hswLe : swLen ≤ workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
        ws ⋆ F) m) :
    ∃ (wb : List UInt8) (Fcc : Mem 64 → Prop),
      ((cert.drop ccByteOff).take ccLen).length = ccLen ∧ wb.length = swLen ∧
      (bytes ccPtr ((cert.drop ccByteOff).take ccLen) ⋆ bytes 0#64 [] ⋆
        bytes (workPtr + BitVec.ofNat 64
          (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) wb ⋆ Fcc) m ∧
      ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes ccPtr ((cert.drop ccByteOff).take ccLen) ⋆ bytes 0#64 [] ⋆
          bytes (workPtr + BitVec.ofNat 64
            (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) wb' ⋆ Fcc) m' →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
            (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
            ws ⋆ F) m' := by
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  have hscrLe : wl.scratchOff ≤ workLen.toNat := Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have hremLe : remScr ≤ 2 ^ 64 := by dsimp only [remScr]; omega
  have hmWs := hm; focus_slice .scratch at hmWs; (try dsimp only [Ws.Store.get] at hmWs)
  change (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
    (region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr ⋆
     Ws.Rest (cpcWorkSchema workPtr wl remScr).toSetLens.toStateLens ws [.scratch]) ⋆ F) m at hmWs
  have hregSplit := region_split_eq (a := workPtr + BitVec.ofNat 64 wl.scratchOff)
    (n1 := swLen) (n2 := remScr - swLen) (n := remScr)
    (by dsimp only [remScr, wl] at *; omega) hremLe
  rw [hregSplit] at hmWs
  have hmReg1 : (region (workPtr + BitVec.ofNat 64 wl.scratchOff) swLen ⋆
      (region (workPtr + BitVec.ofNat 64 wl.scratchOff + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆
       Ws.Rest (cpcWorkSchema workPtr wl remScr).toSetLens.toStateLens ws [.scratch] ⋆
       bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := by framecalc using hmWs
  obtain ⟨wb, hwbLen, hmWb⟩ := region_sep_elim hmReg1
  change (bytes (workPtr + BitVec.ofNat 64 wl.scratchOff) wb ⋆ _) m at hmWb
  have hcertSplit := bytes_slice certPtr cert ccByteOff ccLen hccEnd (by omega)
  have hccLenEq : ((cert.drop ccByteOff).take ccLen).length = ccLen :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  let Fcc : Mem 64 → Prop :=
    bytes certPtr (cert.take ccByteOff) ⋆
    bytes (certPtr + BitVec.ofNat 64 (ccByteOff + ccLen)) (cert.drop (ccByteOff + ccLen)) ⋆
    region (workPtr + BitVec.ofNat 64 wl.scratchOff + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆
    Ws.Rest (cpcWorkSchema workPtr wl remScr).toSetLens.toStateLens ws [.scratch] ⋆
    bytes in0Ptr in0 ⋆ F
  refine ⟨wb, Fcc, hccLenEq, hwbLen, ?_, fun wb' m' hwb'Len hm' => ?_⟩
  · rw [hcertSplit] at hmWb; rw [hccPtr, bytes_nil]; dsimp only [Fcc]; framecalc using hmWb
  · rw [hccPtr, bytes_nil] at hm'
    have hmWb' : (bytes (workPtr + BitVec.ofNat 64 wl.scratchOff) wb' ⋆
        (bytes certPtr (cert.take ccByteOff) ⋆
         bytes (certPtr + BitVec.ofNat 64 ccByteOff) ((cert.drop ccByteOff).take ccLen) ⋆
         bytes (certPtr + BitVec.ofNat 64 (ccByteOff + ccLen)) (cert.drop (ccByteOff + ccLen)) ⋆
         region (workPtr + BitVec.ofNat 64 wl.scratchOff + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆
         Ws.Rest (cpcWorkSchema workPtr wl remScr).toSetLens.toStateLens ws [.scratch] ⋆
         bytes in0Ptr in0 ⋆ F)) m' := by dsimp only [Fcc] at hm'; framecalc using hm'
    have hmReg' := sep_mono (P := bytes (workPtr + BitVec.ofNat 64 wl.scratchOff) wb')
      (P' := region (workPtr + BitVec.ofNat 64 wl.scratchOff) swLen)
      (fun _ hb => (hwb'Len.trans hwbLen) ▸ bytes_to_region hb) hmWb'
    have hmMerged : ((region (workPtr + BitVec.ofNat 64 wl.scratchOff) swLen ⋆
         region (workPtr + BitVec.ofNat 64 wl.scratchOff + BitVec.ofNat 64 swLen)
           (remScr - swLen)) ⋆
        (Ws.Rest (cpcWorkSchema workPtr wl remScr).toSetLens.toStateLens ws [.scratch] ⋆
         (bytes (certPtr + BitVec.ofNat 64 ccByteOff) ((cert.drop ccByteOff).take ccLen) ⋆
          (bytes certPtr (cert.take ccByteOff) ⋆
           bytes (certPtr + BitVec.ofNat 64 (ccByteOff + ccLen))
             (cert.drop (ccByteOff + ccLen)))) ⋆
         bytes in0Ptr in0 ⋆ F)) m' := by framecalc using hmReg'
    rw [← hregSplit, ← hcertSplit] at hmMerged
    have hmUnf : (region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr ⋆
        (Ws.Rest (cpcWorkSchema workPtr wl remScr).toSetLens.toStateLens ws [.scratch] ⋆
         (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F))) m' := by framecalc using hmMerged
    have hAt := Ws.unfocus1_mem
      (L := (cpcWorkSchema workPtr wl remScr).toSetLens.toStateLens)
      (i := .scratch) (s := ws) (s' := ws)
      (by simp [cpcWorkSchema, Ws.Schema.toSetLens, SetLens.toStateLens])
      (Ws.AgreeOutside.refl _ _ _) hmUnf
    exact sep_cast hAt (by ac_rfl)

private theorem subCc_close_witness {p : Prob} {c : Cert} {s : StepRec} {premTerms : List TermId}
    {cert : List UInt8} {args : SubCcArgs} {ps : List (BitVec 32)} {nEqs nDiseqs glhs grhs : Nat}
    (hargs : s.subCcArgs? = some args)
    (hauxEnd : c.header.layout.auxOff + args.auxOff + args.auxLen ≤ cert.length)
    (hnCcPos : 1 ≤ args.nCcNodes)
    (hbo : bytesOf (t := i32) ps =
      (cert.drop (c.header.layout.auxOff + args.auxOff)).take args.auxLen)
    (hvalid : CC.CcCheckValid ps)
    (hccLen : args.auxLen = 4 * (6 + 4 * args.nCcNodes + 2 * nEqs + 2 * nDiseqs))
    (h1 : (auxRd32 cert (c.header.layout.auxOff + args.auxOff + 4)).toNat = args.nCcNodes)
    (h2 : (auxRd32 cert (c.header.layout.auxOff + args.auxOff + 8)).toNat = nEqs)
    (h3 : (auxRd32 cert (c.header.layout.auxOff + args.auxOff + 12)).toNat = nDiseqs)
    (h4 : (auxRd32 cert (c.header.layout.auxOff + args.auxOff + 16)).toNat = glhs)
    (h5 : (auxRd32 cert (c.header.layout.auxOff + args.auxOff + 20)).toNat = grhs)
    (hnodes : ∀ u < args.nCcNodes,
      CcNodeWireOk p c cert c.header.layout.auxOff args.auxOff args.nodeMapOff args.nCcNodes u)
    (heqs : ∀ k < nEqs,
      let ew := 6 + 4 * args.nCcNodes + 2 * k
      let eu := (auxRd32 cert (c.header.layout.auxOff + args.auxOff + 4 * ew)).toNat
      let ev := (auxRd32 cert (c.header.layout.auxOff + args.auxOff + 4 * (ew + 1))).toNat
      let mapTids := ccMapTids cert (c.header.layout.auxOff + args.nodeMapOff) args.nCcNodes
      eu < args.nCcNodes ∧ ev < args.nCcNodes ∧
      CcClauseJustEq ⟨p, c⟩ premTerms s.header.concl mapTids eu ev false)
    (hgoal :
      let mapTids := ccMapTids cert (c.header.layout.auxOff + args.nodeMapOff) args.nCcNodes
      (0 < nDiseqs ∧ ∀ j < nDiseqs,
        let dw := 6 + 4 * args.nCcNodes + 2 * nEqs + 2 * j
        let du := (auxRd32 cert (c.header.layout.auxOff + args.auxOff + 4 * dw)).toNat
        let dv := (auxRd32 cert (c.header.layout.auxOff + args.auxOff + 4 * (dw + 1))).toNat
        du < args.nCcNodes ∧ dv < args.nCcNodes ∧
        CcClauseJustEq ⟨p, c⟩ premTerms s.header.concl mapTids du dv true) ∨
      (nDiseqs = 0 ∧ glhs < args.nCcNodes ∧ grhs < args.nCcNodes ∧
        CcClauseJustEq ⟨p, c⟩ premTerms s.header.concl mapTids glhs grhs true)) :
    RawSubCcStepOk p c s premTerms := by
  let auxOff := c.header.layout.auxOff
  let mapTids := ccMapTids cert (auxOff + args.nodeMapOff) args.nCcNodes
  rcases bytesOf_i32_len_and_getD ps with ⟨hboLen, hboGet⟩
  have hsliceLen : ((cert.drop (auxOff + args.auxOff)).take args.auxLen).length = args.auxLen :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  have hpsLen : ps.length = 6 + 4 * args.nCcNodes + 2 * nEqs + 2 * nDiseqs := by
    rw [hbo, hsliceLen] at hboLen; omega
  have hwordAt : ∀ w < ps.length,
      (ps.getD w 0#32).toNat = (auxRd32 cert (auxOff + args.auxOff + 4 * w)).toNat := by
    intro w hw; rw [hboGet w hw, hbo, auxRd32_take (by omega), auxRd32_drop]
  have hp1 : (ps.getD 1 0#32).toNat = args.nCcNodes := by rw [hwordAt 1 (by omega)]; simpa using h1
  have hp2 : (ps.getD 2 0#32).toNat = nEqs := by rw [hwordAt 2 (by omega)]; simpa using h2
  have hp3 : (ps.getD 3 0#32).toNat = nDiseqs := by rw [hwordAt 3 (by omega)]; simpa using h3
  have hp4 : (ps.getD 4 0#32).toNat = glhs := by rw [hwordAt 4 (by omega)]; simpa using h4
  have hp5 : (ps.getD 5 0#32).toNat = grhs := by rw [hwordAt 5 (by omega)]; simpa using h5
  refine ⟨args, ps, mapTids, hargs, hnCcPos, ccMapTids_length _ _ _, hvalid,
    by rw [hp2, hp3]; exact hpsLen, hp1, ?_, ?_, ?_⟩
  · intro u hu; have hnu := hnodes u hu; unfold CcNodeWireOk at hnu; dsimp only at hnu ⊢
    rw [hwordAt (6 + 4 * u) (by omega), hwordAt (6 + 4 * u + 1) (by omega),
        hwordAt (6 + 4 * u + 2) (by omega), hwordAt (6 + 4 * u + 3) (by omega)]; exact hnu
  · intro k hk; rw [hp2] at hk; dsimp only
    rw [hwordAt (6 + 4 * args.nCcNodes + 2 * k) (by omega),
        hwordAt (6 + 4 * args.nCcNodes + 2 * k + 1) (by omega)]; exact heqs k hk
  · rw [hp2, hp3, hp4, hp5]
    rcases hgoal with ⟨hpos, hdiseqs⟩ | ⟨hz, hgl⟩
    · left; refine ⟨hpos, fun k hk => ?_⟩; dsimp only
      rw [hwordAt (6 + 4 * args.nCcNodes + 2 * nEqs + 2 * k) (by omega),
          hwordAt (6 + 4 * args.nCcNodes + 2 * nEqs + 2 * k + 1) (by omega)]; exact hdiseqs k hk
    · exact Or.inr ⟨hz, hgl⟩

private theorem op_ar_eq_symApp {rawOpAr : BitVec 32} {nr : NodeRec}
    (hlo : (rawOpAr &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat)
    (hhi : (rawOpAr >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat)
    (heq : rawOpAr = 0x00060001#32) : nr.ar = .symApp ∧ nr.op = NodeOp.symApp.toUInt16 := by
  have h1 : BitVec.ofNat 32 nr.op.toNat = 1#32 := by rw [← hlo, heq]; rfl
  have h2 : BitVec.ofNat 32 nr.ar.toUInt16.toNat = 6#32 := by rw [← hhi, heq]; rfl
  have hlt1 : nr.op.toNat < 2 ^ 32 := Nat.lt_trans nr.op.toBitVec.isLt (by decide)
  have hopN : nr.op.toNat = 1 := by
    have htn := congrArg BitVec.toNat h1; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1] at htn
    exact htn
  have hlt2 : nr.ar.toUInt16.toNat < 2 ^ 32 :=
    Nat.lt_trans nr.ar.toUInt16.toBitVec.isLt (by decide)
  have harN : nr.ar.toUInt16.toNat = 6 := by
    have htn := congrArg BitVec.toNat h2; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2] at htn
    exact htn
  have har : nr.ar = .symApp := by
    cases hc : nr.ar <;> rw [hc] at harN <;> first | rfl | cases harN
  exact ⟨har, UInt16.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hopN)⟩

private theorem subCcArgs_of_step {s : StepRec} {cert : List UInt8} {baseW : Nat}
    (hsz : s.args.size = s.header.nArg.toNat) (hna : s.header.nArg.toNat = 4)
    (hargAt : ∀ j (hj : j < s.args.size),
      s.args[j] = UInt32.ofNat (u32AtBytes cert (baseW + j))) :
    s.subCcArgs? = some
      ⟨u32AtBytes cert baseW, u32AtBytes cert (baseW + 1),
       u32AtBytes cert (baseW + 2), u32AtBytes cert (baseW + 3)⟩ := by
  have hsz4 : s.args.size = 4 := by omega
  unfold StepRec.subCcArgs?; simp only [hsz4, ↓reduceDIte]
  have hnat : ∀ k, (UInt32.ofNat (u32AtBytes cert k)).toNat = u32AtBytes cert k := fun k =>
    Nat.mod_eq_of_lt (u32AtBytes_lt _ _)
  rw [hargAt 0 (by omega), hargAt 1 (by omega), hargAt 2 (by omega), hargAt 3 (by omega),
    hnat, hnat, hnat, hnat, Nat.add_zero]

private theorem ccMapTids_ofBitVec_setWidth32 (cert : List UInt8) (baseOff nCc idx : Nat)
    (hidx : idx < nCc) :
    UInt32.ofBitVec (BitVec.setWidth 32 (auxRd32 cert (baseOff + 4 * idx))) =
      (ccMapTids cert baseOff nCc).getD idx 0 := by
  rw [ccMapTids_getD _ _ _ _ hidx]
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  change _ = (auxRd32 cert (baseOff + 4 * idx)).toNat % 2 ^ 32
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (auxRd32_lt cert (baseOff + 4 * idx))]

private theorem bv64_shl2_toNat {x : BitVec 64} (hx : 4 * x.toNat < 2 ^ 64) :
    (x <<< (2 : Val i64)).toNat = 4 * x.toNat := by
  change (x <<< (2 : Nat)).toNat = 4 * x.toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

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

private theorem bv64_sub_le_of_ult_false {a b c : BitVec 64}
    (hcb : c.toNat ≤ b.toNat) (h : (b - c).ult a = false) : a.toNat ≤ b.toNat - c.toNat := by
  have h1 := le_of_bv_ult_false h; rwa [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hcb)] at h1

private theorem bv64_shl2_le_sub_of_ult_false {n b c : BitVec 64}
    (hn : n.toNat ≤ 0x04000000) (hcb : c.toNat ≤ b.toNat)
    (h : (b - c).ult (n <<< (2 : Val i64)) = false) : 4 * n.toNat ≤ b.toNat - c.toNat := by
  have h1 := bv64_sub_le_of_ult_false hcb h; rwa [bv64_shl2_toNat (by omega)] at h1

private theorem cc_expected_bytes_toNat (nCc nEqs nDi : BitVec 64)
    (h1 : nCc.toNat ≤ 0x04000000) (h2 : nEqs.toNat ≤ 0x04000000) (h3 : nDi.toNat ≤ 0x04000000) :
    (((((6 : Val i64) + (nCc <<< (2 : Val i64))) + (nEqs <<< (1 : Val i64))) +
      (nDi <<< (1 : Val i64))) <<< (2 : Val i64)).toNat =
      4 * (6 + 4 * nCc.toNat + 2 * nEqs.toNat + 2 * nDi.toNat) := by
  change ((((6#64 + (nCc <<< (2 : Nat))) + (nEqs <<< (1 : Nat))) +
    (nDi <<< (1 : Nat))) <<< (2 : Nat)).toNat = _
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq,
    show (6#64 : BitVec 64).toNat = 6 from rfl]; omega

private theorem cc_rec_off0_toNat {u : BitVec 64} (hu : u.toNat ≤ 0x04000000) :
    (((6 : Val i64) + (u <<< (2 : Val i64))) <<< (2 : Val i64)).toNat = 4 * (6 + 4 * u.toNat) := by
  change ((6#64 + (u <<< (2 : Nat))) <<< (2 : Nat)).toNat = _
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq,
    show (6#64 : BitVec 64).toNat = 6 from rfl]; omega

private theorem cc_rec_offK_toNat (r : Nat) {u rv : BitVec 64}
    (hu : u.toNat ≤ 0x04000000) (hrv : rv.toNat = r) (hr : r ≤ 3) :
    ((((6 : Val i64) + (u <<< (2 : Val i64))) + rv) <<< (2 : Val i64)).toNat =
      4 * (6 + 4 * u.toNat + r) := by
  change (((6#64 + (u <<< (2 : Nat))) + rv) <<< (2 : Nat)).toNat = _
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq, hrv,
    show (6#64 : BitVec 64).toNat = 6 from rfl]; omega

private theorem cc_eq_off0_toNat (nCc k : BitVec 64)
    (h1 : nCc.toNat ≤ 0x04000000) (h2 : k.toNat ≤ 0x04000000) :
    ((((6 : Val i64) + (nCc <<< (2 : Val i64))) + (k <<< (1 : Val i64))) <<<
      (2 : Val i64)).toNat = 4 * (6 + 4 * nCc.toNat + 2 * k.toNat) := by
  change (((6#64 + (nCc <<< (2 : Nat))) + (k <<< (1 : Nat))) <<< (2 : Nat)).toNat = _
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq,
    show (6#64 : BitVec 64).toNat = 6 from rfl]; omega

private theorem cc_eq_off1_toNat (nCc k : BitVec 64)
    (h1 : nCc.toNat ≤ 0x04000000) (h2 : k.toNat ≤ 0x04000000) :
    (((((6 : Val i64) + (nCc <<< (2 : Val i64))) + (k <<< (1 : Val i64))) +
      (1 : Val i64)) <<< (2 : Val i64)).toNat = 4 * (6 + 4 * nCc.toNat + 2 * k.toNat + 1) := by
  change ((((6#64 + (nCc <<< (2 : Nat))) + (k <<< (1 : Nat))) + 1#64) <<< (2 : Nat)).toNat = _
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq,
    show (6#64 : BitVec 64).toNat = 6 from rfl, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega

private theorem cc_diseq_off0_toNat (nCc nEqs j : BitVec 64)
    (h1 : nCc.toNat ≤ 0x04000000) (h2 : nEqs.toNat ≤ 0x04000000) (h3 : j.toNat ≤ 0x04000000) :
    (((((6 : Val i64) + (nCc <<< (2 : Val i64))) + (nEqs <<< (1 : Val i64))) +
      (j <<< (1 : Val i64))) <<< (2 : Val i64)).toNat =
      4 * (6 + 4 * nCc.toNat + 2 * nEqs.toNat + 2 * j.toNat) := by
  change ((((6#64 + (nCc <<< (2 : Nat))) + (nEqs <<< (1 : Nat))) +
    (j <<< (1 : Nat))) <<< (2 : Nat)).toNat = _
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq,
    show (6#64 : BitVec 64).toNat = 6 from rfl]; omega

private theorem cc_diseq_off1_toNat (nCc nEqs j : BitVec 64)
    (h1 : nCc.toNat ≤ 0x04000000) (h2 : nEqs.toNat ≤ 0x04000000) (h3 : j.toNat ≤ 0x04000000) :
    ((((((6 : Val i64) + (nCc <<< (2 : Val i64))) + (nEqs <<< (1 : Val i64))) +
      (j <<< (1 : Val i64))) + (1 : Val i64)) <<< (2 : Val i64)).toNat =
      4 * (6 + 4 * nCc.toNat + 2 * nEqs.toNat + 2 * j.toNat + 1) := by
  change (((((6#64 + (nCc <<< (2 : Nat))) + (nEqs <<< (1 : Nat))) +
    (j <<< (1 : Nat))) + 1#64) <<< (2 : Nat)).toNat = _
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq,
    show (6#64 : BitVec 64).toNat = 6 from rfl, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega

private theorem wp_call_aux_rd32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {base : BitVec 64} {bs : List UInt8} {baseByte offN : Nat} {R : Mem 64 → Prop}
    (hsub : a0.val = base + BitVec.ofNat 64 baseByte) (hoff : a1.val.toNat = offN)
    (hfit : base.toNat + bs.length < 2 ^ 64) (hlen : baseByte + offN + 4 ≤ bs.length)
    (hm : (bytes base bs ⋆ R) m) (hk : wp Γ Q X (k (auxRd32 bs (baseByte + offN), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (a0, a1, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hAux
  refine ⟨base, bs, baseByte, R, hsub, hfit, by rw [hoff]; exact hlen, hm, ?_⟩; rwa [hoff]

private theorem wp_call_rd_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    {base : BitVec 64} {bs : List UInt8} {baseWord wN : Nat} {R : Mem 64 → Prop}
    (hsub : a0.val = base + BitVec.ofNat 64 (4 * baseWord)) (hoff : a1.val.toNat = wN)
    (hfit : base.toNat + bs.length < 2 ^ 64) (hlen : 4 * (baseWord + wN) + 4 ≤ bs.length)
    (hm : (bytes base bs ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32AtBytes bs (baseWord + wN)), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (a0, a1, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hRd
  refine ⟨base, bs, baseWord, R, hsub, hfit, by rw [hoff]; exact hlen, hm, ?_⟩; rwa [hoff]

private theorem wp_cc_call_sym_addr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hSymAddr : Γ.Has "cpc_sym_addr" cpcSymAddrSpec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {Ric : Mem 64 → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hmIC : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Ric) m)
    (htotSy32 : (⟨p, c⟩ : DagView).nSyms < 2 ^ 32)
    {csymBv : BitVec 64} (hcsymLt : csymBv.toNat < (⟨p, c⟩ : DagView).nSyms)
    {a0 a1 : Arg Val i64} {a2 : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (ha0 : a0.val = in0Ptr) (ha1 : a1.val = certPtr) (ha2 : a2.val = BitVec.setWidth 32 csymBv)
    (hk : ∀ (saddr : BitVec 64) (yr : SymRec) (Rsym : Mem 64 → Prop),
      (⟨p, c⟩ : DagView).symRec? csymBv.toNat = some yr →
      (bytes saddr (rawSymRec in0 cert csymBv.toNat).toBytes ⋆ Rsym) m →
      ((rawSymRec in0 cert csymBv.toNat).kind_arity >>> 8) = yr.arity.toBitVec →
      wp Γ Q X (k (saddr, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64])
      "cpc_sym_addr" (a0, a1, a2, ()) k) m := by
  rcases focus_rawSymRec_props hctx hcsymLt hmIC with ⟨hcsymBnd, ⟨Rsym, hmSym⟩, yr, hyrEq, hyrArEq⟩
  have h32 : (BitVec.setWidth 32 csymBv).toNat = csymBv.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hcsymLt htotSy32)]
  apply wp_call_of_spec; dsimp only [vals]; rw [ha0, ha1, ha2]; apply hSymAddr
  refine ⟨in0, cert, Ric, hctx.1, by rw [h32]; exact hcsymBnd, hmIC, ?_⟩
  rw [h32]; exact hk _ yr Rsym hyrEq hmSym hyrArEq

private theorem wp_cc_load_sym_ka {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {saddr : BitVec 64} {rawS : CpcSymRec} {Rsym : Mem 64 → Prop}
    (hmSym : (bytes saddr rawS.toBytes ⋆ Rsym) m)
    {ptr : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hptr : ptr.val = saddr + 4#64) (hk : wp Γ Q X (k rawS.kind_arity) m) :
    wp Γ Q X (.load i32 ptr k) m :=
  wp_load_bytes_off 4 rfl (by decide) hmSym hptr
    (by rw [rawS.toBytes_length]; decide) (by rw [rawS.toBytes_length]; decide)
    rawS.slice_kind_arity hk

private theorem wp_cc_call_node_addr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {Rbufs : Mem 64 → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ Rbufs) m)
    {tid32 : BitVec 32} (htidLt : tid32.toNat < (⟨p, c⟩ : DagView).nNodes)
    (htidBnd : tid32.toNat < rawNodeBound true in0 cert)
    {a0 a1 : Arg Val i64} {a2 : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (ha0 : a0.val = in0Ptr) (ha1 : a1.val = certPtr) (ha2 : a2.val = tid32)
    (hk : ∀ (naddr : BitVec 64) (nr : NodeRec) (Rnode : Mem 64 → Prop),
      (⟨p, c⟩ : DagView).nodeRec? tid32.toNat = some nr →
      (bytes naddr (rawNodeRec in0 cert tid32.toNat).toBytes ⋆ Rnode) m →
      (rawNodeRec in0 cert tid32.toNat).a0 = nr.a0.toBitVec →
      (rawNodeRec in0 cert tid32.toNat).a1 = nr.a1.toBitVec →
      ((rawNodeRec in0 cert tid32.toNat).op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat →
      ((rawNodeRec in0 cert tid32.toNat).op_ar >>> 16) =
        BitVec.ofNat 32 nr.ar.toUInt16.toNat →
      (nr.ar = .symApp →
        nr.a0.toNat + nr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode tid32.toNat).size) →
      wp Γ Q X (k (naddr, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64])
      "cpc_node_addr" (a0, a1, a2, ()) k) m := by
  obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hctx.1 htidBnd hmBufs
  rcases nodeRec_of_lt_nNodes (p := p) (c := c) (tid := tid32.toNat) htidLt with ⟨nr, hnr⟩
  have hnb := nodeRec_bounds_of_rawDagCtx hctx htidLt hnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _, _, _, _, _, _, _, hSymAppB⟩
  apply wp_call_of_spec; dsimp only [vals]; rw [ha0, ha1, ha2]; apply hAddr
  refine ⟨true, in0, cert, Rbufs, hctx.1, htidBnd, hmBufs, ?_⟩
  exact hk _ nr Rnode hnr hmNode ha0Eq ha1Eq hopLo hopHi (fun har => (hSymAppB har).2.2.1)

private theorem wp_cc_load_node_opar {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {naddr : BitVec 64} {rawN : CpcNodeRec} {Rnode : Mem 64 → Prop}
    (hmNode : (bytes naddr rawN.toBytes ⋆ Rnode) m)
    {ptr : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hptr : ptr.val = naddr + 8#64) (hk : wp Γ Q X (k rawN.op_ar) m) :
    wp Γ Q X (.load i32 ptr k) m :=
  wp_load_bytes_off 8 rfl (by decide) hmNode hptr
    (by rw [rawN.toBytes_length]; decide) (by rw [rawN.toBytes_length]; decide)
    rawN.slice_op_ar hk

private theorem wp_cc_load_node_a1 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {naddr : BitVec 64} {rawN : CpcNodeRec} {Rnode : Mem 64 → Prop} {nr : NodeRec}
    (hmNode : (bytes naddr rawN.toBytes ⋆ Rnode) m) (ha1Eq : rawN.a1 = nr.a1.toBitVec)
    {ptr : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hptr : ptr.val = naddr + 4#64) (hk : wp Γ Q X (k nr.a1.toBitVec) m) :
    wp Γ Q X (.load i32 ptr k) m :=
  wp_load_bytes_off 4 rfl (by decide) hmNode hptr
    (by rw [rawN.toBytes_length]; decide) (by rw [rawN.toBytes_length]; decide)
    rawN.slice_a1 (ha1Eq ▸ hk)

private theorem wp_cc_load_node_a0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {naddr : BitVec 64} {rawN : CpcNodeRec} {Rnode : Mem 64 → Prop} {nr : NodeRec}
    (hmNode : (bytes naddr rawN.toBytes ⋆ Rnode) m) (ha0Eq : rawN.a0 = nr.a0.toBitVec)
    {ptr : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hptr : ptr.val = naddr) (hk : wp Γ Q X (k nr.a0.toBitVec) m) :
    wp Γ Q X (.load i32 ptr k) m :=
  wp_load_bytes_zero rfl (by decide) hmNode hptr
    (by rw [rawN.toBytes_length]; decide) (by rw [rawN.toBytes_length]; decide)
    rawN.slice_a0 (ha0Eq ▸ hk)

private theorem wp_cc_call_pool_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hRd : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {Ric : Mem 64 → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hmIC : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Ric) m)
    {tid idx : Nat} (htidLt : tid < (⟨p, c⟩ : DagView).nNodes)
    (hidxLt : idx < ((⟨p, c⟩ : DagView).poolForNode tid).size)
    {a0 a1 : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (ha0 : a0.val = rawLocalPoolBase
      (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ tid)) in0Ptr certPtr in0 cert)
    (ha1 : a1.val.toNat = idx)
    (hk : ∀ (rawW : Nat), rawW < 2 ^ 32 →
      ((⟨p, c⟩ : DagView).poolForNode tid)[idx]? = some (UInt32.ofNat rawW) →
      wp Γ Q X (k (BitVec.ofNat 32 rawW, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (a0, a1, ()) k) m := by
  rcases poolForNode_rd_u32_props hctx (cur := tid) htidLt hidxLt hmIC
    with ⟨pB, pBs, pW, Rp, hpEq, hpFit, hpBnd, hmP, hpEl⟩
  refine wp_call_rd_u32 hRd (ha0.trans hpEq) ha1 hpFit hpBnd hmP ?_
  refine hk (u32AtBytes pBs (pW + idx)) (u32AtBytes_lt _ _) ?_
  rw [Array.getElem?_eq_getElem hidxLt, hpEl]

private theorem pool_u32_eq_csym_of_bne_false {d : DagView} {tid idx rawW : Nat}
    {csymBv : BitVec 64} (hraw32 : rawW < 2 ^ 32)
    (hEl : (d.poolForNode tid)[idx]? = some (UInt32.ofNat rawW))
    (hEqB : (BitVec.setWidth 64 (BitVec.ofNat 32 rawW) != csymBv) = false) :
    (d.poolForNode tid)[idx]? = some (UInt32.ofNat csymBv.toNat) := by
  have hEq := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hEqB)
  rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraw32] at hEq; rwa [hEq] at hEl

private theorem pool_u32_eq_map_of_bne_false {d : DagView} {tid idx rawW : Nat}
    {cert : List UInt8} {baseMapOff nCc ca : Nat} {mapVal : BitVec 64}
    (hraw32 : rawW < 2 ^ 32) (hEl : (d.poolForNode tid)[idx]? = some (UInt32.ofNat rawW))
    (hcaLt : ca < nCc) (hmapVal : mapVal = auxRd32 cert (baseMapOff + 4 * ca))
    (hEqB : (BitVec.setWidth 64 (BitVec.ofNat 32 rawW) != mapVal) = false) :
    (d.poolForNode tid)[idx]? = some ((ccMapTids cert baseMapOff nCc).getD ca 0) := by
  rw [hEl, ccMapTids_getD _ _ _ _ hcaLt]
  have hEq := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hEqB)
  rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraw32, hmapVal] at hEq; rw [hEq]

private theorem u32_add_imm_toNat (u : UInt32) {k : Nat} {kv : Val i64}
    (hkv : kv.toNat = k) (hk : k ≤ 2) :
    (BitVec.setWidth 64 u.toBitVec + kv).toNat = u.toNat + k := by
  have : u.toBitVec.toNat < 2 ^ 32 := u.toBitVec.isLt
  rw [BitVec.toNat_add, bv32_setWidth64_toNat, hkv, Nat.mod_eq_of_lt (by omega)]; rfl

private theorem wp_cc_call_justify_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hJustEq : Γ.Has "cpc_justify_eq" cpcJustifyEqSpec)
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen stepPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx pos : Nat}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {F : Mem 64 → Prop}
    (hstepPtr : stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
        ws ⋆ F) m)
    {mapBase nCcN uIdx vIdx : Nat} (huLt : uIdx < nCcN) (hvLt : vIdx < nCcN)
    {a0 a1 : Arg Val i64} {a2 a3 a4 : Arg Val i32} {wantB : Bool}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (ha0 : a0.val = workPtr) (ha1 : a1.val = stepPtr)
    (ha2 : a2.val = BitVec.setWidth 32 (auxRd32 cert (mapBase + 4 * uIdx)))
    (ha3 : a3.val = BitVec.setWidth 32 (auxRd32 cert (mapBase + 4 * vIdx)))
    (ha4 : (a4.val != 0#32) = wantB)
    (hk : ∀ rJ : BitVec 64, (rJ = 0#64 ∨ rJ = 1#64) →
      (rJ = 1#64 → CcClauseJustEq ⟨p, c⟩ premTerms s.header.concl
        (ccMapTids cert mapBase nCcN) uIdx vIdx wantB) →
      wp Γ Q X (k (rJ, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32, i32, i32]) (bs := [i64])
      "cpc_justify_eq" (a0, a1, a2, a3, a4, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [ha0, ha1, ha2, ha3]; apply hJustEq
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
    in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
    ws, s, premTerms, F, hstepPtr, hact, hm, fun rJ hr01 hrOk => hk rJ hr01 fun hr1 => ?_⟩
  have hj := hrOk hr1; dsimp only at hj
  rwa [ha4, ccMapTids_ofBitVec_setWidth32 _ _ _ _ huLt,
       ccMapTids_ofBitVec_setWidth32 _ _ _ _ hvLt] at hj

private theorem cc_sub_wlen_le {p : Prob} {c : Cert} {workLen : BitVec 64}
    (htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32)
    (hwlLe : (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat) :
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : BitVec 64)) <<< (3 : BitVec 64)).toNat ≤
      workLen.toNat - wl.scratchOff := by
  intro wl
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  have hscrLe : wl.scratchOff ≤ workLen.toNat := Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have hscrLt64 : wl.scratchOff < 2 ^ 64 := Nat.lt_of_le_of_lt hscrLe workLen.isLt
  have hsubLe : BitVec.ofNat 64 wl.scratchOff ≤ workLen :=
    BitVec.le_def.mpr (by rw [bv64_ofNat_toNat_of_lt hscrLt64]; exact hscrLe)
  have hsubN : (workLen - BitVec.ofNat 64 wl.scratchOff).toNat = workLen.toNat - wl.scratchOff := by
    rw [BitVec.toNat_sub_of_le hsubLe, bv64_ofNat_toNat_of_lt hscrLt64]
  change (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : Nat)) <<< (3 : Nat)).toNat ≤ _
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hsubN,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

private theorem cpc_cc_bounds_from_guards {certPtr : BitVec 64} {cert : List UInt8}
    {auxOff auxBytes ccOffN ccLenN mapOffN nCcN : Nat} {auxBytesBv : BitVec 64}
    (_hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (_hauxFit : auxOff + auxBytes ≤ cert.length) (hauxBv : auxBytesBv.toNat = auxBytes)
    (hccOff32 : ccOffN < 2 ^ 32) (hccLen32 : ccLenN < 2 ^ 32)
    (hmapOff32 : mapOffN < 2 ^ 32) (hnCc32 : nCcN < 2 ^ 32)
    (hccOffLeB : auxBytesBv.ult (BitVec.setWidth 64 (BitVec.ofNat 32 ccOffN)) = false)
    (hccLenLeB : (auxBytesBv - BitVec.setWidth 64 (BitVec.ofNat 32 ccOffN)).ult
      (BitVec.setWidth 64 (BitVec.ofNat 32 ccLenN)) = false)
    (hccLenGeB : (BitVec.setWidth 64 (BitVec.ofNat 32 ccLenN)).ult (24 : BitVec 64) = false)
    (hnCcNzB : decide (BitVec.setWidth 64 (BitVec.ofNat 32 nCcN) = (0 : BitVec 64)) = false)
    (hnCcMaxB : (0x04000000 : BitVec 64).ult (BitVec.setWidth 64 (BitVec.ofNat 32 nCcN)) = false)
    (hmapOffLeB : auxBytesBv.ult (BitVec.setWidth 64 (BitVec.ofNat 32 mapOffN)) = false)
    (hmapLenLeB : (auxBytesBv - BitVec.setWidth 64 (BitVec.ofNat 32 mapOffN)).ult
      (BitVec.setWidth 64 (BitVec.ofNat 32 nCcN) <<< (2 : Val i64)) = false) :
    let ccOffBv := BitVec.setWidth 64 (BitVec.ofNat 32 ccOffN)
    let ccLenBv := BitVec.setWidth 64 (BitVec.ofNat 32 ccLenN)
    let mapOffBv := BitVec.setWidth 64 (BitVec.ofNat 32 mapOffN)
    let nCcBv := BitVec.setWidth 64 (BitVec.ofNat 32 nCcN)
    ccOffBv.toNat = ccOffN ∧ ccLenBv.toNat = ccLenN ∧
    mapOffBv.toNat = mapOffN ∧ nCcBv.toNat = nCcN ∧
    ccOffN ≤ auxBytes ∧ ccLenN ≤ auxBytes - ccOffN ∧ 24 ≤ ccLenN ∧
    1 ≤ nCcN ∧ nCcN ≤ 0x04000000 ∧ mapOffN ≤ auxBytes ∧ 4 * nCcN ≤ auxBytes - mapOffN ∧
    certPtr + BitVec.ofNat 64 auxOff + ccOffBv = certPtr + BitVec.ofNat 64 (auxOff + ccOffN) ∧
    certPtr + BitVec.ofNat 64 auxOff + mapOffBv = certPtr + BitVec.ofNat 64 (auxOff + mapOffN) := by
  dsimp only
  have h1 : (BitVec.setWidth 64 (BitVec.ofNat 32 ccOffN)).toNat = ccOffN := by
    rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hccOff32]
  have h2 : (BitVec.setWidth 64 (BitVec.ofNat 32 ccLenN)).toNat = ccLenN := by
    rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hccLen32]
  have h3 : (BitVec.setWidth 64 (BitVec.ofNat 32 mapOffN)).toNat = mapOffN := by
    rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmapOff32]
  have h4 : (BitVec.setWidth 64 (BitVec.ofNat 32 nCcN)).toNat = nCcN := by
    rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnCc32]
  have hcO : ccOffN ≤ auxBytes := by
    have h := le_of_bv_ult_false hccOffLeB; rwa [hauxBv, h1] at h
  have hcL : ccLenN ≤ auxBytes - ccOffN := by
    have h := bv64_sub_le_of_ult_false (by rw [h1, hauxBv]; exact hcO) hccLenLeB
    rwa [hauxBv, h1, h2] at h
  have hc24 : 24 ≤ ccLenN := by
    have h := le_of_bv_ult_false hccLenGeB; change 24 ≤ _ at h; rwa [h2] at h
  have hnPos : 1 ≤ nCcN := by
    have hne := of_decide_eq_false hnCcNzB
    have : nCcN ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq (by rw [h4, hz]; rfl))
    omega
  have hnM : nCcN ≤ 0x04000000 := by
    have h := le_of_bv_ult_false hnCcMaxB; change _ ≤ 0x04000000 at h; rwa [h4] at h
  have hmO : mapOffN ≤ auxBytes := by
    have h := le_of_bv_ult_false hmapOffLeB; rwa [hauxBv, h3] at h
  have hmL : 4 * nCcN ≤ auxBytes - mapOffN := by
    have h := bv64_shl2_le_sub_of_ult_false (by rw [h4]; exact hnM)
      (by rw [h3, hauxBv]; exact hmO) hmapLenLeB
    rwa [h4, hauxBv, h3] at h
  have hpC : certPtr + BitVec.ofNat 64 auxOff + BitVec.setWidth 64 (BitVec.ofNat 32 ccOffN) =
      certPtr + BitVec.ofNat 64 (auxOff + ccOffN) := by
    rw [show BitVec.setWidth 64 (BitVec.ofNat 32 ccOffN) = BitVec.ofNat 64 ccOffN by
      apply BitVec.eq_of_toNat_eq; rw [h1, bv64_ofNat_toNat_of_lt (by omega)]]
    exact ptr_add_ofNat_assoc certPtr auxOff ccOffN
  have hpM : certPtr + BitVec.ofNat 64 auxOff + BitVec.setWidth 64 (BitVec.ofNat 32 mapOffN) =
      certPtr + BitVec.ofNat 64 (auxOff + mapOffN) := by
    rw [show BitVec.setWidth 64 (BitVec.ofNat 32 mapOffN) = BitVec.ofNat 64 mapOffN by
      apply BitVec.eq_of_toNat_eq; rw [h3, bv64_ofNat_toNat_of_lt (by omega)]]
    exact ptr_add_ofNat_assoc certPtr auxOff mapOffN
  exact ⟨h1, h2, h3, h4, hcO, hcL, hc24, hnPos, hnM, hmO, hmL, hpC, hpM⟩

private theorem cpc_cc_active_ctx_props
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen stepPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx pos : Nat}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId}
    (hstepPtr : stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms) :
    let d : DagView := ⟨p, c⟩
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    let totNodes := p.header.nNodes.toNat + c.header.nNodesX.toNat
    let totSyms := p.header.nSyms.toNat + c.header.nSymsX.toNat
    let stepOff := c.header.layout.stepOff
    let sh := stepHdrAt cert (stepOff + 4 * pos)
    let ch := certHdrAt cert
    RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
    RawCertFramed cert ∧ certPtr.toNat + cert.length < 2 ^ 64 ∧
    workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
    p.header = (probHdrAt in0).toWire ∧ c.header = ch.toWire ∧
    totNodes < 2 ^ 32 ∧ totSyms < 2 ^ 32 ∧ d.nNodes = totNodes ∧ d.nSyms = totSyms ∧
    c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length ∧
    s.args.size = s.header.nArg.toNat ∧ stepOff % 4 = 0 ∧
    stepOff + 4 * c.header.stepWords.toNat ≤ cert.length ∧
    pos + 4 + s.header.nPrem.toNat + s.header.nArg.toNat ≤ c.header.stepWords.toNat ∧
    (∀ j (hj : j < s.args.size), s.args[j] =
      UInt32.ofNat (u32AtBytes cert (stepOff / 4 + pos + 4 + s.header.nPrem.toNat + j))) ∧
    sh.n_prem = s.header.nPrem.toBitVec ∧ sh.n_arg = s.header.nArg.toBitVec ∧
    stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) ∧
    ws.state.in0_ptr = in0Ptr ∧ ws.state.cert_ptr = certPtr ∧
    ws.state.work_len = workLen ∧ ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff ∧
    ws.state.total_nodes = BitVec.ofNat 32 totNodes ∧
    ws.state.total_syms = BitVec.ofNat 32 totSyms ∧
    (BitVec.setWidth 64 ch.aux_bytes).toNat = c.header.auxBytes.toNat := by
  dsimp only
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, _, _, _, _, hstepLt, hsAt, hposEnc, _, _, _⟩
  have hinv := rawDagCtx_inv hctx; dsimp only at hinv
  rcases hinv with ⟨_, _, hpHdr, hcHdr, _, hsyP, hnP, _, _, _, _, hsyC, hnC, _, _, hcStepsSz,
    _, _, _, _, _, _, _⟩
  have hdagCopy := hctx.1
  unfold RawDagFramed at hdagCopy; dsimp only at hdagCopy; simp only [↓reduceIte] at hdagCopy
  rcases hdagCopy with ⟨_, _, hcf, hcertFit, _, htotSyBnd, htotNBnd⟩
  rw [← hpHdr, ← hcHdr] at htotSyBnd htotNBnd
  have hcb := certLayout_bounds hcf; dsimp only at hcb; rw [← hcHdr] at hcb
  have hstepLtA : stepIdx < c.steps.size := by omega
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    have hget : c.steps[stepIdx]'hstepLtA = s :=
      Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
    simpa [hget, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  rw [hdrop] at hposEnc
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEnc with
    ⟨_, _, _, hargSz, hstep4, hstepBnd, hnextLe, hhdrMatch, _, hargAt, _⟩
  rcases stepHdr_fields_of_toWire hhdrMatch with ⟨_, _, _, _, hshNPrem, hshNArg⟩
  refine ⟨hctx, hcf, hcertFit, hworkFit, hwlLe, hpHdr, hcHdr,
    Nat.lt_trans htotNBnd (by decide), Nat.lt_trans htotSyBnd (by decide),
    by unfold DagView.nNodes; dsimp only; omega, by unfold DagView.nSyms; dsimp only; omega,
    by omega, hargSz, hstep4, hstepBnd, hnextLe, hargAt,
    by rw [hshNPrem], by rw [hshNArg],
    by rw [hstepPtr]; congr 1; congr 1; omega,
    by rw [hstEq]; rfl, by rw [hstEq]; rfl, by rw [hstEq]; rfl,
    by rw [hstEq]; rfl, by rw [hstEq]; rfl, by rw [hstEq]; rfl, ?_⟩
  have : (certHdrAt cert).toWire.auxBytes.toNat = (certHdrAt cert).aux_bytes.toNat := rfl
  rw [bv32_setWidth64_toNat, ← this, ← hcHdr]

local macro "guard_ret0" herr:ident h:ident : tactic =>
  `(tactic|
    first
    | c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr) (fun $h => ?_)
    | refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr) (fun $h => ?_))

local macro "srefine " e:term : tactic => `(tactic| ((try c0_hstraight); refine $e))
local macro "sapply " e:term : tactic => `(tactic| ((try c0_hstraight); apply $e))

public theorem cpc_check_sub_cc_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hAuxRd32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hSymAddr : Γ.Has "cpc_sym_addr" cpcSymAddrSpec)
    (hJustEq : Γ.Has "cpc_justify_eq" cpcJustifyEqSpec)
    (hCcSolve : Γ.Has "cc_solve_bytes" CC.solveBytesSpec) :
    ∀ xs m Q X, cpcCheckSubCcSpec xs m Q X →
      Func.wp Γ cpc_check_sub_cc_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  let d : DagView := ⟨p, c⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let totNodes := p.header.nNodes.toNat + c.header.nNodesX.toNat
  let totSyms := p.header.nSyms.toNat + c.header.nSymsX.toNat
  let auxOff := c.header.layout.auxOff; let auxBytes := c.header.auxBytes.toNat
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
  let ch := certHdrAt cert
  rcases cpc_cc_active_ctx_props hstepPtr hact with
    ⟨hctx, hcf, hcertFit, hworkFit, hwlLe, hpHdr, hcHdr, htotN32, htotSy32,
     hdNodesEq, hdSymsEq, hauxFit, hargSz, hstep4, hstepBnd, hnextLe, hargAt,
     hshNPremBv, hshNArgBv, hstepPtrW, hstIn0, hstCert, hstWorkLen, hstScrOff,
     hstTotN, hstTotSy, hauxBytesBvN⟩
  obtain ⟨Ric, hmIC⟩ := sep_pick_ic4 hm; obtain ⟨Rcert, hmCert⟩ := sep_pick_cert hmIC
  obtain ⟨Rbufs, hmBufs⟩ : ∃ Rbufs, (cpcBufs true in0Ptr in0 certPtr cert ⋆ Rbufs) m :=
    ⟨Ric, by unfold cpcBufs; simpa [sep_assoc] using hmIC⟩
  have hmCh := bytes_focus_certHdr hcf.1 (by omega) hmCert
  have hmSh0 := bytes_focus_stepHdr (off := stepOff + 4 * pos)
    (by (try dsimp only [stepOff] at *); omega) (by (try dsimp only [stepOff] at *); omega) hmCert
  rw [← hstepPtr] at hmSh0
  obtain ⟨Rst, hmSt⟩ : ∃ Rst, (bytes workPtr ws.state.toBytes ⋆ Rst) m := by
    have hmWs := hm; focus_slice .state at hmWs; (try dsimp only [Ws.Store.get] at hmWs)
    exact sep_pick_mid4 hmWs
  unfold Func.wp cpc_check_sub_cc_body
  (try c0_hstraight); step_st_cc hmSt; (try c0_hstraight); step_st_cc hmSt; rw [hstIn0, hstCert]
  sapply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAuxOff
  refine ⟨cert, _, hcf, hcertFit, hmCert, ?_⟩; rw [← hcHdr]
  (try c0_hstraight); step_ch_cc ch hmCh
  iterate 4 ((try c0_hstraight); step_sh_cc sh hmSh0)
  rw [hshNPremBv, hshNArgBv]
  guard_ret0 herr0 _hopcB; guard_ret0 herr0 _hflB; guard_ret0 herr0 hnaB
  have hnaEq4 : s.header.nArg.toNat = 4 := congrArg BitVec.toNat (eq_of_bne_false hnaB)
  have haidx0 : ((4 : Val i64) + BitVec.setWidth 64 s.header.nPrem.toBitVec).toNat =
      4 + s.header.nPrem.toNat := by
    have : s.header.nPrem.toBitVec.toNat < 2 ^ 32 := s.header.nPrem.toBitVec.isLt
    change (4#64 + BitVec.setWidth 64 s.header.nPrem.toBitVec).toNat = _
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
      bv32_setWidth64_toNat, Nat.mod_eq_of_lt (by omega)]; rfl
  have haidxK : ∀ (j : Nat) (jv : Val i64), jv.toNat = j → j ≤ 3 →
      (((4 : Val i64) + BitVec.setWidth 64 s.header.nPrem.toBitVec) + jv).toNat =
        4 + s.header.nPrem.toNat + j := fun j jv hjv _ => by
    have : s.header.nPrem.toBitVec.toNat < 2 ^ 32 := s.header.nPrem.toBitVec.isLt
    rw [BitVec.toNat_add, haidx0, hjv, Nat.mod_eq_of_lt (by omega)]
  srefine wp_call_rd_u32 hRd32 hstepPtrW haidx0 hcertFit
    (by (try dsimp only [stepOff] at *); omega) hmCert ?_
  srefine wp_call_rd_u32 hRd32 hstepPtrW (haidxK 1 _ rfl (by decide)) hcertFit
    (by (try dsimp only [stepOff] at *); omega) hmCert ?_
  srefine wp_call_rd_u32 hRd32 hstepPtrW (haidxK 2 _ rfl (by decide)) hcertFit
    (by (try dsimp only [stepOff] at *); omega) hmCert ?_
  srefine wp_call_rd_u32 hRd32 hstepPtrW (haidxK 3 _ rfl (by decide)) hcertFit
    (by (try dsimp only [stepOff] at *); omega) hmCert ?_
  let baseArgW := stepOff / 4 + pos + 4 + s.header.nPrem.toNat
  rw [show stepOff / 4 + pos + (4 + s.header.nPrem.toNat) = baseArgW by
        dsimp only [baseArgW]; omega,
      show stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 1) = baseArgW + 1 by
        dsimp only [baseArgW]; omega,
      show stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 2) = baseArgW + 2 by
        dsimp only [baseArgW]; omega,
      show stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 3) = baseArgW + 3 by
        dsimp only [baseArgW]; omega]
  have hargsPre := subCcArgs_of_step (baseW := baseArgW) hargSz hnaEq4 (fun j hj => hargAt j hj)
  generalize hccOffDef : u32AtBytes cert baseArgW = ccOffN at hargsPre ⊢
  generalize hccLenDef : u32AtBytes cert (baseArgW + 1) = ccLenN at hargsPre ⊢
  generalize hmapOffDef : u32AtBytes cert (baseArgW + 2) = mapOffN at hargsPre ⊢
  generalize hnCcDef : u32AtBytes cert (baseArgW + 3) = nCcN at hargsPre ⊢
  guard_ret0 herr0 _hcAlign; guard_ret0 herr0 hccOffLeB; guard_ret0 herr0 hccLenLeB
  guard_ret0 herr0 _hlAlign; guard_ret0 herr0 hccLenGeB
  guard_ret0 herr0 hnCcNzB; guard_ret0 herr0 hnCcMaxB
  guard_ret0 herr0 hmapOffLeB; guard_ret0 herr0 hmapLenLeB
  rcases cpc_cc_bounds_from_guards hcertFit hauxFit hauxBytesBvN
    (hccOffDef ▸ u32AtBytes_lt _ _) (hccLenDef ▸ u32AtBytes_lt _ _)
    (hmapOffDef ▸ u32AtBytes_lt _ _) (hnCcDef ▸ u32AtBytes_lt _ _)
    hccOffLeB hccLenLeB hccLenGeB hnCcNzB hnCcMaxB hmapOffLeB hmapLenLeB with
    ⟨hccOffBvN, hccLenBvN, hmapOffBvN, hnCcBvN, hccOffLe, hccLenLe, hccLenGe24,
     hnCcPos, hnCcMax, hmapOffLe, hmapLenLe, hccPtrEq, hmapPtrEq⟩
  srefine wp_call_aux_rd32 hAuxRd32 hccPtrEq (offN := 0) rfl hcertFit (by omega) hmCert ?_
  guard_ret0 herr0 _hmagicB
  srefine wp_call_aux_rd32 hAuxRd32 hccPtrEq (offN := 4) rfl hcertFit (by omega) hmCert ?_
  guard_ret0 herr0 hnCcHdrB
  have hccHdr1 : (auxRd32 cert (auxOff + ccOffN + 4)).toNat = nCcN := by
    rw [eq_of_bne_false hnCcHdrB, hnCcBvN]
  srefine wp_call_aux_rd32 hAuxRd32 hccPtrEq (offN := 8) rfl hcertFit (by omega) hmCert ?_
  srefine wp_call_aux_rd32 hAuxRd32 hccPtrEq (offN := 12) rfl hcertFit (by omega) hmCert ?_
  srefine wp_call_aux_rd32 hAuxRd32 hccPtrEq (offN := 16) rfl hcertFit (by omega) hmCert ?_
  srefine wp_call_aux_rd32 hAuxRd32 hccPtrEq (offN := 20) rfl hcertFit (by omega) hmCert ?_
  generalize hnEqsDef : auxRd32 cert (auxOff + ccOffN + 8) = nEqsBv
  generalize hnDiDef : auxRd32 cert (auxOff + ccOffN + 12) = nDiseqsBv
  generalize hglhsDef : auxRd32 cert (auxOff + ccOffN + 16) = glhsBv
  generalize hgrhsDef : auxRd32 cert (auxOff + ccOffN + 20) = grhsBv
  guard_ret0 herr0 hnEqsMaxB; guard_ret0 herr0 hnDiMaxB; guard_ret0 herr0 hccLenEqB
  have hnEqsMax : nEqsBv.toNat ≤ 0x04000000 := le_of_bv_ult_false hnEqsMaxB
  have hnDiseqsMax : nDiseqsBv.toNat ≤ 0x04000000 := le_of_bv_ult_false hnDiMaxB
  have hccLenExact : ccLenN = 4 * (6 + 4 * nCcN + 2 * nEqsBv.toNat + 2 * nDiseqsBv.toNat) := by
    have htn := congrArg BitVec.toNat (eq_of_bne_false hccLenEqB)
    have hexp := cc_expected_bytes_toNat (BitVec.setWidth 64 (BitVec.ofNat 32 nCcN))
      nEqsBv nDiseqsBv (by rw [hnCcBvN]; exact hnCcMax) hnEqsMax hnDiseqsMax
    rw [hccLenBvN] at htn; rw [hnCcBvN] at hexp; exact htn.trans hexp
  refine wp_loop_inv_same (ts := [i64])
    (fun (u, ()) =>
      u.toNat ≤ nCcN ∧ ∀ i < u.toNat, CcNodeWireOk p c cert auxOff ccOffN mapOffN nCcN i)
    (fun (u, ()) => nCcN - u.toNat)
    (fun _ hJU => by
      c0_hfast_nogrp_nobound
      exact hJU (0#64, ()) ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩)
    (fun _ (u, ()) ⟨huLe, hnodesU⟩ ihU => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun huLtB => ?_) (fun huGeB => ?_)
  · have huLt : u.toNat < nCcN := by have h1 := lt_of_bv_ult_true huLtB; rwa [hnCcBvN] at h1
    srefine wp_call_aux_rd32 hAuxRd32 hmapPtrEq (bv64_shl2_toNat (x := u) (by omega)) hcertFit
      (by omega) hmCert ?_
    have htid64Lt32Pre : (auxRd32 cert (auxOff + mapOffN + 4 * u.toNat)).toNat < 2 ^ 32 :=
      auxRd32_lt _ _
    have hmapGetUPre : (ccMapTids cert (auxOff + mapOffN) nCcN).getD u.toNat 0 =
        UInt32.ofBitVec (BitVec.setWidth 32 (auxRd32 cert (auxOff + mapOffN + 4 * u.toNat))) :=
      (ccMapTids_ofBitVec_setWidth32 _ _ _ _ huLt).symm
    generalize htidDef : auxRd32 cert (auxOff + mapOffN + 4 * u.toNat) = tid64
      at htid64Lt32Pre hmapGetUPre ⊢
    (try c0_hstraight); step_st_cc hmSt; rw [hstTotN]; guard_ret0 herr0 htidLtB
    have htidLt : tid64.toNat < totNodes := by
      have h1 := lt_of_bv_ule_false htidLtB
      rwa [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32] at h1
    let tid32 : BitVec 32 := BitVec.setWidth 32 tid64
    have htid32Nat : tid32.toNat = tid64.toNat := by
      dsimp only [tid32]; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt htid64Lt32Pre]
    have htidLtD : tid32.toNat < d.nNodes := by rw [hdNodesEq, htid32Nat]; exact htidLt
    have htidBnd : tid32.toNat < rawNodeBound true in0 cert := by
      unfold rawNodeBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr, htid32Nat]; exact htidLt
    srefine wp_call_aux_rd32 hAuxRd32 hccPtrEq (cc_rec_off0_toNat (by omega)) hcertFit
      (by omega) hmCert ?_
    srefine wp_call_aux_rd32 hAuxRd32 hccPtrEq (cc_rec_offK_toNat 1 (by omega) rfl (by decide))
      hcertFit (by omega) hmCert ?_
    srefine wp_call_aux_rd32 hAuxRd32 hccPtrEq (cc_rec_offK_toNat 2 (by omega) rfl (by decide))
      hcertFit (by omega) hmCert ?_
    srefine wp_call_aux_rd32 hAuxRd32 hccPtrEq (cc_rec_offK_toNat 3 (by omega) rfl (by decide))
      hcertFit (by omega) hmCert ?_
    generalize htagDef : auxRd32 cert (auxOff + ccOffN + 4 * (6 + 4 * u.toNat)) = tagBv
    generalize hcsymDef : auxRd32 cert (auxOff + ccOffN + 4 * (6 + 4 * u.toNat + 1)) = csymBv
    generalize hca0Def : auxRd32 cert (auxOff + ccOffN + 4 * (6 + 4 * u.toNat + 2)) = ca0Bv
    generalize hca1Def : auxRd32 cert (auxOff + ccOffN + 4 * (6 + 4 * u.toNat + 3)) = ca1Bv
    refine wp_join0_same (CcNodeWireOk p c cert auxOff ccOffN mapOffN nCcN u.toNat)
      (fun _ hnodeOk => by
        (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
        have huSucc : (u + 1#64).toNat = u.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        exact ihU (u + 1#64, ()) (by dsimp only; rw [huSucc]; omega)
          ⟨by rw [huSucc]; omega, fun i hi => by
            rw [huSucc] at hi; by_cases hie : i = u.toNat
            · subst hie; exact hnodeOk
            · exact hnodesU i (by omega)⟩)
      (fun _ hJNode => ?_)
    c0_hstraight
    refine wp_jnz_split' (fun htag0B => ?_) (fun _htagNe0B => ?_)
    · guard_ret0 herr0 hcsymEqB; c0_hfast_nogrp_nobound; apply hJNode
      have htag0 : tagBv.toNat = 0 := by rw [of_decide_eq_true htag0B]; rfl
      have hcsymEq : csymBv.toNat = tid32.toNat := by
        rw [eq_of_bne_false hcsymEqB, bv32_setWidth64_toNat]
      refine ⟨by rw [hmapGetUPre]; exact htidLtD, Or.inl ?_⟩
      rw [htagDef, hcsymDef, hmapGetUPre]; exact ⟨htag0, hcsymEq⟩
    · refine wp_join0_same (CcNodeWireOk p c cert auxOff ccOffN mapOffN nCcN u.toNat)
        (fun _ hnodeOk => by
          (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound; exact hJNode hnodeOk)
        (fun _ hJNode1 => ?_)
      c0_hstraight
      refine wp_jnz_split' (fun htag1B => ?_) (fun _htagNe1B => ?_)
      · have htag1 : tagBv.toNat = 1 := by rw [of_decide_eq_true htag1B]; rfl
        guard_ret0 herr0 hca0LtB
        (try c0_hstraight); step_st_cc hmSt; rw [hstTotSy]; guard_ret0 herr0 hcsymLtB
        have hca0Lt : ca0Bv.toNat < u.toNat := lt_of_bv_ule_false hca0LtB
        have hcsymLtD : csymBv.toNat < d.nSyms := by
          have h1 := lt_of_bv_ule_false hcsymLtB
          rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotSy32] at h1
          rwa [hdSymsEq]
        srefine wp_cc_call_sym_addr hSymAddr hctx hmIC (hdSymsEq ▸ htotSy32) hcsymLtD rfl rfl rfl
          fun saddr yr Rsym hyrEq hmSym hyrAr => ?_
        srefine wp_cc_load_sym_ka hmSym rfl ?_; guard_ret0 herr0 har1B
        have hyrAr1 : yr.arity = 1 :=
          UInt32.toBitVec_inj.mp (hyrAr.symm.trans (eq_of_bne_false har1B))
        srefine wp_cc_call_node_addr hAddr hctx hmBufs htidLtD htidBnd rfl rfl rfl
          fun naddr nr Rnode hnr hmNode ha0Eq ha1Eq hopLo hopHi hPoolBnd => ?_
        srefine wp_cc_load_node_opar hmNode rfl ?_; guard_ret0 herr0 hopAppB
        srefine wp_cc_load_node_a1 hmNode ha1Eq rfl ?_; guard_ret0 herr0 ha1Eq2B
        have ⟨harApp, hopApp⟩ := op_ar_eq_symApp hopLo hopHi (eq_of_bne_false hopAppB)
        have ha1Eq2 : nr.a1 = 2 := UInt32.toBitVec_inj.mp (eq_of_bne_false ha1Eq2B)
        have hpoolLe : nr.a0.toNat + 2 ≤ ((⟨p, c⟩ : DagView).poolForNode tid32.toNat).size := by
          have h1 := hPoolBnd harApp; rw [ha1Eq2] at h1; exact h1
        sapply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
        refine ⟨in0, cert, _, hctx.1, hmIC, ?_⟩
        srefine wp_cc_load_node_a0 hmNode ha0Eq rfl ?_
        srefine wp_cc_call_pool_u32 hRd32 hctx hmIC (idx := nr.a0.toNat) htidLtD (by omega) rfl
          (bv32_setWidth64_toNat _) fun w0 hw0_32 hEl0 => ?_
        guard_ret0 herr0 hp0EqB
        srefine wp_cc_load_node_a0 hmNode ha0Eq rfl ?_
        srefine wp_cc_call_pool_u32 hRd32 hctx hmIC (idx := nr.a0.toNat + 1) htidLtD (by omega) rfl
          (u32_add_imm_toNat nr.a0 (k := 1) rfl (by decide)) fun w1 hw1_32 hEl1 => ?_
        srefine wp_call_aux_rd32 hAuxRd32 hmapPtrEq (bv64_shl2_toNat (x := ca0Bv) (by omega))
          hcertFit (by omega) hmCert ?_
        guard_ret0 herr0 hp1EqB; c0_hfast_nogrp_nobound; apply hJNode1
        refine ⟨by rw [hmapGetUPre]; exact htidLtD, Or.inr (Or.inl ?_)⟩
        rw [htagDef, hcsymDef, hca0Def, hmapGetUPre]
        exact ⟨htag1, hca0Lt, hcsymLtD, yr, nr, hyrEq, hyrAr1, hnr, harApp, hopApp, ha1Eq2,
          pool_u32_eq_csym_of_bne_false hw0_32 hEl0 hp0EqB,
          pool_u32_eq_map_of_bne_false hw1_32 hEl1 (Nat.lt_trans hca0Lt huLt) rfl hp1EqB⟩
      · c0_hstraight
        refine wp_jnz_split' (fun htag2B => ?_)
          (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
        have htag2 : tagBv.toNat = 2 := by rw [of_decide_eq_true htag2B]; rfl
        guard_ret0 herr0 hca0LtB; guard_ret0 herr0 hca1LtB
        (try c0_hstraight); step_st_cc hmSt; rw [hstTotSy]; guard_ret0 herr0 hcsymLtB
        have hca0Lt : ca0Bv.toNat < u.toNat := lt_of_bv_ule_false hca0LtB
        have hca1Lt : ca1Bv.toNat < u.toNat := lt_of_bv_ule_false hca1LtB
        have hcsymLtD : csymBv.toNat < d.nSyms := by
          have h1 := lt_of_bv_ule_false hcsymLtB
          rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotSy32] at h1
          rwa [hdSymsEq]
        srefine wp_cc_call_sym_addr hSymAddr hctx hmIC (hdSymsEq ▸ htotSy32) hcsymLtD rfl rfl rfl
          fun saddr yr Rsym hyrEq hmSym hyrAr => ?_
        srefine wp_cc_load_sym_ka hmSym rfl ?_; guard_ret0 herr0 har2B
        have hyrAr2 : yr.arity = 2 :=
          UInt32.toBitVec_inj.mp (hyrAr.symm.trans (eq_of_bne_false har2B))
        srefine wp_cc_call_node_addr hAddr hctx hmBufs htidLtD htidBnd rfl rfl rfl
          fun naddr nr Rnode hnr hmNode ha0Eq ha1Eq hopLo hopHi hPoolBnd => ?_
        srefine wp_cc_load_node_opar hmNode rfl ?_; guard_ret0 herr0 hopAppB
        srefine wp_cc_load_node_a1 hmNode ha1Eq rfl ?_; guard_ret0 herr0 ha1Eq3B
        have ⟨harApp, hopApp⟩ := op_ar_eq_symApp hopLo hopHi (eq_of_bne_false hopAppB)
        have ha1Eq3 : nr.a1 = 3 := UInt32.toBitVec_inj.mp (eq_of_bne_false ha1Eq3B)
        have hpoolLe : nr.a0.toNat + 3 ≤ ((⟨p, c⟩ : DagView).poolForNode tid32.toNat).size := by
          have h1 := hPoolBnd harApp; rw [ha1Eq3] at h1; exact h1
        sapply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
        refine ⟨in0, cert, _, hctx.1, hmIC, ?_⟩
        srefine wp_cc_load_node_a0 hmNode ha0Eq rfl ?_
        srefine wp_cc_call_pool_u32 hRd32 hctx hmIC (idx := nr.a0.toNat) htidLtD (by omega) rfl
          (bv32_setWidth64_toNat _) fun w0 hw0_32 hEl0 => ?_
        guard_ret0 herr0 hp0EqB
        srefine wp_cc_load_node_a0 hmNode ha0Eq rfl ?_
        srefine wp_cc_call_pool_u32 hRd32 hctx hmIC (idx := nr.a0.toNat + 1) htidLtD (by omega) rfl
          (u32_add_imm_toNat nr.a0 (k := 1) rfl (by decide)) fun w1 hw1_32 hEl1 => ?_
        srefine wp_call_aux_rd32 hAuxRd32 hmapPtrEq (bv64_shl2_toNat (x := ca0Bv) (by omega))
          hcertFit (by omega) hmCert ?_
        guard_ret0 herr0 hp1EqB
        srefine wp_cc_load_node_a0 hmNode ha0Eq rfl ?_
        srefine wp_cc_call_pool_u32 hRd32 hctx hmIC (idx := nr.a0.toNat + 2) htidLtD (by omega) rfl
          (u32_add_imm_toNat nr.a0 (k := 2) rfl (by decide)) fun w2 hw2_32 hEl2 => ?_
        srefine wp_call_aux_rd32 hAuxRd32 hmapPtrEq (bv64_shl2_toNat (x := ca1Bv) (by omega))
          hcertFit (by omega) hmCert ?_
        guard_ret0 herr0 hp2EqB; c0_hfast_nogrp_nobound; apply hJNode1
        refine ⟨by rw [hmapGetUPre]; exact htidLtD, Or.inr (Or.inr ?_)⟩
        rw [htagDef, hcsymDef, hca0Def, hca1Def, hmapGetUPre]
        exact ⟨htag2, hca0Lt, hca1Lt, hcsymLtD, yr, nr, hyrEq, hyrAr2, hnr, harApp, hopApp, ha1Eq3,
          pool_u32_eq_csym_of_bne_false hw0_32 hEl0 hp0EqB,
          pool_u32_eq_map_of_bne_false hw1_32 hEl1 (Nat.lt_trans hca0Lt huLt) rfl hp1EqB,
          pool_u32_eq_map_of_bne_false hw2_32 hEl2 (Nat.lt_trans hca1Lt huLt) rfl hp2EqB⟩
  · have huEq : u.toNat = nCcN := by have h1 := le_of_bv_ult_false huGeB; rw [hnCcBvN] at h1; omega
    rw [huEq] at hnodesU
    let mapTids := ccMapTids cert (auxOff + mapOffN) nCcN
    refine wp_loop_inv_same (ts := [i64])
      (fun (k, ()) =>
        k.toNat ≤ nEqsBv.toNat ∧
        ∀ i < k.toNat,
          let ew := 6 + 4 * nCcN + 2 * i
          let eu := (auxRd32 cert (auxOff + ccOffN + 4 * ew)).toNat
          let ev := (auxRd32 cert (auxOff + ccOffN + 4 * (ew + 1))).toNat
          eu < nCcN ∧ ev < nCcN ∧ CcClauseJustEq d premTerms s.header.concl mapTids eu ev false)
      (fun (k, ()) => nEqsBv.toNat - k.toNat)
      (fun _ hJK => by
        c0_hfast_nogrp_nobound
        exact hJK (0#64, ()) ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩)
      (fun _ (k, ()) ⟨hkLe, heqsK⟩ ihK => ?_)
    c0_hstraight
    refine wp_jnz_split' (fun hkLtB => ?_) (fun hkGeB => ?_)
    · have hkLt : k.toNat < nEqsBv.toNat := lt_of_bv_ult_true hkLtB
      srefine wp_call_aux_rd32 hAuxRd32 hccPtrEq
        (cc_eq_off0_toNat _ k (by rw [hnCcBvN]; exact hnCcMax) (by omega))
        hcertFit (by omega) hmCert ?_
      srefine wp_call_aux_rd32 hAuxRd32 hccPtrEq
        (cc_eq_off1_toNat _ k (by rw [hnCcBvN]; exact hnCcMax) (by omega))
        hcertFit (by omega) hmCert ?_
      rw [hnCcBvN]
      generalize heuDef : auxRd32 cert (auxOff + ccOffN + 4 * (6 + 4 * nCcN + 2 * k.toNat)) = euBv
      generalize hevDef :
        auxRd32 cert (auxOff + ccOffN + 4 * (6 + 4 * nCcN + 2 * k.toNat + 1)) = evBv
      guard_ret0 herr0 heuLtB; guard_ret0 herr0 hevLtB
      have heuLt : euBv.toNat < nCcN := by have h1 := lt_of_bv_ule_false heuLtB; rwa [hnCcBvN] at h1
      have hevLt : evBv.toNat < nCcN := by have h1 := lt_of_bv_ule_false hevLtB; rwa [hnCcBvN] at h1
      srefine wp_call_aux_rd32 hAuxRd32 hmapPtrEq (bv64_shl2_toNat (x := euBv) (by omega)) hcertFit
        (by omega) hmCert ?_
      srefine wp_call_aux_rd32 hAuxRd32 hmapPtrEq (bv64_shl2_toNat (x := evBv) (by omega)) hcertFit
        (by omega) hmCert ?_
      srefine wp_cc_call_justify_eq hJustEq hstepPtr hact hm heuLt hevLt
        rfl rfl rfl rfl rfl fun rJ hrJ01 hrJOk => ?_
      guard_ret0 herr0 hrJNe0; c0_hfast_nogrp_nobound
      have hjust := hrJOk (hrJ01.resolve_left (of_decide_eq_false hrJNe0))
      have hkSucc : (k + 1#64).toNat = k.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact ihK (k + 1#64, ()) (by dsimp only; rw [hkSucc]; omega)
        ⟨by rw [hkSucc]; omega, fun i hi => by
          rw [hkSucc] at hi; by_cases hie : i = k.toNat
          · subst hie; dsimp only; rw [heuDef, hevDef]; exact ⟨heuLt, hevLt, hjust⟩
          · exact heqsK i (by omega)⟩
    · have hkEq : k.toNat = nEqsBv.toNat := by have h1 := le_of_bv_ult_false hkGeB; omega
      rw [hkEq] at heqsK
      refine wp_join0_same
        ((0 < nDiseqsBv.toNat ∧
          ∀ j < nDiseqsBv.toNat,
            let dw := 6 + 4 * nCcN + 2 * nEqsBv.toNat + 2 * j
            let du := (auxRd32 cert (auxOff + ccOffN + 4 * dw)).toNat
            let dv := (auxRd32 cert (auxOff + ccOffN + 4 * (dw + 1))).toNat
            du < nCcN ∧ dv < nCcN ∧ CcClauseJustEq d premTerms s.header.concl mapTids du dv true) ∨
         (nDiseqsBv.toNat = 0 ∧ glhsBv.toNat < nCcN ∧ grhsBv.toNat < nCcN ∧
          CcClauseJustEq d premTerms s.header.concl mapTids glhsBv.toNat grhsBv.toNat true))
        (fun _ hgoalOk => ?_)
        (fun _ hJGoal => ?_)
      · (try dsimp only [Blocks.get])
        (try c0_hstraight); step_st_cc hmSt; (try c0_hstraight); step_st_cc hmSt
        rw [hstWorkLen, hstScrOff]; c0_hstraight
        have hrawSubLePre :
            (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : BitVec 64)) <<<
              (3 : BitVec 64)).toNat ≤ workLen.toNat - wl.scratchOff :=
          cc_sub_wlen_le htotN32 hwlLe
        refine wp_join_same (ts := [i64])
          (fun (swLen, ()) =>
            swLen.toNat ≤ workLen.toNat - wl.scratchOff ∧ swLen.toNat ≤ 0x40000000)
          (fun _ (swLen, ()) ⟨hswLe, hswCap⟩ => ?_)
          (fun _ hJSw => by
            refine wp_jnz_split' (fun hgtB => ?_) (fun hleB => ?_)
            · c0_hfast_nogrp_nobound; apply hJSw
              have hgt := lt_of_bv_ult_true hgtB
              change 0x40000000 <
                (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : BitVec 64)) <<<
                  (3 : BitVec 64)).toNat at hgt
              exact ⟨by change 0x40000000 ≤ _; omega, Nat.le_refl _⟩
            · c0_hfast_nogrp_nobound; apply hJSw
              exact ⟨hrawSubLePre, le_of_bv_ult_false hleB⟩)
        (try dsimp only [Blocks.get])
        (try c0_hstraight); step_st_cc hmSt; rw [hstScrOff]; c0_hstraight
        have hccEndCert : auxOff + ccOffN + ccLenN ≤ cert.length := by
          dsimp only [auxOff, auxBytes] at hauxFit hccOffLe hccLenLe ⊢; omega
        rcases cpcWork_focus_cc_solve hccPtrEq hccEndCert hcertFit hworkFit hwlLe
          htotN32 (by dsimp only [wl] at hswLe; exact hswLe) hm
          with ⟨wb, Fcc, hccBsLen, hwbLen, hmCc, hUnfCc⟩
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCcSolve
        refine ⟨(cert.drop (auxOff + ccOffN)).take ccLenN, [], wb, Fcc,
          hmCc, by rw [hccLenBvN, hccBsLen], rfl, hwbLen.symm,
          by rw [hccBsLen]; omega, by decide, by rw [hwbLen]; omega,
          fun rC wb' m' hwb'Len hrC01 hmCc' hrcOk => ?_⟩
        c0_hfast_nogrp_nobound
        refine hQ rC m' hrC01 (hUnfCc wb' m' hwb'Len hmCc') fun hr1 => ?_
        rcases hrcOk hr1 with ⟨ps, hbo, hvalid⟩
        exact subCc_close_witness hargsPre hccEndCert hnCcPos hbo hvalid
          hccLenExact hccHdr1
          (congrArg BitVec.toNat hnEqsDef) (congrArg BitVec.toNat hnDiDef)
          (congrArg BitVec.toNat hglhsDef) (congrArg BitVec.toNat hgrhsDef)
          hnodesU heqsK hgoalOk
      · c0_hstraight
        refine wp_jnz_split' (fun hndPosB => ?_) (fun hnd0B => ?_)
        · have hndPos : 0 < nDiseqsBv.toNat := lt_of_bv_ult_true hndPosB
          refine wp_loop_inv_same (ts := [i64])
            (fun (j, ()) =>
              j.toNat ≤ nDiseqsBv.toNat ∧
              ∀ r < j.toNat,
                let dw := 6 + 4 * nCcN + 2 * nEqsBv.toNat + 2 * r
                let du := (auxRd32 cert (auxOff + ccOffN + 4 * dw)).toNat
                let dv := (auxRd32 cert (auxOff + ccOffN + 4 * (dw + 1))).toNat
                du < nCcN ∧ dv < nCcN ∧
                CcClauseJustEq d premTerms s.header.concl mapTids du dv true)
            (fun (j, ()) => nDiseqsBv.toNat - j.toNat)
            (fun _ hJJ => by
              c0_hfast_nogrp_nobound
              exact hJJ (0#64, ()) ⟨Nat.zero_le _, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩)
            (fun _ (j, ()) ⟨hjLe, hdiseqsJ⟩ ihJ => ?_)
          c0_hstraight
          refine wp_jnz_split' (fun hjLtB => ?_) (fun hjGeB => ?_)
          · have hjLt : j.toNat < nDiseqsBv.toNat := lt_of_bv_ult_true hjLtB
            srefine wp_call_aux_rd32 hAuxRd32 hccPtrEq
              (cc_diseq_off0_toNat _ nEqsBv j (by rw [hnCcBvN]; exact hnCcMax) hnEqsMax (by omega))
              hcertFit (by omega) hmCert ?_
            srefine wp_call_aux_rd32 hAuxRd32 hccPtrEq
              (cc_diseq_off1_toNat _ nEqsBv j (by rw [hnCcBvN]; exact hnCcMax) hnEqsMax (by omega))
              hcertFit (by omega) hmCert ?_
            rw [hnCcBvN]
            generalize hduDef :
              auxRd32 cert
                (auxOff + ccOffN + 4 * (6 + 4 * nCcN + 2 * nEqsBv.toNat + 2 * j.toNat)) = duBv
            generalize hdvDef :
              auxRd32 cert
                (auxOff + ccOffN + 4 * (6 + 4 * nCcN + 2 * nEqsBv.toNat + 2 * j.toNat + 1)) = dvBv
            guard_ret0 herr0 hduLtB; guard_ret0 herr0 hdvLtB
            have hduLt : duBv.toNat < nCcN := by
              have h1 := lt_of_bv_ule_false hduLtB; rwa [hnCcBvN] at h1
            have hdvLt : dvBv.toNat < nCcN := by
              have h1 := lt_of_bv_ule_false hdvLtB; rwa [hnCcBvN] at h1
            srefine wp_call_aux_rd32 hAuxRd32 hmapPtrEq (bv64_shl2_toNat (x := duBv) (by omega))
              hcertFit (by omega) hmCert ?_
            srefine wp_call_aux_rd32 hAuxRd32 hmapPtrEq (bv64_shl2_toNat (x := dvBv) (by omega))
              hcertFit (by omega) hmCert ?_
            srefine wp_cc_call_justify_eq hJustEq hstepPtr hact hm hduLt hdvLt
              rfl rfl rfl rfl rfl fun rD hrD01 hrDOk => ?_
            guard_ret0 herr0 hrDNe0; c0_hfast_nogrp_nobound
            have hjust := hrDOk (hrD01.resolve_left (of_decide_eq_false hrDNe0))
            have hjSucc : (j + 1#64).toNat = j.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            exact ihJ (j + 1#64, ()) (by dsimp only; rw [hjSucc]; omega)
              ⟨by rw [hjSucc]; omega, fun r hr => by
                rw [hjSucc] at hr; by_cases hre : r = j.toNat
                · subst hre; dsimp only; rw [hduDef, hdvDef]; exact ⟨hduLt, hdvLt, hjust⟩
                · exact hdiseqsJ r (by omega)⟩
          · have hjEq : j.toNat = nDiseqsBv.toNat := by
              have h1 := le_of_bv_ult_false hjGeB; omega
            rw [hjEq] at hdiseqsJ; c0_hfast_nogrp_nobound
            exact hJGoal (Or.inl ⟨hndPos, hdiseqsJ⟩)
        · have hnd0 : nDiseqsBv.toNat = 0 := by
            have h1 := le_of_bv_ult_false hnd0B; change nDiseqsBv.toNat ≤ 0 at h1; omega
          guard_ret0 herr0 hglLtB; guard_ret0 herr0 hgrLtB
          have hglLt : glhsBv.toNat < nCcN := by
            have h1 := lt_of_bv_ule_false hglLtB; rwa [hnCcBvN] at h1
          have hgrLt : grhsBv.toNat < nCcN := by
            have h1 := lt_of_bv_ule_false hgrLtB; rwa [hnCcBvN] at h1
          srefine wp_call_aux_rd32 hAuxRd32 hmapPtrEq (bv64_shl2_toNat (x := glhsBv) (by omega))
            hcertFit (by omega) hmCert ?_
          srefine wp_call_aux_rd32 hAuxRd32 hmapPtrEq (bv64_shl2_toNat (x := grhsBv) (by omega))
            hcertFit (by omega) hmCert ?_
          srefine wp_cc_call_justify_eq hJustEq hstepPtr hact hm hglLt hgrLt
            rfl rfl rfl rfl rfl fun rG hrG01 hrGOk => ?_
          guard_ret0 herr0 hrGNe0; c0_hfast_nogrp_nobound
          have hjust := hrGOk (hrG01.resolve_left (of_decide_eq_false hrGNe0))
          exact hJGoal (Or.inr ⟨hnd0, hglLt, hgrLt, hjust⟩)

/-! ## 6. Compile-Time `#assert_std3` Kernel Axiom Audits -/

#assert_std3 cpc_aux_rd32_wp
#assert_std3 cpc_aux_rd64_wp
#assert_std3 cpc_cert_aux_off_wp
#assert_std3 cpc_node_lit_base_wp
#assert_std3 cpc_node_lit_bound_wp
#assert_std3 cpc_sym_addr_wp
#assert_std3 cpc_eq_matches_wp
#assert_std3 cpc_lit_justifies_eq_wp
#assert_std3 cpc_justify_eq_wp
#assert_std3 cpc_check_sub_cc_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
