/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubArt
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Bitblast.Proofs.Full
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.CheckSound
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
# Shared `StepOp.subArt` (`0x0088`) WP Proofs Part 1 (`Cpc.CheckCore.Proofs.Sub.Art1`)

FrameCalc WP soundness proofs (`set_option framecalc.check true`, `<= std3`, `0` sorry,
`0` `maxHeartbeats` overrides) for all `30` C0 functions in `Cpc.CheckCore.Src.SubArt`,
packaged into `cpcSubArt_tableImpl : TableImpl Γ cpc_sub_art_fns subArtSpecs`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std Std.Internal.Sat Std.ExtHashMap Std.Tactic.BVDecide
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

scoped fc_recipe! artC0CallR (h) :=
  "(try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $h"
scoped fc_recipe! artJzrR (e h) := "
  (try c0_hstraight)
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $e) fun $h => ?_"
scoped fc_recipe! artJzrAnonR (e) := "
  (try c0_hstraight)
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $e) fun _ => ?_"
scoped macro "c0s" : tactic => `(tactic| (try c0_hstraight))
scoped macro "c0fg" : tactic => `(tactic| c0_hfast_nogrp_nobound)
scoped macro "c0call " h:fcRecipeArg : tactic => `(tactic| frecipe artC0CallR $h)
scoped macro "jzr " e:term:max "," h:fcRecipeArg : tactic => `(tactic| frecipe artJzrR ($e) $h)
scoped macro "jzr_ " e:term:max : tactic => `(tactic| frecipe artJzrAnonR ($e))

/-! ## 1. Pure `BVP1` & Branch Helpers (`<= std3`) -/

public theorem jnz_eq {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a != b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = false) : a = b :=
  bne_eq_false_iff_eq.mp h

public theorem jnz_ne {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a == b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = false) : a ≠ b :=
  beq_eq_false_iff_ne.mp h

public theorem jnz_eq_t {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a == b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = true) : a = b :=
  beq_iff_eq.mp h

public theorem jnz_ne_t {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a != b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = true) : a ≠ b :=
  bne_iff_ne.mp h

public theorem jnz_lt_of_ule_f {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((b.ule a : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = false) :
    a.toNat < b.toNat := by
  dsimp only [Arg.val, BitVec.ule] at h; exact Nat.lt_of_not_le (of_decide_eq_false h)

public theorem jnz_ge_of_ule_t {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((b.ule a : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = true) :
    b.toNat ≤ a.toNat := by
  dsimp only [Arg.val, BitVec.ule] at h; exact of_decide_eq_true h

public theorem jnz_lt_of_ult_t {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a.ult b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = true) :
    a.toNat < b.toNat := by
  dsimp only [Arg.val, BitVec.ult] at h; exact of_decide_eq_true h

public theorem jnz_ge_of_ult_f {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a.ult b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = false) :
    b.toNat ≤ a.toNat := by
  dsimp only [Arg.val, BitVec.ult] at h; exact Nat.le_of_not_lt (of_decide_eq_false h)

public theorem bv64_ne0_pos {x : BitVec 64} (h : x ≠ 0) : 0 < x.toNat := by
  by_cases hz : x.toNat = 0
  · exact absurd (BitVec.eq_of_toNat_eq hz) h
  · omega

public theorem bvp_valid_bounds {bs : List UInt8} (hv : ValidBVP1 bs) :
    32 ≤ bs.length ∧
    32 + 8 * u32At bs 2 + 4 * u32At bs 4 + 20 * u32At bs 3 = bs.length ∧
    u32At bs 2 < 2 ^ 32 ∧ u32At bs 3 < 2 ^ 32 ∧ u32At bs 4 < 2 ^ 32 :=
  ⟨hv.len_ge, by have := hv.total_len; omega, u32At_lt bs 2, u32At_lt bs 3, u32At_lt bs 4⟩

public theorem bvp_node_in_bounds {bs : List UInt8} (hv : ValidBVP1 bs) {nid f : Nat}
    (hnid : nid < u32At bs 3) (hf : f < 5) :
    bvpNodeByteOff bs nid + 4 * f + 4 ≤ bs.length := by
  unfold bvpNodeByteOff nodesOff; have := hv.total_len; omega

public theorem bvp_aux_hdr (bs : List UInt8) (k : Nat) :
    (auxRd32 bs (4 * k)).toNat = u32At bs k :=
  (u32At_eq_auxRd32 bs k).symm

public theorem bvp_aux_field (bs : List UInt8) (nid f : Nat) :
    (auxRd32 bs (bvpNodeByteOff bs nid + 4 * f)).toNat = bvpNodeField bs nid f := by
  rw [bvpNodeByteOff, bvpNodeField,
    show 4 * (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid) + 4 * f =
      4 * (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + f) by omega]
  exact (u32At_eq_auxRd32 bs _).symm

private theorem bvp_const_cwords_fit {bs : List UInt8} (hv : ValidBVP1 bs) {nid w cwOff : Nat}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opConst)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = cwOff) (hwPos : 0 < w) :
    cwOff + (w + 31) / 32 ≤ u32At bs 4 := by
  have hok := hv.nodes_ok nid hnid
  unfold validNodeAt at hok; dsimp only at hok
  have hf0 : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid) = 1 := hop
  have hf1 : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 1) = w := hw
  have hf2 : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 2) = cwOff := ha
  rw [hf0, hf1, hf2] at hok
  simp only [opVar, opConst, show ¬ ((1 : Nat) ≥ 32) by decide,
    show ((1 : Nat) == 0) = false by decide, show ((1 : Nat) == 1) = true by decide,
    show (w + 31) / 32 > 0 by omega, ↓reduceIte] at hok
  have := of_decide_eq_true hok; omega

private theorem bvp_bitVec_of_cwords {bs : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w cwOff target : Nat}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opConst)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = cwOff) (hwPos : 0 < w)
    (hmatch : ∀ j < (w + 31) / 32,
      let got := u32At bs (cwordsOff (u32At bs 2) + (cwOff + j))
      let exp := (target / 2 ^ (32 * j)) % 2 ^ 32
      if j + 1 = (w + 31) / 32 ∧ w % 32 ≠ 0 then
        got % 2 ^ (w % 32) = exp % 2 ^ (w % 32)
      else got = exp)
    (assign : BVExpr.Assignment) :
    BvpEvalBv nodes assign nid w (BitVec.ofNat w target) := by
  have hfit := bvp_const_cwords_fit hp.valid hnid hop hw ha hwPos
  obtain ⟨val, hrc, hev⟩ := bvpEvalBv_const hp hnid hop hw ha assign
  let nw := (w + 31) / 32
  have hc : ∀ j < nw, cwords.get? (cwOff + j) =
      some (u32At bs (cwordsOff (u32At bs 2) + (cwOff + j))) :=
    fun j hj => hp.cwords_get (cwOff + j) (by omega)
  have h32 : ∀ j < nw, u32At bs (cwordsOff (u32At bs 2) + (cwOff + j)) < 2 ^ 32 :=
    fun _ _ => u32At_lt bs _
  obtain ⟨val', hrc', hbits⟩ := readConstNatAux_cwords_match hc h32
  rw [hrc] at hrc'; injection hrc' with hveq; subst hveq
  have hbv : BitVec.ofNat w val = BitVec.ofNat w target := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]
    have hj : b / 32 < nw := by omega
    have hr : b % 32 < 32 := Nat.mod_lt b (by decide)
    rw [hbits b (by omega), show target.testBit b =
        ((target / 2 ^ (32 * (b / 32))) % 2 ^ 32).testBit (b % 32) by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and, Nat.testBit_div_two_pow]
      congr 1; omega]
    have hm := hmatch (b / 32) hj; dsimp only at hm
    by_cases htop : b / 32 + 1 = (w + 31) / 32 ∧ w % 32 ≠ 0
    · simp only [htop.1, htop.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hm
      have hrm : b % 32 < w % 32 := by omega
      have hmod : ∀ x : Nat, x.testBit (b % 32) = (x % 2 ^ (w % 32)).testBit (b % 32) :=
        fun x => by rw [Nat.testBit_mod_two_pow, decide_eq_true hrm, Bool.true_and]
      rw [hmod (u32At bs (cwordsOff (u32At bs 2) + (cwOff + b / 32))),
        hmod (target / 2 ^ (32 * (b / 32)) % 2 ^ 32), hm]
    · simp only [htop, ↓reduceIte] at hm; rw [hm]
  rwa [hbv] at hev

private theorem top_mask_and_eq (w x : Val i64) (hx32 : x.toNat < 2 ^ 32) :
    let topBits : Val i64 := (32 : Val i64) - (((32 : Val i64) - (w &&& (31 : Val i64))) &&&
      (31 : Val i64))
    let topMask : Val i64 := ((1 : Val i64) <<< (topBits.toNat % 64)) - (1 : Val i64)
    (x &&& topMask).toNat =
      if w.toNat % 32 ≠ 0 then x.toNat % 2 ^ (w.toNat % 32) else x.toNat := by
  intro topBits topMask
  have hrem : (w &&& (31 : Val i64)).toNat = w.toNat % 32 := by
    rw [BitVec.toNat_and, show (31 : Val i64).toNat = 31 from rfl]
    exact Nat.and_two_pow_sub_one_eq_mod w.toNat 5
  have hrLt : w.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  have hsub1 : ((32 : Val i64) - (w &&& (31 : Val i64))).toNat = 32 - w.toNat % 32 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [hrem, show (32 : Val i64).toNat = 32 from rfl]; omega)),
      show (32 : Val i64).toNat = 32 from rfl, hrem]
  have hand1 : (((32 : Val i64) - (w &&& (31 : Val i64))) &&& (31 : Val i64)).toNat =
      (32 - w.toNat % 32) % 32 := by
    rw [BitVec.toNat_and, hsub1, show (31 : Val i64).toNat = 31 from rfl]
    exact Nat.and_two_pow_sub_one_eq_mod _ 5
  have htb : topBits.toNat = if w.toNat % 32 = 0 then 32 else w.toNat % 32 := by
    dsimp only [topBits]
    have hle : (((32 : Val i64) - (w &&& (31 : Val i64))) &&& (31 : Val i64)) ≤ (32 : Val i64) :=
      BitVec.le_def.mpr (by rw [hand1, show (32 : Val i64).toNat = 32 from rfl]; omega)
    rw [BitVec.toNat_sub_of_le hle, show (32 : Val i64).toNat = 32 from rfl, hand1]
    by_cases h0 : w.toNat % 32 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have htbBnd : 1 ≤ topBits.toNat ∧ topBits.toNat ≤ 32 := by
    rw [htb]; split <;> omega
  have hmod64 : topBits.toNat % 64 = topBits.toNat := Nat.mod_eq_of_lt (by omega)
  have hsh : ((1 : Val i64) <<< topBits.toNat).toNat = 2 ^ topBits.toNat := by
    rw [BitVec.toNat_shiftLeft, show (1 : Val i64).toNat = 1 from rfl, Nat.shiftLeft_eq]
    have hlt64 : 1 * 2 ^ topBits.toNat < 2 ^ 64 := by
      have : 2 ^ topBits.toNat ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) htbBnd.2
      omega
    simpa using Nat.mod_eq_of_lt hlt64
  have htm : topMask.toNat = 2 ^ topBits.toNat - 1 := by
    dsimp only [topMask]; rw [hmod64]
    have h1 : 1 ≤ 2 ^ topBits.toNat := Nat.one_le_two_pow
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [hsh, show (1 : Val i64).toNat = 1 from rfl]; omega)),
      hsh, show (1 : Val i64).toNat = 1 from rfl]
  rw [BitVec.toNat_and, htm, Nat.and_two_pow_sub_one_eq_mod, htb]
  by_cases h0 : w.toNat % 32 = 0
  · simp [h0, Nat.mod_eq_of_lt hx32]
  · simp [h0]

private theorem top_mask_eq_of_and_eq {w x y : Val i64}
    (hx32 : x.toNat < 2 ^ 32) (hy32 : y.toNat < 2 ^ 32)
    (heq :
      (x &&& (((1 : Val i64) <<< ((((32 : Val i64) - (((32 : Val i64) - (w &&& (31 : Val i64))) &&&
        (31 : Val i64))).toNat) % 64)) - (1 : Val i64))) =
      (y &&& (((1 : Val i64) <<< ((((32 : Val i64) - (((32 : Val i64) - (w &&& (31 : Val i64))) &&&
        (31 : Val i64))).toNat) % 64)) - (1 : Val i64)))) :
    if w.toNat % 32 ≠ 0 then x.toNat % 2 ^ (w.toNat % 32) = y.toNat % 2 ^ (w.toNat % 32)
    else x.toNat = y.toNat := by
  have hn := congrArg BitVec.toNat heq
  rw [top_mask_and_eq w x hx32, top_mask_and_eq w y hy32] at hn
  by_cases hr : w.toNat % 32 = 0 <;> simp [hr] at hn ⊢ <;> exact hn

/-! ## 2. WP Proofs for `BVP1` Primitives & Constant Checkers (`1..13`) -/

public theorem cpc_bvp_node_off_wp (Γ : Env)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec) :
    ∀ xs m Q X, cpcBvpNodeOffSpec xs m Q X → Func.wp Γ cpc_bvp_node_off_body xs m Q X := by
  rintro ⟨progPtr, nid, ⟨⟩⟩ m Q X ⟨progBytes, R, hv, h60, hfit, hnid, hm, hQ⟩
  obtain ⟨h32, htot, hnv, hnn, hnc⟩ := bvp_valid_bounds hv
  unfold Func.wp cpc_bvp_node_off_body
  c0call hAux32; refine ⟨progPtr, progBytes, 0, R, by simp, hfit, by simp; omega, hm, ?_⟩
  c0call hAux32; refine ⟨progPtr, progBytes, 0, R, by simp, hfit, by simp; omega, hm, ?_⟩
  c0fg; apply hQ
  simp only [Nat.zero_add, show (8 : Val i64).toNat = 4 * 2 from rfl,
    show (16 : Val i64).toNat = 4 * 4 from rfl]
  have hnvEq := bvp_aux_hdr progBytes 2
  have hncEq := bvp_aux_hdr progBytes 4
  have h1 : (auxRd32 progBytes (4 * 2) * (8 : Val i64)).toNat = u32At progBytes 2 * 8 := by
    rw [BitVec.toNat_mul, hnvEq, show (8 : Val i64).toNat = 8 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (auxRd32 progBytes (4 * 4) * (4 : Val i64)).toNat = u32At progBytes 4 * 4 := by
    rw [BitVec.toNat_mul, hncEq, show (4 : Val i64).toNat = 4 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have h3 : (nid * (20 : Val i64)).toNat = nid.toNat * 20 := by
    rw [BitVec.toNat_mul, show (20 : Val i64).toNat = 20 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have h4 : ((32 : Val i64) + auxRd32 progBytes (4 * 2) * (8 : Val i64)).toNat =
      32 + u32At progBytes 2 * 8 := by
    rw [BitVec.toNat_add, show (32 : Val i64).toNat = 32 from rfl, h1]
    exact Nat.mod_eq_of_lt (by omega)
  have h5 : ((32 : Val i64) + auxRd32 progBytes (4 * 2) * (8 : Val i64) +
      auxRd32 progBytes (4 * 4) * (4 : Val i64)).toNat =
      32 + u32At progBytes 2 * 8 + u32At progBytes 4 * 4 := by
    rw [BitVec.toNat_add, h4, h2]; exact Nat.mod_eq_of_lt (by omega)
  unfold bvpNodeByteOff nodesOff
  rw [BitVec.toNat_add, h5, h3, Nat.mod_eq_of_lt (by omega)]; omega

public theorem cpc_bvp_get_arg_wp (Γ : Env)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hNoff : Γ.Has "cpc_bvp_node_off" cpcBvpNodeOffSpec) :
    ∀ xs m Q X, cpcBvpGetArgSpec xs m Q X → Func.wp Γ cpc_bvp_get_arg_body xs m Q X := by
  rintro ⟨progPtr, nid, op, w, field, ⟨⟩⟩ m Q X ⟨progBytes, R, hv, h60, hfit, hfld, hm, hQ⟩
  obtain ⟨h32, htot, _, _, _⟩ := bvp_valid_bounds hv
  unfold Func.wp cpc_bvp_get_arg_body
  c0call hAux32; refine ⟨progPtr, progBytes, 0, R, by simp, hfit, by simp; omega, hm, ?_⟩
  have hnn : (auxRd32 progBytes (0 + (12 : Val i64).toNat)).toNat = u32At progBytes 3 :=
    bvp_aux_hdr progBytes 3
  c0s; refine wp_jnz_split'
    (fun hge => by
      c0fg; refine hQ _ (Or.inl ⟨rfl, fun h => ?_⟩)
      have := jnz_ge_of_ule_t hge; rw [hnn] at this; omega)
    (fun hltB => ?_)
  have hnidLt : nid.toNat < u32At progBytes 3 := by
    have := jnz_lt_of_ule_f hltB; rwa [hnn] at this
  c0call hNoff; refine ⟨progBytes, R, hv, h60, hfit, hnidLt, hm, fun offBv hoff => ?_⟩
  have hb0 := bvp_node_in_bounds hv hnidLt (f := 0) (by omega)
  have hb1 := bvp_node_in_bounds hv hnidLt (f := 1) (by omega)
  have hbF := bvp_node_in_bounds hv hnidLt (f := 2 + field.toNat) (by omega)
  c0call hAux32
  refine ⟨progPtr, progBytes, 0, R, by simp, hfit, by rw [Nat.zero_add, hoff]; omega, hm, ?_⟩
  have hf0Eq : (auxRd32 progBytes (0 + offBv.toNat)).toNat =
      bvpNodeField progBytes nid.toNat 0 := by
    rw [Nat.zero_add, hoff, show bvpNodeByteOff progBytes nid.toNat =
      bvpNodeByteOff progBytes nid.toNat + 4 * 0 by omega, bvp_aux_field]
  c0s; refine wp_jnz_split'
    (fun hne => by
      c0fg; refine hQ _ (Or.inl ⟨rfl, fun h => ?_⟩)
      exact jnz_ne_t hne (BitVec.eq_of_toNat_eq (hf0Eq.trans h.2.1)))
    (fun heqB => ?_)
  have hopEq : bvpNodeField progBytes nid.toNat 0 = op.toNat :=
    hf0Eq.symm.trans (congrArg BitVec.toNat (jnz_eq heqB))
  have h4 : (offBv + (4 : Val i64)).toNat = bvpNodeByteOff progBytes nid.toNat + 4 * 1 := by
    rw [BitVec.toNat_add, hoff, show (4 : Val i64).toNat = 4 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  c0call hAux32
  refine ⟨progPtr, progBytes, 0, R, by simp, hfit, by rw [Nat.zero_add, h4]; omega, hm, ?_⟩
  have hf1Eq : (auxRd32 progBytes (0 + (offBv + (4 : Val i64)).toNat)).toNat =
      bvpNodeField progBytes nid.toNat 1 := by rw [Nat.zero_add, h4, bvp_aux_field]
  c0s; refine wp_jnz_split'
    (fun hne => by
      c0fg; refine hQ _ (Or.inl ⟨rfl, fun h => ?_⟩)
      exact jnz_ne_t hne (BitVec.eq_of_toNat_eq (hf1Eq.trans h.2.2)))
    (fun heqB => ?_)
  have hwEq : bvpNodeField progBytes nid.toNat 1 = w.toNat :=
    hf1Eq.symm.trans (congrArg BitVec.toNat (jnz_eq heqB))
  have hfOff : (offBv + ((2 : Val i64) + field) * (4 : Val i64)).toNat =
      bvpNodeByteOff progBytes nid.toNat + 4 * (2 + field.toNat) := by
    have ha : ((2 : Val i64) + field).toNat = 2 + field.toNat := by
      rw [BitVec.toNat_add, show (2 : Val i64).toNat = 2 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    have hm4 : (((2 : Val i64) + field) * (4 : Val i64)).toNat = (2 + field.toNat) * 4 := by
      rw [BitVec.toNat_mul, ha, show (4 : Val i64).toNat = 4 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add, hoff, hm4, Nat.mod_eq_of_lt (by omega)]; omega
  c0call hAux32
  refine ⟨progPtr, progBytes, 0, R, by simp, hfit, by rw [Nat.zero_add, hfOff]; omega, hm, ?_⟩
  c0fg; refine hQ _ (Or.inr ⟨hnidLt, hopEq, hwEq, ?_⟩)
  rw [Nat.zero_add, hfOff, bvp_aux_field]

public theorem cpc_bvp_match_l_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec) :
    ∀ xs m Q X, cpcBvpMatchLSpec xs m Q X → Func.wp Γ cpc_bvp_match_l_body xs m Q X := by
  rintro ⟨progPtr, nid, op, w, wantA, ⟨⟩⟩ m Q X ⟨progBytes, R, hv, h60, hfit, hm, hQ⟩
  have hretN : Q (0xFFFFFFFF#64, ()) m := hQ _ (Or.inl rfl)
  unfold Func.wp cpc_bvp_match_l_body
  jzr hretN, hneB; have hwaNe := jnz_ne hneB
  c0call hGet; refine ⟨progBytes, R, hv, h60, hfit, by decide, hm, fun r0 hr0 => ?_⟩
  jzr hretN, heqB; have hr0Eq := jnz_eq heqB
  rcases hr0 with ⟨rfl, _⟩ | ⟨h1, h2, h3, h4⟩
  · exact absurd hr0Eq.symm hwaNe
  c0call hGet; refine ⟨progBytes, R, hv, h60, hfit, by decide, hm, fun r1 hr1 => ?_⟩
  c0fg
  rcases hr1 with ⟨rfl, _⟩ | ⟨_, _, _, hr1Eq⟩
  · exact hretN
  · exact hQ r1 (Or.inr ⟨h1, h2, h3, h4.symm.trans (congrArg BitVec.toNat hr0Eq), hr1Eq⟩)

public theorem cpc_bvp_match_r_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec) :
    ∀ xs m Q X, cpcBvpMatchRSpec xs m Q X → Func.wp Γ cpc_bvp_match_r_body xs m Q X := by
  rintro ⟨progPtr, nid, op, w, wantB, ⟨⟩⟩ m Q X ⟨progBytes, R, hv, h60, hfit, hm, hQ⟩
  have hretN : Q (0xFFFFFFFF#64, ()) m := hQ _ (Or.inl rfl)
  unfold Func.wp cpc_bvp_match_r_body
  jzr hretN, hneB; have hwbNe := jnz_ne hneB
  c0call hGet; refine ⟨progBytes, R, hv, h60, hfit, by decide, hm, fun r1 hr1 => ?_⟩
  jzr hretN, heqB; have hr1Eq := jnz_eq heqB
  rcases hr1 with ⟨rfl, _⟩ | ⟨h1, h2, h3, h4⟩
  · exact absurd hr1Eq.symm hwbNe
  c0call hGet; refine ⟨progBytes, R, hv, h60, hfit, by decide, hm, fun r0 hr0 => ?_⟩
  c0fg
  rcases hr0 with ⟨rfl, _⟩ | ⟨_, _, _, hr0Eq⟩
  · exact hretN
  · exact hQ r0 (Or.inr ⟨h1, h2, h3, h4.symm.trans (congrArg BitVec.toNat hr1Eq), hr0Eq⟩)

public theorem cpc_bvp_match_un_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec) :
    ∀ xs m Q X, cpcBvpMatchUnSpec xs m Q X → Func.wp Γ cpc_bvp_match_un_body xs m Q X := by
  rintro ⟨progPtr, nid, op, w, a, ⟨⟩⟩ m Q X ⟨progBytes, R, hv, h60, hfit, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_bvp_match_un_body
  jzr hret0, haNeB; have haNe := jnz_ne haNeB
  c0call hGet; refine ⟨progBytes, R, hv, h60, hfit, by decide, hm, fun r0 hr0 => ?_⟩
  jzr hret0, heqB; have hr0Eq := jnz_eq heqB
  c0fg; refine hQ 1#64 (Or.inr rfl) fun _ => ?_
  rcases hr0 with ⟨rfl, _⟩ | ⟨h1, h2, h3, h4⟩
  · exact absurd hr0Eq.symm haNe
  · exact ⟨h1, h2, h3, h4.symm.trans (congrArg BitVec.toNat hr0Eq)⟩

public theorem cpc_bvp_match_bin_wp (Γ : Env)
    (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec) :
    ∀ xs m Q X, cpcBvpMatchBinSpec xs m Q X → Func.wp Γ cpc_bvp_match_bin_body xs m Q X := by
  rintro ⟨progPtr, nid, op, w, a, b, ⟨⟩⟩ m Q X ⟨progBytes, R, hv, h60, hfit, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_bvp_match_bin_body
  jzr hret0, hbNeB; have hbNe := jnz_ne hbNeB
  c0call hML; refine ⟨progBytes, R, hv, h60, hfit, hm, fun r1 hr1 => ?_⟩
  jzr hret0, heqB; have hr1Eq := jnz_eq heqB
  c0fg; refine hQ 1#64 (Or.inr rfl) fun _ => ?_
  rcases hr1 with rfl | ⟨h1, h2, h3, h4, h5⟩
  · exact absurd hr1Eq.symm hbNe
  · exact ⟨h1, h2, h3, h4, h5.symm.trans (congrArg BitVec.toNat hr1Eq)⟩

private theorem cword_off_eq {progBytes : List UInt8} (hv : ValidBVP1 progBytes)
    {cwOff : Val i64} {nw : Nat} (hfit : cwOff.toNat + nw ≤ u32At progBytes 4)
    (jBv : Val i64) (hjLt : jBv.toNat < nw) :
    ((32 : Val i64) + auxRd32 progBytes (0 + (8 : Val i64).toNat) * (8 : Val i64) +
      (cwOff + jBv) * (4 : Val i64)).toNat =
      4 * (cwordsOff (u32At progBytes 2) + (cwOff.toNat + jBv.toNat)) ∧
    4 * (cwordsOff (u32At progBytes 2) + (cwOff.toNat + jBv.toNat)) + 4 ≤ progBytes.length := by
  obtain ⟨_, htot, hnv, _, hnc⟩ := bvp_valid_bounds hv
  have hnvEq : (auxRd32 progBytes (0 + (8 : Val i64).toNat)).toNat = u32At progBytes 2 :=
    bvp_aux_hdr progBytes 2
  have h1 : (auxRd32 progBytes (0 + (8 : Val i64).toNat) * (8 : Val i64)).toNat =
      u32At progBytes 2 * 8 := by
    rw [BitVec.toNat_mul, hnvEq, show (8 : Val i64).toNat = 8 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : ((32 : Val i64) + auxRd32 progBytes (0 + (8 : Val i64).toNat) *
      (8 : Val i64)).toNat = 32 + u32At progBytes 2 * 8 := by
    rw [BitVec.toNat_add, show (32 : Val i64).toNat = 32 from rfl, h1]
    exact Nat.mod_eq_of_lt (by omega)
  have h3 : (cwOff + jBv).toNat = cwOff.toNat + jBv.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have h4 : ((cwOff + jBv) * (4 : Val i64)).toNat = (cwOff.toNat + jBv.toNat) * 4 := by
    rw [BitVec.toNat_mul, h3, show (4 : Val i64).toNat = 4 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  unfold cwordsOff
  refine ⟨?_, by omega⟩
  rw [BitVec.toNat_add, h2, h4, Nat.mod_eq_of_lt (by omega)]; omega

public theorem cpc_bvp_check_u32_const_wp (Γ : Env)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec) :
    ∀ xs m Q X, cpcBvpCheckU32ConstSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_u32_const_body xs m Q X := by
  rintro ⟨progPtr, nid, w, lowWord, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hlow32, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨h32, _, _, _, _⟩ := bvp_valid_bounds hp.valid
  unfold Func.wp cpc_bvp_check_u32_const_body
  jzr hret0, hwNeB; have hwPos : 0 < w.toNat := bv64_ne0_pos (jnz_ne hwNeB)
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun cwOff hcw => ?_⟩
  jzr hret0, hcwNeB; have hcwNe := jnz_ne hcwNeB
  rcases hcw with ⟨rfl, _⟩ | ⟨hnid, hop, hwEq, hcwEq⟩
  · exact absurd rfl hcwNe
  have hw32 : w.toNat < 2 ^ 32 := by rw [← hwEq]; exact u32At_lt progBytes _
  let nw := (w.toNat + 31) / 32
  have hcwFit := bvp_const_cwords_fit hp.valid hnid hop hwEq hcwEq.symm hwPos
  c0call hAux32; refine ⟨progPtr, progBytes, 0, R, by simp, hfit, by simp; omega, hm, ?_⟩
  have hnwBv : ((w + (31 : Val i64)) >>> (OfNat.ofNat 5 : Nat)).toNat = nw := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, show (31 : Val i64).toNat = 31 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  have hnwPos : 1 ≤ nw := by omega
  have hc0 := cword_off_eq hp.valid hcwFit (0 : Val i64) (by change 0 < nw; omega)
  have hmul0 : cwOff * (4 : Val i64) = (cwOff + (0 : Val i64)) * (4 : Val i64) := by simp
  c0s; refine wp_jnz_split' (fun hnw1B => ?_) (fun hnwNe1B => ?_)
  · have hnw1 : nw = 1 := by
      have := congrArg BitVec.toNat (jnz_eq_t hnw1B); rwa [hnwBv] at this
    c0call hAux32
    refine ⟨progPtr, progBytes, 0, R, by simp, hfit,
      by rw [Nat.zero_add, hmul0, hc0.1]; exact hc0.2, hm, ?_⟩
    jzr hret0, hgot0B; have hgot0Eq := jnz_eq hgot0B
    c0fg; refine hQ 1#64 (Or.inr rfl) fun _ => ⟨hnid, hwPos, fun assign => ?_⟩
    refine bvp_bitVec_of_cwords hp hnid hop hwEq hcwEq.symm hwPos (fun j hj => ?_) assign
    have hj0 : j = 0 := by omega
    subst hj0
    have heqN := top_mask_eq_of_and_eq (auxRd32_lt _ _) hlow32 hgot0Eq
    rw [Nat.zero_add, hmul0, hc0.1, show (0 : Val i64).toNat = 0 from rfl,
      Nat.add_zero, bvp_aux_hdr] at heqN
    dsimp only
    have h1nw : (0 + 1 = (w.toNat + 31) / 32) := hnw1.symm
    simp only [h1nw, true_and, Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt hlow32]
    by_cases hr : w.toNat % 32 = 0 <;> simp [hr] at heqN ⊢ <;> exact heqN
  · have hnwGt1 : 1 < nw := by
      have hne := jnz_ne hnwNe1B
      have : nw ≠ 1 := fun h => hne (BitVec.eq_of_toNat_eq (by rw [hnwBv]; exact h))
      omega
    c0call hAux32
    refine ⟨progPtr, progBytes, 0, R, by simp, hfit,
      by rw [Nat.zero_add, hmul0, hc0.1]; exact hc0.2, hm, ?_⟩
    jzr hret0, hw0EqB
    have hw0Eq : u32At progBytes (cwordsOff (u32At progBytes 2) + cwOff.toNat) =
        lowWord.toNat := by
      have hn := congrArg BitVec.toNat (jnz_eq hw0EqB)
      rwa [Nat.zero_add, hmul0, hc0.1, show (0 : Val i64).toNat = 0 from rfl,
        Nat.add_zero, bvp_aux_hdr] at hn
    c0s
    apply wp_loop_inv (ts := [i64])
      (fun (jBv, ()) ml => ml = m ∧ 1 ≤ jBv.toNat ∧ jBv.toNat ≤ nw - 1 ∧
        ∀ j, 1 ≤ j → j < jBv.toNat →
          u32At progBytes (cwordsOff (u32At progBytes 2) + (cwOff.toNat + j)) = 0)
      (fun (jBv, ()) _ => (nw - 1) - jBv.toNat)
    · intro Jl hJl; c0fg
      exact hJl (1, ()) m ⟨rfl, by decide, by change 1 ≤ nw - 1; omega,
        fun _ h1 h2 => by change _ < 1 at h2; omega⟩
    · rintro Jl ⟨jBv, ⟨⟩⟩ ml ⟨hml, hjGe1, hjLe, hjZero⟩ ih
      subst ml; c0s
      have hj1Nat : (jBv + (1 : Val i64)).toNat = jBv.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : Val i64).toNat = 1 from rfl]
        exact Nat.mod_eq_of_lt (by omega)
      refine wp_jnz_split' (fun hjLtB => ?_) (fun hjEndB => ?_)
      · have hjLt : jBv.toNat + 1 < nw := by
          have := jnz_lt_of_ult_t hjLtB; rwa [hj1Nat, hnwBv] at this
        have hcj := cword_off_eq hp.valid hcwFit jBv (by omega)
        c0call hAux32
        refine ⟨progPtr, progBytes, 0, R, by simp, hfit,
          by rw [Nat.zero_add, hcj.1]; exact hcj.2, hm, ?_⟩
        jzr hret0, hj0EqB
        have hj0Eq :
            u32At progBytes (cwordsOff (u32At progBytes 2) + (cwOff.toNat + jBv.toNat)) = 0 := by
          have hn := congrArg BitVec.toNat (jnz_eq hj0EqB)
          rwa [Nat.zero_add, hcj.1, bvp_aux_hdr] at hn
        c0fg; refine ih (jBv + (1 : Val i64), ()) m (by dsimp only; rw [hj1Nat]; omega)
          ⟨rfl, by rw [hj1Nat]; omega, by rw [hj1Nat]; omega, fun j h1 hj => ?_⟩
        rw [hj1Nat] at hj
        by_cases hlt : j < jBv.toNat
        · exact hjZero j h1 hlt
        · have : j = jBv.toNat := by omega
          subst this; exact hj0Eq
      · have hjEqLast : jBv.toNat = nw - 1 := by
          have := jnz_ge_of_ult_f hjEndB; rw [hj1Nat, hnwBv] at this; omega
        let lastBv := ((w + (31 : Val i64)) >>> (OfNat.ofNat 5 : Nat)) - (1 : Val i64)
        have hlastNat : lastBv.toNat = nw - 1 := by
          dsimp only [lastBv]
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            rw [hnwBv, show (1 : Val i64).toNat = 1 from rfl]; omega)), hnwBv,
            show (1 : Val i64).toNat = 1 from rfl]
        have hcl := cword_off_eq hp.valid hcwFit lastBv (by rw [hlastNat]; omega)
        c0call hAux32
        refine ⟨progPtr, progBytes, 0, R, by simp, hfit,
          by rw [Nat.zero_add, hcl.1]; exact hcl.2, hm, ?_⟩
        jzr hret0, htop0B; have htop0 := jnz_eq htop0B
        c0fg; refine hQ 1#64 (Or.inr rfl) fun _ => ⟨hnid, hwPos, fun assign => ?_⟩
        refine bvp_bitVec_of_cwords hp hnid hop hwEq hcwEq.symm hwPos (fun j hj => ?_) assign
        dsimp only
        by_cases hj0 : j = 0
        · subst hj0
          have h0nw : ¬ (0 + 1 = (w.toNat + 31) / 32) := by omega
          simp only [h0nw, false_and, ↓reduceIte, Nat.add_zero,
            Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hlow32, hw0Eq]
        · have hexp0 : (lowWord.toNat / 2 ^ (32 * j)) % 2 ^ 32 = 0 := by
            have : 2 ^ 32 ≤ 2 ^ (32 * j) := Nat.pow_le_pow_right (by omega) (by omega)
            rw [Nat.div_eq_of_lt (by omega)]
          rw [hexp0]
          by_cases hjLast : j + 1 = (w.toNat + 31) / 32
          · have hjEq : j = lastBv.toNat := by rw [hlastNat]; omega
            have hn := top_mask_eq_of_and_eq (auxRd32_lt _ _)
              (by decide : (0 : Val i64).toNat < 2 ^ 32) (htop0.trans BitVec.zero_and.symm)
            rw [Nat.zero_add, hcl.1, bvp_aux_hdr, ← hjEq,
              show (0 : Val i64).toNat = 0 from rfl] at hn
            simp only [hjLast, true_and]
            by_cases hr : w.toNat % 32 = 0 <;> simp [hr] at hn ⊢ <;> exact hn
          · simp only [hjLast, false_and, ↓reduceIte]
            exact hjZero j (by omega) (by omega)

public theorem cpc_bvp_check_const_special_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hC32 : Γ.Has "cpc_bvp_check_u32_const" cpcBvpCheckU32ConstSpec) :
    ∀ xs m Q X, cpcBvpCheckConstSpecialSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_const_special_body xs m Q X := by
  rintro ⟨progPtr, nid, w, isIm, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_bvp_check_const_special_body
  jzr hret0, hwNeB; have hwPos : 0 < w.toNat := bv64_ne0_pos (jnz_ne hwNeB)
  c0s; refine wp_jnz_split' (fun him0B => ?_) (fun himNeB => ?_)
  · have him0 : isIm = 0#64 := jnz_eq_t him0B
    c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun z hz => ?_⟩
    jzr hret0, hzNeB; have hzNe := jnz_ne hzNeB
    rcases hz with ⟨rfl, _⟩ | ⟨hnid, hop, hwEq, hzEq⟩
    · exact absurd rfl hzNe
    c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, by decide, hm,
      fun rc hrc hok => ?_⟩
    c0fg; refine hQ rc hrc fun h1 => ⟨hnid, hwPos, fun assign => ?_⟩
    simp only [him0, ↓reduceIte]
    have hnot := (bvpEvalBv_un hp hnid hop hwEq hzEq.symm rfl ((hok h1).2.2 assign)).1 rfl
    change BvpEvalBv nodes assign nid.toNat w.toNat (~~~0#w.toNat) at hnot
    rwa [bv_allOnes_eq_not_zero] at hnot
  · have himNe : isIm ≠ 0#64 := jnz_ne himNeB
    c0s; refine wp_jnz_split' (fun hw1B => ?_) (fun hwNe1B => ?_)
    · have hw1 : w = 1#64 := jnz_eq_t hw1B
      c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, by decide, hm,
        fun rc hrc hok => ?_⟩
      c0fg; refine hQ rc hrc fun h1 => ⟨(hok h1).1, hwPos, fun assign => ?_⟩
      subst hw1; simp only [himNe, ↓reduceIte]
      simpa [show BitVec.intMin 1 = 1#1 from rfl] using (hok h1).2.2 assign
    · have hwGt1 : 1 < w.toNat := by
        have hne := jnz_ne hwNe1B
        have : w.toNat ≠ 1 := fun h => hne (BitVec.eq_of_toNat_eq h)
        omega
      c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun hi hhi => ?_⟩
      jzr hret0, hhiNeB; have hhiNe := jnz_ne hhiNeB
      rcases hhi with ⟨rfl, _⟩ | ⟨hnid, hop, hwEq, hhiEq⟩
      · exact absurd rfl hhiNe
      c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun lo hlo => ?_⟩
      jzr hret0, hloNeB; have hloNe := jnz_ne hloNeB
      rcases hlo with ⟨rfl, _⟩ | ⟨_, _, _, hloEq⟩
      · exact absurd rfl hloNe
      c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, by decide, hm,
        fun rc1 hrc1 hok1 => ?_⟩
      jzr hret0, hrc1B; have hrc1_1 : rc1 = 1#64 := hrc1.resolve_left (jnz_ne hrc1B)
      c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, by decide, hm,
        fun rc2 hrc2 hok2 => ?_⟩
      c0fg; refine hQ rc2 hrc2 fun h2 => ⟨hnid, hwPos, fun assign => ?_⟩
      simp only [himNe, ↓reduceIte]
      have hwSub : (w - (1 : Val i64)).toNat = w.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [show (1 : Val i64).toNat = 1 from rfl]; omega)),
          show (1 : Val i64).toNat = 1 from rfl]
      have hlo0 : BvpEvalBv nodes assign lo.toNat (w.toNat - 1) 0#(w.toNat - 1) := by
        have h0 := (hok2 h2).2.2 assign; rw [hwSub] at h0; exact h0
      have hsplit : w.toNat = 1 + (w.toNat - 1) := by omega
      have happ := bvpEvalBv_append hp hnid hop hwEq hhiEq.symm hloEq.symm
        hsplit ((hok1 hrc1_1).2.2 assign) hlo0
      change BvpEvalBv nodes assign nid.toNat w.toNat
        (hsplit.symm ▸ (1#1 ++ 0#(w.toNat - 1))) at happ
      rwa [bv_intMin_eq_append hwGt1] at happ

public theorem cpc_art_limb_word32_wp (Γ : Env)
    (hRd64 : Γ.Has "cpc_rd_u64" cpcRdU64Spec) :
    ∀ xs m Q X, cpcArtLimbWord32Spec xs m Q X →
      Func.wp Γ cpc_art_limb_word32_body xs m Q X := by
  rintro ⟨litBase, nLimbs, j, ⟨⟩⟩ m Q X
    ⟨base, bs, byteOff, limbs, R, hlb, hlen, hfit, hbnd, hget, hm, hQ⟩
  unfold Func.wp cpc_art_limb_word32_body
  have hlidx : (j >>> (OfNat.ofNat 1 : Nat)).toNat = j.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  c0s; refine wp_jnz_split'
    (fun hgeB => by
      c0fg; apply hQ; rw [limbsToNat_word32]
      have hge := jnz_ge_of_ule_t hgeB; rw [hlidx, ← hlen] at hge
      have : ¬ (j.toNat / 2 < limbs.length) := by omega
      simp [this])
    (fun hltB => ?_)
  have hlt : j.toNat / 2 < limbs.length := by
    have := jnz_lt_of_ule_f hltB; rwa [hlidx, ← hlen] at this
  c0call hRd64; refine ⟨base, bs, byteOff, R, hlb, hfit, by rw [hlidx]; omega, hm, ?_⟩
  c0fg; apply hQ
  rw [limbsToNat_word32]; simp only [hlt, ↓reduceIte]
  have hlimbEq : (u64AtByteOff bs byteOff (j >>> (OfNat.ofNat 1 : Nat)).toNat).toNat =
      (limbs.getD (j.toNat / 2) 0).toNat := by
    rw [hlidx, hget _ hlt]; rfl
  have hpar : (j &&& (1 : Val i64)).toNat = j.toNat % 2 := by
    rw [BitVec.toNat_and, show (1 : Val i64).toNat = 1 from rfl]
    exact Nat.and_two_pow_sub_one_eq_mod j.toNat 1
  have hsh : (((j &&& (1 : Val i64)) <<< (OfNat.ofNat 5 : Nat)).toNat % 64) =
      (j.toNat % 2) * 32 := by
    rw [BitVec.toNat_shiftLeft, hpar, Nat.shiftLeft_eq]
    change (j.toNat % 2 * 32 % 2 ^ 64) % 64 = (j.toNat % 2) * 32
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_and, show (0xFFFFFFFF : Val i64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, hsh, Nat.shiftRight_eq_div_pow,
    hlimbEq]
  by_cases hev : j.toNat % 2 = 0
  · simp [hev]
  · have h1 : j.toNat % 2 = 1 := by omega
    simp only [h1, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by have := (limbs.getD (j.toNat / 2) 0).toNat_lt; omega)

public theorem cpc_bvp_check_limbs_const_wp (Γ : Env)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hW32 : Γ.Has "cpc_art_limb_word32" cpcArtLimbWord32Spec) :
    ∀ xs m Q X, cpcBvpCheckLimbsConstSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_limbs_const_body xs m Q X := by
  rintro ⟨litBase, nLimbs, progPtr, nid, w, ⟨⟩⟩ m Q X
    ⟨base, bs, byteOff, limbs, progBytes, vars, cwords, nodes, prog,
     hlb, hlen, hbsFit, hbnd, hget, ⟨R₁, hm₁⟩, hp, h60, hpFit, ⟨R₂, hm₂⟩, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨h32, _, _, _, _⟩ := bvp_valid_bounds hp.valid
  unfold Func.wp cpc_bvp_check_limbs_const_body
  jzr hret0, hwNeB; have hwPos : 0 < w.toNat := bv64_ne0_pos (jnz_ne hwNeB)
  c0call hGet; refine ⟨progBytes, R₂, hp.valid, h60, hpFit, by decide, hm₂, fun cwOff hcw => ?_⟩
  jzr hret0, hcwNeB; have hcwNe := jnz_ne hcwNeB
  rcases hcw with ⟨rfl, _⟩ | ⟨hnid, hop, hwEq, hcwEq⟩
  · exact absurd rfl hcwNe
  have hw32 : w.toNat < 2 ^ 32 := by rw [← hwEq]; exact u32At_lt progBytes _
  let nw := (w.toNat + 31) / 32
  let target := limbsToNat limbs
  have hcwFit := bvp_const_cwords_fit hp.valid hnid hop hwEq hcwEq.symm hwPos
  c0call hAux32; refine ⟨progPtr, progBytes, 0, R₂, by simp, hpFit, by simp; omega, hm₂, ?_⟩
  have hnwBv : ((w + (31 : Val i64)) >>> (OfNat.ofNat 5 : Nat)).toNat = nw := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, show (31 : Val i64).toNat = 31 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  have hnwPos : 1 ≤ nw := by omega
  c0s
  apply wp_loop_inv (ts := [i64])
    (fun (jBv, ()) ml => ml = m ∧ jBv.toNat ≤ nw - 1 ∧
      ∀ j < jBv.toNat,
        u32At progBytes (cwordsOff (u32At progBytes 2) + (cwOff.toNat + j)) =
          (target / 2 ^ (32 * j)) % 2 ^ 32)
    (fun (jBv, ()) _ => (nw - 1) - jBv.toNat)
  · intro Jl hJl; c0fg
    exact hJl (0, ()) m ⟨rfl, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  · rintro Jl ⟨jBv, ⟨⟩⟩ ml ⟨hml, hjLe, hjOk⟩ ih
    subst ml; c0s
    have hj1Nat : (jBv + (1 : Val i64)).toNat = jBv.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : Val i64).toNat = 1 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    refine wp_jnz_split' (fun hjLtB => ?_) (fun hjEndB => ?_)
    · have hjLt : jBv.toNat + 1 < nw := by
        have := jnz_lt_of_ult_t hjLtB; rwa [hj1Nat, hnwBv] at this
      c0call hW32
      refine ⟨base, bs, byteOff, limbs, R₁, hlb, hlen, hbsFit, hbnd, hget, hm₁,
        fun expBv hexp => ?_⟩
      have hcj := cword_off_eq hp.valid hcwFit jBv (by omega)
      c0call hAux32
      refine ⟨progPtr, progBytes, 0, R₂, by simp, hpFit,
        by rw [Nat.zero_add, hcj.1]; exact hcj.2, hm₂, ?_⟩
      jzr hret0, hgeEqB
      have hgeEq : u32At progBytes (cwordsOff (u32At progBytes 2) + (cwOff.toNat + jBv.toNat)) =
          (target / 2 ^ (32 * jBv.toNat)) % 2 ^ 32 := by
        have hn := congrArg BitVec.toNat (jnz_eq hgeEqB)
        rwa [Nat.zero_add, hcj.1, bvp_aux_hdr, hexp] at hn
      c0fg; refine ih (jBv + (1 : Val i64), ()) m (by dsimp only; rw [hj1Nat]; omega)
        ⟨rfl, by rw [hj1Nat]; omega, fun j hj => ?_⟩
      rw [hj1Nat] at hj
      by_cases hlt : j < jBv.toNat
      · exact hjOk j hlt
      · have : j = jBv.toNat := by omega
        subst this; exact hgeEq
    · have hjEqLast : jBv.toNat = nw - 1 := by
        have := jnz_ge_of_ult_f hjEndB; rw [hj1Nat, hnwBv] at this; omega
      let lastBv := ((w + (31 : Val i64)) >>> (OfNat.ofNat 5 : Nat)) - (1 : Val i64)
      have hlastNat : lastBv.toNat = nw - 1 := by
        dsimp only [lastBv]
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [hnwBv, show (1 : Val i64).toNat = 1 from rfl]; omega)), hnwBv,
          show (1 : Val i64).toNat = 1 from rfl]
      c0call hW32
      refine ⟨base, bs, byteOff, limbs, R₁, hlb, hlen, hbsFit, hbnd, hget, hm₁,
        fun expTop hexpTop => ?_⟩
      have hcl := cword_off_eq hp.valid hcwFit lastBv (by rw [hlastNat]; omega)
      c0call hAux32
      refine ⟨progPtr, progBytes, 0, R₂, by simp, hpFit,
        by rw [Nat.zero_add, hcl.1]; exact hcl.2, hm₂, ?_⟩
      jzr hret0, htopEqB; have htopEq := jnz_eq htopEqB
      c0fg; refine hQ 1#64 (Or.inr rfl) fun _ => ⟨hwPos, fun assign => ?_⟩
      refine bvp_bitVec_of_cwords hp hnid hop hwEq hcwEq.symm hwPos (fun j hj => ?_) assign
      dsimp only
      by_cases hjLast : j + 1 = (w.toNat + 31) / 32
      · have hjEq : j = lastBv.toNat := by rw [hlastNat]; omega
        have hn := top_mask_eq_of_and_eq (auxRd32_lt _ _)
          (by rw [hexpTop]; exact Nat.mod_lt _ (by decide)) htopEq
        rw [Nat.zero_add, hcl.1, bvp_aux_hdr, hexpTop, ← hjEq] at hn
        simp only [hjLast, true_and]
        by_cases hr : w.toNat % 32 = 0 <;> simp [hr] at hn ⊢ <;> exact hn
      · simp only [hjLast, false_and, ↓reduceIte]
        exact hjOk j (by omega)

public theorem cpc_bvp_check_neg_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hMU : Γ.Has "cpc_bvp_match_un" cpcBvpMatchUnSpec)
    (hC32 : Γ.Has "cpc_bvp_check_u32_const" cpcBvpCheckU32ConstSpec) :
    ∀ xs m Q X, cpcBvpCheckNegSpec xs m Q X → Func.wp Γ cpc_bvp_check_neg_body xs m Q X := by
  rintro ⟨progPtr, nid, w, x, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_bvp_check_neg_body
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun nx hnx => ?_⟩
  jzr hret0, hnxNeB; have hnxNe := jnz_ne hnxNeB
  rcases hnx with ⟨rfl, _⟩ | ⟨hnid, hop, hwEq, hnxEq⟩
  · exact absurd rfl hnxNe
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun one hone => ?_⟩
  jzr hret0, honeNeB; have honeNe := jnz_ne honeNeB
  rcases hone with ⟨rfl, _⟩ | ⟨_, _, _, honeEq⟩
  · exact absurd rfl honeNe
  c0call hMU; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun rc1 hrc1 hok1 => ?_⟩
  jzr hret0, hrc1B; have hrc1_1 : rc1 = 1#64 := hrc1.resolve_left (jnz_ne hrc1B)
  obtain ⟨hnxLt, hnxOp, hnxW, hnxA⟩ := hok1 hrc1_1
  c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, by decide, hm,
    fun rc2 hrc2 hok2 => ?_⟩
  c0fg; refine hQ rc2 hrc2 fun h2 => ⟨hnid, (hok2 h2).2.1, fun assign vx hvx => ?_⟩
  have hnot := (bvpEvalBv_un hp hnxLt hnxOp hnxW hnxA rfl hvx).1 rfl
  have hadd :=
    (bvpEvalBv_bin hp hnid hop hwEq hnxEq.symm honeEq.symm hnot ((hok2 h2).2.2 assign)).2.2.2.1 rfl
  change BvpEvalBv nodes assign nid.toNat w.toNat (~~~vx + 1#w.toNat) at hadd
  rwa [bv_neg_eq_not_add_one] at hadd

public theorem cpc_bvp_check_ext_wp (Γ : Env)
    (hMR : Γ.Has "cpc_bvp_match_r" cpcBvpMatchRSpec)
    (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hC32 : Γ.Has "cpc_bvp_check_u32_const" cpcBvpCheckU32ConstSpec) :
    ∀ xs m Q X, cpcBvpCheckExtSpec xs m Q X → Func.wp Γ cpc_bvp_check_ext_body xs m Q X := by
  rintro ⟨progPtr, nid, xw, x, kAndSgn, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hxwPos, hsum60, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let kBv := kAndSgn >>> (OfNat.ofNat 1 : Nat)
  let sgnBv := kAndSgn &&& (1 : Val i64)
  unfold Func.wp cpc_bvp_check_ext_body
  c0s; refine wp_jnz_split' (fun hk0B => ?_) (fun hkNe0B => ?_)
  · have hk0 : kBv.toNat = 0 := congrArg BitVec.toNat (jnz_eq_t hk0B)
    jzr hret0, hnxEqB; have hnxEq := jnz_eq hnxEqB
    c0fg; refine hQ 1#64 (Or.inr rfl) fun _ assign vx hvx => ?_
    subst hnxEq; change BvpEvalBv nodes assign nid.toNat (xw.toNat + kBv.toNat) _
    have hze : BitVec.zeroExtend xw.toNat vx = vx := BitVec.setWidth_eq vx
    have hse : BitVec.signExtend xw.toNat vx = vx := BitVec.signExtend_eq vx
    cases ((kAndSgn &&& 1#64) != 0#64) <;>
      (revert hvx; generalize kBv.toNat = kN at hk0; subst hk0
       intro hvx; simpa [Nat.add_zero, hze, hse] using hvx)
  · have hkPos : 0 < kBv.toNat := bv64_ne0_pos (jnz_ne hkNe0B)
    have hkDef : kBv.toNat = (kAndSgn >>> 1).toNat := rfl
    jzr_ hret0
    have haddW : (xw + kBv).toNat = xw.toNat + kBv.toNat := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    c0call hMR; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun hi hhi => ?_⟩
    jzr hret0, hhiNeB; have hhiNe := jnz_ne hhiNeB
    rcases hhi with rfl | ⟨hnid, hop, hwEq, hxbEq, hhiEq⟩
    · exact absurd rfl hhiNe
    rw [haddW] at hwEq
    c0s; refine wp_jnz_split' (fun hsgn0B => ?_) (fun hsgn1B => ?_)
    · have hsgn0 : sgnBv = 0#64 := jnz_eq_t hsgn0B
      c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, by decide, hm,
        fun rc hrc hok => ?_⟩
      c0fg; refine hQ rc hrc fun h1 assign vx hvx => ?_
      have hsF : ((kAndSgn &&& 1#64) != 0#64) = false := by
        change (sgnBv != 0#64) = false; simp [hsgn0]
      simp only [hsF, Bool.false_eq_true, ↓reduceIte]
      have happ := bvpEvalBv_append hp hnid hop hwEq hhiEq.symm hxbEq
        (Nat.add_comm xw.toNat kBv.toNat) ((hok h1).2.2 assign) hvx
      change BvpEvalBv nodes assign nid.toNat (xw.toNat + kBv.toNat)
        ((Nat.add_comm kBv.toNat xw.toNat) ▸ (0#kBv.toNat ++ vx)) at happ
      rwa [bv_zeroExtend_eq_append] at happ
    · have hsgnNe0 : sgnBv ≠ 0#64 := jnz_ne hsgn1B
      have hsT : ((kAndSgn &&& 1#64) != 0#64) = true := bne_iff_ne.mpr hsgnNe0
      have finishSe (hhiEv : ∀ assign (vx : BitVec xw.toNat),
          BvpEvalBv nodes assign x.toNat xw.toNat vx →
          BvpEvalBv nodes assign hi.toNat kBv.toNat
            ((Nat.one_mul kBv.toNat).symm ▸
              BitVec.replicate kBv.toNat (BitVec.extractLsb' (xw.toNat - 1) 1 vx)))
          (assign : BVExpr.Assignment) (vx : BitVec xw.toNat)
          (hvx : BvpEvalBv nodes assign x.toNat xw.toNat vx) :
          BvpEvalBv nodes assign nid.toNat (xw.toNat + kBv.toNat)
            (if (kAndSgn &&& 1#64) != 0#64 then BitVec.signExtend (xw.toNat + kBv.toNat) vx
             else BitVec.zeroExtend (xw.toNat + kBv.toNat) vx) := by
        simp only [hsT, ↓reduceIte]
        have happ := bvpEvalBv_append hp hnid hop hwEq hhiEq.symm hxbEq
          (Nat.add_comm xw.toNat kBv.toNat) (hhiEv assign vx hvx) hvx
        rwa [bv_signExtend_eq_append hxwPos hkPos vx] at happ
      have msb1_eq (vx : BitVec 1) :
          (Nat.one_mul 1).symm ▸ BitVec.replicate 1 (BitVec.extractLsb' 0 1 vx) = vx := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have : i = 0 := by omega
        subst this; simp
      c0s; refine wp_jnz_split' (fun hk1B => ?_) (fun _ => ?_)
      · have hk1N : kBv.toNat = 1 := congrArg BitVec.toNat (jnz_eq_t hk1B)
        c0s; refine wp_jnz_split' (fun hxw1B => ?_) (fun _ => ?_)
        · have hxw1 := jnz_eq_t hxw1B
          jzr hret0, hhxEqB; have hhxEq := jnz_eq hhxEqB
          c0fg; refine hQ 1#64 (Or.inr rfl) fun _ => finishSe fun assign vx hvx => ?_
          subst hhxEq; revert vx hvx
          rw [hk1N, show xw.toNat = 1 from congrArg BitVec.toNat hxw1]; intro vx hvx
          rw [Nat.sub_self, msb1_eq]; exact hvx
        · have hxwSub : (xw - (1 : Val i64)).toNat = xw.toNat - 1 := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
              rw [show (1 : Val i64).toNat = 1 from rfl]; omega)),
              show (1 : Val i64).toNat = 1 from rfl]
          c0call hMB; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun rc hrc hok => ?_⟩
          c0fg; refine hQ rc hrc fun h1 => finishSe fun assign vx hvx => ?_
          obtain ⟨hhiLt, hhiOp, hhiW, hhiLo, hhiA⟩ := hok h1
          rw [hxwSub] at hhiLo
          have hex := bvpEvalBv_extract hp hhiLt hhiOp hhiW hhiLo hhiA hvx
          revert hex; rw [hk1N]; intro hex
          have hrep : ((Nat.one_mul 1).symm ▸ BitVec.replicate 1
              (BitVec.extractLsb' (xw.toNat - 1) 1 vx)) =
              BitVec.extractLsb' (xw.toNat - 1) 1 vx := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi; have : i = 0 := by omega
            subst this; simp
          rwa [hrep]
      · c0call hMR; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun sb hsb => ?_⟩
        jzr hret0, hsbNeB; have hsbNe := jnz_ne hsbNeB
        rcases hsb with rfl | ⟨hhiLt, hhiOp, hhiW, hhiK, hsbEq⟩
        · exact absurd rfl hsbNe
        c0s; refine wp_jnz_split' (fun hxw1B => ?_) (fun _ => ?_)
        · have hxw1 := jnz_eq_t hxw1B
          jzr hret0, hsxEqB; have hsxEq := jnz_eq hsxEqB
          c0fg; refine hQ 1#64 (Or.inr rfl) fun _ => finishSe fun assign vx hvx => ?_
          have hsbEv : BvpEvalBv nodes assign sb.toNat 1
              (BitVec.extractLsb' (xw.toNat - 1) 1 vx) := by
            rw [hsxEq]; revert vx hvx
            rw [show xw.toNat = 1 from congrArg BitVec.toNat hxw1]; intro vx hvx
            have heq1 : BitVec.extractLsb' 0 1 vx = vx := by
              apply BitVec.eq_of_getLsbD_eq; intro i hi; have : i = 0 := by omega
              subst this; simp
            rwa [Nat.sub_self, heq1]
          exact bvpEvalBv_replicate hp hhiLt hhiOp hhiW hsbEq.symm hhiK
            (Nat.one_mul kBv.toNat).symm hsbEv
        · have hxwSub : (xw - (1 : Val i64)).toNat = xw.toNat - 1 := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
              rw [show (1 : Val i64).toNat = 1 from rfl]; omega)),
              show (1 : Val i64).toNat = 1 from rfl]
          c0call hMB; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun rc hrc hok => ?_⟩
          c0fg; refine hQ rc hrc fun h1 => finishSe fun assign vx hvx => ?_
          obtain ⟨hsbLt, hsbOp, hsbW, hsbLo, hsbA⟩ := hok h1
          rw [hxwSub] at hsbLo
          have hex := bvpEvalBv_extract hp hsbLt hsbOp hsbW hsbLo hsbA hvx
          exact bvpEvalBv_replicate hp hhiLt hhiOp hhiW hsbEq.symm hhiK
            (Nat.one_mul kBv.toNat).symm hex

public theorem cpc_bvp_check_is_zero_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec)
    (hNeg : Γ.Has "cpc_bvp_check_neg" cpcBvpCheckNegSpec) :
    ∀ xs m Q X, cpcBvpCheckIsZeroSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_is_zero_body xs m Q X := by
  rintro ⟨progPtr, nid, w, x, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_bvp_check_is_zero_body
  jzr hret0, hwNeB; have hwPos : 0 < w.toNat := bv64_ne0_pos (jnz_ne hwNeB)
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun nz hnz => ?_⟩
  jzr hret0, hnzNeB; have hnzNe := jnz_ne hnzNeB
  rcases hnz with ⟨rfl, _⟩ | ⟨hnid, hop, hw1Eq, hnzEq⟩
  · exact absurd rfl hnzNe
  have ofBool_eq {n : Nat} (v : BitVec n) :
      BitVec.ofBool (v == 0#n) = (if v == 0#n then 1#1 else 0#1) := by cases (v == 0#n) <;> rfl
  c0s; refine wp_jnz_split' (fun hw1B => ?_) (fun _ => ?_)
  · have hw1 : w = 1#64 := jnz_eq_t hw1B
    c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun nx1 hnx1 => ?_⟩
    jzr hret0, hnx1NeB; have hnx1Ne := jnz_ne hnx1NeB
    rcases hnx1 with rfl | ⟨hnzLt, hnzOp, hnzW, hnzA, hnx1Eq⟩
    · exact absurd rfl hnx1Ne
    c0call hNeg; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
      fun rc hrc hok => ?_⟩
    c0fg; refine hQ rc hrc fun h1 => ⟨hnid, hwPos, fun assign vx hvx => ?_⟩
    have hw1N : w.toNat = 1 := congrArg BitVec.toNat hw1
    revert vx hvx; rw [hw1N]; intro vx hvx
    have hor :=
      (bvpEvalBv_bin hp hnzLt hnzOp hnzW hnzA hnx1Eq.symm hvx ((hok h1).2.2 assign vx hvx)).2.1 rfl
    have hnot := (bvpEvalBv_un hp hnid hop hw1Eq hnzEq.symm rfl hor).1 rfl
    change BvpEvalBv nodes assign nid.toNat 1 (~~~(vx ||| -vx)) at hnot
    have hext1 : ~~~(vx ||| -vx) = ~~~(BitVec.extractLsb' (1 - 1) 1 (vx ||| -vx)) := by
      congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi; have : i = 0 := by omega
      subst this; simp
    rw [hext1, bv_is_zero_bv1 (by decide) vx, ofBool_eq] at hnot; exact hnot
  · have hwSub : (w - (1 : Val i64)).toNat = w.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [show (1 : Val i64).toNat = 1 from rfl]; omega)),
        show (1 : Val i64).toNat = 1 from rfl]
    c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun od hod => ?_⟩
    jzr hret0, hodNeB; have hodNe := jnz_ne hodNeB
    rcases hod with rfl | ⟨hnzLt, hnzOp, hnzW, hnzLo, hodEq⟩
    · exact absurd rfl hodNe
    rw [hwSub] at hnzLo
    c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun nx hnx => ?_⟩
    jzr hret0, hnxNeB; have hnxNe := jnz_ne hnxNeB
    rcases hnx with rfl | ⟨hodLt, hodOp, hodW, hodA, hnxEq⟩
    · exact absurd rfl hnxNe
    c0call hNeg; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
      fun rc hrc hok => ?_⟩
    c0fg; refine hQ rc hrc fun h1 => ⟨hnid, hwPos, fun assign vx hvx => ?_⟩
    have hor :=
      (bvpEvalBv_bin hp hodLt hodOp hodW hodA hnxEq.symm hvx ((hok h1).2.2 assign vx hvx)).2.1 rfl
    have hex := bvpEvalBv_extract hp hnzLt hnzOp hnzW hnzLo hodEq.symm hor
    have hnot := (bvpEvalBv_un hp hnid hop hw1Eq hnzEq.symm rfl hex).1 rfl
    change BvpEvalBv nodes assign nid.toNat 1
      (~~~BitVec.extractLsb' (w.toNat - 1) 1 (vx ||| -vx)) at hnot
    rwa [bv_is_zero_bv1 hwPos vx, ofBool_eq] at hnot

/-! ## 3. `ArtDagProgCtx` & `RawDagCtx` Call/Load Wrappers (`<= std3`) -/

public theorem cpcWorkAt_eq (workPtr : BitVec 64) (wl : WorkLayout) (remScr : Nat)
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

public theorem u16_eq_of_bv32 {u want : UInt16} {raw : BitVec 32}
    (hop : raw = BitVec.ofNat 32 u.toNat) {v : BitVec 32}
    (hv : raw = v) (hw : v.toNat = want.toNat) : u = want := by
  have hu : u.toNat < 2 ^ 32 := Nat.lt_trans u.toNat_lt (by decide)
  have hn := congrArg BitVec.toNat (hop.symm.trans hv)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu, hw] at hn
  exact UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)

private theorem u16_ne_of_bv32 {u want : UInt16} {raw : BitVec 32}
    (hop : raw = BitVec.ofNat 32 u.toNat) {v : BitVec 32}
    (hv : raw ≠ v) (hw : v = BitVec.ofNat 32 want.toNat) : u ≠ want := by
  rintro rfl; exact hv (hop.trans hw.symm)

public theorem arity_eq_of_bv32 {ar want : ArityCode} {raw : BitVec 32}
    (har : raw = BitVec.ofNat 32 ar.toUInt16.toNat) {v : BitVec 32}
    (hv : raw = v) (hw : v.toNat = want.toUInt16.toNat) : ar = want := by
  have h1 := u16_eq_of_bv32 har hv hw
  cases ar <;> cases want <;> first | rfl | cases h1

private theorem arity_ne_of_bv32 {ar want : ArityCode} {raw : BitVec 32}
    (har : raw = BitVec.ofNat 32 ar.toUInt16.toNat) {v : BitVec 32}
    (hv : raw ≠ v) (hw : v = BitVec.ofNat 32 want.toUInt16.toNat) : ar ≠ want := by
  rintro rfl; exact hv (har.trans hw.symm)

public theorem spack_low32_eq (sp : Val i64) :
    (sp &&& (0xFFFFFFFF : Val i64)).toNat = (BitVec.setWidth 32 sp).toNat := by
  rw [BitVec.toNat_and, show (0xFFFFFFFF : Val i64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth]

public theorem spack_of_bv {d : DagView} {nid w : Nat} {sp : Val i64}
    (hs : d.nodeSortExt nid = .bv w) (hsp : SortPackMatches (d.nodeSortExt nid) sp) :
    0 < w ∧ w < 2 ^ 28 ∧
    (sp >>> (OfNat.ofNat 32 : Nat)) = (3 : Val i64) ∧
    (sp &&& (0xFFFFFFFF : Val i64)).toNat = w := by
  have hbnd := dag_nodeSortExt_bv_bounds d hs
  rw [hs] at hsp
  have h1 : sp = ((3#64 <<< 32) ||| BitVec.ofNat 64 w) :=
    (hsp.2.2.2.1 w (by omega)).mpr ⟨hbnd.1, hbnd.2, rfl⟩
  have htag : (sp >>> (OfNat.ofNat 32 : Nat)) = (3 : Val i64) := by
    change (sp >>> 32) = 3#64
    rw [h1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases hlt : i < 32
    · have h64 : 32 + i < 64 := by omega
      have hwF : w.testBit (32 + i) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : w < 2 ^ 32)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h64, show ¬ (32 + i < 32) by omega, hwF]; exact fun _ => hi
    · have hge : ¬ (32 + i < 64) := by omega
      have h3F : (3 : Nat).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 32)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hge, h3F]
  obtain ⟨w', _, _, heq, hlo⟩ := hsp.2.2.2.2.1.mp htag
  injection heq with hweq; subst hweq
  exact ⟨hbnd.1, hbnd.2, htag, (spack_low32_eq sp).trans hlo⟩

public theorem spack_bv_tag_inv {s : SmtSort} {sp : Val i64}
    (hsp : SortPackMatches s sp) (htag : (sp >>> (OfNat.ofNat 32 : Nat)) = (3 : Val i64)) :
    ∃ w, 0 < w ∧ w < 2 ^ 28 ∧ s = .bv w ∧ (sp &&& (0xFFFFFFFF : Val i64)).toNat = w := by
  obtain ⟨w, h1, h2, hs, hlo⟩ := hsp.2.2.2.2.1.mp htag
  exact ⟨w, h1, h2, hs, (spack_low32_eq sp).trans hlo⟩

public theorem artDag_setup {wfMode : WfMode}
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {d : DagView} {rom : List UInt8}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert d.prob rom d.cert allSorts allSyms allNodes)
    (hstEq : ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
      d.prob d.cert ws.state.cur_depth)
    (hmFull : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout d.prob.header.nNodes.toNat d.cert.header)
        (workLen.toNat - (computeWorkLayout d.prob.header.nNodes.toNat d.cert.header).scratchOff)
        ws ⋆ F) m) :
    RawDagFramed true in0Ptr in0 certPtr cert ∧
    rawNodeBound true in0 cert = d.nNodes ∧
    d.nNodes < noneId.toNat ∧
    ws.state.in0_ptr = in0Ptr ∧
    ws.state.cert_ptr = certPtr ∧
    ws.state.total_nodes = BitVec.ofNat 32 d.nNodes ∧
    (∃ Rst, (bytes workPtr ws.state.toBytes ⋆ Rst) m) ∧
    (∃ Rdag, (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rdag) m) ∧
    (∀ nid < d.nNodes,
      (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧
      SortPackMatches (d.nodeSortExt nid) (rawNodeSpack in0 cert nid)) := by
  have hinv := rawDagCtx_inv hctx
  rcases hinv with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _, _,
    _, _, _, _, haNodesSz, _, hnodePack⟩
  have hdag : RawDagFramed true in0Ptr in0 certPtr cert := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  have hnb : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; dsimp only [DagView.nNodes]
    simp only [↓reduceIte, ← hpHdr, ← hcHdr, hnP, hnC]
  have htotLt : d.nNodes < noneId.toNat := by
    dsimp only [DagView.nNodes]; rw [hnP, hnC, hpHdr, hcHdr]; exact hdagC.2.2.2.2
  have hmUnp := hmFull; rw [cpcWorkAt_eq] at hmUnp
  let wl := computeWorkLayout d.prob.header.nNodes.toNat d.cert.header
  have hmSt : (bytes workPtr ws.state.toBytes ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
       region (workPtr + BitVec.ofNat 64 wl.scratchOff) (workLen.toNat - wl.scratchOff) ⋆ F)) m :=
    (by fperm hmUnp)
  have hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m :=
    (by fperm hmFull)
  refine ⟨hdag, hnb, htotLt, by rw [hstEq]; rfl, by rw [hstEq]; rfl, ?_,
    ⟨_, hmSt⟩, ⟨_, hmDag⟩,
    fun nid hnid => ?_⟩
  · rw [hstEq]; dsimp only [mkExpectedCpcState, DagView.nNodes]; rw [hnP, hnC]
  · have hltA : nid < allNodes.size := by rw [haNodesSz]; exact hnid
    exact ⟨(hnodePack nid hltA).1, (hnodePack nid hltA).2.2⟩

private theorem rawNodeNatLitCode_lt_big {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid : Nat} (hnid : nid < (⟨p, c⟩ : DagView).nNodes) :
    let d : DagView := ⟨p, c⟩
    let nr := rawNodeRec in0 cert nid
    let nCert := decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid)
    let (_, _, _, _, nLit) := rawLocalPoolLit nCert in0 cert
    ((nr.op_ar >>> 16) = 4#32 → (nr.op_ar &&& 0xFFFF#32) = 0x0004#32 →
      nr.a1 = 1#32 → nr.a0.toNat + 1 ≤ nLit) ∧
    ((rawNodeNatLitCode in0 cert nid).toNat < 0xFFFFFFFFFFFFFFFE →
      d.natLitAt? nid = some (rawNodeNatLitCode in0 cert nid).toNat) := by
  dsimp only
  have hinv := rawDagCtx_inv hctx
  rcases hinv with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, hliP, _, _, _, hnC, _, hliC, _,
    _, hqfS, _, _, _, _, _⟩
  obtain ⟨wnr, hwnr⟩ : ∃ wnr, (⟨p, c⟩ : DagView).nodeRec? nid = some wnr := by
    unfold DagView.nodeRec?
    by_cases h1 : nid < p.nodes.size
    · exact ⟨p.nodes[nid], by simp [h1]⟩
    · have h2 : nid - p.nodes.size < c.nodesX.size := by
        dsimp only [DagView.nNodes] at hnid; omega
      exact ⟨c.nodesX[nid - p.nodes.size], by simp [h1, h2]⟩
  have hnb := nodeRec_bounds_of_rawDagCtx hctx hnid hwnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, _, hlitB, _, _⟩
  have hnnEq : (probHdrAt in0).toWire.nNodes.toNat = p.nodes.size := by rw [hnP, hpHdr]
  have hnLitEq : (rawLocalPoolLit (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
      in0 cert).2.2.2.2 = ((⟨p, c⟩ : DagView).litsForNode nid).size := by
    rw [hnnEq]; unfold rawLocalPoolLit DagView.litsForNode
    by_cases hlt : nid < p.nodes.size
    · rw [decide_eq_false (by omega)]
      simp [hlt, ← hpHdr, ← hliP]
    · rw [decide_eq_true (by omega)]
      simp [hlt, ← hcHdr, ← hliC]
  refine ⟨fun har4 _ ha1_1 => ?_, fun hltBig => ?_⟩
  · have harL : wnr.ar = .literal := arity_eq_of_bv32 harEq har4 rfl
    have hle := hlitB harL
    have ha0N : (rawNodeRec in0 cert nid).a0.toNat = wnr.a0.toNat := by
      rw [ha0Eq, UInt32.toNat_toBitVec]
    have ha1N : wnr.a1.toNat = 1 := by
      rw [← UInt32.toNat_toBitVec, ← ha1Eq, ha1_1]; rfl
    rw [hnLitEq, ha0N]; omega
  · rcases hctx with ⟨_, hsp, hdc, hvt, _, _⟩
    have hvRec : ∃ (info : ValidNodeInfo) (lS : Array SmtSort)
        (lSy : Array (SymKind × FunSig)) (pref : Array ValidNodeInfo),
        info.natLit? = (⟨p, c⟩ : DagView).natLitAt? nid ∧
        validateNodeRec? ((⟨p, c⟩ : DagView).poolForNode nid) ((⟨p, c⟩ : DagView).litsForNode nid)
          lS lSy pref wnr = some info := by
      cases wfMode with
      | qfBasic =>
        have hvt0 : (⟨p, c⟩ : DagView).validateTables? = some (allSorts, allSyms, allNodes) := hvt
        rcases (⟨p, c⟩ : DagView).allNodes_node_spec hvt0 hnid with
          ⟨r', info, hr', _, _, hnEq, pref, _, _, hrec⟩
        cases Option.some.inj (hr'.symm.trans hwnr)
        by_cases hp : nid < p.nodes.size
        · simp only [DagView.poolForNode, DagView.litsForNode, hp, ↓reduceIte] at hrec ⊢
          rcases hrec with ⟨pS, pSy, _, _, _, hrec'⟩
          exact ⟨info, pS, pSy, pref, hnEq, hrec'⟩
        · simp only [DagView.poolForNode, DagView.litsForNode, hp, ↓reduceIte] at hrec ⊢
          exact ⟨info, allSorts, allSyms, pref, hnEq, hrec⟩
      | fullDtQuant =>
        rcases allNodes_full_local_spec hvt hnid with
          ⟨r', info, lS, lSy, _, pref, hr', _, _, hnEq, _, _, _, _, hrec⟩
        cases Option.some.inj (hr'.symm.trans hwnr)
        rcases validateNodeRecMode?_full_meta hrec with ⟨_, _, _, _, _, _, hfb, _⟩
        exact ⟨info, lS, lSy, pref, hnEq, hfb
          (fun ⟨h1, h2⟩ => by
            unfold rawNodeNatLitCode at hltBig
            have h1' : (rawNodeRec in0 cert nid).op_ar >>> 16 = 2#32 := by rw [harEq, h1]; rfl
            simp [h1'] at hltBig)
          (fun ⟨h1, _⟩ => by
            unfold rawNodeNatLitCode at hltBig
            have h1' : (rawNodeRec in0 cert nid).op_ar >>> 16 = 3#32 := by rw [harEq, h1]; rfl
            simp [h1'] at hltBig)
          (fun h1 => by
            unfold rawNodeNatLitCode at hltBig
            have h1' : (rawNodeRec in0 cert nid).op_ar >>> 16 = 5#32 := by rw [harEq, h1]; rfl
            simp [h1'] at hltBig)
          (fun h1 => by
            unfold rawNodeNatLitCode at hltBig
            have h1' : (rawNodeRec in0 cert nid).op_ar >>> 16 = 6#32 := by rw [harEq, h1]; rfl
            simp [h1'] at hltBig)⟩
    obtain ⟨info, lS, lSy, pref, hnEq, hv0⟩ := hvRec
    unfold rawNodeNatLitCode at hltBig ⊢; dsimp only at hltBig ⊢
    by_cases hbad : (((rawNodeRec in0 cert nid).op_ar >>> 16 != 4#32) ||
        ((rawNodeRec in0 cert nid).op_ar &&& 0xFFFF#32 != 0x0004#32)) = true
    · simp [hbad] at hltBig
    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hltBig ⊢
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at hbad
    have harL : wnr.ar = .literal := arity_eq_of_bv32 harEq hbad.1 rfl
    have hopP : wnr.op = NodeOp.intPos.toUInt16 := u16_eq_of_bv32 hopEq hbad.2 rfl
    have hle := hlitB harL
    obtain ⟨limbs, hex, hlen, hget⟩ :=
      extractLitLimbs?_of_le ((⟨p, c⟩ : DagView).litsForNode nid) wnr.a1.toNat wnr.a0.toNat hle
    have hnatLimbs : (⟨p, c⟩ : DagView).natLitAt? nid = some (limbsToNat limbs) := by
      rw [← hnEq]; unfold validateNodeRec? at hv0
      by_cases hs : wnr.sortId.toNat < lS.size; rotate_left; · simp [hs] at hv0
      have hopS : NodeOp.ofUInt16? wnr.op = some .intPos := by rw [hopP]; rfl
      simp only [hs, ↓reduceDIte, hopS, harL, Bind.bind, Option.bind,
        show ¬ (wnr.a0.toNat + wnr.a1.toNat > ((⟨p, c⟩ : DagView).litsForNode nid).size) by omega,
        ↓reduceIte, hex] at hv0
      by_cases hc : ((lS[wnr.sortId.toNat]'hs == .int) && nonZeroTopLimbB limbs) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hv0; rw [← hv0]
      · simp [hc] at hv0
    rw [hnatLimbs]; congr 1
    by_cases ha1_0 : (rawNodeRec in0 cert nid).a1 = 0#32
    · simp only [ha1_0, ↓reduceIte]
      have h0 : limbs.length = 0 := by
        rw [hlen, ← UInt32.toNat_toBitVec, ← ha1Eq, ha1_0]; rfl
      cases limbs with | nil => rfl | cons _ _ => cases h0
    · simp only [ha1_0, ↓reduceIte] at hltBig ⊢
      by_cases hgt1 : 1 < (rawNodeRec in0 cert nid).a1.toNat
      · simp [hgt1] at hltBig
      · simp only [hgt1, ↓reduceIte] at hltBig ⊢
        have ha1_1 : wnr.a1.toNat = 1 := by
          have hne0 : wnr.a1.toNat ≠ 0 := fun hz =>
            ha1_0 (ha1Eq.trans (BitVec.eq_of_toNat_eq hz))
          rw [ha1Eq] at hgt1; change ¬ (1 < wnr.a1.toNat) at hgt1; omega
        have hlen1 : limbs.length = 1 := hlen.trans ha1_1
        cases limbs with
        | nil => cases hlen1
        | cons l0 tl =>
          cases tl with
          | cons _ _ => simp at hlen1
          | nil =>
            have hg0 := hget 0 (by omega)
            have hOffLt : wnr.a0.toNat < ((⟨p, c⟩ : DagView).litsForNode nid).size := by omega
            have hl0 : l0 = ((⟨p, c⟩ : DagView).litsForNode nid)[wnr.a0.toNat]'hOffLt := by
              change l0 = ((⟨p, c⟩ : DagView).litsForNode nid).getD (wnr.a0.toNat + 0) 0 at hg0
              rw [Nat.add_zero] at hg0; unfold Array.getD at hg0
              rwa [dite_eq_left hOffLt] at hg0
            let vRaw := if nid < (probHdrAt in0).toWire.nNodes.toNat then
                u64AtByteOff in0 (probHdrAt in0).toWire.layout.litOff
                  (rawNodeRec in0 cert nid).a0.toNat
              else
                u64AtByteOff cert (certHdrAt cert).toWire.layout.litXOff
                  (rawNodeRec in0 cert nid).a0.toNat
            have hl0Eq : l0.toNat = vRaw.toNat := by
              dsimp only [vRaw]; rw [hl0, hnnEq, ha0Eq]
              by_cases hlt : nid < p.nodes.size
              · have hOffP : wnr.a0.toNat < p.lits.size := by
                  simpa [DagView.litsForNode, hlt] using hOffLt
                have hgP : ((⟨p, c⟩ : DagView).litsForNode nid)[wnr.a0.toNat]'hOffLt =
                    p.lits[wnr.a0.toNat]'hOffP := by simp [DagView.litsForNode, hlt]
                simp only [hlt, ↓reduceIte, hgP, (prob_lit_eq_u64AtByteOff hsp hOffP).2, ← hpHdr]
                rfl
              · have hOffC : wnr.a0.toNat < c.litsX.size := by
                  simpa [DagView.litsForNode, hlt] using hOffLt
                have hgC : ((⟨p, c⟩ : DagView).litsForNode nid)[wnr.a0.toNat]'hOffLt =
                    c.litsX[wnr.a0.toNat]'hOffC := by simp [DagView.litsForNode, hlt]
                simp only [hlt, ↓reduceIte, hgC, (cert_litX_eq_u64AtByteOff hdc hOffC).2, ← hcHdr]
                rfl
            unfold limbsToNat; unfold limbsToNat
            simp only [Nat.zero_mul, Nat.add_zero]
            change (if 0xFFFFFFFFFFFFFFFE ≤ vRaw.toNat then 0xFFFFFFFFFFFFFFFE#64
              else vRaw).toNat < 0xFFFFFFFFFFFFFFFE at hltBig
            change l0.toNat = (if 0xFFFFFFFFFFFFFFFE ≤ vRaw.toNat then 0xFFFFFFFFFFFFFFFE#64
              else vRaw).toNat
            by_cases hv : 0xFFFFFFFFFFFFFFFE ≤ vRaw.toNat
            · simp only [hv, ↓reduceIte] at hltBig
              exact absurd hltBig (by decide)
            · simp only [hv, ↓reduceIte]; exact hl0Eq

private theorem poolForNode_u32_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid idx : Nat} (hidx : idx < ((⟨p, c⟩ : DagView).poolForNode nid).size) :
    let isC := decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid)
    let pbase := rawLocalPoolBase isC in0Ptr certPtr in0 cert
    let base := if isC then certPtr else in0Ptr
    let bs := if isC then cert else in0
    let poolOff := if isC then c.header.layout.poolXOff else p.header.layout.poolOff
    pbase = base + BitVec.ofNat 64 (4 * (poolOff / 4)) ∧
    base.toNat + bs.length < 2 ^ 64 ∧ 4 * (poolOff / 4 + idx) + 4 ≤ bs.length ∧
    BitVec.ofNat 32 (u32AtBytes bs (poolOff / 4 + idx)) =
      (((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx).toBitVec := by
  dsimp only
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _⟩
  rcases hctx with ⟨hdag, hsp, hdc, _, _, _⟩
  have hcertB := hdag.2.2; simp only [↓reduceIte] at hcertB
  have hnnEq : (probHdrAt in0).toWire.nNodes.toNat = p.nodes.size := by rw [hnP, hpHdr]
  by_cases hlt : nid < p.nodes.size
  · have hdec : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) = false :=
      decide_eq_false (by omega)
    have hidxP : idx < p.pool.size := by simpa [DagView.poolForNode, hlt] using hidx
    rcases prob_pool_eq_u32AtBytes hsp hidxP with ⟨_, hbnd, helem⟩
    rw [rawLocalPoolBase, hdec]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hpHdr]
    refine ⟨by congr 1; congr 1; omega, hdag.2.1, by omega, ?_⟩
    have hgetEq : ((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx = p.pool[idx]'hidxP := by
      simp [DagView.poolForNode, hlt]
    rw [hgetEq, helem]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']
  · have hdec : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) = true :=
      decide_eq_true (by omega)
    have hidxC : idx < c.poolX.size := by simpa [DagView.poolForNode, hlt] using hidx
    rcases cert_poolX_eq_u32AtBytes hdc hidxC with ⟨_, hbnd, helem⟩
    rw [rawLocalPoolBase, hdec]; simp only [↓reduceIte]; rw [← hcHdr]
    refine ⟨by congr 1; congr 1; omega, hcertB.2.1, by omega, ?_⟩
    have hgetEq : ((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx = c.poolX[idx]'hidxC := by
      simp [DagView.poolForNode, hlt]
    rw [hgetEq, helem]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']

public theorem litsForNode_limbs_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid : Nat} {a0 a1 : UInt32}
    (hle : a0.toNat + a1.toNat ≤ ((⟨p, c⟩ : DagView).litsForNode nid).size) :
    let ph := (probHdrAt in0).toWire
    let ch := (certHdrAt cert).toWire
    let litBase0 :=
      if nid < ph.nNodes.toNat then in0Ptr + BitVec.ofNat 64 ph.layout.litOff
      else certPtr + BitVec.ofNat 64 ch.layout.litXOff
    ∃ (base : BitVec 64) (bs : List UInt8) (byteOff : Nat) (limbs : List UInt64),
      extractLitLimbs? ((⟨p, c⟩ : DagView).litsForNode nid) a0.toNat a1.toNat = some limbs ∧
      (litBase0 + BitVec.setWidth 64 a0.toBitVec * (8 : Val i64)) =
        base + BitVec.ofNat 64 byteOff ∧
      limbs.length = a1.toNat ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      byteOff + 8 * limbs.length ≤ bs.length ∧
      (∀ m < limbs.length, limbs.getD m 0 = UInt64.ofBitVec (u64AtByteOff bs byteOff m)) ∧
      ((bs = in0 ∧ base = in0Ptr) ∨ (bs = cert ∧ base = certPtr)) := by
  dsimp only
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _⟩
  rcases hctx with ⟨hdag, hsp, hdc, _, _, _⟩
  have hcertB := hdag.2.2; simp only [↓reduceIte] at hcertB
  have hnnEq : (probHdrAt in0).toWire.nNodes.toNat = p.nodes.size := by rw [hnP, hpHdr]
  obtain ⟨limbs, hex, hlen, hget⟩ :=
    extractLitLimbs?_of_le ((⟨p, c⟩ : DagView).litsForNode nid) a1.toNat a0.toNat hle
  have ha0Mul :
      BitVec.setWidth 64 a0.toBitVec * (8 : Val i64) = BitVec.ofNat 64 (8 * a0.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have ha0Lt := a0.toNat_lt
    rw [BitVec.toNat_mul, bv32_setWidth64_toNat, UInt32.toNat_toBitVec,
      show (8 : Val i64).toNat = 8 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  by_cases hlt : nid < p.nodes.size
  · have hltH : nid < (probHdrAt in0).toWire.nNodes.toNat := by omega
    have hleP : a0.toNat + a1.toNat ≤ p.lits.size := by simpa [DagView.litsForNode, hlt] using hle
    simp only [hltH, ↓reduceIte]
    have hbndP : p.header.layout.litOff + 8 * a0.toNat + 8 * limbs.length ≤ in0.length := by
      rw [hlen]
      by_cases ha1_0 : a1.toNat = 0
      · rw [ha1_0, Nat.mul_zero, Nat.add_zero]
        by_cases h0 : p.lits.size = 0
        · have ha0_0 : a0.toNat = 0 := by omega
          have hdt := (prob_dt_eq_u32AtBytes hsp).2.1
          have hleDt : p.header.layout.litOff ≤ p.header.layout.dtOff := by
            dsimp only [ProbHeader.layout]; unfold Wire.align8; omega
          omega
        · have := (prob_lit_eq_u64AtByteOff hsp (i := p.lits.size - 1) (by omega)).1
          omega
      · have := (prob_lit_eq_u64AtByteOff hsp (i := a0.toNat + a1.toNat - 1) (by omega)).1
        omega
    refine ⟨in0Ptr, in0, p.header.layout.litOff + 8 * a0.toNat, limbs, hex, ?_, hlen,
      hdag.2.1, hbndP, fun m hm => ?_, Or.inl ⟨rfl, rfl⟩⟩
    · rw [← hpHdr, ha0Mul, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hlen] at hm
      rw [hget m hm]
      have hltM : a0.toNat + m < p.lits.size := by omega
      have hgP : ((⟨p, c⟩ : DagView).litsForNode nid).getD (a0.toNat + m) 0 =
          p.lits[a0.toNat + m]'hltM := by
        simp only [DagView.litsForNode, hlt, ↓reduceIte]
        unfold Array.getD; rw [dite_eq_left hltM]; rfl
      rw [hgP, (prob_lit_eq_u64AtByteOff hsp hltM).2]
      apply congrArg UInt64.ofBitVec
      unfold u64AtByteOff
      rw [show (p.header.layout.litOff + 8 * a0.toNat) + 8 * m =
        p.header.layout.litOff + 8 * (a0.toNat + m) by omega]
  · have hgeH : ¬ (nid < (probHdrAt in0).toWire.nNodes.toNat) := by omega
    have hleC : a0.toNat + a1.toNat ≤ c.litsX.size := by simpa [DagView.litsForNode, hlt] using hle
    simp only [hgeH, ↓reduceIte]
    have hbndC : c.header.layout.litXOff + 8 * a0.toNat + 8 * limbs.length ≤ cert.length := by
      rw [hlen]
      by_cases ha1_0 : a1.toNat = 0
      · rw [ha1_0, Nat.mul_zero, Nat.add_zero]
        by_cases h0 : c.litsX.size = 0
        · have ha0_0 : a0.toNat = 0 := by omega
          have haux := (cert_aux_eq_drop_take hdc).2.1
          have hleAx : c.header.layout.litXOff ≤ c.header.layout.auxOff := by
            dsimp only [CertHeader.layout]; unfold Wire.align8; omega
          omega
        · have := (cert_litX_eq_u64AtByteOff hdc (i := c.litsX.size - 1) (by omega)).1
          omega
      · have := (cert_litX_eq_u64AtByteOff hdc (i := a0.toNat + a1.toNat - 1) (by omega)).1
        omega
    refine ⟨certPtr, cert, c.header.layout.litXOff + 8 * a0.toNat, limbs, hex, ?_, hlen,
      hcertB.2.1, hbndC, fun m hm => ?_, Or.inr ⟨rfl, rfl⟩⟩
    · rw [← hcHdr, ha0Mul, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hlen] at hm
      rw [hget m hm]
      have hltM : a0.toNat + m < c.litsX.size := by omega
      have hgC : ((⟨p, c⟩ : DagView).litsForNode nid).getD (a0.toNat + m) 0 =
          c.litsX[a0.toNat + m]'hltM := by
        simp only [DagView.litsForNode, hlt, ↓reduceIte]
        unfold Array.getD; rw [dite_eq_left hltM]; rfl
      rw [hgC, (cert_litX_eq_u64AtByteOff hdc hltM).2]
      apply congrArg UInt64.ofBitVec
      unfold u64AtByteOff
      rw [show (c.header.layout.litXOff + 8 * a0.toNat) + 8 * m =
        c.header.layout.litXOff + 8 * (a0.toNat + m) by omega]

public theorem wp_st_in0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {workPtr in0Ptr : BitVec 64} {st : CpcState} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (bytes workPtr st.toBytes ⋆ R) m) (ha : a.val = workPtr) (hin0 : st.in0_ptr = in0Ptr)
    (hk : wp Γ Q X (k in0Ptr) m) :
    wp Γ Q X (.load i64 a k) m := by
  refine wp_load_state_0 hm ha ?_; rwa [hin0]

public theorem wp_st_cert {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {workPtr certPtr : BitVec 64} {st : CpcState} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (bytes workPtr st.toBytes ⋆ R) m) (ha : a.val = workPtr + (16 : Val i64))
    (hcert : st.cert_ptr = certPtr) (hk : wp Γ Q X (k certPtr) m) :
    wp Γ Q X (.load i64 a k) m := by
  refine wp_load_state_u64 16 hm ha (by decide) st.slice_cert_ptr ?_; rwa [hcert]

public theorem wp_dag_naddr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {R : Mem 64 → Prop}
    {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : aNid.val.toNat < rawNodeBound true in0 cert)
    (hk : (∃ Rn, (bytes (rawNodeAddr in0Ptr certPtr in0 cert aNid.val.toNat)
            (rawNodeRec in0 cert aNid.val.toNat).toBytes ⋆ Rn) m) →
          wp Γ Q X (k (rawNodeAddr in0Ptr certPtr in0 cert aNid.val.toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) "cpc_node_addr" (aIn0, aCert, aNid, ()) k) m := by
  have hmB : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    unfold cpcBufs; simpa [sep_assoc] using hm
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]
  exact hAddr _ m _ X ⟨true, in0, cert, R, hdag, hnid, hmB, hk (focus_rawNodeRec hdag hnid hmB)⟩

public theorem wp_nr_a0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {raw : CpcNodeRec} {Rn : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr raw.toBytes ⋆ Rn) m) (ha : a.val = addr)
    (hk : wp Γ Q X (k raw.a0) m) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_zero rfl (by decide) hm ha
    (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_a0 hk

public theorem wp_nr_a1 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {raw : CpcNodeRec} {Rn : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr raw.toBytes ⋆ Rn) m) (ha : a.val = addr + (4 : Val i64))
    (hk : wp Γ Q X (k raw.a1) m) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 4 rfl (by decide) hm ha
    (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_a1 hk

public theorem wp_nr_opar {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {raw : CpcNodeRec} {Rn : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr raw.toBytes ⋆ Rn) m) (ha : a.val = addr + (8 : Val i64))
    (hk : wp Γ Q X (k raw.op_ar) m) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 8 rfl (by decide) hm ha
    (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_op_ar hk

public theorem wp_dag_spack {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {d : DagView} {R : Mem 64 → Prop}
    {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hnb : rawNodeBound true in0 cert = d.nNodes)
    (hspAll : ∀ nid < d.nNodes,
      (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧
      SortPackMatches (d.nodeSortExt nid) (rawNodeSpack in0 cert nid))
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr) (hnid : aNid.val.toNat < d.nNodes)
    (hk : SortPackMatches (d.nodeSortExt aNid.val.toNat) (rawNodeSpack in0 cert aNid.val.toNat) →
          wp Γ Q X (k (rawNodeSpack in0 cert aNid.val.toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) "cpc_node_spack" (aIn0, aCert, aNid, ()) k) m := by
  have hmB : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    unfold cpcBufs; simpa [sep_assoc] using hm
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]
  exact hSpack _ m _ X ⟨true, in0, cert, R, hdag, hnb.symm ▸ hnid,
    (hspAll _ hnid).1, hmB, hk (hspAll _ hnid).2⟩

public theorem wp_dag_nat_lit {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hNat : Γ.Has "cpc_node_nat_lit" cpcNodeNatLitSpec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
    {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hnb : rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : aNid.val.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hk : ((rawNodeNatLitCode in0 cert aNid.val.toNat).toNat < 0xFFFFFFFFFFFFFFFE →
            (⟨p, c⟩ : DagView).natLitAt? aNid.val.toNat =
              some (rawNodeNatLitCode in0 cert aNid.val.toNat).toNat) →
          wp Γ Q X (k (rawNodeNatLitCode in0 cert aNid.val.toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) "cpc_node_nat_lit" (aIn0, aCert, aNid, ()) k) m := by
  have hmB : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    unfold cpcBufs; simpa [sep_assoc] using hm
  have hnl := rawNodeNatLitCode_lt_big hctx hnid
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]
  exact hNat _ m _ X ⟨true, in0, cert, R, hctx.1, hnb.symm ▸ hnid, hnl.1, hmB, hk hnl.2⟩

public theorem wp_dag_pool_rd32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop} {nid : Nat}
    {aBase aIdx : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haBase : aBase.val =
      rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid)) in0Ptr certPtr in0 cert)
    (hidx : aIdx.val.toNat < ((⟨p, c⟩ : DagView).poolForNode nid).size)
    (hk : wp Γ Q X
      (k ((((⟨p, c⟩ : DagView).poolForNode nid)[aIdx.val.toNat]'hidx).toBitVec, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_rd_u32" (aBase, aIdx, ()) k) m := by
  obtain ⟨hp1, hp2, hp3, hp4⟩ := poolForNode_u32_props hctx hidx
  apply wp_call_of_spec; dsimp only [vals]
  by_cases hC : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) = true
  · rw [hC] at haBase; simp only [hC, ↓reduceIte] at hp2 hp3 hp4
    have hmC : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m := by fperm hm
    exact hRd32 _ m _ X ⟨certPtr, cert, _, _, haBase.trans (by simpa [hC] using hp1),
      hp2, hp3, hmC, by rwa [hp4]⟩
  · simp only [Bool.not_eq_true] at hC
    rw [hC] at haBase; simp only [hC, Bool.false_eq_true, ↓reduceIte] at hp2 hp3 hp4
    have hmP : (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m := by fperm hm
    exact hRd32 _ m _ X ⟨in0Ptr, in0, _, _, haBase.trans (by simpa [hC] using hp1),
      hp2, hp3, hmP, by rwa [hp4]⟩

public theorem wp_tmap_rd32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {tmapPtr : BitVec 64} {tmapBs : List UInt8} {nTmap : Nat} {Rt : Mem 64 → Prop}
    {aPtr aOff : Arg Val i64} {c : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hlen : tmapBs.length = 4 * nTmap) (hfit : tmapPtr.toNat + tmapBs.length < 2 ^ 64)
    (hm : (bytes tmapPtr tmapBs ⋆ Rt) m)
    (haPtr : aPtr.val = tmapPtr) (haOff : aOff.val = BitVec.setWidth 64 c * (4 : Val i64))
    (hcLt : c.toNat < nTmap)
    (hk : wp Γ Q X (k (auxRd32 tmapBs (4 * c.toNat), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_aux_rd32" (aPtr, aOff, ()) k) m := by
  have hmul : (BitVec.setWidth 64 c * (4 : Val i64)).toNat = 4 * c.toNat := by
    have := c.isLt
    rw [BitVec.toNat_mul, bv32_setWidth64_toNat,
      show (4 : Val i64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  apply wp_call_of_spec; dsimp only [vals]
  refine hAux32 _ m _ X ⟨tmapPtr, tmapBs, 0, Rt, by simp [haPtr], hfit,
    by rw [Nat.zero_add, haOff, hmul]; omega, hm, ?_⟩
  rwa [Nat.zero_add, haOff, hmul]

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
