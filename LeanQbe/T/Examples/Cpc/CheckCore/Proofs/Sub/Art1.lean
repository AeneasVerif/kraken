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
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges1
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared `StepOp.subArt` (`0x0088`) WP Proofs Part 1 (`Cpc.CheckCore.Proofs.Sub.Art1`)

FrameCalc WP soundness proofs (`set_option framecalc.check true`, `<= std3`) for all `30` C0
functions in `Cpc.CheckCore.Src.SubArt`, packaged into
`cpcSubArt_tableImpl : TableImpl Γ cpc_sub_art_fns subArtSpecs`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.SubArt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

scoped fc_recipe! artC0CallR (h) :=
  "fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $h"
scoped fc_recipe! artJzrR (e h) := "
  fsteps_straight
  refine wp_jnz_split' (fun _ => by fsteps_straight; exact $e) fun $h => ?_"
scoped fc_recipe! artJzrAnonR (e) := "
  fsteps_straight
  refine wp_jnz_split' (fun _ => by fsteps_straight; exact $e) fun _ => ?_"
scoped macro "c0s" : tactic => `(tactic| fsteps_straight)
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

public theorem bv64_ne0_pos {x : BitVec 64} (h : x ≠ 0) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)

private theorem mul4_total (a b c : Nat) :
    32 + 8 * a + 4 * b + 20 * c = 4 * (8 + 2 * a + b + 5 * c) := by
  simp only [Nat.mul_add, ← Nat.mul_assoc]

private theorem nw_pos {w : Nat} (hw : 0 < w) : 0 < (w + 31) / 32 :=
  Nat.div_pos (Nat.add_le_add_right hw 31) (by decide)

private theorem div32_lt_nw {b w : Nat} (hb : b < w) : b / 32 < (w + 31) / 32 := by
  have h1 : b + 32 ≤ w + 31 := Nat.add_right_comm b 1 31 ▸ Nat.add_le_add_right hb 31
  have h := Nat.div_le_div_right (c := 32) h1
  rwa [Nat.add_div_right _ (by decide)] at h

private theorem mod32_lt_of_top {b w : Nat} (hb : b < w)
    (htop : b / 32 + 1 = (w + 31) / 32) (hr : w % 32 ≠ 0) : b % 32 < w % 32 := by
  have h1 : w % 32 - 1 + 32 = w % 32 + 31 := by
    rw [show (32 : Nat) = 1 + 31 from rfl, ← Nat.add_assoc,
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hr)]
  have hsp : w + 31 = 32 * (w / 32) + (w % 32 - 1 + 32) := by
    rw [h1, ← Nat.add_assoc, Nat.div_add_mod]
  have hnw : (w + 31) / 32 = w / 32 + 1 := by
    rw [hsp, Nat.mul_add_div (by decide), Nat.add_div_right _ (by decide),
      Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (Nat.mod_lt w (by decide))),
      Nat.zero_add]
  have hq : b / 32 = w / 32 := Nat.succ.inj (htop.trans hnw)
  exact Nat.lt_of_add_lt_add_left (show 32 * (w / 32) + b % 32 < 32 * (w / 32) + w % 32 by
    rw [← hq, Nat.div_add_mod, hq, Nat.div_add_mod]; exact hb)

private theorem bv64_sub1 {x : Val i64} (hx : 0 < x.toNat) :
    (x - (1 : Val i64)).toNat = x.toNat - 1 := bv64_sub_toNat hx

private theorem u32_mul_toNat {x : Val i64} {n c : Nat} (hx : x.toNat = n) (hn : n < 2 ^ 32)
    (hc : c ≤ 20) : (x * BitVec.ofNat 64 c).toNat = n * c := by
  rw [BitVec.toNat_mul, hx, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hn) hc) (by decide))]

private theorem bvp_nw_toNat {w : Val i64} (hw32 : w.toNat < 2 ^ 32) :
    ((w + (31 : Val i64)) >>> (OfNat.ofNat 5 : Nat)).toNat = (w.toNat + 31) / 32 := by
  rw [BitVec.toNat_ushiftRight,
    bv64_add_toNat (Nat.lt_trans (Nat.add_lt_add_right hw32 31) (by decide)),
    Nat.shiftRight_eq_div_pow]; rfl

private theorem bvp_nw_lt32 {w : Val i64} (hw32 : w.toNat < 2 ^ 32) :
    (w.toNat + 31) / 32 < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.div_le_div_right (Nat.le_of_lt (Nat.add_lt_add_right hw32 31)))
    (by decide)

private theorem bv1_extract0 (v : BitVec 1) : BitVec.extractLsb' 0 1 v = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have h0 := Nat.lt_one_iff.mp hi; subst h0; simp

private theorem bv1_rep1 (v : BitVec 1) : (Nat.one_mul 1).symm ▸ BitVec.replicate 1 v = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have h0 := Nat.lt_one_iff.mp hi; subst h0; simp

private theorem loop_j_add1 {jBv : Val i64} {nw : Nat} (hjLe : jBv.toNat ≤ nw - 1)
    (hnw32 : nw < 2 ^ 32) : (jBv + (1 : Val i64)).toNat = jBv.toNat + 1 :=
  Index64.bv64_add1_toNat (Nat.lt_trans (Nat.add_lt_add_right
    (Nat.lt_of_le_of_lt (Nat.le_trans hjLe (Nat.sub_le _ 1)) hnw32) 1) (by decide))

private theorem loop_dec {jBv : Val i64} {nw : Nat}
    (hj1 : (jBv + (1 : Val i64)).toNat = jBv.toNat + 1) (hjLt : jBv.toNat + 1 < nw) :
    nw - 1 - (jBv + (1 : Val i64)).toNat < nw - 1 - jBv.toNat := by
  rw [hj1]; exact Nat.sub_lt_sub_left (Nat.lt_sub_of_add_lt hjLt) (Nat.lt_succ_self _)

public theorem bvp_valid_bounds {bs : List UInt8} (hv : ValidBVP1 bs) :
    32 ≤ bs.length ∧
    32 + 8 * u32At bs 2 + 4 * u32At bs 4 + 20 * u32At bs 3 = bs.length ∧
    u32At bs 2 < 2 ^ 32 ∧ u32At bs 3 < 2 ^ 32 ∧ u32At bs 4 < 2 ^ 32 :=
  ⟨hv.len_ge, (mul4_total _ _ _).trans hv.total_len, u32At_lt bs 2, u32At_lt bs 3, u32At_lt bs 4⟩

public theorem bvp_node_in_bounds {bs : List UInt8} (hv : ValidBVP1 bs) {nid f : Nat}
    (hnid : nid < u32At bs 3) (hf : f < 5) :
    bvpNodeByteOff bs nid + 4 * f + 4 ≤ bs.length := by
  rw [bvpNodeByteOff, ← hv.total_len, ← Nat.mul_add, ← Nat.mul_succ]
  refine Nat.mul_le_mul_left 4 ?_
  rw [nodesOff, Nat.add_assoc (8 + 2 * u32At bs 2 + u32At bs 4), ← Nat.add_succ]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left hf _)
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 5 hnid)) _

public theorem bvp_aux_hdr (bs : List UInt8) (k : Nat) :
    (auxRd32 bs (4 * k)).toNat = u32At bs k :=
  (u32At_eq_auxRd32 bs k).symm

public theorem bvp_aux_field (bs : List UInt8) (nid f : Nat) :
    (auxRd32 bs (bvpNodeByteOff bs nid + 4 * f)).toNat = bvpNodeField bs nid f := by
  rw [bvpNodeByteOff, bvpNodeField, ← Nat.mul_add]
  exact (u32At_eq_auxRd32 bs _).symm

private theorem bvp_const_cwords_fit {bs : List UInt8} (hv : ValidBVP1 bs) {nid w cwOff : Nat}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opConst)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = cwOff) (hwPos : 0 < w) :
    cwOff + (w + 31) / 32 ≤ u32At bs 4 := by
  have hok := hv.nodes_ok nid hnid
  dsimp only [validNodeAt] at hok
  have hf0 : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid) = 1 := hop
  have hf1 : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 1) = w := hw
  have hf2 : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 2) = cwOff := ha
  rw [hf0, hf1, hf2, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
    ite_eq_left (nw_pos hwPos)] at hok
  have h := of_decide_eq_true hok
  exact Nat.le_trans (Nat.add_le_add_left h.2 cwOff) (Nat.le_of_eq (Nat.add_sub_cancel' h.1))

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
  obtain ⟨val', hrc', hbits⟩ := readConstNatAux_cwords_match
    (fun j hj => hp.cwords_get (cwOff + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj cwOff) hfit))
    (fun _ _ => u32At_lt bs _)
  rw [hrc] at hrc'; cases Option.some.inj hrc'
  have hbv : BitVec.ofNat w val = BitVec.ofNat w target := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]
    have hj := div32_lt_nw hb; have hr : b % 32 < 32 := Nat.mod_lt b (by decide)
    have hb32 : b < ((w + 31) / 32) * 32 := by
      rw [← Nat.div_add_mod b 32, Nat.mul_comm 32]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _)
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 32 hj)
    rw [hbits b hb32, show target.testBit b =
        ((target / 2 ^ (32 * (b / 32))) % 2 ^ 32).testBit (b % 32) by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and, Nat.testBit_div_two_pow,
        Nat.add_comm (b % 32), Nat.div_add_mod]]
    have hm := hmatch (b / 32) hj; dsimp only at hm
    by_cases htop : b / 32 + 1 = (w + 31) / 32 ∧ w % 32 ≠ 0
    · rw [ite_eq_left htop] at hm
      have hmod : ∀ x : Nat, x.testBit (b % 32) = (x % 2 ^ (w % 32)).testBit (b % 32) :=
        fun x => by
          rw [Nat.testBit_mod_two_pow, decide_eq_true (mod32_lt_of_top hb htop.1 htop.2),
            Bool.true_and]
      rw [hmod (u32At bs (cwordsOff (u32At bs 2) + (cwOff + b / 32))),
        hmod (target / 2 ^ (32 * (b / 32)) % 2 ^ 32), hm]
    · rw [ite_eq_right htop] at hm; rw [hm]
  rwa [hbv] at hev

private theorem top_mask_and_eq (w x : Val i64) (hx32 : x.toNat < 2 ^ 32) :
    let topBits : Val i64 := (32 : Val i64) - (((32 : Val i64) - (w &&& (31 : Val i64))) &&&
      (31 : Val i64))
    let topMask : Val i64 := ((1 : Val i64) <<< (topBits.toNat % 64)) - (1 : Val i64)
    (x &&& topMask).toNat =
      if w.toNat % 32 ≠ 0 then x.toNat % 2 ^ (w.toNat % 32) else x.toNat := by
  intro topBits topMask
  have hrem : (w &&& (31 : Val i64)).toNat = w.toNat % 32 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod w.toNat 5
  have hrLt : w.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  have hand1 : (((32 : Val i64) - (w &&& (31 : Val i64))) &&& (31 : Val i64)).toNat =
      (32 - w.toNat % 32) % 32 := by
    rw [BitVec.toNat_and, bv64_sub_toNat (by rw [hrem]; exact Nat.le_of_lt hrLt), hrem]
    exact Nat.and_two_pow_sub_one_eq_mod _ 5
  have htb : topBits.toNat = if w.toNat % 32 = 0 then 32 else w.toNat % 32 := by
    dsimp only [topBits]
    rw [bv64_sub_toNat (by rw [hand1]; exact Nat.le_of_lt (Nat.mod_lt _ (by decide))),
      show (32 : Val i64).toNat = 32 from rfl, hand1]
    by_cases h0 : w.toNat % 32 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (Nat.sub_lt (by decide) (Nat.pos_of_ne_zero h0)),
        Nat.sub_sub_self (Nat.le_of_lt hrLt)]
  have htbBnd : 1 ≤ topBits.toNat ∧ topBits.toNat ≤ 32 := by
    rw [htb]; split; · exact ⟨by decide, by decide⟩
    · exact ⟨Nat.pos_of_ne_zero ‹_›, Nat.le_of_lt hrLt⟩
  have hsh : ((1 : Val i64) <<< (topBits.toNat % 64)).toNat = 2 ^ topBits.toNat := by
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt htbBnd.2 (by decide)), BitVec.toNat_shiftLeft,
      show (1 : Val i64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) htbBnd.2) (by decide))]
  have htm : topMask.toNat = 2 ^ topBits.toNat - 1 := by
    dsimp only [topMask]; rw [bv64_sub_toNat (hsh ▸ Nat.one_le_two_pow), hsh]; rfl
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

private theorem bvp_top_match {bs : List UInt8} {w exp : Val i64} {idx j : Nat}
    (hexp32 : exp.toNat < 2 ^ 32) (hjLast : j + 1 = (w.toNat + 31) / 32)
    (heq :
      (auxRd32 bs (4 * idx) &&& (((1 : Val i64) <<< ((((32 : Val i64) - (((32 : Val i64) -
        (w &&& (31 : Val i64))) &&& (31 : Val i64))).toNat) % 64)) - (1 : Val i64))) =
      (exp &&& (((1 : Val i64) <<< ((((32 : Val i64) - (((32 : Val i64) -
        (w &&& (31 : Val i64))) &&& (31 : Val i64))).toNat) % 64)) - (1 : Val i64)))) :
    if j + 1 = (w.toNat + 31) / 32 ∧ w.toNat % 32 ≠ 0 then
      u32At bs idx % 2 ^ (w.toNat % 32) = exp.toNat % 2 ^ (w.toNat % 32)
    else u32At bs idx = exp.toNat := by
  have hn := top_mask_eq_of_and_eq (auxRd32_lt _ _) hexp32 heq
  rw [bvp_aux_hdr] at hn; simpa only [hjLast, true_and] using hn

private theorem wp_jnz_ret {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {c : Arg Val Ty.bool} {v : Arg Val i64} {k : Expr Val Cont [i64]}
    (hret : Q (v.val, ()) m) (hk : c.val = false → wp Γ Q X k m) :
    wp Γ Q X (.jnz c (.ret (v, ())) k) m :=
  wp_jnz_split' (fun _ => hret) hk

private theorem wp_jnz_ne_ret {n : Nat} {a b : BitVec n} {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {v : Arg Val i64} {k : Expr Val Cont [i64]}
    (hret : Q (v.val, ()) m) (hk : a ≠ b → wp Γ Q X k m) :
    wp Γ Q X (.jnz (.var ((a == b : Val Ty.bool), ()).fst) (.ret (v, ())) k) m :=
  wp_jnz_ret hret fun h => hk (jnz_ne h)

private theorem wp_jnz_eq_ret {n : Nat} {a b : BitVec n} {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {v : Arg Val i64} {k : Expr Val Cont [i64]}
    (hret : Q (v.val, ()) m) (hk : a = b → wp Γ Q X k m) :
    wp Γ Q X (.jnz (.var ((a != b : Val Ty.bool), ()).fst) (.ret (v, ())) k) m :=
  wp_jnz_ret hret fun h => hk (jnz_eq h)

private theorem wp_jnz_or_ok {r : BitVec 64} {P R' : Prop} {Γ : Env} {Q : Post [i64]}
    {X : XPost} {m : Mem 64} {v : Arg Val i64} {k : Expr Val Cont [i64]}
    (hret : Q (v.val, ()) m) (h : (r = 0xFFFFFFFF#64 ∧ R') ∨ P)
    (hk : P → wp Γ Q X k m) :
    wp Γ Q X (.jnz (.var ((r == 0xFFFFFFFF#64 : Val Ty.bool), ()).fst) (.ret (v, ())) k) m :=
  wp_jnz_ne_ret hret fun hne => hk (h.resolve_left fun h1 => hne h1.1)

private theorem wp_jnz_or_ok' {r : BitVec 64} {P : Prop} {Γ : Env} {Q : Post [i64]}
    {X : XPost} {m : Mem 64} {v : Arg Val i64} {k : Expr Val Cont [i64]}
    (hret : Q (v.val, ()) m) (h : r = 0xFFFFFFFF#64 ∨ P)
    (hk : P → wp Γ Q X k m) :
    wp Γ Q X (.jnz (.var ((r == 0xFFFFFFFF#64 : Val Ty.bool), ()).fst) (.ret (v, ())) k) m :=
  wp_jnz_ne_ret hret fun hne => hk (h.resolve_left hne)

private theorem wp_bvp_rd32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec) {progPtr : Val i64} (off : Nat)
    {progBytes : List UInt8} {R : Mem 64 → Prop} {aPtr aOff : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hfit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hm : (bytes progPtr progBytes ⋆ R) m) (haPtr : aPtr.val = progPtr)
    (haOff : aOff.val.toNat = off) (hbnd : off + 4 ≤ progBytes.length)
    (hk : wp Γ Q X (k (auxRd32 progBytes off, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_aux_rd32" (aPtr, aOff, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]
  refine hAux32 _ m _ X ⟨progPtr, progBytes, 0, R, haPtr.trans (BitVec.add_zero _).symm, hfit,
    by rw [Nat.zero_add, haOff]; exact hbnd, hm, ?_⟩
  rwa [Nat.zero_add, haOff]

private theorem bvp_cw_base_toNat (progBytes : List UInt8) :
    ((32 : Val i64) + auxRd32 progBytes 8 * (8 : Val i64)).toNat =
      32 + u32At progBytes 2 * 8 := by
  have hnv : u32At progBytes 2 < 2 ^ 32 := u32At_lt progBytes 2
  have h1 : (auxRd32 progBytes 8 * (8 : Val i64)).toNat = u32At progBytes 2 * 8 :=
    u32_mul_toNat (bvp_aux_hdr progBytes 2) hnv (by decide)
  have hlt : 32 + u32At progBytes 2 * 8 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hnv (by decide)) 32) (by decide)
  rw [bv64_add_toNat (by rw [h1]; exact hlt), h1]; rfl

public theorem cpc_bvp_node_off_wp (Γ : Env)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec) :
    ∀ xs m Q X, cpcBvpNodeOffSpec xs m Q X → Func.wp Γ cpc_bvp_node_off_body xs m Q X := by
  rintro ⟨progPtr, nid, ⟨⟩⟩ m Q X ⟨progBytes, R, hv, h60, hfit, hnid, hm, hQ⟩
  obtain ⟨h32, _, hnv, hnn, hnc⟩ := bvp_valid_bounds hv
  dsimp only [Func.wp, cpc_bvp_node_off_body]
  c0s; refine wp_bvp_rd32 hAux32 8 hfit hm rfl rfl (Nat.le_trans (by decide) h32) ?_
  c0s; refine wp_bvp_rd32 hAux32 16 hfit hm rfl rfl (Nat.le_trans (by decide) h32) ?_
  c0s; apply hQ
  have hnid32 := Nat.lt_trans hnid hnn; have hbase := bvp_cw_base_toNat progBytes
  have h2 : (auxRd32 progBytes 16 * (4 : Val i64)).toNat = u32At progBytes 4 * 4 :=
    u32_mul_toNat (bvp_aux_hdr progBytes 4) hnc (by decide)
  have h3 : (nid * (20 : Val i64)).toNat = nid.toNat * 20 := u32_mul_toNat rfl hnid32 (by decide)
  have h4 : 32 + u32At progBytes 2 * 8 < 2 ^ 40 :=
    Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hnv (by decide)) 32) (by decide)
  have h5lt : 32 + u32At progBytes 2 * 8 + u32At progBytes 4 * 4 < 2 ^ 41 :=
    Nat.lt_trans (Nat.add_lt_add h4 (Nat.mul_lt_mul_of_pos_right hnc (by decide))) (by decide)
  have h5 : ((32 : Val i64) + auxRd32 progBytes 8 * (8 : Val i64) +
      auxRd32 progBytes 16 * (4 : Val i64)).toNat =
      32 + u32At progBytes 2 * 8 + u32At progBytes 4 * 4 := by
    rw [bv64_add_toNat (by rw [hbase, h2]; exact Nat.lt_trans h5lt (by decide)), hbase, h2]
  rw [bv64_add_toNat (by
      rw [h5, h3]; exact Nat.lt_trans (Nat.add_lt_add h5lt
        (Nat.mul_lt_mul_of_pos_right hnid32 (by decide))) (by decide)),
    h5, h3, bvpNodeByteOff, nodesOff, Nat.mul_comm _ 8, Nat.mul_comm _ 4, Nat.mul_comm _ 20]
  exact mul4_total _ _ _

public theorem cpc_bvp_get_arg_wp (Γ : Env)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hNoff : Γ.Has "cpc_bvp_node_off" cpcBvpNodeOffSpec) :
    ∀ xs m Q X, cpcBvpGetArgSpec xs m Q X → Func.wp Γ cpc_bvp_get_arg_body xs m Q X := by
  rintro ⟨progPtr, nid, op, w, field, ⟨⟩⟩ m Q X ⟨progBytes, R, hv, h60, hfit, hfld, hm, hQ⟩
  obtain ⟨h32, _, _, _, _⟩ := bvp_valid_bounds hv
  have hlen64 : progBytes.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit
  dsimp only [Func.wp, cpc_bvp_get_arg_body]
  c0s; refine wp_bvp_rd32 hAux32 12 hfit hm rfl rfl (Nat.le_trans (by decide) h32) ?_
  have hnn : (auxRd32 progBytes 12).toNat = u32At progBytes 3 := bvp_aux_hdr progBytes 3
  c0s; refine wp_jnz_split'
    (fun hge => by c0s; exact hQ _ (Or.inl ⟨rfl, fun h =>
      Nat.not_lt_of_ge (hnn ▸ jnz_ge_of_ule_t hge) h.1⟩))
    (fun hltB => ?_)
  have hnidLt : nid.toNat < u32At progBytes 3 := hnn ▸ jnz_lt_of_ule_f hltB
  c0call hNoff; refine ⟨progBytes, R, hv, h60, hfit, hnidLt, hm, fun offBv hoff => ?_⟩
  have hb0 := bvp_node_in_bounds hv hnidLt (f := 0) (by decide)
  have hb1 := bvp_node_in_bounds hv hnidLt (f := 1) (by decide)
  have hbF := bvp_node_in_bounds hv hnidLt (f := 2 + field.toNat) (Nat.add_lt_add_left hfld 2)
  c0s; refine wp_bvp_rd32 hAux32 _ hfit hm rfl hoff hb0 ?_
  have hf0Eq : (auxRd32 progBytes (bvpNodeByteOff progBytes nid.toNat)).toNat =
      bvpNodeField progBytes nid.toNat 0 := by
    rw [show bvpNodeByteOff progBytes nid.toNat =
      bvpNodeByteOff progBytes nid.toNat + 4 * 0 from (Nat.add_zero _).symm, bvp_aux_field]
  c0s; refine wp_jnz_split'
    (fun hne => by c0s; exact hQ _ (Or.inl ⟨rfl, fun h =>
      jnz_ne_t hne (BitVec.eq_of_toNat_eq (hf0Eq.trans h.2.1))⟩))
    (fun heqB => ?_)
  have hopEq := hf0Eq.symm.trans (congrArg BitVec.toNat (jnz_eq heqB))
  have h4 : (offBv + (4 : Val i64)).toNat = bvpNodeByteOff progBytes nid.toNat + 4 * 1 := by
    rw [bv64_add_toNat (by rw [hoff]; exact Nat.lt_of_le_of_lt hb0 hlen64), hoff]; rfl
  c0s; refine wp_bvp_rd32 hAux32 _ hfit hm rfl h4 hb1 ?_
  have hf1Eq := bvp_aux_field progBytes nid.toNat 1
  c0s; refine wp_jnz_split'
    (fun hne => by c0s; exact hQ _ (Or.inl ⟨rfl, fun h =>
      jnz_ne_t hne (BitVec.eq_of_toNat_eq (hf1Eq.trans h.2.2))⟩))
    (fun heqB => ?_)
  have hwEq := hf1Eq.symm.trans (congrArg BitVec.toNat (jnz_eq heqB))
  have hfOff : (offBv + ((2 : Val i64) + field) * (4 : Val i64)).toNat =
      bvpNodeByteOff progBytes nid.toNat + 4 * (2 + field.toNat) := by
    have haLt : 2 + field.toNat < 5 := Nat.add_lt_add_left hfld 2
    have ha : ((2 : Val i64) + field).toNat = 2 + field.toNat :=
      bv64_add_toNat (Nat.lt_trans haLt (by decide))
    have hm4 : (((2 : Val i64) + field) * (4 : Val i64)).toNat = 4 * (2 + field.toNat) :=
      (u32_mul_toNat ha (Nat.lt_trans haLt (by decide)) (by decide)).trans (Nat.mul_comm _ 4)
    rw [bv64_add_toNat (by
        rw [hoff, hm4]; exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 4) hbF) hlen64),
      hoff, hm4]
  c0s; refine wp_bvp_rd32 hAux32 _ hfit hm rfl hfOff hbF ?_
  c0s; exact hQ _ (Or.inr ⟨hnidLt, hopEq, hwEq, bvp_aux_field progBytes nid.toNat _⟩)

public theorem cpc_bvp_match_l_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec) :
    ∀ xs m Q X, cpcBvpMatchLSpec xs m Q X → Func.wp Γ cpc_bvp_match_l_body xs m Q X := by
  rintro ⟨progPtr, nid, op, w, wantA, ⟨⟩⟩ m Q X ⟨progBytes, R, hv, h60, hfit, hm, hQ⟩
  have hretN : Q (0xFFFFFFFF#64, ()) m := hQ _ (Or.inl rfl)
  dsimp only [Func.wp, cpc_bvp_match_l_body]
  c0s; refine wp_jnz_ne_ret hretN fun hwaNe => ?_
  c0call hGet; refine ⟨progBytes, R, hv, h60, hfit, by decide, hm, fun r0 hr0 => ?_⟩
  c0s; refine wp_jnz_eq_ret hretN fun hr0Eq => ?_
  rcases hr0 with ⟨rfl, _⟩ | ⟨h1, h2, h3, h4⟩; · exact absurd hr0Eq.symm hwaNe
  c0call hGet; refine ⟨progBytes, R, hv, h60, hfit, by decide, hm, fun r1 hr1 => ?_⟩
  c0s; rcases hr1 with ⟨rfl, _⟩ | ⟨_, _, _, hr1Eq⟩
  · exact hretN
  · exact hQ r1 (Or.inr ⟨h1, h2, h3, h4.symm.trans (congrArg BitVec.toNat hr0Eq), hr1Eq⟩)

public theorem cpc_bvp_match_r_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec) :
    ∀ xs m Q X, cpcBvpMatchRSpec xs m Q X → Func.wp Γ cpc_bvp_match_r_body xs m Q X := by
  rintro ⟨progPtr, nid, op, w, wantB, ⟨⟩⟩ m Q X ⟨progBytes, R, hv, h60, hfit, hm, hQ⟩
  have hretN : Q (0xFFFFFFFF#64, ()) m := hQ _ (Or.inl rfl)
  dsimp only [Func.wp, cpc_bvp_match_r_body]
  c0s; refine wp_jnz_ne_ret hretN fun hwbNe => ?_
  c0call hGet; refine ⟨progBytes, R, hv, h60, hfit, by decide, hm, fun r1 hr1 => ?_⟩
  c0s; refine wp_jnz_eq_ret hretN fun hr1Eq => ?_
  rcases hr1 with ⟨rfl, _⟩ | ⟨h1, h2, h3, h4⟩; · exact absurd hr1Eq.symm hwbNe
  c0call hGet; refine ⟨progBytes, R, hv, h60, hfit, by decide, hm, fun r0 hr0 => ?_⟩
  c0s; rcases hr0 with ⟨rfl, _⟩ | ⟨_, _, _, hr0Eq⟩
  · exact hretN
  · exact hQ r0 (Or.inr ⟨h1, h2, h3, h4.symm.trans (congrArg BitVec.toNat hr1Eq), hr0Eq⟩)

public theorem cpc_bvp_match_un_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec) :
    ∀ xs m Q X, cpcBvpMatchUnSpec xs m Q X → Func.wp Γ cpc_bvp_match_un_body xs m Q X := by
  rintro ⟨progPtr, nid, op, w, a, ⟨⟩⟩ m Q X ⟨progBytes, R, hv, h60, hfit, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp only [Func.wp, cpc_bvp_match_un_body]
  c0s; refine wp_jnz_ne_ret hret0 fun haNe => ?_
  c0call hGet; refine ⟨progBytes, R, hv, h60, hfit, by decide, hm, fun r0 hr0 => ?_⟩
  c0s; refine wp_jnz_eq_ret hret0 fun hr0Eq => ?_
  c0s; refine hQ 1#64 (Or.inr rfl) fun _ => ?_
  rcases hr0 with ⟨rfl, _⟩ | ⟨h1, h2, h3, h4⟩; · exact absurd hr0Eq.symm haNe
  exact ⟨h1, h2, h3, h4.symm.trans (congrArg BitVec.toNat hr0Eq)⟩

public theorem cpc_bvp_match_bin_wp (Γ : Env)
    (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec) :
    ∀ xs m Q X, cpcBvpMatchBinSpec xs m Q X → Func.wp Γ cpc_bvp_match_bin_body xs m Q X := by
  rintro ⟨progPtr, nid, op, w, a, b, ⟨⟩⟩ m Q X ⟨progBytes, R, hv, h60, hfit, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp only [Func.wp, cpc_bvp_match_bin_body]
  c0s; refine wp_jnz_ne_ret hret0 fun hbNe => ?_
  c0call hML; refine ⟨progBytes, R, hv, h60, hfit, hm, fun r1 hr1 => ?_⟩
  c0s; refine wp_jnz_eq_ret hret0 fun hr1Eq => ?_
  c0s; refine hQ 1#64 (Or.inr rfl) fun _ => ?_
  rcases hr1 with rfl | ⟨h1, h2, h3, h4, h5⟩; · exact absurd hr1Eq.symm hbNe
  exact ⟨h1, h2, h3, h4, h5.symm.trans (congrArg BitVec.toNat hr1Eq)⟩

private theorem cword_off_eq {progBytes : List UInt8} (hv : ValidBVP1 progBytes)
    {cwOff : Val i64} {nw : Nat} (hfit : cwOff.toNat + nw ≤ u32At progBytes 4)
    (jBv : Val i64) (hjLt : jBv.toNat < nw) :
    ((32 : Val i64) + auxRd32 progBytes 8 * (8 : Val i64) +
      (cwOff + jBv) * (4 : Val i64)).toNat =
      4 * (cwordsOff (u32At progBytes 2) + (cwOff.toNat + jBv.toNat)) ∧
    4 * (cwordsOff (u32At progBytes 2) + (cwOff.toNat + jBv.toNat)) + 4 ≤ progBytes.length := by
  obtain ⟨_, _, hnv, _, hnc⟩ := bvp_valid_bounds hv
  have hbase := bvp_cw_base_toNat progBytes
  have hsumLt : cwOff.toNat + jBv.toNat < u32At progBytes 4 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt _) hfit
  have hsum32 : cwOff.toNat + jBv.toNat < 2 ^ 32 := Nat.lt_trans hsumLt hnc
  have h3 : (cwOff + jBv).toNat = cwOff.toNat + jBv.toNat :=
    bv64_add_toNat (Nat.lt_trans hsum32 (by decide))
  have h4 : ((cwOff + jBv) * (4 : Val i64)).toNat = (cwOff.toNat + jBv.toNat) * 4 :=
    u32_mul_toNat h3 hsum32 (by decide)
  have h5lt : 32 + u32At progBytes 2 * 8 + (cwOff.toNat + jBv.toNat) * 4 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add
      (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hnv (by decide)) 32)
      (Nat.mul_lt_mul_of_pos_right hsum32 (by decide))) (by decide)
  refine ⟨?_, ?_⟩
  · rw [bv64_add_toNat (by rw [hbase, h4]; exact h5lt), hbase, h4, cwordsOff,
      Nat.mul_comm _ 8, Nat.mul_comm _ 4]
    simp only [Nat.mul_add, ← Nat.mul_assoc]
  · rw [← hv.total_len, ← Nat.mul_succ]
    refine Nat.mul_le_mul_left 4 ?_
    rw [cwordsOff, ← Nat.add_succ]
    exact Nat.le_trans (Nat.add_le_add_left hsumLt _) (Nat.le_add_right _ _)

public theorem cpc_bvp_check_u32_const_wp (Γ : Env)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec) :
    ∀ xs m Q X, cpcBvpCheckU32ConstSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_u32_const_body xs m Q X := by
  rintro ⟨progPtr, nid, w, lowWord, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hlow32, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨h32, _, _, _, _⟩ := bvp_valid_bounds hp.valid
  dsimp only [Func.wp, cpc_bvp_check_u32_const_body]
  c0s; refine wp_jnz_ne_ret hret0 fun hwNe => ?_; have hwPos := bv64_ne0_pos hwNe
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun cwOff hcw => ?_⟩
  c0s; refine wp_jnz_or_ok hret0 hcw fun ⟨hnid, hop, hwEq, hcwEq⟩ => ?_
  have hw32 : w.toNat < 2 ^ 32 := by rw [← hwEq]; exact u32At_lt progBytes _
  let nw := (w.toNat + 31) / 32
  have hcwFit := bvp_const_cwords_fit hp.valid hnid hop hwEq hcwEq.symm hwPos
  c0s; refine wp_bvp_rd32 hAux32 8 hfit hm rfl rfl (Nat.le_trans (by decide) h32) ?_
  have hnwBv : ((w + (31 : Val i64)) >>> (OfNat.ofNat 5 : Nat)).toNat = nw := bvp_nw_toNat hw32
  have hnwPos : 1 ≤ nw := nw_pos hwPos
  have hnw32 : nw < 2 ^ 32 := bvp_nw_lt32 hw32
  have hc0 := cword_off_eq hp.valid hcwFit 0#64 (show (0#64).toNat < nw from hnwPos)
  have hc0Off : ((32 : Val i64) + auxRd32 progBytes 8 * (8 : Val i64) +
      cwOff * (4 : Val i64)).toNat = 4 * (cwordsOff (u32At progBytes 2) + cwOff.toNat) := by
    rw [congrArg (· * (4 : Val i64)) (BitVec.add_zero cwOff).symm, hc0.1]; rfl
  have hc0Bnd : 4 * (cwordsOff (u32At progBytes 2) + cwOff.toNat) + 4 ≤ progBytes.length := hc0.2
  c0s; refine wp_jnz_split' (fun hnw1B => ?_) (fun hnwNe1B => ?_)
  · have hnw1 : nw = 1 := hnwBv ▸ congrArg BitVec.toNat (jnz_eq_t hnw1B)
    c0s; refine wp_bvp_rd32 hAux32 _ hfit hm rfl hc0Off hc0Bnd ?_
    c0s; refine wp_jnz_eq_ret hret0 fun hgot0Eq => ?_
    c0s; refine hQ 1#64 (Or.inr rfl) fun _ => ⟨hnid, hwPos, fun assign => ?_⟩
    refine bvp_bitVec_of_cwords hp hnid hop hwEq hcwEq.symm hwPos (fun j hj => ?_) assign
    have hj0 := Nat.lt_one_iff.mp (show j < 1 from hnw1 ▸ hj); subst hj0
    dsimp only; rw [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hlow32]
    exact bvp_top_match hlow32 hnw1.symm hgot0Eq
  · have hnwGt1 : 1 < nw := Nat.lt_of_le_of_ne hnwPos fun h =>
      jnz_ne hnwNe1B (BitVec.eq_of_toNat_eq (hnwBv.trans h.symm))
    c0s; refine wp_bvp_rd32 hAux32 _ hfit hm rfl hc0Off hc0Bnd ?_
    c0s; refine wp_jnz_eq_ret hret0 fun hw0EqB => ?_
    have hw0Eq : u32At progBytes (cwordsOff (u32At progBytes 2) + cwOff.toNat) = lowWord.toNat :=
      (bvp_aux_hdr progBytes _).symm.trans (congrArg BitVec.toNat hw0EqB)
    c0s
    apply wp_loop_inv (ts := [i64])
      (fun (jBv, ()) ml => ml = m ∧ 1 ≤ jBv.toNat ∧ jBv.toNat ≤ nw - 1 ∧
        ∀ j, 1 ≤ j → j < jBv.toNat →
          u32At progBytes (cwordsOff (u32At progBytes 2) + (cwOff.toNat + j)) = 0)
      (fun (jBv, ()) _ => (nw - 1) - jBv.toNat)
    · intro Jl hJl; c0s
      exact hJl (1, ()) m ⟨rfl, Nat.le_refl 1, Nat.le_sub_one_of_lt hnwGt1,
        fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1)⟩
    · rintro Jl ⟨jBv, ⟨⟩⟩ ml ⟨hml, hjGe1, hjLe, hjZero⟩ ih
      subst ml; c0s; have hj1Nat := loop_j_add1 hjLe hnw32
      refine wp_jnz_split' (fun hjLtB => ?_) (fun hjEndB => ?_)
      · have hjLt : jBv.toNat + 1 < nw := by
          have := jnz_lt_of_ult_t hjLtB; rwa [hj1Nat, hnwBv] at this
        have hcj := cword_off_eq hp.valid hcwFit jBv (Nat.lt_of_succ_lt hjLt)
        c0s; refine wp_bvp_rd32 hAux32 _ hfit hm rfl hcj.1 hcj.2 ?_
        c0s; refine wp_jnz_eq_ret hret0 fun hj0EqB => ?_
        have hj0Eq :
            u32At progBytes (cwordsOff (u32At progBytes 2) + (cwOff.toNat + jBv.toNat)) = 0 :=
          (bvp_aux_hdr progBytes _).symm.trans (congrArg BitVec.toNat hj0EqB)
        c0s; refine ih (jBv + (1 : Val i64), ()) m (loop_dec hj1Nat hjLt)
          ⟨rfl, hj1Nat ▸ Nat.le_trans hjGe1 (Nat.le_succ _), hj1Nat ▸ Nat.le_sub_one_of_lt hjLt,
            fun j h1 hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hj1Nat ▸ hj) with hlt | rfl
        · exact hjZero j h1 hlt
        · exact hj0Eq
      · have hjEqLast : jBv.toNat = nw - 1 := by
          have := jnz_ge_of_ult_f hjEndB; rw [hj1Nat, hnwBv] at this
          exact Nat.le_antisymm hjLe (Nat.sub_le_of_le_add this)
        let lastBv := ((w + (31 : Val i64)) >>> (OfNat.ofNat 5 : Nat)) - (1 : Val i64)
        have hlastNat : lastBv.toNat = nw - 1 := by
          dsimp only [lastBv]; rw [bv64_sub1 (hnwBv.symm ▸ hnwPos), hnwBv]
        have hcl := cword_off_eq hp.valid hcwFit lastBv
          (by rw [hlastNat]; exact Nat.sub_lt hnwPos (by decide))
        c0s; refine wp_bvp_rd32 hAux32 _ hfit hm rfl hcl.1 hcl.2 ?_
        c0s; refine wp_jnz_eq_ret hret0 fun htop0 => ?_
        c0s; refine hQ 1#64 (Or.inr rfl) fun _ => ⟨hnid, hwPos, fun assign => ?_⟩
        refine bvp_bitVec_of_cwords hp hnid hop hwEq hcwEq.symm hwPos (fun j hj => ?_) assign
        dsimp only
        by_cases hj0 : j = 0
        · subst hj0
          simp only [show ¬ (0 + 1 = (w.toNat + 31) / 32) from Nat.ne_of_lt hnwGt1, false_and,
            ↓reduceIte, Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
            Nat.mod_eq_of_lt hlow32, hw0Eq]
        · have hjPos := Nat.pos_of_ne_zero hj0
          rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlow32
            (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right 32 hjPos))),
            show (0 : Nat) % 2 ^ 32 = 0 from rfl]
          by_cases hjLast : j + 1 = (w.toNat + 31) / 32
          · have hjEq : j = lastBv.toNat := hlastNat.symm ▸ Nat.eq_sub_of_add_eq hjLast
            rw [hjEq]
            exact bvp_top_match (exp := (0 : Val i64)) (by decide) (hjEq ▸ hjLast)
              (htop0.trans BitVec.zero_and.symm)
          · rw [ite_eq_right fun h => hjLast h.1]
            exact hjZero j hjPos
              (hjEqLast.symm ▸ Nat.lt_sub_of_add_lt (Nat.lt_of_le_of_ne hj hjLast))

public theorem cpc_bvp_check_const_special_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hC32 : Γ.Has "cpc_bvp_check_u32_const" cpcBvpCheckU32ConstSpec) :
    ∀ xs m Q X, cpcBvpCheckConstSpecialSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_const_special_body xs m Q X := by
  rintro ⟨progPtr, nid, w, isIm, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp only [Func.wp, cpc_bvp_check_const_special_body]
  c0s; refine wp_jnz_ne_ret hret0 fun hwNe => ?_; have hwPos := bv64_ne0_pos hwNe
  c0s; refine wp_jnz_split' (fun him0B => ?_) (fun himNeB => ?_)
  · have him0 : isIm = 0#64 := jnz_eq_t him0B
    c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun z hz => ?_⟩
    c0s; refine wp_jnz_or_ok hret0 hz fun ⟨hnid, hop, hwEq, hzEq⟩ => ?_
    c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, by decide, hm,
      fun rc hrc hok => ?_⟩
    c0s; refine hQ rc hrc fun h1 => ⟨hnid, hwPos, fun assign => ?_⟩
    simp only [him0, ↓reduceIte]
    have hnot := (bvpEvalBv_un hp hnid hop hwEq hzEq.symm rfl ((hok h1).2.2 assign)).1 rfl
    change BvpEvalBv nodes assign nid.toNat w.toNat (~~~0#w.toNat) at hnot
    rwa [bv_allOnes_eq_not_zero] at hnot
  · have himNe : isIm ≠ 0#64 := jnz_ne himNeB
    c0s; refine wp_jnz_split' (fun hw1B => ?_) (fun hwNe1B => ?_)
    · have hw1 : w = 1#64 := jnz_eq_t hw1B
      c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, by decide, hm,
        fun rc hrc hok => ?_⟩
      c0s; refine hQ rc hrc fun h1 => ⟨(hok h1).1, hwPos, fun assign => ?_⟩
      subst hw1; simp only [himNe, ↓reduceIte]
      simpa [show BitVec.intMin 1 = 1#1 from rfl] using (hok h1).2.2 assign
    · have hwGt1 : 1 < w.toNat := Nat.lt_of_le_of_ne hwPos fun h =>
        jnz_ne hwNe1B (BitVec.eq_of_toNat_eq h.symm)
      c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun hi hhi => ?_⟩
      c0s; refine wp_jnz_or_ok hret0 hhi fun ⟨hnid, hop, hwEq, hhiEq⟩ => ?_
      c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun lo hlo => ?_⟩
      c0s; refine wp_jnz_or_ok hret0 hlo fun ⟨_, _, _, hloEq⟩ => ?_
      c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, by decide, hm,
        fun rc1 hrc1 hok1 => ?_⟩
      c0s; refine wp_jnz_ne_ret hret0 fun hrc1Ne => ?_
      have hrc1_1 : rc1 = 1#64 := hrc1.resolve_left hrc1Ne
      c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, by decide, hm,
        fun rc2 hrc2 hok2 => ?_⟩
      c0s; refine hQ rc2 hrc2 fun h2 => ⟨hnid, hwPos, fun assign => ?_⟩
      simp only [himNe, ↓reduceIte]
      have hlo0 : BvpEvalBv nodes assign lo.toNat (w.toNat - 1) 0#(w.toNat - 1) := by
        have h0 := (hok2 h2).2.2 assign; rwa [bv64_sub1 hwPos] at h0
      have hsplit : w.toNat = 1 + (w.toNat - 1) := (Nat.add_sub_cancel' hwPos).symm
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
  dsimp only [Func.wp, cpc_art_limb_word32_body]
  have hlidx : (j >>> (OfNat.ofNat 1 : Nat)).toNat = j.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  c0s; refine wp_jnz_split'
    (fun hgeB => by
      c0s; apply hQ; rw [limbsToNat_word32]
      simp [Nat.not_lt_of_ge (by have := jnz_ge_of_ule_t hgeB; rwa [hlidx, ← hlen] at this)])
    (fun hltB => ?_)
  have hlt : j.toNat / 2 < limbs.length := by
    have := jnz_lt_of_ule_f hltB; rwa [hlidx, ← hlen] at this
  have hlimbBnd : byteOff + 8 * (j >>> (OfNat.ofNat 1 : Nat)).toNat + 8 ≤ bs.length := by
    rw [hlidx, Nat.add_assoc, ← Nat.mul_succ]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hlt) byteOff) hbnd
  c0call hRd64; refine ⟨base, bs, byteOff, R, hlb, hfit, hlimbBnd, hm, ?_⟩
  c0s; apply hQ; rw [limbsToNat_word32, ite_eq_left hlt]
  have hpar : (j &&& (1 : Val i64)).toNat = j.toNat % 2 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod j.toNat 1
  have hp2 : j.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  have hsh : (((j &&& (1 : Val i64)) <<< (OfNat.ofNat 5 : Nat)).toNat % 64) =
      (j.toNat % 2) * 32 := by
    rw [BitVec.toNat_shiftLeft, hpar, Nat.shiftLeft_eq]
    have hlt64 : j.toNat % 2 * 32 < 64 := Nat.mul_lt_mul_of_pos_right hp2 (by decide)
    change (j.toNat % 2 * 32 % 2 ^ 64) % 64 = (j.toNat % 2) * 32
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt64 (by decide)), Nat.mod_eq_of_lt hlt64]
  rw [BitVec.toNat_and, show (0xFFFFFFFF : Val i64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, hsh, Nat.shiftRight_eq_div_pow,
    show (u64AtByteOff bs byteOff (j >>> (OfNat.ofNat 1 : Nat)).toNat).toNat =
      (limbs.getD (j.toNat / 2) 0).toNat by rw [hlidx, hget _ hlt]; rfl]
  by_cases hev : j.toNat % 2 = 0
  · simp [hev]
  · simp only [Nat.le_antisymm (Nat.le_of_lt_succ hp2) (Nat.pos_of_ne_zero hev), Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (limbs.getD (j.toNat / 2) 0).toNat_lt)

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
  dsimp only [Func.wp, cpc_bvp_check_limbs_const_body]
  c0s; refine wp_jnz_ne_ret hret0 fun hwNe => ?_; have hwPos := bv64_ne0_pos hwNe
  c0call hGet; refine ⟨progBytes, R₂, hp.valid, h60, hpFit, by decide, hm₂, fun cwOff hcw => ?_⟩
  c0s; refine wp_jnz_or_ok hret0 hcw fun ⟨hnid, hop, hwEq, hcwEq⟩ => ?_
  have hw32 : w.toNat < 2 ^ 32 := by rw [← hwEq]; exact u32At_lt progBytes _
  let nw := (w.toNat + 31) / 32
  let target := limbsToNat limbs
  have hcwFit := bvp_const_cwords_fit hp.valid hnid hop hwEq hcwEq.symm hwPos
  c0s; refine wp_bvp_rd32 hAux32 8 hpFit hm₂ rfl rfl (Nat.le_trans (by decide) h32) ?_
  have hnwBv : ((w + (31 : Val i64)) >>> (OfNat.ofNat 5 : Nat)).toNat = nw := bvp_nw_toNat hw32
  have hnwPos : 1 ≤ nw := nw_pos hwPos
  have hnw32 : nw < 2 ^ 32 := bvp_nw_lt32 hw32
  c0s
  apply wp_loop_inv (ts := [i64])
    (fun (jBv, ()) ml => ml = m ∧ jBv.toNat ≤ nw - 1 ∧
      ∀ j < jBv.toNat,
        u32At progBytes (cwordsOff (u32At progBytes 2) + (cwOff.toNat + j)) =
          (target / 2 ^ (32 * j)) % 2 ^ 32)
    (fun (jBv, ()) _ => (nw - 1) - jBv.toNat)
  · intro Jl hJl; c0s
    exact hJl (0, ()) m ⟨rfl, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  · rintro Jl ⟨jBv, ⟨⟩⟩ ml ⟨hml, hjLe, hjOk⟩ ih
    subst ml; c0s; have hj1Nat := loop_j_add1 hjLe hnw32
    refine wp_jnz_split' (fun hjLtB => ?_) (fun hjEndB => ?_)
    · have hjLt : jBv.toNat + 1 < nw := by
        have := jnz_lt_of_ult_t hjLtB; rwa [hj1Nat, hnwBv] at this
      c0call hW32
      refine ⟨base, bs, byteOff, limbs, R₁, hlb, hlen, hbsFit, hbnd, hget, hm₁,
        fun expBv hexp => ?_⟩
      have hcj := cword_off_eq hp.valid hcwFit jBv (Nat.lt_of_succ_lt hjLt)
      c0s; refine wp_bvp_rd32 hAux32 _ hpFit hm₂ rfl hcj.1 hcj.2 ?_
      c0s; refine wp_jnz_eq_ret hret0 fun hgeEqB => ?_
      have hgeEq : u32At progBytes (cwordsOff (u32At progBytes 2) + (cwOff.toNat + jBv.toNat)) =
          (target / 2 ^ (32 * jBv.toNat)) % 2 ^ 32 :=
        (bvp_aux_hdr progBytes _).symm.trans ((congrArg BitVec.toNat hgeEqB).trans hexp)
      c0s; refine ih (jBv + (1 : Val i64), ()) m (loop_dec hj1Nat hjLt)
        ⟨rfl, hj1Nat ▸ Nat.le_sub_one_of_lt hjLt, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hj1Nat ▸ hj) with hlt | rfl
      · exact hjOk j hlt
      · exact hgeEq
    · have hjEqLast : jBv.toNat = nw - 1 := by
        have := jnz_ge_of_ult_f hjEndB; rw [hj1Nat, hnwBv] at this
        exact Nat.le_antisymm hjLe (Nat.sub_le_of_le_add this)
      let lastBv := ((w + (31 : Val i64)) >>> (OfNat.ofNat 5 : Nat)) - (1 : Val i64)
      have hlastNat : lastBv.toNat = nw - 1 := by
        dsimp only [lastBv]; rw [bv64_sub1 (hnwBv.symm ▸ hnwPos), hnwBv]
      c0call hW32
      refine ⟨base, bs, byteOff, limbs, R₁, hlb, hlen, hbsFit, hbnd, hget, hm₁,
        fun expTop hexpTop => ?_⟩
      have hcl := cword_off_eq hp.valid hcwFit lastBv
        (by rw [hlastNat]; exact Nat.sub_lt hnwPos (by decide))
      c0s; refine wp_bvp_rd32 hAux32 _ hpFit hm₂ rfl hcl.1 hcl.2 ?_
      c0s; refine wp_jnz_eq_ret hret0 fun htopEq => ?_
      c0s; refine hQ 1#64 (Or.inr rfl) fun _ => ⟨hwPos, fun assign => ?_⟩
      refine bvp_bitVec_of_cwords hp hnid hop hwEq hcwEq.symm hwPos (fun j hj => ?_) assign
      dsimp only
      by_cases hjLast : j + 1 = (w.toNat + 31) / 32
      · have hjEq : j = lastBv.toNat := hlastNat.symm ▸ Nat.eq_sub_of_add_eq hjLast
        rw [hjEq, ← hexpTop]
        exact bvp_top_match (hexpTop.symm ▸ Nat.mod_lt _ (by decide)) (hjEq ▸ hjLast) htopEq
      · rw [ite_eq_right fun h => hjLast h.1]
        exact hjOk j (hjEqLast.symm ▸ Nat.lt_sub_of_add_lt (Nat.lt_of_le_of_ne hj hjLast))

public theorem cpc_bvp_check_neg_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hMU : Γ.Has "cpc_bvp_match_un" cpcBvpMatchUnSpec)
    (hC32 : Γ.Has "cpc_bvp_check_u32_const" cpcBvpCheckU32ConstSpec) :
    ∀ xs m Q X, cpcBvpCheckNegSpec xs m Q X → Func.wp Γ cpc_bvp_check_neg_body xs m Q X := by
  rintro ⟨progPtr, nid, w, x, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp only [Func.wp, cpc_bvp_check_neg_body]
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun nx hnx => ?_⟩
  c0s; refine wp_jnz_or_ok hret0 hnx fun ⟨hnid, hop, hwEq, hnxEq⟩ => ?_
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun one hone => ?_⟩
  c0s; refine wp_jnz_or_ok hret0 hone fun ⟨_, _, _, honeEq⟩ => ?_
  c0call hMU; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun rc1 hrc1 hok1 => ?_⟩
  c0s; refine wp_jnz_ne_ret hret0 fun hrc1Ne => ?_
  obtain ⟨hnxLt, hnxOp, hnxW, hnxA⟩ := hok1 (hrc1.resolve_left hrc1Ne)
  c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, by decide, hm,
    fun rc2 hrc2 hok2 => ?_⟩
  c0s; refine hQ rc2 hrc2 fun h2 => ⟨hnid, (hok2 h2).2.1, fun assign vx hvx => ?_⟩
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
  dsimp only [Func.wp, cpc_bvp_check_ext_body]
  c0s; refine wp_jnz_split' (fun hk0B => ?_) (fun hkNe0B => ?_)
  · have hk0 : kBv.toNat = 0 := congrArg BitVec.toNat (jnz_eq_t hk0B)
    c0s; refine wp_jnz_eq_ret hret0 fun hnxEq => ?_
    c0s; refine hQ 1#64 (Or.inr rfl) fun _ assign vx hvx => ?_
    subst hnxEq; change BvpEvalBv nodes assign nid.toNat (xw.toNat + kBv.toNat) _
    cases ((kAndSgn &&& 1#64) != 0#64) <;>
      (revert hvx; generalize kBv.toNat = kN at hk0; subst hk0
       intro hvx; simpa [Nat.add_zero, BitVec.setWidth_eq, BitVec.signExtend_eq] using hvx)
  · have hkPos : 0 < kBv.toNat := bv64_ne0_pos (jnz_ne hkNe0B)
    c0s; refine wp_jnz_ret hret0 fun _ => ?_
    have haddW : (xw + kBv).toNat = xw.toNat + kBv.toNat :=
      bv64_add_toNat (Nat.lt_trans hsum60 (by decide))
    c0call hMR; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun hi hhi => ?_⟩
    c0s; refine wp_jnz_or_ok' hret0 hhi fun ⟨hnid, hop, hwEq, hxbEq, hhiEq⟩ => ?_
    rw [haddW] at hwEq
    c0s; refine wp_jnz_split' (fun hsgn0B => ?_) (fun hsgn1B => ?_)
    · have hsgn0 : sgnBv = 0#64 := jnz_eq_t hsgn0B
      c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, by decide, hm,
        fun rc hrc hok => ?_⟩
      c0s; refine hQ rc hrc fun h1 assign vx hvx => ?_
      have hsF : ((kAndSgn &&& 1#64) != 0#64) = false := by
        change (sgnBv != 0#64) = false; simp [hsgn0]
      simp only [hsF, Bool.false_eq_true, ↓reduceIte]
      have happ := bvpEvalBv_append hp hnid hop hwEq hhiEq.symm hxbEq
        (Nat.add_comm xw.toNat kBv.toNat) ((hok h1).2.2 assign) hvx
      change BvpEvalBv nodes assign nid.toNat (xw.toNat + kBv.toNat)
        ((Nat.add_comm kBv.toNat xw.toNat) ▸ (0#kBv.toNat ++ vx)) at happ
      rwa [bv_zeroExtend_eq_append] at happ
    · have hsT : ((kAndSgn &&& 1#64) != 0#64) = true := bne_iff_ne.mpr (jnz_ne hsgn1B)
      have finishSe (hhiEv : ∀ assign (vx : BitVec xw.toNat),
          BvpEvalBv nodes assign x.toNat xw.toNat vx →
          BvpEvalBv nodes assign hi.toNat kBv.toNat ((Nat.one_mul kBv.toNat).symm ▸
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
      have msb1 (v : Val i64) (hxw1 : xw = 1#64) (hvxEq : v = x) (assign : BVExpr.Assignment)
          (vx : BitVec xw.toNat) (hvx : BvpEvalBv nodes assign x.toNat xw.toNat vx) :
          BvpEvalBv nodes assign v.toNat 1 (BitVec.extractLsb' (xw.toNat - 1) 1 vx) := by
        rw [hvxEq]; revert vx hvx; rw [show xw.toNat = 1 from congrArg BitVec.toNat hxw1]
        intro vx hvx; rwa [Nat.sub_self, bv1_extract0]
      c0s; refine wp_jnz_split' (fun hk1B => ?_) (fun _ => ?_)
      · have hk1N : kBv.toNat = 1 := congrArg BitVec.toNat (jnz_eq_t hk1B)
        c0s; refine wp_jnz_split' (fun hxw1B => ?_) (fun _ => ?_)
        · c0s; refine wp_jnz_eq_ret hret0 fun hhxEq => ?_
          c0s; refine hQ 1#64 (Or.inr rfl) fun _ => finishSe fun assign vx hvx => ?_
          have h1 := msb1 hi (jnz_eq_t hxw1B) hhxEq assign vx hvx
          revert h1; rw [hk1N]; intro h1; rwa [bv1_rep1]
        · c0call hMB; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun rc hrc hok => ?_⟩
          c0s; refine hQ rc hrc fun h1 => finishSe fun assign vx hvx => ?_
          obtain ⟨hhiLt, hhiOp, hhiW, hhiLo, hhiA⟩ := hok h1
          have hex := bvpEvalBv_extract hp hhiLt hhiOp hhiW (bv64_sub1 hxwPos ▸ hhiLo) hhiA hvx
          revert hex; rw [hk1N]; intro hex; rwa [bv1_rep1]
      · c0call hMR; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun sb hsb => ?_⟩
        c0s; refine wp_jnz_or_ok' hret0 hsb fun ⟨hhiLt, hhiOp, hhiW, hhiK, hsbEq⟩ => ?_
        c0s; refine wp_jnz_split' (fun hxw1B => ?_) (fun _ => ?_)
        · c0s; refine wp_jnz_eq_ret hret0 fun hsxEq => ?_
          c0s; refine hQ 1#64 (Or.inr rfl) fun _ => finishSe fun assign vx hvx =>
            bvpEvalBv_replicate hp hhiLt hhiOp hhiW hsbEq.symm hhiK (Nat.one_mul kBv.toNat).symm
              (msb1 sb (jnz_eq_t hxw1B) hsxEq assign vx hvx)
        · c0call hMB; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun rc hrc hok => ?_⟩
          c0s; refine hQ rc hrc fun h1 => finishSe fun assign vx hvx => ?_
          obtain ⟨hsbLt, hsbOp, hsbW, hsbLo, hsbA⟩ := hok h1
          exact bvpEvalBv_replicate hp hhiLt hhiOp hhiW hsbEq.symm hhiK
            (Nat.one_mul kBv.toNat).symm
            (bvpEvalBv_extract hp hsbLt hsbOp hsbW (bv64_sub1 hxwPos ▸ hsbLo) hsbA hvx)

public theorem cpc_bvp_check_is_zero_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec)
    (hNeg : Γ.Has "cpc_bvp_check_neg" cpcBvpCheckNegSpec) :
    ∀ xs m Q X, cpcBvpCheckIsZeroSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_is_zero_body xs m Q X := by
  rintro ⟨progPtr, nid, w, x, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp only [Func.wp, cpc_bvp_check_is_zero_body]
  c0s; refine wp_jnz_ne_ret hret0 fun hwNe => ?_; have hwPos := bv64_ne0_pos hwNe
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun nz hnz => ?_⟩
  c0s; refine wp_jnz_or_ok hret0 hnz fun ⟨hnid, hop, hw1Eq, hnzEq⟩ => ?_
  have ofBool_eq {n : Nat} (v : BitVec n) :
      BitVec.ofBool (v == 0#n) = (if v == 0#n then 1#1 else 0#1) := by cases (v == 0#n) <;> rfl
  c0s; refine wp_jnz_split' (fun hw1B => ?_) (fun _ => ?_)
  · have hw1 : w = 1#64 := jnz_eq_t hw1B
    c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun nx1 hnx1 => ?_⟩
    c0s; refine wp_jnz_or_ok' hret0 hnx1 fun ⟨hnzLt, hnzOp, hnzW, hnzA, hnx1Eq⟩ => ?_
    c0call hNeg; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
      fun rc hrc hok => ?_⟩
    c0s; refine hQ rc hrc fun h1 => ⟨hnid, hwPos, fun assign vx hvx => ?_⟩
    have hw1N : w.toNat = 1 := congrArg BitVec.toNat hw1
    revert vx hvx; rw [hw1N]; intro vx hvx
    have hor :=
      (bvpEvalBv_bin hp hnzLt hnzOp hnzW hnzA hnx1Eq.symm hvx ((hok h1).2.2 assign vx hvx)).2.1 rfl
    have hnot := (bvpEvalBv_un hp hnid hop hw1Eq hnzEq.symm rfl hor).1 rfl
    change BvpEvalBv nodes assign nid.toNat 1 (~~~(vx ||| -vx)) at hnot
    have hext1 : ~~~(vx ||| -vx) = ~~~(BitVec.extractLsb' (1 - 1) 1 (vx ||| -vx)) := by
      rw [Nat.sub_self, bv1_extract0]
    rw [hext1, bv_is_zero_bv1 (by decide) vx, ofBool_eq] at hnot; exact hnot
  · c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun od hod => ?_⟩
    c0s; refine wp_jnz_or_ok' hret0 hod fun ⟨hnzLt, hnzOp, hnzW, hnzLo, hodEq⟩ => ?_
    rw [bv64_sub1 hwPos] at hnzLo
    c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun nx hnx => ?_⟩
    c0s; refine wp_jnz_or_ok' hret0 hnx fun ⟨hodLt, hodOp, hodW, hodA, hnxEq⟩ => ?_
    c0call hNeg; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
      fun rc hrc hok => ?_⟩
    c0s; refine hQ rc hrc fun h1 => ⟨hnid, hwPos, fun assign vx hvx => ?_⟩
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
  constructor <;> intro hm <;> fperm hm

public theorem u16_eq_of_bv32 {u want : UInt16} {raw : BitVec 32}
    (hop : raw = BitVec.ofNat 32 u.toNat) {v : BitVec 32}
    (hv : raw = v) (hw : v.toNat = want.toNat) : u = want := by
  have hu : u.toNat < 2 ^ 32 := Nat.lt_trans u.toNat_lt (by decide)
  have hn := congrArg BitVec.toNat (hop.symm.trans hv)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu, hw] at hn
  exact UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)

private theorem arity_of_toUInt16 (a : ArityCode) : ArityCode.ofUInt16? a.toUInt16 = some a := by
  cases a <;> rfl

public theorem arity_eq_of_bv32 {ar want : ArityCode} {raw : BitVec 32}
    (har : raw = BitVec.ofNat 32 ar.toUInt16.toNat) {v : BitVec 32}
    (hv : raw = v) (hw : v.toNat = want.toUInt16.toNat) : ar = want :=
  Option.some.inj <| (arity_of_toUInt16 ar).symm.trans <|
    (congrArg ArityCode.ofUInt16? (u16_eq_of_bv32 har hv hw)).trans (arity_of_toUInt16 want)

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
  have hw32 : w < 2 ^ 32 := Nat.lt_trans hbnd.2 (by decide)
  rw [hs] at hsp
  have h1 : sp = ((3#64 <<< 32) ||| BitVec.ofNat 64 w) :=
    (hsp.2.2.2.1 w hw32).mpr ⟨hbnd.1, hbnd.2, rfl⟩
  have htag : (sp >>> (OfNat.ofNat 32 : Nat)) = (3 : Val i64) := by
    change (sp >>> 32) = 3#64
    rw [h1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases hlt : i < 32
    · have h64 : 32 + i < 64 := Nat.add_lt_add_left hlt 32
      have hwF : w.testBit (32 + i) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw32
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 32 i)))
      simp [h64, Nat.not_lt_of_ge (Nat.le_add_right 32 i), hwF]; exact fun _ => hi
    · have hge32 : 32 ≤ i := Nat.le_of_not_lt hlt
      have hge : ¬ (32 + i < 64) := Nat.not_lt_of_ge (Nat.add_le_add_left hge32 32)
      have h3F : (3 : Nat).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 32)
          (Nat.pow_le_pow_right (by decide) hge32))
      simp [hge, h3F]
  obtain ⟨w', _, _, heq, hlo⟩ := hsp.2.2.2.2.1.mp htag
  injection heq with hweq; subst hweq
  exact ⟨hbnd.1, hbnd.2, htag, (spack_low32_eq sp).trans hlo⟩

public theorem spack_bv_tag_inv {s : SmtSort} {sp : Val i64}
    (hsp : SortPackMatches s sp) (htag : (sp >>> (OfNat.ofNat 32 : Nat)) = (3 : Val i64)) :
    ∃ w, 0 < w ∧ w < 2 ^ 28 ∧ s = .bv w ∧ (sp &&& (0xFFFFFFFF : Val i64)).toNat = w := by
  obtain ⟨w, h1, h2, hs, hlo⟩ := hsp.2.2.2.2.1.mp htag
  exact ⟨w, h1, h2, hs, (spack_low32_eq sp).trans hlo⟩

private theorem sep_pull_st {A B W X1 X2 X3 X4 F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (W ⋆ X1 ⋆ X2 ⋆ X3 ⋆ X4) ⋆ F) m) : ∃ R, (W ⋆ R) m :=
  ⟨A ⋆ B ⋆ X1 ⋆ X2 ⋆ X3 ⋆ X4 ⋆ F, by fperm h⟩

private theorem sep_pack_dag {A B C F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ F) m) : ∃ R, (A ⋆ B ⋆ R) m :=
  ⟨C ⋆ F, by fperm h⟩

private theorem rawDagCtx_hdrs {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) :
    p.header = (probHdrAt in0).toWire ∧ c.header = (certHdrAt cert).toWire ∧
    p.nodes.size = p.header.nNodes.toNat ∧ p.lits.size = p.header.nLit.toNat ∧
    c.nodesX.size = c.header.nNodesX.toNat ∧ c.litsX.size = c.header.nLitX.toNat ∧
    allNodes.size = (⟨p, c⟩ : DagView).nNodes ∧
    (∀ nid < allNodes.size,
      (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧
      SortPackMatches ((⟨p, c⟩ : DagView).nodeSortExt nid) (rawNodeSpack in0 cert nid)) := by
  have h := rawDagCtx_inv hctx
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun nid hn => ⟨(h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 nid hn).1,
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 nid hn).2.2⟩⟩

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
  have hh := rawDagCtx_hdrs hctx
  have hdag : RawDagFramed true in0Ptr in0 certPtr cert := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  have hnb : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; dsimp only [DagView.nNodes]
    simp only [↓reduceIte, ← hh.1, ← hh.2.1, hh.2.2.1, hh.2.2.2.2.1]
  have htotLt : d.nNodes < noneId.toNat := by
    dsimp only [DagView.nNodes]
    rw [hh.2.2.1, hh.2.2.2.2.1, hh.1, hh.2.1]; exact hdagC.2.2.2.2
  have hmUnp := hmFull; rw [cpcWorkAt_eq] at hmUnp
  refine ⟨hdag, hnb, htotLt, by rw [hstEq]; rfl, by rw [hstEq]; rfl, ?_, sep_pull_st hmUnp,
    sep_pack_dag hmFull, fun nid hnid => hh.2.2.2.2.2.2.2 nid (hh.2.2.2.2.2.2.1.symm ▸ hnid)⟩
  rw [hstEq]; dsimp only [mkExpectedCpcState, DagView.nNodes]; rw [hh.2.2.1, hh.2.2.2.2.1]

private theorem array_getElem_congr {α : Type} {a b : Array α} (h : a = b)
    {i : Nat} (hi : i < a.size) : a[i]'hi = b[i]'(h ▸ hi) := by
  subst h; rfl

private theorem natLit_of_vnr_lit {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo}
    {wnr : NodeRec} {info : ValidNodeInfo} {limbs : List UInt64}
    (hv0 : validateNodeRec? pool lits sorts syms pref wnr = some info)
    (harL : wnr.ar = .literal) (hopP : wnr.op = NodeOp.intPos.toUInt16)
    (hex : extractLitLimbs? lits wnr.a0.toNat wnr.a1.toNat = some limbs) :
    info.natLit? = some (limbsToNat limbs) := by
  obtain ⟨_, op', limbs', hop', _, hex', _, _, hcases⟩ := Wire.validateNodeRec?_lit_inv hv0 harL
  have hopEq' : op' = .intPos := Option.some.inj (hop'.symm.trans (by rw [hopP]; rfl))
  subst hopEq'; cases Option.some.inj (hex'.symm.trans hex)
  rcases hcases with ⟨_, _, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
  · exact h
  all_goals cases h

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
  have hh := rawDagCtx_hdrs hctx
  have hpHdr := hh.1; have hcHdr := hh.2.1; have hnP := hh.2.2.1
  obtain ⟨wnr, hwnr⟩ : ∃ wnr, (⟨p, c⟩ : DagView).nodeRec? nid = some wnr := by
    unfold DagView.nodeRec?
    by_cases h1 : nid < p.nodes.size
    · exact ⟨p.nodes[nid], by simp [h1]⟩
    · exact ⟨c.nodesX[nid - p.nodes.size]'(Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) hnid),
        by simp [h1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) hnid]⟩
  have hnb := nodeRec_bounds_of_rawDagCtx hctx hnid hwnr
  have ha0Eq := hnb.2.2.2.2.1; have ha1Eq := hnb.2.2.2.2.2.1
  have hopEq := hnb.2.2.2.2.2.2.2.1; have harEq := hnb.2.2.2.2.2.2.2.2.1
  have hlitB := hnb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnnEq : (probHdrAt in0).toWire.nNodes.toNat = p.nodes.size := by rw [hnP, hpHdr]
  refine ⟨fun har4 _ ha1_1 => ?_, fun hltBig => ?_⟩
  · have hle := hlitB (arity_eq_of_bv32 harEq har4 rfl)
    have hnLitEq : (rawLocalPoolLit (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
        in0 cert).2.2.2.2 = ((⟨p, c⟩ : DagView).litsForNode nid).size := by
      rw [hnnEq]; unfold rawLocalPoolLit DagView.litsForNode
      by_cases hlt : nid < p.nodes.size
      · rw [decide_eq_false (Nat.not_le_of_gt hlt), ite_eq_left hlt]; simp [← hpHdr, ← hh.2.2.2.1]
      · rw [decide_eq_true (Nat.le_of_not_lt hlt), ite_eq_right hlt]
        simp [← hcHdr, ← hh.2.2.2.2.2.1]
    have ha1N : wnr.a1.toNat = 1 := by rw [← UInt32.toNat_toBitVec, ← ha1Eq, ha1_1]; rfl
    rw [hnLitEq, ha0Eq, UInt32.toNat_toBitVec]; exact ha1N ▸ hle
  · unfold rawNodeNatLitCode at hltBig ⊢; dsimp only at hltBig ⊢
    by_cases hbad : (((rawNodeRec in0 cert nid).op_ar >>> 16 != 4#32) ||
        ((rawNodeRec in0 cert nid).op_ar &&& 0xFFFF#32 != 0x0004#32)) = true
    · rw [ite_eq_left hbad] at hltBig; exact absurd hltBig (by decide)
    rw [ite_eq_right hbad] at hltBig ⊢
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at hbad
    have harL : wnr.ar = .literal := arity_eq_of_bv32 harEq hbad.1 rfl
    have hopP : wnr.op = NodeOp.intPos.toUInt16 := u16_eq_of_bv32 hopEq hbad.2 rfl
    have hle := hlitB harL
    obtain ⟨limbs, hex, hlen, hget⟩ :=
      extractLitLimbs?_of_le ((⟨p, c⟩ : DagView).litsForNode nid) wnr.a1.toNat wnr.a0.toNat hle
    have hnatLimbs : (⟨p, c⟩ : DagView).natLitAt? nid = some (limbsToNat limbs) := by
      have hvt := hctx.2.2.2.1
      cases wfMode with
      | qfBasic =>
        obtain ⟨r', info, hs⟩ := (⟨p, c⟩ : DagView).allNodes_node_spec hvt hnid
        cases Option.some.inj (hs.1.symm.trans hwnr)
        obtain ⟨pref, hpf⟩ := hs.2.2.2.2; have hrec := hpf.2.2; rw [← hs.2.2.2.1]
        by_cases hp : nid < p.nodes.size
        · rw [ite_eq_left hp] at hrec; obtain ⟨_, _, hps⟩ := hrec
          exact natLit_of_vnr_lit hps.2.2.2 harL hopP
            (by rw [DagView.litsForNode, ite_eq_left hp] at hex; exact hex)
        · rw [ite_eq_right hp] at hrec
          exact natLit_of_vnr_lit hrec harL hopP
            (by rw [DagView.litsForNode, ite_eq_right hp] at hex; exact hex)
      | fullDtQuant =>
        obtain ⟨r', info, _, _, _, _, hf⟩ := allNodes_full_local_spec hvt hnid
        cases Option.some.inj (hf.1.symm.trans hwnr); rw [← hf.2.2.2.1]
        exact natLit_of_vnr_lit
          (validateNodeRec?_of_mode_nonDt hf.2.2.2.2.2.2.2.2 (Or.inr (Or.inr (Or.inl harL))))
          harL hopP hex
    rw [hnatLimbs]; congr 1
    by_cases ha1_0 : (rawNodeRec in0 cert nid).a1 = 0#32
    · rw [ite_eq_left ha1_0]
      have h0 : limbs.length = 0 := by
        rw [hlen, ← UInt32.toNat_toBitVec, ← ha1Eq, ha1_0]; rfl
      cases limbs with | nil => rfl | cons _ _ => cases h0
    · rw [ite_eq_right ha1_0] at hltBig ⊢
      by_cases hgt1 : 1 < (rawNodeRec in0 cert nid).a1.toNat
      · rw [ite_eq_left hgt1] at hltBig; exact absurd hltBig (by decide)
      · rw [ite_eq_right hgt1] at hltBig ⊢
        have ha1_1 : wnr.a1.toNat = 1 :=
          Nat.le_antisymm (Nat.le_of_not_lt (by rw [ha1Eq] at hgt1; exact hgt1))
            (Nat.pos_of_ne_zero fun hz => ha1_0 (ha1Eq.trans (BitVec.eq_of_toNat_eq hz)))
        have hlen1 : limbs.length = 1 := hlen.trans ha1_1
        cases limbs with
        | nil => cases hlen1
        | cons l0 tl =>
          cases tl with
          | cons _ _ => cases hlen1
          | nil =>
            have hOffLt : wnr.a0.toNat < ((⟨p, c⟩ : DagView).litsForNode nid).size :=
              show wnr.a0.toNat + 1 ≤ _ from ha1_1 ▸ hle
            have hl0 : l0 = ((⟨p, c⟩ : DagView).litsForNode nid)[wnr.a0.toNat]'hOffLt := by
              have hg0 := hget 0 (ha1_1.symm ▸ Nat.zero_lt_one)
              change l0 = ((⟨p, c⟩ : DagView).litsForNode nid).getD (wnr.a0.toNat + 0) 0 at hg0
              rw [Nat.add_zero] at hg0; unfold Array.getD at hg0; rwa [dite_eq_left hOffLt] at hg0
            unfold limbsToNat; unfold limbsToNat; rw [Nat.zero_mul, Nat.add_zero]
            let vRaw := if nid < (probHdrAt in0).toWire.nNodes.toNat then
                u64AtByteOff in0 (probHdrAt in0).toWire.layout.litOff
                  (rawNodeRec in0 cert nid).a0.toNat
              else u64AtByteOff cert (certHdrAt cert).toWire.layout.litXOff
                  (rawNodeRec in0 cert nid).a0.toNat
            change (if 0xFFFFFFFFFFFFFFFE ≤ vRaw.toNat then 0xFFFFFFFFFFFFFFFE#64
              else vRaw).toNat < 0xFFFFFFFFFFFFFFFE at hltBig
            change l0.toNat = (if 0xFFFFFFFFFFFFFFFE ≤ vRaw.toNat then 0xFFFFFFFFFFFFFFFE#64
              else vRaw).toNat
            by_cases hv : 0xFFFFFFFFFFFFFFFE ≤ vRaw.toNat
            · rw [ite_eq_left hv] at hltBig; exact absurd hltBig (by decide)
            · rw [ite_eq_right hv]; dsimp only [vRaw]; rw [hl0, hnnEq, ha0Eq]
              by_cases hlt : nid < p.nodes.size
              · have hlEq : (⟨p, c⟩ : DagView).litsForNode nid = p.lits := ite_eq_left hlt
                rw [ite_eq_left hlt, ← hpHdr, array_getElem_congr hlEq hOffLt,
                  (prob_lit_eq_u64AtByteOff hctx.2.1 (hlEq ▸ hOffLt)).2]; rfl
              · have hlEq : (⟨p, c⟩ : DagView).litsForNode nid = c.litsX := ite_eq_right hlt
                rw [ite_eq_right hlt, ← hcHdr, array_getElem_congr hlEq hOffLt,
                  (cert_litX_eq_u64AtByteOff hctx.2.2.1 (hlEq ▸ hOffLt)).2]; rfl

private theorem pool_u32_bnd {off idx len : Nat} (hmod : off % 4 = 0)
    (hbnd : off + 4 * (idx + 1) ≤ len) :
    off = 4 * (off / 4) ∧ 4 * (off / 4 + idx) + 4 ≤ len := by
  have heq : off = 4 * (off / 4) := by
    have h1 := Nat.div_add_mod off 4; rw [hmod, Nat.add_zero] at h1; exact h1.symm
  exact ⟨heq, by rw [Nat.mul_add, ← heq, Nat.add_assoc, ← Nat.mul_succ]; exact hbnd⟩

private theorem poolForNode_u32_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop} {m : Mem 64}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    {nid idx : Nat} (hidx : idx < ((⟨p, c⟩ : DagView).poolForNode nid).size) :
    ∃ (base : BitVec 64) (bs : List UInt8) (poolW : Nat) (R' : Mem 64 → Prop),
      rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
        in0Ptr certPtr in0 cert = base + BitVec.ofNat 64 (4 * poolW) ∧
      base.toNat + bs.length < 2 ^ 64 ∧ 4 * (poolW + idx) + 4 ≤ bs.length ∧
      (bytes base bs ⋆ R') m ∧
      BitVec.ofNat 32 (u32AtBytes bs (poolW + idx)) =
        (((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx).toBitVec := by
  have hh := rawDagCtx_hdrs hctx
  have hdag := hctx.1; have hcertB := hdag.2.2; simp only [↓reduceIte] at hcertB
  have hnnEq : (probHdrAt in0).toWire.nNodes.toNat = p.nodes.size := by rw [hh.2.2.1, hh.1]
  have bv32_eq (v : Nat) : BitVec.ofNat 32 v = (UInt32.ofNat v).toBitVec :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat'])
  by_cases hlt : nid < p.nodes.size
  · have hpe : (⟨p, c⟩ : DagView).poolForNode nid = p.pool := ite_eq_left hlt
    rcases prob_pool_eq_u32AtBytes hctx.2.1 (hpe ▸ hidx) with ⟨hmod, hbnd, helem⟩
    have hb := pool_u32_bnd hmod hbnd
    refine ⟨in0Ptr, in0, p.header.layout.poolOff / 4, bytes certPtr cert ⋆ R, ?_,
      hdag.2.1, hb.2, by fperm hm, ?_⟩
    · rw [rawLocalPoolBase, decide_eq_false (Nat.not_le_of_gt (hnnEq.symm ▸ hlt))]
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hh.1, ← hb.1]
    · rw [array_getElem_congr hpe hidx, helem]; exact bv32_eq _
  · have hpe : (⟨p, c⟩ : DagView).poolForNode nid = c.poolX := ite_eq_right hlt
    rcases cert_poolX_eq_u32AtBytes hctx.2.2.1 (hpe ▸ hidx) with ⟨hmod, hbnd, helem⟩
    have hb := pool_u32_bnd hmod hbnd
    refine ⟨certPtr, cert, c.header.layout.poolXOff / 4, bytes in0Ptr in0 ⋆ R, ?_,
      hcertB.2.1, hb.2, by fperm hm, ?_⟩
    · rw [rawLocalPoolBase, decide_eq_true (hnnEq.symm ▸ Nat.le_of_not_lt hlt)]
      simp only [↓reduceIte]; rw [← hh.2.1, ← hb.1]
    · rw [array_getElem_congr hpe hidx, helem]; exact bv32_eq _

private theorem le_align8_add {a b : Nat} : a ≤ Wire.align8 (a + b) :=
  Nat.le_trans (Nat.le_add_right a b) (Wire.align8_ge _)

private theorem lit_range_le {litOff a0 a1 n len : Nat} (hle : a0 + a1 ≤ n)
    (hEmpty : litOff ≤ len) (hElem : ∀ i < n, litOff + 8 * (i + 1) ≤ len) :
    litOff + 8 * a0 + 8 * a1 ≤ len := by
  rw [Nat.add_assoc, ← Nat.mul_add]
  cases hsum : a0 + a1 with
  | zero => exact hEmpty
  | succ k => exact hElem k (show k + 1 ≤ n from hsum ▸ hle)

private theorem lit_limb_getD {arr lits : Array UInt64} {bs : List UInt8}
    {litOff a0 a1 m : Nat} {limbs : List UInt64}
    (harr : arr = lits) (hle : a0 + a1 ≤ lits.size) (hlen : limbs.length = a1)
    (hget : ∀ k < a1, limbs.getD k 0 = arr.getD (a0 + k) 0)
    (helem : ∀ i (hi : i < lits.size), lits[i] = UInt64.ofBitVec (u64AtByteOff bs litOff i))
    (hm : m < limbs.length) :
    limbs.getD m 0 = UInt64.ofBitVec (u64AtByteOff bs (litOff + 8 * a0) m) := by
  rw [hlen] at hm; rw [hget m hm, harr]
  have hltM : a0 + m < lits.size := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm _) hle
  unfold Array.getD; rw [dite_eq_left hltM]
  change lits[a0 + m]'hltM = _; rw [helem _ hltM]
  apply congrArg UInt64.ofBitVec; unfold u64AtByteOff; rw [Nat.add_assoc, ← Nat.mul_add]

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
  have hh := rawDagCtx_hdrs hctx
  have hpHdr := hh.1; have hcHdr := hh.2.1; have hnP := hh.2.2.1
  have hdag := hctx.1; have hsp := hctx.2.1; have hdc := hctx.2.2.1
  have hcertB := hdag.2.2; simp only [↓reduceIte] at hcertB
  have hnnEq : (probHdrAt in0).toWire.nNodes.toNat = p.nodes.size := by rw [hnP, hpHdr]
  obtain ⟨limbs, hex, hlen, hget⟩ :=
    extractLitLimbs?_of_le ((⟨p, c⟩ : DagView).litsForNode nid) a1.toNat a0.toNat hle
  have ha0Mul : BitVec.setWidth 64 a0.toBitVec * (8 : Val i64) = BitVec.ofNat 64 (8 * a0.toNat) :=
    BitVec.eq_of_toNat_eq <| (u32_mul_toNat (bv32_setWidth64_toNat a0.toBitVec) a0.toNat_lt
      (by decide)).trans (by
        rw [BitVec.toNat_ofNat, Nat.mul_comm, UInt32.toNat_toBitVec, Nat.mod_eq_of_lt
          (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left a0.toNat_lt (by decide)) (by decide))])
  by_cases hlt : nid < p.nodes.size
  · have hlEq : (⟨p, c⟩ : DagView).litsForNode nid = p.lits := ite_eq_left hlt
    have hleP : a0.toNat + a1.toNat ≤ p.lits.size := hlEq ▸ hle
    rw [ite_eq_left (hnnEq.symm ▸ hlt)]
    have hEmptyP : p.header.layout.litOff ≤ in0.length :=
      Nat.le_trans (Nat.le_trans le_align8_add (Nat.le_trans le_align8_add le_align8_add))
        (Nat.le_trans (Nat.le_add_right _ _) (prob_dt_eq_u32AtBytes hsp).2.1)
    exact ⟨in0Ptr, in0, p.header.layout.litOff + 8 * a0.toNat, limbs, hex,
      by rw [← hpHdr, ha0Mul, BitVec.add_assoc, ← BitVec.ofNat_add], hlen, hdag.2.1,
      hlen ▸ lit_range_le hleP hEmptyP fun i hi => (prob_lit_eq_u64AtByteOff hsp hi).1,
      fun m hm => lit_limb_getD hlEq hleP hlen hget
        (fun i hi => (prob_lit_eq_u64AtByteOff hsp hi).2) hm, Or.inl ⟨rfl, rfl⟩⟩
  · have hlEq : (⟨p, c⟩ : DagView).litsForNode nid = c.litsX := ite_eq_right hlt
    have hleC : a0.toNat + a1.toNat ≤ c.litsX.size := hlEq ▸ hle
    rw [ite_eq_right (hnnEq.symm ▸ hlt)]
    have hEmptyC : c.header.layout.litXOff ≤ cert.length :=
      Nat.le_trans (Nat.le_trans le_align8_add le_align8_add)
        (Nat.le_trans (Nat.le_add_right _ _) (cert_aux_eq_drop_take hdc).2.1)
    exact ⟨certPtr, cert, c.header.layout.litXOff + 8 * a0.toNat, limbs, hex,
      by rw [← hcHdr, ha0Mul, BitVec.add_assoc, ← BitVec.ofNat_add], hlen, hcertB.2.1,
      hlen ▸ lit_range_le hleC hEmptyC fun i hi => (cert_litX_eq_u64AtByteOff hdc hi).1,
      fun m hm => lit_limb_getD hlEq hleC hlen hget
        (fun i hi => (cert_litX_eq_u64AtByteOff hdc hi).2) hm, Or.inr ⟨rfl, rfl⟩⟩

private theorem cpcBufs_of_sep {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) :
    (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
  unfold cpcBufs; rw [ite_eq_left rfl]; fperm hm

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
  have hmB := cpcBufs_of_sep hm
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
  have hmB := cpcBufs_of_sep hm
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
  have hmB := cpcBufs_of_sep hm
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
  obtain ⟨base, bs, poolW, R', hp1, hp2, hp3, hmB, hp4⟩ := poolForNode_u32_props hctx hm hidx
  apply wp_call_of_spec; dsimp only [vals]
  exact hRd32 _ m _ X ⟨base, bs, poolW, R', haBase.trans hp1, hp2, hp3, hmB, by rwa [hp4]⟩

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
  have hmul : (BitVec.setWidth 64 c * (4 : Val i64)).toNat = 4 * c.toNat :=
    (u32_mul_toNat (bv32_setWidth64_toNat c) c.isLt (by decide)).trans (Nat.mul_comm _ 4)
  exact wp_bvp_rd32 hAux32 (4 * c.toNat) hfit hm haPtr (by rw [haOff, hmul])
    (by rw [hlen, ← Nat.mul_succ]; exact Nat.mul_le_mul_left 4 hcLt) hk

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
