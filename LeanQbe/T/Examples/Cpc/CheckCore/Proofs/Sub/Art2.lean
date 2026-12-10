/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Art1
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
# Shared `StepOp.subArt` (`0x0088`) WP Proofs Part 2 (`Cpc.CheckCore.Proofs.Sub.Art2`)

FrameCalc WP soundness proofs (`set_option framecalc.check true`, `<= std3`, `0` sorry,
`0` `maxHeartbeats` overrides) for C0 functions `14..17` in `Cpc.CheckCore.Src.SubArt`:
- `cpc_bvp_check_fold` (`14`)
- `cpc_bvp_check_int_proj` (`15`)
- `cpc_bvp_check_bv_simple` (`16`)
- `cpc_bvp_check_bv_ext` (`17`)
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

/-! ## 1. `ValidBVP1` Child Non-`NONE`, Canonical `ArtDagHom` Witness & Wrappers (`<= std3`) -/

public theorem art_dagView_nodeRec?_of_lt {d : DagView} {nid : Nat} (h : nid < d.nNodes) :
    ∃ nr : NodeRec, d.nodeRec? nid = some nr := by
  cases d with
  | mk p c =>
    dsimp only [DagView.nNodes] at h; unfold DagView.nodeRec?; dsimp only
    by_cases hlt : nid < p.nodes.size
    · exact ⟨p.nodes[nid], by simp [hlt]⟩
    · have hltX : nid - p.nodes.size < c.nodesX.size := by omega
      exact ⟨c.nodesX[nid - p.nodes.size], by simp [hlt, hltX]⟩

public theorem art_wp_join_grp_mem {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Prop)
    (hbody : ∀ xs, P xs → wp Γ Q X (body xs) m)
    (hentry : ∀ J : Cont ts, (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons body .nil) entry) m := by
  dsimp only [wp]; intro ⟨J, ⟨⟩⟩ hc
  exact hentry J fun xs hp => hc.1 xs m (hbody xs hp)

public theorem artDagHom_exists_of_rawDagCtx {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {d : DagView} {rom : List UInt8}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert d.prob rom d.cert allSorts allSyms allNodes) :
    ∃ (bval : (w : Nat) → Nat → BitVec w) (ival : Nat → Int) (holds : Nat → Prop),
      ArtDagHom d bval ival holds := by
  rcases hctx with ⟨_, _, _, hvt, hsb, _⟩
  cases d with
  | mk p c =>
    cases wfMode with
    | qfBasic =>
      rcases (⟨p, c⟩ : DagView).validateTables?_inv hvt with
        ⟨hcWf, pSorts, pSyms, pNodes, hvp, hsC, hsyC, hnC, _⟩
      have hpWf := (validateProbTables?_inv hvp).1
      exact ⟨_, _, _, artDagHom_of_subEvalBundle
        (subEvalBundle_qfBasic ⟨hpWf, hcWf, pSorts, pSyms, pNodes, hvp, hsC, hsyC, hnC⟩
          (Model.ratDefault (⟨p, c⟩ : DagView).sig))⟩
    | fullDtQuant =>
      exact ⟨_, _, _, artDagHom_of_subEvalBundle
        (subEvalBundle_fullDtQuant hvt hsb (Model.ratDefault (⟨p, c⟩ : DagView).sigExt))⟩

public theorem bvp_child_lt_nid {bs : List UInt8} (hv : ValidBVP1 bs) {nid : Nat}
    (hnid : nid < u32At bs 3) :
    let op := bvpNodeField bs nid 0
    (op = opExtract → bvpNodeField bs nid 3 < nid) ∧
    (op = opNot → bvpNodeField bs nid 2 < nid) ∧
    (op = opBNot → bvpNodeField bs nid 2 < nid) ∧
    (op = opGetLsbD → bvpNodeField bs nid 2 < nid) ∧
    (op = opReplicate → bvpNodeField bs nid 2 < nid) ∧
    ((op = opAnd ∨ op = opOr ∨ op = opXor ∨ op = opAdd ∨ op = opMul ∨ op = opUdiv ∨
      op = opUmod ∨ op = opAppend ∨ op = opShl ∨ op = opUshr ∨ op = opAshr ∨
      op = opEq ∨ op = opUlt ∨ op = opGateBeq ∨ op = opGateXor ∨ op = opGateAnd ∨
      op = opGateOr) →
      bvpNodeField bs nid 2 < nid ∧ bvpNodeField bs nid 3 < nid) ∧
    (op = opIte →
      bvpNodeField bs nid 2 < nid ∧ bvpNodeField bs nid 3 < nid ∧ bvpNodeField bs nid 4 < nid) := by
  have hok := hv.nodes_ok nid hnid
  unfold validNodeAt at hok; dsimp only at hok
  let nw0 := nodesOff (u32At bs 2) (u32At bs 4)
  have hf0 : u32At bs (nw0 + 5 * nid) = bvpNodeField bs nid 0 := rfl
  rw [hf0] at hok
  dsimp only [nw0] at *
  generalize bvpNodeField bs nid 0 = op0 at hok ⊢
  dsimp only [bvpNodeField, opVar, opConst, opExtract, opAnd, opOr, opXor, opAdd, opMul, opUdiv,
    opUmod, opNot, opRotL, opRotR, opCpop, opAppend, opReplicate, opShl, opUshr, opAshr, opEq,
    opUlt, opGetLsbD, opBConst, opBNot, opGateBeq, opGateXor, opGateAnd, opGateOr, opIte] at hok ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    by_cases hb : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 3) ≥ nid
    · simp [hb] at hok
    · omega
  · rintro rfl
    by_cases ha : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 2) ≥ nid
    · simp [ha] at hok
    · omega
  · rintro rfl
    by_cases hw : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 1) ≠ 1
    · simp [hw] at hok
    · by_cases ha : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 2) ≥ nid
      · simp [hw, ha] at hok
      · omega
  · rintro rfl
    by_cases hw : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 1) ≠ 1
    · simp [hw] at hok
    · by_cases ha : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 2) ≥ nid
      · simp [hw, ha] at hok
      · omega
  · rintro rfl
    by_cases ha : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 2) ≥ nid
    · simp [ha] at hok
    · omega
  · intro h
    by_cases ha : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 2) < nid ∧
        u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 3) < nid
    · exact ha
    · exfalso
      have hor : (decide (u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 2) ≥ nid) ||
          decide (u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 3) ≥ nid)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> {
        by_cases hw : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 1) ≠ 1 <;>
          simp [hor, hw] at hok }
  · rintro rfl
    by_cases ha : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 2) < nid ∧
        u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 3) < nid ∧
        u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 4) < nid
    · exact ha
    · exfalso
      have hor : ((decide (u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 2) ≥ nid) ||
          decide (u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 3) ≥ nid)) ||
          decide (u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 4) ≥ nid)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      by_cases hw : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 1) ≠ 1 <;>
        simp [hor, hw] at hok

public theorem child_ne_none_of_lt {bs : List UInt8} {nid c : Nat}
    (hnid : nid < u32At bs 3) (hc : c < nid) : c ≠ 0xFFFFFFFF := by
  have h := u32At_lt bs 3; dsimp only [u32Bound] at h; omega

public theorem bvp_none_lt_absurd {bs : List UInt8}
    (h : (0xFFFFFFFF#64).toNat < u32At bs 3) : False := by
  have hu := u32At_lt bs 3
  rw [show (0xFFFFFFFF#64).toNat = 2 ^ 32 - 1 from rfl] at h
  dsimp only [u32Bound] at hu; omega

public theorem u16_of_toNat_eq {u want : UInt16} (h : u.toNat = want.toNat) : u = want :=
  UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

public theorem op_u16_toNat_eq {u : UInt16} {raw : BitVec 32}
    (hop : raw = BitVec.ofNat 32 u.toNat) : raw.toNat = u.toNat := by
  rw [hop, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans u.toNat_lt (by decide))

public theorem wp_dag_pool_elem {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {d : DagView} {rom : List UInt8}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop} {nid idx : Nat}
    {aBase aIdx : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert d.prob rom d.cert allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haBase : aBase.val =
      rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid)) in0Ptr certPtr in0 cert)
    (haIdx : aIdx.val.toNat = idx)
    (hidx : idx < (d.poolForNode nid).size)
    (hk : wp Γ Q X (k (((d.poolForNode nid)[idx]'hidx).toBitVec, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_rd_u32" (aBase, aIdx, ()) k) m := by
  refine wp_dag_pool_rd32 hRd32 hctx hm haBase (by rw [haIdx]; exact hidx) ?_
  have heq : (((⟨d.prob, d.cert⟩ : DagView).poolForNode nid)[aIdx.val.toNat]'(by
      rw [haIdx]; exact hidx)) = (d.poolForNode nid)[idx]'hidx := by
    cases d; subst haIdx; rfl
  rwa [heq]

public theorem wp_tmap_elem {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {tmapPtr : BitVec 64} {tmapBs : List UInt8} {nTmap idx : Nat} {Rt : Mem 64 → Prop}
    {aPtr aOff : Arg Val i64} {c : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hlen : tmapBs.length = 4 * nTmap) (hfit : tmapPtr.toNat + tmapBs.length < 2 ^ 64)
    (hm : (bytes tmapPtr tmapBs ⋆ Rt) m)
    (haPtr : aPtr.val = tmapPtr) (haOff : aOff.val = BitVec.setWidth 64 c * (4 : Val i64))
    (hcEq : c.toNat = idx) (hcLt : idx < nTmap)
    (hk : wp Γ Q X (k (auxRd32 tmapBs (4 * idx), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_aux_rd32" (aPtr, aOff, ()) k) m := by
  subst hcEq; exact wp_tmap_rd32 hAux32 hlen hfit hm haPtr haOff hcLt hk

public theorem wp_vmap_rd32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {vmapPtr : BitVec 64} {vmapBs : List UInt8} {nVmap : Nat} {Rv : Mem 64 → Prop}
    {aPtr aOff : Arg Val i64} {slot : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hlen : vmapBs.length = 4 * nVmap) (hfit : vmapPtr.toNat + vmapBs.length < 2 ^ 64)
    (hm : (bytes vmapPtr vmapBs ⋆ Rv) m)
    (haPtr : aPtr.val = vmapPtr) (haOff : aOff.val = slot * (4 : Val i64))
    (hsLt : slot.toNat < nVmap)
    (hk : wp Γ Q X (k (auxRd32 vmapBs (4 * slot.toNat), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_aux_rd32" (aPtr, aOff, ()) k) m := by
  have hmul : (slot * (4 : Val i64)).toNat = 4 * slot.toNat := by
    rw [BitVec.toNat_mul, show (4 : Val i64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  apply wp_call_of_spec; dsimp only [vals]
  refine hAux32 _ m _ X ⟨vmapPtr, vmapBs, 0, Rv, by simp [haPtr], hfit,
    by rw [Nat.zero_add, haOff, hmul]; omega, hm, ?_⟩
  rwa [Nat.zero_add, haOff, hmul]

public theorem bv_ofInt_neg_nat (w n : Nat) :
    BitVec.ofInt w (-(n : Int)) = -(BitVec.ofNat w n) := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_natCast]

public theorem bv_extract_zero_eq_ofInt_ubv {w xw : Nat} (hle : w ≤ xw) (x : BitVec xw) :
    BitVec.extractLsb' 0 w x = BitVec.ofInt w (x.toNat : Int) := by
  rw [bv_ofInt_ubvToInt]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.zeroExtend, hi, show i < xw by omega]

public theorem bv_extract_zero_eq_ofInt_sbv {w xw : Nat} (hle : w ≤ xw) (x : BitVec xw) :
    BitVec.extractLsb' 0 w x = BitVec.ofInt w x.toInt := by
  rw [bv_ofInt_sbvToInt]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_signExtend]
  simp [hi, show i < xw by omega]

public theorem bv_shl1_props {d : Val i64} (hd : d.toNat < 2 ^ 60) :
    ((d <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat = d.toNat ∧
    (((d <<< (OfNat.ofNat 1 : Nat)) &&& 1#64) != 0#64) = false ∧
    (((d <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat = d.toNat ∧
    ((((d <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) &&& 1#64) != 0#64) = true := by
  change ((d <<< (1 : Nat)) >>> 1).toNat = d.toNat ∧
    (((d <<< (1 : Nat)) &&& 1#64) != 0#64) = false ∧
    (((d <<< (1 : Nat)) ||| 1#64) >>> 1).toNat = d.toNat ∧
    ((((d <<< (1 : Nat)) ||| 1#64) &&& 1#64) != 0#64) = true
  have hsh : (d <<< (1 : Nat)).toNat = 2 * d.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hand0 : ((d <<< (1 : Nat)) &&& 1#64) = 0#64 :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_and, hsh, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]; change (2 * d.toNat) % 2 = 0; omega)
  have horNat : ((d <<< (1 : Nat)) ||| 1#64).toNat = 2 * d.toNat + 1 := by
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand0, BitVec.toNat_add, hsh,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hand1 : (((d <<< (1 : Nat)) ||| 1#64) &&& 1#64) = 1#64 :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_and, horNat, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]; omega)
  refine ⟨?_, by simp [hand0], ?_, by simp [hand1]⟩
  · rw [BitVec.toNat_ushiftRight, hsh, Nat.shiftRight_eq_div_pow]; omega
  · rw [BitVec.toNat_ushiftRight, horNat, Nat.shiftRight_eq_div_pow]; omega

/-! ## 2. WP Proof for `cpc_bvp_check_fold` (`14`) -/

private theorem poolChild_eq_of_extract {pool : Array TermId} {tid po len : Nat} (idx : Nat)
    {cs : List Nat} (hex : extractPoolChildren? pool tid po len = some cs)
    (hi : idx < len) (hidxLt : po + idx < pool.size) :
    ∃ hlt : idx < cs.length, cs[idx]'hlt = (pool[po + idx]'hidxLt).toNat := by
  obtain ⟨hcsL, hcsG⟩ := extractPoolChildren?_spec _ _ _ _ _ hex
  have hlt : idx < cs.length := by omega
  have hg := hcsG idx hi hidxLt
  have hg' : cs[idx]? = some (cs[idx]'hlt) := List.getElem?_eq_getElem hlt
  exact ⟨hlt, Option.some.inj (hg'.symm.trans hg)⟩

private theorem bvp_bool_fold_base {d : DagView} {nodes : BinTree ProgNode} {tmapBs : List UInt8}
    {tid bvpNid curB : Nat} {nr : NodeRec} {wantOp : Val i64}
    {bval : (w : Nat) → Nat → BitVec w} {ival : Nat → Int} {holds : Nat → Prop}
    {assign : BVExpr.Assignment}
    (htidD : tid < d.nNodes) (hnr : d.nodeRec? tid = some nr) (har : nr.ar = .pooled)
    (hlenGe3 : 3 ≤ nr.a1.toNat) (h0Lt : nr.a0.toNat < (d.poolForNode tid).size)
    (hc0Lt : ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat < tid)
    (hb0Ne : (auxRd32 tmapBs (4 * ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat)).toNat ≠
      0xFFFFFFFF)
    (hcurEq : curB = (auxRd32 tmapBs (4 * ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat)).toNat)
    (hkind : (nr.op = NodeOp.and.toUInt16 ∧ wantOp.toNat = opGateAnd) ∨
      (nr.op = NodeOp.or.toUInt16 ∧ wantOp.toNat = opGateOr) ∨
      (nr.op = NodeOp.xor.toUInt16 ∧ wantOp.toNat = opGateXor))
    (hHom : ArtDagHom d bval ival holds)
    (htmap : ArtDagTmapValid d bval holds assign nodes tmapBs tid)
    (hcont : ∀ (f : Prop → Prop → Prop) (u : Prop) (cs : List Nat),
      extractPoolChildren? (d.poolForNode tid) tid nr.a0.toNat nr.a1.toNat = some cs →
      (∀ c ∈ cs, c < tid ∧ d.nodeSortExt c = .bool) →
      ((wantOp.toNat = opGateAnd ∧ f = Core.smtAnd ∧ u = True) ∨
       (wantOp.toNat = opGateOr ∧ f = Core.smtOr ∧ u = False) ∨
       (wantOp.toNat = opGateXor ∧ f = Core.smtXor ∧ u = False)) →
      BvpEvalBool nodes assign curB (foldLeft1 f u ((cs.map holds).take 1)) →
      BvpEvalBool nodes assign bvpNid (foldLeft1 f u (cs.map holds))) :
    BvpEvalBool nodes assign bvpNid (holds tid) := by
  have hopOr : nr.op = NodeOp.and.toUInt16 ∨ nr.op = NodeOp.or.toUInt16 ∨
      nr.op = NodeOp.xor.toUInt16 := by
    rcases hkind with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨_, _, cs, hex, hcsS, hAnd, hOr, hXor⟩ := (hHom.pooled tid htidD nr hnr har).2.2.1 hopOr
  obtain ⟨h0Cs, hc0Eq⟩ := poolChild_eq_of_extract 0 hex (by omega) (by simpa using h0Lt)
  have hc0Eq' : cs[0]'h0Cs = ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat := by
    simpa [Nat.add_zero] using hc0Eq
  have hc0Bool : d.nodeSortExt ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat = .bool :=
    hc0Eq' ▸ (hcsS _ (List.getElem_mem h0Cs)).2
  have hb0Ev := artTmap_get_bool htmap hc0Lt rfl hb0Ne hc0Bool
  rw [← hcurEq] at hb0Ev
  rcases hkind with ⟨hop1, hwo1⟩ | ⟨hop1, hwo1⟩ | ⟨hop1, hwo1⟩
  · refine bvpEvalBool_iff_congr (hcont _ _ cs hex hcsS (Or.inl ⟨hwo1, rfl, rfl⟩) ?_)
      (hAnd hop1).symm
    rwa [foldLeft1_take_one _ _ _ (by simp [h0Cs]), List.getElem_map, hc0Eq']
  · refine bvpEvalBool_iff_congr (hcont _ _ cs hex hcsS (Or.inr (Or.inl ⟨hwo1, rfl, rfl⟩)) ?_)
      (hOr hop1).symm
    rwa [foldLeft1_take_one _ _ _ (by simp [h0Cs]), List.getElem_map, hc0Eq']
  · refine bvpEvalBool_iff_congr (hcont _ _ cs hex hcsS (Or.inr (Or.inr ⟨hwo1, rfl, rfl⟩)) ?_)
      (hXor hop1).symm
    rwa [foldLeft1_take_one _ _ _ (by simp [h0Cs]), List.getElem_map, hc0Eq']

private theorem bvp_bv5_fold_base {d : DagView} {nodes : BinTree ProgNode} {tmapBs : List UInt8}
    {tid bvpNid cur w : Nat} {nr : NodeRec} {wantOp : Val i64}
    {bval : (w : Nat) → Nat → BitVec w} {ival : Nat → Int} {holds : Nat → Prop}
    {assign : BVExpr.Assignment}
    (htidD : tid < d.nNodes) (hnr : d.nodeRec? tid = some nr) (har : nr.ar = .pooled)
    (hsTidBv : d.nodeSortExt tid = .bv w)
    (hlenGe3 : 3 ≤ nr.a1.toNat) (h0Lt : nr.a0.toNat < (d.poolForNode tid).size)
    (hc0Lt : ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat < tid)
    (hb0Ne : (auxRd32 tmapBs (4 * ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat)).toNat ≠
      0xFFFFFFFF)
    (hcurEq : cur = (auxRd32 tmapBs (4 * ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat)).toNat)
    (hbv5 : (nr.op = NodeOp.bvand.toUInt16 ∧ wantOp.toNat = opAnd) ∨
      (nr.op = NodeOp.bvor.toUInt16 ∧ wantOp.toNat = opOr) ∨
      (nr.op = NodeOp.bvxor.toUInt16 ∧ wantOp.toNat = opXor) ∨
      (nr.op = NodeOp.bvadd.toUInt16 ∧ wantOp.toNat = opAdd) ∨
      (nr.op = NodeOp.bvmul.toUInt16 ∧ wantOp.toNat = opMul))
    (hHom : ArtDagHom d bval ival holds)
    (htmap : ArtDagTmapValid d bval holds assign nodes tmapBs tid)
    (hcont : ∀ (f : BitVec w → BitVec w → BitVec w) (u : BitVec w) (cs : List Nat),
      extractPoolChildren? (d.poolForNode tid) tid nr.a0.toNat nr.a1.toNat = some cs →
      (∀ c ∈ cs, c < tid ∧ d.nodeSortExt c = .bv w) →
      ((wantOp.toNat = opAnd ∧ f = (· &&& ·)) ∨ (wantOp.toNat = opOr ∧ f = (· ||| ·)) ∨
       (wantOp.toNat = opXor ∧ f = (· ^^^ ·)) ∨ (wantOp.toNat = opAdd ∧ f = (· + ·)) ∨
       (wantOp.toNat = opMul ∧ f = (· * ·))) →
      BvpEvalBv nodes assign cur w (foldLeft1 f u ((cs.map (bval w)).take 1)) →
      BvpEvalBv nodes assign bvpNid w (foldLeft1 f u (cs.map (bval w)))) :
    BvpEvalBv nodes assign bvpNid w (bval w tid) := by
  have hopOr5 : nr.op = NodeOp.bvand.toUInt16 ∨ nr.op = NodeOp.bvor.toUInt16 ∨
      nr.op = NodeOp.bvxor.toUInt16 ∨ nr.op = NodeOp.bvadd.toUInt16 ∨
      nr.op = NodeOp.bvmul.toUInt16 := by
    rcases hbv5 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  obtain ⟨_, _, cs, hex, hcsS, hAnd, hOr, hXor, hAdd, hMul⟩ :=
    (hHom.pooled tid htidD nr hnr har).2.2.2.1 hopOr5 w hsTidBv
  obtain ⟨h0Cs, hc0Eq⟩ := poolChild_eq_of_extract 0 hex (by omega) (by simpa using h0Lt)
  have hc0Eq' : cs[0]'h0Cs = ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat := by
    simpa [Nat.add_zero] using hc0Eq
  have hc0Bv : d.nodeSortExt ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat = .bv w :=
    hc0Eq' ▸ (hcsS _ (List.getElem_mem h0Cs)).2
  have hb0Ev := artTmap_get_bv htmap hc0Lt rfl hb0Ne hc0Bv
  rw [← hcurEq] at hb0Ev
  rcases hbv5 with ⟨hop1, hwo1⟩ | ⟨hop1, hwo1⟩ | ⟨hop1, hwo1⟩ | ⟨hop1, hwo1⟩ | ⟨hop1, hwo1⟩
  · rw [hAnd hop1]; refine hcont _ _ cs hex hcsS (Or.inl ⟨hwo1, rfl⟩) ?_
    rwa [foldLeft1_take_one _ _ _ (by simp [h0Cs]), List.getElem_map, hc0Eq']
  · rw [hOr hop1]; refine hcont _ _ cs hex hcsS (Or.inr (Or.inl ⟨hwo1, rfl⟩)) ?_
    rwa [foldLeft1_take_one _ _ _ (by simp [h0Cs]), List.getElem_map, hc0Eq']
  · rw [hXor hop1]; refine hcont _ _ cs hex hcsS (Or.inr (Or.inr (Or.inl ⟨hwo1, rfl⟩))) ?_
    rwa [foldLeft1_take_one _ _ _ (by simp [h0Cs]), List.getElem_map, hc0Eq']
  · rw [hAdd hop1]; refine hcont _ _ cs hex hcsS (Or.inr (Or.inr (Or.inr (Or.inl ⟨hwo1, rfl⟩)))) ?_
    rwa [foldLeft1_take_one _ _ _ (by simp [h0Cs]), List.getElem_map, hc0Eq']
  · rw [hMul hop1]; refine hcont _ _ cs hex hcsS (Or.inr (Or.inr (Or.inr (Or.inr ⟨hwo1, rfl⟩)))) ?_
    rwa [foldLeft1_take_one _ _ _ (by simp [h0Cs]), List.getElem_map, hc0Eq']

public theorem cpc_bvp_check_fold_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hPool : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hMR : Γ.Has "cpc_bvp_match_r" cpcBvpMatchRSpec) :
    ∀ xs m Q X, cpcBvpCheckFoldSpec xs m Q X → Func.wp Γ cpc_bvp_check_fold_body xs m Q X := by
  rintro ⟨workPtr, progPtr, tmapPtr, tid, bvpNid, wantOp, ⟨⟩⟩ m Q X
    ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, nr,
     hP, htidT, hnr, har, hkind, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, rom,
    allSorts, allSyms, allNodes, ws, F, hctx, _, _, hstEq, hmFull⟩ := hP.dag
  obtain ⟨hdag, hnbEq, _, hstIn0, hstCert, _, ⟨Rst, hmSt⟩, ⟨Rdag, hmDag⟩, hspAll⟩ :=
    artDag_setup hctx hstEq hmFull
  obtain ⟨Rp, hmProg⟩ := hP.progMem
  obtain ⟨Rt, hmTmap⟩ := hP.tmapMem
  have htidD : tid.toNat < d.nNodes := Nat.lt_of_lt_of_le htidT hP.tmapBound.1
  have hnb := nodeRec_bounds_of_rawDagCtx hctx htidD hnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, _, _, _, _, _, _, hPoolB, _, _, _⟩
  have hnotDtU : nr.op ≠ NodeOp.dtUpdater.toUInt16 := by
    rcases hkind with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ <;> (rw [h]; decide)
  have hpoolFit : nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode tid.toNat).size := (hPoolB har).1
  have hpoolCh : ∀ j (_ : j < nr.a1.toNat) (h : nr.a0.toNat + j < (d.poolForNode tid.toNat).size),
      ((d.poolForNode tid.toNat)[nr.a0.toNat + j]'h).toNat < tid.toNat := by
    rcases (hPoolB har).2 with ⟨hdt, _⟩ | ⟨_, _, hch⟩
    · exact absurd hdt hnotDtU
    · exact hch
  unfold Func.wp cpc_bvp_check_fold_body; c0s
  refine wp_st_in0 hmSt rfl hstIn0 ?_; c0s
  refine wp_st_cert hmSt rfl hstCert ?_; c0s
  refine wp_dag_naddr hAddr hdag hmDag rfl rfl (hnbEq.symm ▸ htidD) fun ⟨Rn, hmNode⟩ => ?_
  dsimp only [Arg.val] at hmNode ⊢; c0s
  refine wp_nr_a0 hmNode rfl ?_; rw [ha0Eq]; c0s
  refine wp_nr_a1 hmNode rfl ?_; rw [ha1Eq]; c0s
  have hpoN : (BitVec.setWidth 64 nr.a0.toBitVec).toNat = nr.a0.toNat := by
    rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]
  have hlenN : (BitVec.setWidth 64 nr.a1.toBitVec).toNat = nr.a1.toNat := by
    rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]
  jzr hret0, hlenGe3B
  have hlenGe3 : 3 ≤ nr.a1.toNat := by
    have := jnz_ge_of_ult_f hlenGe3B; rwa [hlenN] at this
  c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl htidD fun hspTid => ?_
  dsimp only [Arg.val] at hspTid
  c0call hPool; refine ⟨in0, cert, Rdag, hdag, hmDag, ?_⟩
  let sp := rawNodeSpack in0 cert tid.toNat
  c0s; refine wp_jnz_split' (fun hnonBvB => ?_) (fun hbvTagB => ?_)
  · have hnonBv : (sp >>> (OfNat.ofNat 32 : Nat)) ≠ (3 : Val i64) := jnz_ne_t hnonBvB
    have hboolKind : d.nodeSortExt tid.toNat = .bool ∧
        ((nr.op = NodeOp.and.toUInt16 ∧ wantOp.toNat = opGateAnd) ∨
         (nr.op = NodeOp.or.toUInt16 ∧ wantOp.toNat = opGateOr) ∨
         (nr.op = NodeOp.xor.toUInt16 ∧ wantOp.toNat = opGateXor)) := by
      rcases hkind with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨w, hbw, _⟩
      · exact ⟨h3, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨h3, Or.inr (Or.inl ⟨h1, h2⟩)⟩
      · exact ⟨h3, Or.inr (Or.inr ⟨h1, h2⟩)⟩
      · exact absurd (spack_of_bv hbw hspTid).2.2.1 hnonBv
    c0s
    apply wp_loop_inv (ts := [i64, i64])
      (fun (curB, kb, ()) ml =>
        ml = m ∧ 1 ≤ kb.toNat ∧ kb.toNat ≤ nr.a1.toNat ∧
        ∀ bval ival holds assign (f : Prop → Prop → Prop) (u : Prop) (cs : List Nat),
          ArtDagHom d bval ival holds →
          ArtDagTmapValid d bval holds assign nodes tmapBs tid.toNat →
          extractPoolChildren? (d.poolForNode tid.toNat) tid.toNat nr.a0.toNat nr.a1.toNat =
            some cs →
          (∀ c ∈ cs, c < tid.toNat ∧ d.nodeSortExt c = .bool) →
          ((wantOp.toNat = opGateAnd ∧ f = Core.smtAnd ∧ u = True) ∨
           (wantOp.toNat = opGateOr ∧ f = Core.smtOr ∧ u = False) ∨
           (wantOp.toNat = opGateXor ∧ f = Core.smtXor ∧ u = False)) →
          BvpEvalBool nodes assign curB.toNat (foldLeft1 f u ((cs.map holds).take kb.toNat)) →
          BvpEvalBool nodes assign bvpNid.toNat (foldLeft1 f u (cs.map holds)))
      (fun (_, kb, ()) _ => kb.toNat)
    · intro Jl hJl; c0fg
      refine hJl (bvpNid, BitVec.setWidth 64 nr.a1.toBitVec, ()) m
        ⟨rfl, by rw [hlenN]; omega, by rw [hlenN]; exact Nat.le_refl _,
          fun _ _ holds _ _ _ cs _ _ hex _ _ hev => ?_⟩
      have hcsL := (extractPoolChildren?_spec _ _ _ _ _ hex).1
      rwa [hlenN, ← hcsL, ← List.length_map holds, List.take_length] at hev
    · rintro Jl ⟨curB, kb, ⟨⟩⟩ ml ⟨hml, hkb1, hkbLe, hcont⟩ ih
      subst ml; c0s
      refine wp_jnz_split' (fun hgt1B => ?_) (fun hle1B => ?_)
      · have hgt1 : 1 < kb.toNat := jnz_lt_of_ult_t hgt1B
        let kb' := kb - (1 : Val i64)
        have hkb'N : kb'.toNat = kb.toNat - 1 := by
          dsimp only [kb']
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            rw [show (1 : Val i64).toNat = 1 from rfl]; omega)),
            show (1 : Val i64).toNat = 1 from rfl]
        have hidxN : (BitVec.setWidth 64 nr.a0.toBitVec + kb').toNat =
            nr.a0.toNat + kb'.toNat := by
          have := nr.a0.toNat_lt; have := nr.a1.toNat_lt
          rw [BitVec.toNat_add, hpoN, Nat.mod_eq_of_lt (by omega)]
        have hidxLt : nr.a0.toNat + kb'.toNat < (d.poolForNode tid.toNat).size := by omega
        c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl hidxN hidxLt ?_
        let ck := (d.poolForNode tid.toNat)[nr.a0.toNat + kb'.toNat]'hidxLt
        have hckLt : ck.toNat < tid.toNat := hpoolCh kb'.toNat (by omega) hidxLt
        c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
          (UInt32.toNat_toBitVec ck) (Nat.lt_trans hckLt htidT) ?_
        let bk := auxRd32 tmapBs (4 * ck.toNat)
        jzr hret0, hbkNeB; have hbkNe := jnz_ne hbkNeB
        c0call hMR; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
          fun cur' hcur' => ?_⟩
        jzr hret0, hcurNeB; have hcurNe := jnz_ne hcurNeB
        rcases hcur' with rfl | ⟨hcurLt, hcurOp, hcurW, hcurB3, hcur'Eq⟩
        · exact absurd rfl hcurNe
        c0fg; refine ih (cur', kb', ()) m (by dsimp only; omega)
          ⟨rfl, by omega, by omega,
            fun bval ival holds assign f u cs hHom htmap hex hcsS hf hev' => ?_⟩
        obtain ⟨hkLtCs, hckEq⟩ := poolChild_eq_of_extract kb'.toNat hex (by omega) hidxLt
        have hckBool : d.nodeSortExt ck.toNat = .bool :=
          hckEq ▸ (hcsS _ (List.getElem_mem hkLtCs)).2
        have hbkEv := artTmap_get_bool htmap hckLt rfl
          (fun h => hbkNe (BitVec.eq_of_toNat_eq h)) hckBool
        have hstepEv : BvpEvalBool nodes assign curB.toNat
            (f (foldLeft1 f u ((cs.map holds).take kb'.toNat)) (holds ck.toNat)) := by
          have hg := bvpEvalBool_gate hP.parsed hcurLt hcurOp hcurW hcur'Eq.symm hcurB3 hev' hbkEv
          rcases hf with ⟨hop1, rfl, rfl⟩ | ⟨hop1, rfl, rfl⟩ | ⟨hop1, rfl, rfl⟩
          · exact hg.1 hop1
          · exact hg.2.1 hop1
          · exact hg.2.2.1 hop1
        have hsucc : foldLeft1 f u ((cs.map holds).take kb.toNat) =
            f (foldLeft1 f u ((cs.map holds).take kb'.toNat)) (holds ck.toNat) := by
          have h1 : kb.toNat = kb'.toNat + 1 := by omega
          have hmL : kb'.toNat < (cs.map holds).length := by simp [hkLtCs]
          rw [h1, foldLeft1_take_succ f u (cs.map holds) (by omega) hmL, List.getElem_map, hckEq]
        rw [← hsucc] at hstepEv
        exact hcont bval ival holds assign f u cs hHom htmap hex hcsS hf hstepEv
      · have hkbEq1 : kb.toNat = 1 := by
          have := jnz_ge_of_ult_f hle1B; change kb.toNat ≤ 1 at this; omega
        have h0Lt : nr.a0.toNat < (d.poolForNode tid.toNat).size := by omega
        c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl hpoN h0Lt ?_
        let c0 := (d.poolForNode tid.toNat)[nr.a0.toNat]'h0Lt
        have hc0Lt : c0.toNat < tid.toNat := by
          simpa [c0, Nat.add_zero] using hpoolCh 0 (by omega) (by simpa using h0Lt)
        c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
          (UInt32.toNat_toBitVec c0) (Nat.lt_trans hc0Lt htidT) ?_
        let b0 := auxRd32 tmapBs (4 * c0.toNat)
        jzr hret0, hb0NeB; have hb0Ne := jnz_ne hb0NeB
        jzr hret0, hcurEqB; have hcurEq : curB = b0 := jnz_eq hcurEqB
        c0fg; refine hQ 1#64 (Or.inr rfl) fun _ bval ival holds assign hHom htmap =>
          ⟨htidD, Or.inr ⟨hboolKind.1, bvp_bool_fold_base htidD hnr har hlenGe3 h0Lt hc0Lt
            (fun h => hb0Ne (BitVec.eq_of_toNat_eq h)) (congrArg BitVec.toNat hcurEq)
            hboolKind.2 hHom htmap fun f u cs hex hcsS hf hb =>
              hcont bval ival holds assign f u cs hHom htmap hex hcsS hf (hkbEq1.symm ▸ hb)⟩⟩
  · obtain ⟨w, hwPos, _, hsTidBv, hspLoW⟩ := spack_bv_tag_inv hspTid (jnz_eq hbvTagB)
    have hbvKind :
        (nr.op = NodeOp.bvand.toUInt16 ∧ wantOp.toNat = opAnd) ∨
        (nr.op = NodeOp.bvor.toUInt16 ∧ wantOp.toNat = opOr) ∨
        (nr.op = NodeOp.bvxor.toUInt16 ∧ wantOp.toNat = opXor) ∨
        (nr.op = NodeOp.bvadd.toUInt16 ∧ wantOp.toNat = opAdd) ∨
        (nr.op = NodeOp.bvmul.toUInt16 ∧ wantOp.toNat = opMul) ∨
        (nr.op = NodeOp.bvconcat.toUInt16 ∧ wantOp.toNat = opAppend) := by
      rcases hkind with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨w', hs', hbv⟩
      · rw [hsTidBv] at hs; cases hs
      · rw [hsTidBv] at hs; cases hs
      · rw [hsTidBv] at hs; cases hs
      · exact hbv
    c0s; refine wp_jnz_split' (fun happB => ?_) (fun hnotAppB => ?_)
    · have hwoApp : wantOp.toNat = opAppend := congrArg BitVec.toNat (jnz_eq_t happB)
      have hopConcat : nr.op = NodeOp.bvconcat.toUInt16 := by
        rcases hbvKind with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hop, _⟩
        all_goals try (rw [hwoApp] at h; cases h)
        exact hop
      c0s
      apply wp_loop_inv (ts := [i64, i64, i64])
        (fun (curW, cur, k, ()) ml =>
          ml = m ∧ 1 ≤ k.toNat ∧ k.toNat ≤ nr.a1.toNat ∧
          ∀ bval ival holds (cs : List Nat),
            ArtDagHom d bval ival holds →
            extractPoolChildren? (d.poolForNode tid.toNat) tid.toNat nr.a0.toNat nr.a1.toNat =
              some cs →
            (∀ c ∈ cs, c < tid.toNat ∧ ∃ cw > 0, d.nodeSortExt c = .bv cw) →
            evalDagBvConcatList d bval cs = ⟨w, bval w tid.toNat⟩ →
            let p := evalDagBvConcatList d bval (cs.take k.toNat)
            curW.toNat = p.1 ∧
            ∀ assign, ArtDagTmapValid d bval holds assign nodes tmapBs tid.toNat →
              BvpEvalBv nodes assign cur.toNat p.1 p.2 →
              BvpEvalBv nodes assign bvpNid.toNat w (bval w tid.toNat))
        (fun (_, _, k, ()) _ => k.toNat)
      · intro Jl hJl; c0fg
        refine hJl (sp &&& (0xFFFFFFFF : Val i64), bvpNid, BitVec.setWidth 64 nr.a1.toBitVec, ()) m
          ⟨rfl, by rw [hlenN]; omega, by rw [hlenN]; exact Nat.le_refl _,
            fun bval _ _ cs _ hex _ htot => ?_⟩
        have hcsL := (extractPoolChildren?_spec _ _ _ _ _ hex).1
        dsimp only; rw [hlenN, ← hcsL, List.take_length, htot]
        exact ⟨hspLoW, fun _ _ h => h⟩
      · rintro Jl ⟨curW, cur, k, ⟨⟩⟩ ml ⟨hml, hk1, hkLe, hcont⟩ ih
        subst ml; c0s
        refine wp_jnz_split' (fun hgt1B => ?_) (fun hle1B => ?_)
        · have hgt1 : 1 < k.toNat := jnz_lt_of_ult_t hgt1B
          let k' := k - (1 : Val i64)
          have hk'N : k'.toNat = k.toNat - 1 := by
            dsimp only [k']
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
              rw [show (1 : Val i64).toNat = 1 from rfl]; omega)),
              show (1 : Val i64).toNat = 1 from rfl]
          have hidxN : (BitVec.setWidth 64 nr.a0.toBitVec + k').toNat =
              nr.a0.toNat + k'.toNat := by
            have := nr.a0.toNat_lt; have := nr.a1.toNat_lt
            rw [BitVec.toNat_add, hpoN, Nat.mod_eq_of_lt (by omega)]
          have hidxLt : nr.a0.toNat + k'.toNat < (d.poolForNode tid.toNat).size := by omega
          c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl hidxN hidxLt ?_
          let ck := (d.poolForNode tid.toNat)[nr.a0.toNat + k'.toNat]'hidxLt
          have hckLt : ck.toNat < tid.toNat := hpoolCh k'.toNat (by omega) hidxLt
          c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
            (UInt32.toNat_toBitVec ck) (Nat.lt_trans hckLt htidT) ?_
          let bk := auxRd32 tmapBs (4 * ck.toNat)
          jzr hret0, hbkNeB; have hbkNe := jnz_ne hbkNeB
          c0call hMR; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
            fun cur' hcur' => ?_⟩
          jzr hret0, hcurNeB; have hcurNe := jnz_ne hcurNeB
          rcases hcur' with rfl | ⟨hcurLt, hcurOp, hcurW, hcurB3, hcur'Eq⟩
          · exact absurd rfl hcurNe
          c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
            (by dsimp only [Arg.val]; rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans hckLt htidD)
            fun hspCk => ?_
          dsimp only [Arg.val] at hspCk; rw [UInt32.toNat_toBitVec] at hspCk
          let cw := rawNodeSpack in0 cert ck.toNat &&& (0xFFFFFFFF : Val i64)
          jzr hret0, hcwLtB
          have hcwLt : cw.toNat < curW.toNat := by
            have h := jnz_lt_of_ule_f hcwLtB
            dsimp only [Arg.val] at h
            simpa only [cw, UInt32.toNat_toBitVec] using h
          have hsubW : (curW - (rawNodeSpack in0 cert ck.toBitVec.toNat &&&
              (0xFFFFFFFF : Val i64))).toNat = curW.toNat - cw.toNat := by
            rw [UInt32.toNat_toBitVec]
            exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hcwLt))
          c0fg; refine ih (_, cur', k', ()) m (by dsimp only; omega)
            ⟨rfl, by omega, by omega, fun bval ival holds cs hHom hex hcsS htot => ?_⟩
          obtain ⟨hkLtCs, hckEq⟩ := poolChild_eq_of_extract k'.toNat hex (by omega) hidxLt
          obtain ⟨wk, _, hckSort⟩ := hckEq ▸ (hcsS _ (List.getElem_mem hkLtCs)).2
          have hcwEq : cw.toNat = wk := (spack_of_bv hckSort hspCk).2.2.2
          have hstepC := evalDagBvConcatList_take_succ d bval (k := k'.toNat) (by omega) hkLtCs
            (by rwa [hckEq])
          have hkSucc : k.toNat = k'.toNat + 1 := by omega
          obtain ⟨hcurWEq, hback⟩ := hcont bval ival holds cs hHom hex hcsS htot
          dsimp only [Arg.val] at hstepC ⊢
          rw [hkSucc, hstepC] at hcurWEq hback
          dsimp only [Arg.val] at hcurWEq hback ⊢
          refine ⟨by rw [hsubW, hcurWEq, hcwEq]; omega, fun assign htmap hev' => ?_⟩
          have hbkEv := artTmap_get_bv htmap hckLt
            (rfl : (auxRd32 tmapBs (4 * ck.toNat)).toNat = bk.toNat)
            (fun h => hbkNe (BitVec.eq_of_toNat_eq h)) hckSort
          apply hback assign htmap
          have hbkEv' : BvpEvalBv nodes assign bk.toNat wk (bval wk (cs[k'.toNat]'hkLtCs)) := by
            rwa [hckEq]
          exact bvpEvalBv_append hP.parsed hcurLt (hcurOp.trans hwoApp) (hcurW.trans hcurWEq)
            hcur'Eq.symm hcurB3 rfl hev' hbkEv'
        · have hkEq1 : k.toNat = 1 := by
            have := jnz_ge_of_ult_f hle1B; change k.toNat ≤ 1 at this; omega
          have h0Lt : nr.a0.toNat < (d.poolForNode tid.toNat).size := by omega
          c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl hpoN h0Lt ?_
          let c0 := (d.poolForNode tid.toNat)[nr.a0.toNat]'h0Lt
          have hc0Lt : c0.toNat < tid.toNat := by
            simpa [c0, Nat.add_zero] using hpoolCh 0 (by omega) (by simpa using h0Lt)
          c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
            (UInt32.toNat_toBitVec c0) (Nat.lt_trans hc0Lt htidT) ?_
          let b0 := auxRd32 tmapBs (4 * c0.toNat)
          jzr hret0, hb0NeB; have hb0Ne := jnz_ne hb0NeB
          jzr hret0, hcurEqB; have hcurEq : cur = b0 := jnz_eq hcurEqB
          c0fg; refine hQ 1#64 (Or.inr rfl) fun _ bval ival holds assign hHom htmap => ?_
          refine ⟨htidD, Or.inl ⟨w, hsTidBv, ?_⟩⟩
          obtain ⟨_, _, cs, hex, hcsS, htot⟩ :=
            (hHom.pooled tid.toNat htidD nr hnr har).2.2.2.2 hopConcat w hsTidBv
          obtain ⟨h0Cs, hc0Eq0⟩ := poolChild_eq_of_extract 0 hex (by omega) (by simpa using h0Lt)
          have hc0Eq : cs[0]'h0Cs = c0.toNat := by simpa [c0, Nat.add_zero] using hc0Eq0
          obtain ⟨w0, _, hc0Sort⟩ := hc0Eq ▸ (hcsS _ (List.getElem_mem h0Cs)).2
          have hb0Ev := artTmap_get_bv htmap hc0Lt
            (rfl : (auxRd32 tmapBs (4 * c0.toNat)).toNat = b0.toNat)
            (fun h => hb0Ne (BitVec.eq_of_toNat_eq h)) hc0Sort
          rw [← congrArg BitVec.toNat hcurEq] at hb0Ev
          obtain ⟨_, hback⟩ := hcont bval ival holds cs hHom hex hcsS htot
          apply hback assign htmap
          rw [hkEq1, evalDagBvConcatList_take_one d bval h0Cs (by rwa [hc0Eq])]
          simpa [hc0Eq] using hb0Ev
    · have hwoNeApp : wantOp.toNat ≠ opAppend := fun h =>
        jnz_ne hnotAppB (BitVec.eq_of_toNat_eq h)
      have hbv5 :
          (nr.op = NodeOp.bvand.toUInt16 ∧ wantOp.toNat = opAnd) ∨
          (nr.op = NodeOp.bvor.toUInt16 ∧ wantOp.toNat = opOr) ∨
          (nr.op = NodeOp.bvxor.toUInt16 ∧ wantOp.toNat = opXor) ∨
          (nr.op = NodeOp.bvadd.toUInt16 ∧ wantOp.toNat = opAdd) ∨
          (nr.op = NodeOp.bvmul.toUInt16 ∧ wantOp.toNat = opMul) := by
        rcases hbvKind with h | h | h | h | h | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · exact absurd h hwoNeApp
      c0s
      apply wp_loop_inv (ts := [i64, i64])
        (fun (cur, k, ()) ml =>
          ml = m ∧ 1 ≤ k.toNat ∧ k.toNat ≤ nr.a1.toNat ∧
          ∀ bval ival holds assign (f : BitVec w → BitVec w → BitVec w) (u : BitVec w)
            (cs : List Nat),
            ArtDagHom d bval ival holds →
            ArtDagTmapValid d bval holds assign nodes tmapBs tid.toNat →
            extractPoolChildren? (d.poolForNode tid.toNat) tid.toNat nr.a0.toNat nr.a1.toNat =
              some cs →
            (∀ c ∈ cs, c < tid.toNat ∧ d.nodeSortExt c = .bv w) →
            ((wantOp.toNat = opAnd ∧ f = (· &&& ·)) ∨
             (wantOp.toNat = opOr ∧ f = (· ||| ·)) ∨
             (wantOp.toNat = opXor ∧ f = (· ^^^ ·)) ∨
             (wantOp.toNat = opAdd ∧ f = (· + ·)) ∨
             (wantOp.toNat = opMul ∧ f = (· * ·))) →
            BvpEvalBv nodes assign cur.toNat w (foldLeft1 f u ((cs.map (bval w)).take k.toNat)) →
            BvpEvalBv nodes assign bvpNid.toNat w (foldLeft1 f u (cs.map (bval w))))
        (fun (_, k, ()) _ => k.toNat)
      · intro Jl hJl; c0fg
        refine hJl (bvpNid, BitVec.setWidth 64 nr.a1.toBitVec, ()) m
          ⟨rfl, by rw [hlenN]; omega, by rw [hlenN]; exact Nat.le_refl _,
            fun bval _ _ _ _ _ cs _ _ hex _ _ hev => ?_⟩
        have hcsL := (extractPoolChildren?_spec _ _ _ _ _ hex).1
        rwa [hlenN, ← hcsL, ← List.length_map (bval w), List.take_length] at hev
      · rintro Jl ⟨cur, k, ⟨⟩⟩ ml ⟨hml, hk1, hkLe, hcont⟩ ih
        subst ml; c0s
        refine wp_jnz_split' (fun hgt1B => ?_) (fun hle1B => ?_)
        · have hgt1 : 1 < k.toNat := jnz_lt_of_ult_t hgt1B
          let k' := k - (1 : Val i64)
          have hk'N : k'.toNat = k.toNat - 1 := by
            dsimp only [k']
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
              rw [show (1 : Val i64).toNat = 1 from rfl]; omega)),
              show (1 : Val i64).toNat = 1 from rfl]
          have hidxN : (BitVec.setWidth 64 nr.a0.toBitVec + k').toNat =
              nr.a0.toNat + k'.toNat := by
            have := nr.a0.toNat_lt; have := nr.a1.toNat_lt
            rw [BitVec.toNat_add, hpoN, Nat.mod_eq_of_lt (by omega)]
          have hidxLt : nr.a0.toNat + k'.toNat < (d.poolForNode tid.toNat).size := by omega
          c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl hidxN hidxLt ?_
          let ck := (d.poolForNode tid.toNat)[nr.a0.toNat + k'.toNat]'hidxLt
          have hckLt : ck.toNat < tid.toNat := hpoolCh k'.toNat (by omega) hidxLt
          c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
            (UInt32.toNat_toBitVec ck) (Nat.lt_trans hckLt htidT) ?_
          let bk := auxRd32 tmapBs (4 * ck.toNat)
          jzr hret0, hbkNeB; have hbkNe := jnz_ne hbkNeB
          c0call hMR; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
            fun cur' hcur' => ?_⟩
          jzr hret0, hcurNeB; have hcurNe := jnz_ne hcurNeB
          rcases hcur' with rfl | ⟨hcurLt, hcurOp, hcurW, hcurB3, hcur'Eq⟩
          · exact absurd rfl hcurNe
          rw [hspLoW] at hcurW
          c0fg; refine ih (cur', k', ()) m (by dsimp only; omega)
            ⟨rfl, by omega, by omega,
              fun bval ival holds assign f u cs hHom htmap hex hcsS hf hev' => ?_⟩
          obtain ⟨hkLtCs, hckEq⟩ := poolChild_eq_of_extract k'.toNat hex (by omega) hidxLt
          have hckBv : d.nodeSortExt ck.toNat = .bv w :=
            hckEq ▸ (hcsS _ (List.getElem_mem hkLtCs)).2
          have hbkEv := artTmap_get_bv htmap hckLt rfl
            (fun h => hbkNe (BitVec.eq_of_toNat_eq h)) hckBv
          have hstepEv : BvpEvalBv nodes assign cur.toNat w
              (f (foldLeft1 f u ((cs.map (bval w)).take k'.toNat)) (bval w ck.toNat)) := by
            have hb := bvpEvalBv_bin hP.parsed hcurLt hcurOp hcurW hcur'Eq.symm hcurB3 hev' hbkEv
            rcases hf with ⟨hop1, rfl⟩ | ⟨hop1, rfl⟩ | ⟨hop1, rfl⟩ | ⟨hop1, rfl⟩ | ⟨hop1, rfl⟩
            · exact hb.1 hop1
            · exact hb.2.1 hop1
            · exact hb.2.2.1 hop1
            · exact hb.2.2.2.1 hop1
            · exact hb.2.2.2.2.1 hop1
          have hsucc : foldLeft1 f u ((cs.map (bval w)).take k.toNat) =
              f (foldLeft1 f u ((cs.map (bval w)).take k'.toNat)) (bval w ck.toNat) := by
            have h1 : k.toNat = k'.toNat + 1 := by omega
            have hmL : k'.toNat < (cs.map (bval w)).length := by simp [hkLtCs]
            rw [h1, foldLeft1_take_succ f u (cs.map (bval w)) (by omega) hmL,
              List.getElem_map, hckEq]
          rw [← hsucc] at hstepEv
          exact hcont bval ival holds assign f u cs hHom htmap hex hcsS hf hstepEv
        · have hkEq1 : k.toNat = 1 := by
            have := jnz_ge_of_ult_f hle1B; change k.toNat ≤ 1 at this; omega
          have h0Lt : nr.a0.toNat < (d.poolForNode tid.toNat).size := by omega
          c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl hpoN h0Lt ?_
          let c0 := (d.poolForNode tid.toNat)[nr.a0.toNat]'h0Lt
          have hc0Lt : c0.toNat < tid.toNat := by
            simpa [c0, Nat.add_zero] using hpoolCh 0 (by omega) (by simpa using h0Lt)
          c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
            (UInt32.toNat_toBitVec c0) (Nat.lt_trans hc0Lt htidT) ?_
          let b0 := auxRd32 tmapBs (4 * c0.toNat)
          jzr hret0, hb0NeB; have hb0Ne := jnz_ne hb0NeB
          jzr hret0, hcurEqB; have hcurEq : cur = b0 := jnz_eq hcurEqB
          c0fg; refine hQ 1#64 (Or.inr rfl) fun _ bval ival holds assign hHom htmap =>
            ⟨htidD, Or.inl ⟨w, hsTidBv, bvp_bv5_fold_base htidD hnr har hsTidBv hlenGe3 h0Lt hc0Lt
              (fun h => hb0Ne (BitVec.eq_of_toNat_eq h)) (congrArg BitVec.toNat hcurEq)
              hbv5 hHom htmap fun f u cs hex hcsS hf hb =>
                hcont bval ival holds assign f u cs hHom htmap hex hcsS hf (hkEq1.symm ▸ hb)⟩⟩

/-! ## 3. Shared Literal-Limbs Helper & `cpc_bvp_check_int_proj` (`15`) -/

public theorem wp_bvp_limbs_const {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hLimbs : Γ.Has "cpc_bvp_check_limbs_const" cpcBvpCheckLimbsConstSpec)
    {wfMode : WfMode} {in0Ptr certPtr progPtr : BitVec 64} {in0 cert progBytes : List UInt8}
    {d : DagView} {rom : List UInt8}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {Rdag Rp : Mem 64 → Prop}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr}
    {tid : Val i32} {a0 a1 : UInt32}
    {aLbase aCnt aProg aNid aW : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert d.prob rom d.cert allSorts allSyms allNodes)
    (hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rdag) m)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (h60 : progBytes.length < 2 ^ 60) (hpFit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hmProg : (bytes progPtr progBytes ⋆ Rp) m)
    (hle : a0.toNat + a1.toNat ≤ (d.litsForNode tid.toNat).size)
    (hLbase : aLbase.val =
      (if tid.toNat < (probHdrAt in0).toWire.nNodes.toNat then
         in0Ptr + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.litOff
       else
         certPtr + BitVec.ofNat 64 (certHdrAt cert).toWire.layout.litXOff) +
      BitVec.setWidth 64 a0.toBitVec * (8 : Val i64))
    (hCnt : aCnt.val = BitVec.setWidth 64 a1.toBitVec)
    (hProg : aProg.val = progPtr)
    (hk : ∀ (limbs : List UInt64) (r : BitVec 64),
      extractLitLimbs? (d.litsForNode tid.toNat) a0.toNat a1.toNat = some limbs →
      limbs.length = a1.toNat →
      (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → 0 < aW.val.toNat ∧
        ∀ assign, BvpEvalBv nodes assign aNid.val.toNat aW.val.toNat
          (BitVec.ofNat aW.val.toNat (limbsToNat limbs))) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "cpc_bvp_check_limbs_const" (aLbase, aCnt, aProg, aNid, aW, ()) k) m := by
  obtain ⟨base, bs, byteOff, limbs, hex, hlbEq, hlen, hbsFit, hbnd, hget, hbsOr⟩ :=
    litsForNode_limbs_props hctx (by cases d; exact hle)
  have hex' : extractLitLimbs? (d.litsForNode tid.toNat) a0.toNat a1.toNat = some limbs := by
    cases d; exact hex
  have hmBs : ∃ R₁, (bytes base bs ⋆ R₁) m := by
    rcases hbsOr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨bytes certPtr cert ⋆ Rdag, sep_cast hmDag (by ac_rfl)⟩
    · exact ⟨bytes in0Ptr in0 ⋆ Rdag, sep_cast hmDag (by ac_rfl)⟩
  apply wp_call_of_spec; dsimp only [vals]; rw [hLbase, hCnt, hProg]
  exact hLimbs _ m _ X ⟨base, bs, byteOff, limbs, progBytes, vars, cwords, nodes, prog,
    hlbEq, hlen.trans (by rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]),
    hbsFit, hbnd, hget, hmBs, hp, h60, hpFit, ⟨Rp, hmProg⟩,
    fun r hr hok => hk limbs r hex' hlen hr hok⟩

public theorem cpc_bvp_check_int_proj_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hLitB : Γ.Has "cpc_node_lit_base" cpcNodeLitBaseSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hC32 : Γ.Has "cpc_bvp_check_u32_const" cpcBvpCheckU32ConstSpec)
    (hLimbs : Γ.Has "cpc_bvp_check_limbs_const" cpcBvpCheckLimbsConstSpec)
    (hNeg : Γ.Has "cpc_bvp_check_neg" cpcBvpCheckNegSpec)
    (hExt : Γ.Has "cpc_bvp_check_ext" cpcBvpCheckExtSpec) :
    ∀ xs m Q X, cpcBvpCheckIntProjSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_int_proj_body xs m Q X := by
  rintro ⟨workPtr, progPtr, tmapPtr, intTid, bvpNid, wAndSafe, ⟨⟩⟩ m Q X
    ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap,
     hP, htidT, _hsortInt, hw32, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, rom,
    allSorts, allSyms, allNodes, ws, F, hctx, _, _, hstEq, hmFull⟩ := hP.dag
  obtain ⟨bval₀, ival₀, holds₀, hHom₀⟩ := artDagHom_exists_of_rawDagCtx hctx
  obtain ⟨hdag, hnbEq, _, hstIn0, hstCert, _, ⟨Rst, hmSt⟩, ⟨Rdag, hmDag⟩, hspAll⟩ :=
    artDag_setup hctx hstEq hmFull
  obtain ⟨Rp, hmProg⟩ := hP.progMem
  obtain ⟨Rt, hmTmap⟩ := hP.tmapMem
  have htidD : intTid.toNat < d.nNodes := Nat.lt_of_lt_of_le htidT hP.tmapBound.1
  obtain ⟨nr, hnr⟩ := art_dagView_nodeRec?_of_lt htidD
  have hnb := nodeRec_bounds_of_rawDagCtx hctx htidD hnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, hIn1B, _, _, hLitB0, _, _⟩
  let wBv := wAndSafe >>> (OfNat.ofNat 1 : Nat)
  let nsBv := wAndSafe &&& (1 : Val i64)
  have hwDef : wBv.toNat = (wAndSafe >>> 1).toNat := rfl
  have hnsTrue_iff : ((wAndSafe &&& 1#64) != 0#64) = true → nsBv = 1#64 := by
    intro h
    have hne : nsBv ≠ 0#64 := bne_iff_ne.mp h
    have hlt2 : nsBv.toNat < 2 := by
      dsimp only [nsBv]
      rw [BitVec.toNat_and, show (1 : Val i64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    have hne0 : nsBv.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
    exact BitVec.eq_of_toNat_eq (by change nsBv.toNat = 1; omega)
  unfold Func.wp cpc_bvp_check_int_proj_body
  jzr hret0, hwNeB; have hwPos : 0 < wBv.toNat := bv64_ne0_pos (jnz_ne hwNeB)
  c0s; refine wp_st_in0 hmSt rfl hstIn0 ?_
  c0s; refine wp_st_cert hmSt rfl hstCert ?_
  c0s; refine wp_dag_naddr hAddr hdag hmDag rfl rfl (hnbEq.symm ▸ htidD) fun ⟨Rn, hmNode⟩ => ?_
  dsimp only [Arg.val] at hmNode ⊢; c0s
  refine wp_nr_a0 hmNode rfl ?_; rw [ha0Eq]; c0s
  refine wp_nr_a1 hmNode rfl ?_; rw [ha1Eq]; c0s
  refine wp_nr_opar hmNode rfl ?_; c0s
  refine wp_nr_opar hmNode rfl ?_; c0s
  have ha1N : (BitVec.setWidth 64 nr.a1.toBitVec).toNat = nr.a1.toNat := by
    rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]
  refine wp_jnz_split' (fun harLitB => ?_) (fun _ => ?_)
  · have harLit : nr.ar = .literal := arity_eq_of_bv32 harEq (jnz_eq_t harLitB) rfl
    have hlitFit : nr.a0.toNat + nr.a1.toNat ≤ (d.litsForNode intTid.toNat).size := hLitB0 harLit
    have stepSafe {body : Tup Val [] → Expr Val Cont [i64]}
        {entry : Tup Cont [[]] → Expr Val Cont [i64]}
        (he : ∀ J : Cont [],
          entry (J, ()) =
            (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var nsBv, Arg.imm 1, ())) fun c =>
              .jnz (Arg.var c.fst)
                (.let_ (Op.mk (.cmp .uge i64 .bool (by decide))
                    (Arg.var (BitVec.setWidth 64 nr.a1.toBitVec), Arg.imm 0x400000, ())) fun c1 =>
                  .jnz (Arg.var c1.fst) (.ret (Arg.imm 0, ()))
                    (.let_ (Op.mk (.mul i64)
                        (Arg.var (BitVec.setWidth 64 nr.a1.toBitVec), Arg.imm 64, ())) fun m1 =>
                      .let_ (Op.mk (.add i64) (Arg.var m1.fst, Arg.imm 1, ())) fun m2 =>
                      .let_ (Op.mk (.cmp .ugt i64 .bool (by decide))
                          (Arg.var m2.fst, Arg.var wBv, ())) fun c2 =>
                      .jnz (Arg.var c2.fst) (.ret (Arg.imm 0, ())) (.jump J ())))
                (.jump J ())))
        (hk : (nsBv = 1#64 → nr.a1.toNat * 64 + 1 ≤ wBv.toNat) → wp Γ Q X (body ()) m) :
        wp Γ Q X (.group (sig := [[]]) (fun _ => .cons body .nil) entry) m := by
      refine art_wp_join_grp_mem (ts := [])
        (fun () => nsBv = 1#64 → nr.a1.toNat * 64 + 1 ≤ wBv.toNat)
        (fun ⟨⟩ h => hk h) (fun J hJ => ?_)
      rw [he J]
      c0s; refine wp_jnz_split' (fun _ => ?_)
        (fun hnsNe1B => by c0fg; exact hJ () fun h => absurd h (jnz_ne hnsNe1B))
      jzr hret0, ha1LtB
      have ha1Lt : nr.a1.toNat < 0x400000 := by
        have := jnz_lt_of_ule_f ha1LtB; rwa [ha1N] at this
      jzr hret0, hleWB
      have hleW : nr.a1.toNat * 64 + 1 ≤ wBv.toNat := by
        have h := jnz_ge_of_ult_f hleWB
        have hm1 : (BitVec.setWidth 64 nr.a1.toBitVec * (64 : Val i64) + (1 : Val i64)).toNat =
            nr.a1.toNat * 64 + 1 := by
          rw [BitVec.toNat_add, BitVec.toNat_mul, ha1N,
            show (64 : Val i64).toNat = 64 from rfl, show (1 : Val i64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rwa [hm1] at h
      c0fg; exact hJ () fun _ => hleW
    c0s; refine wp_jnz_split' (fun hopPosB => ?_) (fun _ => ?_)
    · have hopPos : nr.op = NodeOp.intPos.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopPosB) rfl
      c0s; refine stepSafe (fun _ => rfl) fun hsafe => ?_
      c0call hLitB; refine ⟨in0, cert, Rdag, hdag, hmDag, ?_⟩; dsimp only; c0s
      refine wp_bvp_limbs_const (tid := intTid) (a0 := nr.a0) (a1 := nr.a1)
        hLimbs hctx hmDag hP.parsed hP.progFit.1 hP.progFit.2 hmProg hlitFit rfl rfl rfl
        fun limbs rc hex hlen hrc hok => ?_
      c0fg; refine hQ rc hrc fun h1 => ⟨hwPos, fun bval ival holds assign hHom _ => ?_⟩
      have hival := ((hHom.intLit intTid.toNat htidD nr limbs hnr harLit hex).1 hopPos)
      rw [hival, BitVec.ofInt_natCast]
      refine ⟨(hok h1).2 assign, fun hns => ?_⟩
      have hbw := hsafe (hnsTrue_iff hns)
      have hltPow : limbsToNat limbs < 2 ^ (wBv.toNat - 1) :=
        Nat.lt_of_lt_of_le (limbsToNat_lt_pow64 limbs)
          (Nat.pow_le_pow_right (by decide) (by rw [hlen]; omega))
      rw [← BitVec.ofInt_natCast]
      exact bv_ofInt_toInt_eq hwPos
        (by have : (0 : Int) ≤ (2 ^ (wBv.toNat - 1) : Nat) := Int.natCast_nonneg _; simp at this
            omega)
        (by exact_mod_cast hltPow)
    · c0s; refine wp_jnz_split' (fun hopNegB => ?_) (fun _ => by c0fg; exact hret0)
      have hopNeg : nr.op = NodeOp.intNeg.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopNegB) rfl
      c0s; refine stepSafe (fun _ => rfl) fun hsafe => ?_
      c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
        hmProg, fun nx _ => ?_⟩
      c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
        hmProg, fun cnode _ => ?_⟩
      jzr_ hret0
      c0call hNeg; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
        hP.progFit.2, hmProg, fun rcN hrcN hokN => ?_⟩
      jzr hret0, hrcNB; have hrcN1 : rcN = 1#64 := hrcN.resolve_left (jnz_ne hrcNB)
      c0call hLitB; refine ⟨in0, cert, Rdag, hdag, hmDag, ?_⟩; dsimp only; c0s
      refine wp_bvp_limbs_const (tid := intTid) (a0 := nr.a0) (a1 := nr.a1)
        hLimbs hctx hmDag hP.parsed hP.progFit.1 hP.progFit.2 hmProg hlitFit rfl rfl rfl
        fun limbs rc hex hlen hrc hok => ?_
      c0fg; refine hQ rc hrc fun h1 => ⟨hwPos, fun bval ival holds assign hHom _ => ?_⟩
      have hival := ((hHom.intLit intTid.toNat htidD nr limbs hnr harLit hex).2 hopNeg)
      rw [hival]
      have hnegEv := (hokN hrcN1).2.2 assign _ ((hok h1).2 assign)
      dsimp only [Arg.val] at hnegEv
      rw [← bv_ofInt_neg_nat] at hnegEv
      refine ⟨hnegEv, fun hns => ?_⟩
      have hbw := hsafe (hnsTrue_iff hns)
      have hltPow : limbsToNat limbs < 2 ^ (wBv.toNat - 1) :=
        Nat.lt_of_lt_of_le (limbsToNat_lt_pow64 limbs)
          (Nat.pow_le_pow_right (by decide) (by rw [hlen]; omega))
      have hposPow : (0 : Int) < 2 ^ (wBv.toNat - 1) := by
        have : (0 : Nat) < 2 ^ (wBv.toNat - 1) := Nat.two_pow_pos _
        exact_mod_cast this
      have hltI : ((limbsToNat limbs : Nat) : Int) < 2 ^ (wBv.toNat - 1) := by exact_mod_cast hltPow
      exact bv_ofInt_toInt_eq hwPos (by omega) (by omega)
  · jzr hret0, har1B
    have har1 : nr.ar = .inline1 := arity_eq_of_bv32 harEq (jnz_eq har1B) rfl
    have ha0Lt : nr.a0.toNat < intTid.toNat := (hIn1B har1).1
    c0s; refine wp_jnz_split' (fun hopSzB => ?_) (fun _ => ?_)
    · have hopSz : nr.op = NodeOp.bvSize.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopSzB) rfl
      refine art_wp_join_grp_mem (ts := []) (fun () => nsBv = 1#64 → 33 ≤ wBv.toNat)
        (fun ⟨⟩ hsafe => ?_)
        (fun _ hJsz => by
          c0s; refine wp_jnz_split' (fun _ => ?_)
            (fun hne => by c0fg; exact hJsz () fun h => absurd h (jnz_ne hne))
          jzr hret0, hge33B
          c0fg; exact hJsz () fun _ => jnz_ge_of_ult_f hge33B)
      c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
        (by dsimp only [Arg.val]; rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha0Lt htidD)
        fun hsp0 => ?_
      dsimp only [Arg.val] at hsp0; rw [UInt32.toNat_toBitVec] at hsp0
      let xwBv := rawNodeSpack in0 cert nr.a0.toNat &&& (0xFFFFFFFF : Val i64)
      have hxw32 : xwBv.toNat < 2 ^ 32 := by
        dsimp only [xwBv]; rw [spack_low32_eq]; exact (BitVec.setWidth 32 _).isLt
      c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
        hP.progFit.2, by simpa only [xwBv, UInt32.toNat_toBitVec] using hxw32, hmProg,
        fun rc hrc hok => ?_⟩
      c0fg; refine hQ rc hrc fun h1 => ⟨hwPos, fun bval ival holds assign hHom _ => ?_⟩
      obtain ⟨xw, _, hxw28, hs0, hival⟩ :=
        (hHom.in1 intTid.toNat htidD nr hnr har1).2.2.2.2.2.2.1 hopSz
      have hxwEq : xwBv.toNat = xw := (spack_of_bv hs0 hsp0).2.2.2
      rw [hival, BitVec.ofInt_natCast]
      have hev := (hok h1).2.2 assign
      rw [UInt32.toNat_toBitVec] at hev; change BvpEvalBv _ _ _ _ (BitVec.ofNat _ xwBv.toNat) at hev
      rw [hxwEq] at hev
      refine ⟨hev, fun hns => ?_⟩
      have hw33 := hsafe (hnsTrue_iff hns)
      have hltPow : xw < 2 ^ (wBv.toNat - 1) :=
        Nat.lt_of_lt_of_le (by omega : xw < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [← BitVec.ofInt_natCast]
      exact bv_ofInt_toInt_eq hwPos
        (by have : (0 : Int) ≤ (2 ^ (wBv.toNat - 1) : Nat) := Int.natCast_nonneg _; simp at this
            omega)
        (by exact_mod_cast hltPow)
    · c0s; refine wp_jnz_split' (fun hopUbvB => ?_) (fun _ => ?_)
      · have hopUbv : nr.op = NodeOp.ubvToInt.toUInt16 :=
          u16_eq_of_bv32 hopEq (jnz_eq_t hopUbvB) rfl
        obtain ⟨xw, hxwPos, hs0⟩ :=
          (hHom₀.in1 intTid.toNat htidD nr hnr har1).2.2.2.2.2.2.2.1 hopUbv
        c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
          (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
        let bx := auxRd32 tmapBs (4 * nr.a0.toNat)
        jzr hret0, hbxNeB; have hbxNe := jnz_ne hbxNeB
        c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
          (by dsimp only [Arg.val]; rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha0Lt htidD)
          fun hsp0 => ?_
        dsimp only [Arg.val] at hsp0; rw [UInt32.toNat_toBitVec] at hsp0
        let xwBv := rawNodeSpack in0 cert nr.a0.toNat &&& (0xFFFFFFFF : Val i64)
        have hxwEq : xwBv.toNat = xw := (spack_of_bv hs0.1 hsp0).2.2.2
        have hxw28 : xw < 2 ^ 28 := (spack_of_bv hs0.1 hsp0).2.1
        refine art_wp_join_grp_mem (ts := []) (fun () => nsBv = 1#64 → xw + 1 ≤ wBv.toNat)
          (fun ⟨⟩ hsafe => ?_)
          (fun _ hJubv => by
            c0s; refine wp_jnz_split' (fun _ => ?_)
              (fun hne => by c0fg; exact hJubv () fun h => absurd h (jnz_ne hne))
            jzr hret0, hgeB
            have hge := jnz_ge_of_ult_f hgeB
            rw [UInt32.toNat_toBitVec] at hge
            change (xwBv + (1 : Val i64)).toNat ≤ wBv.toNat at hge
            rw [BitVec.toNat_add, hxwEq, show (1 : Val i64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)] at hge
            c0fg; exact hJubv () fun _ => hge)
        have safeProof (bval : (w : Nat) → Nat → BitVec w) (ival : Nat → Int)
            (hival : ival intTid.toNat = ((bval xw nr.a0.toNat).toNat : Int))
            (hns : ((wAndSafe &&& 1#64) != 0#64) = true) :
            (BitVec.ofInt wBv.toNat (ival intTid.toNat)).toInt = ival intTid.toNat := by
          have hle := hsafe (hnsTrue_iff hns)
          have hltPow : (bval xw nr.a0.toNat).toNat < 2 ^ (wBv.toNat - 1) :=
            Nat.lt_of_lt_of_le (bval xw nr.a0.toNat).isLt
              (Nat.pow_le_pow_right (by decide) (by omega))
          rw [hival]
          exact bv_ofInt_toInt_eq hwPos
            (by have : (0 : Int) ≤ (2 ^ (wBv.toNat - 1) : Nat) := Int.natCast_nonneg _; simp at this
                omega)
            (by exact_mod_cast hltPow)
        c0s; refine wp_jnz_split' (fun hwEqB => ?_) (fun hwNeXwB => ?_)
        · have hwEqXw : wBv.toNat = xw := by
            have h := congrArg BitVec.toNat (jnz_eq_t hwEqB)
            rw [UInt32.toNat_toBitVec] at h; exact h.trans hxwEq
          jzr hret0, hnidBxB; have hnidBx := jnz_eq hnidBxB
          c0fg; refine hQ 1#64 (Or.inr rfl) fun _ =>
            ⟨hwPos, fun bval ival holds assign hHom htmap => ?_⟩
          obtain ⟨xw', _, hs0', hival⟩ :=
            (hHom.in1 intTid.toNat htidD nr hnr har1).2.2.2.2.2.2.2.1 hopUbv
          cases SmtSort.bv.inj (hs0.1.symm.trans hs0')
          refine ⟨?_, safeProof bval ival hival⟩
          have hbxEv := artTmap_get_bv htmap ha0Lt rfl
            (fun h => hbxNe (BitVec.eq_of_toNat_eq h)) hs0.1
          rw [← congrArg BitVec.toNat hnidBx] at hbxEv
          rw [hival, bv_ofInt_ubvToInt]
          revert hbxEv; generalize wBv.toNat = wn at hwEqXw ⊢; subst hwEqXw
          intro hbxEv; simpa [BitVec.zeroExtend, BitVec.setWidth_eq] using hbxEv
        · c0s; refine wp_jnz_split' (fun hwLtB => ?_) (fun hwGeB => ?_)
          · have hwLtXw : wBv.toNat < xw := by
              have h := jnz_lt_of_ult_t hwLtB
              rw [UInt32.toNat_toBitVec] at h; exact hxwEq ▸ h
            c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
              fun rc hrc hok => ?_⟩
            c0fg; refine hQ rc hrc fun h1 => ⟨hwPos, fun bval ival holds assign hHom htmap => ?_⟩
            obtain ⟨xw', _, hs0', hival⟩ :=
              (hHom.in1 intTid.toNat htidD nr hnr har1).2.2.2.2.2.2.2.1 hopUbv
            cases SmtSort.bv.inj (hs0.1.symm.trans hs0')
            refine ⟨?_, safeProof bval ival hival⟩
            obtain ⟨hbL, hbO, hbW, hbLo, hbA⟩ := hok h1
            have hbxEv := artTmap_get_bv htmap ha0Lt rfl
              (fun h => hbxNe (BitVec.eq_of_toNat_eq h)) hs0.1
            have hex := bvpEvalBv_extract hP.parsed hbL hbO hbW hbLo hbA hbxEv
            change BvpEvalBv nodes assign bvpNid.toNat wBv.toNat
              (BitVec.extractLsb' 0 wBv.toNat (bval xw nr.a0.toNat)) at hex
            rwa [bv_extract_zero_eq_ofInt_ubv (Nat.le_of_lt hwLtXw), ← hival] at hex
          · have hwGtXw : xw < wBv.toNat := by
              have hge := jnz_ge_of_ult_f hwGeB
              rw [UInt32.toNat_toBitVec] at hge; change xwBv.toNat ≤ wBv.toNat at hge
              have hne : wBv.toNat ≠ xw := fun h =>
                jnz_ne hwNeXwB (BitVec.eq_of_toNat_eq (by
                  rw [UInt32.toNat_toBitVec]; exact h.trans hxwEq.symm))
              omega
            have hsubNat : (wBv - (rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&&
                (0xFFFFFFFF : Val i64))).toNat = wBv.toNat - xw := by
              rw [UInt32.toNat_toBitVec]
              change (wBv - xwBv).toNat = wBv.toNat - xw
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hxwEq]
            have hshP := bv_shl1_props
              (d := wBv - (rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&& (0xFFFFFFFF : Val i64)))
              (by rw [hsubNat]; change wBv.toNat - xw < 2 ^ 60; omega)
            c0call hExt; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed,
              hP.progFit.1, hP.progFit.2,
              by change xwBv.toNat > 0; rw [hxwEq]; exact hxwPos,
              by change xwBv.toNat +
                   (((wBv - (rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&&
                     (0xFFFFFFFF : Val i64))) <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat < 2 ^ 60
                 rw [hxwEq, hshP.1, hsubNat]; omega,
              hmProg, fun rc hrc hok => ?_⟩
            c0fg; refine hQ rc hrc fun h1 => ⟨hwPos, fun bval ival holds assign hHom htmap => ?_⟩
            obtain ⟨xw', _, hs0', hival⟩ :=
              (hHom.in1 intTid.toNat htidD nr hnr har1).2.2.2.2.2.2.2.1 hopUbv
            cases SmtSort.bv.inj (hs0.1.symm.trans hs0')
            refine ⟨?_, safeProof bval ival hival⟩
            have hbxEv := artTmap_get_bv htmap ha0Lt rfl
              (fun h => hbxNe (BitVec.eq_of_toNat_eq h)) hs0.1
            have hspXw : (rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&&
                (0xFFFFFFFF : Val i64)).toNat = xw := by
              simpa only [xwBv, UInt32.toNat_toBitVec] using hxwEq
            have hex := hok h1 assign _ (hspXw.symm ▸ hbxEv)
            have hex' := hex; dsimp only [wBv, lift2] at hshP hex'
            simp only [hshP.2.1, Bool.false_eq_true, ↓reduceIte] at hex'
            have hsumW : (rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&&
                (0xFFFFFFFF : Val i64)).toNat +
                (((wAndSafe >>> OfNat.ofNat 1 - (rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&&
                  (0xFFFFFFFF : Val i64))) <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat = wBv.toNat := by
              change (rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&& (0xFFFFFFFF : Val i64)).toNat +
                (((wBv - (rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&&
                  (0xFFFFFFFF : Val i64))) <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat = wBv.toNat
              rw [hspXw, hshP.1, hsubNat]; omega
            rw [hival, bv_ofInt_ubvToInt]
            have hcast : ∀ (xw0 : Nat) (_ : xw0 = xw) (k0 : Nat) (_ : xw0 + k0 = wBv.toNat),
                BvpEvalBv nodes assign bvpNid.toNat (xw0 + k0)
                  (BitVec.zeroExtend (xw0 + k0) (bval xw0 nr.a0.toNat)) →
                BvpEvalBv nodes assign bvpNid.toNat wBv.toNat
                  (BitVec.zeroExtend wBv.toNat (bval xw nr.a0.toNat)) := by
              rintro _ rfl k0 hsum hv; rwa [hsum] at hv
            exact hcast _ hspXw _ hsumW hex'
      · c0s; refine wp_jnz_split' (fun hopSbvB => ?_) (fun _ => by c0fg; exact hret0)
        have hopSbv : nr.op = NodeOp.sbvToInt.toUInt16 :=
          u16_eq_of_bv32 hopEq (jnz_eq_t hopSbvB) rfl
        obtain ⟨xw, hxwPos, hs0⟩ :=
          (hHom₀.in1 intTid.toNat htidD nr hnr har1).2.2.2.2.2.2.2.2 hopSbv
        c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
          (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
        let bx := auxRd32 tmapBs (4 * nr.a0.toNat)
        jzr hret0, hbxNeB; have hbxNe := jnz_ne hbxNeB
        c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
          (by dsimp only [Arg.val]; rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha0Lt htidD)
          fun hsp0 => ?_
        dsimp only [Arg.val] at hsp0; rw [UInt32.toNat_toBitVec] at hsp0
        let xwBv := rawNodeSpack in0 cert nr.a0.toNat &&& (0xFFFFFFFF : Val i64)
        have hxwEq : xwBv.toNat = xw := (spack_of_bv hs0.1 hsp0).2.2.2
        have hxw28 : xw < 2 ^ 28 := (spack_of_bv hs0.1 hsp0).2.1
        refine art_wp_join_grp_mem (ts := []) (fun () => nsBv = 1#64 → xw ≤ wBv.toNat)
          (fun ⟨⟩ hsafe => ?_)
          (fun _ hJsbv => by
            c0s; refine wp_jnz_split' (fun _ => ?_)
              (fun hne => by c0fg; exact hJsbv () fun h => absurd h (jnz_ne hne))
            jzr hret0, hgeB
            have hge := jnz_ge_of_ult_f hgeB
            rw [UInt32.toNat_toBitVec] at hge; change xwBv.toNat ≤ wBv.toNat at hge
            rw [hxwEq] at hge
            c0fg; exact hJsbv () fun _ => hge)
        have safeProof (bval : (w : Nat) → Nat → BitVec w) (ival : Nat → Int)
            (hival : ival intTid.toNat = (bval xw nr.a0.toNat).toInt)
            (hns : ((wAndSafe &&& 1#64) != 0#64) = true) :
            (BitVec.ofInt wBv.toNat (ival intTid.toNat)).toInt = ival intTid.toNat := by
          have hle := hsafe (hnsTrue_iff hns)
          rw [hival, bv_ofInt_sbvToInt, BitVec.toInt_signExtend_of_le hle]
        c0s; refine wp_jnz_split' (fun hwEqB => ?_) (fun hwNeXwB => ?_)
        · have hwEqXw : wBv.toNat = xw := by
            have h := congrArg BitVec.toNat (jnz_eq_t hwEqB)
            rw [UInt32.toNat_toBitVec] at h; exact h.trans hxwEq
          jzr hret0, hnidBxB; have hnidBx := jnz_eq hnidBxB
          c0fg; refine hQ 1#64 (Or.inr rfl) fun _ =>
            ⟨hwPos, fun bval ival holds assign hHom htmap => ?_⟩
          obtain ⟨xw', _, hs0', hival⟩ :=
            (hHom.in1 intTid.toNat htidD nr hnr har1).2.2.2.2.2.2.2.2 hopSbv
          cases SmtSort.bv.inj (hs0.1.symm.trans hs0')
          refine ⟨?_, safeProof bval ival hival⟩
          have hbxEv := artTmap_get_bv htmap ha0Lt rfl
            (fun h => hbxNe (BitVec.eq_of_toNat_eq h)) hs0.1
          rw [← congrArg BitVec.toNat hnidBx] at hbxEv
          rw [hival, bv_ofInt_sbvToInt]
          revert hbxEv; generalize wBv.toNat = wn at hwEqXw ⊢; subst hwEqXw
          intro hbxEv; simpa [BitVec.signExtend_eq] using hbxEv
        · c0s; refine wp_jnz_split' (fun hwLtB => ?_) (fun hwGeB => ?_)
          · have hwLtXw : wBv.toNat < xw := by
              have h := jnz_lt_of_ult_t hwLtB
              rw [UInt32.toNat_toBitVec] at h; exact hxwEq ▸ h
            c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
              fun rc hrc hok => ?_⟩
            c0fg; refine hQ rc hrc fun h1 => ⟨hwPos, fun bval ival holds assign hHom htmap => ?_⟩
            obtain ⟨xw', _, hs0', hival⟩ :=
              (hHom.in1 intTid.toNat htidD nr hnr har1).2.2.2.2.2.2.2.2 hopSbv
            cases SmtSort.bv.inj (hs0.1.symm.trans hs0')
            refine ⟨?_, safeProof bval ival hival⟩
            obtain ⟨hbL, hbO, hbW, hbLo, hbA⟩ := hok h1
            have hbxEv := artTmap_get_bv htmap ha0Lt rfl
              (fun h => hbxNe (BitVec.eq_of_toNat_eq h)) hs0.1
            have hex := bvpEvalBv_extract hP.parsed hbL hbO hbW hbLo hbA hbxEv
            change BvpEvalBv nodes assign bvpNid.toNat wBv.toNat
              (BitVec.extractLsb' 0 wBv.toNat (bval xw nr.a0.toNat)) at hex
            rwa [bv_extract_zero_eq_ofInt_sbv (Nat.le_of_lt hwLtXw), ← hival] at hex
          · have hwGtXw : xw < wBv.toNat := by
              have hge := jnz_ge_of_ult_f hwGeB
              rw [UInt32.toNat_toBitVec] at hge; change xwBv.toNat ≤ wBv.toNat at hge
              have hne : wBv.toNat ≠ xw := fun h =>
                jnz_ne hwNeXwB (BitVec.eq_of_toNat_eq (by
                  rw [UInt32.toNat_toBitVec]; exact h.trans hxwEq.symm))
              omega
            have hsubNat : (wBv - (rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&&
                (0xFFFFFFFF : Val i64))).toNat = wBv.toNat - xw := by
              rw [UInt32.toNat_toBitVec]
              change (wBv - xwBv).toNat = wBv.toNat - xw
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hxwEq]
            have hshP := bv_shl1_props
              (d := wBv - (rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&& (0xFFFFFFFF : Val i64)))
              (by rw [hsubNat]; change wBv.toNat - xw < 2 ^ 60; omega)
            c0call hExt; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed,
              hP.progFit.1, hP.progFit.2,
              by change xwBv.toNat > 0; rw [hxwEq]; exact hxwPos,
              by change xwBv.toNat +
                   ((((wBv - (rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&&
                     (0xFFFFFFFF : Val i64))) <<< (OfNat.ofNat 1 : Nat)) |||
                     (1 : Val i64)) >>> 1).toNat < 2 ^ 60
                 rw [hxwEq, hshP.2.2.1, hsubNat]; omega,
              hmProg, fun rc hrc hok => ?_⟩
            c0fg; refine hQ rc hrc fun h1 => ⟨hwPos, fun bval ival holds assign hHom htmap => ?_⟩
            obtain ⟨xw', _, hs0', hival⟩ :=
              (hHom.in1 intTid.toNat htidD nr hnr har1).2.2.2.2.2.2.2.2 hopSbv
            cases SmtSort.bv.inj (hs0.1.symm.trans hs0')
            refine ⟨?_, safeProof bval ival hival⟩
            have hbxEv := artTmap_get_bv htmap ha0Lt rfl
              (fun h => hbxNe (BitVec.eq_of_toNat_eq h)) hs0.1
            have hspXw : (rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&&
                (0xFFFFFFFF : Val i64)).toNat = xw := by
              simpa only [xwBv, UInt32.toNat_toBitVec] using hxwEq
            have hex := hok h1 assign _ (hspXw.symm ▸ hbxEv)
            have hex' := hex; dsimp only [wBv, lift2] at hshP hex'
            simp only [hshP.2.2.2, ↓reduceIte] at hex'
            have hsumW : (rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&&
                (0xFFFFFFFF : Val i64)).toNat +
                ((((wAndSafe >>> OfNat.ofNat 1 - (rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&&
                  (0xFFFFFFFF : Val i64))) <<< (OfNat.ofNat 1 : Nat)) |||
                  (1 : Val i64)) >>> 1).toNat = wBv.toNat := by
              change (rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&& (0xFFFFFFFF : Val i64)).toNat +
                ((((wBv - (rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&&
                  (0xFFFFFFFF : Val i64))) <<< (OfNat.ofNat 1 : Nat)) |||
                  (1 : Val i64)) >>> 1).toNat = wBv.toNat
              rw [hspXw, hshP.2.2.1, hsubNat]; omega
            rw [hival, bv_ofInt_sbvToInt]
            have hcast : ∀ (xw0 : Nat) (_ : xw0 = xw) (k0 : Nat) (_ : xw0 + k0 = wBv.toNat),
                BvpEvalBv nodes assign bvpNid.toNat (xw0 + k0)
                  (BitVec.signExtend (xw0 + k0) (bval xw0 nr.a0.toNat)) →
                BvpEvalBv nodes assign bvpNid.toNat wBv.toNat
                  (BitVec.signExtend wBv.toNat (bval xw nr.a0.toNat)) := by
              rintro _ rfl k0 hsum hv; rwa [hsum] at hv
            exact hcast _ hspXw _ hsumW hex'

/-! ## 4. WP Proof for `cpc_bvp_check_bv_simple` (`16`) -/

public theorem cpc_bvp_check_bv_simple_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hLitB : Γ.Has "cpc_node_lit_base" cpcNodeLitBaseSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec)
    (hMU : Γ.Has "cpc_bvp_match_un" cpcBvpMatchUnSpec)
    (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hLimbs : Γ.Has "cpc_bvp_check_limbs_const" cpcBvpCheckLimbsConstSpec)
    (hNeg : Γ.Has "cpc_bvp_check_neg" cpcBvpCheckNegSpec) :
    ∀ xs m Q X, cpcBvpCheckBvSimpleSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_bv_simple_body xs m Q X := by
  rintro ⟨workPtr, progPtr, tmapPtr, vmapPtr, tid, bvpNid, ⟨⟩⟩ m Q X
    ⟨d, progBytes, tmapBs, vmapBs, vars, cwords, nodes, prog, nVmap, nTmap, w,
     hP, htidT, hsTid, hvmap, hvLen, hvFit, ⟨Rv, hmVmap⟩, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, rom,
    allSorts, allSyms, allNodes, ws, F, hctx, _, _, hstEq, hmFull⟩ := hP.dag
  obtain ⟨hdag, hnbEq, _, hstIn0, hstCert, _, ⟨Rst, hmSt⟩, ⟨Rdag, hmDag⟩, hspAll⟩ :=
    artDag_setup hctx hstEq hmFull
  obtain ⟨Rp, hmProg⟩ := hP.progMem
  obtain ⟨Rt, hmTmap⟩ := hP.tmapMem
  obtain ⟨h32, _, _, _, _⟩ := bvp_valid_bounds hP.parsed.valid
  have htidD : tid.toNat < d.nNodes := Nat.lt_of_lt_of_le htidT hP.tmapBound.1
  obtain ⟨nr, hnr⟩ := art_dagView_nodeRec?_of_lt htidD
  have hnb := nodeRec_bounds_of_rawDagCtx hctx htidD hnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, hIn1B, hIn2B, _, hLitB0, _, _⟩
  unfold Func.wp cpc_bvp_check_bv_simple_body; c0s
  refine wp_st_in0 hmSt rfl hstIn0 ?_; c0s
  refine wp_st_cert hmSt rfl hstCert ?_; c0s
  refine wp_dag_naddr hAddr hdag hmDag rfl rfl (hnbEq.symm ▸ htidD) fun ⟨Rn, hmNode⟩ => ?_
  dsimp only [Arg.val] at hmNode ⊢; c0s
  refine wp_nr_a0 hmNode rfl ?_; rw [ha0Eq]; c0s
  refine wp_nr_a1 hmNode rfl ?_; rw [ha1Eq]; c0s
  refine wp_nr_opar hmNode rfl ?_; c0s
  refine wp_nr_opar hmNode rfl ?_; c0s
  refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl htidD fun hspTid => ?_
  dsimp only [Arg.val] at hspTid
  let wBv := rawNodeSpack in0 cert tid.toNat &&& (0xFFFFFFFF : Val i64)
  have hwEq : wBv.toNat = w := (spack_of_bv hsTid hspTid).2.2.2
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
      c0fg; refine hQ 1#64 (Or.inr rfl) fun _ bval _ holds _ _ => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
      rcases hslot with ⟨rfl, _⟩ | ⟨hbL, hbO, _, hbA⟩
      · have := u32At_lt progBytes 2
        rw [show (0xFFFFFFFF#64).toNat = 2 ^ 32 - 1 from rfl] at hslotLt
        dsimp only [u32Bound] at this; omega
      · have hvtid : (auxRd32 vmapBs (4 * slot.toNat)).toNat = tid.toNat := by
          have := congrArg BitVec.toNat (jnz_eq_t hvtidEqB)
          rwa [bv32_setWidth64_toNat] at this
        exact artVmap_eval_var_bv hP.parsed hvmap hbL hbO hbA.symm hvtid hsTid bval holds)
  c0s; refine wp_jnz_split' (fun harLitB => ?_) (fun _ => ?_)
  · have harLit : nr.ar = .literal := arity_eq_of_bv32 harEq (jnz_eq_t harLitB) rfl
    jzr hret0, hopLitB
    have hopLit : nr.op = NodeOp.bvLit.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq hopLitB) rfl
    c0call hLitB; refine ⟨in0, cert, Rdag, hdag, hmDag, ?_⟩; dsimp only; c0s
    refine wp_bvp_limbs_const (tid := tid) (a0 := nr.a0) (a1 := nr.a1)
      hLimbs hctx hmDag hP.parsed hP.progFit.1 hP.progFit.2 hmProg (by cases d; exact hLitB0 harLit)
      rfl rfl rfl fun limbs rc hex _ hrc hok => ?_
    c0fg; refine hQ rc hrc fun h1 bval _ holds hHom _ => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
    rw [hHom.bvLit tid.toNat htidD nr limbs w hnr hsTid harLit hopLit hex]
    have hev := (hok h1).2 (mkArtDagAssign d bval holds vmapBs nVmap)
    dsimp only [Arg.val] at hev
    have hcast : ∀ (w' : Nat) (hw' : w' = w),
        BvpEvalBv nodes (mkArtDagAssign d bval holds vmapBs nVmap) bvpNid.toNat w'
          (BitVec.ofNat w' (limbsToNat limbs)) →
        BvpEvalBv nodes (mkArtDagAssign d bval holds vmapBs nVmap) bvpNid.toNat w
          (BitVec.ofNat w (limbsToNat limbs)) := by rintro _ rfl h; exact h
    exact hcast wBv.toNat hwEq hev
  · c0s; refine wp_jnz_split' (fun har1B => ?_) (fun _ => ?_)
    · have har1 : nr.ar = .inline1 := arity_eq_of_bv32 harEq (jnz_eq_t har1B) rfl
      have ha0Lt : nr.a0.toNat < tid.toNat := (hIn1B har1).1
      c0s; refine wp_jnz_split' (fun hopPurB => ?_) (fun _ => ?_)
      · have hopPur : nr.op = NodeOp.purify.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopPurB) rfl
        c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
          (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
        let b0 := auxRd32 tmapBs (4 * nr.a0.toNat)
        jzr hret0, hb0NeB; have hb0Ne := jnz_ne hb0NeB
        jzr hret0, hnidB0B; have hnidB0 := jnz_eq hnidB0B
        c0fg; refine hQ 1#64 (Or.inr rfl) fun _ bval _ _ hHom htmap =>
          ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
        obtain ⟨hs0, hev⟩ := ((hHom.in1 tid.toNat htidD nr hnr har1).2.1 hopPur).1 w hsTid
        have hb0Ev := artTmap_get_bv htmap ha0Lt rfl
          (fun h => hb0Ne (BitVec.eq_of_toNat_eq h)) hs0
        rw [← congrArg BitVec.toNat hnidB0] at hb0Ev; rwa [hev]
      · c0s; refine wp_jnz_split' (fun hopNotB => ?_) (fun _ => ?_)
        · have hopNot : nr.op = NodeOp.bvnot.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopNotB) rfl
          c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
            (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
          let b0 := auxRd32 tmapBs (4 * nr.a0.toNat)
          c0call hMU; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
            fun rc hrc hok => ?_⟩
          c0fg; refine hQ rc hrc fun h1 bval _ _ hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
          obtain ⟨hbL, hbO, hbW, hbA⟩ := hok h1
          rw [hwEq] at hbW
          obtain ⟨hs0, hev⟩ := (hHom.in1 tid.toNat htidD nr hnr har1).2.2.2.1 hopNot w hsTid
          have hb0Ne : b0.toNat ≠ 0xFFFFFFFF :=
            child_ne_none_of_lt hbL (hbA ▸ (bvp_child_lt_nid hP.parsed.valid hbL).2.1 hbO)
          have hb0Ev := artTmap_get_bv htmap ha0Lt rfl hb0Ne hs0
          rw [hev]; exact (bvpEvalBv_un hP.parsed hbL hbO hbW hbA rfl hb0Ev).1 rfl
        · c0s; refine wp_jnz_split' (fun hopNegB => ?_) (fun _ => by c0fg; exact hret0)
          have hopNeg : nr.op = NodeOp.bvneg.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopNegB) rfl
          c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
            (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
          let b0 := auxRd32 tmapBs (4 * nr.a0.toNat)
          jzr hret0, hb0NeB; have hb0Ne := jnz_ne hb0NeB
          c0call hNeg; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
            hP.progFit.2, hmProg, fun rc hrc hok => ?_⟩
          c0fg; refine hQ rc hrc fun h1 bval _ holds hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
          obtain ⟨hs0, hev⟩ := (hHom.in1 tid.toNat htidD nr hnr har1).2.2.2.2.1 hopNeg w hsTid
          have hb0Ev := artTmap_get_bv htmap ha0Lt rfl
            (fun h => hb0Ne (BitVec.eq_of_toNat_eq h)) hs0
          rw [hev]
          have hcast : ∀ (w' : Nat) (hw' : w' = w),
              (∀ vx : BitVec w', BvpEvalBv nodes (mkArtDagAssign d bval holds vmapBs nVmap)
                b0.toNat w' vx →
                BvpEvalBv nodes (mkArtDagAssign d bval holds vmapBs nVmap)
                  bvpNid.toNat w' (-vx)) →
              BvpEvalBv nodes (mkArtDagAssign d bval holds vmapBs nVmap)
                bvpNid.toNat w (-(bval w nr.a0.toNat)) := by
            rintro _ rfl hf; exact hf _ hb0Ev
          exact hcast wBv.toNat hwEq ((hok h1).2.2 _)
    · jzr hret0, har2B
      have har2 : nr.ar = .inline2 := arity_eq_of_bv32 harEq (jnz_eq har2B) rfl
      jzr hret0, hopGeAndB
      jzr hret0, hopLeCatB
      have hopLo : 0x0043 ≤ nr.op.toNat := by
        have := jnz_ge_of_ult_f hopGeAndB
        change 0x0043 ≤ ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32).toNat at this
        rwa [op_u16_toNat_eq hopEq] at this
      have hopHi : nr.op.toNat ≤ 0x0055 := by
        have := jnz_ge_of_ult_f hopLeCatB
        change ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32).toNat ≤ 0x0055 at this
        rwa [op_u16_toNat_eq hopEq] at this
      have hneDt : nr.op ≠ NodeOp.dtTester.toUInt16 := fun h => by
        rw [h] at hopHi; exact absurd hopHi (by decide)
      have ⟨ha0Lt, ha1Lt⟩ : nr.a0.toNat < tid.toNat ∧ nr.a1.toNat < tid.toNat := by
        rcases hIn2B har2 with ⟨hdt, _⟩ | ⟨_, h0, h1⟩
        · exact absurd hdt hneDt
        · exact ⟨h0, h1⟩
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
      have finishBin {bvpOp : Nat} (hopC : NodeOp)
          (hEqOp : nr.op = hopC.toUInt16)
          {rc : Val i64} (hrc : rc = 0#64 ∨ rc = 1#64)
          (hok : rc = 1#64 → bvpNid.toNat < u32At progBytes 3 ∧
            bvpNodeField progBytes bvpNid.toNat 0 = bvpOp ∧
            bvpNodeField progBytes bvpNid.toNat 1 = wBv.toNat ∧
            bvpNodeField progBytes bvpNid.toNat 2 = b0.toNat ∧
            bvpNodeField progBytes bvpNid.toNat 3 = b1.toNat)
          (hEvOp : ∀ x y : BitVec w, ∃ res,
            evalArtBvBinOp? hopC.toUInt16 x y = some res ∧
            (∀ assign, BvpEvalBv nodes assign b0.toNat w x → BvpEvalBv nodes assign b1.toNat w y →
              bvpNid.toNat < u32At progBytes 3 →
              bvpNodeField progBytes bvpNid.toNat 0 = bvpOp →
              bvpNodeField progBytes bvpNid.toNat 1 = w →
              bvpNodeField progBytes bvpNid.toNat 2 = b0.toNat →
              bvpNodeField progBytes bvpNid.toNat 3 = b1.toNat →
              BvpEvalBv nodes assign bvpNid.toNat w res)) :
          Q (rc, ()) m := by
        refine hQ rc hrc fun h1 bval _ holds hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
        obtain ⟨hL, hO, hW, hA, hB⟩ := hok h1; rw [hwEq] at hW
        obtain ⟨res, heval, hmk⟩ := hEvOp (bval w nr.a0.toNat) (bval w nr.a1.toNat)
        obtain ⟨_, _, hs0, hs1, hresEq⟩ :=
          hHom.in2Bv tid.toNat htidD nr w res hnr har2 hsTid (hEqOp ▸ heval)
        rw [hresEq]
        exact hmk _ (artTmap_get_bv htmap ha0Lt rfl hb0Ne hs0)
          (artTmap_get_bv htmap ha1Lt rfl hb1Ne hs1) hL hO hW hA hB
      c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
      · c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
          fun rc hrc hok => ?_⟩
        c0fg; exact finishBin .bvand (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) hrc hok
          fun x y => ⟨x &&& y, rfl, fun _ h0 h1 hL hO hW hA hB' =>
            (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).1 rfl⟩
      c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
      · c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
          fun rc hrc hok => ?_⟩
        c0fg; exact finishBin .bvor (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) hrc hok
          fun x y => ⟨x ||| y, rfl, fun _ h0 h1 hL hO hW hA hB' =>
            (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.1 rfl⟩
      c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
      · c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
          fun rc hrc hok => ?_⟩
        c0fg; exact finishBin .bvxor (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) hrc hok
          fun x y => ⟨x ^^^ y, rfl, fun _ h0 h1 hL hO hW hA hB' =>
            (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.2.1 rfl⟩
      c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
      · c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
          fun rc hrc hok => ?_⟩
        c0fg; exact finishBin .bvadd (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) hrc hok
          fun x y => ⟨x + y, rfl, fun _ h0 h1 hL hO hW hA hB' =>
            (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.2.2.1 rfl⟩
      c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
      · c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
          fun rc hrc hok => ?_⟩
        c0fg; exact finishBin .bvmul (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) hrc hok
          fun x y => ⟨x * y, rfl, fun _ h0 h1 hL hO hW hA hB' =>
            (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.2.2.2.1 rfl⟩
      c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
      · c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
          fun rc hrc hok => ?_⟩
        c0fg; exact finishBin .bvurem (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) hrc hok
          fun x y => ⟨x % y, rfl, fun _ h0 h1 hL hO hW hA hB' =>
            (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.2.2.2.2.2.1 rfl⟩
      c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
      · c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
          fun rc hrc hok => ?_⟩
        c0fg; exact finishBin .bvshl (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) hrc hok
          fun x y => ⟨Bv.bvshl x y, rfl, fun _ h0 h1 hL hO hW hA hB' => by
            have h := (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.2.2.2.2.2.2.1 rfl
            simpa only [Bv.bvshl, BitVec.shiftLeft_eq'] using h⟩
      c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
      · c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
          fun rc hrc hok => ?_⟩
        c0fg; exact finishBin .bvlshr (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) hrc hok
          fun x y => ⟨Bv.bvlshr x y, rfl, fun _ h0 h1 hL hO hW hA hB' => by
            have h := (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.2.2.2.2.2.2.2.1 rfl
            simpa only [Bv.bvlshr, BitVec.ushiftRight_eq'] using h⟩
      c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
      · c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
          fun rc hrc hok => ?_⟩
        c0fg; exact finishBin .bvashr (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) hrc hok
          fun x y => ⟨Bv.bvashr x y, rfl, fun _ h0 h1 hL hO hW hA hB' => by
            have h := (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.2.2.2.2.2.2.2.2 rfl
            simpa only [Bv.bvashr, BitVec.sshiftRight'] using h⟩
      c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
      · have hopCat : nr.op = NodeOp.bvconcat.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
        c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
          fun rc hrc hok => ?_⟩
        c0fg; refine hQ rc hrc fun h1 bval _ _ hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
        obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1; rw [hwEq] at hW
        obtain ⟨w0, w1, _, _, _, _, hs0, hs1, hsSum, hev⟩ :=
          (hHom.in2ConcatComp tid.toNat htidD nr hnr har2).1 hopCat
        have hwSum : w = w0 + w1 := SmtSort.bv.inj (hsTid.symm.trans hsSum)
        subst hwSum; rw [hev]
        exact bvpEvalBv_append hP.parsed hL hO hW hA hB' rfl
          (artTmap_get_bv htmap ha0Lt rfl hb0Ne hs0)
          (artTmap_get_bv htmap ha1Lt rfl hb1Ne hs1)
      have finishNegBin {bvpOp : Nat} (hopC : NodeOp)
          (hEqOp : nr.op = hopC.toUInt16)
          {inner rc : Val i64}
          (hinner : (inner = 0xFFFFFFFF#64 ∧ ¬ (bvpNid.toNat < u32At progBytes 3 ∧
              bvpNodeField progBytes bvpNid.toNat 0 = opNot ∧
              bvpNodeField progBytes bvpNid.toNat 1 = wBv.toNat)) ∨
            (bvpNid.toNat < u32At progBytes 3 ∧
              bvpNodeField progBytes bvpNid.toNat 0 = opNot ∧
              bvpNodeField progBytes bvpNid.toNat 1 = wBv.toNat ∧
              inner.toNat = bvpNodeField progBytes bvpNid.toNat 2))
          (hrc : rc = 0#64 ∨ rc = 1#64)
          (hok : rc = 1#64 → inner.toNat < u32At progBytes 3 ∧
            bvpNodeField progBytes inner.toNat 0 = bvpOp ∧
            bvpNodeField progBytes inner.toNat 1 = wBv.toNat ∧
            bvpNodeField progBytes inner.toNat 2 = b0.toNat ∧
            bvpNodeField progBytes inner.toNat 3 = b1.toNat)
          (hEvOp : ∀ x y : BitVec w, ∃ innerRes,
            evalArtBvBinOp? hopC.toUInt16 x y = some (~~~innerRes) ∧
            (∀ assign (inner : Nat),
              BvpEvalBv nodes assign b0.toNat w x → BvpEvalBv nodes assign b1.toNat w y →
              inner < u32At progBytes 3 →
              bvpNodeField progBytes inner 0 = bvpOp →
              bvpNodeField progBytes inner 1 = w →
              bvpNodeField progBytes inner 2 = b0.toNat →
              bvpNodeField progBytes inner 3 = b1.toNat →
              BvpEvalBv nodes assign inner w innerRes)) :
          Q (rc, ()) m := by
        refine hQ rc hrc fun h1 bval _ _ hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
        obtain ⟨hIL, hIO, hIW, hIA, hIB⟩ := hok h1; rw [hwEq] at hIW
        rcases hinner with ⟨rfl, _⟩ | ⟨hNL, hNO, hNW, hNA⟩
        · exact absurd hIL bvp_none_lt_absurd
        rw [hwEq] at hNW
        obtain ⟨innerRes, heval, hmk⟩ := hEvOp (bval w nr.a0.toNat) (bval w nr.a1.toNat)
        obtain ⟨_, _, hs0, hs1, hresEq⟩ :=
          hHom.in2Bv tid.toNat htidD nr w (~~~innerRes) hnr har2 hsTid (hEqOp ▸ heval)
        rw [hresEq]
        have hinEv := hmk _ inner.toNat (artTmap_get_bv htmap ha0Lt rfl hb0Ne hs0)
          (artTmap_get_bv htmap ha1Lt rfl hb1Ne hs1) hIL hIO hIW hIA hIB
        exact (bvpEvalBv_un hP.parsed hNL hNO hNW hNA.symm rfl hinEv).1 rfl
      c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
      · c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
          hmProg, fun inner hinner => ?_⟩
        c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
          fun rc hrc hok => ?_⟩
        c0fg; exact finishNegBin .bvnand (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) hinner hrc hok
          fun x y => ⟨x &&& y, rfl, fun _ _ h0 h1 hL hO hW hA hB' =>
            (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).1 rfl⟩
      c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
      · c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
          hmProg, fun inner hinner => ?_⟩
        c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
          fun rc hrc hok => ?_⟩
        c0fg; exact finishNegBin .bvnor (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) hinner hrc hok
          fun x y => ⟨x ||| y, rfl, fun _ _ h0 h1 hL hO hW hA hB' =>
            (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.1 rfl⟩
      c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
      · c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
          hmProg, fun inner hinner => ?_⟩
        c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
          fun rc hrc hok => ?_⟩
        c0fg; exact finishNegBin .bvxnor (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) hinner hrc hok
          fun x y => ⟨x ^^^ y, rfl, fun _ _ h0 h1 hL hO hW hA hB' =>
            (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.2.1 rfl⟩
      c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => by c0fg; exact hret0)
      have hopSub : nr.op = NodeOp.bvsub.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
      c0call hML; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
        fun ny hny => ?_⟩
      c0call hNeg; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
        hP.progFit.2, hmProg, fun rc hrc hok => ?_⟩
      c0fg; refine hQ rc hrc fun h1 bval _ holds hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
      rcases hny with rfl | ⟨hL, hO, hW, hA, hB'⟩
      · exact absurd (hok h1).1 bvp_none_lt_absurd
      · rw [hwEq] at hW
        obtain ⟨_, _, hs0, hs1, hresEq⟩ :=
          hHom.in2Bv tid.toNat htidD nr w (bval w nr.a0.toNat - bval w nr.a1.toNat)
            hnr har2 hsTid (by rw [hopSub]; rfl)
        rw [hresEq, BitVec.sub_eq_add_neg]
        have hb0Ev := artTmap_get_bv htmap ha0Lt rfl hb0Ne hs0
        have hb1Ev := artTmap_get_bv htmap ha1Lt rfl hb1Ne hs1
        have hcast : ∀ (w' : Nat) (hw' : w' = w),
            (∀ vx : BitVec w', BvpEvalBv nodes (mkArtDagAssign d bval holds vmapBs nVmap)
              b1.toNat w' vx →
              BvpEvalBv nodes (mkArtDagAssign d bval holds vmapBs nVmap)
                ny.toNat w' (-vx)) →
            BvpEvalBv nodes (mkArtDagAssign d bval holds vmapBs nVmap)
              ny.toNat w (-(bval w nr.a1.toNat)) := by
          rintro _ rfl hf; exact hf _ hb1Ev
        exact (bvpEvalBv_bin hP.parsed hL hO hW hA hB'.symm hb0Ev
          (hcast _ hwEq ((hok h1).2.2 _))).2.2.2.1 rfl

/-! ## 5. WP Proof for `cpc_bvp_check_bv_ext` (`17`) -/

private theorem bv_rotl_zero_eq {w : Nat} (x : BitVec w) : x.rotateLeft 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv_rotr_zero_eq {w : Nat} (x : BitVec w) : x.rotateRight 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bvp_rep_one_eq {xw : Nat} (v : BitVec xw) :
    BitVec.replicate 1 v = (Nat.mul_one xw).symm ▸ v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : ∀ (m n : Nat) (h : m = n) (u : BitVec m) (j : Nat),
      (h ▸ u).getLsbD j = u.getLsbD j := by rintro _ _ rfl _ _; rfl
  rw [BitVec.getLsbD_replicate, hc _ _ (Nat.mul_one xw).symm _ i]
  have hi1 : i < xw := by omega
  simp [hi1, Nat.mod_eq_of_lt hi1]

private theorem bvp_udiv_eval_ok {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {w : Nat} (hwPos : 0 < w) {bvpNid q msk b0 b1 : Nat}
    {assign : BVExpr.Assignment} {x y : BitVec w}
    (hb0Ev : BvpEvalBv nodes assign b0 w x) (hb1Ev : BvpEvalBv nodes assign b1 w y)
    (hOL : bvpNid < u32At progBytes 3) (hOO : bvpNodeField progBytes bvpNid 0 = opOr)
    (hOW : bvpNodeField progBytes bvpNid 1 = w)
    (hOA : q = bvpNodeField progBytes bvpNid 2) (hOB : msk = bvpNodeField progBytes bvpNid 3)
    (hQL : q < u32At progBytes 3) (hQO : bvpNodeField progBytes q 0 = opUdiv)
    (hQW : bvpNodeField progBytes q 1 = w)
    (hQA : bvpNodeField progBytes q 2 = b0) (hQB : bvpNodeField progBytes q 3 = b1)
    (hmskEv : BvpEvalBv nodes assign msk w
      ((Nat.one_mul w).symm ▸ BitVec.replicate w (BitVec.ofBool (y == 0#w)))) :
    BvpEvalBv nodes assign bvpNid w (BitVec.smtUDiv x y) := by
  have hqEv := (bvpEvalBv_bin hp hQL hQO hQW hQA hQB hb0Ev hb1Ev).2.2.2.2.2.1 rfl
  have hor := (bvpEvalBv_bin hp hOL hOO hOW hOA.symm hOB.symm hqEv hmskEv).2.1 rfl
  rwa [← bv_smtUDiv_eq_or_mask hwPos]

private theorem bvp_in2Idx_hop5 {d : DagView}
    {bval : (w : Nat) → Nat → BitVec w} {ival : Nat → Int} {holds : Nat → Prop}
    (hHom : ArtDagHom d bval ival holds) {tid : Nat} (htidD : tid < d.nNodes)
    {nr : NodeRec} (hnr : d.nodeRec? tid = some nr) (har2 : nr.ar = .inline2)
    (hopLo : 0x0057 ≤ nr.op.toNat) (hopHi : nr.op.toNat ≤ 0x005B) :
    (nr.op = NodeOp.bvZeroExtend.toUInt16 ∨ nr.op = NodeOp.bvSignExtend.toUInt16 ∨
     nr.op = NodeOp.bvRepeat.toUInt16 ∨ nr.op = NodeOp.bvRotateLeft.toUInt16 ∨
     nr.op = NodeOp.bvRotateRight.toUInt16) ∧
    nr.a0.toNat < tid ∧ nr.a1.toNat < tid ∧
    ∃ xw > 0, d.nodeSortExt nr.a1.toNat = .bv xw := by
  have hop5 : nr.op = NodeOp.bvZeroExtend.toUInt16 ∨ nr.op = NodeOp.bvSignExtend.toUInt16 ∨
      nr.op = NodeOp.bvRepeat.toUInt16 ∨ nr.op = NodeOp.bvRotateLeft.toUInt16 ∨
      nr.op = NodeOp.bvRotateRight.toUInt16 := by
    have hc : nr.op.toNat = 0x0057 ∨ nr.op.toNat = 0x0058 ∨ nr.op.toNat = 0x0059 ∨
        nr.op.toNat = 0x005A ∨ nr.op.toNat = 0x005B := by omega
    rcases hc with h | h | h | h | h
    · exact Or.inl (u16_of_toNat_eq h)
    · exact Or.inr (Or.inl (u16_of_toNat_eq h))
    · exact Or.inr (Or.inr (Or.inl (u16_of_toNat_eq h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (u16_of_toNat_eq h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (u16_of_toNat_eq h))))
  refine ⟨hop5, ?_⟩
  have hi := hHom.in2Idx tid htidD nr hnr har2
  rcases hop5 with h | h | h | h | h
  · obtain ⟨h0, h1, xw, hx, hs, _⟩ := hi.2.1 h; exact ⟨h0, h1, xw, hx, hs⟩
  · obtain ⟨h0, h1, xw, hx, hs, _⟩ := hi.2.2.1 h; exact ⟨h0, h1, xw, hx, hs⟩
  · obtain ⟨h0, h1, xw, hx, hs, _⟩ := hi.2.2.2.1 h; exact ⟨h0, h1, xw, hx, hs⟩
  · obtain ⟨h0, h1, xw, hx, hs, _⟩ := hi.2.2.2.2.1 h; exact ⟨h0, h1, xw, hx, hs⟩
  · obtain ⟨h0, h1, xw, hx, hs, _⟩ := hi.2.2.2.2.2 h; exact ⟨h0, h1, xw, hx, hs⟩

private theorem bvp_ext_idx_cast {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {bval : (w : Nat) → Nat → BitVec w} {bvpNid a1 xw xw0 k k0 : Nat} {sgn sgnB : Bool}
    (hxw : xw0 = xw) (hk : k0 = k) (hsgn : sgnB = sgn)
    (hex : BvpEvalBv nodes assign bvpNid (xw0 + k0)
      (if sgnB then BitVec.signExtend (xw0 + k0) (bval xw0 a1)
       else BitVec.zeroExtend (xw0 + k0) (bval xw0 a1))) :
    BvpEvalBv nodes assign bvpNid (xw + k)
      (if sgn then BitVec.signExtend (xw + k) (bval xw a1)
       else BitVec.zeroExtend (xw + k) (bval xw a1)) := by
  subst hxw hk hsgn; exact hex

private theorem bvp_rot0_eval_ok {d : DagView} {nodes : BinTree ProgNode} {tmapBs : List UInt8}
    {bval : (w : Nat) → Nat → BitVec w} {ival : Nat → Int} {holds : Nat → Prop}
    {assign : BVExpr.Assignment} {tid bvpNid w xw k : Nat} {nr : NodeRec}
    (hHom : ArtDagHom d bval ival holds)
    (htmap : ArtDagTmapValid d bval holds assign nodes tmapBs tid)
    (htidD : tid < d.nNodes) (hnr : d.nodeRec? tid = some nr) (har2 : nr.ar = .inline2)
    (hsTid : d.nodeSortExt tid = .bv w) (hs1₀ : d.nodeSortExt nr.a1.toNat = .bv xw)
    (ha1Lt : nr.a1.toNat < tid) (hkNat : d.natLitAt? nr.a0.toNat = some k)
    (hrem0 : k % w = 0)
    (hbxNe : (auxRd32 tmapBs (4 * nr.a1.toNat)).toNat ≠ 0xFFFFFFFF)
    (hnidBx : bvpNid = (auxRd32 tmapBs (4 * nr.a1.toNat)).toNat)
    (hopRot : nr.op = NodeOp.bvRotateLeft.toUInt16 ∨ nr.op = NodeOp.bvRotateRight.toUInt16) :
    BvpEvalBv nodes assign bvpNid w (bval w tid) := by
  rcases hopRot with hL | hR
  · obtain ⟨_, _, xw', _, hs1, hkH⟩ := (hHom.in2Idx tid htidD nr hnr har2).2.2.2.2.1 hL
    cases SmtSort.bv.inj (hs1₀.symm.trans hs1)
    obtain ⟨hsEq, hev⟩ := hkH _ hkNat
    cases SmtSort.bv.inj (hsTid.symm.trans hsEq)
    have hbxEv := artTmap_get_bv htmap ha1Lt rfl hbxNe hs1
    rw [← hnidBx] at hbxEv
    rw [hev, ← bv_rotateLeft_mod, hrem0, bv_rotl_zero_eq]; exact hbxEv
  · obtain ⟨_, _, xw', _, hs1, hkH⟩ := (hHom.in2Idx tid htidD nr hnr har2).2.2.2.2.2 hR
    cases SmtSort.bv.inj (hs1₀.symm.trans hs1)
    obtain ⟨hsEq, hev⟩ := hkH _ hkNat
    cases SmtSort.bv.inj (hsTid.symm.trans hsEq)
    have hbxEv := artTmap_get_bv htmap ha1Lt rfl hbxNe hs1
    rw [← hnidBx] at hbxEv
    rw [hev, ← bv_rotateRight_mod, hrem0, bv_rotr_zero_eq]; exact hbxEv

private theorem bvp_rot_node_eval_ok {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {d : DagView} {tmapBs : List UInt8}
    {bval : (w : Nat) → Nat → BitVec w} {ival : Nat → Int} {holds : Nat → Prop}
    {assign : BVExpr.Assignment} {tid bvpNid w xw k : Nat} {nr : NodeRec}
    {dArg : Val i64} (isLeft : Bool)
    (hHom : ArtDagHom d bval ival holds)
    (htmap : ArtDagTmapValid d bval holds assign nodes tmapBs tid)
    (htidD : tid < d.nNodes) (hnr : d.nodeRec? tid = some nr) (har2 : nr.ar = .inline2)
    (hsTid : d.nodeSortExt tid = .bv w) (hs1₀ : d.nodeSortExt nr.a1.toNat = .bv xw)
    (ha1Lt : nr.a1.toNat < tid) (hkNat : d.natLitAt? nr.a0.toNat = some k)
    (hbxNe : (auxRd32 tmapBs (4 * nr.a1.toNat)).toNat ≠ 0xFFFFFFFF)
    (hd : dArg.toNat = k % w ∨ dArg.toNat = k)
    (hop : nr.op = if isLeft then NodeOp.bvRotateLeft.toUInt16 else NodeOp.bvRotateRight.toUInt16)
    (hL : bvpNid < u32At progBytes 3)
    (hO : bvpNodeField progBytes bvpNid 0 = if isLeft then opRotL else opRotR)
    (hW : bvpNodeField progBytes bvpNid 1 = w)
    (hA : bvpNodeField progBytes bvpNid 2 = (auxRd32 tmapBs (4 * nr.a1.toNat)).toNat)
    (hB' : bvpNodeField progBytes bvpNid 3 = dArg.toNat) :
    BvpEvalBv nodes assign bvpNid w (bval w tid) := by
  cases isLeft
  · simp only [Bool.false_eq_true, ↓reduceIte] at hop hO
    obtain ⟨_, _, xw', _, hs1, hkH⟩ := (hHom.in2Idx tid htidD nr hnr har2).2.2.2.2.2 hop
    cases SmtSort.bv.inj (hs1₀.symm.trans hs1)
    obtain ⟨hsEq, hev⟩ := hkH _ hkNat
    cases SmtSort.bv.inj (hsTid.symm.trans hsEq)
    have hr := (bvpEvalBv_un hp hL hO hW hA hB' (artTmap_get_bv htmap ha1Lt rfl hbxNe hs1)).2.2 rfl
    rw [hev]; rcases hd with hmod | hfull
    · rwa [hmod, bv_rotateRight_mod] at hr
    · rwa [hfull] at hr
  · simp only [↓reduceIte] at hop hO
    obtain ⟨_, _, xw', _, hs1, hkH⟩ := (hHom.in2Idx tid htidD nr hnr har2).2.2.2.2.1 hop
    cases SmtSort.bv.inj (hs1₀.symm.trans hs1)
    obtain ⟨hsEq, hev⟩ := hkH _ hkNat
    cases SmtSort.bv.inj (hsTid.symm.trans hsEq)
    have hr := (bvpEvalBv_un hp hL hO hW hA hB' (artTmap_get_bv htmap ha1Lt rfl hbxNe hs1)).2.1 rfl
    rw [hev]; rcases hd with hmod | hfull
    · rwa [hmod, bv_rotateLeft_mod] at hr
    · rwa [hfull] at hr

private theorem bvp_udiv1_mask_ok {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {msk b1 : Nat} {y : BitVec 1} (hb1Ev : BvpEvalBv nodes assign b1 1 y)
    (hok : ∀ vx : BitVec (1 : Val i64).toNat, BvpEvalBv nodes assign b1 (1 : Val i64).toNat vx →
      BvpEvalBv nodes assign msk 1 (if vx == 0#(1 : Val i64).toNat then 1#1 else 0#1)) :
    BvpEvalBv nodes assign msk 1
      ((Nat.one_mul 1).symm ▸ BitVec.replicate 1 (BitVec.ofBool (y == 0#1))) := by
  have h : BvpEvalBv nodes assign msk 1 (if y == 0#1 then 1#1 else 0#1) := hok y hb1Ev
  have hite : (if y == 0#1 then 1#1 else 0#1) = BitVec.ofBool (y == 0#1) := by
    cases (y == 0#1) <;> rfl
  rw [hite] at h
  have hrep1 (z : BitVec 1) : (Nat.one_mul 1).symm ▸ BitVec.replicate 1 z = z := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; have : i = 0 := by omega
    subst this; simp
  rwa [hrep1]

private theorem bvp_comp_eval_ok {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {d : DagView} {tmapBs : List UInt8}
    {bval : (w : Nat) → Nat → BitVec w} {ival : Nat → Int} {holds : Nat → Prop}
    {assign : BVExpr.Assignment} {tid bvpNid dNid b0 b1 w cw : Nat} {nr : NodeRec}
    (hHom : ArtDagHom d bval ival holds)
    (htmap : ArtDagTmapValid d bval holds assign nodes tmapBs tid)
    (htidD : tid < d.nNodes) (hnr : d.nodeRec? tid = some nr) (har2 : nr.ar = .inline2)
    (hopComp : nr.op = NodeOp.bvcomp.toUInt16) (hw1 : w = 1)
    (hs0₀ : d.nodeSortExt nr.a0.toNat = .bv cw)
    (ha0Lt : nr.a0.toNat < tid) (ha1Lt : nr.a1.toNat < tid)
    (hb0 : (auxRd32 tmapBs (4 * nr.a0.toNat)).toNat = b0) (hb0Ne : b0 ≠ 0xFFFFFFFF)
    (hb1 : (auxRd32 tmapBs (4 * nr.a1.toNat)).toNat = b1) (hb1Ne : b1 ≠ 0xFFFFFFFF)
    (hxor : dNid < u32At progBytes 3 ∧
      bvpNodeField progBytes dNid 0 = opXor ∧
      bvpNodeField progBytes dNid 1 = cw ∧
      bvpNodeField progBytes dNid 2 = b0 ∧
      bvpNodeField progBytes dNid 3 = b1)
    (hok : ∀ vx : BitVec cw, BvpEvalBv nodes assign dNid cw vx →
      BvpEvalBv nodes assign bvpNid 1 (if vx == 0#cw then 1#1 else 0#1)) :
    BvpEvalBv nodes assign bvpNid w (bval w tid) := by
  obtain ⟨cw', _, _, _, hs0, hs1, _, hev⟩ := (hHom.in2ConcatComp tid htidD nr hnr har2).2 hopComp
  cases SmtSort.bv.inj (hs0₀.symm.trans hs0)
  subst hw1; rw [hev]; change BvpEvalBv _ _ _ 1 (BitVec.ofBool (_ == _))
  have hxorEv := (bvpEvalBv_bin hp hxor.1 hxor.2.1 hxor.2.2.1 hxor.2.2.2.1 hxor.2.2.2.2
    (artTmap_get_bv htmap ha0Lt hb0 hb0Ne hs0)
    (artTmap_get_bv htmap ha1Lt hb1 hb1Ne hs1)).2.2.1 rfl
  have hizEv := hok _ hxorEv
  have hite : (if (bval cw nr.a0.toNat ^^^ bval cw nr.a1.toNat) == 0#cw then 1#1 else 0#1) =
      BitVec.ofBool (bval cw nr.a0.toNat == bval cw nr.a1.toNat) := by
    rw [← bv_comp_eq_is_zero_xor]
    cases ((bval cw nr.a0.toNat ^^^ bval cw nr.a1.toNat) == 0#cw) <;> rfl
  rwa [hite] at hizEv

private theorem bvp_intToBv_eval_ok {d : DagView} {nodes : BinTree ProgNode} {tmapBs : List UInt8}
    {bval : (w : Nat) → Nat → BitVec w} {ival : Nat → Int} {holds : Nat → Prop}
    {assign : BVExpr.Assignment} {tid bvpNid w w' : Nat} {nr : NodeRec}
    (hHom : ArtDagHom d bval ival holds)
    (htmap : ArtDagTmapValid d bval holds assign nodes tmapBs tid)
    (htidD : tid < d.nNodes) (hnr : d.nodeRec? tid = some nr) (har2 : nr.ar = .inline2)
    (hopI2B : nr.op = NodeOp.intToBv.toUInt16)
    (ha1Lt : nr.a1.toNat < tid) (hkNat : d.natLitAt? nr.a0.toNat = some w) (hw' : w' = w)
    (hpr : ArtDagTmapValid d bval holds assign nodes tmapBs nr.a1.toBitVec.toNat →
      BvpEvalBv nodes assign bvpNid w' (BitVec.ofInt w' (ival nr.a1.toBitVec.toNat))) :
    BvpEvalBv nodes assign bvpNid w (bval w tid) := by
  have hbev := ((hHom.in2Idx tid htidD nr hnr har2).1 hopI2B).2.2.2 w hkNat
  rw [hbev.2.2]
  have htmap1 : ArtDagTmapValid d bval holds assign nodes tmapBs nr.a1.toBitVec.toNat :=
    ⟨Nat.le_trans (Nat.le_of_lt (by rw [UInt32.toNat_toBitVec]; exact ha1Lt)) htmap.1,
     Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_of_lt
       (by rw [UInt32.toNat_toBitVec]; exact ha1Lt))) htmap.2.1,
     fun k hk => htmap.2.2 k (Nat.lt_trans hk (by rw [UInt32.toNat_toBitVec]; exact ha1Lt))⟩
  have h := hpr htmap1
  rw [UInt32.toNat_toBitVec] at h
  subst hw'; exact h

public theorem cpc_bvp_check_bv_ext_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hNat : Γ.Has "cpc_node_nat_lit" cpcNodeNatLitSpec)
    (hPool : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec)
    (hMR : Γ.Has "cpc_bvp_match_r" cpcBvpMatchRSpec)
    (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hExt : Γ.Has "cpc_bvp_check_ext" cpcBvpCheckExtSpec)
    (hIZ : Γ.Has "cpc_bvp_check_is_zero" cpcBvpCheckIsZeroSpec)
    (hFold : Γ.Has "cpc_bvp_check_fold" cpcBvpCheckFoldSpec)
    (hIntProj : Γ.Has "cpc_bvp_check_int_proj" cpcBvpCheckIntProjSpec) :
    ∀ xs m Q X, cpcBvpCheckBvExtSpec xs m Q X → Func.wp Γ cpc_bvp_check_bv_ext_body xs m Q X := by
  rintro ⟨workPtr, progPtr, tmapPtr, tid, bvpNid, ⟨⟩⟩ m Q X
    ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, w, hP, htidT, hsTid, hQ⟩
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
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, hIn2B, hPoolB, _, _, _⟩
  unfold Func.wp cpc_bvp_check_bv_ext_body; c0s
  refine wp_st_in0 hmSt rfl hstIn0 ?_; c0s; refine wp_st_cert hmSt rfl hstCert ?_; c0s
  refine wp_dag_naddr hAddr hdag hmDag rfl rfl (hnbEq.symm ▸ htidD) fun ⟨Rn, hmNode⟩ => ?_
  dsimp only [Arg.val] at hmNode ⊢; c0s
  refine wp_nr_a0 hmNode rfl ?_; rw [ha0Eq]; c0s; refine wp_nr_a1 hmNode rfl ?_; rw [ha1Eq]; c0s
  refine wp_nr_opar hmNode rfl ?_; c0s; refine wp_nr_opar hmNode rfl ?_; c0s
  refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl htidD fun hspTid => ?_
  dsimp only [Arg.val] at hspTid
  let wBv := rawNodeSpack in0 cert tid.toNat &&& (0xFFFFFFFF : Val i64)
  obtain ⟨hwPos, hw28, _, hwEq⟩ := spack_of_bv hsTid hspTid
  c0s; refine wp_jnz_split' (fun har2B => ?_) (fun _ => ?_)
  · have har2 : nr.ar = .inline2 := arity_eq_of_bv32 harEq (jnz_eq_t har2B) rfl
    c0s; refine wp_jnz_split' (fun hopUdivB => ?_) (fun _ => ?_)
    · have hopUdiv : nr.op = NodeOp.bvudiv.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopUdivB) rfl
      have ⟨ha0Lt, ha1Lt⟩ : nr.a0.toNat < tid.toNat ∧ nr.a1.toNat < tid.toNat := by
        rcases hIn2B har2 with ⟨hdt, _⟩ | ⟨_, h0, h1⟩
        · rw [hopUdiv] at hdt; cases hdt
        · exact ⟨h0, h1⟩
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
      c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
        hmProg, fun q hq => ?_⟩
      c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
        hmProg, fun msk hmsk => ?_⟩
      c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
        fun rcQ hrcQ hokQ => ?_⟩
      jzr hret0, hrcQB; obtain ⟨hQL, hQO, hQW, hQA, hQB⟩ := hokQ (hrcQ.resolve_left (jnz_ne hrcQB))
      rcases hq with ⟨rfl, _⟩ | ⟨hOL, hOO, hOW, hOA⟩
      · exact absurd hQL bvp_none_lt_absurd
      rcases hmsk with ⟨_, hNot⟩ | ⟨_, _, _, hOB⟩
      · exact absurd ⟨hOL, hOO, hOW⟩ hNot
      rw [hwEq] at hQW hOW
      have ofBool_ite {n : Nat} (v : BitVec n) :
          (if v == 0#n then 1#1 else 0#1) = BitVec.ofBool (v == 0#n) := by
        cases (v == 0#n) <;> rfl
      c0s; refine wp_jnz_split' (fun hw1B => ?_) (fun _ => ?_)
      · have hw1 : w = 1 := hwEq.symm.trans (congrArg BitVec.toNat (jnz_eq_t hw1B))
        c0call hIZ; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
          hP.progFit.2, hmProg, fun rc hrc hok => ?_⟩
        c0fg; refine hQ rc hrc fun h1 bval _ _ assign hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
        obtain ⟨_, _, hs0, hs1, hresEq⟩ :=
          hHom.in2Bv tid.toNat htidD nr w
            (Bv.bvudiv (bval w nr.a0.toNat) (bval w nr.a1.toNat))
            hnr har2 hsTid (by rw [hopUdiv]; rfl)
        rw [hresEq]; change BvpEvalBv _ _ _ _ (BitVec.smtUDiv _ _)
        subst hw1
        have hb0Ev := artTmap_get_bv htmap ha0Lt rfl hb0Ne hs0
        have hb1Ev := artTmap_get_bv htmap ha1Lt rfl hb1Ne hs1
        exact bvp_udiv_eval_ok hP.parsed (by decide) hb0Ev hb1Ev
          hOL hOO hOW hOA hOB hQL hQO hQW hQA hQB (bvp_udiv1_mask_ok hb1Ev ((hok h1).2.2 assign))
      · c0call hMR; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
          fun yz hyz => ?_⟩
        c0call hIZ; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
          hP.progFit.2, hmProg, fun rc hrc hok => ?_⟩
        c0fg; refine hQ rc hrc fun h1 bval _ _ assign hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
        rcases hyz with rfl | ⟨hML, hMO, hMW, hMB', hMA⟩
        · exact absurd (hok h1).1 bvp_none_lt_absurd
        rw [hwEq] at hMW hMB'
        obtain ⟨_, _, hs0, hs1, hresEq⟩ :=
          hHom.in2Bv tid.toNat htidD nr w
            (Bv.bvudiv (bval w nr.a0.toNat) (bval w nr.a1.toNat))
            hnr har2 hsTid (by rw [hopUdiv]; rfl)
        rw [hresEq]; change BvpEvalBv _ _ _ _ (BitVec.smtUDiv _ _)
        have hb0Ev := artTmap_get_bv htmap ha0Lt rfl hb0Ne hs0
        have hb1Ev := artTmap_get_bv htmap ha1Lt rfl hb1Ne hs1
        have hyzEv :
            BvpEvalBv nodes assign yz.toNat 1 (BitVec.ofBool (bval w nr.a1.toNat == 0#w)) := by
          have hcast : ∀ (w' : Nat) (_ : w' = w),
              (∀ vx : BitVec w', BvpEvalBv nodes assign b1.toNat w' vx →
                BvpEvalBv nodes assign yz.toNat 1 (if vx == 0#w' then 1#1 else 0#1)) →
              BvpEvalBv nodes assign yz.toNat 1 (BitVec.ofBool (bval w nr.a1.toNat == 0#w)) := by
            rintro _ rfl hf; have h := hf _ hb1Ev; rwa [ofBool_ite] at h
          exact hcast wBv.toNat hwEq ((hok h1).2.2 assign)
        exact bvp_udiv_eval_ok hP.parsed hwPos hb0Ev hb1Ev
          hOL hOO hOW hOA hOB hQL hQO hQW hQA hQB
          (bvpEvalBv_replicate hP.parsed hML hMO hMW hMA.symm hMB' (Nat.one_mul w).symm hyzEv)
    c0s; refine wp_jnz_split' (fun hopCompB => ?_) (fun _ => ?_)
    · have hopComp : nr.op = NodeOp.bvcomp.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopCompB) rfl
      jzr hret0, hw1B
      have hw1 : w = 1 := hwEq.symm.trans (congrArg BitVec.toNat (jnz_eq hw1B))
      obtain ⟨cw, hcwPos, ha0Lt, ha1Lt, hs0₀, hs1₀, _, _⟩ :=
        (hHom₀.in2ConcatComp tid.toNat htidD nr hnr har2).2 hopComp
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
      c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
        (by dsimp only [Arg.val]; rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha0Lt htidD)
        fun hsp0 => ?_
      dsimp only [Arg.val] at hsp0; rw [UInt32.toNat_toBitVec] at hsp0
      let cwBv := rawNodeSpack in0 cert nr.a0.toNat &&& (0xFFFFFFFF : Val i64)
      have hcwEq : cwBv.toNat = cw := (spack_of_bv hs0₀ hsp0).2.2.2
      c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
        hmProg, fun nz _ => ?_⟩
      have finishComp {dNid rc : Val i64} (hrc : rc = 0#64 ∨ rc = 1#64)
          (hxor : dNid.toNat < u32At progBytes 3 ∧
            bvpNodeField progBytes dNid.toNat 0 = opXor ∧
            bvpNodeField progBytes dNid.toNat 1 = cw ∧
            bvpNodeField progBytes dNid.toNat 2 = b0.toNat ∧
            bvpNodeField progBytes dNid.toNat 3 = b1.toNat)
          (hok : rc = 1#64 →
            ∀ assign (vx : BitVec cw), BvpEvalBv nodes assign dNid.toNat cw vx →
              BvpEvalBv nodes assign bvpNid.toNat 1 (if vx == 0#cw then 1#1 else 0#1)) :
          Q (rc, ()) m :=
        hQ rc hrc fun h1 bval _ _ assign hHom htmap =>
          ⟨htidD, Or.inl ⟨w, hsTid, bvp_comp_eval_ok hP.parsed hHom htmap htidD hnr har2
            hopComp hw1 hs0₀ ha0Lt ha1Lt rfl hb0Ne rfl hb1Ne hxor (hok h1 assign)⟩⟩
      c0s; refine wp_jnz_split' (fun hcw1B => ?_) (fun _ => ?_)
      · have hcw1 : cw = 1 := by
          have h := congrArg BitVec.toNat (jnz_eq_t hcw1B)
          rw [UInt32.toNat_toBitVec] at h; exact hcwEq.symm.trans h
        c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
          hmProg, fun d1 _ => ?_⟩
        c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
          fun rcM hrcM hokM => ?_⟩
        jzr hret0, hrcMB; have hd1Ok := hokM (hrcM.resolve_left (jnz_ne hrcMB))
        c0call hIZ; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
          hP.progFit.2, hmProg, fun rc hrc hok => ?_⟩
        c0fg
        revert hd1Ok; generalize cw = cwn at hcw1 hs0₀ hs1₀ hcwPos hcwEq finishComp ⊢; subst hcw1
        intro hd1Ok
        exact finishComp hrc hd1Ok fun h1 => (hok h1).2.2
      · c0call hML; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
          fun od _ => ?_⟩
        c0call hGet; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, by decide,
          hmProg, fun dNid _ => ?_⟩
        c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
          fun rcM hrcM hokM => ?_⟩
        jzr hret0, hrcMB
        obtain ⟨hDL, hDO, hDW, hDA, hDB⟩ := hokM (hrcM.resolve_left (jnz_ne hrcMB))
        rw [UInt32.toNat_toBitVec] at hDW; change _ = cwBv.toNat at hDW; rw [hcwEq] at hDW
        c0call hIZ; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
          hP.progFit.2, hmProg, fun rc hrc hok => ?_⟩
        c0fg
        refine finishComp hrc ⟨hDL, hDO, hDW, hDA, hDB⟩ fun h1 assign vx hvx => ?_
        have hcast : ∀ (c' : Nat) (hc' : c' = cw),
            (∀ u : BitVec c', BvpEvalBv nodes assign dNid.toNat c' u →
              BvpEvalBv nodes assign bvpNid.toNat 1 (if u == 0#c' then 1#1 else 0#1)) →
            BvpEvalBv nodes assign bvpNid.toNat 1 (if vx == 0#cw then 1#1 else 0#1) := by
          rintro _ rfl hf; exact hf vx hvx
        exact hcast _ (by simpa only [cwBv, UInt32.toNat_toBitVec] using hcwEq)
          ((hok h1).2.2 assign)
    c0s; refine wp_jnz_split' (fun hopI2BB => ?_) (fun _ => ?_)
    · have hopI2B : nr.op = NodeOp.intToBv.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopI2BB) rfl
      obtain ⟨ha0Lt, ha1Lt, hs1Int, _⟩ := (hHom₀.in2Idx tid.toNat htidD nr hnr har2).1 hopI2B
      c0s; refine wp_dag_nat_lit hNat hctx hmDag hnbEq rfl rfl
        (by dsimp only [Arg.val]; rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha0Lt htidD)
        fun hnat => ?_
      dsimp only [Arg.val] at hnat; rw [UInt32.toNat_toBitVec] at hnat
      jzr hret0, hkLtBigB
      have hkNat := hnat (jnz_lt_of_ule_f hkLtBigB)
      jzr hret0, hkwEqB
      have hkwEq : (rawNodeNatLitCode in0 cert nr.a0.toBitVec.toNat).toNat = w :=
        (congrArg BitVec.toNat (jnz_eq hkwEqB)).trans hwEq
      rw [UInt32.toNat_toBitVec] at hkwEq; rw [hkwEq] at hkNat
      have hshW := bv_shl1_props (d := wBv) (by rw [hwEq]; omega)
      c0call hIntProj; refine ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, hP,
        by rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha1Lt htidT,
        by rw [UInt32.toNat_toBitVec]; exact hs1Int,
        by change ((wBv <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat < 2 ^ 32; rw [hshW.1, hwEq]; omega,
        fun rc hrc hok => ?_⟩
      c0fg; refine hQ rc hrc fun h1 bval ival holds assign hHom htmap =>
        ⟨htidD, Or.inl ⟨w, hsTid, bvp_intToBv_eval_ok hHom htmap htidD hnr har2 hopI2B
          ha1Lt hkNat (hshW.1.trans hwEq) fun ht1 =>
            ((hok h1).2 bval ival holds assign hHom ht1).1⟩⟩
    jzr hret0, hopGeZextB; jzr hret0, hopLeRotrB
    have hopLo : 0x0057 ≤ nr.op.toNat := by
      have := jnz_ge_of_ult_f hopGeZextB
      change 0x0057 ≤ ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32).toNat at this
      rwa [op_u16_toNat_eq hopEq] at this
    have hopHi : nr.op.toNat ≤ 0x005B := by
      have := jnz_ge_of_ult_f hopLeRotrB
      change ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32).toNat ≤ 0x005B at this
      rwa [op_u16_toNat_eq hopEq] at this
    obtain ⟨hop5, ha0Lt, ha1Lt, xw, hxwPos, hs1₀⟩ :=
      bvp_in2Idx_hop5 hHom₀ htidD hnr har2 hopLo hopHi
    c0s; refine wp_dag_nat_lit hNat hctx hmDag hnbEq rfl rfl
      (by dsimp only [Arg.val]; rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha0Lt htidD)
      fun hnat => ?_
    dsimp only [Arg.val] at hnat; rw [UInt32.toNat_toBitVec] at hnat
    jzr hret0, hkLtBigB
    let kBv := rawNodeNatLitCode in0 cert nr.a0.toBitVec.toNat
    have hkNat : d.natLitAt? nr.a0.toNat = some kBv.toNat := by
      simpa only [kBv, UInt32.toNat_toBitVec] using hnat (jnz_lt_of_ule_f hkLtBigB)
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a1) (Nat.lt_trans ha1Lt htidT) ?_
    let bx := auxRd32 tmapBs (4 * nr.a1.toNat)
    jzr hret0, hbxNeB; have hbxNe : bx.toNat ≠ 0xFFFFFFFF := fun h =>
      jnz_ne hbxNeB (BitVec.eq_of_toNat_eq h)
    c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
      (by dsimp only [Arg.val]; rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha1Lt htidD)
      fun hsp1 => ?_
    dsimp only [Arg.val] at hsp1; rw [UInt32.toNat_toBitVec] at hsp1
    let xwBv := rawNodeSpack in0 cert nr.a1.toBitVec.toNat &&& (0xFFFFFFFF : Val i64)
    have hxwEq : xwBv.toNat = xw := by
      simpa only [xwBv, UInt32.toNat_toBitVec] using (spack_of_bv hs1₀ hsp1).2.2.2
    c0s; refine wp_jnz_split' (fun hopZextB => ?_) (fun hopNeZextB => ?_)
    · have hopZext : nr.op = NodeOp.bvZeroExtend.toUInt16 :=
        u16_eq_of_bv32 hopEq (jnz_eq_t hopZextB) rfl
      obtain ⟨_, _, xw', _, hs1', hkP⟩ := (hHom₀.in2Idx tid.toNat htidD nr hnr har2).2.1 hopZext
      cases SmtSort.bv.inj (hs1₀.symm.trans hs1')
      have hwSum : w = xw + kBv.toNat := SmtSort.bv.inj (hsTid.symm.trans (hkP _ hkNat).1)
      have hshK := bv_shl1_props (d := kBv) (by omega)
      c0call hExt; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed,
        hP.progFit.1, hP.progFit.2, hxwEq.symm ▸ hxwPos,
        by change xwBv.toNat + ((kBv <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat < 2 ^ 60
           rw [hxwEq, hshK.1]; omega,
        hmProg, fun rc hrc hok => ?_⟩
      c0fg; refine hQ rc hrc fun h1 bval _ _ assign hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
      obtain ⟨_, _, xw'', _, hs1, hkH⟩ := (hHom.in2Idx tid.toNat htidD nr hnr har2).2.1 hopZext
      cases SmtSort.bv.inj (hs1₀.symm.trans hs1)
      have hex := hok h1 assign _ (hxwEq.symm ▸ artTmap_get_bv htmap ha1Lt rfl hbxNe hs1)
      subst hwSum; rw [(hkH _ hkNat).2]
      simpa using bvp_ext_idx_cast (sgn := false) hxwEq hshK.1 hshK.2.1 hex
    c0s; refine wp_jnz_split' (fun hopSextB => ?_) (fun hopNeSextB => ?_)
    · have hopSext : nr.op = NodeOp.bvSignExtend.toUInt16 :=
        u16_eq_of_bv32 hopEq (jnz_eq_t hopSextB) rfl
      obtain ⟨_, _, xw', _, hs1', hkP⟩ := (hHom₀.in2Idx tid.toNat htidD nr hnr har2).2.2.1 hopSext
      cases SmtSort.bv.inj (hs1₀.symm.trans hs1')
      have hwSum : w = xw + kBv.toNat := SmtSort.bv.inj (hsTid.symm.trans (hkP _ hkNat).1)
      have hshK := bv_shl1_props (d := kBv) (by omega)
      c0call hExt; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed,
        hP.progFit.1, hP.progFit.2, hxwEq.symm ▸ hxwPos,
        by change xwBv.toNat +
             ((((kBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1)).toNat < 2 ^ 60
           rw [hxwEq, hshK.2.2.1]; omega,
        hmProg, fun rc hrc hok => ?_⟩
      c0fg; refine hQ rc hrc fun h1 bval _ _ assign hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
      obtain ⟨_, _, xw'', _, hs1, hkH⟩ := (hHom.in2Idx tid.toNat htidD nr hnr har2).2.2.1 hopSext
      cases SmtSort.bv.inj (hs1₀.symm.trans hs1)
      have hex := hok h1 assign _ (hxwEq.symm ▸ artTmap_get_bv htmap ha1Lt rfl hbxNe hs1)
      subst hwSum; rw [(hkH _ hkNat).2]
      simpa using bvp_ext_idx_cast (sgn := true) hxwEq hshK.2.2.1 hshK.2.2.2 hex
    c0s; refine wp_jnz_split' (fun hopRepB => ?_) (fun hopNeRepB => ?_)
    · have hopRep : nr.op = NodeOp.bvRepeat.toUInt16 :=
        u16_eq_of_bv32 hopEq (jnz_eq_t hopRepB) rfl
      c0s; refine wp_jnz_split' (fun hk1B => ?_) (fun _ => ?_)
      · have hk1 : kBv.toNat = 1 := congrArg BitVec.toNat (jnz_eq_t hk1B)
        jzr hret0, hnidBxB; have hnidBx := jnz_eq hnidBxB
        c0fg; refine hQ 1#64 (Or.inr rfl) fun _ bval _ _ assign hHom htmap =>
          ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
        obtain ⟨_, _, xw', _, hs1, hkH⟩ := (hHom.in2Idx tid.toNat htidD nr hnr har2).2.2.2.1 hopRep
        cases SmtSort.bv.inj (hs1₀.symm.trans hs1)
        obtain ⟨_, hsProd, hev⟩ := hkH _ hkNat
        have hwProd : w = xw * kBv.toNat := SmtSort.bv.inj (hsTid.symm.trans hsProd)
        have hbxEv := artTmap_get_bv htmap ha1Lt rfl hbxNe hs1
        rw [← congrArg BitVec.toNat hnidBx] at hbxEv
        subst hwProd; rw [hev, hk1, bvp_rep_one_eq]
        exact bvpEvalBv_cast (Nat.mul_one xw) hbxEv
      · c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
          fun rc hrc hok => ?_⟩
        c0fg; refine hQ rc hrc fun h1 bval _ _ assign hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
        obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1; rw [hwEq] at hW
        obtain ⟨_, _, xw', _, hs1, hkH⟩ := (hHom.in2Idx tid.toNat htidD nr hnr har2).2.2.2.1 hopRep
        cases SmtSort.bv.inj (hs1₀.symm.trans hs1)
        obtain ⟨_, hsProd, hev⟩ := hkH _ hkNat
        have hwProd : w = xw * kBv.toNat := SmtSort.bv.inj (hsTid.symm.trans hsProd)
        subst hwProd; rw [hev]
        exact bvpEvalBv_replicate hP.parsed hL hO hW hA hB' rfl
          (artTmap_get_bv htmap ha1Lt rfl hbxNe hs1)
    have hopRot : nr.op = NodeOp.bvRotateLeft.toUInt16 ∨ nr.op = NodeOp.bvRotateRight.toUInt16 := by
      rcases hop5 with h | h | h | h | h
      · exact absurd (hopEq.trans (by rw [h]; rfl)) (jnz_ne hopNeZextB)
      · exact absurd (hopEq.trans (by rw [h]; rfl)) (jnz_ne hopNeSextB)
      · exact absurd (hopEq.trans (by rw [h]; rfl)) (jnz_ne hopNeRepB)
      · exact Or.inl h
      · exact Or.inr h
    jzr_ hret0
    let remBv := kBv % wBv
    have hremNat : remBv.toNat = kBv.toNat % w := by
      dsimp only [remBv]; rw [BitVec.toNat_umod, hwEq]
    c0s
    · intro h0
      have h0n : w = 0 := hwEq.symm.trans (by dsimp only [wBv, Arg.val] at h0 ⊢; rw [h0]; rfl)
      exact absurd h0n (Nat.ne_of_gt hwPos)
    refine art_wp_join_grp_mem (ts := []) (fun () => True)
      (fun ⟨⟩ _ => ?_)
      (fun _ hJrem => by
        c0s; refine wp_jnz_split' (fun hrem0B => ?_) (fun _ => by c0fg; exact hJrem () trivial)
        have hrem0 : kBv.toNat % w = 0 :=
          hremNat.symm.trans (congrArg BitVec.toNat (jnz_eq_t hrem0B))
        c0s; refine wp_jnz_split' (fun hnidBxB => ?_) (fun _ => by c0fg; exact hJrem () trivial)
        have hnidBx := jnz_eq_t hnidBxB
        c0fg; refine hQ 1#64 (Or.inr rfl) fun _ bval _ _ assign hHom htmap =>
          ⟨htidD, Or.inl ⟨w, hsTid, bvp_rot0_eval_ok hHom htmap htidD hnr har2 hsTid hs1₀
            ha1Lt hkNat hrem0 hbxNe (congrArg BitVec.toNat hnidBx) hopRot⟩⟩)
    have finishRot (isLeft : Bool)
        (hop : nr.op = if isLeft then NodeOp.bvRotateLeft.toUInt16
          else NodeOp.bvRotateRight.toUInt16)
        {dArg : Val i64} (hd : dArg.toNat = kBv.toNat % w ∨ dArg.toNat = kBv.toNat)
        {rc : Val i64} (hrc : rc = 0#64 ∨ rc = 1#64)
        (hok : rc = 1#64 → bvpNid.toNat < u32At progBytes 3 ∧
          bvpNodeField progBytes bvpNid.toNat 0 = (if isLeft then opRotL else opRotR) ∧
          bvpNodeField progBytes bvpNid.toNat 1 = wBv.toNat ∧
          bvpNodeField progBytes bvpNid.toNat 2 = bx.toNat ∧
          bvpNodeField progBytes bvpNid.toNat 3 = dArg.toNat) :
        Q (rc, ()) m :=
      hQ rc hrc fun h1 bval _ _ assign hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, by
        obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1
        exact bvp_rot_node_eval_ok hP.parsed isLeft hHom htmap htidD hnr har2 hsTid hs1₀ ha1Lt
          hkNat hbxNe hd hop hL hO (hW.trans hwEq) hA hB'⟩⟩
    c0s; refine wp_jnz_split' (fun hopRotLB => ?_) (fun hopNeRotLB => ?_)
    · have hopL : nr.op = NodeOp.bvRotateLeft.toUInt16 :=
        u16_eq_of_bv32 hopEq (jnz_eq_t hopRotLB) rfl
      c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
        fun rc1 _ hok1 => ?_⟩
      c0s; refine wp_jnz_split'
        (fun h1B => by
          c0fg; exact finishRot true hopL (Or.inl hremNat) (Or.inr rfl)
            fun _ => hok1 (jnz_eq_t h1B))
        (fun _ => ?_)
      c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
        fun rc2 hrc2 hok2 => by c0fg; exact finishRot true hopL (Or.inr rfl) hrc2 hok2⟩
    · have hopR : nr.op = NodeOp.bvRotateRight.toUInt16 :=
        hopRot.resolve_left fun h => jnz_ne hopNeRotLB (hopEq.trans (by rw [h]; rfl))
      c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
        fun rc1 _ hok1 => ?_⟩
      c0s; refine wp_jnz_split'
        (fun h1B => by
          c0fg; exact finishRot false hopR (Or.inl hremNat) (Or.inr rfl)
            fun _ => hok1 (jnz_eq_t h1B))
        (fun _ => ?_)
      c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
        fun rc2 hrc2 hok2 => by c0fg; exact finishRot false hopR (Or.inr rfl) hrc2 hok2⟩
  · jzr hret0, harPB
    have harP : nr.ar = .pooled := arity_eq_of_bv32 harEq (jnz_eq harPB) rfl
    c0s; refine wp_jnz_split' (fun hopExtB => ?_) (fun _ => ?_)
    · have hopExt : nr.op = NodeOp.bvextract.toUInt16 :=
        u16_eq_of_bv32 hopEq (jnz_eq_t hopExtB) rfl
      jzr hret0, ha13B
      have ha13 : nr.a1 = 3 := UInt32.eq_of_toBitVec_eq (jnz_eq ha13B)
      have hpoolLe : nr.a0.toNat + 3 ≤ (d.poolForNode tid.toNat).size :=
        ((hHom₀.pooled tid.toNat htidD nr hnr harP).1 hopExt ha13).1
      c0call hPool; refine ⟨in0, cert, Rdag, hdag, hmDag, ?_⟩
      have ha01 : (BitVec.setWidth 64 nr.a0.toBitVec + (1 : Val i64)).toNat = nr.a0.toNat + 1 := by
        have := nr.a0.toNat_lt
        rw [BitVec.toNat_add, bv32_setWidth64_toNat, UInt32.toNat_toBitVec,
          show (1 : Val i64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have ha02 : (BitVec.setWidth 64 nr.a0.toBitVec + (2 : Val i64)).toNat = nr.a0.toNat + 2 := by
        have := nr.a0.toNat_lt
        rw [BitVec.toNat_add, bv32_setWidth64_toNat, UInt32.toNat_toBitVec,
          show (2 : Val i64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
      have h1LtP : nr.a0.toNat + 1 < (d.poolForNode tid.toNat).size := by omega
      have h2LtP : nr.a0.toNat + 2 < (d.poolForNode tid.toNat).size := by omega
      c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl ha01 h1LtP ?_
      let cLo := (d.poolForNode tid.toNat)[nr.a0.toNat + 1]'h1LtP
      c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl ha02 h2LtP ?_
      let cX := (d.poolForNode tid.toNat)[nr.a0.toNat + 2]'h2LtP
      have ⟨hcLoLt, hcXLt⟩ : cLo.toNat < tid.toNat ∧ cX.toNat < tid.toNat := by
        rcases (hPoolB harP).2 with ⟨hdt, _⟩ | ⟨_, _, hch⟩
        · rw [hopExt] at hdt; cases hdt
        · exact ⟨hch 1 (by rw [ha13]; decide) h1LtP, hch 2 (by rw [ha13]; decide) h2LtP⟩
      c0s; refine wp_dag_nat_lit hNat hctx hmDag hnbEq rfl rfl
        (by dsimp only [Arg.val]; rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans hcLoLt htidD)
        fun hnat => ?_
      dsimp only [Arg.val] at hnat; rw [UInt32.toNat_toBitVec] at hnat
      jzr hret0, hloLtBigB
      let loBv := rawNodeNatLitCode in0 cert cLo.toBitVec.toNat
      have hloNat : d.natLitAt? cLo.toNat = some loBv.toNat := by
        simpa only [loBv, UInt32.toNat_toBitVec] using hnat (jnz_lt_of_ule_f hloLtBigB)
      c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
        (UInt32.toNat_toBitVec cX) (Nat.lt_trans hcXLt htidT) ?_
      let bx := auxRd32 tmapBs (4 * cX.toNat)
      c0call hMB; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
        fun rc hrc hok => ?_⟩
      c0fg; refine hQ rc hrc fun h1 bval _ _ assign hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
      obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1; rw [hwEq] at hW
      obtain ⟨_, cHi', cLo', cX', xw, _, hp1', hp2', _, _, _, _, hsX, hloH⟩ :=
        (hHom.pooled tid.toNat htidD nr hnr harP).1 hopExt ha13
      have hcLoEq : cLo' = cLo :=
        Option.some.inj (hp1'.symm.trans (Array.getElem?_eq_getElem h1LtP))
      have hcXEq : cX' = cX := Option.some.inj (hp2'.symm.trans (Array.getElem?_eq_getElem h2LtP))
      subst hcLoEq hcXEq
      have hbxNe : bx.toNat ≠ 0xFFFFFFFF :=
        child_ne_none_of_lt hL (hB' ▸ (bvp_child_lt_nid hP.parsed.valid hL).1 hO)
      rw [(hloH _ w hloNat hsTid).2.2]
      exact bvpEvalBv_extract hP.parsed hL hO hW hA hB'
        (artTmap_get_bv htmap hcXLt rfl hbxNe hsX)
    have mkFold {wo : Val i64}
        (hk : (nr.op = NodeOp.bvand.toUInt16 ∧ wo.toNat = opAnd) ∨
          (nr.op = NodeOp.bvor.toUInt16 ∧ wo.toNat = opOr) ∨
          (nr.op = NodeOp.bvxor.toUInt16 ∧ wo.toNat = opXor) ∨
          (nr.op = NodeOp.bvadd.toUInt16 ∧ wo.toNat = opAdd) ∨
          (nr.op = NodeOp.bvmul.toUInt16 ∧ wo.toNat = opMul) ∨
          (nr.op = NodeOp.bvconcat.toUInt16 ∧ wo.toNat = opAppend)) :
        cpcBvpCheckFoldSpec (workPtr, progPtr, tmapPtr, tid, bvpNid, wo, ()) m
          (fun r m' => wp Γ Q X (.ret (Arg.var r.fst, ())) m') X :=
      ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, nr, hP, htidT, hnr, harP,
       Or.inr (Or.inr (Or.inr ⟨w, hsTid, hk⟩)), fun rc hrc hok => by c0fg; exact hQ rc hrc hok⟩
    c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
    · c0call hFold; exact mkFold (Or.inl ⟨u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl, rfl⟩)
    c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
    · c0call hFold; exact mkFold (Or.inr (Or.inl ⟨u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl, rfl⟩))
    c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
    · c0call hFold; exact mkFold (Or.inr <| Or.inr <| Or.inl
        ⟨u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl, rfl⟩)
    c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
    · c0call hFold; exact mkFold (Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl, rfl⟩)
    c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
    · c0call hFold; exact mkFold (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl, rfl⟩)
    c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => by c0fg; exact hret0)
    c0call hFold; exact mkFold (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      ⟨u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl, rfl⟩)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
