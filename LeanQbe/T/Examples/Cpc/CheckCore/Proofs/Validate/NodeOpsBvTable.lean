/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.SortSym
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeLit
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeSym
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeOpsCoreInt
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
import Init.Omega

/-!
# Indexed BitVec Operators & Node Table WP Proofs (`Cpc.Proofs.Validate.NodeOpsBvTable`)

Proves `<= std3` (`set_option framecalc.check true`, `0` `maxHeartbeats` bumps) WP soundness for:
- `cpc_check_op_bv_idx`
- `cpc_check_one_node`
- `cpc_check_node_table`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. Width-Product & Offset Arithmetic Helpers -/

private theorem bv64_mul_toNat_of_lt {w k : BitVec 64}
    (hw : w.toNat < 2 ^ 32) (hk : k.toNat < 2 ^ 28) :
    (w * k).toNat = w.toNat * k.toNat := by
  have hlt : w.toNat * k.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul'' hw hk) (by decide)
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hlt]

private theorem bv64_ofNat_toNat_self (x : BitVec 64) :
    BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

private theorem rawLocalPoolLit_poolOff_lt {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert) :
    (rawLocalPoolLit isCert in0 cert).2.1 < 2 ^ 40 := by
  rcases hdag with ⟨hpf, _, hcertB⟩
  cases isCert with
  | false =>
    have hpb := probLayout_bounds hpf
    simp only [rawLocalPoolLit, Bool.false_eq_true, ↓reduceIte] at hpb ⊢
    have := UInt32.toNat_lt_size (probHdrAt in0).toWire.nSorts
    have := UInt32.toNat_lt_size (probHdrAt in0).toWire.nSyms
    have := UInt32.toNat_lt_size (probHdrAt in0).toWire.nNodes
    have : UInt32.size = 4294967296 := rfl
    omega
  | true =>
    simp only [↓reduceIte] at hcertB
    have hcb := certLayout_bounds hcertB.1
    simp only [rawLocalPoolLit, ↓reduceIte] at hcb ⊢
    have := UInt32.toNat_lt_size (certHdrAt cert).toWire.nSortsX
    have := UInt32.toNat_lt_size (certHdrAt cert).toWire.nSymsX
    have := UInt32.toNat_lt_size (certHdrAt cert).toWire.nNodesX
    have : UInt32.size = 4294967296 := rfl
    omega

/-! ## 2. `cpc_check_op_bv_idx_wp` -/

public theorem cpc_check_op_bv_idx_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hChildAt : Γ.Has "cpc_op_child_at" cpcOpChildAtSpec)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hNatLit : Γ.Has "cpc_node_nat_lit" cpcNodeNatLitSpec) :
    ∀ xs m Q X, cpcCheckOpBvIdxSpec xs m Q X →
      Func.wp Γ cpc_check_op_bv_idx_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, selfId, op, declSp, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hctx, hfr, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hdag := hctx.1
  have hselfLt := hctx.2.1
  have hlpB := rawLocalPoolLit_bounds_proj hdag
  dsimp only at hlpB
  have hhm : CtxBox ((cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m) := hm
  clear hm
  let nr := rawNodeRec in0 cert selfId.toNat
  let t := rawLocalPoolLit (isCertW != 0#32) in0 cert
  have hQ' : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawOpBvIdxOk in0 cert (rawOpChildren t.1 (t.2.1 / 4) nr) op declSp) →
      Q (r, ()) m := by
    cases (isCertW != 0#32) <;> exact hQ
  clear hQ
  unfold Func.wp cpc_check_op_bv_idx_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
      refine ⟨isCertW != 0#32, in0, cert, R, hdag, hselfLt, hhm.elim, ?_⟩
      obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_same (ts := [i32])
            (fun (cnt, ()) => cnt.toNat = rawOpCnt nr)
            (fun _jC (cnt, ()) hcnt => ?_)
            (fun _jC _hJC => ?_)
          · clear hmNode Rnode
            apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
            refine ⟨isCertW != 0#32, in0, cert, R, hdag, fun hne => bne_iff_ne.mpr hne,
              hhm.elim, ?_⟩
            dsimp only
            c0_hstraight
            refine wp_jnz_split (fun hExtRaw => ?_) (fun hNotExtRaw => ?_)
            · -- `op == CPC_OP_BV_EXTRACT` (`0x0056#32`):
              have hExt : op = 0x0056#32 := by
                dsimp only [Arg.val] at hExtRaw; exact beq_iff_eq.mp hExtRaw
              clear hExtRaw
              c0_hstraight
              refine wp_jnz_split (fun _ => by c0_hstraight; exact herr0) (fun hcnt3Raw => ?_)
              have hc3 : rawOpCnt nr = 3 := by
                have heq : (cnt : BitVec 32) = 3#32 := bne_eq_false_iff_eq.mp hcnt3Raw
                dsimp only at hcnt
                rw [← hcnt, heq]; rfl
              clear hcnt3Raw
              rcases rawOpFramed_child_k hctx hfr (k := 0) (by rw [hc3]; decide) with
                ⟨har1, har3, h3Imp0, hmem0, hc0B, hc0S⟩
              rcases rawOpFramed_child_k hctx hfr (k := 1) (by rw [hc3]; decide) with
                ⟨_, _, h3Imp1, hmem1, hc1B, hc1S⟩
              rcases rawOpFramed_child_k hctx hfr (k := 2) (by rw [hc3]; decide) with
                ⟨_, _, h3Imp2, _, hc2B, hc2S⟩
              have hc0Ok := (hctx.2.2.2 _ (rawOpFramed_children_lt hfr _ hmem0)).2
              have hc1Ok := (hctx.2.2.2 _ (rawOpFramed_children_lt hfr _ hmem1)).2
              let cHi :=
                (rawOpChildAt t.1 (t.2.1 / 4)
                  ((rawNodeRec in0 cert selfId.toNat).op_ar >>> (16 : Val i32))
                  (rawNodeRec in0 cert selfId.toNat).a0
                  (rawNodeRec in0 cert selfId.toNat).a1 (0 : Val i32).toNat).toNat
              let cLo :=
                (rawOpChildAt t.1 (t.2.1 / 4)
                  ((rawNodeRec in0 cert selfId.toNat).op_ar >>> (16 : Val i32))
                  (rawNodeRec in0 cert selfId.toNat).a0
                  (rawNodeRec in0 cert selfId.toNat).a1 (1 : Val i32).toNat).toNat
              let cBv :=
                (rawOpChildAt t.1 (t.2.1 / 4)
                  ((rawNodeRec in0 cert selfId.toNat).op_ar >>> (16 : Val i32))
                  (rawNodeRec in0 cert selfId.toNat).a0
                  (rawNodeRec in0 cert selfId.toNat).a1 (2 : Val i32).toNat).toNat
              obtain ⟨Rn, hmN⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
              sym =>
                fsteps_nogrp
                ftactic =>
                  clear hmN Rn
                  obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hChildAt
                  refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
                    t.1, t.2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1, har1, har3, h3Imp0, hmBuf, ?_⟩
                  clear hmBuf Rbuf
                  obtain ⟨Rn, hmN⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      clear hmN Rn
                      obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hChildAt
                      refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
                        t.1, t.2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1, har1, har3, h3Imp1, hmBuf, ?_⟩
                      clear hmBuf Rbuf
                      obtain ⟨Rn, hmN⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          clear hmN Rn
                          obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hChildAt
                          refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
                            t.1, t.2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1, har1, har3, h3Imp2,
                            hmBuf, ?_⟩
                          clear hmBuf Rbuf
                          try c0_hfast_nobound
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                          refine ⟨isCertW != 0#32, in0, cert, R, hdag, hc2B, hc2S, hhm.elim, ?_⟩
                          try c0_hfast_nobound
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                          refine ⟨isCertW != 0#32, in0, cert, R, hdag, hc0B, hc0S, hhm.elim, ?_⟩
                          dsimp only; c0_hstraight
                          refine wp_jnz_split (fun _ => by c0_hfast_nobound; exact herr0)
                            (fun hspHiRaw => ?_)
                          have hspHi : rawNodeSpack in0 cert cHi = 0x0000000100000000#64 :=
                            bne_eq_false_iff_eq.mp hspHiRaw
                          clear hspHiRaw
                          try c0_hfast_nobound
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                          refine ⟨isCertW != 0#32, in0, cert, R, hdag, hc1B, hc1S, hhm.elim, ?_⟩
                          dsimp only; c0_hstraight
                          refine wp_jnz_split (fun _ => by c0_hfast_nobound; exact herr0)
                            (fun hspLoRaw => ?_)
                          have hspLo : rawNodeSpack in0 cert cLo = 0x0000000100000000#64 :=
                            bne_eq_false_iff_eq.mp hspLoRaw
                          clear hspLoRaw
                          c0_hstraight
                          refine wp_jnz_split (fun _ => by c0_hfast_nobound; exact herr0)
                            (fun hspBvRaw => ?_)
                          have hspBv : (rawNodeSpack in0 cert cBv >>> 32) = 3#64 :=
                            bne_eq_false_iff_eq.mp hspBvRaw
                          clear hspBvRaw
                          try c0_hfast_nobound
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNatLit
                          refine ⟨isCertW != 0#32, in0, cert, R, hdag, hc0B, hc0Ok, hhm.elim, ?_⟩
                          try c0_hfast_nobound
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNatLit
                          refine ⟨isCertW != 0#32, in0, cert, R, hdag, hc1B, hc1Ok, hhm.elim, ?_⟩
                          c0_hfast_nobound
                          all_goals try exact herr0
                          let hi := rawNodeNatLitCode in0 cert cHi
                          let lo := rawNodeNatLitCode in0 cert cLo
                          let w := (BitVec.setWidth 32 (rawNodeSpack in0 cert cBv)).toNat
                          have hw64 :
                              (BitVec.setWidth 64
                                (BitVec.setWidth 32 (rawNodeSpack in0 cert cBv))).toNat = w :=
                            bv32_setWidth64_toNat _
                          have hwLt32 : w < 2 ^ 32 :=
                            (BitVec.setWidth 32 (rawNodeSpack in0 cert cBv)).isLt
                          have hhiLtW : hi.toNat < w := by
                            have h1 : (rawNodeNatLitCode in0 cert cHi).toNat <
                                (BitVec.setWidth 64
                                  (BitVec.setWidth 32 (rawNodeSpack in0 cert cBv))).toNat := by
                              simp only [BitVec.toNat_setWidth]
                              exact Nat.lt_of_not_le (by assumption)
                            rwa [hw64] at h1
                          have hloLeHi : lo.toNat ≤ hi.toNat :=
                            Nat.not_lt.mp (by assumption)
                          have houtEq :
                              (hi - lo + (1 : Val i64)) =
                                BitVec.ofNat 64 (hi.toNat - lo.toNat + 1) := by
                            apply BitVec.eq_of_toNat_eq
                            have hsub : (hi - lo).toNat = hi.toNat - lo.toNat :=
                              BitVec.toNat_sub_of_le (BitVec.le_def.mpr hloLeHi)
                            change (hi - lo + 1#64).toNat = _
                            rw [bv64_add_toNat (by rw [hsub]; change _ + 1 < _; omega),
                              hsub, show (1#64 : BitVec 64).toNat = 1 from rfl,
                              bv64_ofNat_toNat_of_lt (by omega)]
                          have hdEq :
                              declSp =
                                (3#64 <<< 32) ||| BitVec.ofNat 64 (hi.toNat - lo.toNat + 1) := by
                            rw [← houtEq]
                            first | assumption | (symm; assumption)
                          exact hQ' 1#64 (Or.inr rfl) fun _ =>
                            Or.inl ⟨hExt, cHi, cLo, cBv,
                              rawOpChildren_cnt3 t.1 (t.2.1 / 4) nr hc3,
                              hspHi, hspLo, hspBv, hloLeHi, hhiLtW, hdEq⟩
            · -- `op != CPC_OP_BV_EXTRACT`:
              clear hNotExtRaw
              c0_hstraight
              refine wp_jnz_split (fun _ => by c0_hstraight; exact herr0) (fun hcnt2Raw => ?_)
              have hc2 : rawOpCnt nr = 2 := by
                have heq : (cnt : BitVec 32) = 2#32 := bne_eq_false_iff_eq.mp hcnt2Raw
                dsimp only at hcnt
                rw [← hcnt, heq]; rfl
              clear hcnt2Raw
              rcases rawOpChildren_cnt2 hctx hfr hc2 with ⟨_, hch2, ha0B, ha0S, ha1B, ha1S⟩
              have ha0Mem : nr.a0.toNat ∈ rawOpChildren t.1 (t.2.1 / 4) nr := by
                dsimp only [t, nr]; rw [hch2]; exact List.mem_cons_self ..
              have ha0Ok := (hctx.2.2.2 _ (rawOpFramed_children_lt hfr _ ha0Mem)).2
              obtain ⟨Rn, hmN⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
              sym =>
                fsteps_nogrp
                ftactic =>
                  clear hmN Rn
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                  refine ⟨isCertW != 0#32, in0, cert, R, hdag, ha0B, ha0S, hhm.elim, ?_⟩
                  dsimp only; c0_hstraight
                  refine wp_jnz_split (fun _ => by c0_hstraight; exact herr0) (fun hsp0Raw => ?_)
                  have hsp0 : rawNodeSpack in0 cert nr.a0.toNat = 0x0000000100000000#64 :=
                    bne_eq_false_iff_eq.mp hsp0Raw
                  clear hsp0Raw
                  obtain ⟨Rn, hmN⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      clear hmN Rn
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNatLit
                      refine ⟨isCertW != 0#32, in0, cert, R, hdag, ha0B, ha0Ok, hhm.elim, ?_⟩
                      obtain ⟨Rn, hmN⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          clear hmN Rn
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                          refine ⟨isCertW != 0#32, in0, cert, R, hdag, ha1B, ha1S, hhm.elim, ?_⟩
                          dsimp only
                          let k := rawNodeNatLitCode in0 cert nr.a0.toNat
                          let sp1 := rawNodeSpack in0 cert nr.a1.toNat
                          c0_hstraight
                          refine wp_jnz_split (fun hI2BRaw => ?_) (fun hNotI2BRaw => ?_)
                          · -- `op == CPC_OP_INT_TO_BV` (`0x006B#32`):
                            have hI2B : op = 0x006B#32 := beq_iff_eq.mp hI2BRaw
                            clear hI2BRaw
                            c0_hfast_nobound
                            all_goals try exact herr0
                            have hsp1I : sp1 = 0x0000000100000000#64 := by
                              dsimp only [sp1, nr]; bv_omega
                            have hk1 : 1 ≤ k.toNat :=
                              Nat.not_lt.mp (by assumption)
                            have hkMax : k.toNat < maxBvWidth :=
                              Nat.lt_of_not_le (by assumption)
                            have hdEq : declSp = (3#64 <<< 32) ||| BitVec.ofNat 64 k.toNat := by
                              rw [bv64_ofNat_toNat_self k]
                              first | assumption | (symm; assumption)
                            exact hQ' 1#64 (Or.inr rfl) fun _ =>
                              Or.inr (Or.inl ⟨hI2B, nr.a0.toNat, nr.a1.toNat, hch2,
                                hsp0, hsp1I, hk1, hkMax, hdEq⟩)
                          · clear hNotI2BRaw
                            c0_hstraight
                            refine wp_jnz_split (fun _ => by c0_hstraight; exact herr0)
                              (fun hsp1BvRaw => ?_)
                            have hsp1Bv : (sp1 >>> 32) = 3#64 := bne_eq_false_iff_eq.mp hsp1BvRaw
                            clear hsp1BvRaw
                            let w := (BitVec.setWidth 32 sp1).toNat
                            have hw64 : (BitVec.setWidth 64 (BitVec.setWidth 32 sp1)).toNat = w :=
                              bv32_setWidth64_toNat _
                            have hwLt32 : w < 2 ^ 32 := (BitVec.setWidth 32 sp1).isLt
                            c0_hstraight
                            -- `op == ZERO_EXT || op == SIGN_EXT` (`0x0057 | 0x0058`):
                            refine wp_join_same (ts := [])
                              (fun () => op = 0x0057#32 ∨ op = 0x0058#32)
                              (fun _ () hExtZS => ?_)
                              (fun _jZS hJZS => ?_)
                            · c0_hfast_nobound
                              all_goals try exact herr0
                              have hkMax : k.toNat < maxBvWidth :=
                                Nat.lt_of_not_le (by assumption)
                              have hwkEq :
                                  (BitVec.setWidth 64 (BitVec.setWidth 32 sp1) + k).toNat =
                                    w + k.toNat := by
                                have hkMax' : k.toNat < 268435456 := hkMax
                                rw [bv64_add_toNat (by rw [hw64]; omega), hw64]
                              have hwkMax : w + k.toNat < maxBvWidth := by
                                have h1 :
                                    (BitVec.setWidth 64 (BitVec.setWidth 32 sp1) + k).toNat <
                                      maxBvWidth :=
                                  Nat.lt_of_not_le (by assumption)
                                rwa [hwkEq] at h1
                              have hdEq :
                                  declSp = (3#64 <<< 32) ||| BitVec.ofNat 64 (w + k.toNat) := by
                                rw [← hwkEq, bv64_ofNat_toNat_self]
                                first | assumption | (symm; assumption)
                              exact hQ' 1#64 (Or.inr rfl) fun _ =>
                                Or.inr (Or.inr (Or.inl ⟨hExtZS, nr.a0.toNat, nr.a1.toNat,
                                  hch2, hsp0, hsp1Bv, hkMax, hwkMax, hdEq⟩))
                            · c0_hfast_nogrp_nobound
                              all_goals try exact herr0
                              · apply hJZS; exact Or.inl (by bv_omega)
                              · apply hJZS; exact Or.inr (by bv_omega)
                              · -- `op == CPC_OP_BV_REPEAT` (`0x0059#32`):
                                have hRep : op = 0x0059#32 := by bv_omega
                                c0_hfast_nobound
                                all_goals try exact herr0
                                have hk1 : 1 ≤ k.toNat :=
                                  Nat.not_lt.mp (by assumption)
                                have hkMax : k.toNat < maxBvWidth :=
                                  Nat.lt_of_not_le (by assumption)
                                have hwkEq :
                                    (BitVec.setWidth 64 (BitVec.setWidth 32 sp1) * k).toNat =
                                      w * k.toNat := by
                                  have hkMax' : k.toNat < 268435456 := hkMax
                                  rw [bv64_mul_toNat_of_lt (by rw [hw64]; exact hwLt32)
                                    (by omega), hw64]
                                have hwkMax : w * k.toNat < maxBvWidth := by
                                  have h1 :
                                      (BitVec.setWidth 64 (BitVec.setWidth 32 sp1) * k).toNat <
                                        maxBvWidth := by
                                    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth]
                                    exact Nat.lt_of_not_le (by assumption)
                                  rwa [hwkEq] at h1
                                have hdEq :
                                    declSp = (3#64 <<< 32) ||| BitVec.ofNat 64 (w * k.toNat) := by
                                  rw [← hwkEq, bv64_ofNat_toNat_self]
                                  first | assumption | (symm; assumption)
                                exact hQ' 1#64 (Or.inr rfl) fun _ =>
                                  Or.inr (Or.inr (Or.inr (Or.inl ⟨hRep, nr.a0.toNat, nr.a1.toNat,
                                    hch2, hsp0, hsp1Bv, hk1, hkMax, hwkMax, hdEq⟩)))
                              · -- `op == BV_ROT_LEFT || op == BV_ROT_RIGHT` (`0x005A | 0x005B`):
                                c0_hfast_nobound
                                all_goals try exact herr0
                                · have hRot : op = 0x005A#32 ∨ op = 0x005B#32 :=
                                    Or.inl (by bv_omega)
                                  exact hQ' 1#64 (Or.inr rfl) fun _ =>
                                    Or.inr (Or.inr (Or.inr (Or.inr ⟨hRot, nr.a0.toNat, nr.a1.toNat,
                                      hch2, hsp0, hsp1Bv,
                                      by dsimp only [k, nr]; bv_omega,
                                      by first | assumption | (symm; assumption)⟩)))
                                · have hRot : op = 0x005A#32 ∨ op = 0x005B#32 :=
                                    Or.inr (by bv_omega)
                                  exact hQ' 1#64 (Or.inr rfl) fun _ =>
                                    Or.inr (Or.inr (Or.inr (Or.inr ⟨hRot, nr.a0.toNat, nr.a1.toNat,
                                      hch2, hsp0, hsp1Bv,
                                      by dsimp only [k, nr]; bv_omega,
                                      by first | assumption | (symm; assumption)⟩)))
          · sym =>
              fsteps
              · tactic => exact rawOpCnt_of_shiftr16_eq3 (by assumption)
              · tactic => exact rawOpCnt_of_shiftr16_ne3 (by assumption)

/-! ## 3. `cpc_check_one_node_wp` -/

private theorem cpc_check_one_node_op_dispatch_wp (Γ : Env)
    (hCore : Γ.Has "cpc_check_op_core" cpcCheckOpCoreSpec)
    (hInt : Γ.Has "cpc_check_op_int" cpcCheckOpIntSpec)
    (hBvIdx : Γ.Has "cpc_check_op_bv_idx" cpcCheckOpBvIdxSpec)
    (hBvSimp : Γ.Has "cpc_check_op_bv_simple" cpcCheckOpBvSimpleSpec)
    {in0Ptr certPtr : Val i64} {isCertW selfId op : Val i32} {declSp : Val i64}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {in0 cert : List UInt8} {R : Mem 64 → Prop}
    (hctx : RawNodeCtxUpTo (isCertW != 0#32) in0Ptr in0 certPtr cert selfId.toNat)
    (hfr : RawOpFramedAt (isCertW != 0#32) in0 cert selfId.toNat)
    (hopEq : op = (rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32)
    (hdeclEq : declSp = rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
      (rawNodeRec in0 cert selfId.toNat).sort_id.toNat)
    (hm : (cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m)
    (herr0 : Q (0#64, ()) m)
    (hQ : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawOneNodeOk (isCertW != 0#32) in0 cert selfId.toNat) → Q (r, ()) m) :
    ((op.toNat ≤ 0x000F ∨ op = 0x0090#32) →
      wp Γ Q X (Expr.call (as := [i64, i64, i32, i32, i32, i64]) (bs := [i64])
        "cpc_check_op_core"
        (Arg.var in0Ptr, Arg.var certPtr, Arg.var isCertW,
         Arg.var selfId, Arg.var op, Arg.var declSp, ())
        fun r => Expr.ret (Arg.var r.1, ())) m) ∧
    (((0x0020 ≤ op.toNat ∧ op.toNat ≤ 0x002F) ∨ op = 0x0091#32 ∨ op = 0x0092#32) →
      wp Γ Q X (Expr.call (as := [i64, i64, i32, i32, i32, i64]) (bs := [i64])
        "cpc_check_op_int"
        (Arg.var in0Ptr, Arg.var certPtr, Arg.var isCertW,
         Arg.var selfId, Arg.var op, Arg.var declSp, ())
        fun r => Expr.ret (Arg.var r.1, ())) m) ∧
    (((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32) →
      wp Γ Q X (Expr.call (as := [i64, i64, i32, i32, i32, i64]) (bs := [i64])
        "cpc_check_op_bv_idx"
        (Arg.var in0Ptr, Arg.var certPtr, Arg.var isCertW,
         Arg.var selfId, Arg.var op, Arg.var declSp, ())
        fun r => Expr.ret (Arg.var r.1, ())) m) ∧
    ((0x0040 ≤ op.toNat ∧ op.toNat ≤ 0x006E ∧
        ¬ ((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32)) →
      wp Γ Q X (Expr.call (as := [i64, i64, i32, i32, i32, i64]) (bs := [i64])
        "cpc_check_op_bv_simple"
        (Arg.var in0Ptr, Arg.var certPtr, Arg.var isCertW,
         Arg.var selfId, Arg.var op, Arg.var declSp, ())
        fun r => Expr.ret (Arg.var r.1, ())) m) := by
  let _ := herr0
  have hopCtx := rawOpNodeCtx_of_rawNodeCtxUpTo hctx
  have harLe6 : ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16).toNat ≤ 6 :=
    Nat.le_trans hfr.2.1 (by decide)
  refine ⟨fun hg => ?_, fun hg => ?_, fun hg => ?_, fun hg => ?_⟩
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCore
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => ?_⟩
    c0_hstraight
    apply hQ r hr01; intro h1
    have hok := hr1 h1
    rw [hopEq] at hg; rw [hopEq, hdeclEq] at hok
    cases hisC : (isCertW != 0#32)
    · rw [hisC] at hfr hok
      exact ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, hfr.2.2, Or.inl ⟨hg, hok⟩⟩)⟩
    · rw [hisC] at hfr hok
      exact ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, hfr.2.2, Or.inl ⟨hg, hok⟩⟩)⟩
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hInt
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => ?_⟩
    c0_hstraight
    apply hQ r hr01; intro h1
    have hok := hr1 h1
    rw [hopEq] at hg; rw [hopEq, hdeclEq] at hok
    cases hisC : (isCertW != 0#32)
    · rw [hisC] at hfr hok
      exact ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, hfr.2.2, Or.inr (Or.inl ⟨hg, hok⟩)⟩)⟩
    · rw [hisC] at hfr hok
      exact ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, hfr.2.2, Or.inr (Or.inl ⟨hg, hok⟩)⟩)⟩
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBvIdx
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => ?_⟩
    c0_hstraight
    apply hQ r hr01; intro h1
    have hok := hr1 h1
    rw [hopEq] at hg; rw [hopEq, hdeclEq] at hok
    cases hisC : (isCertW != 0#32)
    · rw [hisC] at hfr hok
      exact ⟨hfr.1, harLe6,
        Or.inr (Or.inr ⟨hfr.2.1, hfr.2.2, Or.inr (Or.inr (Or.inl ⟨hg, hok⟩))⟩)⟩
    · rw [hisC] at hfr hok
      exact ⟨hfr.1, harLe6,
        Or.inr (Or.inr ⟨hfr.2.1, hfr.2.2, Or.inr (Or.inr (Or.inl ⟨hg, hok⟩))⟩)⟩
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBvSimp
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => ?_⟩
    c0_hstraight
    apply hQ r hr01; intro h1
    have hok := hr1 h1
    rw [hopEq] at hg; rw [hopEq, hdeclEq] at hok
    cases hisC : (isCertW != 0#32)
    · rw [hisC] at hfr hok
      exact ⟨hfr.1, harLe6,
        Or.inr (Or.inr ⟨hfr.2.1, hfr.2.2, Or.inr (Or.inr (Or.inr ⟨hg, hok⟩))⟩)⟩
    · rw [hisC] at hfr hok
      exact ⟨hfr.1, harLe6,
        Or.inr (Or.inr ⟨hfr.2.1, hfr.2.2, Or.inr (Or.inr (Or.inr ⟨hg, hok⟩))⟩)⟩

public theorem cpc_check_one_node_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hNodeSym : Γ.Has "cpc_check_node_sym" cpcCheckNodeSymSpec)
    (hSortPk : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hNodeLit : Γ.Has "cpc_check_node_lit" cpcCheckNodeLitSpec)
    (hPoolLt : Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec)
    (hCore : Γ.Has "cpc_check_op_core" cpcCheckOpCoreSpec)
    (hInt : Γ.Has "cpc_check_op_int" cpcCheckOpIntSpec)
    (hBvIdx : Γ.Has "cpc_check_op_bv_idx" cpcCheckOpBvIdxSpec)
    (hBvSimp : Γ.Has "cpc_check_op_bv_simple" cpcCheckOpBvSimpleSpec) :
    ∀ xs m Q X, cpcCheckOneNodeSpec xs m Q X →
      Func.wp Γ cpc_check_one_node_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, selfId, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hctx, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hdag := hctx.1
  have hselfLt := rawNodeCtxUpTo_self_lt hctx
  have hlpB := rawLocalPoolLit_bounds_proj hdag
  dsimp only at hlpB
  have hpoolOffLt := rawLocalPoolLit_poolOff_lt hdag
  have hhm : CtxBox ((cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m) := hm
  clear hm
  let nr := rawNodeRec in0 cert selfId.toNat
  let t := rawLocalPoolLit (isCertW != 0#32) in0 cert
  unfold Func.wp cpc_check_one_node_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
      refine ⟨isCertW != 0#32, in0, cert, R, hdag, hselfLt, hhm.elim, ?_⟩
      obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec hdag hselfLt hhm.elim
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_same (ts := [i32, i32, i32])
            (fun (sortB, locNP, locNL, ()) =>
              sortB.toNat = rawSortBound (isCertW != 0#32) in0 cert ∧
              locNP.toNat = t.2.2.1 ∧
              locNL.toNat = t.2.2.2.2)
            (fun _jH (sortB, locNP, locNL, ()) ⟨hsortB, hlocNP, hlocNL⟩ => ?_)
            (fun _jH _hJH => ?_)
          · sym =>
              fsteps_nogrp
              all_goals ftactic => try exact herr0
              ftactic =>
                clear hmBoth Rboth
                have hsortLt : nr.sort_id.toNat < rawSortBound (isCertW != 0#32) in0 cert := by
                  dsimp only [nr]; rw [← hsortB]; bv_omega
                have harLe6 : (nr.op_ar >>> 16).toNat ≤ 6 :=
                  Nat.not_lt.mp (by assumption)
                -- Peel `if (ar == 5 || ar == 6)`:
                refine wp_join_same (ts := [])
                  (fun () => (nr.op_ar >>> 16) = 5#32 ∨ (nr.op_ar >>> 16) = 6#32)
                  (fun _ () har56 => ?_)
                  (fun _jSym hJSym => ?_)
                · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSym
                  refine ⟨in0, cert, R, hctx, hsortLt, har56, hhm.elim, fun r hr01 hr1 => ?_⟩
                  c0_hstraight
                  apply hQ r hr01; intro h1
                  have hsymOk := hr1 h1
                  cases hisC : (isCertW != 0#32)
                  · rw [hisC] at hsortLt hsymOk
                    exact ⟨hsortLt, harLe6, Or.inl ⟨har56, hsymOk⟩⟩
                  · rw [hisC] at hsortLt hsymOk
                    exact ⟨hsortLt, harLe6, Or.inl ⟨har56, hsymOk⟩⟩
                · c0_hfast_nogrp_nobound
                  · apply hJSym; exact Or.inl (by dsimp only [nr]; bv_omega)
                  · apply hJSym; exact Or.inr (by dsimp only [nr]; bv_omega)
                  · have harLe4 : (nr.op_ar >>> 16).toNat ≤ 4 := by
                      have h5 : (nr.op_ar >>> 16) ≠ 5#32 := by assumption
                      have h6 : (nr.op_ar >>> 16) ≠ 6#32 := by assumption
                      have : (nr.op_ar >>> 16).toNat ≠ 5 := fun h =>
                        h5 (BitVec.eq_of_toNat_eq h)
                      have : (nr.op_ar >>> 16).toNat ≠ 6 := fun h =>
                        h6 (BitVec.eq_of_toNat_eq h)
                      omega
                    obtain ⟨Rboth2, hmBoth2⟩ := focus_probHdr_and_rawNodeRec hdag hselfLt hhm.elim
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        clear hmBoth2 Rboth2
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPk
                        refine ⟨isCertW != 0#32, in0, cert, R, hdag, rfl, hsortLt, hhm.elim, ?_⟩
                        try c0_hstraight
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
                        refine ⟨isCertW != 0#32, in0, cert, R, hdag,
                          fun hne => bne_iff_ne.mpr hne, hhm.elim, ?_⟩
                        dsimp only
                        c0_hstraight
                        refine wp_jnz_split (fun har4Raw => ?_) (fun hNotAr4Raw => ?_)
                        · -- `ar == CPC_AR_LITERAL` (`4#32`):
                          have har4 : (nr.op_ar >>> 16) = 4#32 := beq_iff_eq.mp har4Raw
                          clear har4Raw
                          c0_hstraight
                          refine wp_join_same (ts := [i64])
                            (fun (bp, ()) =>
                              bp = if (isCertW != 0#32) then certPtr else in0Ptr)
                            (fun _jBp (bp, ()) hbpEq => ?_)
                            (fun _jBp hJBp => by
                              c0_hfast_nobound
                              · apply hJBp
                                have h0 : isCertW = 0#32 := by bv_omega
                                simp [h0]
                              · apply hJBp
                                have hne : (isCertW != 0#32) = true :=
                                  bne_iff_ne.mpr (by bv_omega)
                                simp [hne])
                          subst hbpEq
                          obtain ⟨RnL, hmNL⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              clear hmNL RnL
                              obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
                              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeLit
                              have hpbSub :
                                  rawLocalPoolBase (isCertW != 0#32) in0Ptr certPtr in0 cert -
                                    (if (isCertW != 0#32) then certPtr else in0Ptr) =
                                  BitVec.ofNat 64 t.2.1 := by
                                rw [hlpB.2.2.1,
                                  show 4 * (t.2.1 / 4) = t.2.1 by
                                    have := hlpB.2.1; dsimp only [t]; omega]
                                bv_omega
                              have hlitOffEq :
                                  (((rawLocalPoolBase (isCertW != 0#32) in0Ptr certPtr in0 cert -
                                    (if (isCertW != 0#32) then certPtr else in0Ptr)) +
                                    (BitVec.setWidth 64 locNP <<< (2 : Val i64))) +
                                    (7 : Val i64)) &&& (0xFFFFFFFFFFFFFFF8 : Val i64) =
                                  BitVec.ofNat 64 t.2.2.2.1 := by
                                rw [hpbSub, bv64_align8_add_shl2 hpoolOffLt, hlocNP,
                                  ← hlpB.2.2.2.2.1]
                              refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
                                t.1, t.2.2.2.1, Rbuf, ?_, hlpB.1, ?_,
                                rawNodeCtxUpTo_bv_width_pos hctx hsortLt, hmBuf,
                                fun r hr01 hr1 => ?_⟩
                              · exact congrArg (_ + ·) hlitOffEq
                              · rw [hlocNL]; exact hlpB.2.2.2.2.2.1
                              · clear hmBuf Rbuf
                                c0_hstraight
                                apply hQ r hr01; intro h1
                                have hlitOk := hr1 h1
                                rw [hlocNL] at hlitOk
                                dsimp only [t] at hlitOk
                                cases hisC : (isCertW != 0#32)
                                · rw [hisC] at hsortLt hlitOk
                                  exact ⟨hsortLt, harLe6, Or.inr (Or.inl ⟨har4, hlitOk⟩)⟩
                                · rw [hisC] at hsortLt hlitOk
                                  exact ⟨hsortLt, harLe6, Or.inr (Or.inl ⟨har4, hlitOk⟩)⟩
                        · -- `ar <= 3`:
                          have harNe4 : (nr.op_ar >>> 16) ≠ 4#32 :=
                            beq_eq_false_iff_ne.mp hNotAr4Raw
                          clear hNotAr4Raw
                          have harLe3 : (nr.op_ar >>> 16).toNat ≤ 3 := by
                            have : (nr.op_ar >>> 16).toNat ≠ 4 := fun h =>
                              harNe4 (BitVec.eq_of_toNat_eq h)
                            omega
                          -- Join across 4-way arity framing check into `RawOpFramedAt`:
                          refine wp_join_same (ts := [])
                            (fun () => RawOpFramedAt (isCertW != 0#32) in0 cert selfId.toNat)
                            (fun _ () hfr => ?_)
                            (fun _jFr hJFr => ?_)
                          · -- Operator range dispatch (`core` / `int` / `bv_idx` / `bv_simple`):
                            have hdisp := cpc_check_one_node_op_dispatch_wp (X := X) Γ
                              hCore hInt hBvIdx hBvSimp hctx hfr rfl rfl hhm.elim herr0 hQ
                            rcases hdisp with ⟨hdCore, hdInt, hdBvIdx, hdBvSimp⟩
                            refine wp_join_same (ts := [])
                              (fun () => (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x000F ∨
                                (nr.op_ar &&& 0xFFFF#32) = 0x0090#32)
                              (fun _ () hg => hdCore hg)
                              (fun _jC1 hJC1 => ?_)
                            c0_hfast_nogrp_nobound
                            · apply hJC1; exact Or.inl (by bv_omega)
                            · apply hJC1; exact Or.inr (by bv_omega)
                            · refine wp_join_same (ts := [])
                                (fun () =>
                                  (0x0020 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
                                    (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x002F) ∨
                                  (nr.op_ar &&& 0xFFFF#32) = 0x0091#32 ∨
                                  (nr.op_ar &&& 0xFFFF#32) = 0x0092#32)
                                (fun _ () hg => hdInt hg)
                                (fun _jC2 hJC2 => ?_)
                              dsimp only
                              refine wp_join_same (ts := []) (fun () => True)
                                (fun _ () _ => ?_)
                                (fun _jC2a hJC2a => by
                                  c0_hfast_nogrp_nobound
                                  · apply hJC2; exact Or.inl (by dsimp only [nr]; bv_omega)
                                  · exact hJC2a () trivial
                                  · exact hJC2a () trivial)
                              c0_hfast_nogrp_nobound
                              · apply hJC2; exact Or.inr (Or.inl (by bv_omega))
                              · apply hJC2; exact Or.inr (Or.inr (by bv_omega))
                              · refine wp_join_same (ts := [])
                                  (fun () =>
                                    (0x0056 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
                                      (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x005B) ∨
                                    (nr.op_ar &&& 0xFFFF#32) = 0x006B#32)
                                  (fun _ () hg => hdBvIdx hg)
                                  (fun _jC3 hJC3 => ?_)
                                dsimp only
                                refine wp_join_same (ts := [])
                                  (fun () => ¬ (0x0056 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
                                    (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x005B))
                                  (fun _ () hNot56_5B => ?_)
                                  (fun _jC3a hJC3a => by
                                    c0_hfast_nogrp_nobound
                                    · apply hJC3; exact Or.inl (by dsimp only [nr]; bv_omega)
                                    · apply hJC3a; dsimp only [nr]; bv_omega
                                    · apply hJC3a; dsimp only [nr]; bv_omega)
                                c0_hfast_nogrp_nobound
                                · apply hJC3; exact Or.inr (by bv_omega)
                                · exact hdBvSimp ⟨by bv_omega, by bv_omega, fun h =>
                                    h.elim hNot56_5B (by bv_omega)⟩
                                · exact herr0
                                · exact herr0
                          · -- Prove 4-way arity framing check establishes `RawOpFramedAt`:
                            obtain ⟨RnF, hmNF⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
                            c0_hstraight
                            refine wp_jnz_split (fun har0Raw => ?_) (fun hNotAr0Raw => ?_)
                            · have har0 : (nr.op_ar >>> 16) = 0#32 := beq_iff_eq.mp har0Raw
                              sym =>
                                fsteps
                                all_goals ftactic => try exact herr0
                                tactic =>
                                  clear hmNF RnF
                                  have ha0z : nr.a0 = 0#32 := by dsimp only [nr]; bv_omega
                                  have ha1z : nr.a1 = 0#32 := by dsimp only [nr]; bv_omega
                                  cases hisC : (isCertW != 0#32) <;>
                                    (rw [hisC] at hsortLt
                                     exact ⟨hsortLt, harLe3, Or.inl ⟨har0, ha0z, ha1z⟩⟩)
                            · have harNe0 : (nr.op_ar >>> 16) ≠ 0#32 :=
                                beq_eq_false_iff_ne.mp hNotAr0Raw
                              refine wp_join_same (ts := [])
                                (fun () => RawOpFramedAt (isCertW != 0#32) in0 cert selfId.toNat)
                                (fun _ () h => hJFr () h)
                                (fun _jFr1 hJFr1 => ?_)
                              dsimp only; c0_hstraight
                              refine wp_jnz_split (fun har1Raw => ?_) (fun hNotAr1Raw => ?_)
                              · have har1 : (nr.op_ar >>> 16) = 1#32 := beq_iff_eq.mp har1Raw
                                sym =>
                                  fsteps
                                  all_goals ftactic => try exact herr0
                                  tactic =>
                                    clear hmNF RnF
                                    have ha0Lt : nr.a0.toNat < selfId.toNat := by
                                      dsimp only [nr]; bv_omega
                                    have ha1z : nr.a1 = 0#32 := by dsimp only [nr]; bv_omega
                                    cases hisC : (isCertW != 0#32) <;>
                                      (rw [hisC] at hsortLt
                                       exact ⟨hsortLt, harLe3,
                                         Or.inr (Or.inl ⟨har1, ha0Lt, ha1z⟩)⟩)
                              · have harNe1 : (nr.op_ar >>> 16) ≠ 1#32 :=
                                  beq_eq_false_iff_ne.mp hNotAr1Raw
                                refine wp_join_same (ts := [])
                                  (fun () => RawOpFramedAt (isCertW != 0#32) in0 cert selfId.toNat)
                                  (fun _ () h => hJFr1 () h)
                                  (fun _jFr2 hJFr2 => ?_)
                                dsimp only; c0_hstraight
                                refine wp_jnz_split (fun har2Raw => ?_) (fun hNotAr2Raw => ?_)
                                · have har2 : (nr.op_ar >>> 16) = 2#32 := beq_iff_eq.mp har2Raw
                                  sym =>
                                    fsteps
                                    all_goals ftactic => try exact herr0
                                    tactic =>
                                      clear hmNF RnF
                                      have ha0Lt : nr.a0.toNat < selfId.toNat := by
                                        dsimp only [nr]; bv_omega
                                      have ha1Lt : nr.a1.toNat < selfId.toNat := by
                                        dsimp only [nr]; bv_omega
                                      cases hisC : (isCertW != 0#32) <;>
                                        (rw [hisC] at hsortLt
                                         exact ⟨hsortLt, harLe3,
                                           Or.inr (Or.inr (Or.inl ⟨har2, ha0Lt, ha1Lt⟩))⟩)
                                · have harNe2 : (nr.op_ar >>> 16) ≠ 2#32 :=
                                    beq_eq_false_iff_ne.mp hNotAr2Raw
                                  have har3 : (nr.op_ar >>> 16) = 3#32 := by
                                    apply BitVec.eq_of_toNat_eq
                                    have : (nr.op_ar >>> 16).toNat ≠ 0 := fun h =>
                                      harNe0 (BitVec.eq_of_toNat_eq h)
                                    have : (nr.op_ar >>> 16).toNat ≠ 1 := fun h =>
                                      harNe1 (BitVec.eq_of_toNat_eq h)
                                    have : (nr.op_ar >>> 16).toNat ≠ 2 := fun h =>
                                      harNe2 (BitVec.eq_of_toNat_eq h)
                                    change (nr.op_ar >>> 16).toNat = 3; omega
                                  sym =>
                                    fsteps_nogrp
                                    all_goals ftactic => try exact herr0
                                    ftactic =>
                                      clear hmNF RnF
                                      have ha1Ge3 : 3 ≤ nr.a1.toNat := by
                                        dsimp only [nr]; bv_omega
                                      have ha01Le : nr.a0.toNat + nr.a1.toNat ≤ t.2.2.1 := by
                                        dsimp only [nr]; rw [← hlocNP]; bv_omega
                                      obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
                                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                      apply hPoolLt
                                      have ha1LeNone : nr.a1.toNat ≤ noneId.toNat := by
                                        have := nr.a1.isLt
                                        change nr.a1.toNat ≤ 4294967295; omega
                                      refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
                                        t.1, t.2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1, ha1LeNone,
                                        by have := hlpB.2.2.2.1; dsimp only [t, nr] at *; omega,
                                        hmBuf, fun rp hrp01 hrp1 => ?_⟩
                                      clear hmBuf Rbuf
                                      c0_hfast_nobound
                                      · exact herr0
                                      · apply hJFr2
                                        have hplt := hrp1 (by bv_omega)
                                        cases hisC : (isCertW != 0#32) <;>
                                          (dsimp only [t] at ha01Le hplt
                                           rw [hisC] at hsortLt ha01Le hplt
                                           exact ⟨hsortLt, harLe3, Or.inr (Or.inr (Or.inr
                                             ⟨har3, ha1Ge3, ha01Le, hplt⟩))⟩)
          · by_cases hw0 : isCertW = 0#32
            · subst hw0
              sym =>
                fsteps
                tactic => exact ⟨rfl, rfl, rfl⟩
            · have hisC : (isCertW != 0#32) = true := bne_iff_ne.mpr hw0
              clear hmBoth Rboth
              have hdagT := hdag; rw [hisC] at hdagT
              have hctxB := hctx.2.2.2; rw [hisC] at hctxB; simp only [↓reduceIte] at hctxB
              have hhmT := hhm.elim; rw [hisC] at hhmT
              obtain ⟨Rall, hmAll⟩ := focus_probHdr_certHdr_and_certNodeRec
                hdagT hctxB.1 (hisC ▸ hselfLt) hhmT
              have hcB := hdagT.2.2; simp only [↓reduceIte] at hcB
              have hlim : (probHdrAt in0).toWire.nSorts.toNat +
                  (certHdrAt cert).toWire.nSortsX.toNat < 4294967295 := by
                simpa [noneId] using hcB.2.2.1
              sym =>
                fsteps
                tactic =>
                  have hsum :
                      ((probHdrAt in0).n_sorts + (certHdrAt cert).n_sorts_x).toNat =
                        (probHdrAt in0).toWire.nSorts.toNat +
                          (certHdrAt cert).toWire.nSortsX.toNat := by
                    rw [BitVec.toNat_add]
                    change ((probHdrAt in0).toWire.nSorts.toNat +
                      (certHdrAt cert).toWire.nSortsX.toNat) % 2 ^ 32 = _
                    exact Nat.mod_eq_of_lt (by omega)
                  dsimp only [t]
                  simp only [rawSortBound, rawLocalPoolLit, hisC, ↓reduceIte]
                  exact ⟨hsum, rfl, rfl⟩

/-! ## 4. `cpc_check_node_table_wp` -/

public theorem cpc_check_node_table_wp (Γ : Env)
    (hOne : Γ.Has "cpc_check_one_node" cpcCheckOneNodeSpec) :
    ∀ xs m Q X, cpcCheckNodeTableSpec xs m Q X →
      Func.wp Γ cpc_check_node_table_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, count, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hdag, hSortsP, hSymsP, hBranch, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hhm : CtxBox ((cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m) := hm
  clear hm
  have hmPh := bytes_focus_probHdr hdag.1.1 (by have := hdag.2.1; omega) (cpcBufs_in0 hhm.elim)
  let wantBase := if (isCertW != 0#32) then (probHdrAt in0).toWire.nNodes.toNat else 0
  have htotBound : wantBase + count.toNat < 4294967295 := by
    cases hisC : (isCertW != 0#32)
    · rw [hisC] at hBranch
      simp only [wantBase, hisC, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hBranch ⊢
      rw [hBranch]; simpa [noneId] using hdag.1.2.2.2.2.2.1
    · rw [hisC] at hBranch hdag
      have hcB := hdag.2.2; simp only [↓reduceIte] at hBranch hcB
      simp only [wantBase, hisC, ↓reduceIte]
      rw [hBranch.1]; simpa [noneId] using hcB.2.2.2.2
  unfold Func.wp cpc_check_node_table_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_same (ts := [i32])
        (fun (baseId, ()) => baseId.toNat = wantBase)
        (fun _jB (baseId, ()) hbaseEq => ?_)
        (fun _jB _hJB => ?_)
      · clear hmPh
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv_same (ts := [i32])
              (fun (k, ()) =>
                k.toNat ≤ count.toNat ∧
                RawNodePrefixOk (isCertW != 0#32) in0 cert k.toNat)
              (fun (k, ()) => count.toNat - k.toNat)
              (fun _j0 _hJ0 => by
                c0_hfast_nobound
                apply _hJ0
                exact ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩)
              (fun _jL (k, ()) ⟨hkLe, hpref⟩ _ih => ?_)
            c0_hfast_nogrp_nobound
            · have hkLt : k.toNat < count.toNat := by bv_omega
              have hsumNat : (baseId + k).toNat = wantBase + k.toNat := by
                rw [BitVec.toNat_add, hbaseEq, Nat.mod_eq_of_lt (by omega)]
              have hctxK :
                  RawNodeCtxUpTo (isCertW != 0#32) in0Ptr in0 certPtr cert
                    (baseId + k).toNat := by
                refine ⟨hdag, hSortsP, hSymsP, ?_⟩
                cases hisC : (isCertW != 0#32)
                · have hcertNil : cert = [] := by
                    have hdF := hdag.2.2; rw [hisC] at hdF
                    simp only [Bool.false_eq_true, ↓reduceIte] at hdF
                    exact hdF.2
                  rw [hisC] at hBranch hpref
                  rw [hcertNil] at hpref
                  simp only [wantBase, hisC, Bool.false_eq_true, ↓reduceIte,
                    Nat.zero_add] at hBranch hsumNat ⊢
                  rw [hsumNat]
                  exact ⟨by omega, hpref⟩
                · rw [hisC] at hBranch hpref
                  simp only [wantBase, hisC, ↓reduceIte] at hBranch hsumNat ⊢
                  rcases hBranch with ⟨hcntEq, hNodesP, hSortsC, hSymsC⟩
                  rw [hsumNat]
                  refine ⟨by omega, by omega, hNodesP, hSortsC, hSymsC, ?_⟩
                  have hsub :
                      (probHdrAt in0).toWire.nNodes.toNat + k.toNat -
                        (probHdrAt in0).toWire.nNodes.toNat = k.toNat := by omega
                  rwa [hsub]
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hOne
              refine ⟨in0, cert, R, hctxK, hhm.elim, fun r hr01 hr1 => ?_⟩
              c0_hfast_nobound
              · exact herr0
              · apply _ih <;> dsimp only
                · have hk1 : (k + (1 : Val i32)).toNat = k.toNat + 1 := by
                    change (k + 1#32).toNat = k.toNat + 1
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  rw [hk1]; omega
                · have hk1 : (k + (1 : Val i32)).toNat = k.toNat + 1 := by
                    change (k + 1#32).toNat = k.toNat + 1
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have honeOk := hr1 (by bv_omega)
                  rw [hsumNat] at honeOk
                  rw [hk1]
                  refine ⟨by omega, fun i hi => ?_⟩
                  by_cases hik : i = k.toNat
                  · subst hik; exact honeOk
                  · exact hpref i (by omega)
            · have hkEq : k.toNat = count.toNat := by bv_omega
              exact hQ 1#64 (Or.inr rfl) (fun _ => hkEq ▸ hpref)
      · by_cases hw0 : isCertW = 0#32
        · subst hw0
          sym =>
            fsteps
            tactic => simp [wantBase]
        · have hisC : (isCertW != 0#32) = true := bne_iff_ne.mpr hw0
          sym =>
            fsteps
            tactic =>
              simp only [wantBase, hisC, ↓reduceIte]
              rfl

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
