/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtNodeOps
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Omega

/-!
# FrameCalc WP Proofs: Structural Match & 2-Lit Tseitin (`Cpc.CheckCore.Proofs.Rules.Helpers1a`)

Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` overrides) FrameCalc WP soundness for the first 7 C0 functions of
`Cpc.CheckCore.Src.Rules`:
1. `cpc_node_is_var_sym_wp` (`cpcNodeIsVarSymSpec`)
2. `cpc_node_pool_base_wp` (`cpcNodePoolBaseSpec`)
3. `cpc_unwrap_not_wp` (`cpcUnwrapNotSpec`)
4. `cpc_match_not_wp` (`cpcMatchNotSpec`)
5. `cpc_child_in_op_wp` (`cpcChildInOpSpec`)
6. `cpc_bin_children_wp` (`cpcBinChildrenSpec`)
7. `cpc_check_tseitin_2lit_wp` (`cpcCheckTseitin2LitSpec`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 1. Pure `RawDagCtx`, `BitVec`, & `O(1)` FrameCalc V2.9 WP Steppers -/

private instance : LawfulBEq ArityCode where
  eq_of_beq h := (ArityCode.beq_iff _ _).mp h
  rfl := (ArityCode.beq_iff _ _).mpr rfl

private instance : LawfulBEq SymKind where
  eq_of_beq h := (SymKind.beq_iff _ _).mp h
  rfl := (SymKind.beq_iff _ _).mpr rfl

private theorem raw_op_ar_iff {raw : CpcNodeRec} {nr : NodeRec}
    (hop : (raw.op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat)
    (har : (raw.op_ar >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat) :
    (∀ (opC : UInt16) (arC : ArityCode),
      raw.op_ar = BitVec.ofNat 32 (opC.toNat + arC.toUInt16.toNat * 65536) ↔
        (nr.ar = arC ∧ nr.op = opC)) ∧
    (∀ (wantOp : BitVec 32), wantOp.toNat < 2 ^ 16 →
      ((raw.op_ar &&& 0xFFFF#32) = wantOp ↔ nr.op = UInt16.ofNat wantOp.toNat)) ∧
    (((raw.op_ar >>> 16) = 2#32 ↔ nr.ar = .inline2) ∧
     ((raw.op_ar >>> 16) = 3#32 ↔ nr.ar = .pooled)) := by
  rcases cpc_raw_op_ar_decode hop har with ⟨hexact, hopIff, harIff⟩
  refine ⟨hexact, fun wantOp hwLt => ?_, harIff .inline2, harIff .pooled⟩
  simpa [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hwLt,
    BitVec.ofNat_toNat, BitVec.setWidth_eq] using hopIff (UInt16.ofNat wantOp.toNat)

private theorem wp_nr_ld_a1 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.a1) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var addr, .imm 4, ())⟩ fun p => .load i32 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_ld_nr_a1 hm rfl hk

private theorem wp_nr_ld_opar {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.op_ar) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var addr, .imm 8, ())⟩ fun p => .load i32 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_ld_nr_opar hm rfl hk

private theorem wp_hdr64_ld_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (hlen : bs.length = 64) (hoff : off + 4 ≤ 64)
    (hslice : (bs.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var base, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i32 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_load_hdr64_u32 off hm rfl hlen hoff hslice hk

local fc_recipe! split_ret0_l := "
  c0_hsplit_nobound
  · c0_hfast_nogrp_nobound; exact herr0"

local fc_recipe! nr_opar_ret0 (hm) := "
  refine wp_nr_ld_opar $hm ?_
  c0_hsplit_nobound
  · c0_hfast_nogrp_nobound; exact herr0"

/-! ## 2. WP Proofs for Structural Helpers (`cpc_node_is_var_sym` .. `cpc_bin_children`) -/

private theorem symKind_toUInt8_of_ofUInt8? {b : UInt8} {sk : SymKind}
    (h : SymKind.ofUInt8? b = some sk) : sk.toUInt8 = b := by
  unfold SymKind.ofUInt8? SymKind.ofUInt8?.match_1 at h; dsimp only at h
  by_cases h0 : b = 0; · subst h0; cases h; rfl
  rw [dite_eq_right h0] at h
  by_cases h1 : b = 1; · subst h1; cases h; rfl
  rw [dite_eq_right h1] at h
  by_cases h2 : b = 2; · subst h2; cases h; rfl
  rw [dite_eq_right h2] at h
  by_cases h3 : b = 3; · subst h3; cases h; rfl
  rw [dite_eq_right h3] at h; cases h

private theorem rawSymRec_is_var_iff {yr : CpcSymRec} {wyr : SymRec}
    (hyrW : yr.toWire? = some wyr) :
    ((yr.kind_arity &&& 0xFF#32) == 1#32) = (wyr.kind == .varSym) := by
  unfold CpcSymRec.toWire? SymRec.ofRaw? at hyrW
  dsimp only [Bind.bind, Option.bind] at hyrW
  cases hk : SymKind.ofUInt8? (UInt32.ofBitVec yr.kind_arity).toUInt8 with
  | none => rw [hk] at hyrW; cases hyrW
  | some k =>
    rw [hk] at hyrW; rw [← Option.some.inj hyrW]; dsimp only
    have hlo : (yr.kind_arity &&& 0xFF#32).toNat =
        (UInt32.ofBitVec yr.kind_arity).toUInt8.toNat := by
      rw [BitVec.toNat_and, show (0xFF#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]; rfl
    have hcode := symKind_toUInt8_of_ofUInt8? hk
    by_cases hv : (yr.kind_arity &&& 0xFF#32) = 1#32
    · have hu1 : (UInt32.ofBitVec yr.kind_arity).toUInt8 = 1 :=
        UInt8.toNat_inj.mp (by rw [← hlo, hv]; rfl)
      rw [hv]; rw [hu1] at hk; cases hk; rfl
    · rw [beq_eq_false_iff_ne.mpr hv]; symm; rw [Bool.eq_false_iff]
      intro hkv; rw [beq_iff_eq] at hkv; rw [hkv] at hcode
      exact hv (BitVec.eq_of_toNat_eq (hlo.trans (congrArg UInt8.toNat hcode.symm)))

public theorem cpc_node_is_var_sym_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) :
    ∀ xs m Q X, cpcNodeIsVarSymSpec xs m Q X →
      Func.wp Γ cpc_node_is_var_sym_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, nid, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, hnid, hm, hQ⟩
  rcases cpc_rawDagCtx_node_lookup hctx hnid with ⟨hnidBnd, hnidD, nr, hnr⟩
  have hnb := nodeRec_bounds_of_rawDagCtx hctx hnidD hnr
  dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, _, _, hsymRefB, _⟩
  rcases raw_op_ar_iff hopEq harEq with ⟨hopArIff, _, _⟩
  have hdag := hctx.1
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    unfold cpcBufs; simp only [↓reduceIte]; fperm hm
  let raw := rawNodeRec in0 cert nid.toNat
  unfold Func.wp cpc_node_is_var_sym_body
  refine wp_call_node_addr_focus hAddr nid.toNat hdag rfl rfl rfl hnidBnd hm fun Rnode hmNode => ?_
  refine wp_nr_ld_opar hmNode ?_
  c0_hsplit_nobound
  · have hfalse : dagIsVarSymNodeB ⟨p, c⟩ nid.toNat = false := by
      unfold dagIsVarSymNodeB; rw [hnr]
      by_cases hcond : (nr.ar == .symRef && nr.op == NodeOp.symRef.toUInt16 && nr.a1 == 0) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact False.elim (hc ((hopArIff NodeOp.symRef.toUInt16 .symRef).mpr
          ⟨hcond.1.1, hcond.1.2⟩))
      · simp [hcond]
    c0_hfast_nogrp_nobound
    simpa [hfalse] using hQ
  · rcases (hopArIff NodeOp.symRef.toUInt16 .symRef).mp hc with ⟨harSym, hopSym⟩
    rcases hsymRefB harSym with ⟨_, ha1Zero, ha0LtSyms⟩
    refine wp_nr_ld_a1 hmNode ?_
    c0_hsplit_nobound
    · exact False.elim (hc (by rw [ha1Eq, ha1Zero]; rfl))
    · have hinv := rawDagCtx_inv hctx
      have ha0LtSymBnd : raw.a0.toNat < rawSymBound true in0 cert := by
        rw [ha0Eq]; unfold rawSymBound; simp only [↓reduceIte]
        rw [← hinv.2.2.1, ← hinv.2.2.2.1, ← hinv.2.2.2.2.2.1, ← hinv.2.2.2.2.2.2.2.2.2.2.2.1]
        exact ha0LtSyms
      obtain ⟨Rsym, hmSymAll⟩ := rawDag_focus_sym hdag ha0LtSymBnd hmBufs
      have hmPh : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
          (bytes (rawSymAddr in0Ptr certPtr in0 cert raw.a0.toNat)
            (rawSymRec in0 cert raw.a0.toNat).toBytes ⋆ Rsym)) m := by fperm hmSymAll
      have hmSym : (bytes (rawSymAddr in0Ptr certPtr in0 cert raw.a0.toNat)
          (rawSymRec in0 cert raw.a0.toNat).toBytes ⋆
          (bytes in0Ptr (probHdrAt in0).toBytes ⋆ Rsym)) m := by fperm hmSymAll
      refine wp_ld_nr_a0 hmNode rfl ?_
      refine wp_join_state (ts := [i64]) (fun sa : BitVec 64 => (sa, ()))
        (fun sa m' => m' = m ∧ sa = rawSymAddr in0Ptr certPtr in0 cert raw.a0.toNat)
        (fun _ sa m' ⟨hm', hsa⟩ => by
          subst hm'; subst hsa
          let yr := rawSymRec in0 cert raw.a0.toNat
          have hyrW := rawSymRec_toWire?_of_decode hctx.2.1 hctx.2.2.1
            (sid := nr.a0.toNat) (by dsimp only [DagView.nSyms] at ha0LtSyms; exact ha0LtSyms)
          have ha0Nat : raw.a0.toNat = nr.a0.toNat := by rw [ha0Eq]; rfl
          cases hsymOpt : (⟨p, c⟩ : DagView).symRec? nr.a0.toNat with
          | none =>
            exfalso; unfold DagView.symRec? at hsymOpt; dsimp only [DagView.nSyms] at ha0LtSyms
            by_cases h1 : nr.a0.toNat < p.syms.size
            · simp [h1] at hsymOpt
            · have h2 : nr.a0.toNat - p.syms.size < c.symsX.size := by omega
              simp [h1, h2] at hsymOpt
          | some wyr =>
            rw [hsymOpt, ← ha0Nat] at hyrW
            have hkindIff := rawSymRec_is_var_iff hyrW
            have hdagEq : dagIsVarSymNodeB ⟨p, c⟩ nid.toNat = (wyr.kind == .varSym) := by
              dsimp only [dagIsVarSymNodeB]; rw [hnr]; dsimp only
              have hco : (nr.ar == .symRef && nr.op == NodeOp.symRef.toUInt16 &&
                  nr.a1 == 0) = true := by simp [harSym, hopSym, ha1Zero]
              rw [ite_eq_left hco, hsymOpt]
            refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
              (fun r m'' => m'' = m' ∧ Q (r, ()) m')
              (fun _ r m'' ⟨hm'', hq⟩ => by subst hm''; c0_hfast_nogrp_nobound; exact hq)
              (fun JT hJT => by
                c0_hfast_nogrp_nobound
                refine wp_load_bytes_off 4 rfl (by decide) hmSym rfl
                  (by rw [yr.toBytes_length]; decide) (by rw [yr.toBytes_length]; decide)
                  yr.slice_kind_arity ?_
                c0_hsplit_nobound
                · have hB : (wyr.kind == .varSym) = true := hkindIff ▸ beq_iff_eq.mpr hc
                  c0_hfast_nogrp_nobound
                  exact hJT 1#64 m' ⟨rfl, by simpa [hdagEq, hB] using hQ⟩
                · have hB : (wyr.kind == .varSym) = false :=
                    hkindIff ▸ beq_eq_false_iff_ne.mpr hc
                  c0_hfast_nogrp_nobound
                  exact hJT 0#64 m' ⟨rfl, by simpa [hdagEq, hB] using hQ⟩))
        (fun JS hJS => by
          refine wp_hdr64_ld_u32 12 hmPh (CpcProbHdr.toBytes_length _) (by decide)
            (CpcProbHdr.slice_n_syms _) ?_
          c0_hsplit_nobound
          · have hltP : raw.a0.toNat < (probHdrAt in0).toWire.nSyms.toNat := hc
            refine wp_hdr64_ld_u32 8 hmPh (CpcProbHdr.toBytes_length _) (by decide)
              (CpcProbHdr.slice_n_sorts _) ?_
            c0_hfast_nogrp_nobound
            exact hJS _ m ⟨rfl, prob_sym_addr_eq in0Ptr certPtr hltP⟩
          · have hgeP : (probHdrAt in0).toWire.nSyms.toNat ≤ raw.a0.toNat := Nat.le_of_not_lt hc
            have hmCert := cpcBufs_cert rfl hmBufs
            have hcf := (hdag.2.2).1
            have hcertFit := (hdag.2.2).2.1
            have hmCh := bytes_focus_certHdr hcf.1 (by omega) hmCert
            refine wp_hdr64_ld_u32 8 hmCh (CpcCertHdr.toBytes_length _) (by decide)
              (CpcCertHdr.slice_n_sorts_x _) ?_
            refine wp_hdr64_ld_u32 12 hmPh (CpcProbHdr.toBytes_length _) (by decide)
              (CpcProbHdr.slice_n_syms _) ?_
            c0_hfast_nogrp_nobound
            exact hJS _ m ⟨rfl, cert_sym_addr_eq in0Ptr certPtr hgeP⟩)

public theorem cpc_node_pool_base_wp (Γ : Env)
    (hLocalPool : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec) :
    ∀ xs m Q X, cpcNodePoolBaseSpec xs m Q X →
      Func.wp Γ cpc_node_pool_base_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, nid, ⟨⟩⟩ m Q X ⟨in0, cert, R, hdag, hm, hQ⟩
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    unfold cpcBufs; simp only [↓reduceIte]; fperm hm
  have hin0Fit := hdag.2.1
  have hmPh := bytes_focus_probHdr hdag.1.1 (by omega) (cpcBufs_in0 hmBufs)
  unfold Func.wp cpc_node_pool_base_body
  refine wp_join_state (ts := [i32]) (fun ic : BitVec 32 => (ic, ()))
    (fun ic m' => m' = m ∧
      (ic != 0#32) = decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid.toNat))
    (fun _ ic m' ⟨hm', hic⟩ => by
      subst hm'
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLocalPool
      refine ⟨true, in0, cert, R, hdag, fun _ => rfl, hmBufs, ?_⟩
      c0_hfast_nogrp_nobound
      rwa [hic])
    (fun J hJ => by
      refine wp_hdr64_ld_u32 16 hmPh (CpcProbHdr.toBytes_length _) (by decide)
        (CpcProbHdr.slice_n_nodes _) ?_
      c0_hsplit_nobound
      · have hlt : nid.toNat < (probHdrAt in0).toWire.nNodes.toNat := hc
        c0_hfast_nogrp_nobound
        exact hJ 0#32 m ⟨rfl, (decide_eq_false (Nat.not_le.mpr hlt)).symm⟩
      · have hge : (probHdrAt in0).toWire.nNodes.toNat ≤ nid.toNat := Nat.le_of_not_lt hc
        c0_hfast_nogrp_nobound
        exact hJ 1#32 m ⟨rfl, (decide_eq_true hge).symm⟩)

public theorem cpc_unwrap_not_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) :
    ∀ xs m Q X, cpcUnwrapNotSpec xs m Q X →
      Func.wp Γ cpc_unwrap_not_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, tid, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, htid, hm, hQ⟩
  rcases cpc_rawDagCtx_node_lookup hctx htid with ⟨htidBnd, htidD, nr, hnr⟩
  have hnb := nodeRec_bounds_of_rawDagCtx hctx htidD hnr
  dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, _, _, hopEq, harEq, _⟩
  rcases raw_op_ar_iff hopEq harEq with ⟨hopArIff, _, _⟩
  unfold Func.wp cpc_unwrap_not_body
  refine wp_call_node_addr_focus hAddr tid.toNat hctx.1 rfl rfl rfl htidBnd hm
    fun Rnode hmNode => ?_
  refine wp_nr_ld_opar hmNode ?_
  c0_hsplit_nobound
  · rcases (hopArIff NodeOp.not.toUInt16 .inline1).mp hc with ⟨har1, hopN⟩
    refine wp_ld_nr_a0 hmNode rfl ?_
    c0_hfast_nogrp_nobound
    simpa [dagUnwrapNot?, hnr, har1, hopN, ha0Eq] using hQ
  · have hnone : dagUnwrapNot? ⟨p, c⟩ tid.toNat = none := by
      unfold dagUnwrapNot?; rw [hnr]
      by_cases hco : (nr.ar == .inline1 && nr.op == NodeOp.not.toUInt16) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hco
        exact False.elim (hc ((hopArIff NodeOp.not.toUInt16 .inline1).mpr hco))
      · simp [hco]
    c0_hfast_nogrp_nobound
    simpa [hnone] using hQ

public theorem cpc_match_not_wp (Γ : Env)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec) :
    ∀ xs m Q X, cpcMatchNotSpec xs m Q X →
      Func.wp Γ cpc_match_not_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, tid, inner, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, htid, hm, hQ⟩
  unfold Func.wp cpc_match_not_body
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hUnwrap
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, htid, hm, ?_⟩
  refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
    (fun r m' => m' = m ∧ Q (r, ()) m)
    (fun _ r m' ⟨hm', hq⟩ => by subst hm'; c0_hfast_nogrp_nobound; exact hq)
    (fun JT hJT => ?_)
  cases hu : dagUnwrapNot? ⟨p, c⟩ tid.toNat with
  | none =>
    c0_hsplit_nobound
    · exact False.elim (hc rfl)
    · have hfalse : dagMatchNotB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec inner) = false := by
        dsimp only [dagMatchNotB]; rw [hu]
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hQ
      c0_hfast_nogrp_nobound
      exact hJT 0#64 m ⟨rfl, hQ⟩
  | some a =>
    rcases cpc_dagUnwrapNot?_bounds hctx htid hu with ⟨_, _, haNe⟩
    have haNeBv : a.toBitVec ≠ 0xFFFFFFFF#32 := fun he => haNe (UInt32.toBitVec_inj.mp he)
    have haNeId : (a != noneId) = true := bne_iff_ne.mpr haNe
    c0_hsplit_nobound
    · c0_hsplit_nobound
      · have heqU : (a == UInt32.ofBitVec inner) = true := by
          rw [← hc]; exact beq_self_eq_true a
        have htrue : dagMatchNotB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec inner) = true := by
          dsimp only [dagMatchNotB]; rw [hu]; dsimp only; rw [haNeId, heqU]; rfl
        simp only [htrue, ↓reduceIte] at hQ
        c0_hfast_nogrp_nobound
        exact hJT 1#64 m ⟨rfl, hQ⟩
      · have hneU : (a == UInt32.ofBitVec inner) = false :=
          beq_eq_false_iff_ne.mpr fun he => hc (by rw [he])
        have hfalse : dagMatchNotB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec inner) = false := by
          dsimp only [dagMatchNotB]; rw [hu]; dsimp only; rw [haNeId, hneU]; rfl
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hQ
        c0_hfast_nogrp_nobound
        exact hJT 0#64 m ⟨rfl, hQ⟩
    · exact False.elim (haNeBv hc)

private theorem list_range_any_pool_true {pool : Array UInt32} {a0 n k : Nat} {ch : UInt32}
    (hk : k < n) (hmatch : pool[a0 + k]? = some ch) :
    ((List.range n).any fun j => pool[a0 + j]? == some ch) = true := by
  rw [List.any_eq_true]
  exact ⟨k, List.mem_range.mpr hk, beq_iff_eq.mpr hmatch⟩

private theorem list_range_any_pool_false {pool : Array UInt32} {a0 n : Nat} {ch : UInt32}
    (hall : ∀ j < n, pool[a0 + j]? ≠ some ch) :
    ((List.range n).any fun j => pool[a0 + j]? == some ch) = false := by
  rw [List.any_eq_false]
  intro j hj
  exact Bool.not_eq_true _ ▸
    Bool.eq_false_iff.mpr fun h => hall j (List.mem_range.mp hj) (beq_iff_eq.mp h)

public theorem cpc_child_in_op_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcChildInOpSpec xs m Q X →
      Func.wp Γ cpc_child_in_op_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, parentTid, wantOp, childTid, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, hpar, hwantLt, hm, hQ⟩
  rcases cpc_rawDagCtx_node_lookup hctx hpar with ⟨hparBnd, hparD, nr, hnr⟩
  have hnb := nodeRec_bounds_of_rawDagCtx hctx hparD hnr
  dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, hpoolB, _, _, _⟩
  rcases raw_op_ar_iff hopEq harEq with ⟨_, hopWantIff, har2Iff, har3Iff⟩
  let raw := rawNodeRec in0 cert parentTid.toNat
  let childU := UInt32.ofBitVec childTid
  let wantU := UInt16.ofNat wantOp.toNat
  unfold Func.wp cpc_child_in_op_body
  refine wp_call_node_addr_focus hAddr parentTid.toNat hctx.1 rfl rfl rfl hparBnd hm
    fun Rnode hmNode => ?_
  refine wp_nr_ld_opar hmNode ?_
  c0_hfast_nogrp_nobound
  refine wp_nr_ld_opar hmNode ?_
  c0_hsplit_nobound
  · have hneU : nr.op ≠ wantU := fun he => hc ((hopWantIff wantOp hwantLt).mpr he)
    have hfalse : dagChildInOpB ⟨p, c⟩ parentTid.toNat wantU childU = false := by
      unfold dagChildInOpB; simp [hnr, hneU]
    c0_hfast_nogrp_nobound
    simpa [wantU, childU, hfalse] using hQ
  · have hopMatch : nr.op = wantU := (hopWantIff wantOp hwantLt).mp hc
    c0_hsplit_nobound
    · have har2 : nr.ar = .inline2 := har2Iff.mp hc
      refine wp_ld_nr_a0 hmNode rfl ?_
      c0_hsplit_nobound
      · have ha0U : (nr.a0 == childU) = true := by
          rw [ha0Eq] at hc; dsimp [childU]; rw [← hc]; exact beq_self_eq_true _
        have htrue : dagChildInOpB ⟨p, c⟩ parentTid.toNat wantU childU = true := by
          unfold dagChildInOpB; rw [hnr]; simp [hopMatch, har2, ha0U]
        c0_hfast_nogrp_nobound
        simpa [wantU, childU, htrue] using hQ
      · have ha0U : (nr.a0 == childU) = false :=
          beq_eq_false_iff_ne.mpr fun he => hc (by rw [ha0Eq, he])
        refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
          (fun r m' => m' = m ∧ Q (r, ()) m)
          (fun _ r m' ⟨hm', hq⟩ => by subst hm'; c0_hfast_nogrp_nobound; exact hq)
          (fun JT hJT => by
            refine wp_nr_ld_a1 hmNode ?_
            c0_hsplit_nobound
            · have ha1U : (nr.a1 == childU) = true := by
                rw [ha1Eq] at hc; dsimp [childU]; rw [← hc]; exact beq_self_eq_true _
              have htrue : dagChildInOpB ⟨p, c⟩ parentTid.toNat wantU childU = true := by
                unfold dagChildInOpB; rw [hnr]; simp [hopMatch, har2, ha0U, ha1U]
              c0_hfast_nogrp_nobound
              exact hJT 1#64 m ⟨rfl, by simpa [wantU, childU, htrue] using hQ⟩
            · have ha1U : (nr.a1 == childU) = false :=
                beq_eq_false_iff_ne.mpr fun he => hc (by rw [ha1Eq, he])
              have hfalse : dagChildInOpB ⟨p, c⟩ parentTid.toNat wantU childU = false := by
                unfold dagChildInOpB; rw [hnr]; simp [hopMatch, har2, ha0U, ha1U]
              c0_hfast_nogrp_nobound
              exact hJT 0#64 m ⟨rfl, by simpa [wantU, childU, hfalse] using hQ⟩)
    · have harNe2 : nr.ar ≠ .inline2 := fun h2 => hc (har2Iff.mpr h2)
      refine wp_join_state (fun _ : Unit => ())
        (fun _ m' => m' = m ∧ dagChildInOpB ⟨p, c⟩ parentTid.toNat wantU childU = false)
        (fun _ _ m' ⟨hm', hfalse⟩ => by
          subst hm'; c0_hfast_nogrp_nobound; simpa [wantU, childU, hfalse] using hQ)
        (fun Jdone hJdone => ?_)
      c0_hsplit_nobound
      · have har3 : nr.ar = .pooled := har3Iff.mp hc
        have hpoolSliceLe : nr.a0.toNat + nr.a1.toNat ≤
            ((⟨p, c⟩ : DagView).poolForNode parentTid.toNat).size := (hpoolB har3).1
        refine wp_call_pool_base_ctx hPoolBase parentTid.toNat hctx hm rfl rfl rfl ?_
        let pool := (⟨p, c⟩ : DagView).poolForNode parentTid.toNat
        have hnotIn2 : (ArityCode.pooled == ArityCode.inline2) = false := rfl
        refine wp_loop_inv (ts := [i32])
          (fun (k, ()) mL => mL = m ∧ k.toNat ≤ nr.a1.toNat ∧
            ∀ j < k.toNat, pool[nr.a0.toNat + j]? ≠ some childU)
          (fun (k, ()) _ => nr.a1.toNat - k.toNat)
          (fun JL hJL => by
            c0_hfast_nogrp_nobound
            exact hJL (0#32, ()) m ⟨rfl, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩)
          (fun _ (k, ()) mL ⟨hmL, hkLe, hprev⟩ ih => ?_)
        subst hmL
        refine wp_nr_ld_a1 hmNode ?_
        c0_hsplit_nobound
        · have hkLt : k.toNat < nr.a1.toNat := by
            have h1 : k.toNat < raw.a1.toNat := by simpa [BitVec.ult] using hc
            rwa [ha1Eq] at h1
          refine wp_ld_nr_a0 hmNode rfl ?_
          c0_hfast_nogrp_nobound
          have haddIdx : (BitVec.setWidth 64 raw.a0 + BitVec.setWidth 64 k).toNat =
              nr.a0.toNat + k.toNat := by rw [cpc_bv64_sw_add_toNat, ha0Eq]; rfl
          have hidxLt : nr.a0.toNat + k.toNat < pool.size := by
            show nr.a0.toNat + k.toNat < ((⟨p, c⟩ : DagView).poolForNode parentTid.toNat).size
            omega
          refine wp_call_rd_pool_at hRd32 hctx hm rfl haddIdx hidxLt ?_
          c0_hsplit_nobound
          · have hgetSome : pool[nr.a0.toNat + k.toNat]? = some childU := by
              rw [Array.getElem?_eq_getElem hidxLt]
              exact congrArg some (UInt32.toBitVec_inj.mp hc)
            have htrue : dagChildInOpB ⟨p, c⟩ parentTid.toNat wantU childU = true := by
              unfold dagChildInOpB; rw [hnr]
              simp only [hopMatch, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, har3,
                hnotIn2, beq_self_eq_true]
              exact list_range_any_pool_true hkLt hgetSome
            c0_hfast_nogrp_nobound
            simpa [wantU, childU, htrue] using hQ
          · have hnotSome : pool[nr.a0.toNat + k.toNat]? ≠ some childU := by
              rw [Array.getElem?_eq_getElem hidxLt, ne_eq, Option.some.injEq]
              exact fun he => hc (by rw [he])
            have ha1Lt32 : nr.a1.toNat < 2 ^ 32 := nr.a1.toBitVec.isLt
            have hk1 : (k + (1 : Val i32)).toNat = k.toNat + 1 :=
              cpc_bv32_succ_val_toNat (by omega)
            c0_hfast_nogrp_nobound
            refine ih (k + (1 : Val i32), ()) mL (by dsimp only; rw [hk1]; omega)
              ⟨rfl, by rw [hk1]; omega, fun j hj => ?_⟩
            rw [hk1] at hj
            by_cases hjk : j = k.toNat
            · subst hjk; exact hnotSome
            · exact hprev j (by omega)
        · have hkGe : nr.a1.toNat ≤ k.toNat := by
            have h1 : raw.a1.toNat ≤ k.toNat := by simpa [BitVec.ult] using hc
            rwa [ha1Eq] at h1
          have hkEq : k.toNat = nr.a1.toNat := by omega
          have hfalse : dagChildInOpB ⟨p, c⟩ parentTid.toNat wantU childU = false := by
            unfold dagChildInOpB; rw [hnr]
            simp only [hopMatch, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, har3,
              hnotIn2, beq_self_eq_true]
            exact list_range_any_pool_false (hkEq ▸ hprev)
          c0_hfast_nogrp_nobound
          exact hJdone () mL ⟨rfl, hfalse⟩
      · have harNe3 : nr.ar ≠ .pooled := fun h3 => hc (har3Iff.mpr h3)
        have hfalse : dagChildInOpB ⟨p, c⟩ parentTid.toNat wantU childU = false := by
          unfold dagChildInOpB; rw [hnr]; simp [hopMatch, harNe2, harNe3]
        c0_hfast_nogrp_nobound
        exact hJdone () m ⟨rfl, hfalse⟩

public theorem cpc_bin_children_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcBinChildrenSpec xs m Q X →
      Func.wp Γ cpc_bin_children_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, tid, wantOp, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, htid, hwantLt, hm, hQ⟩
  rcases cpc_rawDagCtx_node_lookup hctx htid with ⟨htidBnd, htidD, nr, hnr⟩
  have hnb := nodeRec_bounds_of_rawDagCtx hctx htidD hnr
  dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, hpoolB, _, _, _⟩
  rcases raw_op_ar_iff hopEq harEq with ⟨_, hopWantIff, har2Iff, har3Iff⟩
  let raw := rawNodeRec in0 cert tid.toNat
  let wantU := UInt16.ofNat wantOp.toNat
  unfold Func.wp cpc_bin_children_body
  refine wp_call_node_addr_focus hAddr tid.toNat hctx.1 rfl rfl rfl htidBnd hm
    fun Rnode hmNode => ?_
  refine wp_nr_ld_opar hmNode ?_
  c0_hfast_nogrp_nobound
  refine wp_nr_ld_opar hmNode ?_
  c0_hsplit_nobound
  · have hneU : nr.op ≠ wantU := fun he => hc ((hopWantIff wantOp hwantLt).mpr he)
    have hnone : dagBinChildren? ⟨p, c⟩ tid.toNat wantU = none := by
      unfold dagBinChildren?; simp [hnr, hneU]
    c0_hfast_nogrp_nobound
    simpa [wantU, hnone] using hQ
  · have hopMatch : nr.op = wantU := (hopWantIff wantOp hwantLt).mp hc
    c0_hsplit_nobound
    · have har2 : nr.ar = .inline2 := har2Iff.mp hc
      refine wp_ld_nr_a0 hmNode rfl (wp_nr_ld_a1 hmNode ?_)
      have hbin : dagBinChildren? ⟨p, c⟩ tid.toNat wantU = some (nr.a0, nr.a1) := by
        unfold dagBinChildren?; rw [hnr]; simp [hopMatch, har2]
      c0_hfast_nogrp_nobound
      dsimp only [wantU] at hbin
      simpa [hbin, ha0Eq, ha1Eq] using hQ
    · have harNe2 : nr.ar ≠ .inline2 := fun h2 => hc (har2Iff.mpr h2)
      c0_hsplit_nobound
      · have har3 : nr.ar = .pooled := har3Iff.mp hc
        refine wp_nr_ld_a1 hmNode ?_
        c0_hsplit_nobound
        · have ha1Eq2 : nr.a1 = 2 := UInt32.toBitVec_inj.mp (by rw [← ha1Eq]; exact hc)
          have hpoolLe : nr.a0.toNat + 2 ≤ ((⟨p, c⟩ : DagView).poolForNode tid.toNat).size := by
            have := (hpoolB har3).1; rw [ha1Eq2] at this; exact this
          refine wp_call_pool_base_ctx hPoolBase tid.toNat hctx hm rfl rfl rfl ?_
          refine wp_ld_nr_a0 hmNode rfl ?_
          c0_hfast_nogrp_nobound
          let pool := (⟨p, c⟩ : DagView).poolForNode tid.toNat
          have hidx0N : (BitVec.setWidth 64 raw.a0).toNat = nr.a0.toNat := by
            rw [ha0Eq, bv32_setWidth64_toNat]; rfl
          have h0Lt : nr.a0.toNat < pool.size := by
            show nr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode tid.toNat).size; omega
          refine wp_call_rd_pool_at hRd32 hctx hm rfl hidx0N h0Lt ?_
          refine wp_ld_nr_a0 hmNode rfl ?_
          c0_hfast_nogrp_nobound
          have hidx1N : (BitVec.setWidth 64 raw.a0 + (1 : Val i64)).toNat = nr.a0.toNat + 1 := by
            rw [cpc_bv64_sw_add1_toNat, ha0Eq]; rfl
          have h1Lt : nr.a0.toNat + 1 < pool.size := by
            show nr.a0.toNat + 1 < ((⟨p, c⟩ : DagView).poolForNode tid.toNat).size; omega
          refine wp_call_rd_pool_at hRd32 hctx hm rfl hidx1N h1Lt ?_
          have hbin : dagBinChildren? ⟨p, c⟩ tid.toNat wantU =
              some (pool[nr.a0.toNat]'h0Lt, pool[nr.a0.toNat + 1]'h1Lt) := by
            unfold dagBinChildren?; rw [hnr]
            have h0? : ((⟨p, c⟩ : DagView).poolForNode tid.toNat)[nr.a0.toNat]? =
                some (pool[nr.a0.toNat]'h0Lt) := Array.getElem?_eq_getElem h0Lt
            have h1? : ((⟨p, c⟩ : DagView).poolForNode tid.toNat)[nr.a0.toNat + 1]? =
                some (pool[nr.a0.toNat + 1]'h1Lt) := Array.getElem?_eq_getElem h1Lt
            simp [hopMatch, har3, ha1Eq2, h0?, h1?]
          c0_hfast_nogrp_nobound
          dsimp only [wantU] at hbin
          simpa [hbin] using hQ
        · have ha1Ne2 : nr.a1 ≠ 2 := fun he => hc (by rw [ha1Eq, he]; rfl)
          have hnone : dagBinChildren? ⟨p, c⟩ tid.toNat wantU = none := by
            unfold dagBinChildren?; rw [hnr]; simp [hopMatch, har3, ha1Ne2]
          c0_hfast_nogrp_nobound
          simpa [wantU, hnone] using hQ
      · have harNe3 : nr.ar ≠ .pooled := fun h3 => hc (har3Iff.mpr h3)
        have hnone : dagBinChildren? ⟨p, c⟩ tid.toNat wantU = none := by
          unfold dagBinChildren?; rw [hnr]; simp [hopMatch, harNe2, harNe3]
        c0_hfast_nogrp_nobound
        simpa [wantU, hnone] using hQ

/-! ## 4. `cpc_check_tseitin_2lit_wp` -/

private theorem stepOp_of_opc_eq {opc : BitVec 32} {code : Nat} {op : StepOp}
    (heq : opc = BitVec.ofNat 32 code)
    (hdec : StepOp.ofUInt16? (UInt16.ofNat code) = some op)
    (hlt : code < 2 ^ 32) :
    StepOp.ofUInt16? (UInt16.ofNat opc.toNat) = some op := by
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact hdec

public theorem cpc_check_tseitin_2lit_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    (hChild : Γ.Has "cpc_child_in_op" cpcChildInOpSpec) :
    ∀ xs m Q X, cpcCheckTseitin2LitSpec xs m Q X →
      Func.wp Γ cpc_check_tseitin_2lit_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, opc, l0, l1, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, hl0, hl1, _, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_check_tseitin_2lit_body
  c0_hsplit_nobound
  · have hso := stepOp_of_opc_eq hc (op := .cnfAndPos) rfl (by decide)
    refine wp_call_unwrap_not_ctx hUnwrap hctx hm rfl rfl hl0 rfl fun a _ haOk => ?_
    frecipe split_ret0_l
    rcases haOk hc with ⟨aU, hu0, haNeU, rfl, haLt⟩
    have haNeId : (aU != noneId) = true := bne_iff_ne.mpr haNeU
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hChild
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
      hctx, haLt, by decide, hm, ?_⟩
    c0_hfast_nogrp_nobound
    refine cpc_bool_ret_sound hQ fun hch => ?_
    unfold dagTseitin2LitB; rw [hso, show (UInt32.ofBitVec l0).toNat = l0.toNat from rfl, hu0]
    dsimp only at hch ⊢
    exact Bool.and_eq_true_iff.mpr ⟨haNeId, hch⟩
  · c0_hsplit_nobound
    · have hso := stepOp_of_opc_eq hc (op := .cnfOrNeg) rfl (by decide)
      refine wp_call_unwrap_not_ctx hUnwrap hctx hm rfl rfl hl1 rfl fun pv _ hpOk => ?_
      frecipe split_ret0_l
      rcases hpOk hc with ⟨pvU, hu1, hpNeU, rfl, _⟩
      have hpNeId : (pvU != noneId) = true := bne_iff_ne.mpr hpNeU
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hChild
      refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
        hctx, hl0, by decide, hm, ?_⟩
      c0_hfast_nogrp_nobound
      refine cpc_bool_ret_sound hQ fun hch => ?_
      unfold dagTseitin2LitB; rw [hso, show (UInt32.ofBitVec l1).toNat = l1.toNat from rfl, hu1]
      dsimp only at hch ⊢
      exact Bool.and_eq_true_iff.mpr ⟨hpNeId, hch⟩
    · c0_hsplit_nobound
      · have hso := stepOp_of_opc_eq hc (op := .cnfImpliesNeg1) rfl (by decide)
        rcases cpc_rawDagCtx_node_lookup hctx hl0 with ⟨hl0Bnd, hl0D, nr, hnr⟩
        have hnb := nodeRec_bounds_of_rawDagCtx hctx hl0D hnr; dsimp only at hnb
        rcases hnb with ⟨_, _, _, _, ha0Eq, _, _, hopEq, harEq, _⟩
        rcases raw_op_ar_iff hopEq harEq with ⟨hopArIff, _, _⟩
        refine wp_call_node_addr_focus hAddr l0.toNat hctx.1 rfl rfl rfl hl0Bnd hm
          fun Rnode hmNode => ?_
        frecipe nr_opar_ret0 hmNode
        rcases (hopArIff NodeOp.implies.toUInt16 .inline2).mp hc with ⟨har2, hopI⟩
        refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
          (fun r m' => m' = m ∧ Q (r, ()) m)
          (fun _ r m' ⟨hm', hq⟩ => by subst m'; c0_hfast_nogrp_nobound; exact hq)
          (fun JT hJT => by
            refine wp_ld_nr_a0 hmNode rfl ?_
            c0_hsplit_nobound
            · have ha0U : (nr.a0 == UInt32.ofBitVec l1) = true := by
                rw [ha0Eq] at hc; rw [← hc]; exact beq_self_eq_true _
              c0_hfast_nogrp_nobound
              refine hJT 1#64 m ⟨rfl, hQ 1#64 (Or.inr rfl) fun _ => ?_⟩
              unfold dagTseitin2LitB
              rw [hso, show (UInt32.ofBitVec l0).toNat = l0.toNat from rfl]
              simp [hnr, har2, hopI, ha0U]
            · c0_hfast_nogrp_nobound; exact hJT 0#64 m ⟨rfl, herr0⟩)
      · c0_hsplit_nobound
        · have hso := stepOp_of_opc_eq hc (op := .cnfImpliesNeg2) rfl (by decide)
          rcases cpc_rawDagCtx_node_lookup hctx hl0 with ⟨hl0Bnd, hl0D, nr, hnr⟩
          have hnb := nodeRec_bounds_of_rawDagCtx hctx hl0D hnr; dsimp only at hnb
          rcases hnb with ⟨_, _, _, _, _, ha1Eq, _, hopEq, harEq, _⟩
          rcases raw_op_ar_iff hopEq harEq with ⟨hopArIff, _, _⟩
          refine wp_call_node_addr_focus hAddr l0.toNat hctx.1 rfl rfl rfl hl0Bnd hm
            fun Rnode hmNode => ?_
          frecipe nr_opar_ret0 hmNode
          rcases (hopArIff NodeOp.implies.toUInt16 .inline2).mp hc with ⟨har2, hopI⟩
          refine wp_nr_ld_a1 hmNode ?_
          refine wp_call_match_not_ctx hMatch hctx hm rfl rfl hl1 rfl ?_
          c0_hfast_nogrp_nobound
          refine cpc_bool_ret_sound hQ fun hmn => ?_
          dsimp only [Arg.val] at hmn; rw [ha1Eq] at hmn
          unfold dagTseitin2LitB
          rw [hso, show (UInt32.ofBitVec l0).toNat = l0.toNat from rfl,
            show (UInt32.ofBitVec l1).toNat = l1.toNat from rfl]
          simp [hnr, har2, hopI, hmn]
        · c0_hfast_nogrp_nobound; exact herr0

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
