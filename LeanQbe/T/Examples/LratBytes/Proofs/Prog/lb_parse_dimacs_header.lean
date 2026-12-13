/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_parse_dimacs_header
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.DimacsScan
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WsAccessors

/-!
# WP Soundness Proof for `lb_parse_dimacs_header` (`LratBytes.Proofs.Prog.lb_parse_dimacs_header`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes.Proofs.Prog

open Std Std.ExtHashMap Std.Sat
open LeanQbe.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.LratBytes

/-- Canonical WP proof for `lb_parse_dimacs_header` against `lbParseDimacsHeaderSpec`. -/
public theorem lb_parse_dimacs_header_wp (Γ : Env) :
    ∀ args m Q X, lbParseDimacsHeaderSpec args m Q X →
      Func.wp Γ lbParseDimacsHeader args m Q X := by
  rintro _ m Q X ⟨cnf_ptr, hdr, cnfBytes, R, rfl, hcnf, _, hm, hpost⟩
  unfold lbParseDimacsHeader Func.wp
  have hm_cnf : (Eq (cnfBytes.At cnf_ptr) ⋆ (region hdr 80 ⋆ R)) m := by
    framecalc [-FC.region_open]
  refine wp_join0 (fun m' => m' = m ∧ parseHeader cnfBytes = none)
    (fun _ m' ⟨hm', hnone⟩ => by
      subst m'; dsimp only [Blocks.get_here]; rw [wp_ret]
      apply hpost; rw [hnone]; exact ⟨rfl, hm⟩) ?_
  intro Jfail hJfail
  have hfail_of : parseHeader cnfBytes = none → Jfail () m := fun h => hJfail m ⟨rfl, h⟩
  conv => arg 4; arg 1; rw [show cnf_ptr = cnf_ptr + BitVec.ofNat 64 0 by simp]
  refine skipWsCommentsQbe_spec (i0 := 0) hcnf (Nat.zero_le _) hm_cnf fun i1 _ hi1 hsw1 => ?_
  simp only [List.drop_zero] at hsw1
  refine wp_expectByte 112 112 rfl hcnf hi1 hm_cnf
    (fun hnil => hfail_of (Dimacs.parseHeader_of_skip_nil (hsw1.symm.trans hnil)))
    (fun _ _ hd hne => hfail_of (Dimacs.parseHeader_of_skip_ne_p (hsw1.symm.trans hd) hne))
    fun hi1' hd1 => ?_
  have hph1 := Dimacs.parseHeader_of_skip_p (hsw1.symm.trans hd1)
  apply wp_let_binary; dsimp only [OpCode.wp, Arg.val, lift2]; rw [ptr_step_1]
  refine skipWs1Qbe_spec hcnf hi1' hm_cnf (fun hn => hfail_of (by rw [hph1, hn]; rfl))
    fun i2 bs2 hbs2 _ hi2 hd2 => ?_
  refine wp_expectByte 99 99 rfl hcnf hi2 hm_cnf
    (fun hn => hfail_of (by rw [hph1, hbs2, ← hd2, hn]; rfl))
    (fun _ _ hd hne => hfail_of (by
      rw [hph1, hbs2, ← hd2, hd]; exact Dimacs.bind_cnf_none (Or.inr (Or.inl ⟨_, _, rfl, hne⟩))))
    fun hi2_1 hd2_0 => ?_
  apply wp_let_binary; dsimp only [OpCode.wp, Arg.val, lift2]; rw [ptr_step_1]
  refine wp_expectByte 110 110 rfl hcnf hi2_1 hm_cnf
    (fun hn => hfail_of (by
      rw [hph1, hbs2, ← hd2, hd2_0, hn]; exact Dimacs.bind_cnf_none (Or.inl (by decide))))
    (fun _ _ hd hne => hfail_of (by
      rw [hph1, hbs2, ← hd2, hd2_0, hd]
      exact Dimacs.bind_cnf_none (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, hne⟩)))))
    fun hi2_2 hd2_1 => ?_
  apply wp_let_binary; dsimp only [OpCode.wp, Arg.val, lift2]
  rw [show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ptr_add_ofNat]
  refine wp_expectByte 102 102 rfl hcnf hi2_2 hm_cnf
    (fun hn => hfail_of (by
      rw [hph1, hbs2, ← hd2, hd2_0, hd2_1, hn]; exact Dimacs.bind_cnf_none (Or.inl (by decide))))
    (fun _ _ hd hne => hfail_of (by
      rw [hph1, hbs2, ← hd2, hd2_0, hd2_1, hd]
      exact Dimacs.bind_cnf_none (Or.inr (Or.inr (Or.inr ⟨_, _, rfl, hne⟩)))))
    fun hi2_3 hd2_2 => ?_
  have hph2 : parseHeader cnfBytes = Dimacs.parseHeaderAfterCnf (cnfBytes.drop (i2 + 3)) := by
    rw [hph1, hbs2, ← hd2, hd2_0, hd2_1, hd2_2]; rfl
  apply wp_let_binary; dsimp only [OpCode.wp, Arg.val, lift2]
  rw [show (3 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ptr_add_ofNat]
  refine skipWs1Qbe_spec hcnf hi2_3 hm_cnf
    (fun hn => hfail_of (hph2.trans (Dimacs.parseHeaderAfterCnf_ws1_none hn)))
    fun i3 bs4 hbs4 _ hi3 hd3 => ?_
  subst hd3; refine readDimacsNat_spec hcnf hi3 hm_cnf
    (fun hn => hfail_of (hph2.trans (Dimacs.parseHeaderAfterCnf_nat1_none hbs4 hn)))
    fun mv i4 bs5 hbs5 hmv _ hi4 hd4 => ?_
  subst hd4; refine skipWs1Qbe_spec hcnf hi4 hm_cnf
    (fun hn => hfail_of (hph2.trans (Dimacs.parseHeaderAfterCnf_ws2_none hbs4 hbs5 hn)))
    fun i5 bs6 hbs6 _ hi5 hd5 => ?_
  subst hd5; refine readDimacsNat_spec hcnf hi5 hm_cnf
    (fun hn => hfail_of (hph2.trans (Dimacs.parseHeaderAfterCnf_nat2_none hbs4 hbs5 hbs6 hn)))
    fun nc i6 bs7 hbs7 hnc _ hi6 hd6 => ?_
  have hph_ok : parseHeader cnfBytes = some (mv, nc, bs7) :=
    hph2.trans (Dimacs.parseHeaderAfterCnf_some hbs4 hbs5 hbs6 hbs7)
  have hm80 : (region hdr WsState.sizeof ⋆ (Eq (cnfBytes.At cnf_ptr) ⋆ R)) m := by
    change (region hdr 80 ⋆ (Eq (cnfBytes.At cnf_ptr) ⋆ R)) m; fperm hm
  obtain ⟨ws, hm_ws⟩ := WsState.of_region_frame hm80; clear hm hm_cnf hm80
  sym =>
    fsteps
    ftactic =>
      rw [hph_ok]
      have hi6_eq : cnfBytes.length - bs7.length = i6 := by
        rw [← hd6, List.length_drop, Nat.sub_sub_self hi6]
      refine ⟨rfl, hmv, hnc, by rw [hi6_eq, hd6],
        by rw [← hd6, List.length_drop]; exact Nat.sub_le _ _,
        ws.cap, ws.vb, ws.tb, ws.tlim, ws.cb, ws.plim, ws.pcur, ?_⟩
      let ws' : WsState :=
        ((ws.set_mv (BitVec.ofNat 64 mv)).set_nc (BitVec.ofNat 64 nc)).set_cur
          (cnf_ptr + BitVec.ofNat 64 i6)
      rw [hi6_eq, show [BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, ws.cap, ws.vb, ws.tb,
        ws.tlim, ws.cb, ws.plim, ws.pcur, cnf_ptr + BitVec.ofNat 64 i6] = ws'.toWords from rfl,
        word8Array_wsState_eq_At]
      framecalc

end LeanQbe.T.Examples.LratBytes.Proofs.Prog
