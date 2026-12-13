/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_coi_mark
public import LeanQbe.T.Examples.Bitblast.Src.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes

/-!
# WP Soundness Proof for `bv_coi_mark` (`Proofs.Tseitin.bv_coi_mark`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Tseitin

open scoped LeanQbe.T.C0Grind

private theorem bytes_set_slice_eq {bs : List UInt8} {i : Nat} (hi : i < bs.length)
    (v : UInt8) :
    bs.take i ++ [v] ++ bs.drop (i + 1) = bs.set i v := by
  rw [List.set_eq_take_append_cons_drop]; simp [hi, List.append_assoc]

private def markSet (ms : List UInt8) (idx : BitVec 32) : List UInt8 :=
  if idx.toNat < ms.length then ms.set idx.toNat 1 else ms

@[simp] private theorem markSet_length (ms : List UInt8) (idx : BitVec 32) :
    (markSet ms idx).length = ms.length := by
  simp only [markSet]; split <;> simp

private theorem marksToBool_markSet (ms : List UInt8) (idx : BitVec 32) :
    marksToBool (markSet ms idx) = (marksToBool ms).setIfInBounds idx.toNat true :=
  marksToBool_set_one ms idx.toNat

private theorem ushift1_toNat (x : UInt32) : (x.toBitVec >>> (1 : Nat)).toNat = (x >>> 1).toNat :=
  rfl

/-- Conditionally set `marks[idx] = 1` if `idx < aig_len`. -/
private theorem wp_markIfInBounds {Q : Post []} {X : XPost} {Γ : Env}
    (h : Val i64) (hdr : BVHdrState) (aigUsed : List (BitVec 64))
    (ms : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (idx : BitVec 32) (hms_l : ms.length = hdr.aig_len.toNat)
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆ bytes hdr.marks_ptr ms ⋆ R) m)
    (cont : Tup Val [] → Expr Val Cont [])
    (hk : ∀ m', (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆
        bytes hdr.marks_ptr (markSet ms idx) ⋆ R) m' →
      wp Γ Q X (cont ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[]]) (fun _ => Blocks.cons cont Blocks.nil) fun Js =>
        Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
          (Arg.var idx, Arg.var hdr.aig_len, ())⟩ fun p =>
        Expr.jnz (Arg.var p.1)
          (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var idx, ())⟩ fun p0 =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var hdr.marks_ptr, Arg.var p0.1, ())⟩ fun p1 =>
            Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 1#32, ())⟩ fun v8 =>
            Expr.store (t := i8) (Arg.var v8.1) (Arg.var p1.1) (Expr.jump Js.1 ()))
          (Expr.jump Js.1 ())) m := by
  have hlen : ms.length ≤ 2 ^ 64 := by c0_grind
  have htb1 : Int.toBytes 1 (1#8 : BitVec 8).toInt = [1] := rfl
  refine wp_join0
    (fun m' => (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆
      bytes hdr.marks_ptr (markSet ms idx) ⋆ R) m')
    (fun _ m' hm' => by rw [Blocks.get_here]; exact hk m' hm') fun _ _ => ?_
  sym =>
    fsteps
    · ftactic =>
        have hlt : idx.toNat < ms.length := by rw [hms_l]; c0_grind
        subst_vars
        simp only [markSet, hlt, ↓reduceIte]
        try rw [htb1] at *
        try rw [bytes_set_slice_eq hlt] at *
        framecalc
    · ftactic =>
        have hge : ¬ idx.toNat < ms.length := by rw [hms_l]; c0_grind
        simpa [markSet, hge] using hm

private theorem list_set_replicate_drop_zero (xs : List UInt8) (k : Nat) (hk : k < xs.length) :
    ((List.replicate k (0 : UInt8) ++ xs.drop k).set k 0) =
      List.replicate (k + 1) (0 : UInt8) ++ xs.drop (k + 1) := by
  rw [List.set_append]
  have h1 : ¬ k < (List.replicate k (0 : UInt8)).length := by simp
  have h2 : k - (List.replicate k (0 : UInt8)).length = 0 := by simp
  simp only [h1, ↓reduceIte, h2, List.drop_eq_getElem_cons hk, List.set_cons_zero]
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem cur_sub_one_eq (A k : Nat) (hlt : A + 1 + (k + 1) < 2 ^ 32) :
    BitVec.ofNat 32 (A + 1 + (k + 1)) - (1 : BitVec 32) = BitVec.ofNat 32 (A + 1 + k) := by
  apply BitVec.eq_of_toNat_eq; wnf_omega

private theorem bv8_zext32_ne_zero {b : UInt8}
    (h : BitVec.setWidth 32 (BitVec.ofNat 8 b.toNat) ≠ 0#32) : b.toNat ≠ 0 := by
  intro hz; apply h; rw [hz]; rfl

private theorem bv8_zext32_eq_zero {b : UInt8}
    (h : BitVec.setWidth 32 (BitVec.ofNat 8 b.toNat) = 0#32) : b.toNat = 0 := by
  have h1 := congrArg BitVec.toNat h
  have hb := b.toNat_lt
  have hb32 : b.toNat < 2 ^ 32 := Nat.lt_trans hb (by decide : 2 ^ 8 < 2 ^ 32)
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hb32] at h1
  exact h1

/-- WP soundness proof for `bv_coi_mark` against `bvCoiMarkSpec`. -/
public theorem bv_coi_mark_wp (Γ : Env) :
    ∀ xs m Q X, bvCoiMarkSpec xs m Q X → Func.wp Γ bv_coi_mark_body xs m Q X := by
  rintro ⟨h, root, _⟩ m Q X ⟨hdr, g, aigUsed, ms0, R,
    hwf, hnum, hlen, hbd, haig_w, haig_l, hms0_l, hmptr_ne, _hmfit, hm, hpost⟩
  have haig_len_pos : hdr.aig_len ≠ 0#32 := by
    intro hz; have : hdr.aig_len.toNat = 0 := by rw [hz]; rfl
    c0_grind
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (α := Nat) (fun k => BitVec.ofNat 32 k)
        (fun k => hdr.aig_len.toNat - k)
        (fun k m' => k ≤ hdr.aig_len.toNat ∧
          (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆
            bytes hdr.marks_ptr (List.replicate k (0 : UInt8) ++ ms0.drop k) ⋆ R) m')
        (fun _ hJ => hJ 0 m ⟨Nat.zero_le _, by simpa using hm⟩)
        fun _ k m1 ⟨hk_le, hm1⟩ ih => ?_
      have hk_mod : (BitVec.ofNat 32 k).toNat = k :=
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk_le hdr.aig_len.isLt)
      sym =>
        fsteps_nogrp
        · ftactic =>
            rw [hk_mod, show (1 : BitVec 32).toNat = 1 from rfl]; c0_grind
        · ftactic =>
            have hlt : k < hdr.aig_len.toNat := by c0_grind
            have hlt_ms : k < ms0.length := hms0_l ▸ hlt
            have hlt_rep : k < (List.replicate k (0 : UInt8) ++ ms0.drop k).length := by
              simp [hms0_l]; c0_grind
            have htb0 : Int.toBytes 1 (0#8 : BitVec 8).toInt = [0] := rfl
            have h1_32 : (1 : BitVec 32).toNat = 1 := rfl
            subst_vars
            try rw [hk_mod] at *
            try rw [h1_32] at *
            try rw [htb0] at *
            try rw [bytes_set_slice_eq hlt_rep] at *
            try rw [list_set_replicate_drop_zero ms0 k hlt_ms] at *
            exact ⟨by c0_grind, by framecalc⟩
        · ftactic =>
            have hk_eq : k = hdr.aig_len.toNat := by c0_grind
            subst hk_eq
            have hdrop : ms0.drop hdr.aig_len.toNat = [] := List.drop_of_length_le (by c0_grind)
            simp only [hdrop, List.append_nil] at hm1
            refine wp_markIfInBounds h hdr aigUsed (List.replicate hdr.aig_len.toNat 0) R m1
              _ (by simp) hm1 _ fun m2 hm2 => ?_
            sym =>
              fsteps_nogrp
              ftactic =>
                have hbd_lt : hdr.aig_len.toNat < 2 ^ 31 := by
                  have : bvDimacsBound ≤ 2 ^ 31 := by decide
                  c0_grind
                have ha_lt : g.A + 1 + g.nodes.size < 2 ^ 31 := hlen ▸ hbd_lt
                have haig_eq : hdr.aig_len = BitVec.ofNat 32 (g.A + 1 + g.nodes.size) :=
                  BitVec.eq_of_toNat_eq
                    (by rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by c0_grind)])
                have hna1 : (hdr.num_atoms + (1 : BitVec 32)).toNat = g.A + 1 := by
                  rw [BitVec.toNat_add, hnum, show (1 : BitVec 32).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by c0_grind)]
                rw [haig_eq]
                refine wp_while_state1 (α := Nat) (fun rem => BitVec.ofNat 32 (g.A + 1 + rem))
                  (fun rem => rem)
                  (fun rem m' => rem ≤ g.nodes.size ∧ ∃ ms : List UInt8,
                    ms.length = hdr.aig_len.toNat ∧
                    coiMarkLoop g rem (marksToBool ms) = coiMark g { toBitVec := root } ∧
                    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆
                      bytes hdr.marks_ptr ms ⋆ R) m')
                  (fun _ hJ => hJ g.nodes.size m2 ⟨Nat.le_refl _, _, by simp, by
                    change coiMarkLoop g g.nodes.size (marksToBool (markSet _ _)) = _
                    rw [marksToBool_markSet, marksToBool_replicate_false, hlen]; rfl, hm2⟩)
                  fun _ rem m3 ⟨hrem_le, ms, hms_l, hcoi_eq, hm3⟩ ih => ?_
                cases rem with
                | zero =>
                  have hg0 : (BitVec.ofNat 32 (g.A + 1 + 0)).toNat = g.A + 1 :=
                    Nat.mod_eq_of_lt (by c0_grind)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hpost ms m3 hms_l (by unfold coiMarkLoop at hcoi_eq; exact hcoi_eq) hm3
                | succ k =>
                  have hk : k < g.nodes.size := by c0_grind
                  have hg1 : (BitVec.ofNat 32 (g.A + 1 + (k + 1))).toNat = g.A + 1 + (k + 1) :=
                    Nat.mod_eq_of_lt (by c0_grind)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rw [cur_sub_one_eq g.A k (by c0_grind)]
                      refine wp_join0
                        (fun m' => ∃ ms' : List UInt8, ms'.length = hdr.aig_len.toNat ∧
                          coiMarkLoop g k (marksToBool ms') = coiMark g { toBitVec := root } ∧
                          (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆
                            bytes hdr.marks_ptr ms' ⋆ R) m')
                        (fun _ m' ⟨ms', hms'_l, hcoi', hm'⟩ => by
                          rw [Blocks.get_here]
                          exact ih k m' (by c0_grind) ⟨by c0_grind, ms', hms'_l, hcoi', hm'⟩)
                        fun _ hJstep => ?_
                      have hk_idx : (BitVec.ofNat 32 (g.A + 1 + k)).toNat = g.A + 1 + k :=
                        Nat.mod_eq_of_lt (by c0_grind)
                      have hk_idx64 :
                          (BitVec.setWidth 64 (BitVec.ofNat 32 (g.A + 1 + k))).toNat =
                            g.A + 1 + k := by rw [bv32_setWidth64_toNat, hk_idx]
                      have hidx_ms : g.A + 1 + k < ms.length := by rw [hms_l, hlen]; c0_grind
                      have hk_lt_ms64 :
                          (BitVec.setWidth 64 (BitVec.ofNat 32 (g.A + 1 + k))).toNat <
                            ms.length := by rw [hk_idx64]; exact hidx_ms
                      have hms_len64 : ms.length ≤ 2 ^ 64 := by c0_grind
                      have haig_lt : (BitVec.ofNat 32 (g.A + 1 + k)).toNat < aigUsed.length := by
                        rw [hk_idx, haig_l, hlen]; c0_grind
                      have haig_lt64 :
                          (BitVec.setWidth 64 (BitVec.ofNat 32 (g.A + 1 + k))).toNat <
                            aigUsed.length := by rw [bv32_setWidth64_toNat]; exact haig_lt
                      have haig_c : g.A + 1 + k < aigUsed.length := hk_idx ▸ haig_lt
                      have hms_c : g.A + 1 + k + 1 ≤ ms.length := by omega
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hmk_g : (marksToBool ms).getD (g.A + 1 + k) false = true := by
                              try dsimp +zetaDelta only at hc
                              try rw [hk_idx64] at hc
                              try rw [hk_idx] at hc
                              rw [bv8_ofInt_ofBytes_take1_drop hidx_ms] at hc
                              exact marksToBool_true_of_ne ms hidx_ms (bv8_zext32_ne_zero hc)
                            have hgate' : aigUsed[g.A + 1 + k]'(by rw [haig_l, hlen]; c0_grind) =
                                packAigGate (g.nodes[k]'hk).1 (g.nodes[k]'hk).2 :=
                              haig_w.gate_eq k hk
                            simp only [hgate', BitVec.ofNat_eq_ofNat, packAigGate_lo,
                              packAigGate_hi]
                            refine wp_detectIteExpr (rs := []) Γ Q X hdr.aig_ptr hdr.num_atoms g
                              aigUsed (bvHdrMem h hdr ⋆ bytes hdr.marks_ptr ms ⋆ R) m3 k hk hnum
                              hwf haig_w (haig_l.trans hlen) (by framecalc) _
                              (fun c t f hd => ?_) fun hd => ?_
                            · refine wp_join0
                                (fun m' => ∃ ms' : List UInt8, ms'.length = hdr.aig_len.toNat ∧
                                  coiMarkLoop g k (marksToBool ms') =
                                    coiMark g { toBitVec := root } ∧
                                  (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆
                                    bytes hdr.marks_ptr ms' ⋆ R) m')
                                (fun _ m' hm' => by rw [Blocks.get_here]; exact hJstep m' hm')
                                fun _ hJ2 => ?_
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  simp only [← haig_eq]
                                  refine wp_markIfInBounds h hdr aigUsed ms R m3 _ hms_l hm3 _
                                    fun m4 hm4 => ?_
                                  refine wp_markIfInBounds h hdr aigUsed _ R m4 _
                                    (by simp [hms_l]) hm4 _ fun m5 hm5 => ?_
                                  refine wp_markIfInBounds h hdr aigUsed _ R m5 _
                                    (by simp [hms_l]) hm5 _ fun m6 hm6 => ?_
                                  try dsimp only [wp, vals]
                                  refine hJ2 m6 ⟨_, by simp [hms_l], ?_, hm6⟩
                                  have hmk_g' : (marksToBool ms).getD (g.A + 1 + k) false = true :=
                                    hmk_g
                                  simp only [marksToBool_markSet, ushift1_toNat]
                                  rw [← hcoi_eq, coiMarkLoop_succ hk, hmk_g']; simp [hd]
                            · refine wp_join0
                                (fun m' => ∃ ms' : List UInt8, ms'.length = hdr.aig_len.toNat ∧
                                  coiMarkLoop g k (marksToBool ms') =
                                    coiMark g { toBitVec := root } ∧
                                  (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆
                                    bytes hdr.marks_ptr ms' ⋆ R) m')
                                (fun _ m' hm' => by rw [Blocks.get_here]; exact hJstep m' hm')
                                fun _ hJ2 => ?_
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  simp only [← haig_eq]
                                  refine wp_markIfInBounds h hdr aigUsed ms R m3 _ hms_l hm3 _
                                    fun m4 hm4 => ?_
                                  refine wp_markIfInBounds h hdr aigUsed _ R m4 _
                                    (by simp [hms_l]) hm4 _ fun m5 hm5 => ?_
                                  try dsimp only [wp, vals]
                                  refine hJ2 m5 ⟨_, by simp [hms_l], ?_, hm5⟩
                                  have hmk_g' : (marksToBool ms).getD (g.A + 1 + k) false = true :=
                                    hmk_g
                                  simp only [marksToBool_markSet, ushift1_toNat]
                                  rw [← hcoi_eq, coiMarkLoop_succ hk, hmk_g']; simp [hd]
                        · ftactic =>
                            have hmk_g : (marksToBool ms).getD (g.A + 1 + k) false = false := by
                              try dsimp +zetaDelta only at hc
                              try rw [hk_idx64] at hc
                              try rw [hk_idx] at hc
                              rw [bv8_ofInt_ofBytes_take1_drop hidx_ms] at hc
                              exact marksToBool_false_of_eq ms hidx_ms (bv8_zext32_eq_zero hc)
                            refine ⟨ms, hms_l, ?_, hm3⟩
                            rw [← hcoi_eq, coiMarkLoop_succ hk]; erw [hmk_g]; simp

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
