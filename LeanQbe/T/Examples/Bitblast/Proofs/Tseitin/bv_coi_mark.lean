/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_coi_mark
public import LeanQbe.T.Examples.Bitblast.Src.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_coi_mark` (`Proofs.Tseitin.bv_coi_mark`)

Proves `bv_coi_mark_wp` (`Γ`-parametric `Func.wp` soundness for `bv_coi_mark`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Tseitin

attribute [local framecalc] bvHdrMem_eq_bytes

@[local framecalc ←] private theorem bytes_append_fc (a : BitVec 64) (xs ys : List UInt8)
    (hfit : FC.Later (xs.length + ys.length ≤ 2 ^ 64)) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) m) :
    bytes a (xs ++ ys) m :=
  FC.bytes_append_imp a xs ys hfit m h

private theorem bytes_set_slice_eq {bs : List UInt8} {i : Nat} (hi : i < bs.length)
    (v : UInt8) :
    bs.take i ++ [v] ++ bs.drop (i + 1) = bs.set i v := by
  rw [List.set_eq_take_append_cons_drop]
  simp [hi, List.append_assoc]

private theorem int_toBytes1_bv8 (v : BitVec 8) :
    Int.toBytes 1 v.toInt = [UInt8.ofBitVec v] := by
  rw [← Int.toBytes_emod, Int.take, BitVec.toInt_emod_two_pow]
  exact toBytes_u8 (UInt8.ofBitVec v)

/-- Store byte `v.setWidth 8` at `marks_ptr + idx.setWidth 64` when
`idx.toNat < hdr.aig_len.toNat`. -/
private theorem wp_setMarkByte {Q : Post []} {X : XPost} {Γ : Env}
    (h : Val i64) (hdr : BVHdrState) (aigUsed : List (BitVec 64))
    (ms : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (idx v : BitVec 32) (hms_l : ms.length = hdr.aig_len.toNat)
    (hidx_lt : idx.toNat < hdr.aig_len.toNat)
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆ bytes hdr.marks_ptr ms ⋆ R) m)
    {k : Expr Val Cont []}
    (hk : ∀ m', (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆
        bytes hdr.marks_ptr (ms.set idx.toNat (UInt8.ofBitVec (BitVec.setWidth 8 v))) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var idx, ())⟩ fun p0 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var hdr.marks_ptr, Arg.var p0.1, ())⟩ fun p1 =>
        Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm v, ())⟩ fun v8 =>
        Expr.store (t := i8) (Arg.var v8.1) (Arg.var p1.1) k) m := by
  have hi : idx.toNat < ms.length := hms_l ▸ hidx_lt
  have hlen : ms.length ≤ 2 ^ 64 := by omega
  have htb : Int.toBytes 1 (BitVec.setWidth 8 v).toInt =
      [UInt8.ofBitVec (BitVec.setWidth 8 v)] := int_toBytes1_bv8 _
  sym =>
    fsteps
    ftactic =>
      apply hk _
      simp only [htb, bytes_set_slice_eq hi] at *
      subst_vars
      framecalc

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
  refine wp_join0
    (fun m' => (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆
      bytes hdr.marks_ptr (markSet ms idx) ⋆ R) m')
    (fun _ m' hm' => hk m' hm') (fun J hJ => ?_)
  c0_hstraight
  refine wp_jnz_decide (idx.toNat < hdr.aig_len.toNat) rfl (fun hlt => ?_) (fun hge => ?_)
  · exact wp_setMarkByte h hdr aigUsed ms R m idx 1#32 hms_l hlt hm fun m' hm' =>
      hJ m' (by
        have hlt_ms : idx.toNat < ms.length := hms_l ▸ hlt
        simpa [markSet, hlt_ms] using hm')
  · exact hJ m (by
      have hge_ms : ¬ idx.toNat < ms.length := hms_l ▸ hge
      simpa [markSet, hge_ms] using hm)

private theorem list_set_replicate_drop_zero (xs : List UInt8) (k : Nat) (hk : k < xs.length) :
    ((List.replicate k (0 : UInt8) ++ xs.drop k).set k 0) =
      List.replicate (k + 1) (0 : UInt8) ++ xs.drop (k + 1) := by
  rw [List.set_append]
  have h1 : ¬ k < (List.replicate k (0 : UInt8)).length := by simp
  have h2 : k - (List.replicate k (0 : UInt8)).length = 0 := by simp
  simp only [h1, ↓reduceIte, h2, List.drop_eq_getElem_cons hk, List.set_cons_zero]
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem load_bytes_u32 {a : BitVec 64} {i : BitVec 32}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes a bs ⋆ R) m) (hi : i.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    loadVal m i8 (a + i.setWidth 64) = some (BitVec.ofNat 8 bs[i.toNat].toNat) := by
  have heq : i.setWidth 64 = BitVec.ofNat 64 i.toNat := BitVec.eq_of_toNat_eq <| by
    have := i.isLt; simp
  rw [heq]; exact load_bytes_at hi hlen hm

private theorem load_array64_u32_mul8_coi {a : BitVec 64} {i : BitVec 32}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 a xs ⋆ R) m) (hi : i.toNat < xs.length) :
    loadVal m i64 (a + i.setWidth 64 * 8#64) = some (xs[i.toNat]'hi) := by
  have heq : i.setWidth 64 * 8#64 = BitVec.ofNat 64 (8 * i.toNat) := BitVec.eq_of_toNat_eq <| by
    have := i.isLt
    simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : 8 * i.toNat < 2 ^ 64), Nat.mul_comm]
  rw [heq]; exact loadVal_array64 hi hm

private theorem cur_sub_one_eq (A k : Nat) (hlt : A + 1 + (k + 1) < 2 ^ 32) :
    BitVec.ofNat 32 (A + 1 + (k + 1)) - (1 : BitVec 32) = BitVec.ofNat 32 (A + 1 + k) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 32 (A + 1 + (k + 1))).toNat = A + 1 + (k + 1) :=
    Nat.mod_eq_of_lt hlt
  have hle : (1 : BitVec 32) ≤ BitVec.ofNat 32 (A + 1 + (k + 1)) :=
    BitVec.le_def.mpr (by rw [h1, show (1 : BitVec 32).toNat = 1 from rfl]; omega)
  rw [BitVec.toNat_sub_of_le hle, h1, show (1 : BitVec 32).toNat = 1 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- WP soundness proof for `bv_coi_mark` against `bvCoiMarkSpec`. -/
public theorem bv_coi_mark_wp (Γ : Env) :
    ∀ xs m Q X, bvCoiMarkSpec xs m Q X → Func.wp Γ bv_coi_mark_body xs m Q X := by
  rintro ⟨h, root, u⟩ m Q X ⟨hdr, g, aigUsed, ms0, R,
    hwf, hnum, hlen, hbd, haig_w, haig_l, hms0_l, hmptr_ne, _hmfit, hm, hpost⟩
  unfold Func.wp bv_coi_mark_body
  have haig_len_pos : hdr.aig_len ≠ 0#32 := by
    intro hz
    have h0 : hdr.aig_len.toNat = 0 := by rw [hz]; rfl
    omega
  sym =>
    fsteps_nogrp
    ftactic =>
        refine wp_while_state1 (α := Nat) (fun k => BitVec.ofNat 32 k)
          (fun k => hdr.aig_len.toNat - k)
          (fun k m' => k ≤ hdr.aig_len.toNat ∧
            (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆
              bytes hdr.marks_ptr (List.replicate k (0 : UInt8) ++ ms0.drop k) ⋆ R) m')
          (fun J hJ => hJ 0 m ⟨Nat.zero_le _, by simpa using hm⟩)
          (fun J k m1 ⟨hk_le, hm1⟩ ih => ?_)
        c0_hstraight
        have hk_mod : (BitVec.ofNat 32 k).toNat = k :=
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk_le hdr.aig_len.isLt)
        refine wp_jnz_decide (k < hdr.aig_len.toNat)
          (by
            change decide ((BitVec.ofNat 32 k).toNat < hdr.aig_len.toNat) = _
            rw [hk_mod])
          (fun hlt => ?_) (fun hge => ?_)
        · have hlt_ms : k < ms0.length := hms0_l ▸ hlt
          have hlen_rep :
              (List.replicate k (0 : UInt8) ++ ms0.drop k).length = hdr.aig_len.toNat := by
            simp [hms0_l]; omega
          dsimp only at *
          exact wp_setMarkByte h hdr aigUsed _ R m1 _ 0#32 hlen_rep (by simpa [hk_mod] using hlt)
            hm1 fun m2 hm2 => by
              c0_hstraight
              change J (BitVec.ofNat 32 k + 1#32, ()) m2
              rw [show BitVec.ofNat 32 k + 1#32 = BitVec.ofNat 32 (k + 1) from
                (BitVec.ofNat_add k 1).symm]
              exact ih (k + 1) m2 (by omega) ⟨by omega, by
                simpa [hk_mod, show UInt8.ofBitVec (BitVec.setWidth 8 0#32) = 0 from rfl,
                  list_set_replicate_drop_zero ms0 k hlt_ms] using hm2⟩
        · have hk_eq : k = hdr.aig_len.toNat := by omega
          subst hk_eq
          have hdrop : ms0.drop hdr.aig_len.toNat = [] := List.drop_of_length_le (by omega)
          simp only [hdrop, List.append_nil] at hm1
          c0_hstraight
          refine wp_markIfInBounds h hdr aigUsed (List.replicate hdr.aig_len.toNat 0) R m1
            (root >>> 1#32) (by simp) hm1 _ fun m2 hm2 => ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              have hbd_lt : hdr.aig_len.toNat < 2 ^ 31 := by
                have : bvDimacsBound ≤ 2 ^ 31 := by decide
                omega
              have ha_lt : g.A + 1 + g.nodes.size < 2 ^ 31 := hlen ▸ hbd_lt
              have haig_eq : hdr.aig_len = BitVec.ofNat 32 (g.A + 1 + g.nodes.size) :=
                BitVec.eq_of_toNat_eq
                  (by rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
              rw [haig_eq]
              refine wp_while_state1 (α := Nat) (fun rem => BitVec.ofNat 32 (g.A + 1 + rem))
                (fun rem => rem)
                (fun rem m' => rem ≤ g.nodes.size ∧ ∃ ms : List UInt8,
                  ms.length = hdr.aig_len.toNat ∧
                  coiMarkLoop g rem (marksToBool ms) = coiMark g { toBitVec := root } ∧
                  (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆
                    bytes hdr.marks_ptr ms ⋆ R) m')
                (fun J hJ => hJ g.nodes.size m2 ⟨Nat.le_refl _, _, by simp, by
                  change coiMarkLoop g g.nodes.size (marksToBool (markSet _ _)) = _
                  rw [marksToBool_markSet, marksToBool_replicate_false, hlen]; rfl, hm2⟩)
                (fun J rem m3 ⟨hrem_le, ms, hms_l, hcoi_eq, hm3⟩ ih => ?_)
              c0_hstraight
              cases rem with
              | zero =>
                have hcond0 : decide ((hdr.num_atoms + 1#32).toNat <
                    (BitVec.ofNat 32 (g.A + 1 + 0)).toNat) = false := by
                  have h1 : (BitVec.ofNat 32 (g.A + 1 + 0)).toNat = g.A + 1 :=
                    Nat.mod_eq_of_lt (by omega)
                  have h2 : (hdr.num_atoms + 1#32).toNat = g.A + 1 := by
                    rw [BitVec.toNat_add, hnum, show (1#32).toNat = 1 from rfl]
                    exact Nat.mod_eq_of_lt (by omega)
                  rw [h1, h2]; simp
                refine wp_jnz_false hcond0 ?_
                c0_hstraight
                refine hpost ms m3 hms_l ?_ hm3
                simpa [coiMarkLoop] using hcoi_eq
              | succ k =>
                have hk : k < g.nodes.size := by omega
                have hcond1 : decide ((hdr.num_atoms + 1#32).toNat <
                    (BitVec.ofNat 32 (g.A + 1 + (k + 1))).toNat) = true := by
                  have h1 : (BitVec.ofNat 32 (g.A + 1 + (k + 1))).toNat = g.A + 1 + (k + 1) :=
                    Nat.mod_eq_of_lt (by omega)
                  have h2 : (hdr.num_atoms + 1#32).toNat = g.A + 1 := by
                    rw [BitVec.toNat_add, hnum, show (1#32).toNat = 1 from rfl]
                    exact Nat.mod_eq_of_lt (by omega)
                  rw [h1, h2]; exact decide_eq_true (by omega)
                refine wp_jnz_true hcond1 ?_
                c0_hstraight
                have hcur_eq := cur_sub_one_eq g.A k (by omega)
                dsimp only at *
                rw [hcur_eq]
                refine wp_join0
                  (fun m' => ∃ ms' : List UInt8, ms'.length = hdr.aig_len.toNat ∧
                    coiMarkLoop g k (marksToBool ms') = coiMark g { toBitVec := root } ∧
                    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆
                      bytes hdr.marks_ptr ms' ⋆ R) m')
                  (fun _ m' ⟨ms', hms'_l, hcoi', hm'⟩ => by
                    c0_hstraight
                    exact ih k m' (by omega) ⟨by omega, ms', hms'_l, hcoi', hm'⟩)
                  (fun Jstep hJstep => ?_)
                have hk_idx : (BitVec.ofNat 32 (g.A + 1 + k)).toNat = g.A + 1 + k :=
                  Nat.mod_eq_of_lt (by omega)
                have hk_lt_ms : (BitVec.ofNat 32 (g.A + 1 + k)).toNat < ms.length := by
                  rw [hk_idx, hms_l, hlen]; omega
                have hms_len64 : ms.length ≤ 2 ^ 64 := by omega
                c0_hstraight
                refine FC.Head.head_wp_load rfl
                  (load_bytes_u32 (by framecalc using hm3) hk_lt_ms hms_len64) ?_
                c0_hstraight
                have hne_cond : decide (((BitVec.ofNat 8
                    ms[(BitVec.ofNat 32 (g.A + 1 + k)).toNat].toNat).setWidth 32) ≠
                    (BitVec.setWidth 8 0#32).setWidth 32) =
                    (ms[g.A + 1 + k]'(by rw [hms_l, hlen]; omega) != 0) := by
                  have hlt_b := (ms[g.A + 1 + k]'(by rw [hms_l, hlen]; omega)).toNat_lt
                  have hlt32 : (ms[g.A + 1 + k]'(by rw [hms_l, hlen]; omega)).toNat < 2 ^ 32 :=
                    Nat.lt_trans hlt_b (by decide)
                  have hb :
                      (BitVec.ofNat 8 ms[(BitVec.ofNat 32 (g.A + 1 + k)).toNat].toNat).setWidth
                          32 =
                        BitVec.ofNat 32 (ms[g.A + 1 + k]'(by rw [hms_l, hlen]; omega)).toNat := by
                    apply BitVec.eq_of_toNat_eq
                    simp [hk_idx, BitVec.toNat_ofNat]
                  have hz : (BitVec.setWidth 8 0#32).setWidth 32 = 0#32 := rfl
                  rw [hb, hz]
                  apply Bool.eq_iff_iff.mpr
                  simp only [decide_eq_true_eq, bne_iff_ne]
                  constructor
                  · intro hne hzu
                    apply hne; apply BitVec.eq_of_toNat_eq
                    have hzu0 : (ms[g.A + 1 + k]'(by rw [hms_l, hlen]; omega)).toNat = 0 := by
                      rw [hzu]; rfl
                    simp [BitVec.toNat_ofNat, hzu0]
                  · intro hne hzb
                    apply hne; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                    have hzb0 : (BitVec.ofNat 32
                        (ms[g.A + 1 + k]'(by rw [hms_l, hlen]; omega)).toNat).toNat = 0 := by
                      rw [hzb]; rfl
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32] at hzb0
                    simpa using hzb0
                refine wp_jnz_bool (ms[g.A + 1 + k]'(by rw [hms_l, hlen]; omega) != 0) hne_cond
                  (fun hmk_true => ?_) (fun hmk_false => ?_)
                · have hk_idx64 : (BitVec.setWidth 64 (BitVec.ofNat 32 (g.A + 1 + k))).toNat =
                      g.A + 1 + k := by
                    simp [hk_idx]
                  have haig_lt : (BitVec.ofNat 32 (g.A + 1 + k)).toNat < aigUsed.length := by
                    rw [hk_idx, haig_l, hlen]; omega
                  c0_hstraight
                  refine FC.Head.head_wp_load rfl
                    (load_array64_u32_mul8_coi (by framecalc using hm3) haig_lt) ?_
                  c0_hstraight
                  have hgate := haig_w.gate_eq k hk
                  have hgate' :
                      aigUsed[(BitVec.ofNat 32 (g.A + 1 + k)).toNat]'(by
                        rw [hk_idx, haig_l, hlen]; omega) =
                      packAigGate (g.nodes[k]'hk).1 (g.nodes[k]'hk).2 := by
                    simpa [hk_idx] using hgate
                  simp only [hgate', BitVec.ofNat_eq_ofNat, packAigGate_lo, packAigGate_hi]
                  refine wp_detectIteExpr (rs := []) Γ Q X hdr.aig_ptr hdr.num_atoms g aigUsed
                    (bvHdrMem h hdr ⋆ bytes hdr.marks_ptr ms ⋆ R) m3 k hk hnum hwf haig_w
                    (haig_l.trans hlen) (by framecalc) _ (fun c t f hd => ?_) (fun hd => ?_)
                  · refine wp_join0
                      (fun m' => ∃ ms' : List UInt8, ms'.length = hdr.aig_len.toNat ∧
                        coiMarkLoop g k (marksToBool ms') = coiMark g { toBitVec := root } ∧
                        (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆
                          bytes hdr.marks_ptr ms' ⋆ R) m')
                      (fun _ m' hm' => hJstep m' hm') (fun _ hJ2 => ?_)
                    c0_hstraight
                    refine wp_jnz_true ?_ ?_
                    · decide
                    c0_hstraight
                    simp only [← haig_eq]
                    refine wp_markIfInBounds h hdr aigUsed ms R m3 _ hms_l hm3 _
                      fun m4 hm4 => ?_
                    c0_hstraight
                    refine wp_markIfInBounds h hdr aigUsed _ R m4 _
                      (by simp [hms_l]) hm4 _ fun m5 hm5 => ?_
                    c0_hstraight
                    refine wp_markIfInBounds h hdr aigUsed _ R m5 _
                      (by simp [hms_l]) hm5 _ fun m6 hm6 => ?_
                    refine hJ2 m6 ⟨_, by simp [hms_l], ?_, hm6⟩
                    have hmk_g : (marksToBool ms).getD (g.A + 1 + k) false = true := by
                      rw [marksToBool_getD ms (by rw [hms_l, hlen]; omega)]; exact hmk_true
                    simp only [marksToBool_markSet, ushift1_toNat]
                    rw [← hcoi_eq, coiMarkLoop_succ hk, hmk_g]; simp [hd]
                  · refine wp_join0
                      (fun m' => ∃ ms' : List UInt8, ms'.length = hdr.aig_len.toNat ∧
                        coiMarkLoop g k (marksToBool ms') = coiMark g { toBitVec := root } ∧
                        (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆
                          bytes hdr.marks_ptr ms' ⋆ R) m')
                      (fun _ m' hm' => hJstep m' hm') (fun _ hJ2 => ?_)
                    c0_hstraight
                    refine wp_jnz_false ?_ ?_
                    · decide
                    c0_hstraight
                    simp only [← haig_eq]
                    refine wp_markIfInBounds h hdr aigUsed ms R m3 _ hms_l hm3 _
                      fun m4 hm4 => ?_
                    c0_hstraight
                    refine wp_markIfInBounds h hdr aigUsed _ R m4 _
                      (by simp [hms_l]) hm4 _ fun m5 hm5 => ?_
                    refine hJ2 m5 ⟨_, by simp [hms_l], ?_, hm5⟩
                    have hmk_g : (marksToBool ms).getD (g.A + 1 + k) false = true := by
                      rw [marksToBool_getD ms (by rw [hms_l, hlen]; omega)]; exact hmk_true
                    simp only [marksToBool_markSet, ushift1_toNat]
                    rw [← hcoi_eq, coiMarkLoop_succ hk, hmk_g]; simp [hd]
                · refine hJstep m3 ⟨ms, hms_l, ?_, hm3⟩
                  have hmk_g : (marksToBool ms).getD (g.A + 1 + k) false = false := by
                    rw [marksToBool_getD ms (by rw [hms_l, hlen]; omega)]; exact hmk_false
                  rw [← hcoi_eq, coiMarkLoop_succ hk, hmk_g]
                  simp

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
