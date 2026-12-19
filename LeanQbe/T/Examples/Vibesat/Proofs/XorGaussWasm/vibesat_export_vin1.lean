/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.ExportVin1Loops
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# WP Soundness Proof for `vibesat_export_vin1`
(`Vibesat.Proofs.XorGaussWasm.vibesat_export_vin1`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

private theorem lt64_of_lt32_add {a k : Nat} (ha : a < 2 ^ 32) (hk : k < 2 ^ 32) :
    a + k < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add ha hk) (by decide)

private theorem lt64_of_le_add {a b k : Nat} (ha : a ≤ b) (hb : b < 2 ^ 32) (hk : k < 2 ^ 32) :
    a + k < 2 ^ 64 :=
  lt64_of_lt32_add (Nat.lt_of_le_of_lt ha hb) hk

private theorem two_mul_lt64 {n : Nat} (h : n ≤ 2000000) : 2 * n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 h) (by decide)

private theorem bv64_add_16416_nat {x : BitVec 64} (h : 16416 + x.toNat < 2 ^ 64) :
    (16384#64 + 32#64 + x).toNat = 16416 + x.toNat := by
  have hc : (16384#64 + 32#64 : BitVec 64).toNat = 16416 := rfl
  rw [bv64_add_toNat (by rw [hc]; exact h), hc]

private theorem loop1_mem_lt {x memBytes memCap : BitVec 64} {w : List UInt8} {lim : Nat}
    (hx : x.toNat < lim) (hlim : 16416 + lim ≤ memBytes.toNat)
    (hLe : memBytes.toNat ≤ memCap.toNat) (hLt32 : memBytes.toNat < 2 ^ 32)
    (hw : w.length = memCap.toNat) : (16384#64 + 32#64 + x).toNat < w.length := by
  have hmb : 16416 + x.toNat < memBytes.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx 16416) hlim
  rw [bv64_add_16416_nat (Nat.lt_trans hmb (Nat.lt_trans hLt32 (by decide))), hw]
  exact Nat.lt_of_lt_of_le hmb hLe

private theorem loop_inc_dec {x : BitVec 64} {n : Nat} (hlt : x.toNat < n) (hn : n < 2 ^ 64) :
    n - (x + 1#64).toNat < n - x.toNat ∧ (x + 1#64).toNat ≤ n := by
  rw [Ext.bv64_add1_toNat (Nat.lt_of_le_of_lt hlt hn)]
  exact ⟨Nat.sub_lt_sub_left hlt (Nat.lt_succ_self _), hlt⟩

private theorem bv64_mask31_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 (x &&& 0x7fffffff#32)).toNat = x.toNat % 2 ^ 31 := by
  rw [bv_sw64_nat, BitVec.toNat_and, show (0x7fffffff#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem watch_vec_pair {l0 : BitVec 64} {cv mv len : Nat}
    (hl0 : l0.toNat < 2 * cv) (hcv : cv ≤ 2000000) (hcm : cv ≤ mv) (hlen : len = 4 * mv) :
    2 * l0.toNat < len ∧ 2 * l0.toNat + 1 < len ∧
      (l0 * 2).toNat = 2 * l0.toNat ∧ (l0 * 2 + 1).toNat = 2 * l0.toNat + 1 := by
  have h1 : 2 * (l0.toNat + 1) ≤ 2 * (2 * mv) :=
    Nat.mul_le_mul_left 2 (Nat.lt_of_lt_of_le hl0 (Nat.mul_le_mul_left 2 hcm))
  rw [Nat.mul_add, ← Nat.mul_assoc] at h1
  have h2l1 : 2 * l0.toNat + 1 < len := hlen ▸ Nat.lt_of_succ_le h1
  have hfit : 2 * l0.toNat + 1 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hl0 (by decide)) 1)
      (Nat.le_trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hcv)) 1) (by decide))
  have h2 : (l0 * 2).toNat = 2 * l0.toNat := bv64_mul2_nat l0 (Nat.lt_of_succ_lt hfit)
  exact ⟨Nat.lt_trans (Nat.lt_succ_self _) h2l1, h2l1, h2,
    h2 ▸ Ext.bv64_add1_toNat (h2.symm ▸ hfit)⟩

private theorem vin1_v12_props {cv : BitVec 64} (hcv : cv.toNat ≤ 2000000) :
    let v11 : BitVec 64 := cv * 2 + 3 &&& ~~~3
    let v12 : BitVec 64 := 16384#64 + 32#64 + v11
    2 * cv.toNat ≤ v11.toNat ∧ v11.toNat = (cv.toNat * 2 + 3 &&& 18446744073709551612) ∧
      v12.toNat = 16416 + v11.toNat ∧ 16416 ≤ v12.toNat := by
  have h6 : 2 * cv.toNat + 6 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hcv) 6) (by decide)
  have hb := vin1_align4_bounds cv.toNat h6; rw [BitVec.ofNat_toNat] at hb
  have hhi : (cv * 2 + 3 &&& ~~~3).toNat ≤ 4000003 :=
    Nat.le_trans hb.2 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hcv) 3)
  have h11 : (cv * 2 + 3 &&& ~~~3).toNat = (cv.toNat * 2 + 3 &&& 18446744073709551612) := by
    rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_mul,
      show (2 : BitVec 64).toNat = 2 from rfl, show (3 : BitVec 64).toNat = 3 from rfl,
      show (~~~3 : BitVec 64).toNat = 18446744073709551612 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 2 hcv) (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.add_le_add_right (Nat.mul_le_mul_right 2 hcv) 3) (by decide))]
  have h12 : (16384#64 + 32#64 + (cv * 2 + 3 &&& ~~~3)).toNat =
      16416 + (cv * 2 + 3 &&& ~~~3).toNat :=
    bv64_add_16416_nat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hhi 16416) (by decide))
  exact ⟨hb.1, h11, h12, h12 ▸ Nat.le_add_right 16416 _⟩

private theorem bv64_need_toNat {sz : BitVec 32} (hsz : sz.toNat ≤ 16) :
    ((2 + BitVec.setWidth 64 sz) * 4).toNat = (2 + sz.toNat) * 4 := by
  have h2 : (2 + BitVec.setWidth 64 sz).toNat = 2 + sz.toNat := by
    rw [bv64_add_toNat, bv_sw64_nat]; rfl
    rw [bv_sw64_nat]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hsz 2) (by decide)
  rw [bv64_mul4_nat _
    (h2.symm ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_left hsz 2) (by decide)), h2]

private theorem pos_wr2_caps {pos v19 memBytes memCap : BitVec 64}
    (h8 : pos.toNat + 8 ≤ v19.toNat) (hv19 : v19.toNat ≤ memBytes.toNat)
    (hLe : memBytes.toNat ≤ memCap.toNat) (hLt32 : memBytes.toNat < 2 ^ 32) :
    pos.toNat + 4 ≤ memCap.toNat ∧ (pos + 4#64).toNat + 4 ≤ memCap.toNat ∧
      (pos + 8#64).toNat = pos.toNat + 8 := by
  have hfit : pos.toNat + 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans h8 hv19) (Nat.lt_trans hLt32 (by decide))
  have hcap : pos.toNat + 8 ≤ memCap.toNat := Nat.le_trans h8 (Nat.le_trans hv19 hLe)
  have h4 : (pos + 4#64).toNat = pos.toNat + 4 :=
    bv64_add4_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hfit)
  exact ⟨Nat.le_trans (Nat.add_le_add_left (by decide) _) hcap, h4.symm ▸ hcap,
    bv64_add_c_le hfit⟩

private theorem arena_lit_lt {cref idx : BitVec 64} {sz alen len : Nat}
    (hi : idx.toNat < sz) (hsz : cref.toNat + 3 + sz ≤ alen)
    (halen : alen ≤ len) (hlt : len < 2 ^ 30) : (cref + 3 + idx).toNat < len := by
  have hnat : cref.toNat + 3 + idx.toNat < len :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (Nat.le_trans hsz halen)
  have hfit : cref.toNat + 3 + idx.toNat < 2 ^ 64 :=
    Nat.lt_trans hnat (Nat.lt_trans hlt (by decide))
  have h3 : (cref + 3).toNat = cref.toNat + 3 :=
    bv64_add3_toNat (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit)
  rw [bv64_add_toNat (by rw [h3]; exact hfit), h3]; exact hnat

private theorem clause_slot_cap {pos k v19 memBytes memCap : BitVec 64} {sz : Nat}
    (hk : k.toNat < sz) (hsz : sz ≤ 16) (hle : pos.toNat + (2 + sz) * 4 ≤ v19.toNat)
    (hv19 : v19.toNat ≤ memBytes.toNat) (hLe : memBytes.toNat ≤ memCap.toNat)
    (hLt32 : memBytes.toNat < 2 ^ 32) (hpos8 : (pos + 8#64).toNat = pos.toNat + 8) :
    (pos + 8#64 + k * 4#64).toNat + 4 ≤ memCap.toNat := by
  have hk4 : (k * 4#64).toNat = 4 * k.toNat :=
    (bv64_mul4_nat k (Nat.lt_of_lt_of_le hk (Nat.le_trans hsz (by decide)))).trans
      (Nat.mul_comm _ 4)
  have h1 : (2 + (k.toNat + 1)) * 4 ≤ (2 + sz) * 4 :=
    Nat.mul_le_mul_right 4 (Nat.add_le_add_left hk 2)
  have h2 : pos.toNat + 8 + 4 * k.toNat + 4 = pos.toNat + (2 + (k.toNat + 1)) * 4 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm k.toNat 4, Nat.add_assoc, Nat.add_assoc]
  have hslot : pos.toNat + 8 + 4 * k.toNat + 4 ≤ v19.toNat :=
    h2 ▸ Nat.le_trans (Nat.add_le_add_left h1 pos.toNat) hle
  rw [bv64_add_toNat (by
      rw [hpos8, hk4]
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_trans hslot hv19))
        (Nat.lt_trans hLt32 (by decide))), hpos8, hk4]
  exact Nat.le_trans hslot (Nat.le_trans hv19 hLe)

private theorem export_wr32_hdr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase memCap : BitVec 64} {a b : Arg Val i64} {v : BitVec 32}
    {R : Mem 64 → Prop} {w : List UInt8} {m : Mem 64}
    (hWr32 : Γ.Has "vg_wr32" vgWr32Spec) (h16 : 16384 + 32 ≤ memCap.toNat)
    (hoff : (a.val + b.val).toNat + 4 ≤ 16384 + 32)
    (hm : ExportMemInv hp h ext vs memBase memCap R w m)
    {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ w' m', ExportMemInv hp h ext vs memBase memCap R w' m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun off =>
      .call (as := [i64, i64, i32]) "vg_wr32"
        (Arg.var memBase, Arg.var off.1, Arg.var v, ()) k) m := by
  rw [wp_let_add_eq]; exact export_vg_wr32 hWr32 (Nat.le_trans hoff h16) hm hk

private theorem export_wr16_hdr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase memCap : BitVec 64} {a b : Arg Val i64} {v : BitVec 32}
    {R : Mem 64 → Prop} {w : List UInt8} {m : Mem 64}
    (hWr16 : Γ.Has "vg_wr16" vgWr16Spec) (h16 : 16384 + 32 ≤ memCap.toNat)
    (hoff : (a.val + b.val).toNat + 2 ≤ 16384 + 32)
    (hm : ExportMemInv hp h ext vs memBase memCap R w m)
    {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ w' m', ExportMemInv hp h ext vs memBase memCap R w' m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun off =>
      .call (as := [i64, i64, i32]) "vg_wr16"
        (Arg.var memBase, Arg.var off.1, Arg.var v, ()) k) m := by
  rw [wp_let_add_eq]; exact export_vg_wr16 hWr16 (Nat.le_trans hoff h16) hm hk

private c0_subexpr! exportAfterLoop1Expr from Part1.vibesat_export_vin1_body at
  [letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, jnzF, letSkip 8, jnzF,
   letSkip 6, loadSkip 1, letSkip 1, body 0, letSkip 1, jnzF,
   body 0, letSkip 1, jnzF]

private c0_subexpr_slice! exportEntrySlice from Part1.vibesat_export_vin1_body at []
  cut [k at [letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, jnzF, letSkip 8, jnzF,
   letSkip 6, loadSkip 1, letSkip 1, body 0, letSkip 1, jnzF,
   body 0, letSkip 1, jnzF]]

private noncomputable def exportAfterLoop1K := exportAfterLoop1Expr

private c0_subexpr! exportLoop2Sub from exportAfterLoop1Expr at
  [letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, entry]

private c0_subexpr! exportLoop3Sub from exportAfterLoop1Expr at
  [letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, body 0]

private noncomputable def exportLoop2K := exportLoop2Sub
private noncomputable def exportLoop3K := exportLoop3Sub

private c0_subexpr_slice! exportAfterLoop1Slice from exportAfterLoop1Expr at []
  cut [kLoop2 at [letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, entry],
       kLoop3 at [letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, body 0]]

private c0_subexpr! exportLoopJSub from exportLoop2Sub at [to_loop 2]
private c0_subexpr! exportLoopKSub from exportLoop2Sub at [to_loop 3]
private noncomputable def exportLoopJK := exportLoopJSub
private noncomputable def exportLoopKK := exportLoopKSub

private c0_subexpr_slice! exportLoop2Slice from exportLoop2Sub at []
  cut [kLoopJ at [to_loop 2], kLoopK at [to_loop 2]]

private c0_subexpr! exportLoopPSub from exportLoop3Sub at [to_loop 2]
private noncomputable def exportLoopPK := exportLoopPSub

private c0_subexpr_slice! exportLoop3Slice from exportLoop3Sub at []
  cut [kLoopP at [to_loop 2]]

private theorem export_loop3_epilogue_wp (Γ : Env)
    (hWr32 : Γ.Has "vg_wr32" vgWr32Spec)
    (hWr16 : Γ.Has "vg_wr16" vgWr16Spec)
    {F0 : CNF Nat} {hp memBase memBytes v12 v19 : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {memCap : BitVec 64} {R : Mem 64 → Prop}
    {pos n_cls : BitVec 64} {w2 : List UInt8} {ml2 : Mem 64}
    {Q : Post [.bool, i32, i32]} {X : XPost}
    (hl : ArrLensOk h preprocessArrs vs) (hsp : SearchSparseInv F0 h vs)
    (hMin : 524288 ≤ memBytes.toNat) (hLe : memBytes.toNat ≤ memCap.toNat)
    (hLt32 : memBytes.toNat < 2 ^ 32) (hcv_le2m : h.cur_vars.toNat ≤ 2000000)
    (hcv_le_max : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat)
    (hws_len : vs.watch_stk.length = h.wcap.toNat)
    (hwlen_le : h.wlen.toNat ≤ h.wcap.toNat) (hwstk_lt : h.wcap.toNat < 2 ^ 30)
    (hv12_lo : 16416 ≤ v12.toNat) (hv19_hi : v19.toNat ≤ memBytes.toNat)
    (hp_lo : v12.toNat ≤ pos.toNat) (hp_hi : pos.toNat ≤ v19.toNat)
    (hw2 : ExportMemInv hp h ext vs memBase memCap R w2 ml2)
    (hQ : ∀ (ok : Bool) (outOff outMax : BitVec 32) m',
      (ok = true → 16384 ≤ outOff.toNat ∧ 64 ≤ outMax.toNat ∧
        outOff.toNat + outMax.toNat ≤ memBytes.toNat) →
      (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m' →
      Q (ok, outOff, outMax, ()) m') :
    wp Γ Q X
      (exportLoop3Sub hp memBase memBytes h.cur_vars (h.cur_vars * 2) (16384 + 32)
        v12 v19 h.values pos n_cls)
      ml2 := by
  refine wp_slice_opaque
    (k0 := exportLoopPK memBase (h.cur_vars * 2) v19 h.values)
    (exportLoop3Slice_eq hp memBase memBytes h.cur_vars (h.cur_vars * 2) (16384 + 32)
      v12 v19 h.values pos n_cls)
    fun kLoopP hkLoopP => ?_
  unfold exportLoop3Slice
  let MemInv := ExportMemInv hp h ext vs memBase memCap R
  have hm2_c := hw2.2; rw [exportCarvedMem_hdr_eq] at hm2_c
  sym =>
    fsteps_nogrp
    ftactic =>
      clear hm2_c
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (pos3, n_bins, l0, ()) ml3 =>
          ∃ w3, v12.toNat ≤ pos3.toNat ∧ pos3.toNat ≤ v19.toNat ∧
            n_bins.toNat ≤ pos3.toNat ∧ l0.toNat ≤ 2 * h.cur_vars.toNat ∧ MemInv w3 ml3)
        (fun (_, _, l0, ()) _ => 2 * h.cur_vars.toNat - l0.toNat) ?_ ?_
      · intro _ hLoop3
        sym => fsteps_nogrp; ftactic => exact ⟨w2, hp_lo, hp_hi, Nat.zero_le _, Nat.zero_le _, hw2⟩
      · rintro _ ⟨pos3, n_bins, l0, ⟨⟩⟩ ml3
          ⟨w3, hp3_lo, hp3_hi, hnb_le, hl0_le, hw3⟩ hLoop3
        peel_blocks
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hl0_lt : l0.toNat < 2 * h.cur_vars.toNat := Nat.mul_comm _ 2 ▸ ‹_›
              have hl0_vals : l0.toNat < vs.values.length :=
                hvals_len ▸ Nat.lt_of_lt_of_le hl0_lt (Nat.mul_le_mul_left 2 hcv_le_max)
              have hl0_step := loop_inc_dec hl0_lt (two_mul_lt64 hcv_le2m)
              refine wp_join_group (ts := [i64, i64])
                (fun (pos', n_bins', ()) ml4 =>
                  ∃ w4, v12.toNat ≤ pos'.toNat ∧ pos'.toNat ≤ v19.toNat ∧
                    n_bins'.toNat ≤ pos'.toNat ∧ MemInv w4 ml4) ?_ ?_
              · rintro _ ⟨pos', n_bins', ⟨⟩⟩ ml4 ⟨w4, hp4_lo, hp4_hi, hnb4_le, hw4⟩
                peel_blocks
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hl0_step.1
                  · ftactic => exact ⟨w4, hp4_lo, hp4_hi, hnb4_le, hl0_step.2, hw4⟩
              · intro _ hJoinL0
                obtain ⟨h2l_lt, h2l1_lt, h2l_eq, h2l1_eq⟩ :=
                  watch_vec_pair hl0_lt hcv_le2m hcv_le_max hwv_len
                have h2l_bv : (l0 * 2).toNat < vs.watch_vec.length := h2l_eq ▸ h2l_lt
                have h2l1_bv : (l0 * 2 + 1).toNat < vs.watch_vec.length := h2l1_eq ▸ h2l1_lt
                have hw3_mem := hw3.2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      clear hw3_mem
                      have hwb := vin1_watch_bounds hl hsp hl0_lt h2l_lt h2l1_lt
                      have hwv0_eq : vs.watch_vec[(l0 * 2).toNat]'h2l_bv =
                          vs.watch_vec[2 * l0.toNat]'h2l_lt := by congr 1
                      have hwv1_eq : vs.watch_vec[(l0 * 2 + 1).toNat]'h2l1_bv =
                          vs.watch_vec[2 * l0.toNat + 1]'h2l1_lt := by congr 1
                      let woff := (vs.watch_vec[2 * l0.toNat]'h2l_lt).toNat
                      let wsz := (vs.watch_vec[2 * l0.toNat + 1]'h2l1_lt).toNat
                      have hw0_64 :
                          (BitVec.setWidth 64 (vs.watch_vec[2 * l0.toNat]'h2l_lt)).toNat = woff :=
                        bv_sw64_nat _
                      dsimp only; try rw [hwv0_eq]; try rw [hwv1_eq]
                      rw [hkLoopP.eq]; unfold exportLoopPK exportLoopPSub
                      refine wp_loop_inv (ts := [i64, i64, i64])
                        (fun (pos_p, nb_p, p, ()) ml_p =>
                          ∃ wp', v12.toNat ≤ pos_p.toNat ∧ pos_p.toNat ≤ v19.toNat ∧
                            nb_p.toNat ≤ pos_p.toNat ∧ p.toNat ≤ woff + wsz + 1 ∧ MemInv wp' ml_p)
                        (fun (_, _, p, ()) _ => woff + wsz + 1 - p.toNat) ?_ ?_
                      · intro _ hLoopP
                        sym => fsteps_nogrp; ftactic =>
                          exact ⟨w3, hp3_lo, hp3_hi, hnb_le,
                            hw0_64.symm ▸ Nat.le_succ_of_le (Nat.le_add_right woff wsz), hw3⟩
                      · rintro _ ⟨pos_p, nb_p, p, ⟨⟩⟩ ml_p
                          ⟨wp', hpp_lo, hpp_hi, hnbp_le, hp_le, hwp'⟩ hLoopP
                        peel_blocks
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hp_lt : p.toNat < woff + wsz := ‹_›
                              have hp_ws : p.toNat < vs.watch_stk.length :=
                                hws_len ▸ Nat.lt_of_lt_of_le hp_lt (Nat.le_trans hwb hwlen_le)
                              have hwp_mem := hwp'.2
                              sym => fsteps_nogrp; ftactic =>
                                clear hwp_mem
                                refine wp_join_group (ts := [i64, i64, i64])
                                  (fun (pos_j, nb_j, p_j, ()) ml_j =>
                                    ∃ wj, v12.toNat ≤ pos_j.toNat ∧ pos_j.toNat ≤ v19.toNat ∧
                                      nb_j.toNat ≤ pos_j.toNat ∧ p.toNat < p_j.toNat ∧
                                      p_j.toNat ≤ woff + wsz + 1 ∧ MemInv wj ml_j) ?_ ?_
                                · rintro _ ⟨pos_j, nb_j, p_j, ⟨⟩⟩ ml_j
                                    ⟨wj, hpj_lo, hpj_hi, hnbj_le, hpj_gt, hpj_le, hwj⟩
                                  peel_blocks
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact Nat.sub_lt_sub_left (Nat.lt_succ_of_lt hp_lt) hpj_gt
                                    · ftactic => exact ⟨wj, hpj_lo, hpj_hi, hnbj_le, hpj_le, hwj⟩
                                · intro _ hJoinP
                                  have hp_lt30 : p.toNat < 2 ^ 30 :=
                                    Nat.lt_trans (hws_len ▸ hp_ws) hwstk_lt
                                  have hp2_eq : (p + 2#64).toNat = p.toNat + 2 := bv64_add2_toNat
                                    (Nat.lt_trans (Nat.add_lt_add_right hp_lt30 2) (by decide))
                                  have hp1_eq : (p + 1#64).toNat = p.toNat + 1 :=
                                    Ext.bv64_add1_toNat
                                      (Nat.lt_trans (Nat.add_lt_add_right hp_lt30 1) (by decide))
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        refine wp_join_group (ts := [i64, i64])
                                          (fun (pos_b, nb_b, ()) ml_b =>
                                            ∃ wb, v12.toNat ≤ pos_b.toNat ∧
                                              pos_b.toNat ≤ v19.toNat ∧
                                              nb_b.toNat ≤ pos_b.toNat ∧ MemInv wb ml_b) ?_ ?_
                                        · rintro _ ⟨pos_b, nb_b, ⟨⟩⟩ ml_b
                                            ⟨wb, hpb_lo, hpb_hi, hnbb_le, hwb'⟩
                                          peel_blocks
                                          sym => fsteps_nogrp; ftactic =>
                                            exact ⟨wb, hpb_lo, hpb_hi, hnbb_le,
                                              hp1_eq.symm ▸ Nat.lt_succ_self _,
                                              hp1_eq.symm ▸ Nat.le_succ_of_le hp_lt, hwb'⟩
                                        · intro _ hJoinB
                                          let l1 := BitVec.setWidth 64
                                            (vs.watch_stk[p.toNat] &&& 0x7fffffff#32)
                                          have hFailP : Q (false, 0, 0, ()) ml_p :=
                                            hQ false 0 0 ml_p (fun h => by cases h)
                                              (exportMemInv_to_region hwp')
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hl1_lt : l1.toNat < 2 * h.cur_vars.toNat := by
                                                  rw [bv64_mask31_toNat, Nat.mul_comm]; exact ‹_›
                                                have hl1_vals : l1.toNat < vs.values.length :=
                                                  hvals_len ▸ Nat.lt_of_lt_of_le hl1_lt
                                                    (Nat.mul_le_mul_left 2 hcv_le_max)
                                                have hwp_mem := hwp'.2
                                                dsimp only [l1] at hl1_vals ⊢
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic => exact hFailP
                                                  · ftactic =>
                                                      clear hwp_mem
                                                      have hpp8_le : pos_p.toNat + 8 ≤ v19.toNat :=
                                                        ‹_›
                                                      obtain ⟨hpp0_cap, hpp4_cap, hpp8_eq⟩ :=
                                                        pos_wr2_caps hpp8_le hv19_hi hLe hLt32
                                                      refine export_vg_wr32 hWr32 hpp0_cap hwp' ?_
                                                      intro wb1 mb1 hwb1
                                                      sym => fsteps_nogrp; ftactic =>
                                                        refine export_vg_wr32 hWr32 hpp4_cap hwb1 ?_
                                                        clear hwb1; intro wb2 mb2 hwb2
                                                        have hnbp1_eq : (nb_p + 1#64).toNat =
                                                            nb_p.toNat + 1 :=
                                                          Ext.bv64_add1_toNat (lt64_of_le_add
                                                            (Nat.le_trans hnbp_le
                                                              (Nat.le_trans hpp_hi hv19_hi))
                                                            hLt32 (by decide))
                                                        sym => fsteps_nogrp; ftactic =>
                                                          exact ⟨wb2,
                                                            hpp8_eq.symm ▸ Nat.le_trans hpp_lo
                                                              (Nat.le_add_right _ 8),
                                                            hpp8_eq.symm ▸ hpp8_le,
                                                            hnbp1_eq.symm ▸ hpp8_eq.symm ▸
                                                              Nat.add_le_add hnbp_le (by decide),
                                                            hwb2⟩
                                                  · ftactic =>
                                                      exact ⟨wp', hpp_lo, hpp_hi, hnbp_le, hwp'⟩
                                            · ftactic => exact ⟨wp', hpp_lo, hpp_hi, hnbp_le, hwp'⟩
                                            · ftactic => exact ⟨wp', hpp_lo, hpp_hi, hnbp_le, hwp'⟩
                                    · ftactic =>
                                        exact ⟨wp', hpp_lo, hpp_hi, hnbp_le,
                                          hp2_eq.symm ▸ Nat.lt_add_of_pos_right (by decide),
                                          hp2_eq.symm ▸ Nat.add_le_add_right hp_lt 1, hwp'⟩
                          · ftactic => exact ⟨wp', hpp_lo, hpp_hi, hnbp_le, hwp'⟩
                  · ftactic => exact ⟨w3, hp3_lo, hp3_hi, hnb_le, hw3⟩
          · ftactic =>
              refine wp_join0
                (fun ml_e => ∃ we, v12.toNat ≤ pos3.toNat ∧
                  pos3.toNat ≤ v19.toNat ∧ MemInv we ml_e) ?_ ?_
              · intro _ ml_e ⟨we, he_lo, he_hi, hwe⟩
                peel_blocks
                have h16_cap : 16384 + 32 ≤ memCap.toNat :=
                  Nat.le_trans (by decide : 16384 + 32 ≤ 524288) (Nat.le_trans hMin hLe)
                refine export_wr32_hdr hWr32 h16_cap (by decide) hwe fun _ _ hw_0 => ?_; clear hwe
                refine export_wr16_hdr hWr16 h16_cap (by decide) hw_0 fun _ _ hw_1 => ?_; clear hw_0
                refine export_wr16_hdr hWr16 h16_cap (by decide) hw_1 fun _ _ hw_2 => ?_; clear hw_1
                refine export_wr32_hdr hWr32 h16_cap (by decide) hw_2 fun _ _ hw_3 => ?_; clear hw_2
                refine export_wr32_hdr hWr32 h16_cap (by decide) hw_3 fun _ _ hw_4 => ?_; clear hw_3
                refine export_wr32_hdr hWr32 h16_cap (by decide) hw_4 fun _ _ hw_5 => ?_; clear hw_4
                refine export_wr32_hdr hWr32 h16_cap (by decide) hw_5 fun _ _ hw_6 => ?_; clear hw_5
                refine export_wr32_hdr hWr32 h16_cap (by decide) hw_6 fun _ _ hw_7 => ?_; clear hw_6
                refine export_wr32_hdr hWr32 h16_cap (by decide) hw_7 fun w_8 m_8 hw_8 => ?_
                clear hw_7
                have ho_b := vin1_v559_bounds pos3.toNat (Nat.le_trans hv12_lo he_lo)
                  (lt64_of_le_add (Nat.le_trans he_hi hv19_hi) hLt32 (by decide))
                rw [BitVec.ofNat_toNat] at ho_b
                let ooff : BitVec 64 := pos3 + 15 &&& ~~~15
                have ho_lo : 16384 ≤ ooff.toNat := ho_b.1
                have ho_nat : ooff.toNat = (pos3.toNat + 15 &&& 18446744073709551600) := by
                  rw [BitVec.toNat_and, BitVec.toNat_add, show (15 : BitVec 64).toNat = 15 from rfl,
                    show (~~~15 : BitVec 64).toNat = 18446744073709551600 from rfl,
                    Nat.mod_eq_of_lt
                      (lt64_of_le_add (Nat.le_trans he_hi hv19_hi) hLt32 (by decide))]
                have hFail8 : Q (false, 0, 0, ()) m_8 :=
                  hQ false 0 0 m_8 (fun h => by cases h)
                    (exportMemInv_to_region hw_8)
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hFail8
                  · ftactic =>
                      have ho4k : ooff.toNat + 4096 < memBytes.toNat := ho_nat.symm ▸ ‹_›
                      have ho_lt_mb : ooff.toNat < memBytes.toNat :=
                        Nat.lt_of_le_of_lt (Nat.le_add_right _ 4096) ho4k
                      refine wp_join_group (ts := [i64])
                        (fun (omax0, ()) ml_o =>
                          ml_o = m_8 ∧ omax0.toNat ≤ 4194304) ?_ ?_
                      · rintro _ ⟨omax0, ⟨⟩⟩ ml_o ⟨hml_o, hom_le⟩
                        subst ml_o
                        peel_blocks
                        have hom_b := bv64_mask_bounds omax0 15#64
                          (Nat.lt_of_le_of_lt (Nat.add_le_add_right hom_le 15) (by decide))
                        have hom_nat :
                            (omax0 &&& ~~~15).toNat = (omax0.toNat &&& 18446744073709551600) := by
                          rw [BitVec.toNat_and]; rfl
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact hFail8
                          · ftactic => exact hFail8
                          · ftactic =>
                              have h64 : 64 ≤ (omax0 &&& ~~~15).toNat := hom_nat.symm ▸ ‹_›
                              have hle_mb :
                                  ooff.toNat + (omax0 &&& ~~~15).toNat ≤ memBytes.toNat :=
                                ho_nat.symm ▸ hom_nat.symm ▸ ‹_›
                              refine hQ true (BitVec.setWidth 32 ooff)
                                (BitVec.setWidth 32 (omax0 &&& ~~~15)) m_8 ?_
                                (exportMemInv_to_region hw_8)
                              intro _
                              rw [bv_sw32_nat ooff (Nat.lt_trans ho_lt_mb hLt32),
                                bv_sw32_nat (omax0 &&& ~~~15)
                                  (Nat.lt_of_le_of_lt
                                    (Nat.le_trans hom_b.1 hom_le) (by decide))]
                              exact ⟨ho_lo, h64, hle_mb⟩
                      · intro _ hJoinOmax
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact ⟨rfl, by decide⟩
                          · ftactic =>
                              refine ⟨rfl, ?_⟩
                              rw [BitVec.toNat_ushiftRight, bv64_sub_toNat (Nat.le_of_lt ho_lt_mb),
                                Nat.shiftRight_eq_div_pow, ho_nat]
                              assumption
              · intro _ hJoinEpi
                have hFail3 : Q (false, 0, 0, ()) ml3 :=
                  hQ false 0 0 ml3 (fun h => by cases h) (exportMemInv_to_region hw3)
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hFail3
                  · ftactic => exact ⟨w3, hp3_lo, hp3_hi, hw3⟩
                  · ftactic => exact ⟨w3, hp3_lo, hp3_hi, hw3⟩

private theorem export_loop2_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hWr32 : Γ.Has "vg_wr32" vgWr32Spec)
    {hp memBase memBytes v12 v19 : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {memCap : BitVec 64} {R : Mem 64 → Prop}
    {w1 : List UInt8} {ml1 : Mem 64}
    {outJ : Cont [i64, i64, i64]} {Q : Post [.bool, i32, i32]} {X : XPost}
    (hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs)
    (hLe : memBytes.toNat ≤ memCap.toNat) (hLt32 : memBytes.toNat < 2 ^ 32)
    (hcv_le2m : h.cur_vars.toNat ≤ 2000000)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hcv_le_max : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (haren_len : h.arena_len.toNat ≤ vs.arena.length)
    (haren_lt : vs.arena.length < 2 ^ 30)
    (hv19_lo : v12.toNat ≤ v19.toNat) (hv19_hi : v19.toNat ≤ memBytes.toNat)
    (hw1_m : ExportMemInv hp h ext vs memBase memCap R w1 ml1)
    (hQ : ∀ (ok : Bool) (outOff outMax : BitVec 32) m',
      (ok = true → 16384 ≤ outOff.toNat ∧ 64 ≤ outMax.toNat ∧
        outOff.toNat + outMax.toNat ≤ memBytes.toNat) →
      (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m' →
      Q (ok, outOff, outMax, ()) m')
    (hJoinLoop2 : ∀ (xs : Tup Val [i64, i64, i64]) ml2,
      (match xs with
      | (pos, n_cls, _, ()) =>
        ∃ w2, v12.toNat ≤ pos.toNat ∧ pos.toNat ≤ v19.toNat ∧
          n_cls.toNat ≤ pos.toNat ∧ ExportMemInv hp h ext vs memBase memCap R w2 ml2) →
      outJ xs ml2) :
    wp Γ Q X
      (exportLoop2Sub hp memBase (h.cur_vars * 2) v12 v19
        h.values h.arena h.arena_len (outJ, ()))
      ml1 := by
  have haren_lt32 : h.arena_len.toNat < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt haren_len haren_lt) (by decide)
  let MemInv := ExportMemInv hp h ext vs memBase memCap R
  refine wp_slice_opaque2
    (k1 := exportLoopJK (h.cur_vars * 2) h.values h.arena)
    (k2 := exportLoopKK memBase h.arena)
    (exportLoop2Slice_eq hp memBase (h.cur_vars * 2) v12 v19 h.values h.arena h.arena_len
      (outJ, ()))
    fun kLoopJ kLoopK hkLoopJ hkLoopK => ?_
  unfold exportLoop2Slice
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (pos, n_cls, cref, ()) ml2 =>
      ∃ w2, v12.toNat ≤ pos.toNat ∧ pos.toNat ≤ v19.toNat ∧
        n_cls.toNat ≤ pos.toNat ∧ cref.toNat ≤ h.arena_len.toNat ∧ MemInv w2 ml2)
    (fun (_, _, cref, ()) _ => h.arena_len.toNat - cref.toNat) ?_ ?_
  · intro _ hLoop2
    sym => fsteps_nogrp; ftactic =>
      exact ⟨w1, Nat.le_refl _, hv19_lo, Nat.zero_le _, Nat.zero_le _, hw1_m⟩
  · rintro _ ⟨pos, n_cls, cref, ⟨⟩⟩ ml2 ⟨w2, hpos_lo, hpos_hi, hn_le, hcref_le, hw2⟩ hLoop2
    peel_blocks
    have hcr3_fit : cref.toNat + 3 < 2 ^ 64 := lt64_of_le_add hcref_le haren_lt32 (by decide)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hcr3 : cref.toNat + 3 ≤ h.arena_len.toNat := ‹_›
          have hcr_lt_al : cref.toNat < h.arena_len.toNat :=
            Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hcr3
          have hcr_len : cref.toNat < vs.arena.length := Nat.lt_of_lt_of_le hcr_lt_al haren_len
          have hcr2_len : cref.toNat + 2 < vs.arena.length :=
            Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hcr3 haren_len)
          have hcr2_eq : (cref + 2#64).toNat = cref.toNat + 2 :=
            bv64_add2_toNat (Nat.lt_of_succ_lt hcr3_fit)
          have hcr2_bv : (cref + 2#64).toNat < vs.arena.length := hcr2_eq ▸ hcr2_len
          have hw2_mem := hw2.2
          sym => fsteps_nogrp; ftactic =>
            clear hw2_mem; dsimp only
            refine export_arena_next hNext hb hl hw2 ?_
            refine wp_join_group (ts := [i64, i64])
              (fun (pos', n_cls', ()) ml3 =>
                ∃ w3, v12.toNat ≤ pos'.toNat ∧ pos'.toNat ≤ v19.toNat ∧
                  n_cls'.toNat ≤ pos'.toNat ∧ MemInv w3 ml3) ?_ ?_
            · rintro _ ⟨pos', n_cls', ⟨⟩⟩ ml3 ⟨w3, hp_lo, hp_hi, hn'_le, hw3⟩
              peel_blocks
              have hcr32 := bv_sw32_nat cref (Nat.lt_of_le_of_lt hcref_le haren_lt32)
              have hnxt := vin1_next_off_cast vs.arena h.arena_len.toNat
                (BitVec.setWidth 32 cref).toNat (hcr32.symm ▸ hcr3) haren_lt32
              have hnxt64 := bv64_sw32_nat _ (Nat.lt_of_le_of_lt hnxt.2.2.1 haren_lt32)
              sym =>
                fsteps_nogrp
                · ftactic => rw [hnxt64]; exact Nat.sub_lt_sub_left hcr_lt_al (hcr32 ▸ hnxt.2.1)
                · ftactic => exact ⟨w3, hp_lo, hp_hi, hn'_le, hnxt64.symm ▸ hnxt.2.2.1, hw3⟩
            · intro _ hAfterClause
              have hcr2_arr : vs.arena[(cref + 2#64).toNat]'hcr2_bv =
                  vs.arena[cref.toNat + 2]'hcr2_len := by congr 1
              dsimp only; try rw [hcr2_arr]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    let szv := vs.arena[cref.toNat + 2]'hcr2_len
                    have hsz16 : szv.toNat ≤ 16 := ‹_›
                    have hsz_lt64 : szv.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hsz16 (by decide)
                    have hcr_sz : cref.toNat + 3 + szv.toNat ≤ h.arena_len.toNat := ‹_›
                    refine wp_join_group (ts := [.bool, i64, i64])
                      (fun _ ml_j => ml_j = ml2) ?_ ?_
                    · rintro _ ⟨sat, ucnt, _, ⟨⟩⟩ ml_j hml_j
                      subst ml_j; peel_blocks
                      refine wp_join_group (ts := [i64, i64])
                        (fun (pos', n_cls', ()) ml_a =>
                          ∃ w3, v12.toNat ≤ pos'.toNat ∧ pos'.toNat ≤ v19.toNat ∧
                            n_cls'.toNat ≤ pos'.toNat ∧ MemInv w3 ml_a) ?_ ?_
                      · rintro _ ⟨pos', n_cls', ⟨⟩⟩ ml_a h_a
                        peel_blocks; sym => fsteps_nogrp; ftactic => exact h_a
                      · intro _ hJoinSat
                        have hFail2 : Q (false, 0, 0, ()) ml2 :=
                          hQ false 0 0 ml2 (fun h => by cases h) (exportMemInv_to_region hw2)
                        let need : BitVec 64 :=
                          (2 + BitVec.setWidth 64 (vs.arena[cref.toNat + 2]'hcr2_len)) * 4
                        have hneed_eq : need.toNat = (2 + szv.toNat) * 4 := bv64_need_toNat hsz16
                        have hpos_fit : pos.toNat + need.toNat < 2 ^ 64 :=
                          lt64_of_le_add (Nat.le_trans hpos_hi hv19_hi) hLt32
                            (hneed_eq.symm ▸ Nat.lt_of_le_of_lt
                              (Nat.mul_le_mul_right 4 (Nat.add_le_add_left hsz16 2)) (by decide))
                        have hpn_eq : (pos + need).toNat = pos.toNat + (2 + szv.toNat) * 4 :=
                          hneed_eq ▸ bv64_add_toNat hpos_fit
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩
                          · ftactic => exact hFail2
                          · ftactic =>
                              have hvin_le : pos.toNat + (2 + szv.toNat) * 4 ≤ v19.toNat := ‹_›
                              have hpos8_le : pos.toNat + 8 ≤ v19.toNat :=
                                Nat.le_trans (Nat.add_le_add_left
                                  (by rw [Nat.add_mul]; exact Nat.le_add_right 8 _) _) hvin_le
                              obtain ⟨hpos0_cap, hpos4_cap, hpos8_eq⟩ :=
                                pos_wr2_caps hpos8_le hv19_hi hLe hLt32
                              refine export_vg_wr32 hWr32 hpos0_cap hw2 ?_
                              intro w2a m2a hw2a
                              sym => fsteps_nogrp; ftactic =>
                                refine export_vg_wr32 hWr32 hpos4_cap hw2a ?_
                                clear hw2a; intro w2b m2b hw2b
                                rw [hkLoopK.eq]; unfold exportLoopKK exportLoopKSub
                                refine wp_loop_inv (ts := [i64])
                                  (fun (k, ()) ml_k => ∃ wk, k.toNat ≤ szv.toNat ∧ MemInv wk ml_k)
                                  (fun (k, ()) _ => szv.toNat - k.toNat) ?_ ?_
                                · intro _ hLoopK
                                  sym => fsteps_nogrp; ftactic => exact ⟨w2b, Nat.zero_le _, hw2b⟩
                                · rintro _ ⟨k, ⟨⟩⟩ ml_k ⟨wk, hk_le, hwk⟩ hLoopK
                                  peel_blocks
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hk_lt : k.toNat < szv.toNat := ‹_›
                                        have hk_step := loop_inc_dec hk_lt hsz_lt64
                                        have hk_ar_lt : (cref + 3 + k).toNat < vs.arena.length :=
                                          arena_lit_lt hk_lt hcr_sz haren_len haren_lt
                                        have hwk_mem := hwk.2
                                        sym => fsteps_nogrp; ftactic =>
                                          clear hwk_mem
                                          have hoff := clause_slot_cap hk_lt hsz16 hvin_le hv19_hi
                                            hLe hLt32 hpos8_eq
                                          refine export_vg_wr32 hWr32 hoff hwk ?_
                                          intro wk' mk' hwk'
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => exact hk_step.1
                                            · ftactic => exact ⟨wk', hk_step.2, hwk'⟩
                                    · ftactic =>
                                        have hn1 : (n_cls + 1#64).toNat = n_cls.toNat + 1 :=
                                          Ext.bv64_add1_toNat (lt64_of_le_add
                                            (Nat.le_trans hn_le (Nat.le_trans hpos_hi hv19_hi))
                                            hLt32 (by decide))
                                        have h1_le_need : 1 ≤ (2 + szv.toNat) * 4 :=
                                          Nat.le_trans (by decide : 1 ≤ 8)
                                            (by rw [Nat.add_mul]; exact Nat.le_add_right 8 _)
                                        sym => fsteps_nogrp; ftactic =>
                                          exact ⟨wk,
                                            hpn_eq.symm ▸ Nat.le_trans hpos_lo
                                              (Nat.le_add_right _ _),
                                            hpn_eq.symm ▸ hvin_le,
                                            hn1.symm ▸ hpn_eq.symm ▸
                                              Nat.add_le_add hn_le h1_le_need, hwk⟩
                          · ftactic => exact ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩
                          · ftactic => exact ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩
                    · intro _ hJoinJ
                      rw [hkLoopJ.eq]; unfold exportLoopJK exportLoopJSub
                      refine wp_loop_inv (ts := [i64, i64])
                        (fun (_, j, ()) ml_j => ml_j = ml2 ∧ j.toNat ≤ szv.toNat)
                        (fun (_, j, ()) _ => szv.toNat - j.toNat) ?_ ?_
                      · intro _ hLoopJ
                        sym => fsteps_nogrp; ftactic => exact ⟨rfl, Nat.zero_le _⟩
                      · rintro _ ⟨ucnt, j, ⟨⟩⟩ ml_j ⟨hml_j, hj_le⟩ hLoopJ
                        subst ml_j; peel_blocks
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hj_lt : j.toNat < szv.toNat := ‹_›
                              have hj_step := loop_inc_dec hj_lt hsz_lt64
                              have hj_ar_lt : (cref + 3 + j).toNat < vs.arena.length :=
                                arena_lit_lt hj_lt hcr_sz haren_len haren_lt
                              have hw2_mem := hw2.2
                              sym =>
                                fsteps_nogrp
                                · ftactic => rfl
                                · ftactic => rfl
                                · ftactic =>
                                    clear hw2_mem
                                    refine wp_join_group (ts := [i64]) (fun _ ml_u => ml_u = ml2)
                                      ?_ ?_
                                    · rintro _ ⟨uc', ⟨⟩⟩ ml_u hml_u
                                      subst hml_u; peel_blocks
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact hj_step.1
                                        · ftactic => exact ⟨rfl, hj_step.2⟩
                                    · intro _ hJoinU
                                      sym => fsteps_nogrp <;> ftactic => rfl
                          · ftactic => rfl
                · ftactic => exact ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩
                · ftactic => exact ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩
                · ftactic => exact ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩
                · ftactic => exact ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩
      · ftactic => exact ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩


/-- WP soundness proof for `vibesat_export_vin1` against `vibesatExportVin1Spec`. -/
public theorem vibesat_export_vin1_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hWr32 : Γ.Has "vg_wr32" vgWr32Spec)
    (hWr16 : Γ.Has "vg_wr16" vgWr16Spec) :
    ∀ a m Q X, vibesatExportVin1Spec a m Q X →
      Func.wp Γ Part1.vibesat_export_vin1_body a m Q X := by
  rintro ⟨hp, memBase, memBytes, ⟨⟩⟩ m Q X
    ⟨F0, h, ext, vs, memCap, R, hm6, hb, hl, hsp, hMin, hLe, hLt32, hm, hQ⟩
  have hFail0 : Q (false, 0, 0, ()) m := hQ false 0 0 m (fun hc => by cases hc) hm
  obtain ⟨wmem0, hw0⟩ := exportMemInv_of_region hm
  clear hm
  have hm_hdr := hw0.2
  rw [exportCarvedMem_hdr_eq] at hm_hdr
  refine FC.Ext.func_wp_eq (exportEntrySlice_eq hp memBase memBytes) ?_
  refine wp_slice_opaque (k0 := exportAfterLoop1K hp memBase memBytes) rfl fun kNext hkNext => ?_
  unfold exportEntrySlice
  sym =>
    fsteps_nogrp
    · ftactic => exact hFail0
    · ftactic => exact hFail0
    · ftactic => exact hFail0
    · ftactic =>
        clear hm_hdr
        have hcv_le2m : h.cur_vars.toNat ≤ 2000000 :=
          Nat.not_lt.mp (by assumption : ¬(2000000#64).toNat < h.cur_vars.toNat)
        let v11 : BitVec 64 := h.cur_vars * 2 + 3 &&& ~~~3
        let v12 : BitVec 64 := 16384#64 + 32#64 + v11
        let v19 : BitVec 64 := v12 + (memBytes - v12) / 3#64 &&& ~~~7#64
        obtain ⟨hv11_lo, hv11_nat, hv12_eq, hv12_lo⟩ := vin1_v12_props hcv_le2m
        have hv12_lt : v12.toNat + 8192 < memBytes.toNat := by
          rw [hv12_eq, hv11_nat]; assumption
        have hv12_lt_mb : v12.toNat < memBytes.toNat :=
          Nat.lt_of_le_of_lt (Nat.le_add_right _ 8192) hv12_lt
        have hv19_b := vin1_v19_bounds v12 memBytes
          (Nat.le_trans (Nat.add_le_add_left (by decide : 21 ≤ 8192) _) (Nat.le_of_lt hv12_lt))
          (lt64_of_lt32_add hLt32 (by decide))
        have hv19_lo : v12.toNat ≤ v19.toNat := hv19_b.1
        have hv19_hi : v19.toNat ≤ memBytes.toNat := hv19_b.2
        have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hl .values (by decide)
        have hcv_le_max : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
        let MemInv := ExportMemInv hp h ext vs memBase memCap R
        refine wp_loop_inv (ts := [i64])
          (fun (vi, _) ml => ∃ w, vi.toNat ≤ 2 * h.cur_vars.toNat ∧ MemInv w ml)
          (fun (vi, _) _ => 2 * h.cur_vars.toNat - vi.toNat) ?_ ?_
        · intro _ hLoop1a
          sym => fsteps_nogrp; ftactic => exact ⟨wmem0, Nat.zero_le _, hw0⟩
        · rintro _ ⟨vi, ⟨⟩⟩ ml ⟨w, hvi_le, hw_m⟩ hLoop1a
          peel_blocks
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hvi_lt : vi.toNat < 2 * h.cur_vars.toNat := Nat.mul_comm _ 2 ▸ ‹_›
                have hvi_vals : vi.toNat < vs.values.length :=
                  hvals_len ▸ Nat.lt_of_lt_of_le hvi_lt (Nat.mul_le_mul_left 2 hcv_le_max)
                have hvi_mem := loop1_mem_lt (Nat.lt_of_lt_of_le hvi_lt hv11_lo)
                  (hv12_eq ▸ Nat.le_of_lt hv12_lt_mb) hLe hLt32 hw_m.1
                have hw_len : w.length < 2 ^ 64 := hw_m.1.symm ▸ memCap.isLt
                have hvi_step := loop_inc_dec hvi_lt (two_mul_lt64 hcv_le2m)
                have hw_mem := hw_m.2
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hvi_step.1
                  · ftactic =>
                      rename_i m' pk hpk hpk_len hm'
                      exact ⟨pk, hvi_step.2, hpk_len.trans hw_m.1, by fperm hm'⟩
            · ftactic =>
                refine wp_loop_inv (ts := [i64])
                  (fun (vi1, _) ml1 => ∃ w1, vi1.toNat ≤ v11.toNat ∧ MemInv w1 ml1)
                  (fun (vi1, _) _ => v11.toNat - vi1.toNat) ?_ ?_
                · intro _ hLoop1b
                  sym => fsteps_nogrp; ftactic => exact ⟨w, Nat.le_trans hvi_le hv11_lo, hw_m⟩
                · rintro _ ⟨vi1, ⟨⟩⟩ ml1 ⟨w1, hvi1_le, hw1_m⟩ hLoop1b
                  peel_blocks
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hvi1_lt : vi1.toNat < v11.toNat := hv11_nat.symm ▸ ‹_›
                        have hvi1_mem := loop1_mem_lt hvi1_lt
                          (hv12_eq ▸ Nat.le_of_lt hv12_lt_mb) hLe hLt32 hw1_m.1
                        have hw1_len : w1.length < 2 ^ 64 := hw1_m.1.symm ▸ memCap.isLt
                        have hvi1_step := loop_inc_dec hvi1_lt v11.isLt
                        have hw1_mem := hw1_m.2
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact hvi1_step.1
                          · ftactic =>
                              rename_i m1' pk hpk hpk_len hm1'
                              exact ⟨pk, hvi1_step.2, hpk_len.trans hw1_m.1, by fperm hm1'⟩
                    · ftactic =>
                        have haren_cap : vs.arena.length = h.arena_cap.toNat :=
                          hl .arena (by decide)
                        have haren_len : h.arena_len.toNat ≤ vs.arena.length :=
                          haren_cap.symm ▸ hb.dense.arena_len_le
                        have haren_lt : vs.arena.length < 2 ^ 30 :=
                          haren_cap.symm ▸ Nat.lt_trans hb.dense.arena_cap_lt (by decide)
                        have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat :=
                          hl .watch_vec (by decide)
                        have hws_len : vs.watch_stk.length = h.wcap.toNat :=
                          hl .watch_stk (by decide)
                        have hwlen_le : h.wlen.toNat ≤ h.wcap.toNat := hb.dense.wlen_le
                        have hwstk_lt : h.wcap.toNat < 2 ^ 30 :=
                          Nat.lt_trans hb.dense.wcap_lt (by decide)
                        have hw1_mem := hw1_m.2
                        rw [exportCarvedMem_hdr_eq] at hw1_mem
                        rw [hkNext.eq]
                        unfold exportAfterLoop1K
                        refine wp_slice_opaque2
                          (k1 := exportLoop2K hp memBase (h.cur_vars * 2) v12 v19 h.values)
                          (k2 := exportLoop3K hp memBase memBytes h.cur_vars (h.cur_vars * 2)
                            (16384 + 32) v12 v19 h.values)
                          (exportAfterLoop1Slice_eq hp memBase memBytes h.cur_vars
                            (h.cur_vars * 2) (16384 + 32) v12 v19 h.values)
                          fun kLoop2 kLoop3 hkLoop2 hkLoop3 => ?_
                        unfold exportAfterLoop1Slice
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            clear hw1_mem
                            refine wp_join_group (ts := [i64, i64, i64])
                              (fun (pos, n_cls, _, ()) ml2 =>
                                ∃ w2, v12.toNat ≤ pos.toNat ∧ pos.toNat ≤ v19.toNat ∧
                                  n_cls.toNat ≤ pos.toNat ∧ MemInv w2 ml2) ?_ ?_
                            · rintro _ ⟨pos, n_cls, _, ⟨⟩⟩ ml2 ⟨w2, hp_lo, hp_hi, hn_le, hw2⟩
                              peel_blocks
                              rw [hkLoop3.eq]
                              unfold exportLoop3K
                              exact export_loop3_epilogue_wp Γ hWr32 hWr16 hl hsp hMin hLe hLt32
                                hcv_le2m hcv_le_max hvals_len hwv_len hws_len hwlen_le
                                hwstk_lt hv12_lo hv19_hi hp_lo hp_hi hw2 hQ
                            · intro _ hJoinLoop2
                              rw [hkLoop2.eq]
                              unfold exportLoop2K
                              exact export_loop2_wp Γ hNext hWr32 hb hl hLe hLt32
                                hcv_le2m hvals_len hcv_le_max haren_len haren_lt
                                hv19_lo hv19_hi hw1_m hQ hJoinLoop2

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
