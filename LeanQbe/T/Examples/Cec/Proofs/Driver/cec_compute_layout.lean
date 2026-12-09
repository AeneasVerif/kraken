/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_compute_layout
public import LeanQbe.T.Examples.Cec.Src.Driver
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proof for `cec_compute_layout` (`Proofs.Driver.cec_compute_layout`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common

private structure HtLoop where
  htCap : BitVec 32
  k : Nat
  hk4 : 4 ≤ k
  hk28 : k ≤ 28
  heq : htCap.toNat = 2 ^ k

private theorem bv64_align8_4mul_toNat (x : BitVec 32) :
    ((BitVec.setWidth 64 x * 4#64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64).toNat =
      4 * x.toNat + 4 * (x.toNat % 2) := by
  rw [bv64_align8_toNat]
  have hx := x.isLt
  have hn4 : (4#64 : BitVec 64).toNat = 4 := rfl
  have hn7 : (7#64 : BitVec 64).toNat = 7 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, hn4, hn7]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_add_u32_mul {p : BitVec 64} {x : BitVec 32} {c : Nat}
    (hc : c < 2 ^ 32) (_hlt : p.toNat + c * x.toNat < 2 ^ 64) :
    p + BitVec.setWidth 64 x * BitVec.ofNat 64 c = p + BitVec.ofNat 64 (c * x.toNat) := by
  have hx := x.isLt
  have hcx : c * x.toNat < 2 ^ 64 := by
    calc c * x.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
          Nat.mul_le_mul (Nat.le_pred_of_lt hc) (Nat.le_pred_of_lt hx)
      _ < 2 ^ 64 := by decide
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : c < 2 ^ 64),
    Nat.mul_comm x.toNat c, Nat.mod_eq_of_lt hcx]

private theorem bv64_add_nat_toNat {p : BitVec 64} {k : Nat}
    (hlt : p.toNat + k < 2 ^ 64) :
    (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by
  have hltp : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltp, Nat.mod_eq_of_lt hlt]

private theorem bv64_add_u32_mul_toNat {p : BitVec 64} {x : BitVec 32} {c : Nat}
    (hc : c < 2 ^ 32) (hlt : p.toNat + c * x.toNat < 2 ^ 64) :
    (p + BitVec.setWidth 64 x * BitVec.ofNat 64 c).toNat = p.toNat + c * x.toNat := by
  rw [bv64_add_u32_mul hc hlt]
  exact bv64_add_nat_toNat hlt

private theorem bv64_step_mul {p : BitVec 64} {pNat : Nat} (hp : p.toNat = pNat)
    (x : BitVec 32) (c : Nat) (hc : c < 2 ^ 32) (hlt : pNat + c * x.toNat < 2 ^ 64) :
    (p + BitVec.setWidth 64 x * BitVec.ofNat 64 c).toNat = pNat + c * x.toNat := by
  rw [bv64_add_u32_mul_toNat hc (hp ▸ hlt), hp]

private theorem bv64_step_add {p a : BitVec 64} (pNat aNat : Nat)
    (hp : p.toNat = pNat) (ha : a.toNat = aNat) (hlt : pNat + aNat < 2 ^ 64) :
    (p + a).toNat = pNat + aNat := by
  rw [BitVec.toNat_add, hp, ha, Nat.mod_eq_of_lt hlt]

private theorem bv64_lits_toNat {wb we : BitVec 64} {ol nc hc no : BitVec 32} {tLen : Nat}
    (hw : wb.toNat + 240 + tLen = we.toNat)
    (_hol : ol.toNat < cecMaxNodesNat) (_hnc : nc.toNat ≤ 71303168)
    (_hhc : hc.toNat ≤ 268435456) (heven : hc.toNat % 2 = 0) (_hno : no.toNat ≤ cecMaxOutNat)
    (htail : 8 * ol.toNat + 8 * nc.toNat + (4 * ol.toNat + 4 * (ol.toNat % 2)) +
      4 * hc.toNat + 8 * no.toNat + 12 * nc.toNat + 16 + 128 ≤ tLen) :
    let needNat := 8 * ol.toNat + 8 * nc.toNat + (4 * ol.toNat + 4 * (ol.toNat % 2)) +
      4 * hc.toNat + 8 * no.toNat + 12 * nc.toNat + 16
    let pO := wb + 240#64
    let pN := pO + BitVec.setWidth 64 ol * 8#64
    let pS := pN + BitVec.setWidth 64 nc * 8#64
    let aS := (BitVec.setWidth 64 ol * 4#64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
    let aH := (BitVec.setWidth 64 hc * 4#64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
    let pH := pS + aS
    let pOut := pH + aH
    let pN2l := pOut + BitVec.setWidth 64 no * 8#64
    let pL2n := pN2l + BitVec.setWidth 64 nc * 4#64
    let pCone := pL2n + BitVec.setWidth 64 nc * 4#64
    let pLits := pCone + BitVec.setWidth 64 nc * 4#64
    let pDim := pLits + 16#64
    (we - pDim).toNat = tLen - needNat ∧ pDim.toNat = wb.toNat + 240 + needNat := by
  have hwe64 := we.isLt
  have haS := bv64_align8_4mul_toNat ol
  have haH : ((BitVec.setWidth 64 hc * 4#64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64).toNat =
      4 * hc.toNat := by rw [bv64_align8_4mul_toNat hc, heven]; exact Nat.add_zero _
  have h12 : ∀ a b : Nat, a + 4 * b + 4 * b + 4 * b = a + 12 * b := fun _ _ => by omega
  have hMax0 : wb.toNat + 240 +
      (8 * ol.toNat + 8 * nc.toNat + (4 * ol.toNat + 4 * (ol.toNat % 2)) +
        4 * hc.toNat + 8 * no.toNat + 12 * nc.toNat + 16) ≤ we.toNat := by
    rw [← hw]
    exact Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 128) htail) _
  have hMax : wb.toNat + 240 + 8 * ol.toNat + 8 * nc.toNat +
      (4 * ol.toNat + 4 * (ol.toNat % 2)) + 4 * hc.toNat + 8 * no.toNat +
      4 * nc.toNat + 4 * nc.toNat + 4 * nc.toNat + 16 < 2 ^ 64 := by
    have hlt := Nat.lt_of_le_of_lt hMax0 hwe64
    rw [h12]
    simpa only [Nat.add_assoc] using hlt
  have hB9 := Nat.lt_of_le_of_lt (Nat.le_add_right _ 16) hMax
  have hB8 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hB9
  have hB7 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hB8
  have hB6 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hB7
  have hB5 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hB6
  have hB4 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hB5
  have hB3 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hB4
  have hB2 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hB3
  have hB1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hB2
  have ho : (wb + 240#64).toNat = wb.toNat + 240 := bv64_add_nat_toNat hB1
  have hn := bv64_step_mul ho ol 8 (by decide : 8 < 2 ^ 32) hB2
  have hs := bv64_step_mul hn nc 8 (by decide : 8 < 2 ^ 32) hB3
  have hh := bv64_step_add _ _ hs haS hB4
  have hout := bv64_step_add _ _ hh haH hB5
  have hn2l := bv64_step_mul hout no 8 (by decide : 8 < 2 ^ 32) hB6
  have hl2n := bv64_step_mul hn2l nc 4 (by decide : 4 < 2 ^ 32) hB7
  have hcone := bv64_step_mul hl2n nc 4 (by decide : 4 < 2 ^ 32) hB8
  have hlits := bv64_step_mul hcone nc 4 (by decide : 4 < 2 ^ 32) hB9
  have hlits' : ((wb + 240#64 + BitVec.setWidth 64 ol * 8#64 + BitVec.setWidth 64 nc * 8#64 +
      ((BitVec.setWidth 64 ol * 4#64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
      ((BitVec.setWidth 64 hc * 4#64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
      BitVec.setWidth 64 no * 8#64 + BitVec.setWidth 64 nc * 4#64 +
      BitVec.setWidth 64 nc * 4#64 + BitVec.setWidth 64 nc * 4#64).toNat) =
      wb.toNat + 240 + 8 * ol.toNat + 8 * nc.toNat + (4 * ol.toNat + 4 * (ol.toNat % 2)) +
      4 * hc.toNat + 8 * no.toNat + 12 * nc.toNat := by
    rw [hlits, h12]
  have hn16 : (16#64 : BitVec 64).toNat = 16 := rfl
  have hdim := bv64_step_add (wb.toNat + 240 + 8 * ol.toNat + 8 * nc.toNat +
      (4 * ol.toNat + 4 * (ol.toNat % 2)) + 4 * hc.toNat + 8 * no.toNat + 12 * nc.toNat)
      16 hlits' hn16 (by rw [← h12]; exact hMax)
  have hdim' : ((wb + 240#64 + BitVec.setWidth 64 ol * 8#64 + BitVec.setWidth 64 nc * 8#64 +
      ((BitVec.setWidth 64 ol * 4#64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
      ((BitVec.setWidth 64 hc * 4#64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
      BitVec.setWidth 64 no * 8#64 + BitVec.setWidth 64 nc * 4#64 +
      BitVec.setWidth 64 nc * 4#64 + BitVec.setWidth 64 nc * 4#64 + 16#64).toNat) =
      wb.toNat + 240 + (8 * ol.toNat + 8 * nc.toNat + (4 * ol.toNat + 4 * (ol.toNat % 2)) +
      4 * hc.toNat + 8 * no.toNat + 12 * nc.toNat + 16) := by
    rw [hdim]; simp only [Nat.add_assoc]
  refine ⟨?_, hdim'⟩
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hdim']; exact hMax0)), hdim', ← hw]
  exact Nat.add_sub_add_left (wb.toNat + 240) tLen _

private theorem bv64_need_toNat {wb we : BitVec 64} {ol nc hc no : BitVec 32} {tLen : Nat}
    (hw : wb.toNat + 240 + tLen = we.toNat)
    (hol : ol.toNat < cecMaxNodesNat) (hnc : nc.toNat ≤ 71303168)
    (hhc : hc.toNat ≤ 268435456) (heven : hc.toNat % 2 = 0) (hno : no.toNat ≤ cecMaxOutNat)
    (hnlt : ¬ (2 ^ 64 - (wb.toNat + BitVec.toNat (240 : BitVec 64)) % 2 ^ 64 + we.toNat) %
        2 ^ 64 <
      (ol.toNat % 2 ^ 64 * BitVec.toNat (8 : BitVec 64) +
        nc.toNat % 2 ^ 64 * BitVec.toNat (8 : BitVec 64) +
        (BitVec.setWidth 64 ol * 4#64 + 7#64 &&& 18446744073709551608#64).toNat +
        (BitVec.setWidth 64 hc * 4#64 + 7#64 &&& 18446744073709551608#64).toNat +
        no.toNat % 2 ^ 64 * BitVec.toNat (8 : BitVec 64) +
        BitVec.toNat (3 : BitVec 64) *
          (nc.toNat % 2 ^ 64 * BitVec.toNat (4 : BitVec 64) % 2 ^ 64) +
        BitVec.toNat (16 : BitVec 64) + BitVec.toNat (128 : BitVec 64)) % 2 ^ 64) :
    8 * ol.toNat + 8 * nc.toNat + (4 * ol.toNat + 4 * (ol.toNat % 2)) +
      4 * hc.toNat + 8 * no.toNat + 12 * nc.toNat + 16 + 128 ≤ tLen := by
  have hwe64 := we.isLt
  have hwb64 := wb.isLt
  have hol64 := ol.isLt
  have hnc64 := nc.isLt
  have hno64 := no.isLt
  have hcn : cecMaxNodesNat = 67108864 := rfl
  have hco : cecMaxOutNat = 1048576 := rfl
  have haS : (BitVec.setWidth 64 ol * 4#64 + 7#64 &&& 18446744073709551608#64).toNat =
      4 * ol.toNat + 4 * (ol.toNat % 2) :=
    bv64_align8_4mul_toNat ol
  have haH : (BitVec.setWidth 64 hc * 4#64 + 7#64 &&& 18446744073709551608#64).toNat =
      4 * hc.toNat := by
    rw [bv64_align8_4mul_toNat hc, heven]; omega
  have hb240 : wb.toNat + 240 < 2 ^ 64 := by omega
  have h240 : BitVec.toNat (240 : BitVec 64) = 240 := rfl
  have hrem : (2 ^ 64 - (wb.toNat + BitVec.toNat (240 : BitVec 64)) % 2 ^ 64 + we.toNat) %
      2 ^ 64 = tLen := by
    rw [h240, Nat.mod_eq_of_lt hb240]
    have hsum : 2 ^ 64 - (wb.toNat + 240) + we.toNat = 2 ^ 64 + tLen := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have h8 : BitVec.toNat (8 : BitVec 64) = 8 := rfl
  have h3 : BitVec.toNat (3 : BitVec 64) = 3 := rfl
  have h4 : BitVec.toNat (4 : BitVec 64) = 4 := rfl
  have h16 : BitVec.toNat (16 : BitVec 64) = 16 := rfl
  have h128 : BitVec.toNat (128 : BitVec 64) = 128 := rfl
  rw [hrem, haS, haH, h8, h3, h4, h16, h128] at hnlt
  have m1 : ol.toNat % 2 ^ 64 = ol.toNat := Nat.mod_eq_of_lt (by omega)
  have m2 : nc.toNat % 2 ^ 64 = nc.toNat := Nat.mod_eq_of_lt (by omega)
  have m3 : no.toNat % 2 ^ 64 = no.toNat := Nat.mod_eq_of_lt (by omega)
  have m4 : nc.toNat * 4 % 2 ^ 64 = nc.toNat * 4 := Nat.mod_eq_of_lt (by omega)
  rw [m1, m2, m3, m4] at hnlt
  have hsumLt : ol.toNat * 8 + nc.toNat * 8 + (4 * ol.toNat + 4 * (ol.toNat % 2)) +
      4 * hc.toNat + no.toNat * 8 + 3 * (nc.toNat * 4) + 16 + 128 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hsumLt] at hnlt
  clear haS haH hrem h8 h3 h4 h16 h128 m1 m2 m3 m4 hsumLt
  omega

private def layoutMid (s : CecCtxState) (htCap : BitVec 32) : CecCtxState :=
  let pO := s.work_base + 240#64
  let pN := pO + BitVec.setWidth 64 s.orig_len * 8#64
  let pS := pN + BitVec.setWidth 64 s.new_cap * 8#64
  let aS := (BitVec.setWidth 64 s.orig_len * 4#64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
  let aH := (BitVec.setWidth 64 htCap * 4#64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
  let pH := pS + aS
  let pOut := pH + aH
  let pN2l := pOut + BitVec.setWidth 64 s.n_out * 8#64
  let pL2n := pN2l + BitVec.setWidth 64 s.new_cap * 4#64
  let pCone := pL2n + BitVec.setWidth 64 s.new_cap * 4#64
  let pLits := pCone + BitVec.setWidth 64 s.new_cap * 4#64
  { s with
    orig_aig := pO, new_aig := pN, subst := pS, ht := pH,
    out_pairs := pOut, node_to_local := pN2l, local_to_node := pL2n,
    cone_buf := pCone, lits_buf := pLits, ht_cap := htCap }

private theorem cec_layout_mid_collapse (s : CecCtxState) (htCap : BitVec 32) :
    let pO := s.work_base + 240#64
    let pN := pO + BitVec.setWidth 64 s.orig_len * 8#64
    let pS := pN + BitVec.setWidth 64 s.new_cap * 8#64
    let aS := (BitVec.setWidth 64 s.orig_len * 4#64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
    let aH := (BitVec.setWidth 64 htCap * 4#64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
    let pH := pS + aS
    let pOut := pH + aH
    let pN2l := pOut + BitVec.setWidth 64 s.n_out * 8#64
    let pL2n := pN2l + BitVec.setWidth 64 s.new_cap * 4#64
    let pCone := pL2n + BitVec.setWidth 64 s.new_cap * 4#64
    let pLits := pCone + BitVec.setWidth 64 s.new_cap * 4#64
    ((((((((((toCecCtx s).set_ht_cap htCap).set_orig_aig pO).set_new_aig pN).set_subst
      pS).set_ht pH).set_out_pairs pOut).set_node_to_local pN2l).set_local_to_node
      pL2n).set_cone_buf pCone).set_lits_buf pLits =
      toCecCtx (layoutMid s htCap) := by
  simp only [toCecCtx_set_ht_cap, toCecCtx_set_orig_aig, toCecCtx_set_new_aig,
    toCecCtx_set_subst, toCecCtx_set_ht, toCecCtx_set_out_pairs, toCecCtx_set_node_to_local,
    toCecCtx_set_local_to_node, toCecCtx_set_cone_buf, toCecCtx_set_lits_buf]
  rfl

private def layoutCtx (s : CecCtxState) (htCap : BitVec 32) (wDim : BitVec 64) : CecCtxState :=
  let pO := s.work_base + 240#64
  let pN := pO + BitVec.setWidth 64 s.orig_len * 8#64
  let pS := pN + BitVec.setWidth 64 s.new_cap * 8#64
  let aS := (BitVec.setWidth 64 s.orig_len * 4#64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
  let aH := (BitVec.setWidth 64 htCap * 4#64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
  let pH := pS + aS
  let pOut := pH + aH
  let pN2l := pOut + BitVec.setWidth 64 s.n_out * 8#64
  let pL2n := pN2l + BitVec.setWidth 64 s.new_cap * 4#64
  let pCone := pL2n + BitVec.setWidth 64 s.new_cap * 4#64
  let pLits := pCone + BitVec.setWidth 64 s.new_cap * 4#64
  let pDim := pLits + 16#64
  { s with
    orig_aig := pO, new_aig := pN, subst := pS, ht := pH,
    out_pairs := pOut, node_to_local := pN2l, local_to_node := pL2n,
    cone_buf := pCone, lits_buf := pLits, dimacs_buf := pDim,
    sub_work := pDim + wDim, ht_cap := htCap, dimacs_cap := wDim.setWidth 32 }

private theorem cec_layout_finish (s : CecCtxState) (htCap : BitVec 32) (k : Nat)
    (wDim : BitVec 64) (tailBs : List UInt8) (R : Mem 64 → Prop)
    (Q : Post [.bool]) (m' : Mem 64)
    (hQ : ∀ b : CecBufs,
      16 ≤ (layoutCtx s htCap wDim).ht_cap.toNat →
      (layoutCtx s htCap wDim).ht_cap.toNat ≤ 268435456 →
      (∃ k', (layoutCtx s htCap wDim).ht_cap.toNat = 2 ^ k') →
      2 * (layoutCtx s htCap wDim).new_cap.toNat ≤ (layoutCtx s htCap wDim).ht_cap.toNat →
      CecLayoutInv (layoutCtx s htCap wDim) b →
      (cecArenaMem (layoutCtx s htCap wDim) b ⋆ R) m' →
      Q (true, ()) m')
    (hbase : s.work_base.toNat % 8 = 0)
    (htailLen : s.work_base.toNat + cecCtxBytesNat + tailBs.length = s.work_end.toNat)
    (hkok : s.kitten_ok = 0#32)
    (_holLt : s.orig_len.toNat < cecMaxNodesNat)
    (hnewEvenNat : s.new_cap.toNat % 2 = 0)
    (_hnewLe : s.new_cap.toNat ≤ 71303168)
    (_hnoLe : s.n_out.toNat ≤ cecMaxOutNat)
    (hhtLo : 16 ≤ htCap.toNat) (hhtHi : htCap.toNat ≤ 268435456)
    (hhtNat : htCap.toNat = 2 ^ k) (hhtEven : htCap.toNat % 2 = 0)
    (hhtGeNeed : 2 * s.new_cap.toNat ≤ htCap.toNat)
    (hwd64 : 64 ≤ wDim.toNat) (hwdHi : wDim.toNat ≤ cecDimacsBoundNat)
    (hwdMod8 : wDim.toNat % 8 = 0)
    (hwdLtRem : wDim.toNat < tailBs.length -
      (8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
      (4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2)) +
      4 * htCap.toNat + 8 * s.n_out.toNat + 12 * s.new_cap.toNat + 16))
    (hdimEq : (layoutCtx s htCap wDim).dimacs_buf.toNat =
      s.work_base.toNat + 240 + (8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
      (4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2)) +
      4 * htCap.toNat + 8 * s.n_out.toNat + 12 * s.new_cap.toNat + 16))
    (hm' : (Eq ((toCecCtx (layoutCtx s htCap wDim)).toBytes.At s.work_base) ⋆
      bytesMem (s.work_base + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆ R) m') :
    Q (true, ()) m' := by
  have hwEnd := s.work_end.isLt
  have hcb : cecCtxBytesNat = 240 := rfl
  have ht1 : s.work_base.toNat + 240 + tailBs.length = s.work_end.toNat := hcb ▸ htailLen
  have hsubAl := bv64_align8_4mul_toNat s.orig_len
  have hhtAl : ((BitVec.setWidth 64 htCap * 4#64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64).toNat =
      4 * htCap.toNat := by rw [bv64_align8_4mul_toNat htCap, hhtEven]; exact Nat.add_zero _
  let s' := layoutCtx s htCap wDim
  have hwdLt32 : wDim.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hwdHi (by decide : cecDimacsBoundNat < 2 ^ 32)
  have hdimCapNat : s'.dimacs_cap.toNat = wDim.toNat := by
    dsimp only [s', layoutCtx]
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hwdLt32]
  have hpDimNat : s'.dimacs_buf.toNat = s.work_base.toNat + 240 +
      (8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
      (4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2)) +
      4 * htCap.toNat + 8 * s.n_out.toNat + 12 * s.new_cap.toNat + 16) := hdimEq
  have hsubLtEnd : s.work_base.toNat + 240 +
      (8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
      (4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2)) +
      4 * htCap.toNat + 8 * s.n_out.toNat + 12 * s.new_cap.toNat + 16) +
      wDim.toNat < s.work_end.toNat := by
    rw [← ht1, Nat.add_assoc (s.work_base.toNat + 240)]
    refine Nat.add_lt_add_left ?_ _
    exact Nat.add_lt_of_lt_sub' hwdLtRem
  have hMaxAll := Nat.lt_trans hsubLtEnd hwEnd
  have h12 : ∀ a b : Nat, a + 4 * b + 4 * b + 4 * b = a + 12 * b := fun _ _ => by omega
  have hMax : s.work_base.toNat + 240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
      (4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2)) + 4 * htCap.toNat +
      8 * s.n_out.toNat + 4 * s.new_cap.toNat + 4 * s.new_cap.toNat + 4 * s.new_cap.toNat <
      2 ^ 64 := by
    rw [h12]
    have h1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ wDim.toNat) hMaxAll
    have h2 : s.work_base.toNat + 240 +
        (8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
        (4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2)) +
        4 * htCap.toNat + 8 * s.n_out.toNat + 12 * s.new_cap.toNat) < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right _ 16) _) h1
    simpa only [Nat.add_assoc] using h2
  have hB8 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hMax
  have hB7 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hB8
  have hB6 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hB7
  have hB5 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hB6
  have hB4 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hB5
  have hB3 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hB4
  have hB2 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hB3
  have hB1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hB2
  have hpSubWNat : s'.sub_work.toNat = s.work_base.toNat + 240 +
      (8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
      (4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2)) +
      4 * htCap.toNat + 8 * s.n_out.toNat + 12 * s.new_cap.toNat + 16) + wDim.toNat := by
    change (s'.dimacs_buf + wDim).toNat = _
    rw [BitVec.toNat_add, hpDimNat, Nat.mod_eq_of_lt hMaxAll]
  have hpO : s'.orig_aig.toNat = s.work_base.toNat + 240 :=
    @bv64_add_nat_toNat s.work_base 240 hB1
  have hltN : s'.orig_aig.toNat + 8 * s.orig_len.toNat < 2 ^ 64 := by rw [hpO]; exact hB2
  have hpN : s'.new_aig.toNat = s'.orig_aig.toNat + 8 * s.orig_len.toNat :=
    @bv64_add_u32_mul_toNat s'.orig_aig s.orig_len 8 (by decide) hltN
  have hltS : s'.new_aig.toNat + 8 * s.new_cap.toNat < 2 ^ 64 := by rw [hpN, hpO]; exact hB3
  have hpS : s'.subst.toNat = s'.new_aig.toNat + 8 * s.new_cap.toNat :=
    @bv64_add_u32_mul_toNat s'.new_aig s.new_cap 8 (by decide) hltS
  have hltH : s'.subst.toNat + (4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2)) < 2 ^ 64 := by
    rw [hpS, hpN, hpO]; exact hB4
  have hpH : s'.ht.toNat = s'.subst.toNat +
      (4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2)) := by
    change (s'.subst + _).toNat = _
    rw [BitVec.toNat_add, hsubAl, Nat.mod_eq_of_lt hltH]
  have hltOut : s'.ht.toNat + 4 * htCap.toNat < 2 ^ 64 := by rw [hpH, hpS, hpN, hpO]; exact hB5
  have hpOut : s'.out_pairs.toNat = s'.ht.toNat + 4 * htCap.toNat := by
    change (s'.ht + _).toNat = _
    rw [BitVec.toNat_add, hhtAl, Nat.mod_eq_of_lt hltOut]
  have hltN2l : s'.out_pairs.toNat + 8 * s.n_out.toNat < 2 ^ 64 := by
    rw [hpOut, hpH, hpS, hpN, hpO]; exact hB6
  have hpN2l : s'.node_to_local.toNat = s'.out_pairs.toNat + 8 * s.n_out.toNat :=
    @bv64_add_u32_mul_toNat s'.out_pairs s.n_out 8 (by decide) hltN2l
  have hltL2n : s'.node_to_local.toNat + 4 * s.new_cap.toNat < 2 ^ 64 := by
    rw [hpN2l, hpOut, hpH, hpS, hpN, hpO]; exact hB7
  have hpL2n : s'.local_to_node.toNat = s'.node_to_local.toNat + 4 * s.new_cap.toNat :=
    @bv64_add_u32_mul_toNat s'.node_to_local s.new_cap 4 (by decide) hltL2n
  have hltCone : s'.local_to_node.toNat + 4 * s.new_cap.toNat < 2 ^ 64 := by
    rw [hpL2n, hpN2l, hpOut, hpH, hpS, hpN, hpO]; exact hB8
  have hpCone : s'.cone_buf.toNat = s'.local_to_node.toNat + 4 * s.new_cap.toNat :=
    @bv64_add_u32_mul_toNat s'.local_to_node s.new_cap 4 (by decide) hltCone
  have hltLits : s'.cone_buf.toNat + 4 * s.new_cap.toNat < 2 ^ 64 := by
    rw [hpCone, hpL2n, hpN2l, hpOut, hpH, hpS, hpN, hpO]; exact hMax
  have hpLits : s'.lits_buf.toNat = s'.cone_buf.toNat + 4 * s.new_cap.toNat :=
    @bv64_add_u32_mul_toNat s'.cone_buf s.new_cap 4 (by decide) hltLits
  have heqH : s'.ht = s'.subst +
      BitVec.ofNat 64 (4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2)) := by
    change s'.subst + _ = _
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [hsubAl, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hltH)).symm
  have heqOut : s'.out_pairs = s'.ht + BitVec.ofNat 64 (4 * htCap.toNat) := by
    change s'.ht + _ = _
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [hhtAl, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hltOut)).symm
  have heqSubW : s'.sub_work = s'.dimacs_buf + BitVec.ofNat 64 s'.dimacs_cap.toNat := by
    change s'.dimacs_buf + _ = _
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [hdimCapNat, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt wDim.isLt).symm
  have hsubWNat : s'.sub_work.toNat = s'.work_base.toNat + cecCtxBytesNat +
      8 * s'.orig_len.toNat + 8 * s'.new_cap.toNat + 4 * s'.orig_len.toNat +
      4 * (s'.orig_len.toNat % 2) + 4 * s'.ht_cap.toNat + 8 * s'.n_out.toNat +
      12 * s'.new_cap.toNat + 16 + s'.dimacs_cap.toNat := by
    change _ = s.work_base.toNat + cecCtxBytesNat + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
      4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2) + 4 * htCap.toNat +
      8 * s.n_out.toNat + 12 * s.new_cap.toNat + 16 + s'.dimacs_cap.toNat
    rw [hpSubWNat, hdimCapNat, hcb]; simp only [Nat.add_assoc]
  have hsubWLt : s'.sub_work.toNat < s'.work_end.toNat := by
    change s'.sub_work.toNat < s.work_end.toNat
    rw [hpSubWNat]; exact hsubLtEnd
  have hmCtx : (cecCtxMem s'.work_base s' ⋆
      bytesMem (s'.work_base + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆ R) m' := by
    change (cecCtxMem s.work_base s' ⋆
      bytesMem (s.work_base + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆ R) m'
    rw [cecCtxMem_eq_At]
    exact hm'
  obtain ⟨b, hlay, harena⟩ := cecArenaMem_of_raw_tail (s := s')
    hbase hnewEvenNat hhtEven (by rw [hdimCapNat]; exact hwdMod8) hkok
    (by rw [hdimCapNat]; exact hwd64) (by rw [hdimCapNat]; exact hwdHi) rfl
    (@bv64_add_u32_mul s'.orig_aig s.orig_len 8 (by decide) hltN)
    (@bv64_add_u32_mul s'.new_aig s.new_cap 8 (by decide) hltS)
    heqH heqOut
    (@bv64_add_u32_mul s'.out_pairs s.n_out 8 (by decide) hltN2l)
    (@bv64_add_u32_mul s'.node_to_local s.new_cap 4 (by decide) hltL2n)
    (@bv64_add_u32_mul s'.local_to_node s.new_cap 4 (by decide) hltCone)
    (@bv64_add_u32_mul s'.cone_buf s.new_cap 4 (by decide) hltLits)
    rfl heqSubW hsubWNat hsubWLt htailLen hmCtx
  exact hQ b hhtLo hhtHi ⟨k, hhtNat⟩ hhtGeNeed hlay harena

private theorem cl_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem cl_align_props {x y : Nat} (h1 : 64 ≤ x) (h2 : x ≤ 268435456) (h3 : x < y) :
    64 ≤ (x / 8) * 8 ∧ (x / 8) * 8 ≤ 268435456 ∧ (x / 8) * 8 < y ∧ ((x / 8) * 8) % 8 = 0 := by
  omega

private theorem cl_sub_524288 {r : Nat} (h : 524288 + 65536 ≤ r) :
    64 ≤ r - 524288 ∧ r - 524288 < r := by omega

private theorem cl_div2_ge64 {r : Nat} (h : 128 ≤ r) : 64 ≤ r / 2 ∧ r / 2 < r := by omega

private theorem cl_need_lt {nc : BitVec 32} (h : nc.toNat ≤ 71303168) :
    (2#32 * nc).toNat < 268435456 := by
  rw [BitVec.toNat_mul]; simp; omega

private theorem cl_mul2_toNat {nc : BitVec 32} (h : nc.toNat ≤ 71303168) :
    (2#32 * nc).toNat = 2 * nc.toNat := by
  rw [BitVec.toNat_mul]; simp; omega

private theorem cl_ht_step {k : Nat} (hk4 : 4 ≤ k) (hklt : k < 28) :
    4 ≤ k + 1 ∧ k + 1 ≤ 28 ∧ 28 - (k + 1) < 28 - k := by omega

private theorem cl_ht_mul2_lt {ht k : Nat} (heq : ht = 2 ^ k) (hklt : k < 28) :
    ht * 2 < 2 ^ 32 := by
  rw [heq, ← Nat.pow_succ]
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hklt
  omega

private theorem cl_base240_absurd {wb we tLen : Nat} (hwe : we < 2 ^ 64)
    (htail : wb + 240 + tLen = we) (hlt : we < (wb + 240) % 2 ^ 64) : False := by
  rw [Nat.mod_eq_of_lt (by omega)] at hlt; omega

private theorem cl_even_of_mod2_eq0 {a n : Nat} (h : a * 2 = n) : n % 2 = 0 := by omega

private theorem cl_pow2_even {n k : Nat} (hk4 : 4 ≤ k) (hn : n = 2 ^ k) : n % 2 = 0 := by
  rw [hn]
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [hk', Nat.pow_succ]; omega

private theorem cl_ge_of_not_lt {a b : Nat} (h : ¬ b < a) : a ≤ b := Nat.le_of_not_lt h

private theorem cl_wd_bounds {nc : BitVec 32} (h1 : nc.toNat ≤ 71303168)
    (hlt : ¬ BitVec.toNat (268435456 : BitVec 64) <
      (BitVec.toNat (128 : BitVec 64) * (nc.toNat % 2 ^ 64) +
      BitVec.toNat (128 : BitVec 64)) % 2 ^ 64) :
    128 ≤ (128 * BitVec.setWidth 64 nc + 128).toNat ∧
      (128 * BitVec.setWidth 64 nc + 128).toNat ≤ 268435456 := by
  have h2 := nc.isLt
  have hm1 : nc.toNat % 2 ^ 64 = nc.toNat := Nat.mod_eq_of_lt (by omega)
  have hm2 : (BitVec.toNat (128 : BitVec 64) * (nc.toNat % 2 ^ 64) +
      BitVec.toNat (128 : BitVec 64)) % 2 ^ 64 = 128 * nc.toNat + 128 := by
    rw [hm1]; exact Nat.mod_eq_of_lt (by change 128 * nc.toNat + 128 < 2 ^ 64; omega)
  rw [hm2] at hlt
  change ¬ 268435456 < 128 * nc.toNat + 128 at hlt
  have hwd0 : (128 * BitVec.setWidth 64 nc + 128).toNat = 128 * nc.toNat + 128 := by
    change (128#64 * BitVec.setWidth 64 nc + 128#64).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, hm1]
    have h128 : (128#64 : BitVec 64).toNat = 128 := rfl
    rw [h128, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hwd0]; omega

private theorem cec_layout_fin_collapse (s : CecCtxState) (htCap : BitVec 32)
    (wDim : BitVec 64) :
    let pDim := (layoutMid s htCap).lits_buf + 16#64
    (((toCecCtx (layoutMid s htCap)).set_dimacs_buf pDim).set_dimacs_cap
      (wDim.setWidth 32)).set_sub_work (pDim + wDim) =
      toCecCtx (layoutCtx s htCap wDim) := by
  simp only [toCecCtx_set_dimacs_buf, toCecCtx_set_dimacs_cap, toCecCtx_set_sub_work]
  rfl

private theorem cec_layout_j1_wp (Γ : Env) (s : CecCtxState) (htCap : BitVec 32) (k : Nat)
    (wd pDim : BitVec 64) (tailBs : List UInt8) (R : Mem 64 → Prop) (mMid : Mem 64)
    (Q : Post [.bool]) (X : Sym → ∀ as, Tup Val as → Mem 64 → Prop)
    (hQ : ∀ ok s' b m',
      (if ok = true then
        s' = { s with
          orig_aig := s'.orig_aig, new_aig := s'.new_aig, subst := s'.subst, ht := s'.ht,
          out_pairs := s'.out_pairs, node_to_local := s'.node_to_local,
          local_to_node := s'.local_to_node, cone_buf := s'.cone_buf, lits_buf := s'.lits_buf,
          dimacs_buf := s'.dimacs_buf, sub_work := s'.sub_work, ht_cap := s'.ht_cap,
          dimacs_cap := s'.dimacs_cap } ∧
        16 ≤ s'.ht_cap.toNat ∧ s'.ht_cap.toNat ≤ 268435456 ∧
        (∃ k', s'.ht_cap.toNat = 2 ^ k') ∧ 2 * s'.new_cap.toNat ≤ s'.ht_cap.toNat ∧
        CecLayoutInv s' b ∧ (cecArenaMem s' b ⋆ R) m'
      else
        s' = { s with ht_cap := s'.ht_cap } ∧
        (cecCtxMem s.work_base s' ⋆
          bytesMem (s.work_base + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆ R) m') →
      Q (ok, ()) m')
    (hbase : s.work_base.toNat % 8 = 0)
    (htailLen : s.work_base.toNat + cecCtxBytesNat + tailBs.length = s.work_end.toNat)
    (hkok : s.kitten_ok = 0#32)
    (_holLt : s.orig_len.toNat < cecMaxNodesNat)
    (hnewEvenNat : s.new_cap.toNat % 2 = 0)
    (_hnewLe : s.new_cap.toNat ≤ 71303168)
    (_hnoLe : s.n_out.toNat ≤ cecMaxOutNat)
    (hhtLo : 16 ≤ htCap.toNat) (hhtHi : htCap.toNat ≤ 268435456)
    (hhtNat : htCap.toNat = 2 ^ k) (hhtEven : htCap.toNat % 2 = 0)
    (hhtGeNeed : 2 * s.new_cap.toNat ≤ htCap.toNat)
    (hwd : 128 ≤ wd.toNat ∧ wd.toNat ≤ 268435456)
    (htailGe :
      8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
        (4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2)) +
        4 * htCap.toNat + 8 * s.n_out.toNat + 12 * s.new_cap.toNat + 16 + 128 ≤ tailBs.length)
    (hpDimDef : pDim = (layoutMid s htCap).lits_buf + 16#64)
    (hremEq : (s.work_end - pDim).toNat = tailBs.length -
      (8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
        (4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2)) +
        4 * htCap.toNat + 8 * s.n_out.toNat + 12 * s.new_cap.toNat + 16))
    (hdimEq : pDim.toNat = s.work_base.toNat + 240 +
      (8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
        (4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2)) +
        4 * htCap.toNat + 8 * s.n_out.toNat + 12 * s.new_cap.toNat + 16))
    (hmMid : (Eq ((toCecCtx (layoutMid s htCap)).toBytes.At s.work_base) ⋆
      (bytesMem (s.work_base + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆ R)) mMid) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1#32, ())⟩
        fun p =>
        Expr.let_ ⟨OpCode.lshr i64, (Arg.var (s.work_end - pDim), Arg.var p.fst, ())⟩ fun p =>
          Expr.group (sig := [[i64]]) (fun (_, ()) => Blocks.cons (fun (p, ()) =>
            Expr.group (sig := [[i64]]) (fun (_, ()) => Blocks.cons (fun (p, ()) =>
              Expr.let_ ⟨OpCode.and i64, (Arg.var p, Arg.imm 18446744073709551608#64, ())⟩ fun p =>
              Expr.let_ ⟨OpCode.cmp .ult i64, (Arg.var p.fst, Arg.imm 64#64, ())⟩ fun p_1 =>
              Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm false, ()))
                (Expr.let_ ⟨OpCode.cmp .ule i64,
                    (Arg.var (s.work_end - pDim), Arg.var p.fst, ())⟩ fun p_2 =>
                Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm false, ()))
                  (Expr.let_ ⟨OpCode.add i64, (Arg.var s.work_base, Arg.imm 136#64, ())⟩ fun p_3 =>
                  Expr.store (t := i64) (Arg.var pDim) (Arg.var p_3.fst)
                    (Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p.fst, ())⟩ fun p_4 =>
                    Expr.let_ ⟨OpCode.add i64, (Arg.var s.work_base, Arg.imm 220#64, ())⟩ fun p_5 =>
                    Expr.store (t := i32) (Arg.var p_4.fst) (Arg.var p_5.fst)
                      (Expr.let_ ⟨OpCode.add i64, (Arg.var pDim, Arg.var p.fst, ())⟩ fun p =>
                      Expr.let_ ⟨OpCode.add i64, (Arg.var s.work_base, Arg.imm 144#64, ())⟩
                          fun p_6 =>
                      Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_6.fst)
                        (Expr.ret (Arg.imm true, ()))))))) Blocks.nil)
            fun (J2, ()) => Expr.let_ ⟨OpCode.cmp .ugt i64, (Arg.var wd, Arg.var p, ())⟩ fun p_1 =>
              Expr.jnz (Arg.var p_1.fst) (Expr.jump J2 (Arg.var p, ()))
                (Expr.jump J2 (Arg.var wd, ()))) Blocks.nil)
          fun (J1, ()) => Expr.let_ ⟨OpCode.add i64,
              (Arg.imm 524288#64, Arg.imm 65536#64, ())⟩ fun p_1 =>
            Expr.let_ ⟨OpCode.cmp .uge i64,
                (Arg.var (s.work_end - pDim), Arg.var p_1.fst, ())⟩ fun p_2 =>
            Expr.jnz (Arg.var p_2.fst)
              (Expr.let_ ⟨OpCode.sub i64,
                  (Arg.var (s.work_end - pDim), Arg.imm 524288#64, ())⟩ fun p =>
                Expr.jump J1 (Arg.var p.fst, ()))
              (Expr.jump J1 (Arg.var p.fst, ()))) mMid := by
  let needNat := 8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
    (4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2)) +
    4 * htCap.toNat + 8 * s.n_out.toNat + 12 * s.new_cap.toNat + 16
  have hRemGe128 : 128 ≤ tailBs.length - needNat := Nat.le_sub_of_add_le' htailGe
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_state_pure (ts := [i64]) (proj := fun md : BitVec 64 => (md, ()))
          (Inv := fun md => 64 ≤ md.toNat ∧ md.toNat < tailBs.length - needNat) ?_ ?_
        · intro J2 md hmd
          rw [Blocks.get_here]; dsimp only
          refine wp_join_state_pure (ts := [i64]) (proj := fun wd2 : BitVec 64 => (wd2, ()))
            (Inv := fun wd2 => 64 ≤ wd2.toNat ∧ wd2.toNat ≤ 268435456 ∧
              wd2.toNat < tailBs.length - needNat) ?_ ?_
          · intro J3 wd2 hwd2
            rw [Blocks.get_here]; dsimp only
            have hAl := cl_align_props hwd2.1 hwd2.2.1 hwd2.2.2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hlt : (wd2 &&& 0xFFFFFFFFFFFFFFF8#64).toNat < 64 := by assumption
                  rw [bv64_align8_toNat] at hlt
                  exact False.elim (Nat.not_lt.mpr hAl.1 hlt)
              · ftactic =>
                  have hle : (s.work_end - pDim).toNat ≤
                      (wd2 &&& 0xFFFFFFFFFFFFFFF8#64).toNat := by assumption
                  rw [hremEq, bv64_align8_toNat] at hle
                  exact False.elim (Nat.not_lt.mpr hle hAl.2.2.1)
              · ftactic =>
                  have hwdAl := bv64_align8_toNat wd2
                  have hwd64 : 64 ≤ (wd2 &&& 0xFFFFFFFFFFFFFFF8#64).toNat := hwdAl ▸ hAl.1
                  have hwdLtRem : (wd2 &&& 0xFFFFFFFFFFFFFFF8#64).toNat <
                      tailBs.length - needNat := hwdAl ▸ hAl.2.2.1
                  have hwdHi : (wd2 &&& 0xFFFFFFFFFFFFFFF8#64).toNat ≤ cecDimacsBoundNat :=
                    hwdAl ▸ hAl.2.1
                  have hwdMod8 : (wd2 &&& 0xFFFFFFFFFFFFFFF8#64).toNat % 8 = 0 := hwdAl ▸ hAl.2.2.2
                  let wDim := wd2 &&& 0xFFFFFFFFFFFFFFF8#64
                  refine cec_layout_finish s htCap k wDim tailBs R Q _
                    (fun b h1 h2 h3 h4 h5 h6 => hQ true (layoutCtx s htCap wDim)
                      b _ ⟨rfl, h1, h2, h3, h4, h5, h6⟩)
                    hbase htailLen hkok _holLt hnewEvenNat _hnewLe _hnoLe hhtLo
                    hhtHi hhtNat hhtEven hhtGeNeed hwd64 hwdHi hwdMod8 hwdLtRem
                    (by change ((layoutMid s htCap).lits_buf + 16#64).toNat = _
                        rw [← hpDimDef]; exact hdimEq) ?_
                  rw [← cec_layout_fin_collapse s htCap wDim, ← hpDimDef]
                  exact cl_sep_of_eq ‹_› (by ac_rfl)
          · intro J3 hJ3
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hgt : md.toNat < wd.toNat := by assumption
                  exact ⟨hmd.1, Nat.le_trans (Nat.le_of_lt hgt) hwd.2, hmd.2⟩
              · ftactic =>
                  have hle : ¬ md.toNat < wd.toNat := by assumption
                  exact ⟨Nat.le_trans (by decide : 64 ≤ 128) hwd.1, hwd.2,
                    Nat.lt_of_le_of_lt (Nat.not_lt.mp hle) hmd.2⟩
        · intro J2 hJ2
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hge : (524288 + 65536) % 2 ^ 64 ≤
                    (2 ^ 64 - pDim.toNat + s.work_end.toNat) % 2 ^ 64 := by assumption
                rw [← BitVec.toNat_sub, hremEq,
                  Nat.mod_eq_of_lt (by decide : 524288 + 65536 < 2 ^ 64)] at hge
                have hsub : ((s.work_end - pDim) - 524288#64).toNat =
                    tailBs.length - needNat - 524288 := by
                  have hle5 : (524288#64 : BitVec 64) ≤ s.work_end - pDim :=
                    BitVec.le_def.mpr (by
                      rw [hremEq, show (524288#64 : BitVec 64).toNat = 524288 from rfl]
                      exact Nat.le_trans (by decide : 524288 ≤ 524288 + 65536) hge)
                  rw [BitVec.toNat_sub_of_le hle5, hremEq]
                  rfl
                rw [hsub]
                exact cl_sub_524288 hge
            · ftactic =>
                have hlshr : ∀ x : BitVec 64,
                    (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
                  intro x
                  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                change 64 ≤ ((s.work_end - pDim) >>> (1 : Nat)).toNat ∧
                  ((s.work_end - pDim) >>> (1 : Nat)).toNat < tailBs.length - needNat
                rw [hlshr, hremEq]
                exact cl_div2_ge64 hRemGe128

/-- WP soundness proof for `cec_compute_layout`. -/
public theorem cec_compute_layout_wp (Γ : Env) :
    ∀ xs m Q X, cecComputeLayoutSpec xs m Q X →
      Func.wp Γ cec_compute_layout_body xs m Q X := by
  rintro ⟨cxPtr, ⟨⟩⟩ m Q X ⟨s, tailBs, R, hcx, hbase, htailLen, hkok, horig, hnewEven, hnewCap,
    hout, hm, hQ⟩
  subst hcx
  have hnewLe : s.new_cap.toNat ≤ 71303168 := by
    have h1 := hnewCap; unfold cecMaxNodesNat cecMaxOutNat at h1; exact h1
  have hneedLt : (2#32 * s.new_cap).toNat < 268435456 := cl_need_lt hnewLe
  rw [cecCtxMem_eq_At] at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_while_state_pure (ts := [i32]) (proj := fun st : HtLoop => (st.htCap, ()))
          (μ := fun st => 28 - st.k) (Inv := fun _ => True) ?_ ?_
        · intro J hJ
          sym =>
            fsteps
            ftactic =>
              exact hJ ⟨16#32, 4, by decide, by decide, by decide⟩ trivial
        · rintro J st _ ih
          dsimp only
          rw [Blocks.get_here]
          dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hltNeed : st.htCap.toNat < (2#32 * s.new_cap).toNat := by assumption
                have hc2 : st.htCap.toNat < 2 ^ 28 := Nat.lt_trans hltNeed hneedLt
                have hklt : st.k < 28 := by
                  have hp : 2 ^ st.k < 2 ^ 28 := st.heq ▸ hc2
                  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hp
                have hmul : (st.htCap * 2#32).toNat = 2 ^ (st.k + 1) := by
                  rw [BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl,
                    Nat.mod_eq_of_lt (cl_ht_mul2_lt st.heq hklt), st.heq, Nat.pow_succ]
                have ⟨hk4', hk28', hdec⟩ := cl_ht_step st.hk4 hklt
                exact ih ⟨st.htCap * 2#32, st.k + 1, hk4', hk28', hmul⟩ hdec trivial
            · ftactic =>
                have hcLt : s.work_end.toNat < (s.work_base + 240#64).toNat := by assumption
                rw [BitVec.toNat_add, show (240#64 : BitVec 64).toNat = 240 from rfl] at hcLt
                exact False.elim (cl_base240_absurd s.work_end.isLt htailLen hcLt)
            · ftactic =>
                simp only [toCecCtx_set_ht_cap, ← cecCtxMem_eq_At] at *
                refine hQ false { s with ht_cap := st.htCap }
                  ⟨[], [], [], [], [], [], [], [], [], [], []⟩ _ ⟨rfl, ?_⟩
                exact cl_sep_of_eq ‹_› (by ac_rfl)
            · ftactic =>
                refine wp_join_state_pure (ts := [i64])
                  (proj := fun wd : BitVec 64 => (wd, ()))
                  (Inv := fun wd => 128 ≤ wd.toNat ∧ wd.toNat ≤ 268435456) ?_ ?_
                · intro J1 wd hwd
                  dsimp only
                  rw [Blocks.get_here]
                  dsimp only
                  have hnewEvenNat : s.new_cap.toNat % 2 = 0 := cl_even_of_mod2_eq0 hnewEven
                  have hhtNat : st.htCap.toNat = 2 ^ st.k := st.heq
                  have hhtEven : st.htCap.toNat % 2 = 0 := cl_pow2_even st.hk4 hhtNat
                  have hhtLo : 16 ≤ st.htCap.toNat := by
                    rw [hhtNat]
                    exact Nat.le_trans (by decide : 16 ≤ 2 ^ 4)
                      (Nat.pow_le_pow_right (by decide) st.hk4)
                  have hhtHi : st.htCap.toNat ≤ 268435456 := by
                    rw [hhtNat]
                    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) st.hk28) (by decide)
                  have hhtGeNeed : 2 * s.new_cap.toNat ≤ st.htCap.toNat := by
                    have hnlt : ¬ st.htCap.toNat < (2#32 * s.new_cap).toNat := by assumption
                    rw [cl_mul2_toNat hnewLe] at hnlt
                    exact cl_ge_of_not_lt hnlt
                  let needNat : Nat :=
                    8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
                    (4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2)) +
                    4 * st.htCap.toNat + 8 * s.n_out.toNat +
                    12 * s.new_cap.toNat + 16
                  have hcb : cecCtxBytesNat = 240 := rfl
                  have hw240 : s.work_base.toNat + 240 + tailBs.length = s.work_end.toNat := by
                    rw [← hcb]; exact htailLen
                  have htailGe : needNat + 128 ≤ tailBs.length :=
                    bv64_need_toNat hw240 horig.2 hnewLe hhtHi hhtEven hout.2 (by assumption)
                  obtain ⟨hremEq, hdimEq⟩ := bv64_lits_toNat hw240 horig.2 hnewLe
                    hhtHi hhtEven hout.2 htailGe
                  let pDim := s.work_base + 240#64 + BitVec.setWidth 64 s.orig_len * 8#64 +
                    BitVec.setWidth 64 s.new_cap * 8#64 +
                    ((BitVec.setWidth 64 s.orig_len * 4#64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
                    ((BitVec.setWidth 64 st.htCap * 4#64 + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) +
                    BitVec.setWidth 64 s.n_out * 8#64 + BitVec.setWidth 64 s.new_cap * 4#64 +
                    BitVec.setWidth 64 s.new_cap * 4#64 + BitVec.setWidth 64 s.new_cap * 4#64 +
                    16#64
                  refine cec_layout_j1_wp Γ s st.htCap st.k wd pDim tailBs R _ Q X hQ
                    hbase htailLen hkok horig.2 hnewEvenNat hnewLe hout.2 hhtLo hhtHi
                    hhtNat hhtEven hhtGeNeed hwd htailGe rfl hremEq hdimEq ?_
                  rw [← cec_layout_mid_collapse s st.htCap]
                  assumption
                · intro J1 hJ1
                  sym =>
                    fsteps_nogrp
                    · ftactic => decide
                    · ftactic => exact cl_wd_bounds hnewLe (by assumption)

end LeanQbe.T.Examples.Cec.Proofs.Driver
