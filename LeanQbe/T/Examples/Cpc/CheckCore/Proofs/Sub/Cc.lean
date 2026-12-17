/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit

/-!
# Congruence Closure (`CC01`) Helper & Dispatcher WP Proofs (`Cpc.CheckCore.Proofs.Sub.Cc`)

FrameCalc WP proofs (`<= std3`, `set_option framecalc.check true`) for the 10 `CC01` and shared
auxiliary helpers in `Cpc.CheckCore.Src.SubCcLfk`:

1. `cpc_aux_rd32_wp` (`cpcAuxRd32Spec`)
2. `cpc_aux_rd64_wp` (`cpcAuxRd64Spec`)
3. `cpc_cert_aux_off_wp` (`cpcCertAuxOffSpec`)
4. `cpc_node_lit_base_wp` (`cpcNodeLitBaseSpec`)
5. `cpc_node_lit_bound_wp` (`cpcNodeLitBoundSpec`)
6. `cpc_sym_addr_wp` (`cpcSymAddrSpec`)
7. `cpc_eq_matches_wp` (`cpcEqMatchesSpec`)
8. `cpc_lit_justifies_eq_wp` (`cpcLitJustifiesEqSpec`)
9. `cpc_justify_eq_wp` (`cpcJustifyEqSpec`)
10. `cpc_check_sub_cc_wp` (`cpcCheckSubCcSpec`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC CpcWpKit

/-! ## 1. Bit-Packing, Arithmetic Micro-Helpers, & Header Layout Helpers -/
private theorem len_le_2_64 {p : BitVec 64} {n : Nat} (h : p.toNat + n < 2 ^ 64) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n p.toNat) h)
private theorem bv64_add_le {a b : BitVec 64} {A B : Nat}
    (ha : a.toNat ≤ A) (hb : b.toNat ≤ B) (h : A + B < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat :=
  (BitVec.toNat_add a b).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add ha hb) h))
private theorem bv64_shl1_le {x : BitVec 64} {M : Nat}
    (hx : x.toNat ≤ M) (h : 2 * M < 2 ^ 64) :
    (x <<< (1 : Val i64)).toNat = 2 * x.toNat :=
  cpc_bv64_shl1_toNat (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hx) h)
private theorem bv64_shl2_le {x : BitVec 64} {M : Nat}
    (hx : x.toNat ≤ M) (h : 4 * M < 2 ^ 64) :
    (x <<< (2 : Val i64)).toNat = 4 * x.toNat :=
  cpc_bv64_shl2_toNat (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hx) h)
private theorem bv32_succ_toNat {i : BitVec 32} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 32) :
    (i + 1#32).toNat = i.toNat + 1 :=
  (BitVec.toNat_add i 1#32).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi hn))
private theorem mul4_div4_add {s p : Nat} (h4 : s % 4 = 0) : s + 4 * p = 4 * (s / 4 + p) := by
  have h := Nat.div_add_mod s 4; rw [h4, Nat.add_zero] at h; rw [Nat.mul_add, h]
private theorem mul_add_lt_mul {k n r c : Nat} (hk : k < n) (hr : r < c) :
    c * k + r < c * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr (c * k))
    (Nat.mul_succ c k ▸ Nat.mul_le_mul_left c hk)
private theorem align8_le_add7 (n : Nat) : Wire.align8 n ≤ n + 7 := Nat.div_mul_le_self (n + 7) 8
private theorem mod32_64 {x : Nat} (hx : x < 2 ^ 32) : x % 2 ^ 32 % 2 ^ 64 = x := by
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))]
private theorem sub_mod64_of_le {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 64) :
    (2 ^ 64 - a + b) % 2 ^ 64 = b - a := by
  rw [← Nat.sub_add_comm (Nat.le_of_lt (Nat.lt_of_le_of_lt hab hb)), Nat.add_sub_assoc hab,
    Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le b a) hb)]
private theorem bv64_shl3_mod8 (x : BitVec 64) : (x <<< (3 : BitVec 64)).toNat % 8 = 0 := by
  change (x <<< (3 : Nat)).toNat % 8 = 0
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.mul_mod_left]
private theorem hdr_poolOff_lt38 {a b c : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hc : c < 2 ^ 32) : 64 + 16 * (a + b + c) < 2 ^ 38 :=
  Nat.lt_trans (Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add (Nat.add_lt_add ha hb) hc) (by decide)) 64)
    (by decide)
private theorem bv64_or_shl_eq_add {a c : BitVec 64} {k : Nat}
    (_hk : k < 64) (ha : a.toNat < 2 ^ k) :
    a ||| (c <<< k) = a + (c <<< k) := by
  have hand : (a &&& (c <<< k)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi64
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]; by_cases hik : i < k
    · rw [BitVec.getLsbD_shiftLeft]; simp [hik]
    · have haBit : a.getLsbD i = false := by
        change a.toNat.testBit i = false
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hik)))
      rw [haBit, Bool.false_and]
  exact (BitVec.add_eq_or_of_and_eq_zero _ _ hand).symm
private theorem pack_u8x4_eq_ofNat {x0 x1 x2 x3 : Nat}
    (h0 : x0 < 256) (h1 : x1 < 256) (h2 : x2 < 256) (h3 : x3 < 256) :
    BitVec.setWidth 64 (BitVec.ofNat 32 x0) |||
      (BitVec.setWidth 64 (BitVec.ofNat 32 x1) <<< (8 : Nat)) |||
      (BitVec.setWidth 64 (BitVec.ofNat 32 x2) <<< (16 : Nat)) |||
      (BitVec.setWidth 64 (BitVec.ofNat 32 x3) <<< (24 : Nat)) =
      BitVec.ofNat 64 (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3) := by
  have hv : ∀ {x : Nat}, x < 256 → (BitVec.setWidth 64 (BitVec.ofNat 32 x)).toNat = x := by
    intro x hx
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))]
  have hs : ∀ {x k : Nat}, x < 256 → k ≤ 24 →
      (BitVec.setWidth 64 (BitVec.ofNat 32 x) <<< k).toNat = 2 ^ k * x := by
    intro x k hx hk
    have hlt : x * 2 ^ k < 2 ^ 64 := Nat.lt_trans
      (Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos k))
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_right (by decide) hk))
        (by decide))
    rw [BitVec.toNat_shiftLeft, hv hx, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt, Nat.mul_comm]
  have hstep : ∀ {a x M : Nat}, a < M → x < 256 → a + M * x < M * 256 := fun ha hx =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha _)
      (by rw [Nat.add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hx)
  have hs1 := hs h1 (k := 8) (by decide); have hs2 := hs h2 (k := 16) (by decide)
  have hs3 := hs h3 (k := 24) (by decide)
  have hb1 : x0 + 256 * x1 < 2 ^ 16 := hstep h0 h1
  have hb2 : x0 + 256 * x1 + 65536 * x2 < 2 ^ 24 := hstep hb1 h2
  have hb3 : x0 + 256 * x1 + 65536 * x2 + 16777216 * x3 < 2 ^ 32 := hstep hb2 h3
  have he1 := bv64_or_shl_eq_add (a := BitVec.setWidth 64 (BitVec.ofNat 32 x0))
    (c := BitVec.setWidth 64 (BitVec.ofNat 32 x1)) (k := 8) (by decide) (by rw [hv h0]; exact h0)
  have ha01 : (BitVec.setWidth 64 (BitVec.ofNat 32 x0) +
      (BitVec.setWidth 64 (BitVec.ofNat 32 x1) <<< (8 : Nat))).toNat = x0 + 256 * x1 := by
    rw [BitVec.toNat_add, hv h0, hs1, Nat.mod_eq_of_lt (Nat.lt_trans hb1 (by decide))]
  have he2 := bv64_or_shl_eq_add
    (a := BitVec.setWidth 64 (BitVec.ofNat 32 x0) +
      (BitVec.setWidth 64 (BitVec.ofNat 32 x1) <<< (8 : Nat)))
    (c := BitVec.setWidth 64 (BitVec.ofNat 32 x2)) (k := 16) (by decide) (by rw [ha01]; exact hb1)
  have ha02 : (BitVec.setWidth 64 (BitVec.ofNat 32 x0) +
      (BitVec.setWidth 64 (BitVec.ofNat 32 x1) <<< (8 : Nat)) +
      (BitVec.setWidth 64 (BitVec.ofNat 32 x2) <<< (16 : Nat))).toNat =
      x0 + 256 * x1 + 65536 * x2 := by
    rw [BitVec.toNat_add, ha01, hs2, Nat.mod_eq_of_lt (Nat.lt_trans hb2 (by decide))]
  have he3 := bv64_or_shl_eq_add
    (a := BitVec.setWidth 64 (BitVec.ofNat 32 x0) +
      (BitVec.setWidth 64 (BitVec.ofNat 32 x1) <<< (8 : Nat)) +
      (BitVec.setWidth 64 (BitVec.ofNat 32 x2) <<< (16 : Nat)))
    (c := BitVec.setWidth 64 (BitVec.ofNat 32 x3)) (k := 24) (by decide) (by rw [ha02]; exact hb2)
  rw [he1, he2, he3]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, ha02, hs3, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans hb3 (by decide))]
private theorem cert_auxOff_bv {cert : List UInt8} (hcf : RawCertFramed cert) :
    let ch := certHdrAt cert
    let cPoolOff : BitVec 64 :=
      64#64 + ((BitVec.setWidth 64 ch.n_sorts_x + BitVec.setWidth 64 ch.n_syms_x +
        BitVec.setWidth 64 ch.n_nodes_x) <<< (4 : Nat))
    let cLitOff : BitVec 64 :=
      ((cPoolOff + (BitVec.setWidth 64 ch.n_pool_x <<< (2 : Nat))) + 7#64) &&& ~~~7#64
    let cStepOff : BitVec 64 := cLitOff + (BitVec.setWidth 64 ch.n_lit_x <<< (3 : Nat))
    (((cStepOff + (BitVec.setWidth 64 ch.step_words <<< (2 : Nat))) + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 ch.toWire.layout.auxOff ∧
    cLitOff = BitVec.ofNat 64 ch.toWire.layout.litXOff := by
  dsimp only; have hcb := certLayout_bounds hcf; dsimp only at hcb
  rcases hcb with ⟨_, _, _, hpool, _, _, hlit, hstep, _, _, haux, _, _, _⟩
  have hS := (certHdrAt cert).n_sorts_x.isLt; have hSy := (certHdrAt cert).n_syms_x.isLt
  have hN := (certHdrAt cert).n_nodes_x.isLt; have hP := (certHdrAt cert).n_pool_x.isLt
  have hL := (certHdrAt cert).n_lit_x.isLt
  have hpoolB : (64#64 : BitVec 64) +
      ((BitVec.setWidth 64 (certHdrAt cert).n_sorts_x +
        BitVec.setWidth 64 (certHdrAt cert).n_syms_x +
        BitVec.setWidth 64 (certHdrAt cert).n_nodes_x) <<< (4 : Nat)) =
      BitVec.ofNat 64 (certHdrAt cert).toWire.layout.poolXOff := by
    rw [hpool]; exact bv64_hdr_off3_eq _ _ _
  have hpBnd : (certHdrAt cert).toWire.layout.poolXOff < 2 ^ 38 := by
    rw [hpool]; exact hdr_poolOff_lt38 hS hSy hN
  have hlitB : (((BitVec.ofNat 64 (certHdrAt cert).toWire.layout.poolXOff +
      (BitVec.setWidth 64 (certHdrAt cert).n_pool_x <<< (2 : Nat))) + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (certHdrAt cert).toWire.layout.litXOff := by
    rw [cpc_bv64_align8_add_shl2_nat _ (Nat.lt_trans hpBnd (by decide)), hlit]; rfl
  have hlBnd : (certHdrAt cert).toWire.layout.litXOff < 2 ^ 39 := by
    rw [hlit]
    exact Nat.lt_of_le_of_lt (align8_le_add7 _)
      (Nat.lt_trans (Nat.add_lt_add_right
        (Nat.add_lt_add hpBnd (Nat.mul_lt_mul_of_pos_left hP (by decide))) 7) (by decide))
  have hsBnd : (certHdrAt cert).toWire.layout.stepOff < 2 ^ 42 := by
    rw [hstep]
    exact Nat.lt_trans (Nat.add_lt_add hlBnd (Nat.mul_lt_mul_of_pos_left hL (by decide)))
      (by decide)
  have hstepB : BitVec.ofNat 64 (certHdrAt cert).toWire.layout.litXOff +
      (BitVec.setWidth 64 (certHdrAt cert).n_lit_x <<< (3 : Nat)) =
      BitVec.ofNat 64 (certHdrAt cert).toWire.layout.stepOff := by
    change BitVec.ofNat 64 _ + (BitVec.setWidth 64 (certHdrAt cert).n_lit_x <<< 3#64) = _
    rw [bv32_sw64_shl3_eq]
    have hln : (certHdrAt cert).toWire.nLitX.toNat = (certHdrAt cert).n_lit_x.toNat := rfl
    have h8l : 8 * (certHdrAt cert).n_lit_x.toNat < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hL (by decide)) (by decide)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (Nat.lt_trans hlBnd (by decide)),
      bv64_ofNat_toNat_of_lt h8l, hstep, hln,
      bv64_ofNat_toNat_of_lt (Nat.lt_trans (hstep ▸ hsBnd) (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans (hstep ▸ hsBnd) (by decide))]
  have hauxB : (((BitVec.ofNat 64 (certHdrAt cert).toWire.layout.stepOff +
      (BitVec.setWidth 64 (certHdrAt cert).step_words <<< (2 : Nat))) + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (certHdrAt cert).toWire.layout.auxOff := by
    rw [cpc_bv64_align8_add_shl2_nat _ (Nat.lt_trans hsBnd (by decide)), haux]; rfl
  rw [hpoolB, hlitB, hstepB, hauxB]; exact ⟨rfl, rfl⟩
private theorem prob_litOff_bv {in0 : List UInt8} (hpf : RawProbFramed in0) :
    let ph := probHdrAt in0
    let pPoolOff : BitVec 64 :=
      64#64 + ((BitVec.setWidth 64 ph.n_sorts + BitVec.setWidth 64 ph.n_syms +
        BitVec.setWidth 64 ph.n_nodes) <<< (4 : Nat))
    (((pPoolOff + (BitVec.setWidth 64 ph.n_pool <<< (2 : Nat))) + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 ph.toWire.layout.litOff := by
  dsimp only; have hpb := probLayout_bounds hpf; dsimp only at hpb
  rcases hpb with ⟨_, _, _, hpool, _, _, hlit, _, _, _, _, _, _, _, _⟩
  have hpoolB : (64#64 : BitVec 64) +
      ((BitVec.setWidth 64 (probHdrAt in0).n_sorts +
        BitVec.setWidth 64 (probHdrAt in0).n_syms +
        BitVec.setWidth 64 (probHdrAt in0).n_nodes) <<< (4 : Nat)) =
      BitVec.ofNat 64 (probHdrAt in0).toWire.layout.poolOff := by
    rw [hpool]; exact bv64_hdr_off3_eq _ _ _
  have hpBnd : (probHdrAt in0).toWire.layout.poolOff < 2 ^ 38 := by
    rw [hpool]
    exact hdr_poolOff_lt38 (probHdrAt in0).n_sorts.isLt (probHdrAt in0).n_syms.isLt
      (probHdrAt in0).n_nodes.isLt
  rw [hpoolB, cpc_bv64_align8_add_shl2_nat _ (Nat.lt_trans hpBnd (by decide)), hlit]; rfl

/-! ## 2. Local V2.9 Helpers & Auxiliary Readers (`1..6`) -/

local fc_recipe! cc_ret0_ (herr) := "
  c0_hsplit_nobound
  · c0_hfast_nogrp_nobound; exact $herr
  clear hc"

local fc_recipe! cc_ret0 (herr h) := "
  c0_hsplit_nobound
  · c0_hfast_nogrp_nobound; exact $herr
  revert hc; intro $h"

local fc_recipe! cc_ret0_r (herr h) := "
  c0_hsplit_nobound
  rotate_left
  · c0_hfast_nogrp_nobound; exact $herr
  revert hc; intro $h"
private theorem wp_ld_st0_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p w : BitVec 64} {st : CpcState} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i64 → Expr Val Cont rs} (hm : (bytes p st.toBytes ⋆ R) m) (ha : a.val = p)
    (heq : st.in0_ptr = w) (hk : wp Γ Q X (k w) m) : wp Γ Q X (.load i64 a k) m :=
  wp_load_state_0 hm ha (heq ▸ hk)
private theorem wp_ld_st64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {p v w : BitVec 64} {st : CpcState} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i64 → Expr Val Cont rs} (hm : (bytes p st.toBytes ⋆ R) m)
    (ha : a.val = p + BitVec.ofNat 64 off) (ho : off + 8 ≤ 128)
    (hsl : (st.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt) (heq : v = w)
    (hk : wp Γ Q X (k w) m) : wp Γ Q X (.load i64 a k) m :=
  wp_load_state_u64 off hm ha ho hsl (heq ▸ hk)
private theorem wp_ld_st32_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {p : BitVec 64} {v w : BitVec 32} {st : CpcState} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes p st.toBytes ⋆ R) m)
    (ha : a.val = p + BitVec.ofNat 64 off) (ho : off + 4 ≤ 128)
    (hsl : (st.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (heq : v = w)
    (hk : wp Γ Q X (k w) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_state_u32 off hm ha ho hsl (heq ▸ hk)
private theorem wp_ld_sh0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {sh : CpcStepHdr} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes p sh.toBytes ⋆ R) m) (ha : a.val = p)
    (hk : wp Γ Q X (k sh.opc_flags) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_zero rfl (by decide) hm ha (by rw [sh.toBytes_length]; decide)
    (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags hk
private theorem wp_ld_sh_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {p : BitVec 64} {sh : CpcStepHdr} {v w : BitVec 32} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes p sh.toBytes ⋆ R) m)
    (ha : a.val = p + BitVec.ofNat 64 off) (ho : off + 4 ≤ 16)
    (hsl : (sh.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (heq : v = w)
    (hk : wp Γ Q X (k w) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off off rfl (by decide) hm ha (by rw [sh.toBytes_length]; exact ho)
    (by rw [sh.toBytes_length]; decide) hsl (heq ▸ hk)

public theorem cpc_aux_rd32_wp (Γ : Env)
    (hRd8 : Γ.Has "cpc_rd_u8" cpcRdU8Spec) :
    ∀ xs m Q X, cpcAuxRd32Spec xs m Q X →
      Func.wp Γ cpc_aux_rd32_body xs m Q X := by
  rintro ⟨subBase, byteOff, ⟨⟩⟩ m Q X ⟨base, bs, baseByte, R, hsub, hfit, hlen, hm, hQ⟩
  have hbo4 : byteOff.toNat + 4 < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left _ baseByte) 4) hlen)
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ base.toNat) hfit)
  have ho : ∀ k : Nat, k ≤ 3 → (byteOff + BitVec.ofNat 64 k).toNat = byteOff.toNat + k := by
    intro k hk
    rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hk (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans hk (by decide)) _)
        hbo4)]
  have hb : ∀ k : Nat, k ≤ 3 → baseByte + (byteOff.toNat + k) < bs.length := fun k hk => by
    rw [← Nat.add_assoc]
    exact Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (Nat.lt_of_le_of_lt hk (by decide : 3 < 4)) _) hlen
  have ho1 : (byteOff + (1 : Val i64)).toNat = byteOff.toNat + 1 := ho 1 (by decide)
  have ho2 : (byteOff + (2 : Val i64)).toNat = byteOff.toNat + 2 := ho 2 (by decide)
  have ho3 : (byteOff + (3 : Val i64)).toNat = byteOff.toNat + 3 := ho 3 (by decide)
  dsimp only [Func.wp, cpc_aux_rd32_body]
  c0_hfast_nogrp_nobound; c0_hcall hRd8
  refine ⟨base, bs, baseByte, R, hsub, hfit, hb 0 (by decide), hm, ?_⟩
  c0_hfast_nogrp_nobound; c0_hcall hRd8
  refine ⟨base, bs, baseByte, R, hsub, hfit, ho1 ▸ hb 1 (by decide), hm, ?_⟩
  c0_hfast_nogrp_nobound; c0_hcall hRd8
  refine ⟨base, bs, baseByte, R, hsub, hfit, ho2 ▸ hb 2 (by decide), hm, ?_⟩
  c0_hfast_nogrp_nobound; c0_hcall hRd8
  refine ⟨base, bs, baseByte, R, hsub, hfit, ho3 ▸ hb 3 (by decide), hm, ?_⟩
  c0_hfast_nogrp_nobound; rw [ho1, ho2, ho3]
  change Q (BitVec.setWidth 64 (BitVec.ofNat 32 (bs.getD (baseByte + byteOff.toNat) 0).toNat) |||
      (BitVec.setWidth 64 (BitVec.ofNat 32 (bs.getD (baseByte + (byteOff.toNat + 1)) 0).toNat) <<<
        (8 : Nat)) |||
      (BitVec.setWidth 64 (BitVec.ofNat 32 (bs.getD (baseByte + (byteOff.toNat + 2)) 0).toNat) <<<
        (16 : Nat)) |||
      (BitVec.setWidth 64 (BitVec.ofNat 32 (bs.getD (baseByte + (byteOff.toNat + 3)) 0).toNat) <<<
        (24 : Nat)), ()) m
  rw [pack_u8x4_eq_ofNat
    (bs.getD (baseByte + byteOff.toNat) 0).toNat_lt
    (bs.getD (baseByte + (byteOff.toNat + 1)) 0).toNat_lt
    (bs.getD (baseByte + (byteOff.toNat + 2)) 0).toNat_lt
    (bs.getD (baseByte + (byteOff.toNat + 3)) 0).toNat_lt]
  simpa [auxRd32, Nat.add_assoc] using hQ

public theorem cpc_aux_rd64_wp (Γ : Env)
    (hAuxRd32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec) :
    ∀ xs m Q X, cpcAuxRd64Spec xs m Q X →
      Func.wp Γ cpc_aux_rd64_body xs m Q X := by
  rintro ⟨subBase, byteOff, ⟨⟩⟩ m Q X ⟨base, bs, baseByte, R, hsub, hfit, hlen, hm, hQ⟩
  have ho4 : (byteOff + (4 : Val i64)).toNat = byteOff.toNat + 4 := by
    have hlt : byteOff.toNat + 4 < 2 ^ 64 := Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left _ baseByte) 4)
        (Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) _) hlen))
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ base.toNat) hfit)
    change (byteOff + 4#64).toNat = byteOff.toNat + 4
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hlt]
  dsimp only [Func.wp, cpc_aux_rd64_body]
  c0_hfast_nogrp_nobound; c0_hcall hAuxRd32
  refine ⟨base, bs, baseByte, R, hsub, hfit,
    Nat.le_trans (Nat.add_le_add_left (by decide) _) hlen, hm, ?_⟩
  c0_hfast_nogrp_nobound; c0_hcall hAuxRd32
  refine ⟨base, bs, baseByte, R, hsub, hfit,
    by rw [ho4, ← Nat.add_assoc, Nat.add_assoc]; exact hlen, hm, ?_⟩
  c0_hfast_nogrp_nobound; rw [ho4, ← Nat.add_assoc]
  exact hQ

public theorem cpc_cert_aux_off_wp (Γ : Env) :
    ∀ xs m Q X, cpcCertAuxOffSpec xs m Q X →
      Func.wp Γ cpc_cert_aux_off_body xs m Q X := by
  rintro ⟨certPtr, ⟨⟩⟩ m Q X ⟨cert, R, hcf, hfit, hm, hQ⟩
  let ch := certHdrAt cert
  have hmCh := bytes_focus_certHdr hcf.1 (len_le_2_64 hfit) hm
  dsimp only [Func.wp, cpc_cert_aux_off_body]
  repeat (c0_hfast_nogrp_nobound; step_ch_cc ch hmCh)
  c0_hfast_nogrp_nobound; dsimp only [Val, i64, i32]
  simp only [show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl,
    show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl]
  rw [(cert_auxOff_bv hcf).1]; exact hQ

public theorem cpc_node_lit_base_wp (Γ : Env) :
    ∀ xs m Q X, cpcNodeLitBaseSpec xs m Q X →
      Func.wp Γ cpc_node_lit_base_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, nid, ⟨⟩⟩ m Q X ⟨in0, cert, R, hdag, hm, hQ⟩
  unfold RawDagFramed at hdag; dsimp only at hdag; simp only [↓reduceIte] at hdag
  rcases hdag with ⟨hpf, hin0Fit, hcf, hcertFit, _, _, _⟩
  let ph := probHdrAt in0; let ch := certHdrAt cert
  have hmPh := bytes_focus_probHdr hpf.1 (len_le_2_64 hin0Fit)
    (show (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m by fperm hm)
  have hmCh := bytes_focus_certHdr hcf.1 (len_le_2_64 hcertFit)
    (show (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m by fperm hm)
  dsimp only [Func.wp, cpc_node_lit_base_body]; c0_hfast_nogrp_nobound; step_ph_cc ph hmPh
  have hnN : ph.toWire.nNodes.toNat = ph.n_nodes.toNat := rfl
  c0_hsplit_nobound
  · have hlt : nid.toNat < ph.toWire.nNodes.toNat := hnN.symm ▸ hc
    repeat (c0_hfast_nogrp_nobound; step_ph_cc ph hmPh)
    c0_hfast_nogrp_nobound; dsimp only [Val, i64, i32]
    simp only [show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl,
      show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl]
    rw [prob_litOff_bv hpf]; simpa [ph, hlt] using hQ
  · have hnotLt : ¬ nid.toNat < ph.toWire.nNodes.toNat := hnN.symm ▸ hc
    repeat (c0_hfast_nogrp_nobound; step_ch_cc ch hmCh)
    c0_hfast_nogrp_nobound; dsimp only [Val, i64, i32]
    simp only [show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl,
      show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl]
    rw [(cert_auxOff_bv hcf).2]; simpa [ph, ch, hnotLt] using hQ

public theorem cpc_node_lit_bound_wp (Γ : Env) :
    ∀ xs m Q X, cpcNodeLitBoundSpec xs m Q X →
      Func.wp Γ cpc_node_lit_bound_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, nid, ⟨⟩⟩ m Q X ⟨in0, cert, R, hdag, hm, hQ⟩
  unfold RawDagFramed at hdag; dsimp only at hdag; simp only [↓reduceIte] at hdag
  rcases hdag with ⟨hpf, hin0Fit, hcf, hcertFit, _, _, _⟩
  let ph := probHdrAt in0; let ch := certHdrAt cert
  have hmPh := bytes_focus_probHdr hpf.1 (len_le_2_64 hin0Fit)
    (show (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m by fperm hm)
  have hmCh := bytes_focus_certHdr hcf.1 (len_le_2_64 hcertFit)
    (show (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m by fperm hm)
  dsimp only [Func.wp, cpc_node_lit_bound_body]; c0_hfast_nogrp_nobound; step_ph_cc ph hmPh
  have hnN : ph.toWire.nNodes.toNat = ph.n_nodes.toNat := rfl
  c0_hsplit_nobound
  · have hlt : nid.toNat < ph.toWire.nNodes.toNat := hnN.symm ▸ hc
    c0_hfast_nogrp_nobound; step_ph_cc ph hmPh; c0_hfast_nogrp_nobound
    have hEq : ph.n_lit = ph.toWire.nLit.toBitVec := rfl
    rw [hEq]; simpa [ph, hlt] using hQ
  · have hnotLt : ¬ nid.toNat < ph.toWire.nNodes.toNat := hnN.symm ▸ hc
    c0_hfast_nogrp_nobound; step_ch_cc ch hmCh; c0_hfast_nogrp_nobound
    have hEq : ch.n_lit_x = ch.toWire.nLitX.toBitVec := rfl
    rw [hEq]; simpa [ph, ch, hnotLt] using hQ
private theorem sym_addr_off_eq (base : BitVec 64) (a b : BitVec 32) :
    base + (64 : BitVec 64) + ((BitVec.setWidth 64 a + BitVec.setWidth 64 b) <<< (4 : Nat)) =
      base + BitVec.ofNat 64 (64 + 16 * (a.toNat + b.toNat)) := by
  have hab : a.toNat + b.toNat < 2 ^ 33 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add a.isLt b.isLt) (by decide)
  have hadd : (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
    rw [BitVec.toNat_add, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hab (by decide))]
  have h16 : 16 * (a.toNat + b.toNat) < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hab (by decide)) (by decide)
  have hsh : ((BitVec.setWidth 64 a + BitVec.setWidth 64 b) <<< (4 : Nat)) =
      BitVec.ofNat 64 (16 * (a.toNat + b.toNat)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, hadd, Nat.shiftLeft_eq, Nat.mul_comm,
      bv64_ofNat_toNat_of_lt h16, Nat.mod_eq_of_lt h16]
  rw [hsh, show (64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ptr_add_ofNat_assoc]

public theorem cpc_sym_addr_wp (Γ : Env) :
    ∀ xs m Q X, cpcSymAddrSpec xs m Q X →
      Func.wp Γ cpc_sym_addr_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, symId, ⟨⟩⟩ m Q X ⟨in0, cert, R, hdag, _hsymBnd, hm, hQ⟩
  unfold RawDagFramed at hdag; dsimp only at hdag; simp only [↓reduceIte] at hdag
  rcases hdag with ⟨hpf, hin0Fit, hcf, hcertFit, _, _, _⟩
  let ph := probHdrAt in0; let ch := certHdrAt cert
  have hmPh := bytes_focus_probHdr hpf.1 (len_le_2_64 hin0Fit)
    (show (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m by fperm hm)
  have hmCh := bytes_focus_certHdr hcf.1 (len_le_2_64 hcertFit)
    (show (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m by fperm hm)
  dsimp only [Func.wp, cpc_sym_addr_body]; c0_hfast_nogrp_nobound; step_ph_cc ph hmPh
  have hnSy : ph.toWire.nSyms.toNat = ph.n_syms.toNat := rfl
  have hnS : ph.toWire.nSorts.toNat = ph.n_sorts.toNat := rfl
  have hnSx : ch.toWire.nSortsX.toNat = ch.n_sorts_x.toNat := rfl
  c0_hsplit_nobound
  · have hlt : symId.toNat < ph.toWire.nSyms.toNat := hnSy.symm ▸ hc
    c0_hfast_nogrp_nobound; step_ph_cc ph hmPh; c0_hfast_nogrp_nobound
    dsimp only [Val, i64, i32]; rw [sym_addr_off_eq in0Ptr ph.n_sorts symId, ← hnS]
    simpa [ph, hlt] using hQ
  · have hnotLt : ¬ symId.toNat < ph.toWire.nSyms.toNat := hnSy.symm ▸ hc
    c0_hfast_nogrp_nobound; step_ch_cc ch hmCh
    c0_hfast_nogrp_nobound; step_ph_cc ph hmPh; c0_hfast_nogrp_nobound
    dsimp only [Val, i64, i32]
    have hsub : (symId - ph.n_syms).toNat = symId.toNat - ph.toWire.nSyms.toNat := by
      rw [hnSy]; exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_not_lt hc))
    rw [sym_addr_off_eq certPtr ch.n_sorts_x (symId - ph.n_syms), ← hnSx, hsub]
    simpa [ph, ch, hnotLt] using hQ

/-! ## 3. Equality & Literal Justification Helpers (`7..8`) -/
private theorem bv32_or_shl16_eq_ofNat {w : BitVec 32} (hw : w.toNat < 2 ^ 16) :
    (w ||| (2#32 <<< 16)) = BitVec.ofNat 32 ((UInt16.ofNat w.toNat).toNat + 2 * 65536) := by
  have hand : (w &&& (2#32 <<< 16)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi32
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi16 : i < 16
    · rw [BitVec.getLsbD_shiftLeft]; simp [hi16]
    · have hwBit : w.getLsbD i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi16)))
      rw [hwBit, Bool.false_and]
  rw [(BitVec.add_eq_or_of_and_eq_zero _ _ hand).symm]
  apply BitVec.eq_of_toNat_eq
  have hlt : w.toNat + 2 * 65536 < 2 ^ 32 := Nat.lt_trans (Nat.add_lt_add_right hw _) (by decide)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, UInt16.toNat_ofNat', Nat.mod_eq_of_lt hw,
    show (2#32 <<< 16 : BitVec 32).toNat = 2 * 65536 from rfl, Nat.mod_eq_of_lt hlt]
private theorem nodeRec_of_lt_nNodes {p : Prob} {c : Cert} {tid : Nat}
    (h : tid < p.nodes.size + c.nodesX.size) :
    ∃ nr, (⟨p, c⟩ : DagView).nodeRec? tid = some nr := by
  unfold DagView.nodeRec?; dsimp only; by_cases hlt : tid < p.nodes.size
  · exact ⟨p.nodes[tid], by simp [hlt]⟩
  · have hltX : tid - p.nodes.size < c.nodesX.size :=
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) h
    exact ⟨c.nodesX[tid - p.nodes.size], by simp [hlt, hltX]⟩

public theorem cpc_eq_matches_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) :
    ∀ xs m Q X, cpcEqMatchesSpec xs m Q X →
      Func.wp Γ cpc_eq_matches_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, tid, t1, t2, wantOp, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, htidLt, hwant16, hm, hQ⟩
  have hinv := rawDagCtx_inv hctx; dsimp only at hinv
  rcases hinv with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _, _,
    _, _, _, _, _, _, _⟩
  have htidBnd : tid.toNat < rawNodeBound true in0 cert := by
    unfold rawNodeBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr, ← hnP, ← hnC]; exact htidLt
  rcases nodeRec_of_lt_nNodes htidLt with ⟨nr, hnr⟩
  have hnb := nodeRec_bounds_of_rawDagCtx hctx (by unfold DagView.nNodes; exact htidLt) hnr
  dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _⟩
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    unfold cpcBufs; simp only [↓reduceIte]; fperm hm
  dsimp only [Func.wp, cpc_eq_matches_body]
  c0_hfast_nogrp_nobound; c0_hcall hAddr
  refine ⟨true, in0, cert, R, hctx.1, htidBnd, hmBufs, ?_⟩
  obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hctx.1 htidBnd hmBufs
  let raw := rawNodeRec in0 cert tid.toNat
  change (bytes (rawNodeAddr in0Ptr certPtr in0 cert tid.toNat) raw.toBytes ⋆ Rnode) m at hmNode
  have hopIff : (raw.op_ar = (wantOp ||| (2#32 <<< 16))) ↔
      (nr.ar = .inline2 ∧ nr.op = UInt16.ofNat wantOp.toNat) := by
    rw [bv32_or_shl16_eq_ofNat hwant16]
    exact (cpc_raw_op_ar_decode hopLo hopHi).1 (UInt16.ofNat wantOp.toNat) .inline2
  c0_hfast_nogrp_nobound; refine wp_ld_nr_opar hmNode (congrArg (_ + ·) rfl) ?_
  c0_hsplit_nobound
  · have hne : raw.op_ar ≠ (wantOp ||| (2#32 <<< 16)) := hc
    c0_hfast_nogrp_nobound
    have hfalse : subEqMatchesB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
        (UInt16.ofNat wantOp.toNat) = false := by
      unfold subEqMatchesB; rw [hnr]; dsimp only; apply Bool.eq_false_iff.mpr; intro ht
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      have har2 : nr.ar = .inline2 := by
        cases hc : nr.ar <;> rw [hc] at ht <;> first | rfl | cases ht.1.1
      exact hne (hopIff.mpr ⟨har2, ht.1.2⟩)
    simpa [hfalse] using hQ
  · have heq : raw.op_ar = (wantOp ||| (2#32 <<< 16)) := hc
    rcases hopIff.mp heq with ⟨har2, hopW⟩
    have hu32_eq : ∀ (u : UInt32) (v : BitVec 32), u.toBitVec = v ↔ u = UInt32.ofBitVec v := by
      intro u v; exact ⟨fun h => UInt32.toBitVec_inj.mp h, fun h => by rw [h]⟩
    refine wp_join0_same ((nr.a0 == UInt32.ofBitVec t1 && nr.a1 == UInt32.ofBitVec t2) = false)
      (fun _ hfirstF => ?_) (fun _ hJ1 => ?_)
    · dsimp only [Blocks.get]
      refine wp_join_same (ts := [i64])
        (fun (r, ()) =>
          r = if (nr.a0 == UInt32.ofBitVec t2 && nr.a1 == UInt32.ofBitVec t1) then 1#64 else 0#64)
        (fun _ (r, ()) hrEq => ?_) (fun _ hJ2 => ?_)
      · subst hrEq; c0_hfast_nogrp_nobound
        have hsub : subEqMatchesB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
            (UInt16.ofNat wantOp.toNat) =
            (nr.a0 == UInt32.ofBitVec t2 && nr.a1 == UInt32.ofBitVec t1) := by
          unfold subEqMatchesB; rw [hnr]; dsimp only
          rw [har2, hopW, show (ArityCode.inline2 == .inline2) = true from rfl]; simp [hfirstF]
        rw [hsub] at hQ; exact hQ
      · refine wp_ld_nr_a0 hmNode rfl ?_; c0_hsplit_nobound
        · have h0 : nr.a0 = UInt32.ofBitVec t2 := (hu32_eq ..).mp (ha0Eq.symm.trans hc)
          c0_hfast_nogrp_nobound; refine wp_ld_nr_a1 hmNode (congrArg (_ + ·) rfl) ?_
          c0_hsplit_nobound
          · have h1 : nr.a1 = UInt32.ofBitVec t1 := (hu32_eq ..).mp (ha1Eq.symm.trans hc)
            c0_hfast_nogrp_nobound; apply hJ2; simp [h0, h1]
          · have h1 : nr.a1 ≠ UInt32.ofBitVec t1 := fun h => hc (ha1Eq.trans ((hu32_eq ..).mpr h))
            c0_hfast_nogrp_nobound; apply hJ2; simp [beq_eq_false_iff_ne.mpr h1]
        · have h0 : nr.a0 ≠ UInt32.ofBitVec t2 := fun h => hc (ha0Eq.trans ((hu32_eq ..).mpr h))
          c0_hfast_nogrp_nobound; apply hJ2; simp [beq_eq_false_iff_ne.mpr h0]
    · refine wp_ld_nr_a0 hmNode rfl ?_; c0_hsplit_nobound
      · have h0 : nr.a0 = UInt32.ofBitVec t1 := (hu32_eq ..).mp (ha0Eq.symm.trans hc)
        c0_hfast_nogrp_nobound; refine wp_ld_nr_a1 hmNode (congrArg (_ + ·) rfl) ?_
        c0_hsplit_nobound
        · have h1 : nr.a1 = UInt32.ofBitVec t2 := (hu32_eq ..).mp (ha1Eq.symm.trans hc)
          c0_hfast_nogrp_nobound
          have htrue : subEqMatchesB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
              (UInt16.ofNat wantOp.toNat) = true := by
            unfold subEqMatchesB; rw [hnr]; dsimp only
            rw [har2, hopW, show (ArityCode.inline2 == .inline2) = true from rfl]; simp [h0, h1]
          rw [htrue] at hQ; exact hQ
        · have h1 : nr.a1 ≠ UInt32.ofBitVec t2 := fun h => hc (ha1Eq.trans ((hu32_eq ..).mpr h))
          c0_hfast_nogrp_nobound; apply hJ1; simp [beq_eq_false_iff_ne.mpr h1]
      · have h0 : nr.a0 ≠ UInt32.ofBitVec t1 := fun h => hc (ha0Eq.trans ((hu32_eq ..).mpr h))
        c0_hfast_nogrp_nobound; apply hJ1; simp [beq_eq_false_iff_ne.mpr h0]

public theorem cpc_lit_justifies_eq_wp (Γ : Env)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hEqM : Γ.Has "cpc_eq_matches" cpcEqMatchesSpec) :
    ∀ xs m Q X, cpcLitJustifiesEqSpec xs m Q X →
      Func.wp Γ cpc_lit_justifies_eq_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, tid, t1, t2, isDiseq, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, htidLt, hm, hQ⟩
  dsimp only [Func.wp, cpc_lit_justifies_eq_body]
  c0_hsplit_nobound
  · have hd0 : (isDiseq != 0#32) = false := by simp [hc]
    c0_hfast_nogrp_nobound; c0_hcall hEqM
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
      hctx, htidLt, by decide, hm, ?_⟩
    c0_hfast_nogrp_nobound; simpa [subLitJustifiesEqB, hd0, NodeOp.toUInt16] using hQ
  · have hd1 : (isDiseq != 0#32) = true := bne_iff_ne.mpr hc
    c0_hfast_nogrp_nobound; c0_hcall hEqM
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
      hctx, htidLt, by decide, hm, ?_⟩
    have h14 : UInt16.ofNat (BitVec.toNat (14 : Val i32)) = NodeOp.distinct.toUInt16 := rfl
    c0_hsplit_nobound
    · c0_hfast_nogrp_nobound
      have hdistT : subEqMatchesB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
          NodeOp.distinct.toUInt16 = true := by
        rw [h14] at hc
        cases h : subEqMatchesB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
            NodeOp.distinct.toUInt16 <;> simp [h] at hc ⊢
      unfold subLitJustifiesEqB at hQ; rw [hd1, Bool.not_true, hdistT] at hQ; exact hQ
    · have hdistF : subEqMatchesB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
          NodeOp.distinct.toUInt16 = false := by
        rw [h14] at hc
        cases h : subEqMatchesB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
            NodeOp.distinct.toUInt16 <;> simp [h] at hc ⊢
      c0_hfast_nogrp_nobound; c0_hcall hUnwrap
      refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
        hctx, htidLt, hm, ?_⟩
      have hunwEq : dagUnwrapNot? ⟨p, c⟩ tid.toNat = subUnwrapNot? ⟨p, c⟩ tid.toNat := rfl
      c0_hsplit_nobound
      · c0_hfast_nogrp_nobound
        have hfalse : subLitJustifiesEqB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
            (isDiseq != 0#32) = false := by
          rw [hunwEq] at hc; unfold subLitJustifiesEqB; rw [hd1, Bool.not_true, hdistF]
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hs : subUnwrapNot? ⟨p, c⟩ tid.toNat with
          | none => rfl
          | some a =>
            rw [hs] at hc; have haNone : a = noneId := UInt32.toBitVec_inj.mp hc; simp [haNone]
        rw [hfalse] at hQ; exact hQ
      · rw [hunwEq] at hc ⊢; cases hs : subUnwrapNot? ⟨p, c⟩ tid.toNat with
        | none => simp [hs] at hc
        | some inner =>
          rw [hs] at hc
          have hneNone : inner ≠ noneId := fun he => hc (by rw [he]; rfl)
          have hinnerLt : inner.toNat < p.nodes.size + c.nodesX.size :=
            (cpc_dagUnwrapNot?_bounds hctx htidLt hs).2.1
          c0_hfast_nogrp_nobound; c0_hcall hEqM
          refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
            hctx, hinnerLt, by decide, hm, ?_⟩
          c0_hfast_nogrp_nobound
          have h13 : UInt16.ofNat (BitVec.toNat (13 : Val i32)) = NodeOp.eq.toUInt16 := rfl
          have hneB : (inner != noneId) = true := bne_iff_ne.mpr hneNone
          have hinnerN : inner.toBitVec.toNat = inner.toNat := rfl
          have hcond : subLitJustifiesEqB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1)
              (UInt32.ofBitVec t2) (isDiseq != 0#32) =
              subEqMatchesB ⟨p, c⟩ inner.toBitVec.toNat (UInt32.ofBitVec t1)
                (UInt32.ofBitVec t2) (UInt16.ofNat (BitVec.toNat (13 : Val i32))) := by
            unfold subLitJustifiesEqB; rw [hd1, Bool.not_true, hdistF]
            simp only [Bool.false_eq_true, ↓reduceIte, hs, hneB, Bool.true_and, h13, hinnerN]
          rw [hcond] at hQ; exact hQ

/-! ## 4. Clause Equality Justification (`9. cpc_justify_eq_wp`) -/
private theorem wp_let_tail {α : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → Expr Val Cont [i64]} {a : α} (h : ∀ k, a = k → wp Γ Q X (f k) m) :
    wp Γ Q X (f a) m := h a rfl
private theorem wp_let_tail2 {α β : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → β → Expr Val Cont [i64]} {a : α} {b : β}
    (h : ∀ k1 k2, a = k1 → b = k2 → wp Γ Q X (f k1 k2) m) : wp Γ Q X (f a b) m := h a b rfl rfl
private theorem wp_let_tail3 {α β γ : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → β → γ → Expr Val Cont [i64]} {a : α} {b : β} {c : γ}
    (h : ∀ k1 k2 k3, a = k1 → b = k2 → c = k3 → wp Γ Q X (f k1 k2 k3) m) :
    wp Γ Q X (f a b c) m := h a b c rfl rfl rfl
private theorem bool_of_ite1 {b : Bool} (h : (if b = true then 1#64 else 0#64) = 1) : b = true := by
  cases b <;> first | rfl | cases h
private theorem step_prem_fit {b p nPrem nArg len : Nat} (hp : p < nPrem)
    (hnext : 4 * (b + 4 + nPrem + nArg) ≤ len) : 4 * (b + (4 + p)) + 4 ≤ len := by
  rw [← Nat.add_assoc b 4 p, ← Nat.mul_succ]
  exact Nat.le_trans (Nat.mul_le_mul_left 4
    (Nat.le_trans (Nat.add_le_add_left hp (b + 4)) (Nat.le_add_right _ nArg))) hnext
private c0_subexpr_slice! justEqSlice from cpc_justify_eq_body at []
  cut [kJustPrem at [to_loop, body 0, to_jnz, jnzT],
       kJustOr at [to_loop, body 0, to_jnz, jnzF]]
private c0_subexpr! justOrRaw from cpc_justify_eq_body at [to_loop, body 0, to_jnz, jnzF]
private c0_subexpr_slice! justOrSlice from justOrRaw at []
  cut [kJustInl2 at [to_group, body 0, to_loop, body 0, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF,
         to_jnz, jnzT],
       kJustPool at [to_group, body 0, to_loop, body 0, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF,
         to_jnz, jnzF]]

public theorem cpc_justify_eq_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hLitEq : Γ.Has "cpc_lit_justifies_eq" cpcLitJustifiesEqSpec) :
    ∀ xs m Q X, cpcJustifyEqSpec xs m Q X →
      Func.wp Γ cpc_justify_eq_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, t1, t2, isDiseq, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let d : DagView := ⟨p, c⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  have hactCopy := hact
  rcases hact with ⟨hctxFull, _, _, _, _, _, _, _, _, _, _, _, hconclLt0, hresPrems⟩
  rcases rawStepRuleActiveCtx_unpack hactCopy with
    ⟨_, hcertFit, _, hnbEq, _, _, _, hstIn0, hstCert, _, hstFactOff, _, htotNNat, hstepLeFact,
     hstep4, hsh16, hnextLe, hhdrMatch, hpremSz, _, hpremAt, _⟩
  rcases rawDagCtx_inv hctxFull with ⟨_, _, _, _, _, _, hnP, _, _, _, _, _, hnC, _⟩
  have hdNodesEq : d.nNodes = p.header.nNodes.toNat + c.header.nNodesX.toNat := by
    unfold DagView.nNodes; rw [hnP, hnC]
  have hconclLt : s.header.concl.toNat < d.nNodes := hdNodesEq.symm ▸ hconclLt0
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos)
  rcases stepHdr_fields_of_toWire hhdrMatch with ⟨_, _, _, hshConcl, hshNPrem, _⟩
  have hshConclBv : sh.concl = s.header.concl.toBitVec := by rw [hshConcl]
  have hshNPremBv : sh.n_prem = s.header.nPrem.toBitVec := by rw [hshNPrem]
  have hstepPtrW : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    rw [hstepPtr, mul4_div4_add hstep4]
  have hmIC : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m := by fperm hm
  have hmCert : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆
       CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m := by fperm hm
  have hmSh0 := bytes_focus_stepHdr (off := stepOff + 4 * pos) hsh16 (len_le_2_64 hcertFit) hmCert
  rw [← hstepPtr] at hmSh0
  obtain ⟨Rst, hmSt⟩ := cpcWork_focus_state hm
  obtain ⟨Rfact, hmFact⟩ := cpcWork_focus_fact hm
  fsplit_wp justEqSlice_eq
  refine wp_let_tail2 fun kJustPrem kJustOr hkJustPrem hkJustOr => ?_
  unfold justEqSlice
  refine wp_ld_st0_eq hmSt rfl hstIn0 ?_
  c0_hfast_nogrp_nobound
  refine wp_ld_st64_eq 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr hstCert ?_
  c0_hfast_nogrp_nobound
  refine wp_ld_sh_eq 4 hmSh0 (congrArg (_ + ·) rfl) (by decide) sh.slice_concl hshConclBv ?_
  c0_hfast_nogrp_nobound
  refine wp_ld_sh_eq 8 hmSh0 (congrArg (_ + ·) rfl) (by decide) sh.slice_n_prem hshNPremBv ?_
  c0_hfast_nogrp_nobound
  refine wp_ld_st64_eq 48 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_fact_off
    hstFactOff ?_
  c0_hfast_nogrp_nobound
  -- 1. Premise loop `while (p < np)`
  refine wp_loop_inv_same (ts := [i32])
    (fun (pIdx, ()) => pIdx.toNat ≤ s.header.nPrem.toNat)
    (fun (pIdx, ()) => s.header.nPrem.toNat - pIdx.toNat)
    (fun _ hJ => by c0_hfast_nogrp_nobound; exact hJ (0#32, ()) (Nat.zero_le _))
    (fun _ (pIdx, ()) hpLe ih => ?_)
  c0_hsplit_nobound
  · rw [← hkJustPrem]; dsimp only
    have hpLt : pIdx.toNat < s.header.nPrem.toNat := hc
    have h4p : ((4 : Val i64) + BitVec.setWidth 64 pIdx).toNat = 4 + pIdx.toNat :=
      (bv64_add_le (A := 4) (B := 2 ^ 32) (by decide)
        (by rw [bv32_setWidth64_toNat]; exact Nat.le_of_lt pIdx.isLt) (by decide)).trans
        (by rw [bv32_setWidth64_toNat]; rfl)
    c0_hfast_nogrp_nobound
    refine wp_call_rd_u32_off hRd32 hstepPtrW h4p hcertFit (step_prem_fit hpLt hnextLe) hmCert ?_
    let pidN := u32AtBytes cert (stepOff / 4 + pos + (4 + pIdx.toNat))
    have hpid32 : pidN < 2 ^ 32 := u32AtBytes_lt _ _
    have hpidBvNat : (BitVec.ofNat 32 pidN).toNat = pidN := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpid32]
    have hpLtSz : pIdx.toNat < s.prems.size := hpremSz.symm ▸ hpLt
    have hpremEq : s.prems[pIdx.toNat]'hpLtSz = UInt32.ofNat pidN := by
      have h := hpremAt pIdx.toNat hpLtSz
      rwa [Nat.add_assoc (stepOff / 4 + pos) 4 pIdx.toNat] at h
    have hpremMem : UInt32.ofNat pidN ∈ s.prems.toList := by
      rw [← hpremEq]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hpLtSz)
    rcases rawResolvePrems?_mem_inv hstepLeFact hresPrems hpremMem with
      ⟨hpidLtFact0, _, _, hftMem0⟩
    have hpidUNat : (UInt32.ofNat pidN).toNat = pidN := Nat.mod_eq_of_lt hpid32
    have hpidLtFact : pidN < ws.fact.length := by rwa [hpidUNat] at hpidLtFact0
    have hftMem : UInt32.ofBitVec (ws.fact[pidN]'hpidLtFact) ∈ premTerms := by
      simpa only [hpidUNat] using hftMem0
    c0_hfast_nogrp_nobound
    refine wp_load_array32 hmFact
      (by dsimp only [Arg.val]; rw [u32_idx_addr, hpidBvNat]; rfl) hpidLtFact ?_
    let ftid := ws.fact[pidN]'hpidLtFact
    refine wp_join0_same True
      (fun _ _ => by
        (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
        have hpSucc : (pIdx + 1#32).toNat = pIdx.toNat + 1 :=
          bv32_succ_toNat hpLt s.header.nPrem.toBitVec.isLt
        exact ih (pIdx + 1#32, ())
          (by dsimp only; rw [hpSucc]; exact Nat.sub_lt_sub_left hpLt (Nat.lt_succ_self _))
          (by (try dsimp only); rw [hpSucc]; exact hpLt))
      (fun _ hJNext => ?_)
    c0_hfast_nogrp_nobound
    refine wp_load_state_u32 108 hmSt (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_total_nodes ?_
    c0_hsplit_nobound
    · have hftLt : ftid.toNat < p.nodes.size + c.nodesX.size := by
        change ftid.toNat < ws.state.total_nodes.toNat at hc; rwa [htotNNat] at hc
      c0_hfast_nogrp_nobound; c0_hcall hLitEq
      refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
        hctxFull, hftLt, hmIC, ?_⟩
      c0_hsplit_nobound
      · c0_hfast_nogrp_nobound
        have hftUNat : (UInt32.ofBitVec ftid).toNat = ftid.toNat := rfl
        exact hQ 1#64 (Or.inr rfl) (fun _ =>
          Or.inl ⟨UInt32.ofBitVec ftid, hftMem, hftUNat ▸ hftLt,
            by rw [hftUNat]; exact bool_of_ite1 hc⟩)
      · c0_hfast_nogrp_nobound; exact hJNext trivial
    · c0_hfast_nogrp_nobound; exact hJNext trivial
  · -- 2. Ternary `u32 want_in_concl = (is_diseq == 0u) ? 1u : 0u;` & OR-spine loop
    rw [← hkJustOr]; dsimp only
    fsplit_wp justOrSlice_eq
    refine wp_let_tail2 fun kJustInl2 kJustPool hkJustInl2 hkJustPool => ?_
    unfold justOrSlice
    c0_hfast_nogrp_nobound
    refine wp_join_same (ts := [i32])
      (fun (wantC, ()) => (wantC != 0#32) = !(isDiseq != 0#32))
      (fun _ (wantC, ()) hwantB => ?_)
      (fun _ hJWant => by
        c0_hsplit_nobound
        · c0_hfast_nogrp_nobound; apply hJWant; simp [hc]
        · c0_hfast_nogrp_nobound; apply hJWant
          have hne : isDiseq ≠ 0#32 := hc; simp [bne_iff_ne.mpr hne])
    c0_hfast_nogrp_nobound
    refine wp_load_state_u32 108 hmSt (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_total_nodes ?_
    c0_hfast_nogrp_nobound
    let Pconcl (ct : Nat) : Prop :=
      subLitJustifiesEqB d ct (UInt32.ofBitVec t1) (UInt32.ofBitVec t2) (!(isDiseq != 0#32)) = true
    refine wp_loop_inv_same (ts := [i32, i64])
      (fun (cur, _budget, ()) =>
        cur.toNat < d.nNodes ∧
        (DagOrHasDisjunct d Pconcl cur.toNat → DagOrHasDisjunct d Pconcl s.header.concl.toNat))
      (fun (_, budget, ()) => budget.toNat)
      (fun _ hJOr => by c0_hfast_nogrp_nobound; exact hJOr _ ⟨hconclLt, id⟩)
      (fun _ (cur, budget, ()) ⟨hcurLt, hcont⟩ ihOr => ?_)
    frecipe cc_ret0_r herr0 hbudPos
    have hbudDec : (budget - (1 : Val i64)).toNat = budget.toNat - 1 := by
      change (budget - 1#64).toNat = budget.toNat - 1
      exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr hbudPos)
    c0_hfast_nogrp_nobound; c0_hcall hLitEq
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
      hctxFull, hcurLt, hmIC, ?_⟩
    c0_hsplit_nobound
    · c0_hfast_nogrp_nobound
      have hcurT : Pconcl cur.toNat := by
        dsimp only [Pconcl, d]; rw [← hwantB]; exact bool_of_ite1 hc
      exact hQ 1#64 (Or.inr rfl) (fun _ => Or.inr (hcont (DagOrHasDisjunct.here hcurLt hcurT)))
    · have hcurBnd : cur.toNat < rawNodeBound true in0 cert := hnbEq.symm ▸ hcurLt
      have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆
          (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m := by
        unfold cpcBufs; simp only [↓reduceIte]; fperm hmIC
      c0_hfast_nogrp_nobound; c0_hcall hAddr
      refine ⟨true, in0, cert, _, hctxFull.1, hcurBnd, hmBufs, ?_⟩
      obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hctxFull.1 hcurBnd hmBufs
      let raw := rawNodeRec in0 cert cur.toNat
      change (bytes (rawNodeAddr in0Ptr certPtr in0 cert cur.toNat) raw.toBytes ⋆ Rnode) m at hmNode
      rcases nodeRec_of_lt_nNodes hcurLt with ⟨nr, hnr⟩
      have hnb := nodeRec_bounds_of_rawDagCtx hctxFull hcurLt hnr
      dsimp only at hnb
      rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _, _, _, hInl2B, hPoolB, _, _, _⟩
      c0_hfast_nogrp_nobound; refine wp_ld_nr_opar hmNode (congrArg (_ + ·) rfl) ?_
      c0_hfast_nogrp_nobound; refine wp_ld_nr_opar hmNode (congrArg (_ + ·) rfl) ?_
      frecipe cc_ret0 herr0 hopOrEq
      have hopOr : nr.op = NodeOp.or.toUInt16 := by
        change (raw.op_ar &&& 0xFFFF#32) = 10#32 at hopOrEq
        exact cpc_u16_eq_of_bv32 (by rw [← hopLo, hopOrEq]; rfl)
      c0_hsplit_nobound
      · -- `ar == CPC_AR_INLINE2`
        rw [← hkJustInl2]; dsimp only
        have har2 : nr.ar = .inline2 := cpc_arity_eq_of_bv32 (by rw [← hopHi, hc]; rfl)
        have ⟨ha0Lt, ha1Lt⟩ : nr.a0.toNat < cur.toNat ∧ nr.a1.toNat < cur.toNat := by
          rcases hInl2B har2 with ⟨hdt, _, _, _⟩ | ⟨_, h0, h1⟩
          · rw [hopOr] at hdt; exact absurd hdt (by decide)
          · exact ⟨h0, h1⟩
        refine wp_ld_nr_a0 hmNode rfl (ha0Eq ▸ ?_)
        c0_hfast_nogrp_nobound; c0_hcall hLitEq
        refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
          hctxFull, Nat.lt_trans ha0Lt hcurLt, hmIC, ?_⟩
        c0_hsplit_nobound
        · c0_hfast_nogrp_nobound
          have ha0T : Pconcl nr.a0.toNat := by
            dsimp only [Pconcl, d]; rw [← hwantB]; exact bool_of_ite1 hc
          exact hQ 1#64 (Or.inr rfl) (fun _ =>
            Or.inr (hcont (DagOrHasDisjunct.inline2Left
              hcurLt hnr hopOr har2 (Nat.lt_trans ha0Lt hcurLt) ha0T)))
        · c0_hfast_nogrp_nobound; refine wp_ld_nr_a1 hmNode (congrArg (_ + ·) rfl) (ha1Eq ▸ ?_)
          c0_hfast_nogrp_nobound; exact ihOr (nr.a1.toBitVec, budget - (1 : Val i64), ())
            (by dsimp only; rw [hbudDec]; exact Nat.sub_lt hbudPos (by decide))
            ⟨Nat.lt_trans ha1Lt hcurLt,
             fun hTail => hcont (DagOrHasDisjunct.inline2Right hcurLt hnr hopOr har2 hTail)⟩
      · -- `else if (ar == CPC_AR_POOLED)`
        rw [← hkJustPool]; dsimp only
        frecipe cc_ret0_r herr0 har3Eq
        have har3 : nr.ar = .pooled := cpc_arity_eq_of_bv32 (by rw [← hopHi, har3Eq]; rfl)
        rcases hPoolB har3 with ⟨hpoolLe, hpoolCh⟩
        have hchLt : ∀ j (_hj : j < nr.a1.toNat)
            (h : nr.a0.toNat + j < (d.poolForNode cur.toNat).size),
            ((d.poolForNode cur.toNat)[nr.a0.toNat + j]'h).toNat < cur.toNat := by
          rcases hpoolCh with ⟨hdtU, _, _, _⟩ | ⟨_, _, hch⟩
          · rw [hopOr] at hdtU; exact absurd hdtU (by decide)
          · exact hch
        c0_hfast_nogrp_nobound; c0_hcall hPoolBase
        refine ⟨in0, cert, _, hctxFull.1, hmIC, ?_⟩
        c0_hfast_nogrp_nobound; refine wp_loop_inv_same (ts := [i32])
          (fun (k, ()) => k.toNat ≤ nr.a1.toNat)
          (fun (k, ()) => nr.a1.toNat - k.toNat)
          (fun _ hJK => by c0_hfast_nogrp_nobound; exact hJK (0#32, ()) (Nat.zero_le _))
          (fun _ (k, ()) hkLe ihK => ?_)
        c0_hfast_nogrp_nobound; refine wp_ld_nr_a1 hmNode (congrArg (_ + ·) rfl) (ha1Eq ▸ ?_)
        frecipe cc_ret0_r herr0 hkLtB
        have hkLt : k.toNat < nr.a1.toNat := hkLtB
        refine wp_ld_nr_a0 hmNode rfl (ha0Eq ▸ ?_)
        c0_hfast_nogrp_nobound
        have ha0kNat : (BitVec.setWidth 64 nr.a0.toBitVec + BitVec.setWidth 64 k).toNat =
            nr.a0.toNat + k.toNat :=
          (bv64_add_le (A := 2 ^ 32) (B := 2 ^ 32)
            (by rw [bv32_setWidth64_toNat]; exact Nat.le_of_lt nr.a0.toBitVec.isLt)
            (by rw [bv32_setWidth64_toNat]; exact Nat.le_of_lt k.isLt) (by decide)).trans
            (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; rfl)
        have hidxPool : nr.a0.toNat + k.toNat < (d.poolForNode cur.toNat).size :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLt nr.a0.toNat) hpoolLe
        refine wp_call_rd_pool_at hRd32 hctxFull hmIC rfl ha0kNat hidxPool ?_
        let lk := (d.poolForNode cur.toNat)[nr.a0.toNat + k.toNat]'hidxPool
        have hlkLt : lk.toNat < cur.toNat := hchLt k.toNat hkLt hidxPool
        c0_hfast_nogrp_nobound; c0_hcall hLitEq
        refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
          hctxFull, Nat.lt_trans hlkLt hcurLt, hmIC, ?_⟩
        c0_hsplit_nobound
        · c0_hfast_nogrp_nobound
          have hlkT : Pconcl lk.toNat := by
            dsimp only [Pconcl, d]; rw [← hwantB]; exact bool_of_ite1 hc
          exact hQ 1#64 (Or.inr rfl) (fun _ =>
            Or.inr (hcont (DagOrHasDisjunct.pooled
              hcurLt hnr hopOr har3 hkLt
              (Array.getElem?_eq_getElem hidxPool)
              (Nat.lt_trans hlkLt hcurLt) hlkT)))
        · c0_hfast_nogrp_nobound
          have hkSucc : (k + 1#32).toNat = k.toNat + 1 :=
            bv32_succ_toNat hkLt nr.a1.toBitVec.isLt
          exact ihK (k + 1#32, ())
            (by dsimp only; rw [hkSucc]; exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _))
            (by (try dsimp only); rw [hkSucc]; exact hkLt)

/-! ## 5. Congruence Closure (`CC01`) Dispatcher (`10. cpc_check_sub_cc_wp`) -/
private def ccMapTids (cert : List UInt8) (baseOff nCc : Nat) : List UInt32 :=
  (List.range nCc).map fun u => UInt32.ofNat (auxRd32 cert (baseOff + 4 * u)).toNat
private theorem ccMapTids_length (cert : List UInt8) (baseOff nCc : Nat) :
    (ccMapTids cert baseOff nCc).length = nCc := by
  simp [ccMapTids]
private theorem ccMapTids_getD (cert : List UInt8) (baseOff nCc u : Nat) (hu : u < nCc) :
    (ccMapTids cert baseOff nCc).getD u 0 =
      UInt32.ofNat (auxRd32 cert (baseOff + 4 * u)).toNat := by
  unfold ccMapTids; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu]; rfl
private theorem sym_rec_end_le {nS nSy nN i poolOff len : Nat} (hi : i < nSy)
    (hpool : poolOff = 64 + 16 * (nS + nSy + nN)) (hle : poolOff ≤ len) :
    64 + 16 * (nS + i) + 16 ≤ len := by
  rw [Nat.add_assoc, ← Nat.mul_succ]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16
    (Nat.le_trans (Nat.add_le_add_left hi nS) (Nat.le_add_right _ nN))) 64) (hpool ▸ hle)
private theorem focus_rawSymRec_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {csym : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hcsym : csym < (⟨p, c⟩ : DagView).nSyms)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) :
    let ph := (probHdrAt in0).toWire
    let ch := (certHdrAt cert).toWire
    let addr :=
      if csym < ph.nSyms.toNat then
        in0Ptr + BitVec.ofNat 64 (64 + 16 * (ph.nSorts.toNat + csym))
      else
        certPtr + BitVec.ofNat 64 (64 + 16 * (ch.nSortsX.toNat + (csym - ph.nSyms.toNat)))
    csym < rawSymBound true in0 cert ∧
    (∃ Rsym, (bytes addr (rawSymRec in0 cert csym).toBytes ⋆ Rsym) m) ∧
    (∃ yr, (⟨p, c⟩ : DagView).symRec? csym = some yr ∧
      ((rawSymRec in0 cert csym).kind_arity >>> 8) = yr.arity.toBitVec) := by
  dsimp only; have hinv := rawDagCtx_inv hctx; dsimp only at hinv
  rcases hinv with ⟨_, _, hpHdr, hcHdr, _, hsyP, _, _, _, _, _, hsyC, _, _, _, _,
    _, _, _, _, _, _, _⟩
  rcases hctx with ⟨hdag, hsp, hdc, _, _, _⟩
  have hdagCopy := hdag
  unfold RawDagFramed at hdagCopy; dsimp only at hdagCopy; simp only [↓reduceIte] at hdagCopy
  rcases hdagCopy with ⟨hpf, hin0Fit, hcf, hcertFit, _, _, _⟩
  rcases probLayout_bounds hpf with ⟨_, _, _, hpoolP, _, hplP, _, halP, _, hallP, _, _, hltotP, _,
    htotLeP⟩
  rcases certLayout_bounds hcf with ⟨_, _, _, hpoolC, _, hplC, _, hslC, _, hsalC, _, hatotC, _,
    htotEqC⟩
  have hcsymSz : csym < p.syms.size + c.symsX.size := by
    unfold DagView.nSyms at hcsym; exact hcsym
  have hcsymBnd : csym < rawSymBound true in0 cert := by
    unfold rawSymBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr, ← hsyP, ← hsyC]; exact hcsymSz
  have hmem : ∃ Rsym,
      (bytes (if csym < (probHdrAt in0).toWire.nSyms.toNat then
          in0Ptr + BitVec.ofNat 64 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat + csym))
        else
          certPtr + BitVec.ofNat 64 (64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat +
            (csym - (probHdrAt in0).toWire.nSyms.toNat))))
        (rawSymRec in0 cert csym).toBytes ⋆ Rsym) m := by
    by_cases hlt : csym < (probHdrAt in0).toWire.nSyms.toNat
    · simp only [hlt, ↓reduceIte, rawSymRec]
      have hpoolLeP : (probHdrAt in0).toWire.layout.poolOff ≤ in0.length :=
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hplP
          (Nat.le_trans (halP ▸ Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hallP
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hltotP htotLeP))))))
      have hmIn0 : (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m := by fperm hm
      exact ⟨_, bytes_focus_symRec (sym_rec_end_le hlt hpoolP hpoolLeP)
        (len_le_2_64 hin0Fit) hmIn0⟩
    · simp only [hlt, ↓reduceIte, rawSymRec]
      have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m := by fperm hm
      unfold rawSymBound at hcsymBnd; simp only [↓reduceIte] at hcsymBnd
      have hsubLt : csym - (probHdrAt in0).toWire.nSyms.toNat <
          (certHdrAt cert).toWire.nSymsX.toNat :=
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) hcsymBnd
      have hpoolLeC : (certHdrAt cert).toWire.layout.poolXOff ≤ cert.length :=
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hplC
          (Nat.le_trans (hslC ▸ Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hsalC
              (Nat.le_trans (Nat.le_add_right _ _) (htotEqC ▸ hatotC))))))
      exact ⟨_, bytes_focus_symRec (sym_rec_end_le hsubLt hpoolC hpoolLeC)
        (len_le_2_64 hcertFit) hmCert⟩
  have hyr : ∃ yr, (⟨p, c⟩ : DagView).symRec? csym = some yr := by
    unfold DagView.symRec?; dsimp only; by_cases hlt : csym < p.syms.size
    · exact ⟨p.syms[csym], by simp [hlt]⟩
    · have hltX : csym - p.syms.size < c.symsX.size :=
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) hcsymSz
      exact ⟨c.symsX[csym - p.syms.size], by simp [hlt, hltX]⟩
  rcases hyr with ⟨yr, hyrEq⟩
  have hw := rawSymRec_toWire?_of_decode hsp hdc hcsymSz
  rw [hyrEq] at hw
  have harEq : ((rawSymRec in0 cert csym).kind_arity >>> 8) = yr.arity.toBitVec := by
    unfold CpcSymRec.toWire? SymRec.ofRaw? at hw
    rcases Option.bind_eq_some_iff.mp hw with ⟨_, _, hw'⟩
    cases Option.some.inj hw'; rfl
  exact ⟨hcsymBnd, hmem, yr, hyrEq, harEq⟩
private def CcNodeWireOk (p : Prob) (c : Cert) (cert : List UInt8)
    (auxOff ccOff mapOff nCc u : Nat) : Prop :=
  let d : DagView := ⟨p, c⟩
  let mapTids := ccMapTids cert (auxOff + mapOff) nCc
  let tid := mapTids.getD u 0
  tid.toNat < d.nNodes ∧
  let tag := (auxRd32 cert (auxOff + ccOff + 4 * (6 + 4 * u))).toNat
  let csym := (auxRd32 cert (auxOff + ccOff + 4 * (6 + 4 * u + 1))).toNat
  let ca0 := (auxRd32 cert (auxOff + ccOff + 4 * (6 + 4 * u + 2))).toNat
  let ca1 := (auxRd32 cert (auxOff + ccOff + 4 * (6 + 4 * u + 3))).toNat
  (tag = 0 ∧ csym = tid.toNat) ∨
  (tag = 1 ∧ ca0 < u ∧ csym < d.nSyms ∧
    ∃ yr nr, d.symRec? csym = some yr ∧ yr.arity = 1 ∧
      d.nodeRec? tid.toNat = some nr ∧
      nr.ar = .symApp ∧ nr.op = NodeOp.symApp.toUInt16 ∧ nr.a1 = 2 ∧
      (d.poolForNode tid.toNat)[nr.a0.toNat]? = some (UInt32.ofNat csym) ∧
      (d.poolForNode tid.toNat)[nr.a0.toNat + 1]? = some (mapTids.getD ca0 0)) ∨
  (tag = 2 ∧ ca0 < u ∧ ca1 < u ∧ csym < d.nSyms ∧
    ∃ yr nr, d.symRec? csym = some yr ∧ yr.arity = 2 ∧
      d.nodeRec? tid.toNat = some nr ∧
      nr.ar = .symApp ∧ nr.op = NodeOp.symApp.toUInt16 ∧ nr.a1 = 3 ∧
      (d.poolForNode tid.toNat)[nr.a0.toNat]? = some (UInt32.ofNat csym) ∧
      (d.poolForNode tid.toNat)[nr.a0.toNat + 1]? = some (mapTids.getD ca0 0) ∧
      (d.poolForNode tid.toNat)[nr.a0.toNat + 2]? = some (mapTids.getD ca1 0))
private abbrev CcClauseJustEq (d : DagView) (premTerms : List TermId) (concl : TermId)
    (mapTids : List UInt32) (u v : Nat) (b : Bool) : Prop :=
  DagClauseJustifies d premTerms concl
    (fun ft => subLitJustifiesEqB d ft (mapTids.getD u 0) (mapTids.getD v 0) b = true)
    (fun ct => subLitJustifiesEqB d ct (mapTids.getD u 0) (mapTids.getD v 0) (!b) = true)
private theorem cpcWork_focus_cc_solve {in0Ptr certPtr workPtr workLen ccPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {c : Cert} {ws : CpcWork}
    {ccByteOff ccLen swLen : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hccPtr : ccPtr = certPtr + BitVec.ofNat 64 ccByteOff)
    (hccEnd : ccByteOff + ccLen ≤ cert.length)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hwlLe : (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat)
    (htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32)
    (hswLe : swLen ≤ workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
        ws ⋆ F) m) :
    ∃ (wb : List UInt8) (Fcc : Mem 64 → Prop),
      ((cert.drop ccByteOff).take ccLen).length = ccLen ∧ wb.length = swLen ∧
      (bytes ccPtr ((cert.drop ccByteOff).take ccLen) ⋆ bytes 0#64 [] ⋆
        bytes (workPtr + BitVec.ofNat 64
          (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) wb ⋆ Fcc) m ∧
      ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes ccPtr ((cert.drop ccByteOff).take ccLen) ⋆ bytes 0#64 [] ⋆
          bytes (workPtr + BitVec.ofNat 64
            (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) wb' ⋆ Fcc) m' →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
            (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
            ws ⋆ F) m' := by
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  have hscrLe : wl.scratchOff ≤ workLen.toNat := Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have hscrFit : (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat + remScr < 2 ^ 64 := by
    have hscrLt64 : wl.scratchOff < 2 ^ 64 := Nat.lt_of_le_of_lt hscrLe workLen.isLt
    have haddLt : workPtr.toNat + wl.scratchOff < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hscrLe _) hworkFit
    rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt hscrLt64, Nat.mod_eq_of_lt haddLt,
      Nat.add_assoc, Nat.add_sub_of_le hscrLe]
    exact hworkFit
  rcases cpc_sub_aux_two_spans_ok (auxOff := 0) (o1 := ccByteOff) (l1 := ccLen) (o2 := 0) (l2 := 0)
      (p2 := certPtr + 0#64) (by simpa using hccPtr) rfl (by simpa using hccEnd) (Nat.zero_le _)
      (Or.inl rfl) hcertFit hscrFit hswLe hm with
    ⟨hccLenEq, _, wb, Rsub, hwbLen, hmSub, hRest⟩
  simp only [Nat.zero_add, sliceBytes, List.drop_zero, List.take_zero] at hccLenEq hmSub hRest
  refine ⟨wb, Rsub, hccLenEq, hwbLen, ?_, fun wb' m' hwb'L hm' => ?_⟩
  · rw [bytes_nil] at hmSub ⊢; exact hmSub
  · rw [bytes_nil] at hm' hRest; exact hRest wb' m' (hwb'L.trans hwbLen) hm'
private theorem subCc_close_witness {p : Prob} {c : Cert} {s : StepRec} {premTerms : List TermId}
    {cert : List UInt8} {args : SubCcArgs} {ps : List (BitVec 32)} {nEqs nDiseqs glhs grhs : Nat}
    (hargs : s.subCcArgs? = some args)
    (hauxEnd : c.header.layout.auxOff + args.auxOff + args.auxLen ≤ cert.length)
    (hnCcPos : 1 ≤ args.nCcNodes)
    (hbo : bytesOf (t := i32) ps =
      (cert.drop (c.header.layout.auxOff + args.auxOff)).take args.auxLen)
    (hvalid : CC.CcCheckValid ps)
    (hccLen : args.auxLen = 4 * (6 + 4 * args.nCcNodes + 2 * nEqs + 2 * nDiseqs))
    (h1 : (auxRd32 cert (c.header.layout.auxOff + args.auxOff + 4)).toNat = args.nCcNodes)
    (h2 : (auxRd32 cert (c.header.layout.auxOff + args.auxOff + 8)).toNat = nEqs)
    (h3 : (auxRd32 cert (c.header.layout.auxOff + args.auxOff + 12)).toNat = nDiseqs)
    (h4 : (auxRd32 cert (c.header.layout.auxOff + args.auxOff + 16)).toNat = glhs)
    (h5 : (auxRd32 cert (c.header.layout.auxOff + args.auxOff + 20)).toNat = grhs)
    (hnodes : ∀ u < args.nCcNodes,
      CcNodeWireOk p c cert c.header.layout.auxOff args.auxOff args.nodeMapOff args.nCcNodes u)
    (heqs : ∀ k < nEqs,
      let ew := 6 + 4 * args.nCcNodes + 2 * k
      let eu := (auxRd32 cert (c.header.layout.auxOff + args.auxOff + 4 * ew)).toNat
      let ev := (auxRd32 cert (c.header.layout.auxOff + args.auxOff + 4 * (ew + 1))).toNat
      let mapTids := ccMapTids cert (c.header.layout.auxOff + args.nodeMapOff) args.nCcNodes
      eu < args.nCcNodes ∧ ev < args.nCcNodes ∧
      CcClauseJustEq ⟨p, c⟩ premTerms s.header.concl mapTids eu ev false)
    (hgoal :
      let mapTids := ccMapTids cert (c.header.layout.auxOff + args.nodeMapOff) args.nCcNodes
      (0 < nDiseqs ∧ ∀ j < nDiseqs,
        let dw := 6 + 4 * args.nCcNodes + 2 * nEqs + 2 * j
        let du := (auxRd32 cert (c.header.layout.auxOff + args.auxOff + 4 * dw)).toNat
        let dv := (auxRd32 cert (c.header.layout.auxOff + args.auxOff + 4 * (dw + 1))).toNat
        du < args.nCcNodes ∧ dv < args.nCcNodes ∧
        CcClauseJustEq ⟨p, c⟩ premTerms s.header.concl mapTids du dv true) ∨
      (nDiseqs = 0 ∧ glhs < args.nCcNodes ∧ grhs < args.nCcNodes ∧
        CcClauseJustEq ⟨p, c⟩ premTerms s.header.concl mapTids glhs grhs true)) :
    RawSubCcStepOk p c s premTerms := by
  let auxOff := c.header.layout.auxOff
  let mapTids := ccMapTids cert (auxOff + args.nodeMapOff) args.nCcNodes
  have hboLen : (bytesOf (t := i32) ps).length = 4 * ps.length := bytesOf_length (t := i32) ps
  have hsliceLen : ((cert.drop (auxOff + args.auxOff)).take args.auxLen).length = args.auxLen :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hauxEnd)
  have hpsLen : ps.length = 6 + 4 * args.nCcNodes + 2 * nEqs + 2 * nDiseqs :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (by rw [← hboLen, hbo, hsliceLen, hccLen])
  have hbo' : bytesOf (t := i32) ps = (cert.drop (auxOff + args.auxOff)).take (4 * ps.length) := by
    rw [hbo, hccLen, hpsLen]
  have hwordAt : ∀ {w : Nat}, w < ps.length →
      (ps.getD w 0#32).toNat = (auxRd32 cert (auxOff + args.auxOff + 4 * w)).toNat := by
    intro w hw
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw, Option.getD_some,
      auxRd32_slice_i32 (by rw [hpsLen, ← hccLen]; exact hauxEnd) hbo' hw,
      bv32_setWidth64_toNat]
  have h15 : ∀ {k}, k ≤ 5 → k < ps.length := fun hk =>
    Nat.lt_of_le_of_lt hk (Nat.lt_of_lt_of_le (by decide : 5 < 6) (by
      rw [hpsLen]
      exact Nat.le_trans (Nat.le_trans (Nat.le_add_right 6 _) (Nat.le_add_right _ _))
        (Nat.le_add_right _ _)))
  have hp1 : (ps.getD 1 0#32).toNat = args.nCcNodes := by
    rw [hwordAt (h15 (by decide))]; simpa using h1
  have hp2 : (ps.getD 2 0#32).toNat = nEqs := by
    rw [hwordAt (h15 (by decide))]; simpa using h2
  have hp3 : (ps.getD 3 0#32).toNat = nDiseqs := by
    rw [hwordAt (h15 (by decide))]; simpa using h3
  have hp4 : (ps.getD 4 0#32).toNat = glhs := by
    rw [hwordAt (h15 (by decide))]; simpa using h4
  have hp5 : (ps.getD 5 0#32).toNat = grhs := by
    rw [hwordAt (h15 (by decide))]; simpa using h5
  refine ⟨args, ps, mapTids, hargs, hnCcPos, ccMapTids_length _ _ _, hvalid,
    by rw [hp2, hp3]; exact hpsLen, hp1, ?_, ?_, ?_⟩
  · intro u hu; have hnu := hnodes u hu; unfold CcNodeWireOk at hnu; dsimp only at hnu ⊢
    have h4u : ∀ {r}, r ≤ 3 → 6 + 4 * u + r < ps.length := fun hr => by
      rw [hpsLen, Nat.add_assoc 6]
      exact Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (mul_add_lt_mul hu (Nat.lt_of_le_of_lt hr (by decide : 3 < 4))) 6)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    rw [hwordAt (Nat.add_zero _ ▸ h4u (r := 0) (by decide)),
        hwordAt (h4u (r := 1) (by decide)),
        hwordAt (h4u (r := 2) (by decide)), hwordAt (h4u (r := 3) (by decide))]; exact hnu
  · intro k hk; rw [hp2] at hk; dsimp only
    have h2k : ∀ {r}, r ≤ 1 → 6 + 4 * args.nCcNodes + 2 * k + r < ps.length := fun hr => by
      rw [hpsLen, Nat.add_assoc (6 + 4 * args.nCcNodes)]
      exact Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (mul_add_lt_mul hk (Nat.lt_of_le_of_lt hr (by decide : 1 < 2))) _)
        (Nat.le_add_right _ _)
    rw [hwordAt (Nat.add_zero _ ▸ h2k (r := 0) (by decide)),
        hwordAt (h2k (r := 1) (by decide))]; exact heqs k hk
  · rw [hp2, hp3, hp4, hp5]
    rcases hgoal with ⟨hpos, hdiseqs⟩ | ⟨hz, hgl⟩
    · left; refine ⟨hpos, fun k hk => ?_⟩; dsimp only
      have h2d : ∀ {r}, r ≤ 1 → 6 + 4 * args.nCcNodes + 2 * nEqs + 2 * k + r < ps.length :=
        fun hr => by
          rw [hpsLen, Nat.add_assoc (6 + 4 * args.nCcNodes + 2 * nEqs)]
          exact Nat.add_lt_add_left
            (mul_add_lt_mul hk (Nat.lt_of_le_of_lt hr (by decide : 1 < 2))) _
      rw [hwordAt (Nat.add_zero _ ▸ h2d (r := 0) (by decide)),
          hwordAt (h2d (r := 1) (by decide))]; exact hdiseqs k hk
    · exact Or.inr ⟨hz, hgl⟩
private theorem op_ar_eq_symApp {rawOpAr : BitVec 32} {nr : NodeRec}
    (hlo : (rawOpAr &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat)
    (hhi : (rawOpAr >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat)
    (heq : rawOpAr = 0x00060001#32) : nr.ar = .symApp ∧ nr.op = NodeOp.symApp.toUInt16 := by
  have h1 : BitVec.ofNat 32 nr.op.toNat = 1#32 := by rw [← hlo, heq]; rfl
  have h2 : BitVec.ofNat 32 nr.ar.toUInt16.toNat = 6#32 := by rw [← hhi, heq]; rfl
  have hopN : nr.op.toNat = 1 := by
    have htn := congrArg BitVec.toNat h1
    rwa [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans nr.op.toNat_lt (by decide : 2 ^ 16 < 2 ^ 32))] at htn
  have harN : nr.ar.toUInt16.toNat = 6 := by
    have htn := congrArg BitVec.toNat h2
    rwa [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans nr.ar.toUInt16.toNat_lt (by decide : 2 ^ 16 < 2 ^ 32))] at htn
  have har : nr.ar = .symApp := by
    cases hc : nr.ar <;> rw [hc] at harN <;> first | rfl | cases harN
  exact ⟨har, UInt16.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hopN)⟩
private theorem subCcArgs_of_step {s : StepRec} {cert : List UInt8} {baseW : Nat}
    (hsz : s.args.size = s.header.nArg.toNat) (hna : s.header.nArg.toNat = 4)
    (hargAt : ∀ j (hj : j < s.args.size),
      s.args[j] = UInt32.ofNat (u32AtBytes cert (baseW + j))) :
    s.subCcArgs? = some
      ⟨u32AtBytes cert baseW, u32AtBytes cert (baseW + 1),
       u32AtBytes cert (baseW + 2), u32AtBytes cert (baseW + 3)⟩ := by
  have hsz4 : s.args.size = 4 := hsz.trans hna
  unfold StepRec.subCcArgs?; simp only [hsz4, ↓reduceDIte]
  have hnat : ∀ k, (UInt32.ofNat (u32AtBytes cert k)).toNat = u32AtBytes cert k := fun k =>
    Nat.mod_eq_of_lt (u32AtBytes_lt _ _)
  rw [hargAt 0 (hsz4 ▸ by decide), hargAt 1 (hsz4 ▸ by decide),
    hargAt 2 (hsz4 ▸ by decide), hargAt 3 (hsz4 ▸ by decide),
    hnat, hnat, hnat, hnat, Nat.add_zero]
private theorem ccMapTids_ofBitVec_setWidth32 (cert : List UInt8) (baseOff nCc idx : Nat)
    (hidx : idx < nCc) :
    UInt32.ofBitVec (BitVec.setWidth 32 (auxRd32 cert (baseOff + 4 * idx))) =
      (ccMapTids cert baseOff nCc).getD idx 0 := by
  rw [ccMapTids_getD _ _ _ _ hidx]
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  change _ = (auxRd32 cert (baseOff + 4 * idx)).toNat % 2 ^ 32
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (auxRd32_lt cert (baseOff + 4 * idx))]
private theorem cc_w1_toNat (nCc : BitVec 64) (h1 : nCc.toNat ≤ 0x04000000) :
    ((6 : Val i64) + (nCc <<< (2 : Val i64))).toNat = 6 + 4 * nCc.toNat := by
  have hs1 := bv64_shl2_le h1 (by decide)
  exact (bv64_add_le (A := 6) (B := 4 * 0x04000000) (by decide)
    (hs1 ▸ Nat.mul_le_mul_left 4 h1) (by decide)).trans (by rw [hs1]; rfl)
private theorem cc_w2_toNat (nCc k : BitVec 64)
    (h1 : nCc.toNat ≤ 0x04000000) (h2 : k.toNat ≤ 0x04000000) :
    (((6 : Val i64) + (nCc <<< (2 : Val i64))) + (k <<< (1 : Val i64))).toNat =
      6 + 4 * nCc.toNat + 2 * k.toNat := by
  have hw1 := cc_w1_toNat nCc h1; have hs2 := bv64_shl1_le h2 (by decide)
  exact (bv64_add_le (A := 6 + 4 * 0x04000000) (B := 2 * 0x04000000)
    (hw1 ▸ Nat.add_le_add_left (Nat.mul_le_mul_left 4 h1) 6)
    (hs2 ▸ Nat.mul_le_mul_left 2 h2) (by decide)).trans (by rw [hw1, hs2])
private theorem cc_w3_toNat (nCc nEqs j : BitVec 64)
    (h1 : nCc.toNat ≤ 0x04000000) (h2 : nEqs.toNat ≤ 0x04000000) (h3 : j.toNat ≤ 0x04000000) :
    ((((6 : Val i64) + (nCc <<< (2 : Val i64))) + (nEqs <<< (1 : Val i64))) +
      (j <<< (1 : Val i64))).toNat = 6 + 4 * nCc.toNat + 2 * nEqs.toNat + 2 * j.toNat := by
  have hw2 := cc_w2_toNat nCc nEqs h1 h2; have hs3 := bv64_shl1_le h3 (by decide)
  exact (bv64_add_le (A := 6 + 4 * 0x04000000 + 2 * 0x04000000) (B := 2 * 0x04000000)
    (hw2 ▸ Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h1) 6)
      (Nat.mul_le_mul_left 2 h2))
    (hs3 ▸ Nat.mul_le_mul_left 2 h3) (by decide)).trans (by rw [hw2, hs3])
private theorem cc_shl2_add_toNat {w rv : BitVec 64} {W R : Nat}
    (hw : w.toNat = W) (hW : W ≤ 0x30000000) (hrv : rv.toNat = R) (hR : R ≤ 3) :
    ((w + rv) <<< (2 : Val i64)).toNat = 4 * (W + R) := by
  have ha : (w + rv).toNat = W + R :=
    (bv64_add_le (A := 0x30000000) (B := 3) (hw ▸ hW) (hrv ▸ hR) (by decide)).trans
      (by rw [hw, hrv])
  exact (bv64_shl2_le (M := 0x30000000 + 3) (ha ▸ Nat.add_le_add hW hR) (by decide)).trans
    (by rw [ha])
private theorem cc_expected_bytes_toNat (nCc nEqs nDi : BitVec 64)
    (h1 : nCc.toNat ≤ 0x04000000) (h2 : nEqs.toNat ≤ 0x04000000) (h3 : nDi.toNat ≤ 0x04000000) :
    (((((6 : Val i64) + (nCc <<< (2 : Val i64))) + (nEqs <<< (1 : Val i64))) +
      (nDi <<< (1 : Val i64))) <<< (2 : Val i64)).toNat =
      4 * (6 + 4 * nCc.toNat + 2 * nEqs.toNat + 2 * nDi.toNat) := by
  have hw := cc_w3_toNat nCc nEqs nDi h1 h2 h3
  exact (bv64_shl2_le (M := 6 + 4 * 0x04000000 + 2 * 0x04000000 + 2 * 0x04000000)
    (hw ▸ Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h1) 6)
      (Nat.mul_le_mul_left 2 h2)) (Nat.mul_le_mul_left 2 h3)) (by decide)).trans (by rw [hw])
private theorem cc_rec_off0_toNat {u : BitVec 64} (hu : u.toNat ≤ 0x04000000) :
    (((6 : Val i64) + (u <<< (2 : Val i64))) <<< (2 : Val i64)).toNat = 4 * (6 + 4 * u.toNat) := by
  have hw := cc_w1_toNat u hu
  exact (bv64_shl2_le (M := 6 + 4 * 0x04000000)
    (hw ▸ Nat.add_le_add_left (Nat.mul_le_mul_left 4 hu) 6) (by decide)).trans (by rw [hw])
private theorem cc_rec_offK_toNat (r : Nat) {u rv : BitVec 64}
    (hu : u.toNat ≤ 0x04000000) (hrv : rv.toNat = r) (hr : r ≤ 3) :
    ((((6 : Val i64) + (u <<< (2 : Val i64))) + rv) <<< (2 : Val i64)).toNat =
      4 * (6 + 4 * u.toNat + r) :=
  cc_shl2_add_toNat (cc_w1_toNat u hu)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hu) 6) (by decide)) hrv hr
private theorem cc_eq_off0_toNat (nCc k : BitVec 64)
    (h1 : nCc.toNat ≤ 0x04000000) (h2 : k.toNat ≤ 0x04000000) :
    ((((6 : Val i64) + (nCc <<< (2 : Val i64))) + (k <<< (1 : Val i64))) <<<
      (2 : Val i64)).toNat = 4 * (6 + 4 * nCc.toNat + 2 * k.toNat) := by
  have hw := cc_w2_toNat nCc k h1 h2
  exact (bv64_shl2_le (M := 6 + 4 * 0x04000000 + 2 * 0x04000000)
    (hw ▸ Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h1) 6)
      (Nat.mul_le_mul_left 2 h2)) (by decide)).trans (by rw [hw])
private theorem cc_eq_off1_toNat (nCc k : BitVec 64)
    (h1 : nCc.toNat ≤ 0x04000000) (h2 : k.toNat ≤ 0x04000000) :
    (((((6 : Val i64) + (nCc <<< (2 : Val i64))) + (k <<< (1 : Val i64))) +
      (1 : Val i64)) <<< (2 : Val i64)).toNat = 4 * (6 + 4 * nCc.toNat + 2 * k.toNat + 1) :=
  cc_shl2_add_toNat (cc_w2_toNat nCc k h1 h2)
    (Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h1) 6)
      (Nat.mul_le_mul_left 2 h2)) (by decide)) rfl (by decide)
private theorem cc_diseq_off1_toNat (nCc nEqs j : BitVec 64)
    (h1 : nCc.toNat ≤ 0x04000000) (h2 : nEqs.toNat ≤ 0x04000000) (h3 : j.toNat ≤ 0x04000000) :
    ((((((6 : Val i64) + (nCc <<< (2 : Val i64))) + (nEqs <<< (1 : Val i64))) +
      (j <<< (1 : Val i64))) + (1 : Val i64)) <<< (2 : Val i64)).toNat =
      4 * (6 + 4 * nCc.toNat + 2 * nEqs.toNat + 2 * j.toNat + 1) :=
  cc_shl2_add_toNat (cc_w3_toNat nCc nEqs j h1 h2 h3)
    (Nat.le_trans (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h1) 6) (Nat.mul_le_mul_left 2 h2))
      (Nat.mul_le_mul_left 2 h3)) (by decide)) rfl (by decide)
private theorem wp_cc_call_sym_addr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hSymAddr : Γ.Has "cpc_sym_addr" cpcSymAddrSpec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {Ric : Mem 64 → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hmIC : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Ric) m)
    (htotSy32 : (⟨p, c⟩ : DagView).nSyms < 2 ^ 32)
    {csymBv : BitVec 64} (hcsymLt : csymBv.toNat < (⟨p, c⟩ : DagView).nSyms)
    {a0 a1 : Arg Val i64} {a2 : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (ha0 : a0.val = in0Ptr) (ha1 : a1.val = certPtr) (ha2 : a2.val = BitVec.setWidth 32 csymBv)
    (hk : ∀ (saddr : BitVec 64) (yr : SymRec) (Rsym : Mem 64 → Prop),
      (⟨p, c⟩ : DagView).symRec? csymBv.toNat = some yr →
      (bytes saddr (rawSymRec in0 cert csymBv.toNat).toBytes ⋆ Rsym) m →
      ((rawSymRec in0 cert csymBv.toNat).kind_arity >>> 8) = yr.arity.toBitVec →
      wp Γ Q X (k (saddr, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64])
      "cpc_sym_addr" (a0, a1, a2, ()) k) m := by
  rcases focus_rawSymRec_props hctx hcsymLt hmIC with ⟨hcsymBnd, ⟨Rsym, hmSym⟩, yr, hyrEq, hyrArEq⟩
  have h32 : (BitVec.setWidth 32 csymBv).toNat = csymBv.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hcsymLt htotSy32)]
  apply wp_call_of_spec; dsimp only [vals]; rw [ha0, ha1, ha2]; apply hSymAddr
  refine ⟨in0, cert, Ric, hctx.1, by rw [h32]; exact hcsymBnd, hmIC, ?_⟩
  rw [h32]; exact hk _ yr Rsym hyrEq hmSym hyrArEq
private theorem wp_cc_load_sym_ka {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {saddr : BitVec 64} {rawS : CpcSymRec} {Rsym : Mem 64 → Prop}
    (hmSym : (bytes saddr rawS.toBytes ⋆ Rsym) m)
    {ptr : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hptr : ptr.val = saddr + 4#64) (hk : wp Γ Q X (k rawS.kind_arity) m) :
    wp Γ Q X (.load i32 ptr k) m :=
  wp_load_bytes_off 4 rfl (by decide) hmSym hptr
    (by rw [rawS.toBytes_length]; decide) (by rw [rawS.toBytes_length]; decide)
    rawS.slice_kind_arity hk
private theorem wp_cc_call_node_addr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {Rbufs : Mem 64 → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ Rbufs) m)
    {tid32 : BitVec 32} (htidLt : tid32.toNat < (⟨p, c⟩ : DagView).nNodes)
    (htidBnd : tid32.toNat < rawNodeBound true in0 cert)
    {a0 a1 : Arg Val i64} {a2 : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (ha0 : a0.val = in0Ptr) (ha1 : a1.val = certPtr) (ha2 : a2.val = tid32)
    (hk : ∀ (naddr : BitVec 64) (nr : NodeRec) (Rnode : Mem 64 → Prop),
      (⟨p, c⟩ : DagView).nodeRec? tid32.toNat = some nr →
      (bytes naddr (rawNodeRec in0 cert tid32.toNat).toBytes ⋆ Rnode) m →
      (rawNodeRec in0 cert tid32.toNat).a0 = nr.a0.toBitVec →
      (rawNodeRec in0 cert tid32.toNat).a1 = nr.a1.toBitVec →
      ((rawNodeRec in0 cert tid32.toNat).op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat →
      ((rawNodeRec in0 cert tid32.toNat).op_ar >>> 16) =
        BitVec.ofNat 32 nr.ar.toUInt16.toNat →
      (nr.ar = .symApp →
        nr.a0.toNat + nr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode tid32.toNat).size) →
      wp Γ Q X (k (naddr, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64])
      "cpc_node_addr" (a0, a1, a2, ()) k) m := by
  obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hctx.1 htidBnd hmBufs
  rcases nodeRec_of_lt_nNodes (p := p) (c := c) (tid := tid32.toNat) htidLt with ⟨nr, hnr⟩
  have hnb := nodeRec_bounds_of_rawDagCtx hctx htidLt hnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _, _, _, _, _, _, _, hSymAppB⟩
  apply wp_call_of_spec; dsimp only [vals]; rw [ha0, ha1, ha2]; apply hAddr
  refine ⟨true, in0, cert, Rbufs, hctx.1, htidBnd, hmBufs, ?_⟩
  exact hk _ nr Rnode hnr hmNode ha0Eq ha1Eq hopLo hopHi (fun har => (hSymAppB har).2.2.1)
private theorem wp_cc_call_pool_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hRd : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {Ric : Mem 64 → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hmIC : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Ric) m)
    {tid idx : Nat} (_htidLt : tid < (⟨p, c⟩ : DagView).nNodes)
    (hidxLt : idx < ((⟨p, c⟩ : DagView).poolForNode tid).size)
    {a0 a1 : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (ha0 : a0.val = rawLocalPoolBase
      (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ tid)) in0Ptr certPtr in0 cert)
    (ha1 : a1.val.toNat = idx)
    (hk : ∀ (rawW : Nat), rawW < 2 ^ 32 →
      ((⟨p, c⟩ : DagView).poolForNode tid)[idx]? = some (UInt32.ofNat rawW) →
      wp Γ Q X (k (BitVec.ofNat 32 rawW, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (a0, a1, ()) k) m := by
  refine wp_call_rd_pool_at hRd hctx hmIC ha0 ha1 hidxLt ?_
  let v := ((⟨p, c⟩ : DagView).poolForNode tid)[idx]'hidxLt
  have hvLt : v.toNat < 2 ^ 32 := UInt32.toNat_lt v
  have hvEq : BitVec.ofNat 32 v.toNat = v.toBitVec :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvLt]; rfl)
  rw [← hvEq]
  exact hk v.toNat hvLt (by rw [Array.getElem?_eq_getElem hidxLt, UInt32.ofNat_toNat])
private theorem pool_u32_eq_csym {d : DagView} {tid idx rawW : Nat}
    {csymBv : BitVec 64} (hraw32 : rawW < 2 ^ 32)
    (hEl : (d.poolForNode tid)[idx]? = some (UInt32.ofNat rawW))
    (hEq : BitVec.setWidth 64 (BitVec.ofNat 32 rawW) = csymBv) :
    (d.poolForNode tid)[idx]? = some (UInt32.ofNat csymBv.toNat) := by
  have hN := congrArg BitVec.toNat hEq
  rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraw32] at hN; rwa [hN] at hEl
private theorem pool_u32_eq_map {d : DagView} {tid idx rawW : Nat}
    {cert : List UInt8} {baseMapOff nCc ca : Nat} {mapVal : BitVec 64}
    (hraw32 : rawW < 2 ^ 32) (hEl : (d.poolForNode tid)[idx]? = some (UInt32.ofNat rawW))
    (hcaLt : ca < nCc) (hmapVal : mapVal = auxRd32 cert (baseMapOff + 4 * ca))
    (hEq : BitVec.setWidth 64 (BitVec.ofNat 32 rawW) = mapVal) :
    (d.poolForNode tid)[idx]? = some ((ccMapTids cert baseMapOff nCc).getD ca 0) := by
  rw [hEl, ccMapTids_getD _ _ _ _ hcaLt]
  have hN := congrArg BitVec.toNat hEq
  rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraw32, hmapVal] at hN; rw [hN]
private theorem u32_add_imm_toNat (u : UInt32) {k : Nat} {kv : Val i64}
    (hkv : kv.toNat = k) (hk : k ≤ 2) :
    (BitVec.setWidth 64 u.toBitVec + kv).toNat = u.toNat + k :=
  (bv64_add_le (A := 2 ^ 32) (B := 2)
    (by rw [bv32_setWidth64_toNat]; exact Nat.le_of_lt u.toBitVec.isLt) (hkv ▸ hk)
    (by decide)).trans (by rw [bv32_setWidth64_toNat, hkv]; rfl)
private theorem wp_cc_call_justify_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hJustEq : Γ.Has "cpc_justify_eq" cpcJustifyEqSpec)
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen stepPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx pos : Nat}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {F : Mem 64 → Prop}
    (hstepPtr : stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
        ws ⋆ F) m)
    {mapBase nCcN uIdx vIdx : Nat} (huLt : uIdx < nCcN) (hvLt : vIdx < nCcN)
    {a0 a1 : Arg Val i64} {a2 a3 a4 : Arg Val i32} {wantB : Bool}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (ha0 : a0.val = workPtr) (ha1 : a1.val = stepPtr)
    (ha2 : a2.val = BitVec.setWidth 32 (auxRd32 cert (mapBase + 4 * uIdx)))
    (ha3 : a3.val = BitVec.setWidth 32 (auxRd32 cert (mapBase + 4 * vIdx)))
    (ha4 : (a4.val != 0#32) = wantB)
    (hk : ∀ rJ : BitVec 64, (rJ = 0#64 ∨ rJ = 1#64) →
      (rJ = 1#64 → CcClauseJustEq ⟨p, c⟩ premTerms s.header.concl
        (ccMapTids cert mapBase nCcN) uIdx vIdx wantB) →
      wp Γ Q X (k (rJ, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32, i32, i32]) (bs := [i64])
      "cpc_justify_eq" (a0, a1, a2, a3, a4, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [ha0, ha1, ha2, ha3]; apply hJustEq
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
    in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
    ws, s, premTerms, F, hstepPtr, hact, hm, fun rJ hr01 hrOk => hk rJ hr01 fun hr1 => ?_⟩
  have hj := hrOk hr1; dsimp only at hj
  rwa [ha4, ccMapTids_ofBitVec_setWidth32 _ _ _ _ huLt,
       ccMapTids_ofBitVec_setWidth32 _ _ _ _ hvLt] at hj
private theorem cc_sub_wlen_le {p : Prob} {c : Cert} {workLen : BitVec 64}
    (htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32)
    (hwlLe : (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat) :
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : BitVec 64)) <<< (3 : BitVec 64)).toNat ≤
      workLen.toNat - wl.scratchOff := by
  intro wl
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  have hscrLe : wl.scratchOff ≤ workLen.toNat := Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have hscrLt64 : wl.scratchOff < 2 ^ 64 := Nat.lt_of_le_of_lt hscrLe workLen.isLt
  have hsubLe : BitVec.ofNat 64 wl.scratchOff ≤ workLen :=
    BitVec.le_def.mpr (by rw [bv64_ofNat_toNat_of_lt hscrLt64]; exact hscrLe)
  have hsubN : (workLen - BitVec.ofNat 64 wl.scratchOff).toNat = workLen.toNat - wl.scratchOff := by
    rw [BitVec.toNat_sub_of_le hsubLe, bv64_ofNat_toNat_of_lt hscrLt64]
  change (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : Nat)) <<< (3 : Nat)).toNat ≤ _
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hsubN,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ 8)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) workLen.isLt))]
  exact Nat.div_mul_le_self _ 8
private theorem cpc_cc_bounds_from_guards {certPtr : BitVec 64} {cert : List UInt8}
    {auxOff auxBytes ccOffN ccLenN mapOffN nCcN : Nat} {auxBytesBv : BitVec 32}
    (_hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (_hauxFit : auxOff + auxBytes ≤ cert.length) (hauxBv : auxBytesBv.toNat = auxBytes)
    (hccOff32 : ccOffN < 2 ^ 32) (hccLen32 : ccLenN < 2 ^ 32)
    (hmapOff32 : mapOffN < 2 ^ 32) (hnCc32 : nCcN < 2 ^ 32)
    (hccOffLeB : ¬ auxBytesBv.toNat % 2 ^ 64 < ccOffN % 2 ^ 32 % 2 ^ 64)
    (hccLenLeB : ¬ (2 ^ 64 - ccOffN % 2 ^ 32 % 2 ^ 64 + auxBytesBv.toNat) % 2 ^ 64 <
      ccLenN % 2 ^ 32 % 2 ^ 64)
    (hccLenGeB : ¬ ccLenN % 2 ^ 32 % 2 ^ 64 < (24 : BitVec 64).toNat)
    (hnCcNzB : ¬ BitVec.setWidth 64 (BitVec.ofNat 32 nCcN) = (0 : BitVec 64))
    (hnCcMaxB : ¬ (0x04000000 : BitVec 64).toNat < nCcN % 2 ^ 32 % 2 ^ 64)
    (hmapOffLeB : ¬ auxBytesBv.toNat % 2 ^ 64 < mapOffN % 2 ^ 32 % 2 ^ 64)
    (hmapLenLeB : ¬ (2 ^ 64 - mapOffN % 2 ^ 32 % 2 ^ 64 + auxBytesBv.toNat) % 2 ^ 64 <
      (BitVec.setWidth 64 (BitVec.ofNat 32 nCcN) <<< (2 : Val i64)).toNat) :
    let ccOffBv := BitVec.setWidth 64 (BitVec.ofNat 32 ccOffN)
    let ccLenBv := BitVec.setWidth 64 (BitVec.ofNat 32 ccLenN)
    let mapOffBv := BitVec.setWidth 64 (BitVec.ofNat 32 mapOffN)
    let nCcBv := BitVec.setWidth 64 (BitVec.ofNat 32 nCcN)
    ccOffBv.toNat = ccOffN ∧ ccLenBv.toNat = ccLenN ∧
    mapOffBv.toNat = mapOffN ∧ nCcBv.toNat = nCcN ∧
    ccOffN ≤ auxBytes ∧ ccLenN ≤ auxBytes - ccOffN ∧ 24 ≤ ccLenN ∧
    1 ≤ nCcN ∧ nCcN ≤ 0x04000000 ∧ mapOffN ≤ auxBytes ∧ 4 * nCcN ≤ auxBytes - mapOffN ∧
    certPtr + BitVec.ofNat 64 auxOff + ccOffBv = certPtr + BitVec.ofNat 64 (auxOff + ccOffN) ∧
    certPtr + BitVec.ofNat 64 auxOff + mapOffBv = certPtr + BitVec.ofNat 64 (auxOff + mapOffN) := by
  dsimp only
  have haux32 : auxBytes < 2 ^ 32 := hauxBv ▸ auxBytesBv.isLt
  have haux64 : auxBytes < 2 ^ 64 := Nat.lt_trans haux32 (by decide)
  have hsw : ∀ {v : Nat}, v < 2 ^ 32 → (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat = v :=
    fun {v} hv => by rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  have h1 := hsw hccOff32; have h2 := hsw hccLen32
  have h3 := hsw hmapOff32; have h4 := hsw hnCc32
  rw [hauxBv] at hccOffLeB hccLenLeB hmapOffLeB hmapLenLeB
  rw [Nat.mod_eq_of_lt haux64, mod32_64 hccOff32] at hccOffLeB
  have hcO : ccOffN ≤ auxBytes := Nat.le_of_not_lt hccOffLeB
  rw [mod32_64 hccOff32, mod32_64 hccLen32, sub_mod64_of_le hcO haux64] at hccLenLeB
  have hcL : ccLenN ≤ auxBytes - ccOffN := Nat.le_of_not_lt hccLenLeB
  rw [mod32_64 hccLen32, show (24 : BitVec 64).toNat = 24 from rfl] at hccLenGeB
  have hc24 : 24 ≤ ccLenN := Nat.le_of_not_lt hccLenGeB
  have hnPos : 1 ≤ nCcN := Nat.pos_of_ne_zero fun hz =>
    hnCcNzB (BitVec.eq_of_toNat_eq (by rw [h4, hz]; rfl))
  rw [mod32_64 hnCc32, show (0x04000000 : BitVec 64).toNat = 0x04000000 from rfl] at hnCcMaxB
  have hnM : nCcN ≤ 0x04000000 := Nat.le_of_not_lt hnCcMaxB
  rw [Nat.mod_eq_of_lt haux64, mod32_64 hmapOff32] at hmapOffLeB
  have hmO : mapOffN ≤ auxBytes := Nat.le_of_not_lt hmapOffLeB
  rw [mod32_64 hmapOff32, sub_mod64_of_le hmO haux64,
    bv64_shl2_le (M := 0x04000000) (h4.symm ▸ hnM) (by decide), h4] at hmapLenLeB
  have hmL : 4 * nCcN ≤ auxBytes - mapOffN := Nat.le_of_not_lt hmapLenLeB
  have hptrAdd : ∀ {v : Nat}, v < 2 ^ 32 →
      certPtr + BitVec.ofNat 64 auxOff + BitVec.setWidth 64 (BitVec.ofNat 32 v) =
        certPtr + BitVec.ofNat 64 (auxOff + v) := fun {v} hv => by
    rw [show BitVec.setWidth 64 (BitVec.ofNat 32 v) = BitVec.ofNat 64 v from
      BitVec.eq_of_toNat_eq (by
        rw [hsw hv, bv64_ofNat_toNat_of_lt (Nat.lt_trans hv (by decide))])]
    exact ptr_add_ofNat_assoc certPtr auxOff v
  exact ⟨h1, h2, h3, h4, hcO, hcL, hc24, hnPos, hnM, hmO, hmL, hptrAdd hccOff32, hptrAdd hmapOff32⟩
private theorem cpc_cc_active_ctx_props
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen stepPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx pos : Nat}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId}
    (hstepPtr : stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms) :
    let d : DagView := ⟨p, c⟩
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    let totNodes := p.header.nNodes.toNat + c.header.nNodesX.toNat
    let totSyms := p.header.nSyms.toNat + c.header.nSymsX.toNat
    let stepOff := c.header.layout.stepOff
    let sh := stepHdrAt cert (stepOff + 4 * pos)
    let ch := certHdrAt cert
    RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
    RawCertFramed cert ∧ certPtr.toNat + cert.length < 2 ^ 64 ∧
    workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
    p.header = (probHdrAt in0).toWire ∧ c.header = ch.toWire ∧
    totNodes < 2 ^ 32 ∧ totSyms < 2 ^ 32 ∧ d.nNodes = totNodes ∧ d.nSyms = totSyms ∧
    c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length ∧
    s.args.size = s.header.nArg.toNat ∧ stepOff % 4 = 0 ∧
    stepOff + 4 * pos + 16 ≤ cert.length ∧
    4 * (stepOff / 4 + pos + 4 + s.header.nPrem.toNat + s.header.nArg.toNat) ≤ cert.length ∧
    (∀ j (hj : j < s.args.size), s.args[j] =
      UInt32.ofNat (u32AtBytes cert (stepOff / 4 + pos + 4 + s.header.nPrem.toNat + j))) ∧
    sh.n_prem = s.header.nPrem.toBitVec ∧ sh.n_arg = s.header.nArg.toBitVec ∧
    stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) ∧
    ws.state.in0_ptr = in0Ptr ∧ ws.state.cert_ptr = certPtr ∧
    ws.state.work_len = workLen ∧ ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff ∧
    ws.state.total_nodes = BitVec.ofNat 32 totNodes ∧
    ws.state.total_syms = BitVec.ofNat 32 totSyms ∧
    (BitVec.setWidth 64 ch.aux_bytes).toNat = c.header.auxBytes.toNat := by
  dsimp only
  have hactCopy := hact
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, _, _, _, _, _, _, _, _, _, _⟩
  rcases rawStepRuleActiveCtx_unpack hactCopy with
    ⟨hcf, hcertFit, htotN32, _, _, hauxFit, _, hstIn0, hstCert, hstWorkLen, _, hstScrOff,
     _, _, hstep4, hsh16, hnextLe, hhdrMatch, _, hargSz, _, hargAt⟩
  have hinv := rawDagCtx_inv hctx; dsimp only at hinv
  rcases hinv with ⟨_, _, hpHdr, hcHdr, _, hsyP, hnP, _, _, _, _, hsyC, hnC, _, _, _,
    _, _, _, _, _, _, _⟩
  have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  have htotSyBnd := hdagC.2.2.2.1; rw [← hpHdr, ← hcHdr] at htotSyBnd
  rcases stepHdr_fields_of_toWire hhdrMatch with ⟨_, _, _, _, hshNPrem, hshNArg⟩
  have hchAux : (BitVec.setWidth 64 (certHdrAt cert).aux_bytes).toNat =
      c.header.auxBytes.toNat := by
    have : (certHdrAt cert).toWire.auxBytes.toNat = (certHdrAt cert).aux_bytes.toNat := rfl
    rw [bv32_setWidth64_toNat, ← this, ← hcHdr]
  have htotN32' : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    unfold DagView.nNodes at htotN32; rw [hnP, hnC] at htotN32; exact htotN32
  refine ⟨hctx, hcf, hcertFit, hworkFit, hwlLe, hpHdr, hcHdr,
    htotN32',
    Nat.lt_trans htotSyBnd (by decide), by unfold DagView.nNodes; rw [hnP, hnC],
    by unfold DagView.nSyms; rw [hsyP, hsyC], hauxFit, hargSz, hstep4, hsh16,
    hnextLe, hargAt, by rw [hshNPrem], by rw [hshNArg],
    by rw [hstepPtr, mul4_div4_add hstep4],
    hstIn0, hstCert, hstWorkLen, hstScrOff,
    by rw [hstEq]; rfl, by rw [hstEq]; rfl, hchAux⟩
private theorem cc_bv64_succ_toNat {i n : BitVec 64} (hi : i.toNat < n.toNat) :
    (i + 1#64).toNat = i.toNat + 1 :=
  (BitVec.toNat_add i 1#64).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi n.isLt))
private theorem cc_step_arg_fit (k : Nat) {stepOff pos nPrem nArg len2 : Nat}
    (hk : k ≤ 3) (hnArg : nArg = 4)
    (hnext : 4 * (stepOff / 4 + pos + 4 + nPrem + nArg) ≤ len2) :
    4 * (stepOff / 4 + pos + (4 + nPrem + k)) + 4 ≤ len2 := by
  subst hnArg
  rw [← Nat.add_assoc (stepOff / 4 + pos) (4 + nPrem) k,
    ← Nat.add_assoc (stepOff / 4 + pos) 4 nPrem, ← Nat.mul_succ]
  exact Nat.le_trans (Nat.mul_le_mul_left 4
    (Nat.add_le_add_left (Nat.succ_le_succ hk) _)) hnext
private theorem wp_cc_rd_cc32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {certPtr : BitVec 64} {cert : List UInt8} {auxOff ccOffN ccLenN offN : Nat}
    {R : Mem 64 → Prop}
    (hccPtr : a0.val = certPtr + BitVec.ofNat 64 (auxOff + ccOffN))
    (hoff : a1.val.toNat = offN)
    (hfit : certPtr.toNat + cert.length < 2 ^ 64)
    (hccEnd : auxOff + ccOffN + ccLenN ≤ cert.length)
    (hlen : offN + 4 ≤ ccLenN)
    (hm : (bytes certPtr cert ⋆ R) m)
    (hk : wp Γ Q X (k (auxRd32 cert (auxOff + ccOffN + offN), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (a0, a1, ()) k) m :=
  wp_call_aux_rd32_off hAux hccPtr hoff hfit
    (Nat.le_trans ((Nat.add_assoc (auxOff + ccOffN) offN 4).symm ▸ Nat.add_le_add_left hlen _)
      hccEnd) hm hk
private theorem wp_cc_rd_map32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {certPtr : BitVec 64} {cert : List UInt8} {auxOff auxBytes mapOffN nCcN : Nat}
    {idx : BitVec 64} {R : Mem 64 → Prop}
    (hmapPtr : a0.val = certPtr + BitVec.ofNat 64 (auxOff + mapOffN))
    (ha1 : a1.val = idx <<< (2 : Val i64))
    (hidx : idx.toNat < nCcN) (hnMax : nCcN ≤ 0x04000000)
    (hmL : 4 * nCcN ≤ auxBytes - mapOffN)
    (hauxFit : auxOff + auxBytes ≤ cert.length)
    (hfit : certPtr.toNat + cert.length < 2 ^ 64)
    (hm : (bytes certPtr cert ⋆ R) m)
    (hk : wp Γ Q X (k (auxRd32 cert (auxOff + mapOffN + 4 * idx.toNat), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (a0, a1, ()) k) m := by
  have h4le : 4 * idx.toNat + 4 ≤ auxBytes - mapOffN :=
    Nat.le_trans ((Nat.mul_succ 4 idx.toNat).symm ▸ Nat.mul_le_mul_left 4 hidx) hmL
  have hmo : mapOffN ≤ auxBytes :=
    Nat.le_of_lt (Nat.lt_of_sub_pos (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) h4le))
  have hbound : auxOff + mapOffN + 4 * idx.toNat + 4 ≤ cert.length := by
    rw [Nat.add_assoc (auxOff + mapOffN), Nat.add_assoc auxOff mapOffN]
    exact Nat.le_trans (Nat.add_le_add_left
      (Nat.add_sub_of_le hmo ▸ Nat.add_le_add_left h4le mapOffN) auxOff) hauxFit
  exact wp_call_aux_rd32_off hAux hmapPtr
    (ha1 ▸ bv64_shl2_le (M := 0x04000000) (Nat.le_trans (Nat.le_of_lt hidx) hnMax) (by decide))
    hfit hbound hm hk
private theorem cc_rec_off_fit {u : BitVec 64} {r nCcNat nEqs nDi ccLenN : Nat}
    (hu : u.toNat < nCcNat) (hr : r ≤ 3)
    (hcc : ccLenN = 4 * (6 + 4 * nCcNat + 2 * nEqs + 2 * nDi)) :
    4 * (6 + 4 * u.toNat + r) + 4 ≤ ccLenN := by
  rw [hcc, ← Nat.mul_succ]; apply Nat.mul_le_mul_left; rw [Nat.add_assoc 6]
  exact Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (mul_add_lt_mul hu (Nat.lt_of_le_of_lt hr (by decide : 3 < 4))) 6)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
private theorem cc_pair_off_fit {nCcNat nEqs nDi k : Nat} {ccLenN : Nat}
    (hk : k < nEqs) (r : Nat) (hr : r ≤ 1)
    (hcc : ccLenN = 4 * (6 + 4 * nCcNat + 2 * nEqs + 2 * nDi)) :
    4 * (6 + 4 * nCcNat + 2 * k + r) + 4 ≤ ccLenN := by
  rw [hcc, ← Nat.mul_succ]; apply Nat.mul_le_mul_left; rw [Nat.add_assoc (6 + 4 * nCcNat)]
  exact Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (mul_add_lt_mul hk (Nat.lt_of_le_of_lt hr (by decide : 1 < 2))) _)
    (Nat.le_add_right _ _)
private theorem cc_diseq_off_fit {nCcNat nEqs nDi j : Nat} {ccLenN : Nat}
    (hj : j < nDi) (r : Nat) (hr : r ≤ 1)
    (hcc : ccLenN = 4 * (6 + 4 * nCcNat + 2 * nEqs + 2 * nDi)) :
    4 * (6 + 4 * nCcNat + 2 * nEqs + 2 * j + r) + 4 ≤ ccLenN := by
  rw [hcc, ← Nat.mul_succ]; apply Nat.mul_le_mul_left
  rw [Nat.add_assoc (6 + 4 * nCcNat + 2 * nEqs)]
  exact Nat.add_lt_add_left (mul_add_lt_mul hj (Nat.lt_of_le_of_lt hr (by decide : 1 < 2))) _
private theorem wp_cc_rd_arg_bind {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    {certPtr : BitVec 64} {cert : List UInt8} {baseWord wN targW : Nat} {R : Mem 64 → Prop}
    (hsub : a0.val = certPtr + BitVec.ofNat 64 (4 * baseWord)) (hoff : a1.val.toNat = wN)
    (htarg : baseWord + wN = targW) (hfit : certPtr.toNat + cert.length < 2 ^ 64)
    (hlen : 4 * (baseWord + wN) + 4 ≤ cert.length) (hm : (bytes certPtr cert ⋆ R) m)
    (hk : ∀ vN : Nat, u32AtBytes cert targW = vN → wp Γ Q X (k (BitVec.ofNat 32 vN, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (a0, a1, ()) k) m :=
  wp_call_rd_u32_off hRd hsub hoff hfit hlen hm (htarg ▸ hk _ rfl)
private theorem wp_cc_rd_cc32_bind {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {certPtr : BitVec 64} {cert : List UInt8} {auxOff ccOffN ccLenN offN : Nat}
    {R : Mem 64 → Prop}
    (hccPtr : a0.val = certPtr + BitVec.ofNat 64 (auxOff + ccOffN))
    (hoff : a1.val.toNat = offN) (hfit : certPtr.toNat + cert.length < 2 ^ 64)
    (hccEnd : auxOff + ccOffN + ccLenN ≤ cert.length) (hlen : offN + 4 ≤ ccLenN)
    (hm : (bytes certPtr cert ⋆ R) m)
    (hk : ∀ v : BitVec 64, auxRd32 cert (auxOff + ccOffN + offN) = v → wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (a0, a1, ()) k) m :=
  wp_cc_rd_cc32 hAux hccPtr hoff hfit hccEnd hlen hm (hk _ rfl)
private theorem wp_cc_rd_map32_bind {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {certPtr : BitVec 64} {cert : List UInt8} {auxOff auxBytes mapOffN nCcN : Nat}
    {idx : BitVec 64} {R : Mem 64 → Prop}
    (hmapPtr : a0.val = certPtr + BitVec.ofNat 64 (auxOff + mapOffN))
    (ha1 : a1.val = idx <<< (2 : Val i64)) (hidx : idx.toNat < nCcN) (hnMax : nCcN ≤ 0x04000000)
    (hmL : 4 * nCcN ≤ auxBytes - mapOffN) (hauxFit : auxOff + auxBytes ≤ cert.length)
    (hfit : certPtr.toNat + cert.length < 2 ^ 64) (hm : (bytes certPtr cert ⋆ R) m)
    (hk : ∀ v : BitVec 64, auxRd32 cert (auxOff + mapOffN + 4 * idx.toNat) = v →
      wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (a0, a1, ()) k) m :=
  wp_cc_rd_map32 hAux hmapPtr ha1 hidx hnMax hmL hauxFit hfit hm (hk _ rfl)
private theorem wp_call_aux_off_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    {certPtr : BitVec 64} {cert : List UInt8} {c : Cert} {R : Mem 64 → Prop}
    {a0 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (ha0 : a0.val = certPtr) (hcf : RawCertFramed cert)
    (hcHdr : c.header = (certHdrAt cert).toWire) (hfit : certPtr.toNat + cert.length < 2 ^ 64)
    (hm : (bytes certPtr cert ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 c.header.layout.auxOff, ())) m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "cpc_cert_aux_off" (a0, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [ha0]; apply hAuxOff
  exact ⟨cert, R, hcf, hfit, hm, hcHdr ▸ hk⟩
private theorem wp_cc_justify_pair {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAuxRd32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hJustEq : Γ.Has "cpc_justify_eq" cpcJustifyEqSpec)
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen stepPtr mapPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx pos auxOff auxBytes mapOffN nCcN : Nat}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {F Rcert : Mem 64 → Prop}
    {uBv vBv : BitVec 64} {wantArg : Arg Val i32} {wantB : Bool} {hCmp : _}
    {k : Expr Val Cont [i64]}
    (hstepPtr : stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hmCert : (bytes certPtr cert ⋆ Rcert) m)
    (hmapPtr : mapPtr = certPtr + BitVec.ofNat 64 (auxOff + mapOffN))
    (huLt : uBv.toNat < nCcN) (hvLt : vBv.toNat < nCcN)
    (hnMax : nCcN ≤ 0x04000000) (hmL : 4 * nCcN ≤ auxBytes - mapOffN)
    (hauxFit : auxOff + auxBytes ≤ cert.length) (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hwant : (wantArg.val != 0#32) = wantB) (herr0 : Q (0#64, ()) m)
    (hk : CcClauseJustEq ⟨p, c⟩ premTerms s.header.concl
      (ccMapTids cert (auxOff + mapOffN) nCcN) uBv.toNat vBv.toNat wantB → wp Γ Q X k m) :
    wp Γ Q X
      (.let_ ⟨.shl i64, (Arg.var uBv, Arg.imm 2, ())⟩ fun o1 =>
       .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (Arg.var mapPtr, Arg.var o1.1, ())
         fun tu64 =>
       .let_ ⟨.trunc 64 32, (Arg.var tu64.1, ())⟩ fun tu =>
       .let_ ⟨.shl i64, (Arg.var vBv, Arg.imm 2, ())⟩ fun o2 =>
       .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (Arg.var mapPtr, Arg.var o2.1, ())
         fun tv64 =>
       .let_ ⟨.trunc 64 32, (Arg.var tv64.1, ())⟩ fun tv =>
       .call (as := [i64, i64, i32, i32, i32]) (bs := [i64]) "cpc_justify_eq"
         (Arg.var workPtr, Arg.var stepPtr, Arg.var tu.1, Arg.var tv.1, wantArg, ()) fun rJ =>
       .let_ ⟨.cmp .eq i64 .bool hCmp, (Arg.var rJ.1, Arg.imm 0, ())⟩ fun c0 =>
       .jnz (Arg.var c0.1) (.ret (Arg.imm 0, ())) k) m := by
  c0_hfast_nogrp_nobound
  refine wp_cc_rd_map32 hAuxRd32 hmapPtr rfl huLt hnMax hmL hauxFit hcertFit hmCert ?_
  c0_hfast_nogrp_nobound
  refine wp_cc_rd_map32 hAuxRd32 hmapPtr rfl hvLt hnMax hmL hauxFit hcertFit hmCert ?_
  c0_hfast_nogrp_nobound
  refine wp_cc_call_justify_eq hJustEq hstepPtr hact hm huLt hvLt rfl rfl rfl rfl hwant
    fun rJ hrJ01 hrJOk => ?_
  frecipe cc_ret0 herr0 hrJNe0
  exact hk (hrJOk (hrJ01.resolve_left hrJNe0))

local fc_recipe! cc_sym_app_prefix (wantAr wantA1 hyrAr ha1Eq hp0 hp1) := "
  c0_hfast_nogrp_nobound
  refine wp_ld_st32_eq 104 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_total_syms
    hstTotSy ?_
  frecipe cc_ret0 herr0 hcsymLtB
  have hcsymLtD : csymBv.toNat < d.nSyms := by
    rw [mod32_64 htotSy32] at hcsymLtB; rw [hdSymsEq]; exact Nat.lt_of_not_ge hcsymLtB
  c0_hfast_nogrp_nobound
  refine wp_cc_call_sym_addr hSymAddr hctx hmIC (hdSymsEq ▸ htotSy32) hcsymLtD rfl rfl rfl
    fun saddr yr Rsym hyrEq hmSym hyrArR => ?_
  c0_hfast_nogrp_nobound; refine wp_cc_load_sym_ka hmSym rfl ?_
  frecipe cc_ret0 herr0 harEqB
  have $hyrAr : yr.arity = $wantAr := UInt32.toBitVec_inj.mp (hyrArR.symm.trans harEqB)
  c0_hfast_nogrp_nobound
  refine wp_cc_call_node_addr hAddr hctx hmBufs htidLtD htidBnd rfl rfl rfl
    fun naddr nr Rnode hnr hmNode ha0Eq ha1Eq hopLo hopHi hPoolBnd => ?_
  c0_hfast_nogrp_nobound; refine wp_ld_nr_opar hmNode rfl ?_
  frecipe cc_ret0 herr0 hopAppB
  have ⟨harApp, hopApp⟩ := op_ar_eq_symApp hopLo hopHi hopAppB
  c0_hfast_nogrp_nobound; refine wp_ld_nr_a1 hmNode rfl (ha1Eq ▸ ?_)
  frecipe cc_ret0 herr0 ha1EqB
  have $ha1Eq : nr.a1 = $wantA1 := UInt32.toBitVec_inj.mp ha1EqB
  have hpoolLe : nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode tid32.toNat).size := hPoolBnd harApp
  c0_hfast_nogrp_nobound; c0_hcall hPoolBase
  refine ⟨in0, cert, _, hctx.1, hmIC, ?_⟩
  refine wp_ld_nr_a0 hmNode rfl (ha0Eq ▸ ?_)
  c0_hfast_nogrp_nobound
  refine wp_cc_call_pool_u32 hRd32 hctx hmIC (idx := nr.a0.toNat) htidLtD
    (by
      rw [$ha1Eq] at hpoolLe
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hpoolLe)
    rfl (bv32_setWidth64_toNat _) fun w0 hw0_32 hEl0 => ?_
  frecipe cc_ret0 herr0 hp0B; have $hp0 := pool_u32_eq_csym hw0_32 hEl0 hp0B
  refine wp_ld_nr_a0 hmNode rfl (ha0Eq ▸ ?_)
  c0_hfast_nogrp_nobound
  refine wp_cc_call_pool_u32 hRd32 hctx hmIC (idx := nr.a0.toNat + 1) htidLtD
    (by
      rw [$ha1Eq] at hpoolLe
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hpoolLe)
    rfl (u32_add_imm_toNat nr.a0 (k := 1) rfl (by decide)) fun w1 hw1_32 hEl1 => ?_
  c0_hfast_nogrp_nobound
  refine wp_cc_rd_map32 hAuxRd32 hmapPtrEq rfl (Nat.lt_trans hca0Lt huLt) hnCcMax hmapLenLe
    hauxFit hcertFit hmCert ?_
  frecipe cc_ret0 herr0 hp1B
  have $hp1 := pool_u32_eq_map hw1_32 hEl1 (Nat.lt_trans hca0Lt huLt) rfl hp1B"
private c0_subexpr_slice! ccSubSlice from cpc_check_sub_cc_body at []
  cut [kCcLoops at [to_loop]]
private c0_subexpr! ccLoopsRaw from cpc_check_sub_cc_body at [to_loop]
private c0_subexpr_slice! ccLoopsSlice from ccLoopsRaw at []
  cut [kCcTag1 at [body 0, to_jnz, jnzT, to_jnz, jnzF, to_group, entry, to_jnz, jnzF,
         to_group, entry, to_jnz, jnzT],
       kCcTag2 at [body 0, to_jnz, jnzT, to_jnz, jnzF, to_group, entry, to_jnz, jnzF,
         to_group, entry, to_jnz, jnzF],
       kCcPostNodes at [body 0, to_jnz, jnzF]]
private c0_subexpr! ccPostNodesRaw from ccLoopsRaw at [body 0, to_jnz, jnzF]
private c0_subexpr_slice! ccPostNodesSlice from ccPostNodesRaw at []
  cut [kCcEqBody at [to_loop, body 0, to_jnz, jnzT],
       kCcGoal at [to_loop, body 0, to_jnz, jnzF]]
private c0_subexpr! ccGoalRaw from ccPostNodesRaw at [to_loop, body 0, to_jnz, jnzF]
private c0_subexpr_slice! ccGoalSlice from ccGoalRaw at []
  cut [kCcSolve at [to_group, body 0],
       kCcDiseq at [to_group, entry, to_jnz, jnzT],
       kCcSingle at [to_group, entry, to_jnz, jnzF]]

public theorem cpc_check_sub_cc_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hAuxRd32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hSymAddr : Γ.Has "cpc_sym_addr" cpcSymAddrSpec)
    (hJustEq : Γ.Has "cpc_justify_eq" cpcJustifyEqSpec)
    (hCcSolve : Γ.Has "cc_solve_bytes" CC.solveBytesSpec) :
    ∀ xs m Q X, cpcCheckSubCcSpec xs m Q X →
      Func.wp Γ cpc_check_sub_cc_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  let d : DagView := ⟨p, c⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let totNodes := p.header.nNodes.toNat + c.header.nNodesX.toNat
  let totSyms := p.header.nSyms.toNat + c.header.nSymsX.toNat
  let auxOff := c.header.layout.auxOff; let auxBytes := c.header.auxBytes.toNat
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
  let ch := certHdrAt cert
  rcases cpc_cc_active_ctx_props hstepPtr hact with
    ⟨hctx, hcf, hcertFit, hworkFit, hwlLe, hpHdr, hcHdr, htotN32, htotSy32,
     hdNodesEq, hdSymsEq, hauxFit, hargSz, hstep4, hsh16, hnextLe, hargAt,
     hshNPremBv, hshNArgBv, hstepPtrW, hstIn0, hstCert, hstWorkLen, hstScrOff,
     hstTotN, hstTotSy, hauxBytesBvN⟩
  have hmIC : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m := by fperm hm
  have hmCert : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m := by
    fperm hm
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆
      (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m := by
    unfold cpcBufs; simp only [↓reduceIte]; fperm hm
  have hmCh := bytes_focus_certHdr hcf.1 (len_le_2_64 hcertFit) hmCert
  have hmSh0 := bytes_focus_stepHdr (off := stepOff + 4 * pos) hsh16 (len_le_2_64 hcertFit) hmCert
  rw [← hstepPtr] at hmSh0
  obtain ⟨Rst, hmSt⟩ := cpcWork_focus_state hm
  fsplit_wp ccSubSlice_eq
  refine wp_let_tail fun kCcLoops hkCcLoops => ?_
  unfold ccSubSlice
  refine wp_ld_st0_eq hmSt rfl hstIn0 ?_
  c0_hfast_nogrp_nobound
  refine wp_ld_st64_eq 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr hstCert ?_
  c0_hfast_nogrp_nobound; refine wp_call_aux_off_eq hAuxOff rfl hcf hcHdr hcertFit hmCert ?_
  c0_hfast_nogrp_nobound
  refine wp_load_hdr64_u32 44 hmCh (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length ch)
    (by decide) (CpcCertHdr.slice_aux_bytes ch) ?_
  (try c0_hfast_nogrp_nobound); refine wp_ld_sh0 hmSh0 rfl ?_
  (try c0_hfast_nogrp_nobound); refine wp_ld_sh0 hmSh0 rfl ?_
  c0_hfast_nogrp_nobound
  refine wp_ld_sh_eq 8 hmSh0 (congrArg (_ + ·) rfl) (by decide) sh.slice_n_prem hshNPremBv ?_
  c0_hfast_nogrp_nobound
  refine wp_ld_sh_eq 12 hmSh0 (congrArg (_ + ·) rfl) (by decide) sh.slice_n_arg hshNArgBv ?_
  frecipe cc_ret0_ herr0; frecipe cc_ret0_ herr0; frecipe cc_ret0 herr0 hnaEqB
  have hnaEq4 : s.header.nArg.toNat = 4 := congrArg BitVec.toNat hnaEqB
  have haidx0 : ((4 : Val i64) + BitVec.setWidth 64 s.header.nPrem.toBitVec).toNat =
      4 + s.header.nPrem.toNat :=
    (bv64_add_le (A := 4) (B := 2 ^ 32) (by decide)
      (by rw [bv32_setWidth64_toNat]; exact Nat.le_of_lt s.header.nPrem.toBitVec.isLt)
      (by decide)).trans (by rw [bv32_setWidth64_toNat]; rfl)
  have haidxK : ∀ (j : Nat) (jv : Val i64), jv.toNat = j → j ≤ 3 →
      (((4 : Val i64) + BitVec.setWidth 64 s.header.nPrem.toBitVec) + jv).toNat =
        4 + s.header.nPrem.toNat + j := fun j jv hjv hj =>
    (bv64_add_le (A := 4 + 2 ^ 32) (B := 3)
      (haidx0 ▸ Nat.add_le_add_left (Nat.le_of_lt s.header.nPrem.toBitVec.isLt) 4)
      (hjv ▸ hj) (by decide)).trans (by rw [haidx0, hjv])
  let baseArgW := stepOff / 4 + pos + 4 + s.header.nPrem.toNat
  have hb0 : stepOff / 4 + pos + (4 + s.header.nPrem.toNat) = baseArgW := (Nat.add_assoc ..).symm
  have hbK : ∀ k, stepOff / 4 + pos + (4 + s.header.nPrem.toNat + k) = baseArgW + k := fun k => by
    dsimp only [baseArgW]; rw [← Nat.add_assoc, ← Nat.add_assoc]
  c0_hfast_nogrp_nobound
  refine wp_cc_rd_arg_bind hRd32 hstepPtrW haidx0 hb0 hcertFit
    (cc_step_arg_fit 0 (by decide) hnaEq4 hnextLe) hmCert fun ccOffN hccOffDef => ?_
  c0_hfast_nogrp_nobound
  refine wp_cc_rd_arg_bind hRd32 hstepPtrW (haidxK 1 _ rfl (by decide)) (hbK 1) hcertFit
    (cc_step_arg_fit 1 (by decide) hnaEq4 hnextLe) hmCert fun ccLenN hccLenDef => ?_
  c0_hfast_nogrp_nobound
  refine wp_cc_rd_arg_bind hRd32 hstepPtrW (haidxK 2 _ rfl (by decide)) (hbK 2) hcertFit
    (cc_step_arg_fit 2 (by decide) hnaEq4 hnextLe) hmCert fun mapOffN hmapOffDef => ?_
  c0_hfast_nogrp_nobound
  refine wp_cc_rd_arg_bind hRd32 hstepPtrW (haidxK 3 _ rfl (by decide)) (hbK 3) hcertFit
    (cc_step_arg_fit 3 (by decide) hnaEq4 hnextLe) hmCert fun nCcN hnCcDef => ?_
  have hargsPre : s.subCcArgs? = some ⟨ccOffN, ccLenN, mapOffN, nCcN⟩ := by
    rw [← hccOffDef, ← hccLenDef, ← hmapOffDef, ← hnCcDef]
    exact subCcArgs_of_step (baseW := baseArgW) hargSz hnaEq4 (fun j hj => hargAt j hj)
  frecipe cc_ret0_ herr0; frecipe cc_ret0 herr0 hccOffLeB
  frecipe cc_ret0 herr0 hccLenLeB; frecipe cc_ret0_ herr0
  frecipe cc_ret0 herr0 hccLenGeB; frecipe cc_ret0 herr0 hnCcNzB
  frecipe cc_ret0 herr0 hnCcMaxB; frecipe cc_ret0 herr0 hmapOffLeB
  frecipe cc_ret0 herr0 hmapLenLeB
  have hchAuxN : ch.aux_bytes.toNat = auxBytes := by
    have h := hauxBytesBvN; rwa [bv32_setWidth64_toNat] at h
  rcases cpc_cc_bounds_from_guards hcertFit hauxFit hchAuxN
    (hccOffDef ▸ u32AtBytes_lt _ _) (hccLenDef ▸ u32AtBytes_lt _ _)
    (hmapOffDef ▸ u32AtBytes_lt _ _) (hnCcDef ▸ u32AtBytes_lt _ _)
    hccOffLeB hccLenLeB hccLenGeB hnCcNzB hnCcMaxB hmapOffLeB hmapLenLeB with
    ⟨hccOffBvN, hccLenBvN, hmapOffBvN, hnCcBvN, hccOffLe, hccLenLe, hccLenGe24,
     hnCcPos, hnCcMax, hmapOffLe, hmapLenLe, hccPtrEq, hmapPtrEq⟩
  have hccEndCert : auxOff + ccOffN + ccLenN ≤ cert.length := by
    rw [Nat.add_assoc auxOff ccOffN ccLenN]
    exact Nat.le_trans (Nat.add_le_add_left
      (Nat.add_sub_of_le hccOffLe ▸ Nat.add_le_add_left hccLenLe ccOffN) auxOff) hauxFit
  c0_hfast_nogrp_nobound
  refine wp_cc_rd_cc32 hAuxRd32 hccPtrEq (offN := 0) rfl hcertFit hccEndCert
    (Nat.le_trans (by decide) hccLenGe24) hmCert ?_
  frecipe cc_ret0_ herr0; c0_hfast_nogrp_nobound
  refine wp_cc_rd_cc32 hAuxRd32 hccPtrEq (offN := 4) rfl hcertFit hccEndCert
    (Nat.le_trans (by decide) hccLenGe24) hmCert ?_
  frecipe cc_ret0 herr0 hnCcHdrB
  have hccHdr1 : (auxRd32 cert (auxOff + ccOffN + 4)).toNat = nCcN := by
    rw [hnCcHdrB, hnCcBvN]
  c0_hfast_nogrp_nobound
  refine wp_cc_rd_cc32_bind hAuxRd32 hccPtrEq (offN := 8) rfl hcertFit hccEndCert
    (Nat.le_trans (by decide) hccLenGe24) hmCert fun nEqsBv hnEqsDef => ?_
  c0_hfast_nogrp_nobound
  refine wp_cc_rd_cc32_bind hAuxRd32 hccPtrEq (offN := 12) rfl hcertFit hccEndCert
    (Nat.le_trans (by decide) hccLenGe24) hmCert fun nDiseqsBv hnDiDef => ?_
  c0_hfast_nogrp_nobound
  refine wp_cc_rd_cc32_bind hAuxRd32 hccPtrEq (offN := 16) rfl hcertFit hccEndCert
    (Nat.le_trans (by decide) hccLenGe24) hmCert fun glhsBv hglhsDef => ?_
  c0_hfast_nogrp_nobound
  refine wp_cc_rd_cc32_bind hAuxRd32 hccPtrEq (offN := 20) rfl hcertFit hccEndCert
    (Nat.le_trans (by decide) hccLenGe24) hmCert fun grhsBv hgrhsDef => ?_
  frecipe cc_ret0 herr0 hnEqsMaxB; frecipe cc_ret0 herr0 hnDiMaxB
  frecipe cc_ret0 herr0 hccLenEqB
  have hnEqsMax : nEqsBv.toNat ≤ 0x04000000 := Nat.le_of_not_lt hnEqsMaxB
  have hnDiseqsMax : nDiseqsBv.toNat ≤ 0x04000000 := Nat.le_of_not_lt hnDiMaxB
  have hccLenExact : ccLenN = 4 * (6 + 4 * nCcN + 2 * nEqsBv.toNat + 2 * nDiseqsBv.toNat) := by
    have htn := congrArg BitVec.toNat hccLenEqB
    have hexp := cc_expected_bytes_toNat (BitVec.setWidth 64 (BitVec.ofNat 32 nCcN))
      nEqsBv nDiseqsBv (by rw [hnCcBvN]; exact hnCcMax) hnEqsMax hnDiseqsMax
    rw [hccLenBvN] at htn; rw [hnCcBvN] at hexp; exact htn.trans hexp
  have hnCcMod : nCcN % 2 ^ 32 % 2 ^ 64 = nCcN := by
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hnCcMax (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hnCcMax (by decide))]
  c0_hfast_nogrp_nobound
  rw [← hkCcLoops]; (try dsimp only)
  fsplit_wp ccLoopsSlice_eq
  refine wp_let_tail3 fun kCcTag1 kCcTag2 kCcPostNodes hkCcTag1 hkCcTag2 hkCcPostNodes => ?_
  unfold ccLoopsSlice
  refine wp_loop_inv_same (ts := [i64])
    (fun (u, ()) =>
      u.toNat ≤ nCcN ∧ ∀ i < u.toNat, CcNodeWireOk p c cert auxOff ccOffN mapOffN nCcN i)
    (fun (u, ()) => nCcN - u.toNat)
    (fun _ hJU => by
      c0_hfast_nogrp_nobound
      exact hJU (0#64, ()) ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩)
    (fun _ (u, ()) ⟨huLe, hnodesU⟩ ihU => ?_)
  c0_hsplit_nobound
  · have huLt : u.toNat < nCcN := hnCcMod ▸ hc
    c0_hfast_nogrp_nobound
    refine wp_cc_rd_map32_bind hAuxRd32 hmapPtrEq rfl huLt hnCcMax hmapLenLe hauxFit hcertFit
      hmCert fun tid64 htidDef => ?_
    have htid64Lt32 : tid64.toNat < 2 ^ 32 := htidDef ▸ auxRd32_lt _ _
    have hmapGetU : (ccMapTids cert (auxOff + mapOffN) nCcN).getD u.toNat 0 =
        UInt32.ofBitVec (BitVec.setWidth 32 tid64) :=
      htidDef ▸ (ccMapTids_ofBitVec_setWidth32 _ _ _ _ huLt).symm
    c0_hfast_nogrp_nobound
    refine wp_ld_st32_eq 108 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_total_nodes
      hstTotN ?_
    frecipe cc_ret0 herr0 htidLtB
    have htidLt : tid64.toNat < totNodes := by
      rw [Nat.mod_eq_of_lt htotN32,
        Nat.mod_eq_of_lt (Nat.lt_trans htotN32 (by decide : 2 ^ 32 < 2 ^ 64))] at htidLtB
      exact Nat.lt_of_not_ge htidLtB
    let tid32 : BitVec 32 := BitVec.setWidth 32 tid64
    have htid32Nat : tid32.toNat = tid64.toNat :=
      (BitVec.toNat_setWidth ..).trans (Nat.mod_eq_of_lt htid64Lt32)
    have htidLtD : tid32.toNat < d.nNodes := by rw [hdNodesEq, htid32Nat]; exact htidLt
    have htidBnd : tid32.toNat < rawNodeBound true in0 cert := by
      unfold rawNodeBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr, htid32Nat]; exact htidLt
    have huMax : u.toNat ≤ 0x04000000 := Nat.le_trans (Nat.le_of_lt huLt) hnCcMax
    c0_hfast_nogrp_nobound
    refine wp_cc_rd_cc32_bind hAuxRd32 hccPtrEq (cc_rec_off0_toNat huMax) hcertFit hccEndCert
      (cc_rec_off_fit huLt (r := 0) (by decide) hccLenExact) hmCert fun tagBv htagDef => ?_
    c0_hfast_nogrp_nobound
    refine wp_cc_rd_cc32_bind hAuxRd32 hccPtrEq (cc_rec_offK_toNat 1 huMax rfl (by decide))
      hcertFit hccEndCert (cc_rec_off_fit huLt (r := 1) (by decide) hccLenExact) hmCert
      fun csymBv hcsymDef => ?_
    c0_hfast_nogrp_nobound
    refine wp_cc_rd_cc32_bind hAuxRd32 hccPtrEq (cc_rec_offK_toNat 2 huMax rfl (by decide))
      hcertFit hccEndCert (cc_rec_off_fit huLt (r := 2) (by decide) hccLenExact) hmCert
      fun ca0Bv hca0Def => ?_
    c0_hfast_nogrp_nobound
    refine wp_cc_rd_cc32_bind hAuxRd32 hccPtrEq (cc_rec_offK_toNat 3 huMax rfl (by decide))
      hcertFit hccEndCert (cc_rec_off_fit huLt (r := 3) (by decide) hccLenExact) hmCert
      fun ca1Bv hca1Def => ?_
    c0_hfast_nogrp_nobound
    refine wp_join0_same (CcNodeWireOk p c cert auxOff ccOffN mapOffN nCcN u.toNat)
      (fun _ hnodeOk => by
        (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
        have huSucc : (u + 1#64).toNat = u.toNat + 1 :=
          cc_bv64_succ_toNat (by rw [hnCcBvN]; exact huLt)
        exact ihU (u + 1#64, ())
          (by dsimp only; rw [huSucc]; exact Nat.sub_lt_sub_left huLt (Nat.lt_succ_self _))
          ⟨by rw [huSucc]; exact huLt, fun i hi => by
            rw [huSucc] at hi; by_cases hie : i = u.toNat
            · subst hie; exact hnodeOk
            · exact hnodesU i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hie)⟩)
      (fun _ hJNode => ?_)
    c0_hsplit_nobound
    · have htag0 : tagBv.toNat = 0 := by rw [hc]; rfl
      frecipe cc_ret0 herr0 hcsymEqB; c0_hfast_nogrp_nobound; apply hJNode
      have hcsymEq : csymBv.toNat = tid32.toNat := by
        rw [hcsymEqB, bv32_setWidth64_toNat]
      refine ⟨by rw [hmapGetU]; exact htidLtD, Or.inl ?_⟩
      rw [htagDef, hcsymDef, hmapGetU]; exact ⟨htag0, hcsymEq⟩
    · refine wp_join0_same (CcNodeWireOk p c cert auxOff ccOffN mapOffN nCcN u.toNat)
        (fun _ hnodeOk => by
          (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound; exact hJNode hnodeOk)
        (fun _ hJNode1 => ?_)
      c0_hsplit_nobound
      · have htag1 : tagBv.toNat = 1 := by rw [hc]; rfl
        rw [← hkCcTag1]; (try dsimp only)
        frecipe cc_ret0 herr0 hca0LtB
        have hca0Lt : ca0Bv.toNat < u.toNat := Nat.lt_of_not_ge hca0LtB
        frecipe cc_sym_app_prefix 1 2 hyrAr1 ha1Eq2 hp0 hp1
        c0_hfast_nogrp_nobound; apply hJNode1
        refine ⟨by rw [hmapGetU]; exact htidLtD, Or.inr (Or.inl ?_)⟩
        rw [htagDef, hcsymDef, hca0Def, hmapGetU]
        exact ⟨htag1, hca0Lt, hcsymLtD, yr, nr, hyrEq, hyrAr1, hnr, harApp, hopApp, ha1Eq2,
          hp0, hp1⟩
      · rw [← hkCcTag2]; (try dsimp only)
        frecipe cc_ret0_r herr0 htag2B
        have htag2 : tagBv.toNat = 2 := by rw [htag2B]; rfl
        frecipe cc_ret0 herr0 hca0LtB
        have hca0Lt : ca0Bv.toNat < u.toNat := Nat.lt_of_not_ge hca0LtB
        frecipe cc_ret0 herr0 hca1LtB
        have hca1Lt : ca1Bv.toNat < u.toNat := Nat.lt_of_not_ge hca1LtB
        frecipe cc_sym_app_prefix 2 3 hyrAr2 ha1Eq3 hp0 hp1
        refine wp_ld_nr_a0 hmNode rfl (ha0Eq ▸ ?_)
        c0_hfast_nogrp_nobound
        refine wp_cc_call_pool_u32 hRd32 hctx hmIC (idx := nr.a0.toNat + 2) htidLtD
          (by rw [ha1Eq3] at hpoolLe; exact hpoolLe) rfl
          (u32_add_imm_toNat nr.a0 (k := 2) rfl (by decide)) fun w2 hw2_32 hEl2 => ?_
        c0_hfast_nogrp_nobound
        refine wp_cc_rd_map32 hAuxRd32 hmapPtrEq rfl (Nat.lt_trans hca1Lt huLt) hnCcMax
          hmapLenLe hauxFit hcertFit hmCert ?_
        frecipe cc_ret0 herr0 hp2B; c0_hfast_nogrp_nobound; apply hJNode1
        refine ⟨by rw [hmapGetU]; exact htidLtD, Or.inr (Or.inr ?_)⟩
        rw [htagDef, hcsymDef, hca0Def, hca1Def, hmapGetU]
        exact ⟨htag2, hca0Lt, hca1Lt, hcsymLtD, yr, nr, hyrEq, hyrAr2, hnr, harApp, hopApp, ha1Eq3,
          hp0, hp1, pool_u32_eq_map hw2_32 hEl2 (Nat.lt_trans hca1Lt huLt) rfl hp2B⟩
  · have huEq : u.toNat = nCcN := Nat.le_antisymm huLe (Nat.le_of_not_lt (hnCcMod ▸ hc))
    rw [huEq] at hnodesU; rw [← hkCcPostNodes]; (try dsimp only)
    fsplit_wp ccPostNodesSlice_eq
    refine wp_let_tail2 fun kCcEqBody kCcGoal hkCcEqBody hkCcGoal => ?_
    unfold ccPostNodesSlice
    let mapTids := ccMapTids cert (auxOff + mapOffN) nCcN
    c0_hfast_nogrp_nobound
    refine wp_loop_inv_same (ts := [i64])
      (fun (k, ()) =>
        k.toNat ≤ nEqsBv.toNat ∧
        ∀ i < k.toNat,
          let ew := 6 + 4 * nCcN + 2 * i
          let eu := (auxRd32 cert (auxOff + ccOffN + 4 * ew)).toNat
          let ev := (auxRd32 cert (auxOff + ccOffN + 4 * (ew + 1))).toNat
          eu < nCcN ∧ ev < nCcN ∧ CcClauseJustEq d premTerms s.header.concl mapTids eu ev false)
      (fun (k, ()) => nEqsBv.toNat - k.toNat)
      (fun _ hJK => by
        c0_hfast_nogrp_nobound
        exact hJK (0#64, ()) ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩)
      (fun _ (k, ()) ⟨hkLe, heqsK⟩ ihK => ?_)
    c0_hsplit_nobound
    · have hkLt : k.toNat < nEqsBv.toNat := hc
      rw [← hkCcEqBody]; (try dsimp only)
      c0_hfast_nogrp_nobound
      refine wp_cc_rd_cc32_bind hAuxRd32 hccPtrEq (offN := 4 * (6 + 4 * nCcN + 2 * k.toNat))
        (by exact (cc_eq_off0_toNat _ k (by rw [hnCcBvN]; exact hnCcMax)
              (Nat.le_trans (Nat.le_of_lt hkLt) hnEqsMax)).trans (by rw [hnCcBvN]))
        hcertFit hccEndCert
        (by simpa using cc_pair_off_fit hkLt 0 (by decide) hccLenExact) hmCert
        fun euBv heuDef => ?_
      c0_hfast_nogrp_nobound
      refine wp_cc_rd_cc32_bind hAuxRd32 hccPtrEq (offN := 4 * (6 + 4 * nCcN + 2 * k.toNat + 1))
        (by exact (cc_eq_off1_toNat _ k (by rw [hnCcBvN]; exact hnCcMax)
              (Nat.le_trans (Nat.le_of_lt hkLt) hnEqsMax)).trans (by rw [hnCcBvN]))
        hcertFit hccEndCert
        (cc_pair_off_fit hkLt 1 (by decide) hccLenExact) hmCert fun evBv hevDef => ?_
      frecipe cc_ret0 herr0 heuLtB
      have heuLt : euBv.toNat < nCcN := Nat.lt_of_not_ge (hnCcMod ▸ heuLtB)
      frecipe cc_ret0 herr0 hevLtB
      have hevLt : evBv.toNat < nCcN := Nat.lt_of_not_ge (hnCcMod ▸ hevLtB)
      refine wp_cc_justify_pair hAuxRd32 hJustEq hstepPtr hact hm hmCert hmapPtrEq
        heuLt hevLt hnCcMax hmapLenLe hauxFit hcertFit rfl herr0 fun hjust => ?_
      c0_hfast_nogrp_nobound
      have hkSucc : (k + 1#64).toNat = k.toNat + 1 := cc_bv64_succ_toNat hkLt
      exact ihK (k + 1#64, ())
        (by dsimp only; rw [hkSucc]; exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _))
        ⟨by rw [hkSucc]; exact hkLt, fun i hi => by
          rw [hkSucc] at hi; by_cases hie : i = k.toNat
          · subst hie; dsimp only; rw [heuDef, hevDef]; exact ⟨heuLt, hevLt, hjust⟩
          · exact heqsK i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hie)⟩
    · have hkEq : k.toNat = nEqsBv.toNat := Nat.le_antisymm hkLe (Nat.le_of_not_lt hc)
      rw [hkEq] at heqsK; rw [← hkCcGoal]; (try dsimp only)
      fsplit_wp ccGoalSlice_eq
      refine wp_let_tail3 fun kCcSolve kCcDiseq kCcSingle hkCcSolve hkCcDiseq hkCcSingle => ?_
      unfold ccGoalSlice
      c0_hfast_nogrp_nobound
      refine wp_join0_same
        ((0 < nDiseqsBv.toNat ∧
          ∀ j < nDiseqsBv.toNat,
            let dw := 6 + 4 * nCcN + 2 * nEqsBv.toNat + 2 * j
            let du := (auxRd32 cert (auxOff + ccOffN + 4 * dw)).toNat
            let dv := (auxRd32 cert (auxOff + ccOffN + 4 * (dw + 1))).toNat
            du < nCcN ∧ dv < nCcN ∧ CcClauseJustEq d premTerms s.header.concl mapTids du dv true) ∨
         (nDiseqsBv.toNat = 0 ∧ glhsBv.toNat < nCcN ∧ grhsBv.toNat < nCcN ∧
          CcClauseJustEq d premTerms s.header.concl mapTids glhsBv.toNat grhsBv.toNat true))
        (fun _ hgoalOk => ?_) (fun _ hJGoal => ?_)
      · (try dsimp only [Blocks.get]); rw [← hkCcSolve]; (try dsimp only); c0_hfast_nogrp_nobound
        refine wp_ld_st64_eq 40 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_work_len
          hstWorkLen ?_
        c0_hfast_nogrp_nobound
        refine wp_ld_st64_eq 72 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off
          hstScrOff ?_
        c0_hfast_nogrp_nobound
        refine wp_sub_clamp_work_len rfl rfl (cc_sub_wlen_le htotN32 hwlLe) (bv64_shl3_mod8 _)
          (by decide) fun swLen ⟨hswLe, hswCap, _, _⟩ => ?_
        c0_hfast_nogrp_nobound
        refine wp_ld_st64_eq 72 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off
          hstScrOff ?_
        c0_hfast_nogrp_nobound
        rcases cpcWork_focus_cc_solve hccPtrEq hccEndCert hcertFit hworkFit hwlLe
          htotN32 hswLe hm
          with ⟨wb, Fcc, hccBsLen, hwbLen, hmCc, hUnfCc⟩
        c0_hcall hCcSolve
        refine ⟨(cert.drop (auxOff + ccOffN)).take ccLenN, [], wb, Fcc,
          hmCc, by rw [hccLenBvN, hccBsLen], rfl, hwbLen.symm,
          by rw [hccBsLen]; exact Nat.lt_trans (hccLenDef ▸ u32AtBytes_lt _ _) (by decide),
          by decide, Nat.lt_of_le_of_lt (hwbLen ▸ hswCap) (by decide),
          fun rC wb' m' hwb'Len hrC01 hmCc' hrcOk => ?_⟩
        refine hQ rC m' hrC01 (hUnfCc wb' m' hwb'Len hmCc') fun hr1 => ?_
        rcases hrcOk hr1 with ⟨ps, hbo, hvalid⟩
        exact subCc_close_witness hargsPre hccEndCert hnCcPos hbo hvalid hccLenExact hccHdr1
          (congrArg BitVec.toNat hnEqsDef) (congrArg BitVec.toNat hnDiDef)
          (congrArg BitVec.toNat hglhsDef) (congrArg BitVec.toNat hgrhsDef) hnodesU heqsK hgoalOk
      · c0_hsplit_nobound
        · have hndPos : 0 < nDiseqsBv.toNat := hc
          rw [← hkCcDiseq]; (try dsimp only)
          c0_hfast_nogrp_nobound
          refine wp_loop_inv_same (ts := [i64])
            (fun (j, ()) =>
              j.toNat ≤ nDiseqsBv.toNat ∧
              ∀ r < j.toNat,
                let dw := 6 + 4 * nCcN + 2 * nEqsBv.toNat + 2 * r
                let du := (auxRd32 cert (auxOff + ccOffN + 4 * dw)).toNat
                let dv := (auxRd32 cert (auxOff + ccOffN + 4 * (dw + 1))).toNat
                du < nCcN ∧ dv < nCcN ∧
                CcClauseJustEq d premTerms s.header.concl mapTids du dv true)
            (fun (j, ()) => nDiseqsBv.toNat - j.toNat)
            (fun _ hJJ => by
              c0_hfast_nogrp_nobound
              exact hJJ (0#64, ()) ⟨Nat.zero_le _, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩)
            (fun _ (j, ()) ⟨hjLe, hdiseqsJ⟩ ihJ => ?_)
          c0_hsplit_nobound
          · have hjLt : j.toNat < nDiseqsBv.toNat := hc
            c0_hfast_nogrp_nobound
            refine wp_cc_rd_cc32_bind hAuxRd32 hccPtrEq
              (offN := 4 * (6 + 4 * nCcN + 2 * nEqsBv.toNat + 2 * j.toNat))
              (by exact (cc_expected_bytes_toNat _ nEqsBv j
                    (by rw [hnCcBvN]; exact hnCcMax) hnEqsMax
                    (Nat.le_trans (Nat.le_of_lt hjLt) hnDiseqsMax)).trans (by rw [hnCcBvN]))
              hcertFit hccEndCert
              (by simpa using cc_diseq_off_fit hjLt 0 (by decide) hccLenExact) hmCert
              fun duBv hduDef => ?_
            c0_hfast_nogrp_nobound
            refine wp_cc_rd_cc32_bind hAuxRd32 hccPtrEq
              (offN := 4 * (6 + 4 * nCcN + 2 * nEqsBv.toNat + 2 * j.toNat + 1))
              (by exact (cc_diseq_off1_toNat _ nEqsBv j (by rw [hnCcBvN]; exact hnCcMax) hnEqsMax
                    (Nat.le_trans (Nat.le_of_lt hjLt) hnDiseqsMax)).trans (by rw [hnCcBvN]))
              hcertFit hccEndCert
              (cc_diseq_off_fit hjLt 1 (by decide) hccLenExact) hmCert fun dvBv hdvDef => ?_
            frecipe cc_ret0 herr0 hduLtB
            have hduLt : duBv.toNat < nCcN := Nat.lt_of_not_ge (hnCcMod ▸ hduLtB)
            frecipe cc_ret0 herr0 hdvLtB
            have hdvLt : dvBv.toNat < nCcN := Nat.lt_of_not_ge (hnCcMod ▸ hdvLtB)
            refine wp_cc_justify_pair hAuxRd32 hJustEq hstepPtr hact hm hmCert hmapPtrEq
              hduLt hdvLt hnCcMax hmapLenLe hauxFit hcertFit rfl herr0 fun hjust => ?_
            c0_hfast_nogrp_nobound
            have hjSucc : (j + 1#64).toNat = j.toNat + 1 := cc_bv64_succ_toNat hjLt
            exact ihJ (j + 1#64, ())
              (by dsimp only; rw [hjSucc]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _))
              ⟨by rw [hjSucc]; exact hjLt, fun r hr => by
                rw [hjSucc] at hr; by_cases hre : r = j.toNat
                · subst hre; dsimp only; rw [hduDef, hdvDef]; exact ⟨hduLt, hdvLt, hjust⟩
                · exact hdiseqsJ r (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) hre)⟩
          · have hjEq : j.toNat = nDiseqsBv.toNat := Nat.le_antisymm hjLe (Nat.le_of_not_lt hc)
            rw [hjEq] at hdiseqsJ; c0_hfast_nogrp_nobound
            exact hJGoal (Or.inl ⟨hndPos, hdiseqsJ⟩)
        · have hnd0 : nDiseqsBv.toNat = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hc)
          rw [← hkCcSingle]; (try dsimp only)
          frecipe cc_ret0 herr0 hglLtB
          have hglLt : glhsBv.toNat < nCcN := Nat.lt_of_not_ge (hnCcMod ▸ hglLtB)
          frecipe cc_ret0 herr0 hgrLtB
          have hgrLt : grhsBv.toNat < nCcN := Nat.lt_of_not_ge (hnCcMod ▸ hgrLtB)
          refine wp_cc_justify_pair hAuxRd32 hJustEq hstepPtr hact hm hmCert hmapPtrEq
            hglLt hgrLt hnCcMax hmapLenLe hauxFit hcertFit rfl herr0 fun hjust => ?_
          c0_hfast_nogrp_nobound
          exact hJGoal (Or.inr ⟨hnd0, hglLt, hgrLt, hjust⟩)

/-! ## 6. Compile-Time `#assert_std3` Kernel Axiom Audits -/

#assert_std3 cpc_aux_rd32_wp
#assert_std3 cpc_aux_rd64_wp
#assert_std3 cpc_cert_aux_off_wp
#assert_std3 cpc_node_lit_base_wp
#assert_std3 cpc_node_lit_bound_wp
#assert_std3 cpc_sym_addr_wp
#assert_std3 cpc_eq_matches_wp
#assert_std3 cpc_lit_justifies_eq_wp
#assert_std3 cpc_justify_eq_wp
#assert_std3 cpc_check_sub_cc_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
