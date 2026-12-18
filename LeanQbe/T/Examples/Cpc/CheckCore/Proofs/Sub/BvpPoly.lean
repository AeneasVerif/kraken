/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Proofs
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard

/-!
# Shared BV Polynomial (`StepOp.subBvp` `0x0085`) Poly-Match & SOP WP Proofs (`BvpPoly`)

Proves `<= std3` (`set_option framecalc.check true`)
for shared BvPoly/DAG helpers and `cpc_bv_check_poly_match_wp`,
`cpc_bv_check_diff_eq_wp`, and `cpc_bv_check_sop_wp` (re-exported via `Sub.Bvp1`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.FC.RegionBytes
  LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext LeanQbe.T.Examples.Cpc.SmtLib2
  LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag LeanQbe.T.Examples.GrindCheckers
  LeanQbe.T.Examples.GrindCheckers.BvPoly LeanQbe.T.Examples.Cpc.CheckCore.Src
  LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat LeanQbe.T.Examples.Cpc.CheckCore.Spec
  LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
  LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch LeanQbe.T.Examples.Cpc.CheckCore.Proofs
  LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC CpcWpKit

/-! ## 1. Shared BitVec, `bytesOf`, `CpcWork`, & Memory Helpers -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem mul8_add8_le {k n : Nat} (h : k < n) : 8 * k + 8 ≤ 8 * n :=
  Nat.mul_succ 8 k ▸ Nat.mul_le_mul_left 8 h
private theorem mul8_lt64 {cP : BitVec 64} {cert : List UInt8} {off n k : Nat}
    (hcF : cP.toNat + cert.length < 2 ^ 64) (hbnd : off + 8 * n ≤ cert.length) (hk : k ≤ n) :
    8 * k < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left 8 hk)
    (Nat.le_trans (Nat.le_add_left _ off) hbnd)) (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcF)
private theorem off_mul8_add8_le {off n k len : Nat} (hbnd : off + 8 * n ≤ len) (hk : k < n) :
    off + 8 * k + 8 ≤ len :=
  Nat.add_assoc off (8 * k) 8 ▸ Nat.le_trans (Nat.add_le_add_left (mul8_add8_le hk) off) hbnd
private theorem off_mul8_sub_le {off n lo hi len : Nat} (hbnd : off + 8 * n ≤ len)
    (hlo : lo ≤ hi) (hhi : hi ≤ n) : off + 8 * lo + 8 * (hi - lo) ≤ len := by
  rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hlo]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hhi) off) hbnd
private theorem sub_take_len {α : Type} (xs : List α) {lo hi : Nat}
    (hhi : hi ≤ xs.length) : ((xs.drop lo).take (hi - lo)).length = hi - lo := by
  rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.sub_le_sub_right hhi lo)]
private theorem poly_sub_lt30 {ws : List (BitVec 64)} {lo hi n : Nat} (hle : hi ≤ ws.length)
    (hhi : hi = lo + 1 + 3 * n) (hn : n ≤ 0x10000000) :
    ((ws.drop lo).take (hi - lo)).length < 2 ^ 30 := by
  rw [sub_take_len ws hle, hhi, Nat.add_assoc, Nat.add_sub_cancel_left]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hn) 1) (d_true rfl)
private theorem nat_or_two_pow_mul {k a b : Nat} (ha : a < 2 ^ k) :
    (a ||| (2 ^ k * b)) = a + 2 ^ k * b := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  by_cases h : i < k
  · rw [Nat.testBit_two_pow_mul, Nat.add_comm, Nat.testBit_two_pow_mul_add _ ha]
    simp only [h, Nat.not_le.mpr h, ↓reduceIte, decide_false, Bool.false_and, Bool.or_false]
  · have hge := Nat.le_of_not_lt h
    have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (d_true rfl) hge))
    rw [ha0, Bool.false_or, Nat.add_comm, Nat.testBit_two_pow_mul_add _ ha,
      Nat.testBit_two_pow_mul]
    simp only [h, hge, ↓reduceIte, decide_true, Bool.true_and]
private theorem add_mul_mod_div_lo {k a b : Nat} (ha : a < k) :
    (a + k * b) % k = a ∧ (a + k * b) / k = b :=
  ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha],
   by rw [Nat.add_mul_div_left _ _ (Nat.lt_of_le_of_lt (Nat.zero_le a) ha),
       Nat.div_eq_of_lt ha, Nat.zero_add]⟩
private theorem wp_let_tail {α : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → Expr Val Cont [i64]} {a : α} (h : ∀ k, a = k → wp Γ Q X (f k) m) :
    wp Γ Q X (f a) m := h a rfl
private theorem wp_let_tail2 {α β : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → β → Expr Val Cont [i64]} {a : α} {b : β}
    (h : ∀ k1 k2, a = k1 → b = k2 → wp Γ Q X (f k1 k2) m) : wp Γ Q X (f a b) m := h a b rfl rfl

public theorem bvp_wp_st64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {v a : Arg Val i64} {cont : Expr Val Cont rs} (hi : i < xs.length)
    (hm : (array (t := i64) base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hcont : ∀ m', (array (t := i64) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m :=
  wp_store_array64 hm ha hi hcont
public theorem bvp_arr64_eq :
    ∀ (a : BitVec 64) (xs : List (BitVec 64)), array64 a xs = array (t := i64) a xs
  | _, [] => rfl
  | a, _ :: xs => by simp only [array64, bvp_arr64_eq _ xs]; rfl
public theorem bvp_wp_load_array_u32_loc {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hi : i < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (4 * i))
    (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_array32 hm ha hi hk
public theorem bvp_pack8_nv_w {lo hi : BitVec 64} (hlo : lo.toNat < 256) (hhi : hi.toNat < 256) :
    ((lo ||| (hi <<< (OfNat.ofNat 8 : Nat))) &&& 0xFF#64).toNat = lo.toNat ∧ (((lo ||| (hi <<<
    (OfNat.ofNat 8 : Nat))) >>> 8) &&& 0xFF#64).toNat = hi.toNat := by
  have hsh : (hi <<< (OfNat.ofNat 8 : Nat)).toNat = 2 ^ 8 * hi.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hhi (d_true rfl)) (d_true rfl))]
  have hor : (lo ||| (hi <<< (OfNat.ofNat 8 : Nat))).toNat = lo.toNat + 2 ^ 8 * hi.toNat := by
    rw [BitVec.toNat_or, hsh, nat_or_two_pow_mul hlo]
  have hmd := add_mul_mod_div_lo (k := 2 ^ 8) (b := hi.toNat) hlo
  constructor
  · rw [BitVec.toNat_and, hor, show (0xFF#64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hmd.1]
  · rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hor, Nat.shiftRight_eq_div_pow, hmd.2,
      show (0xFF#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hhi]
public theorem bvp_rd64_cert_bo {cert : List UInt8} {off k : Nat} {ws : List (BitVec 64)}
    (hbo : bytesOf (t := i64) ws = (cert.drop off).take (8 * ws.length)) (hk : k < ws.length) :
    auxRd64 cert (off + 8 * k) = ws.getD k 0#64 := by
  rw [← auxRd64_drop, ← auxRd64_take (n := 8 * ws.length) (mul8_add8_le hk), ← hbo,
    auxRd64_bytesOf_i64_at ws k hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    Option.getD_some]
public theorem bvp_cert_bo_sub {cert : List UInt8} {off lo hi : Nat} {ws : List (BitVec 64)}
    (hbo : bytesOf (t := i64) ws = (cert.drop off).take (8 * ws.length))
    (hlo : lo ≤ hi) (hhi : hi ≤ ws.length) :
    let sub := (ws.drop lo).take (hi - lo)
    sub.length = hi - lo ∧
      bytesOf (t := i64) sub = (cert.drop (off + 8 * lo)).take (8 * sub.length) := by
  by_cases h0 : ws.length = 0
  · obtain rfl : hi = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hhi)
    obtain rfl : lo = 0 := Nat.eq_zero_of_le_zero hlo
    exact ⟨rfl, rfl⟩
  · have hl := congrArg List.length hbo
    rw [bytesOf64_length, List.length_take, List.length_drop] at hl
    have hpos : 0 < 8 * ws.length := Nat.mul_pos (d_true rfl) (Nat.pos_of_ne_zero h0)
    have hle1 : 8 * ws.length ≤ cert.length - off := hl ▸ Nat.min_le_right _ _
    have hoffLe : off ≤ cert.length :=
      Nat.le_of_lt (Nat.lt_of_sub_pos (Nat.lt_of_lt_of_le hpos hle1))
    have hbnd : off + 8 * ws.length ≤ cert.length :=
      Nat.add_sub_of_le hoffLe ▸ Nat.add_le_add_left hle1 off
    have hb := bytesOf64_subslice hbnd hbo lo (hi - lo) (by rw [Nat.add_sub_of_le hlo]; exact hhi)
    refine ⟨hb.1, ?_⟩; rw [hb.1]; exact hb.2
private theorem bvp_arr64_bytes (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) :
    array (t := i64) p ws = bytes p (bytesOf (t := i64) ws) := by
  funext m; apply propext; constructor
  · intro hm; exact (array_eq_bytesOf (t := i64) p ws h hm).symm
  · intro hm; rw [← hm]; exact array_bytes (t := i64) p ws h
public theorem bvp_cert_bp_arr {cP bpPtr : BitVec 64} {cert : List UInt8} {bpOff : Nat}
    {bpWs : List (BitVec 64)} (hfit : cP.toNat + cert.length < 2 ^ 64)
    (hptr : bpPtr = cP + BitVec.ofNat 64 bpOff)
    (hbnd : bpOff + 8 * bpWs.length ≤ cert.length)
    (hbo : bytesOf (t := i64) bpWs = (cert.drop bpOff).take (8 * bpWs.length)) :
    ∃ Rcert : Mem 64 → Prop, bytes cP cert = (array (t := i64) bpPtr bpWs ⋆ Rcert) := by
  have hcLe : cert.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  have hsp := bytes_slice cP cert bpOff (8 * bpWs.length) hbnd hcLe
  rw [← hptr, ← hbo, ← bvp_arr64_bytes bpPtr bpWs
    (Nat.le_of_lt (mul8_lt64 hfit hbnd (Nat.le_refl _)))] at hsp
  exact ⟨_, hsp⟩
private theorem bvp_toBytes8_ofInt64_eq (x : Int) : Int.toBytes 8 (BitVec.ofInt 64 x).toInt =
    Int.toBytes 8 x := by
  rw [← Int.toBytes_emod 8, ← Int.toBytes_emod 8 x]; congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := Int.pow_pos (d_true rfl)
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]; cases (BitVec.ofInt 64 x).msb
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.emod_emod]
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]
public theorem bvp_exists_words64 : ∀ (k : Nat) (bs : List UInt8),
      bs.length = 8 * k → ∃ ws : List (BitVec 64), ws.length = k ∧ bytesOf (t := i64) ws = bs
  | 0, bs, hlen => by
    obtain rfl := List.eq_nil_of_length_eq_zero hlen; exact ⟨[], rfl, rfl⟩
  | k + 1, bs, hlen => by
    have hlen1 : (bs.take 8).length = 8 :=
      List.length_take_of_le (hlen ▸ Nat.mul_succ 8 k ▸ Nat.le_add_left 8 (8 * k))
    obtain ⟨ws, hws, hbw⟩ := bvp_exists_words64 k (bs.drop 8)
      (by rw [List.length_drop, hlen, Nat.mul_succ, Nat.add_sub_cancel])
    refine ⟨BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) :: ws, by simp only [List.length_cons, hws],
      ?_⟩
    change Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))).toInt ++
      bytesOf (t := i64) ws = bs
    rw [hbw, bvp_toBytes8_ofInt64_eq]; have htb := Int.toBytes_ofBytes_all (bs.take 8)
    rw [hlen1] at htb; rw [htb]; exact List.take_append_drop 8 bs
public theorem bvp_pk_nv_cap {lo hi : BitVec 64} (hlo : lo.toNat < 2 ^ 32)
    (hhi : hi.toNat < 2 ^ 32) :
    ((lo ||| (hi <<< (OfNat.ofNat 32 : Nat))) &&& 0xFFFFFFFF#64).toNat = lo.toNat ∧ ((lo ||| (hi <<<
    (OfNat.ofNat 32 : Nat))) >>> 32).toNat = hi.toNat := by
  have hor : (lo ||| (hi <<< (OfNat.ofNat 32 : Nat))).toNat = lo.toNat + 2 ^ 32 * hi.toNat :=
    cpc_bv64_or_shl32_toNat hlo hhi
  have hmd := add_mul_mod_div_lo (k := 2 ^ 32) (b := hi.toNat) hlo
  constructor
  · rw [BitVec.toNat_and, hor, show (0xFFFFFFFF#64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hmd.1]
  · rw [BitVec.toNat_ushiftRight, hor, Nat.shiftRight_eq_div_pow, hmd.2]
public theorem bvp_rawSw_nat {wL : BitVec 64} {scrOff : Nat} (hle : scrOff ≤ wL.toNat) : (((wL -
    BitVec.ofNat 64 scrOff) >>> (OfNat.ofNat 3 : Nat)) <<< (OfNat.ofNat 3 : Nat)).toNat = ((wL.toNat
    - scrOff) / 8) * 8 := by
  have hsoLt : scrOff < 2 ^ 64 := Nat.lt_of_le_of_lt hle wL.isLt
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [bv64_ofNat_toNat_of_lt hsoLt]; exact hle)),
    bv64_ofNat_toNat_of_lt hsoLt, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  change ((wL.toNat - scrOff) / 8) * 8 % 2 ^ 64 = _
  exact Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_mul_le_self _ 8) (Nat.sub_le _ _)) wL.isLt)
private theorem bvp_cap_sw {swB : BitVec 64} (hge : 1088 ≤ swB.toNat) :
    ((swB - (1024 : Val i64)) >>> (OfNat.ofNat 6 : Nat)).toNat = (swB.toNat - 1024) / 64 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_trans (d_true rfl) hge))]
  rfl
public theorem bvp_shl3_nat {x : BitVec 64} (hx : 8 * x.toNat < 2 ^ 64) :
    (x <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * x.toNat := cpc_bv64_shl3_nat_toNat hx
public theorem bvp_shl3_ofNat {x : BitVec 64} (hx : 8 * x.toNat < 2 ^ 64) :
    (x <<< (OfNat.ofNat 3 : Nat)) = BitVec.ofNat 64 (8 * x.toNat) :=
  BitVec.eq_of_toNat_eq ((bvp_shl3_nat hx).trans (bv64_ofNat_toNat_of_lt hx).symm)
private theorem mul8_ofNat {x : BitVec 64} (hx : 8 * x.toNat < 2 ^ 64) : (x * (8 : Val i64)) =
    BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8 : Val i64).toNat = 8 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt hx, bv64_ofNat_toNat_of_lt hx]
public theorem bvp_pos_step {pos n : BitVec 64} (h : pos.toNat + 1 + 3 * n.toNat < 2 ^ 64) :
    (pos + (1 : Val i64) + (3 : Val i64) * n).toNat = pos.toNat + 1 + 3 * n.toNat := by
  have h1 : (pos + (1 : Val i64)).toNat = pos.toNat + 1 :=
    bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h)
  have h3 : ((3 : Val i64) * n).toNat = 3 * n.toNat := by
    rw [BitVec.toNat_mul, show (3 : Val i64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)]
  rw [bv64_add_toNat (by rw [h1, h3]; exact h), h1, h3]
public theorem bvp_vm_off4 {vC : BitVec 64} (hv : vC.toNat < 16) : (((1 : Val i64) + vC) <<<
    (OfNat.ofNat 2 : Nat)).toNat = 4 * (1 + vC.toNat) := by
  have h1 : ((1 : Val i64) + vC).toNat = 1 + vC.toNat :=
    bv64_add_toNat (Nat.lt_trans (Nat.add_lt_add_left hv 1) (d_true rfl))
  rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq]
  change (1 + vC.toNat) * 4 % 2 ^ 64 = _
  rw [Nat.mul_comm, Nat.mod_eq_of_lt (Nat.lt_trans
    (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hv 1) (d_true rfl)) (d_true rfl))]
public theorem bvp_bv32_zext64_eq_ofNat (u : BitVec 32) :
    BitVec.setWidth 64 u = BitVec.ofNat 64 u.toNat :=
  BitVec.eq_of_toNat_eq ((bv32_setWidth64_toNat u).trans
    (bv64_ofNat_toNat_of_lt (Nat.lt_trans u.isLt (d_true rfl))).symm)

/-! ## 2. Shared DAG, Node-Typing, & `DagView` Helpers -/

public theorem bvp_u16_of_bv32 {u want : UInt16} {v : BitVec 32}
    (h : BitVec.ofNat 32 u.toNat = v) (hw : v.toNat = want.toNat) : u = want := by
  have hu : u.toNat < 2 ^ 32 := Nat.lt_trans u.toNat_lt (d_true rfl)
  have hn := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu, hw] at hn
  exact UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
public theorem bvp_ar_of_bv32 {ar want : ArityCode} {v : BitVec 32} (h : BitVec.ofNat 32
    ar.toUInt16.toNat = v) (hw : v.toNat = want.toUInt16.toNat) : ar = want :=
  cpc_arity_eq_of_bv32 (h.trans (BitVec.eq_of_toNat_eq (by
    rw [hw, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans want.toUInt16.toNat_lt (d_true rfl))])))
public theorem bvp_nodeRec?_of_lt {p : Prob} {c : Cert} {nid : Nat} (hnid : nid < (⟨p, c⟩ :
    DagView).nNodes) : ∃ nr : NodeRec, (⟨p, c⟩ : DagView).nodeRec? nid = some nr :=
  dagView_nodeRec?_of_lt hnid
public theorem bvp_dec_ar_op {nr : NodeRec} {rawAr rawOp : BitVec 32}
    (wantAr : ArityCode) (wantOp : UInt16)
    (harEq : rawAr = BitVec.ofNat 32 nr.ar.toUInt16.toNat)
    (hopEq : rawOp = BitVec.ofNat 32 nr.op.toNat)
    (harD : decide (rawAr = BitVec.ofNat 32 wantAr.toUInt16.toNat) = true)
    (hopD : decide (rawOp = BitVec.ofNat 32 wantOp.toNat) = true) :
    nr.ar = wantAr ∧ nr.op = wantOp :=
  ⟨bvp_ar_of_bv32 (harEq.symm.trans (of_decide_eq_true harD))
     (by rw [BitVec.toNat_ofNat,
           Nat.mod_eq_of_lt (Nat.lt_trans wantAr.toUInt16.toNat_lt (d_true rfl))]),
   bvp_u16_of_bv32 (hopEq.symm.trans (of_decide_eq_true hopD))
     (by rw [BitVec.toNat_ofNat,
           Nat.mod_eq_of_lt (Nat.lt_trans wantOp.toNat_lt (d_true rfl))])⟩
public theorem bvp_decode_op_ar_inline2 {nr : NodeRec} {opAr wantOpBv : BitVec 32}
    {wantOp : UInt16} (hopEq : (opAr &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat) (harEq :
    (opAr >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat) (hwant : wantOpBv = BitVec.ofNat 32
    wantOp.toNat) (h : opAr = (wantOpBv ||| 0x20000#32)) : nr.ar = .inline2 ∧ nr.op = wantOp := by
  subst hwant; have hwLt : wantOp.toNat < 2 ^ 16 := wantOp.toNat_lt
  have horNat : (BitVec.ofNat 32 wantOp.toNat ||| 0x20000#32).toNat =
      wantOp.toNat + 2 ^ 16 * 2 := by
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hwLt (d_true rfl)),
      show (0x20000#32 : BitVec 32).toNat = 2 ^ 16 * 2 from rfl, nat_or_two_pow_mul hwLt]
  have hmd := add_mul_mod_div_lo (k := 2 ^ 16) (b := 2) hwLt
  have harN : (opAr >>> 16).toNat = 2 := by
    rw [h, BitVec.toNat_ushiftRight, horNat, Nat.shiftRight_eq_div_pow, hmd.2]
  have hopN : (opAr &&& 0xFFFF#32).toNat = wantOp.toNat := by
    rw [h, BitVec.toNat_and, horNat, show (0xFFFF#32).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hmd.1]
  exact ⟨bvp_ar_of_bv32 harEq.symm harN, bvp_u16_of_bv32 hopEq.symm hopN⟩
public theorem bvp_pack_pair32_parts (a b : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 a ||| (BitVec.setWidth 64 b <<< (OfNat.ofNat 32 : Nat)))
      = a ∧
    BitVec.setWidth 32
      ((BitVec.setWidth 64 a ||| (BitVec.setWidth 64 b <<< (OfNat.ofNat 32 : Nat))) >>> 32) =
      b := by
  have hp := cpc_pack_u32_pair_props a b
  exact ⟨hp.1, hp.2.2.1⟩
public theorem bvp_wp_call_pool_elem {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {wfMode : WfMode}
    {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8}
    {c : Cert} {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid idx : Nat} (_hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hidx : idx < ((⟨p, c⟩ : DagView).poolForNode nid).size) {aBase aIdx : Arg Val i64}
    {k : Tup Val [i32] → Expr Val Cont rs} {R : Mem 64 → Prop}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hbase : aBase.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
      in0Ptr certPtr in0 cert)
    (haIdx : aIdx.val.toNat = idx)
    (hk : wp Γ Q X (k ((((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx).toBitVec, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, aIdx, ()) k) m :=
  wp_call_rd_pool_at hRd32 hctx hm hbase haIdx hidx hk
public theorem bvp_subUnwrapNot?_lt_of_rawDagCtx {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {tid : Nat} (htid : tid < (⟨p, c⟩ : DagView).nNodes)
    {inner : UInt32} (hun : subUnwrapNot? ⟨p, c⟩ tid = some inner) :
    inner.toNat < (⟨p, c⟩ : DagView).nNodes ∧ inner ≠ noneId :=
  (cpc_dagUnwrapNot?_bounds hctx htid hun).2
private theorem vnr_inline1_chk {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo}
    {nr : NodeRec} {info : ValidNodeInfo} {op : NodeOp}
    (hv : validateNodeRec? pool lits sorts syms pref nr = some info)
    (har : nr.ar = .inline1) (ho : nr.op = op.toUInt16)
    (hnon : isNonOpNodeTag op = false) (hbnd : isBinderNodeOp op = false) :
    ∃ hS : nr.sortId.toNat < sorts.size,
      nr.a0.toNat < pref.size ∧ info.sort = sorts[nr.sortId.toNat]'hS ∧
      checkOpTypingB pref op [nr.a0.toNat] (sorts[nr.sortId.toNat]'hS) = true := by
  unfold validateNodeRec? at hv
  by_cases hS : nr.sortId.toNat < sorts.size
  · rw [dite_eq_left hS] at hv
    change Option.bind (NodeOp.ofUInt16? nr.op) _ = some info at hv
    rw [ho, NodeOp.ofUInt16?_toUInt16, Option.bind_some, har] at hv
    change (if (isNonOpNodeTag op || isBinderNodeOp op || decide (nr.a0.toNat ≥ pref.size) ||
        (nr.a1 != 0)) = true then none
      else if checkOpTypingB pref op [nr.a0.toNat] (sorts[nr.sortId.toNat]'hS) = true then
        some { sort := sorts[nr.sortId.toNat]'hS } else none) = some info at hv
    rcases Wire.ite_none_elim hv with ⟨hnb, hv⟩; rcases Wire.ite_some_elim hv with ⟨hchk, hinfo⟩
    exact ⟨hS, Nat.lt_of_not_le fun h => hnb (by rw [hnon, hbnd, decide_eq_true h]; rfl),
      congrArg ValidNodeInfo.sort hinfo.symm, hchk⟩
  · rw [dite_eq_right hS] at hv; cases hv
private theorem vnr_inline2_chk {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo}
    {nr : NodeRec} {info : ValidNodeInfo} {op : NodeOp}
    (hv : validateNodeRec? pool lits sorts syms pref nr = some info)
    (har : nr.ar = .inline2) (ho : nr.op = op.toUInt16)
    (hnon : isNonOpNodeTag op = false) (hbnd : isBinderNodeOp op = false) :
    ∃ hS : nr.sortId.toNat < sorts.size,
      nr.a0.toNat < pref.size ∧ nr.a1.toNat < pref.size ∧ info.sort = sorts[nr.sortId.toNat]'hS ∧
      checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (sorts[nr.sortId.toNat]'hS) = true := by
  unfold validateNodeRec? at hv
  by_cases hS : nr.sortId.toNat < sorts.size
  · rw [dite_eq_left hS] at hv
    change Option.bind (NodeOp.ofUInt16? nr.op) _ = some info at hv
    rw [ho, NodeOp.ofUInt16?_toUInt16, Option.bind_some, har] at hv
    change (if (isNonOpNodeTag op || isBinderNodeOp op || decide (nr.a0.toNat ≥ pref.size) ||
        decide (nr.a1.toNat ≥ pref.size)) = true then none
      else if checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (sorts[nr.sortId.toNat]'hS) = true
        then some { sort := sorts[nr.sortId.toNat]'hS } else none) = some info at hv
    rcases Wire.ite_none_elim hv with ⟨hnb, hv⟩; rcases Wire.ite_some_elim hv with ⟨hchk, hinfo⟩
    exact ⟨hS, Nat.lt_of_not_le fun h => hnb (by rw [hnon, hbnd, decide_eq_true h]; rfl),
      Nat.lt_of_not_le fun h => hnb (by rw [hnon, hbnd, decide_eq_true h, Bool.or_true]),
      congrArg ValidNodeInfo.sort hinfo.symm, hchk⟩
  · rw [dite_eq_right hS] at hv; cases hv
private theorem chk_bv_unary {pref : Array ValidNodeInfo} {a0 w : Nat} (h0 : a0 < pref.size)
    (h : checkOpTypingB pref .bvneg [a0] (.bv w) = true) : (pref[a0]'h0).sort = .bv w := by
  change (match [if h : a0 < pref.size then pref[a0].sort else SmtSort.bool] with
    | [SmtSort.bv w0] => (SmtSort.bv w == SmtSort.bv w0) | _ => false) = true at h
  rw [dite_eq_left h0] at h
  cases hs : (pref[a0]'h0).sort with
  | bv w0 => rw [hs] at h; exact congrArg SmtSort.bv (SmtSort.bv.inj (beq_iff_eq.mp h)).symm
  | _ => rw [hs] at h; cases h
private theorem chk_bv_bin2 {pref : Array ValidNodeInfo} {a0 a1 w : Nat}
    (h0 : a0 < pref.size) (h1 : a1 < pref.size) {op : NodeOp}
    (hop : op = .bvadd ∨ op = .bvsub ∨ op = .bvmul)
    (h : checkOpTypingB pref op [a0, a1] (.bv w) = true) :
    (pref[a0]'h0).sort = .bv w ∧ (pref[a1]'h1).sort = .bv w := by
  have hnary : (match [(pref[a0]'h0).sort, (pref[a1]'h1).sort] with
      | SmtSort.bv w0 :: s1 :: r => allEqSort (SmtSort.bv w0) (s1 :: r) &&
          (SmtSort.bv w == SmtSort.bv w0) | _ => false) = true →
      (pref[a0]'h0).sort = .bv w ∧ (pref[a1]'h1).sort = .bv w := fun h' => by
    cases hs0 : (pref[a0]'h0).sort with
    | bv w0 =>
      rw [hs0] at h'; rcases (Bool.and_eq_true _ _).mp h' with ⟨h1e, hwe⟩
      have hw0 := SmtSort.bv.inj (beq_iff_eq.mp hwe)
      exact ⟨hw0 ▸ rfl, hw0 ▸ beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h1e).1⟩
    | _ => rw [hs0] at h'; cases h'
  rcases hop with rfl | rfl | rfl
  · change (match [if h : a0 < pref.size then pref[a0].sort else SmtSort.bool,
        if h : a1 < pref.size then pref[a1].sort else SmtSort.bool] with
      | SmtSort.bv w0 :: s1 :: r => allEqSort (SmtSort.bv w0) (s1 :: r) &&
          (SmtSort.bv w == SmtSort.bv w0) | _ => false) = true at h
    rw [dite_eq_left h0, dite_eq_left h1] at h; exact hnary h
  · change (match [if h : a0 < pref.size then pref[a0].sort else SmtSort.bool,
        if h : a1 < pref.size then pref[a1].sort else SmtSort.bool] with
      | [SmtSort.bv w1, SmtSort.bv w2] => (w1 == w2) && (SmtSort.bv w == SmtSort.bv w1)
      | _ => false) = true at h
    rw [dite_eq_left h0, dite_eq_left h1] at h
    cases hs0 : (pref[a0]'h0).sort with
    | bv w1 =>
      rw [hs0] at h; cases hs1 : (pref[a1]'h1).sort with
      | bv w2 =>
        rw [hs1] at h; rcases (Bool.and_eq_true _ _).mp h with ⟨h12, hww1⟩
        have hw1 := SmtSort.bv.inj (beq_iff_eq.mp hww1)
        exact ⟨hw1 ▸ rfl, (hw1.trans (beq_iff_eq.mp h12)) ▸ rfl⟩
      | _ => rw [hs1] at h; cases h
    | _ => rw [hs0] at h; cases h
  · change (match [if h : a0 < pref.size then pref[a0].sort else SmtSort.bool,
        if h : a1 < pref.size then pref[a1].sort else SmtSort.bool] with
      | SmtSort.bv w0 :: s1 :: r => allEqSort (SmtSort.bv w0) (s1 :: r) &&
          (SmtSort.bv w == SmtSort.bv w0) | _ => false) = true at h
    rw [dite_eq_left h0, dite_eq_left h1] at h; exact hnary h
private theorem chk_eq_like {pref : Array ValidNodeInfo} {a0 a1 : Nat} {ds : SmtSort}
    (h0 : a0 < pref.size) (h1 : a1 < pref.size) {op : NodeOp} (hop : op = .eq ∨ op = .distinct)
    (h : checkOpTypingB pref op [a0, a1] ds = true) :
    (pref[a1]'h1).sort = (pref[a0]'h0).sort := by
  rcases hop with rfl | rfl <;> (
    change (((if h : a1 < pref.size then pref[a1].sort else SmtSort.bool) ==
      (if h : a0 < pref.size then pref[a0].sort else SmtSort.bool)) && true &&
      (ds == SmtSort.bool)) = true at h
    rw [dite_eq_left h0, dite_eq_left h1] at h
    exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1)
public theorem bvp_ch_sorts {wfMode : WfMode} {iP cP : BitVec 64} {in0 cert : List UInt8} {p : Prob}
    {rom : List UInt8} {c : Cert} {aS : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aN : Array
    ValidNodeInfo} (hctx : RawDagCtx wfMode iP cP in0 cert p rom c aS aSy aN) {nid : Nat} {nr :
    NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes) (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some
    nr) :
    let d : DagView := ⟨p, c⟩
    (∀ w, d.nodeSortExt nid = .bv w → nr.ar = .inline1 → nr.op = NodeOp.bvneg.toUInt16 →
      nr.a0.toNat < nid ∧ d.nodeSortExt nr.a0.toNat = .bv w) ∧
    (∀ w, d.nodeSortExt nid = .bv w → nr.ar = .inline2 → (nr.op = NodeOp.bvadd.toUInt16 ∨
      nr.op = NodeOp.bvsub.toUInt16 ∨ nr.op = NodeOp.bvmul.toUInt16) → nr.a0.toNat < nid ∧
      nr.a1.toNat < nid ∧ d.nodeSortExt nr.a0.toNat = .bv w ∧ d.nodeSortExt nr.a1.toNat = .bv w)
    := by
  dsimp only
  rcases dag_node_val hctx hnid hnr with ⟨sorts, syms, _, pref, info, hpsz, hpS, hinfoS, hvnM⟩
  refine ⟨fun w hns har1 hopNeg => ?_, fun w hns har2 hop2 => ?_⟩
  · have hv0 := validateNodeRec?_of_mode_nonDt hvnM (Or.inr (Or.inl har1))
    rcases vnr_inline1_chk hv0 har1 hopNeg rfl rfl with ⟨_, h0P, his, hchk⟩
    rw [← his, hinfoS, hns] at hchk
    exact ⟨hpsz ▸ h0P, (hpS _ h0P).symm.trans (chk_bv_unary h0P hchk)⟩
  · have hneDt : nr.op ≠ NodeOp.dtTester.toUInt16 := by
      rcases hop2 with h | h | h <;> (rw [h]; exact d_true rfl)
    have hv0 := validateNodeRec?_of_mode_nonDt hvnM
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨har2, hneDt⟩))))
    rcases hop2 with hop | hop | hop <;> (
      rcases vnr_inline2_chk hv0 har2 hop rfl rfl with ⟨_, h0P, h1P, his, hchk⟩
      rw [← his, hinfoS, hns] at hchk
      have ⟨s0, s1⟩ := chk_bv_bin2 h0P h1P
        (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hchk
      exact ⟨hpsz ▸ h0P, hpsz ▸ h1P, (hpS _ h0P).symm.trans s0, (hpS _ h1P).symm.trans s1⟩)
public theorem bvp_children_sorts_eq {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert :
    List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms : Array
    (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} (hctx : RawDagCtx wfMode in0Ptr certPtr in0
    cert p rom c allSorts allSyms allNodes) {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ :
    DagView).nNodes) (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) (har2 : nr.ar = .inline2)
    (hopCases : nr.op = NodeOp.eq.toUInt16 ∨ nr.op = NodeOp.distinct.toUInt16) : nr.a0.toNat < nid ∧
    nr.a1.toNat < nid ∧ (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = (⟨p, c⟩ : DagView).nodeSortExt
    nr.a0.toNat := by
  rcases dag_node_val hctx hnid hnr with ⟨sorts, syms, _, pref, info, hpsz, hpS, _, hvnM⟩
  have hne : nr.op ≠ NodeOp.dtTester.toUInt16 := by
    rcases hopCases with h | h <;> (rw [h]; exact d_true rfl)
  have hv0 := validateNodeRec?_of_mode_nonDt hvnM (Or.inr (Or.inr (Or.inr (Or.inl ⟨har2, hne⟩))))
  rcases hopCases with hop | hop <;> (
    rcases vnr_inline2_chk hv0 har2 hop rfl rfl with ⟨_, h0P, h1P, _, hchk⟩
    exact ⟨hpsz ▸ h0P, hpsz ▸ h1P, (hpS _ h1P).symm.trans
      ((chk_eq_like h0P h1P (by first | exact Or.inl rfl | exact Or.inr rfl) hchk).trans
        (hpS _ h0P))⟩)

/-! ## 3. Shared `BvPoly` Word & Parsing Helpers -/

public theorem bvp_poly_pos_el {ws : List (BitVec 64)} {lo hi : Nat} {poly : List BvTerm} (h :
    parsePolyAt ws lo = some (poly, hi)) : lo < ws.length ∧ (ws.getD lo 0#64).toNat ≤ 0x10000000 ∧
    hi = lo + 1 + 3 * (ws.getD lo 0#64).toNat ∧ hi ≤ ws.length ∧ parsePolyAt ((ws.drop lo).take (hi
    - lo)) 0 = some (poly, ((ws.drop lo).take (hi - lo)).length) := by
  unfold parsePolyAt at h
  by_cases hlt : lo < ws.length
  · rw [ite_eq_left hlt] at h
    let n := (ws.getD lo 0#64).toNat
    by_cases hok : n ≤ 0x10000000 ∧ 3 * n ≤ ws.length - lo - 1
    · rw [ite_eq_left hok] at h
      rcases Prod.mk.inj (Option.some.inj h) with ⟨hpoly, hhi'⟩
      have hhi : hi = lo + 1 + 3 * n := hhi'.symm
      have hhiLe : hi ≤ ws.length := by
        rw [hhi]; have h2 : 3 * n ≤ ws.length - (lo + 1) := Nat.sub_sub ws.length lo 1 ▸ hok.2
        exact Nat.add_sub_of_le hlt ▸ Nat.add_le_add_left h2 (lo + 1)
      have hloLeHi : lo ≤ hi := hhi ▸ Nat.le_trans (Nat.le_add_right lo 1) (Nat.le_add_right _ _)
      have hhiSub : hi - lo = 1 + 3 * n := by rw [hhi, Nat.add_assoc, Nat.add_sub_cancel_left]
      have hsubL : ((ws.drop lo).take (hi - lo)).length = hi - lo := sub_take_len ws hhiLe
      have hdtEq : ∀ (pos k m : Nat), pos + 3 * k ≤ m → lo + m ≤ ws.length → decodeTermsAt
          ((ws.drop lo).take m) pos k = decodeTermsAt ws (lo + pos) k := by
        intro pos k; induction k generalizing pos with
        | zero => intros; rfl
        | succ k ih =>
          intro m hm1 hm2; simp only [decodeTermsAt]
          have hm1' : pos + 3 + 3 * k ≤ m := by
            rw [Nat.mul_succ, Nat.add_comm (3 * k) 3, ← Nat.add_assoc] at hm1; exact hm1
          have h3 : pos + 3 ≤ m := Nat.le_trans (Nat.le_add_right _ _) hm1'
          have hg : ∀ o < m, ((ws.drop lo).take m).getD o 0#64 = ws.getD (lo + o) 0#64 := by
            intro o ho
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt ho, List.getElem?_drop]
          rw [hg pos (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (d_true rfl : 0 < 3)) h3),
            hg (pos + 1) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl : 1 < 3) pos) h3),
            hg (pos + 2) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl : 2 < 3) pos) h3),
            ih (pos + 3) m hm1' hm2]
          simp only [Nat.add_assoc]
      refine ⟨hlt, hok.1, hhi, hhiLe, ?_⟩; unfold parsePolyAt
      have h0Sub : 0 < hi - lo := hhiSub.symm ▸ Nat.add_pos_left (d_true rfl) (3 * n)
      have h0lt : 0 < ((ws.drop lo).take (hi - lo)).length := hsubL.symm ▸ h0Sub
      have hg0 : ((ws.drop lo).take (hi - lo)).getD 0 0#64 = ws.getD lo 0#64 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt h0Sub, List.getElem?_drop, Nat.add_zero]
      have hok' : n ≤ 0x10000000 ∧ 3 * n ≤ ((ws.drop lo).take (hi - lo)).length - 0 - 1 :=
        ⟨hok.1, by
          rw [hsubL, hhiSub, Nat.sub_zero, Nat.add_comm 1, Nat.add_sub_cancel]; exact Nat.le_refl _⟩
      rw [ite_eq_left h0lt, hg0, ite_eq_left hok']
      rw [hdtEq 1 n (hi - lo) (hhiSub ▸ Nat.le_refl _) (by rwa [Nat.add_sub_of_le hloLeHi]),
        hpoly, hsubL, Nat.zero_add, hhiSub]
    · rw [ite_eq_right hok] at h; cases h
  · rw [ite_eq_right hlt] at h; cases h
public theorem bvp_pairs0_el {ws : List (BitVec 64)} {pos endW : Nat}
    {pairs : List (List BvTerm × List
    BvTerm)} (h : parsePairsAt ws 0 pos = some (pairs, endW)) : pairs = [] ∧ endW = pos := by
  simp only [parsePairsAt, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
public theorem bvp_pairsS_el {ws : List (BitVec 64)} {k pos endW : Nat} {pairs : List (List BvTerm ×
    List BvTerm)} (h : parsePairsAt ws (k + 1) pos = some (pairs, endW)) : ∃ a b pos1 pos2 rest,
    parsePolyAt ws pos = some (a, pos1) ∧ parsePolyAt ws pos1 = some (b, pos2) ∧ parsePairsAt ws k
    pos2 = some (rest, endW) ∧ pairs = (a, b) :: rest := by
  simp only [parsePairsAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  rcases h with ⟨⟨a, p1⟩, ha, ⟨b, p2⟩, hb, ⟨rest, pe⟩, hr, rfl, rfl⟩
  exact ⟨a, b, p1, p2, rest, ha, hb, hr, rfl⟩
public theorem bvp_parsePairsAt_bounds {ws : List (BitVec 64)} :
    ∀ {k pos endW : Nat} {pairs : List (List BvTerm × List BvTerm)},
      parsePairsAt ws k pos = some (pairs, endW) →
      pos + 2 * k ≤ endW ∧ (0 < k → endW ≤ ws.length)
  | 0, _, _, _, h => by
    obtain ⟨_, rfl⟩ := bvp_pairs0_el h
    exact ⟨Nat.le_refl _, fun h0 => absurd h0 (Nat.lt_irrefl 0)⟩
  | k + 1, pos, endW, _, h => by
    obtain ⟨_, _, p1, p2, _, ha, hb, hr, _⟩ := bvp_pairsS_el h
    obtain ⟨_, _, hp1, _, _⟩ := bvp_poly_pos_el ha
    obtain ⟨_, _, hp2, hp2Le, _⟩ := bvp_poly_pos_el hb; have hr' := bvp_parsePairsAt_bounds hr
    have hp2G : pos + 2 ≤ p2 := hp2 ▸ Nat.le_trans
      (Nat.add_le_add_right (hp1 ▸ Nat.le_add_right _ _) 1) (Nat.le_add_right _ _)
    have hlo : pos + 2 * (k + 1) ≤ endW := by
      rw [Nat.mul_succ, Nat.add_comm (2 * k) 2, ← Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_right hp2G (2 * k)) hr'.1
    cases k with
    | zero => obtain ⟨_, rfl⟩ := bvp_pairs0_el hr; exact ⟨hlo, fun _ => hp2Le⟩
    | succ _ => exact ⟨hlo, fun _ => hr'.2 (Nat.succ_pos _)⟩
private theorem validWidth_of_not_bad {n : Nat}
    (h : (!(n == 8 || n == 16 || n == 32 || n == 64)) = false) : ValidWidth n := by
  rw [Bool.not_eq_false'] at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h | h) | h) | h <;> first
    | exact Or.inl h | exact Or.inr (Or.inl h)
    | exact Or.inr (Or.inr (Or.inl h)) | exact Or.inr (Or.inr (Or.inr h))
public theorem bvp_parseProbWords_elim {ws : List (BitVec 64)} {bp : BvPolyProb} (h : parseProbWords
    ws = some bp) : 6 ≤ ws.length ∧ bp.width = (ws.getD 1 0#64).toNat ∧ ValidWidth bp.width ∧ ∃ pos1
    pos2, parsePairsAt ws (ws.getD 3 0#64).toNat 6 = some (bp.lhsProds, pos1) ∧ parsePairsAt ws
    (ws.getD 4 0#64).toNat pos1 = some (bp.rhsProds, pos2) ∧ parsePolysAt ws (ws.getD 5 0#64).toNat
    pos2 = some (bp.hyps, ws.length) := by
  unfold parseProbWords at h
  rcases Wire.ite_none_elim h with ⟨h6, h⟩
  rcases Wire.ite_none_elim h with ⟨_, h⟩
  rcases Wire.ite_none_elim h with ⟨hwBad, h⟩
  have hwV := validWidth_of_not_bad (Bool.eq_false_iff.mpr hwBad)
  rcases Wire.ite_none_elim h with ⟨_, h⟩
  rcases Wire.ite_none_elim h with ⟨_, h⟩
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨lhs, pos1⟩, hl, ⟨rhs, pos2⟩, hr, ⟨hyps, pos3⟩, hh, h⟩
  rcases Wire.ite_some_elim h with ⟨hp3, hbp⟩
  have hp3Eq := beq_iff_eq.mp hp3; subst hp3Eq; subst hbp
  exact ⟨Nat.le_of_not_lt h6, rfl, hwV, pos1, pos2, hl, hr, hh⟩
public theorem bvp_parsePairsAt_snoc {ws : List (BitVec 64)} {k p0 p1 p2 p3 : Nat} {xs : List (List
    BvTerm × List BvTerm)} {a b : List BvTerm} (hxs : parsePairsAt ws k p0 = some (xs, p1)) (ha :
    parsePolyAt ws p1 = some (a, p2)) (hb : parsePolyAt ws p2 = some (b, p3)) : parsePairsAt ws (k +
    1) p0 = some (xs ++ [(a, b)], p3) := by
  induction k generalizing p0 xs with
  | zero =>
    obtain ⟨rfl, rfl⟩ := bvp_pairs0_el hxs
    simp only [parsePairsAt, Option.bind_eq_bind, ha, hb, Option.bind_some, List.nil_append]
  | succ k ih =>
    obtain ⟨u, v, q1, q2, rest, hu, hv, hr, rfl⟩ := bvp_pairsS_el hxs
    change (do
      let (a', pos1) ← parsePolyAt ws p0; let (b', pos2) ← parsePolyAt ws pos1
      let (rest', posEnd) ← parsePairsAt ws (k + 1) pos2
      some ((a', b') :: rest', posEnd)) = _
    simp only [Option.bind_eq_bind, hu, hv, ih hr, Option.bind_some, List.cons_append]
public theorem bvp_parsePolysAt_snoc {ws : List (BitVec 64)} {k p0 p1 p2 : Nat} {xs : List (List
    BvTerm)} {a : List BvTerm} (hxs : parsePolysAt ws k p0 = some (xs, p1)) (ha : parsePolyAt ws p1
    = some (a, p2)) : parsePolysAt ws (k + 1) p0 = some (xs ++ [a], p2) := by
  induction k generalizing p0 xs with
  | zero =>
    simp only [parsePolysAt, Option.some.injEq, Prod.mk.injEq] at hxs
    rcases hxs with ⟨rfl, rfl⟩
    simp only [parsePolysAt, Option.bind_eq_bind, ha, Option.bind_some, List.nil_append]
  | succ k ih =>
    simp only [parsePolysAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hxs
    rcases hxs with ⟨⟨u, q1⟩, hu, ⟨rest, qe⟩, hr, rfl, rfl⟩
    rw [parsePolysAt]
    simp only [Option.bind_eq_bind, hu, ih hr, Option.bind_some, List.cons_append]
public theorem bvp_parsePairsAt_split {ws : List (BitVec 64)} :
    ∀ (a b pos : Nat) {xs : List (List BvTerm × List BvTerm)} {endW : Nat},
      parsePairsAt ws (a + b) pos = some (xs, endW) →
      ∃ pos1 ys zs, parsePairsAt ws a pos = some (ys, pos1) ∧
        parsePairsAt ws b pos1 = some (zs, endW) ∧ xs = ys ++ zs
  | 0, b, pos, xs, _, h => by rw [Nat.zero_add] at h; exact ⟨pos, [], xs, rfl, h, rfl⟩
  | a + 1, b, pos, _, _, h => by
    rw [Nat.succ_add] at h
    obtain ⟨p, q, p1, p2, rest, hp, hq, hr, rfl⟩ := bvp_pairsS_el h
    obtain ⟨pos1, ys, zs, ha, hb, hEq⟩ := bvp_parsePairsAt_split a b p2 hr
    refine ⟨pos1, (p, q) :: ys, zs, ?_, hb, by rw [hEq]; rfl⟩
    simp only [parsePairsAt, Option.bind_eq_bind, hp, hq, ha, Option.bind_some]
public theorem bvp_parsePolysAt_zero_elim {ws : List (BitVec 64)} {pos endW : Nat} {polys : List
    (List BvTerm)} (h : parsePolysAt ws 0 pos = some (polys, endW)) : polys = [] ∧ endW = pos := by
  simp only [parsePolysAt, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
public theorem bvp_parsePolysAt_succ_elim {ws : List (BitVec 64)} {k pos endW : Nat} {polys : List
    (List BvTerm)} (h : parsePolysAt ws (k + 1) pos = some (polys, endW)) : ∃ p pos1 rest,
    parsePolyAt ws pos = some (p, pos1) ∧ parsePolysAt ws k pos1 = some (rest, endW) ∧ polys = p ::
    rest := by
  simp only [parsePolysAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  rcases h with ⟨⟨p, pos1⟩, hp, ⟨rest, pe⟩, hr, rfl, rfl⟩
  exact ⟨p, pos1, rest, hp, hr, rfl⟩
public theorem bvp_parseProbWords_of_parts {ws : List (BitVec 64)} {w mode pos1 pos2 : Nat} {lhs rhs
    : List (List BvTerm × List BvTerm)} {hyps : List (List BvTerm)} (h6 : 6 ≤ ws.length) (hmag :
    ws.getD 0 0#64 = bvPolyMagic) (hwEq : (ws.getD 1 0#64).toNat = w) (hw : ValidWidth w) (hmEq :
    (ws.getD 2 0#64).toNat = mode) (hmLe : mode ≤ 1) (hm1 : mode = 1 → (ws.getD 3 0#64).toNat = 0 ∧
    (ws.getD 4 0#64).toNat = 0) (hl : parsePairsAt ws (ws.getD 3 0#64).toNat 6 = some (lhs, pos1))
    (hr : parsePairsAt ws (ws.getD 4 0#64).toNat pos1 = some (rhs, pos2)) (hh : parsePolysAt ws
    (ws.getD 5 0#64).toNat pos2 = some (hyps, ws.length)) : parseProbWords ws = some ⟨w, mode, lhs,
    rhs, hyps⟩ := by
  unfold parseProbWords
  have h6' : ¬ ws.length < 6 := Nat.not_lt.mpr h6
  have hmag' : (ws.getD 0 0#64 != bvPolyMagic) = false := by rw [hmag]; rfl
  have hw' : (!(w == 8 || w == 16 || w == 32 || w == 64)) = false := by
    rcases hw with rfl | rfl | rfl | rfl <;> rfl
  have hmGt : ¬ mode > 1 := Nat.not_lt.mpr hmLe
  have hm1' : (mode == 1 && ((ws.getD 3 0#64).toNat != 0 ||
      (ws.getD 4 0#64).toNat != 0)) = false := by
    by_cases h : mode = 1
    · obtain ⟨h3, h4⟩ := hm1 h; rw [h, h3, h4]; rfl
    · rw [beq_false_of_ne h]; rfl
  simp only [h6', hmag', hwEq, hw', hmEq, hmGt, hm1', Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind, hl, hr, hh, Option.bind_some, beq_self_eq_true]

/-! ## 4. SOA Scratch Helpers & `cpc_bv_check_{poly_match,diff_eq,sop}_wp` -/

private theorem eq_of_sub0 {w : Nat} {a b : BitVec w} (h : a - b = 0#w) : a = b := by
  have h1 := congrArg (· + b) h; rwa [BitVec.sub_add_cancel, BitVec.zero_add] at h1
private theorem ts_app_l (ws1 ws2 : List (BitVec 64)) (cap n : Nat) (h1 : ws1.length = 3 * cap) (hn
    : n ≤ cap) : termsSlice (ws1 ++ ws2) cap 0 n = termsSlice ws1 cap 0 n := by
  unfold termsSlice; apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk; unfold termAt
  have hkc : k < cap := Nat.lt_of_lt_of_le hk hn
  have h2 : 2 * cap + k < ws1.length := by
    rw [h1, show 3 * cap = 2 * cap + cap from Nat.succ_mul 2 cap]
    exact Nat.add_lt_add_left hkc (2 * cap)
  have h1k : cap + k < ws1.length :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_mul_of_pos_left cap (d_true rfl : 0 < 2)) k) h2
  have h0k : k < ws1.length := Nat.lt_of_le_of_lt (Nat.le_add_left k cap) h1k
  simp only [Nat.zero_add, List.getD_eq_getElem?_getD,
    List.getElem?_append_left h0k, List.getElem?_append_left h1k, List.getElem?_append_left h2]
private theorem bv_merge_soa {p : BitVec 64} {cap : Nat} {soa1 soa2 : List (BitVec 64)} {R : Mem 64
    → Prop} {m : Mem 64} (h1 : soa1.length = 3 * cap) (hm : (array (t := i64) p soa1 ⋆ array (t :=
    i64) (p + BitVec.ofNat 64 (24 * cap)) soa2 ⋆ R) m) : (array (t := i64) p (soa1 ++ soa2) ⋆ R) m
    := by
  have happ := array_append (t := i64) p soa1 soa2
  rw [show i64.bytes * soa1.length = 24 * cap from h1 ▸ (Nat.mul_assoc 8 3 cap).symm] at happ
  rw [happ]; fperm hm
private def SPairM (scr : BitVec 64) (cap : Nat) (t0 t1 t2 t3 : BitVec 64) (s1 s2 : List (BitVec
  64)) (Rem R : Mem 64 → Prop) : Mem 64 → Prop := region scr 768 ⋆ array (t := i64) (scr + 768#64)
  [t0, t1, t2, t3] ⋆ region (scr + 800#64) 224 ⋆ array (t := i64) (scr + 1024#64) s1 ⋆ array (t :=
  i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * cap)) s2 ⋆ Rem ⋆ R
private def SAllM (scr : BitVec 64) (t0 t1 t2 t3 : BitVec 64) (sAll : List (BitVec 64)) (Rem R : Mem
  64 → Prop) : Mem 64 → Prop := region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0, t1, t2, t3] ⋆
  region (scr + 800#64) 224 ⋆ array (t := i64) (scr + 1024#64) sAll ⋆ Rem ⋆ R
private def SUnPair (scr : BitVec 64) (cap : Nat) (Rem R Inv : Mem 64 → Prop) : Prop := ∀ (a b c0 d0
  : BitVec 64) (s1 s2 : List (BitVec 64)) (mx : Mem 64), s1.length = 3 * cap → s2.length = 3 * cap →
  SPairM scr cap a b c0 d0 s1 s2 Rem R mx → Inv mx
private def SUnAll (scr : BitVec 64) (cap : Nat) (Rem R Inv : Mem 64 → Prop) : Prop := ∀ (a b c0 d0
  : BitVec 64) (sAll : List (BitVec 64)) (mx : Mem 64), sAll.length = 6 * cap → SAllM scr a b c0 d0
  sAll Rem R mx → Inv mx
private theorem bv_carve_soa {scr : BitVec 64} {rS swLen cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hsF : scr.toNat + rS < 2 ^ 64) (hswR : swLen ≤ rS) (hge : 1088 ≤ swLen) (_hsw32 : swLen ≤
    0x40000000) (hcap : cap = (swLen - 1024) / 64) (hm : (region scr rS ⋆ R) m) : scr.toNat + 1024 +
    24 * cap < 2 ^ 64 ∧ (scr + 1024#64).toNat + 24 * cap < 2 ^ 64 ∧ ∃ (t0 t1 t2 t3 : BitVec 64)
    (soa1 soa2 : List (BitVec 64)) (Rem : Mem 64 → Prop), soa1.length = 3 * cap ∧ soa2.length = 3 *
    cap ∧ SPairM scr cap t0 t1 t2 t3 soa1 soa2 Rem R m ∧ SUnPair scr cap Rem R (region scr rS ⋆ R) ∧
    SUnAll scr cap Rem R (region scr rS ⋆ R) := by
  have h1024 : 1024 ≤ swLen := Nat.le_trans (d_true rfl) hge
  have h768 : 768 ≤ swLen := Nat.le_trans (d_true rfl) hge
  have h48 : 48 * cap ≤ swLen - 1024 := Nat.le_trans
    (Nat.mul_le_mul_right cap (d_true rfl : 48 ≤ 64)) (hcap ▸ Nat.mul_div_le (swLen - 1024) 64)
  have h24 : 24 * cap ≤ swLen - 1024 :=
    Nat.le_trans (Nat.mul_le_mul_right cap (d_true rfl : 24 ≤ 48)) h48
  have h24_24 : 24 * cap + 24 * cap = 48 * cap := (Nat.add_mul 24 24 cap).symm
  have h8_3 : 8 * (3 * cap) = 24 * cap := (Nat.mul_assoc 8 3 cap).symm
  have h8_6 : 8 * (6 * cap) = 48 * cap := (Nat.mul_assoc 8 6 cap).symm
  have h24Rem : 24 * cap ≤ swLen - 1024 - 24 * cap := Nat.le_sub_of_add_le (h24_24 ▸ h48)
  have hswF : scr.toNat + swLen < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add_left hswR _) hsF
  have hfit1 : scr.toNat + 1024 + 24 * cap < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (Nat.add_sub_of_le h1024 ▸ Nat.add_le_add_left h24 _)
      _) hswF
  have hfit2 : (scr + 1024#64).toNat + 24 * cap < 2 ^ 64 := by
    rw [bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit1)]; exact hfit1
  have hrSLe : rS ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hsF)
  have hswLe64 : swLen ≤ 2 ^ 64 := Nat.le_trans hswR hrSLe
  have hsw768Le : swLen - 768 ≤ 2 ^ 64 := Nat.le_trans (Nat.sub_le _ _) hswLe64
  have hsw1024Le : swLen - 1024 ≤ 2 ^ 64 := Nat.le_trans (Nat.sub_le _ _) hswLe64
  have hsp0 := region_split_eq (a := scr) (n1 := swLen) (n2 := rS - swLen) (n := rS)
    (Nat.add_sub_of_le hswR) hrSLe
  let TailReg : Mem 64 → Prop := region (scr + BitVec.ofNat 64 swLen) (rS - swLen)
  have hm0 : (region scr swLen ⋆ (TailReg ⋆ R)) m := by
    rw [hsp0] at hm; dsimp only [TailReg]; fperm hm
  have hsp1 := region_split_eq (a := scr) (n1 := 768) (n2 := swLen - 768) (n := swLen)
    (Nat.add_sub_of_le h768) hswLe64
  have hm1 : (region (scr + 768#64) (swLen - 768) ⋆ (region scr 768 ⋆ TailReg ⋆ R)) m := by
    rw [hsp1] at hm0; change (region scr 768 ⋆ region (scr + 768#64) _ ⋆ _) m at hm0
    fperm hm0
  have h32Le : 8 * 4 ≤ swLen - 768 :=
    Nat.le_sub_of_add_le (Nat.le_trans (d_true rfl : 8 * 4 + 768 ≤ 1088) hge)
  obtain ⟨tmpWs, htmpL, hm2⟩ := region_carve_array64_frame (cnt := 4) h32Le hsw768Le hm1
  rcases tmpWs with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | _⟩⟩⟩⟩ <;> try (simp at htmpL)
  rw [bvp_arr64_eq, show scr + 768#64 + BitVec.ofNat 64 (8 * 4) = scr + 800#64 by
    change scr + BitVec.ofNat 64 768 + BitVec.ofNat 64 32 = scr + BitVec.ofNat 64 800
    exact ptr_add_ofNat_assoc scr 768 32] at hm2
  have h224Sum : 224 + (swLen - 1024) = swLen - 768 - 8 * 4 := by
    rw [Nat.sub_sub]; change 224 + (swLen - (800 + 224)) = swLen - 800
    rw [← Nat.sub_sub, Nat.add_sub_of_le (Nat.le_sub_of_add_le h1024)]
  have hsp2 := region_split_eq (a := scr + 800#64) (n1 := 224) (n2 := swLen - 1024)
    (n := swLen - 768 - 8 * 4) h224Sum (Nat.le_trans (Nat.sub_le _ _) hsw768Le)
  rw [show scr + 800#64 + BitVec.ofNat 64 224 = scr + 1024#64 by
    change scr + BitVec.ofNat 64 800 + BitVec.ofNat 64 224 = scr + BitVec.ofNat 64 1024
    exact ptr_add_ofNat_assoc scr 800 224] at hsp2
  have hm3 : (region (scr + 1024#64) (swLen - 1024) ⋆ (region scr 768 ⋆ array (t := i64) (scr +
    768#64) [t0, t1, t2, t3] ⋆
        region (scr + 800#64) 224 ⋆ TailReg ⋆ R)) m := by rw [hsp2] at hm2; fperm hm2
  obtain ⟨soa1, hsoa1L, hm4⟩ :=
    region_carve_array64_frame (cnt := 3 * cap) (h8_3.symm ▸ h24) hsw1024Le hm3
  rw [bvp_arr64_eq, h8_3] at hm4
  have hm4' : (region (scr + 1024#64 + BitVec.ofNat 64 (24 * cap)) (swLen - 1024 - 24 * cap) ⋆
    (array (t := i64) (scr + 1024#64) soa1 ⋆ region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0,
    t1, t2, t3] ⋆ region (scr + 800#64) 224 ⋆
        TailReg ⋆ R)) m := by fperm hm4
  obtain ⟨soa2, hsoa2L, hm5⟩ := region_carve_array64_frame (cnt := 3 * cap)
    (h8_3.symm ▸ h24Rem) (Nat.le_trans (Nat.sub_le _ _) hsw1024Le) hm4'
  rw [bvp_arr64_eq, h8_3, ptr_add_ofNat_assoc, h24_24, Nat.sub_sub, h24_24] at hm5
  let Rem : Mem 64 → Prop :=
    region (scr + 1024#64 + BitVec.ofNat 64 (48 * cap)) (swLen - 1024 - 48 * cap) ⋆ TailReg
  have hmergeAll : SUnAll scr cap Rem R (region scr rS ⋆ R) := by
    intro t0' t1' t2' t3' soaAll m' hallL hm'
    have hE : ((((region scr 768 ⋆ region (scr + 768#64) 32) ⋆ region (scr + 800#64) 224) ⋆
        (region (scr + 1024#64) (48 * cap) ⋆
         region (scr + 1024#64 + BitVec.ofNat 64 (48 * cap)) (swLen - 1024 - 48 * cap))) ⋆
        TailReg ⋆ R) m' := by
      have m1 : ∀ m'', array (t := i64) (scr + 768#64) [t0', t1', t2', t3'] m'' →
          region (scr + 768#64) 32 m'' := fun _ h => by
        rw [← bvp_arr64_eq] at h
        exact array64_to_region_len (n := 4) rfl (d_true rfl) h
      have m2 : ∀ m'', array (t := i64) (scr + 1024#64) soaAll m'' →
          region (scr + 1024#64) (48 * cap) m'' := fun _ h => by
        rw [← bvp_arr64_eq] at h
        have hr := array64_to_region_len hallL (h8_6.symm ▸ Nat.le_trans h48 hsw1024Le) h
        rwa [h8_6] at hr
      sep_frame [SAllM] hm' using [m1, m2]
    dsimp only [TailReg] at hE
    rw [region_merge_of_sum rfl (show 768 + 32 = 800 from rfl) (d_true rfl),
      region_merge_of_sum rfl (show 800 + 224 = 1024 from rfl) (d_true rfl),
      region_merge_of_sum rfl (Nat.add_sub_of_le h48) hsw1024Le,
      region_merge_of_sum rfl (Nat.add_sub_of_le h1024) hswLe64,
      region_merge_of_sum rfl (Nat.add_sub_of_le hswR) hrSLe] at hE
    exact hE
  refine ⟨hfit1, hfit2, t0, t1, t2, t3, soa1, soa2, Rem, hsoa1L, hsoa2L,
    by unfold SPairM; dsimp only [Rem]; fperm hm5, ?_, hmergeAll⟩
  intro t0' t1' t2' t3' soa1' soa2' m' hs1' hs2' hm'
  refine hmergeAll t0' t1' t2' t3' (soa1' ++ soa2') m'
    (by rw [List.length_append, hs1', hs2', ← Nat.add_mul]) ?_
  have h1 := bv_merge_soa hs1' (m := m') (R := region scr 768 ⋆ array (t := i64) (scr + 768#64)
    [t0', t1', t2', t3'] ⋆ region (scr + 800#64) 224 ⋆ Rem ⋆ R)
    (by unfold SPairM at hm'; fperm hm')
  unfold SAllM; fperm h1
private theorem and_ff32 (x : BitVec 64) : (x &&& (255 : Val i64)).toNat < 2 ^ 32 := by
  rw [BitVec.toNat_and, show (255 : Val i64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.lt_trans (Nat.mod_lt _ (d_true rfl)) (d_true rfl)
private theorem arr64_sp2 (p : BitVec 64) (ws : List (BitVec 64)) (a b c : Nat) (hab : a ≤ b) (hbc :
    b ≤ c) (hc : c ≤ ws.length) (_hfit : 8 * ws.length < 2 ^ 64) : array (t := i64) p ws = (array (t
    := i64) (p + BitVec.ofNat 64 (8 * a)) ((ws.drop a).take (b - a)) ⋆ array (t := i64) (p +
    BitVec.ofNat 64 (8 * b)) ((ws.drop b).take (c - b)) ⋆ (array (t := i64) p (ws.take a) ⋆ array (t
    := i64) (p + BitVec.ofNat 64 (8 * c)) (ws.drop c))) := by
  have hsplit : ws = ws.take a ++ (((ws.drop a).take (b - a) ++
      (ws.drop b).take (c - b)) ++ ws.drop c) := by
    conv => lhs; rw [← List.take_append_drop a ws]
    congr 1; conv => lhs; rw [← List.take_append_drop (b - a) (ws.drop a)]
    rw [List.drop_drop, Nat.add_sub_of_le hab]
    conv => lhs; rhs; rw [← List.take_append_drop (c - b) (ws.drop b)]
    rw [List.drop_drop, Nat.add_sub_of_le hbc, List.append_assoc]
  have hl1 : (ws.take a).length = a :=
    List.length_take_of_le (Nat.le_trans (Nat.le_trans hab hbc) hc)
  have hl2 : ((ws.drop a).take (b - a)).length = b - a := sub_take_len ws (Nat.le_trans hbc hc)
  have hl3 : ((ws.drop b).take (c - b)).length = c - b := sub_take_len ws hc
  conv => lhs; rw [hsplit]
  rw [array_append, array_append, array_append, List.length_append, hl1, hl2, hl3]
  have hadd : ∀ x y z, x + y = z → p + BitVec.ofNat 64 (8 * x) +
      BitVec.ofNat 64 ((Ty.bytes i64) * y) = p + BitVec.ofNat 64 (8 * z) := fun x y z hxyz => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (p + BitVec.ofNat 64 ·)
      (by change 8 * x + 8 * y = 8 * z; rw [← Nat.mul_add, hxyz])
  have habc : a + (b - a + (c - b)) = c := by
    rw [← Nat.add_assoc, Nat.add_sub_of_le hab, Nat.add_sub_of_le hbc]
  rw [show (Ty.bytes i64) * a = 8 * a from rfl, hadd a (b - a) b (Nat.add_sub_of_le hab),
    hadd a (b - a + (c - b)) c habc]
  funext m; exact propext ⟨fun hm => by fperm hm, fun hm => by fperm hm⟩
private theorem evSop_app {w : Nat} (env : Nat → BitVec w) (xs ys : List (List BvTerm × List
    BvTerm)) : evalSop env (xs ++ ys) = evalSop env xs + evalSop env ys := by induction xs with
  | nil => simp only [List.nil_append, evalSop, BitVec.zero_add]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩; simp only [List.cons_append, evalSop, ih, BitVec.add_assoc]
private def WMem (iPtr cPtr wPtr wLen : BitVec 64) (in0 cert : List UInt8) (p : Prob) (c : Cert) (ws
  : CpcWork) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  bytes iPtr in0 ⋆ bytes cPtr cert ⋆ CpcWork.At wPtr wl (wLen.toNat - wl.scratchOff) ws ⋆ F
private def CpcRws (wPtr : BitVec 64) (wl : WorkLayout) (ws : CpcWork) : Mem 64 → Prop := array (t
  := i32) (wPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ array (t := i32) (wPtr + BitVec.ofNat 64
  wl.scopeOff) ws.scope ⋆ array (t := i32) (wPtr + BitVec.ofNat 64 wl.markOff) ws.mark
private theorem soa_ctx {wfMode : WfMode} {iPtr iL cPtr cL wPtr wLen : BitVec 64} {in0 cert : List
    UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {aS : Array SmtSort} {aSy : Array (SymKind ×
    FunSig)} {aN : Array ValidNodeInfo} {ws : CpcWork} (hctx : RawDagCtx wfMode iPtr cPtr in0 cert p
    rom c aS aSy aN) (hwFit : wPtr.toNat + wLen.toNat < 2 ^ 64) (hwL : (computeWorkLayout
    p.header.nNodes.toNat c.header).totalBytes ≤ wLen.toNat) (hstEq : ws.state = mkExpectedCpcState
    iPtr iL cPtr cL wPtr wLen p c ws.state.cur_depth) :
    let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
    RawDagFramed true iPtr in0 cPtr cert ∧ cPtr.toNat + cert.length < 2 ^ 64 ∧
    rawNodeBound true in0 cert = d.nNodes ∧ wl.scratchOff ≤ wLen.toNat ∧
    (wPtr + BitVec.ofNat 64 wl.scratchOff).toNat + (wLen.toNat - wl.scratchOff) < 2 ^ 64 ∧
    ws.state.in0_ptr = iPtr ∧ ws.state.cert_ptr = cPtr ∧ ws.state.work_len = wLen ∧
    ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff := by
  dsimp only
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _⟩
  have hdag : RawDagFramed true iPtr in0 cPtr cert := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨_, hcF, _, _, htotNBnd⟩; rw [← hpHdr, ← hcHdr] at htotNBnd
  have hwp := workLayout_props p.header.nNodes.toNat c.header (Nat.lt_trans htotNBnd (d_true rfl))
  have hsLe : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ wLen.toNat :=
    Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwL
  have hsLt : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hsLe wLen.isLt
  have haddLt : wPtr.toNat + (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff <
      2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add_left hsLe _) hwFit
  exact ⟨hdag, hcF,
    by unfold rawNodeBound; dsimp only [DagView.nNodes]; simp only [↓reduceIte, ← hpHdr, ← hcHdr,
        hnP, hnC],
    hsLe,
    by rw [bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt hsLt]; exact haddLt),
        bv64_ofNat_toNat_of_lt hsLt, Nat.add_assoc, Nat.add_sub_of_le hsLe]; exact hwFit,
    by rw [hstEq]; rfl, by rw [hstEq]; rfl, by rw [hstEq]; rfl, by rw [hstEq]; rfl⟩
private def mkPre (wp0 : Val i64) (tail : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64]
  := .let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 40, ())) fun p1 => .load i64 (Arg.var p1.fst) fun
  ld0 => .let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 72, ())) fun p2 => .load i64 (Arg.var p2.fst)
  fun ld1 => .let_ (Op.mk (.sub i64) (Arg.var ld0, Arg.var ld1, ())) fun p3 => .let_ (Op.mk (.lshr
  i64) (Arg.var p3.fst, Arg.imm 3, ())) fun p4 => .let_ (Op.mk (.shl i64) (Arg.var p4.fst, Arg.imm
  3, ())) fun p5 => .group (sig := [[i64]]) (fun _ => Blocks.cons (fun q => .let_ (Op.mk (.cmp .ult
  i64 .bool (by decide)) (Arg.var q.fst, Arg.imm 1088, ())) fun c1 => .jnz (Arg.var c1.fst) (.ret
  (Arg.imm 0, ())) (tail q)) Blocks.nil) (fun Jsw => .let_ (Op.mk (.cmp .ugt i64 .bool (by decide))
  (Arg.var p5.fst, Arg.imm 1073741824, ())) fun c0 => .jnz (Arg.var c0.fst) (.jump Jsw.fst (Arg.imm
  1073741824, ())) (.jump Jsw.fst (Arg.var p5.fst, ())))
private theorem spairm_iff_rloop {scr wPtr iPtr cPtr : BitVec 64} {wl : WorkLayout}
    {cB t0' t1' t2' al' : BitVec 64} {sC soa2 : List (BitVec 64)} {Rem F : Mem 64 → Prop}
    {in0 cert : List UInt8} {ws : CpcWork} {m : Mem 64} :
    (bytes cPtr cert ⋆ array (t := i64) (scr + 1024#64) sC ⋆
      (array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * cB.toNat)) soa2 ⋆
       region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0', t1', t2', al'] ⋆
       region (scr + 800#64) 224 ⋆ Rem ⋆ bytes wPtr ws.state.toBytes ⋆
       CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆ F)) m ↔
    SPairM scr cB.toNat t0' t1' t2' al' sC soa2 Rem
      (bytes wPtr ws.state.toBytes ⋆ CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆
        bytes cPtr cert ⋆ F) m :=
  ⟨fun hm => by unfold SPairM; fperm hm, fun hm => by unfold SPairM at hm; fperm hm⟩
private theorem bvp_wmem_iff {iPtr cPtr wPtr wLen : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {c : Cert} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64} :
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    WMem iPtr cPtr wPtr wLen in0 cert p c ws F m ↔
    (bytes wPtr ws.state.toBytes ⋆ (region (wPtr + BitVec.ofNat 64 wl.scratchOff)
      (wLen.toNat - wl.scratchOff) ⋆ CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆
      bytes cPtr cert ⋆ F)) m := by
  dsimp only; unfold WMem; rw [cpcWork_at_eq]
  exact ⟨fun hm => by fperm [CpcRws] hm, fun hm => by unfold CpcRws at hm; fperm hm⟩
private theorem bvp_pos_eq {cP : BitVec 64} {cert : List UInt8} {bpOff lo hi : Nat}
    {bpWs : List (BitVec 64)} {posBv : BitVec 64} (hcF : cP.toNat + cert.length < 2 ^ 64)
    (hbnd : bpOff + 8 * bpWs.length ≤ cert.length)
    (hbo : bytesOf (t := i64) bpWs = (cert.drop bpOff).take (8 * bpWs.length))
    (hpos : posBv.toNat = lo) (hlo : lo < bpWs.length) (hhiLe : hi ≤ bpWs.length)
    (hhi : hi = lo + 1 + 3 * (bpWs.getD lo 0#64).toNat) :
    (posBv + (1 : Val i64) + (3 : Val i64) *
      auxRd64 cert (bpOff + (posBv <<< (OfNat.ofNat 3 : Nat)).toNat)).toNat = hi := by
  have hhi64 : hi < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left hi (d_true rfl : 0 < 8)) (mul8_lt64 hcF hbnd hhiLe)
  have hn : auxRd64 cert (bpOff + (posBv <<< (OfNat.ofNat 3 : Nat)).toNat) = bpWs.getD lo 0#64 := by
    rw [bvp_shl3_nat (hpos ▸ mul8_lt64 hcF hbnd (Nat.le_of_lt hlo)), hpos]
    exact bvp_rd64_cert_bo hbo hlo
  rw [bvp_pos_step (by rw [hpos, hn, ← hhi]; exact hhi64), hpos, hn, ← hhi]
private theorem bvp_spair_to_acc {iPtr cPtr wPtr scr : BitVec 64} {wl : WorkLayout}
    {cB : BitVec 64} {t0 t1 t2 t3 : BitVec 64} {soa1 soa2 : List (BitVec 64)}
    {Rem F : Mem 64 → Prop} {in0 cert : List UInt8} {ws : CpcWork} {m : Mem 64}
    (hm : SPairM scr cB.toNat t0 t1 t2 t3 soa1 soa2 Rem
      (bytes wPtr ws.state.toBytes ⋆ CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆
        bytes cPtr cert ⋆ F) m) :
    (bytes iPtr in0 ⋆ bytes cPtr cert ⋆ bytes wPtr ws.state.toBytes ⋆ region scr 768 ⋆
      array (t := i64) (scr + 768#64) [t0, t1, t2, t3] ⋆ region (scr + 800#64) 224 ⋆
      array (t := i64) (scr + 1024#64) soa1 ⋆
      (array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * cB.toNat)) soa2 ⋆
       Rem ⋆ CpcRws wPtr wl ws ⋆ F)) m := by
  unfold SPairM at hm; fperm hm
private theorem wp_soa_pre {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {wfMode : WfMode}
    {iPtr iL cPtr cL wPtr wLen : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c
    : Cert} {aS : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aN : Array ValidNodeInfo} {ws :
    CpcWork} {F : Mem 64 → Prop} {tail : Tup Val [i64] → Expr Val Cont [i64]} (hctx : RawDagCtx
    wfMode iPtr cPtr in0 cert p rom c aS aSy aN) (hwFit : wPtr.toNat + wLen.toNat < 2 ^ 64) (hwL :
    (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ wLen.toNat) (hstEq : ws.state =
    mkExpectedCpcState iPtr iL cPtr cL wPtr wLen p c ws.state.cur_depth) (hm : WMem iPtr cPtr wPtr
    wLen in0 cert p c ws F m) (hr0M : Q (0#64, ()) m) (hTail : ∀ (swB : BitVec 64), swB.toNat ≤
    wLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff → swB.toNat ≤
    0x40000000 → 1088 ≤ swB.toNat → wp Γ Q X (tail (swB, ())) m) : wp Γ Q X (mkPre wPtr tail) m :=
    by
  let wl := computeWorkLayout p.header.nNodes.toNat c.header; let rS := wLen.toNat - wl.scratchOff
  obtain ⟨_, _, _, hsLe, _, _, _, hsWL, hsSO⟩ := soa_ctx hctx hwFit hwL hstEq
  have hmSt : (bytes wPtr ws.state.toBytes ⋆ (region (wPtr + BitVec.ofNat 64 wl.scratchOff) rS ⋆
      CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆ bytes cPtr cert ⋆ F)) m := bvp_wmem_iff.mp hm
  unfold mkPre; fsteps_straight
  refine wp_load_state_u64 40 hmSt (congrArg (_ + ·) rfl) (d_true rfl) ws.state.slice_work_len ?_
  rw [hsWL]; fsteps_straight
  refine wp_load_state_u64 72 hmSt (congrArg (_ + ·) rfl) (d_true rfl) ws.state.slice_scratch_off ?_
  rw [hsSO]; fsteps_straight
  have hrawSw : (((wLen - BitVec.ofNat 64 wl.scratchOff) >>> (OfNat.ofNat 3 : Nat)) <<< (OfNat.ofNat
    3 : Nat)).toNat = (rS / 8) * 8 := bvp_rawSw_nat hsLe
  refine wp_join_state (fun sw : BitVec 64 => (sw, ())) (fun sw m' => m' = m ∧ sw.toNat ≤ rS ∧
    sw.toNat ≤ 0x40000000) (fun _ swB m' ⟨hm', hswR, hsw32⟩ => ?_)
    (fun Jsw hJsw => by
      fguard_split hgt, hle =>
        rw [hrawSw] at hgt
        exact hJsw 0x40000000#64 m
          ⟨rfl, Nat.le_trans (Nat.le_of_lt hgt) (Nat.div_mul_le_self rS 8), Nat.le_refl _⟩
      fsteps_straight; rw [hrawSw] at hle
      exact hJsw _ m ⟨rfl, hrawSw ▸ Nat.div_mul_le_self rS 8, hrawSw ▸ hle⟩)
  subst m'; (try dsimp only [Blocks.get])
  fguard_ok hr0M => hswGe
  exact hTail swB hswR hsw32 hswGe
private def mkAcc1 (wp0 swB nvVar vmPtr : Val i64) (t1 : Val i32) (tail : Tup Val [i64] → Tup Val
  [i64] → Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] := .let_ (Op.mk (.add i64)
  (Arg.var wp0, Arg.imm 72, ())) fun p0 => .load i64 (Arg.var p0.fst) fun ld => .let_ (Op.mk (.add
  i64) (Arg.var wp0, Arg.var ld, ())) fun pScr => .let_ (Op.mk (.sub i64) (Arg.var swB, Arg.imm
  1024, ())) fun p1 => .let_ (Op.mk (.lshr i64) (Arg.var p1.fst, Arg.imm 6, ())) fun pCap => .let_
  (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var pCap.fst, Arg.imm 0, ())) fun p3 => .jnz (Arg.var
  p3.fst) (.ret (Arg.imm 0, ())) (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var pCap.fst,
  Arg.imm 1073741824, ())) fun p4 => .jnz (Arg.var p4.fst) (.ret (Arg.imm 0, ())) (.let_ (Op.mk
  (.add i64) (Arg.var pScr.fst, Arg.imm 768, ())) fun p5 => .let_ (Op.mk (.sext 32 64) (Arg.imm 3,
  ())) fun p6 => .let_ (Op.mk (.mul i64) (Arg.var p6.fst, Arg.imm 8, ())) fun p7 => .let_ (Op.mk
  (.add i64) (Arg.var p5.fst, Arg.var p7.fst, ())) fun p8 => .store (t := i64) (Arg.imm 0) (Arg.var
  p8.fst) (.let_ (Op.mk (.shl i64) (Arg.var pCap.fst, Arg.imm 32, ())) fun p9 => .let_ (Op.mk (.or
  i64) (Arg.var nvVar, Arg.var p9.fst, ())) fun p10 => .call (as := [i64, i32, i64, i64, i64, i64])
  (bs := [i64]) "cpc_bv_accum_expr" (Arg.var wp0, Arg.var t1, Arg.imm 1, Arg.var vmPtr, Arg.var
  p10.fst, Arg.var pScr.fst, ()) fun p11 => .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var
  p11.fst, Arg.imm 18446744073709551615, ())) fun p12 => .jnz (Arg.var p12.fst) (.ret (Arg.imm 0,
  ())) (tail pScr pCap p11))))
private theorem wp_soa_acc1 {Γ : Env} {Q : Post [i64]} {X : XPost} {mA : Mem 64} (hAcc : Γ.Has
    "cpc_bv_accum_expr" cpcBvAccumExprSpec) {wfMode : WfMode} {iPtr iL cPtr cL wPtr wLen swB vmPtr
    nvAndW : BitVec 64} {t1 : BitVec 32} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c :
    Cert} {aS : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aN : Array ValidNodeInfo} {ws :
    CpcWork} {vmO : Nat} {F : Mem 64 → Prop} {tail : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
    Expr Val Cont [i64]} (hctx : RawDagCtx wfMode iPtr cPtr in0 cert p rom c aS aSy aN) (hwFit :
    wPtr.toNat + wLen.toNat < 2 ^ 64) (hwL : (computeWorkLayout p.header.nNodes.toNat
    c.header).totalBytes ≤ wLen.toNat) (hstEq : ws.state = mkExpectedCpcState iPtr iL cPtr cL wPtr
    wLen p c ws.state.cur_depth) (hw : ValidWidth ((nvAndW >>> 8) &&& 0xFF#64).toNat) (hvmP : vmPtr
    = cPtr + BitVec.ofNat 64 vmO) (hvmO : RawBvpVmapOk ⟨p, c⟩ cert vmO (nvAndW &&& 0xFF#64).toNat
    ((nvAndW >>> 8) &&& 0xFF#64).toNat) (ht1Lt : t1.toNat < (⟨p, c⟩ : DagView).nNodes) (ht1Sort :
    (⟨p, c⟩ : DagView).nodeSortExt t1.toNat = .bv ((nvAndW >>> 8) &&& 0xFF#64).toNat) (hswR :
    swB.toNat ≤ wLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) (hsw32 :
    swB.toNat ≤ 0x40000000) (hswGe : 1088 ≤ swB.toNat) (hmA : WMem iPtr cPtr wPtr wLen in0 cert p c
    ws F mA) (hr0 : ∀ m', WMem iPtr cPtr wPtr wLen in0 cert p c ws F m' → Q (0#64, ()) m') (hTail :
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    let scr := wPtr + BitVec.ofNat 64 wl.scratchOff
    let cB := (swB - (1024 : Val i64)) >>> (OfNat.ofNat 6 : Nat)
    let Rrest := bytes wPtr ws.state.toBytes ⋆ CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆ bytes cPtr cert
      ⋆ F
    let Inv := WMem iPtr cPtr wPtr wLen in0 cert p c ws F
    0 < cB.toNat → cB.toNat < 2 ^ 30 → scr.toNat + 1024 + 24 * cB.toNat < 2 ^ 64 →
    (scr + 1024#64).toNat + 24 * cB.toNat < 2 ^ 64 → ∀ (r1 t0' t1' t2' al' : BitVec 64)
    (soa1' soa2 : List (BitVec 64)) (Rem : Mem 64 → Prop) (m1 : Mem 64), r1 = al' →
    r1.toNat ≤ cB.toNat → soa1'.length = 3 * cB.toNat → soa2.length = 3 * cB.toNat →
    SUnPair scr cB.toNat Rem Rrest Inv → SUnAll scr cB.toNat Rem Rrest Inv →
    SPairM scr cB.toNat t0' t1' t2' al' soa1' soa2 Rem Rrest m1 →
    (∀ val : Nat → BitVec ((nvAndW >>> 8) &&& 0xFF#64).toNat,
      IsBvHom ⟨p, c⟩ ((nvAndW >>> 8) &&& 0xFF#64).toNat val →
      evalPoly (fun v => val ((auxVmapTids (cert.drop vmO) 0 (nvAndW &&& 0xFF#64).toNat).getD v
        0).toNat) (termsSlice soa1' cB.toNat 0 r1.toNat) = val t1.toNat) →
    wp Γ Q X (tail (scr, ()) (cB, ()) (r1, ())) m1) :
    wp Γ Q X (mkAcc1 wPtr swB (nvAndW &&& (255 : Val i64)) vmPtr t1 tail) mA := by
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let rS := wLen.toNat - wl.scratchOff; let scr := wPtr + BitVec.ofNat 64 wl.scratchOff
  let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
  let Rrest : Mem 64 → Prop :=
    bytes wPtr ws.state.toBytes ⋆ CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆ bytes cPtr cert ⋆ F
  obtain ⟨_, _, _, _, hsF, _, _, _, hsSO⟩ := soa_ctx hctx hwFit hwL hstEq
  have hmSt : (bytes wPtr ws.state.toBytes ⋆ (region scr rS ⋆ CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆
    bytes cPtr cert ⋆ F)) mA := bvp_wmem_iff.mp hmA
  have repW : ∀ {m' : Mem 64}, (region scr rS ⋆ Rrest) m' → WMem iPtr cPtr wPtr wLen in0 cert p c ws
    F m' := fun hm' => bvp_wmem_iff.mpr (by dsimp only [Rrest] at hm'; fperm hm')
  unfold mkAcc1; fsteps_straight
  refine wp_load_state_u64 72 hmSt (congrArg (_ + ·) rfl) (d_true rfl) ws.state.slice_scratch_off ?_
  rw [hsSO]; fguard_ok (hr0 mA hmA) => hcapNe0
  fguard_ok (hr0 mA hmA) => hc30
  let cB := (swB - (1024 : Val i64)) >>> (OfNat.ofNat 6 : Nat)
  have hcapEq : cB.toNat = (swB.toNat - 1024) / 64 := bvp_cap_sw hswGe
  have hcP : 0 < cB.toNat := Nat.pos_of_ne_zero fun hz =>
    hcapNe0 (BitVec.eq_of_toNat_eq (show cB.toNat = (0#64).toNat from hz))
  obtain ⟨hfit1, hfit2, t0, t1v, t2v, t3v, soa1, soa2, Rem, hs1L, hs2L, hmCarv, hUP, hUA⟩ :=
    bv_carve_soa hsF hswR hswGe hsw32 hcapEq (m := mA) (R := Rrest) (by fperm hmSt)
  have hmTmpM : (array (t := i64) (scr + 768#64) [t0, t1v, t2v, t3v] ⋆ (region scr 768 ⋆
      region (scr + 800#64) 224 ⋆ array (t := i64) (scr + 1024#64) soa1 ⋆ array (t := i64)
        (scr + 1024#64 + BitVec.ofNat 64 (24 * cB.toNat)) soa2 ⋆ Rem ⋆ Rrest)) mA :=
    by unfold SPairM at hmCarv; fperm hmCarv
  fsteps_straight; refine bvp_wp_st64 (scr + 768#64) 3 (d_true rfl) hmTmpM (by dsimp [Arg.val, scr])
    fun m0 hm0 => ?_
  change (array (t := i64) (scr + 768#64) [t0, t1v, t2v, 0#64] ⋆ _) m0 at hm0
  let nvB := nvAndW &&& (255 : Val i64)
  have hpk := bvp_pk_nv_cap (lo := nvB) (hi := cB) (and_ff32 _) (Nat.lt_trans hc30 (d_true rfl))
  have hmAcc : (bytes iPtr in0 ⋆ bytes cPtr cert ⋆ bytes wPtr ws.state.toBytes ⋆ region scr 768 ⋆
    array (t := i64) (scr + 768#64) [t0, t1v, t2v, 0#64] ⋆ region (scr + 800#64) 224 ⋆
    array (t := i64) (scr + 1024#64) soa1 ⋆ (array (t := i64)
      (scr + 1024#64 + BitVec.ofNat 64 (24 * cB.toNat)) soa2 ⋆ Rem ⋆ CpcRws wPtr wl ws ⋆ F)) m0 :=
    by dsimp only [Rrest] at hm0; fperm hm0
  fsteps_straight; c0_hcall hAcc
  refine ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0, cert, p, rom, c, aS, aSy, aN, ws.state, vmO, w,
    t0, t1v, t2v, 0#64, soa1, _, hctx, hstEq, hw, hvmP, by rw [hpk.1]; exact hvmO, ht1Lt, ht1Sort,
    by rw [hpk.2]; exact hcP, by rw [hpk.2]; exact hc30, by rw [hpk.2]; exact hs1L,
    Nat.zero_le _, by rw [hpk.2]; exact hfit1, hmAcc, ?_⟩
  intro r1 t0' t1' t2' al' soa1' m1 hs1' hm1 haOk
  rw [hpk.2] at hs1'; dsimp (config := { zeta := false }) only
  have hm1Pair : SPairM scr cB.toNat t0' t1' t2' al' soa1' soa2 Rem Rrest m1 :=
    by unfold SPairM; dsimp only [Rrest, scr]; fperm hm1
  fguard_ok (hr0 m1 (repW (hUP t0' t1' t2' al' soa1' soa2 m1 hs1' hs2L hm1Pair))) => hr1Ne
  obtain ⟨hr1Al, _, hr1Le, hev1⟩ := haOk hr1Ne
  rw [hpk.2] at hr1Le
  refine hTail hcP hc30 hfit1 hfit2 r1 t0' t1' t2' al' soa1' soa2 Rem m1 hr1Al hr1Le hs1' hs2L (fun
    a b c0 d0 s1 s2 mx h1 h2 hmx => repW (hUP a b c0 d0 s1 s2 mx h1 h2 hmx)) (fun a b c0 d0 sAll mx
    hAll hmx => repW (hUA a b c0 d0 sAll mx hAll hmx)) hm1Pair fun val hHom => ?_
  have h1 := hev1 val hHom; rw [hpk.1, hpk.2] at h1
  dsimp only [nvB] at h1; rw [show (255 : Val i64) = 0xFF#64 from rfl] at h1
  change evalPoly _ (termsSlice soa1' cB.toNat 0 r1.toNat) = evalPoly _ (termsSlice soa1 cB.toNat 0
    0) + (1#64).truncate w * val t1.toNat at h1
  rwa [show termsSlice soa1 cB.toNat 0 0 = [] from rfl, evalPoly_nil, BitVec.zero_add, truncate_one
    (validWidth_pos hw), BitVec.one_mul] at h1
private theorem wp_soa_sz {Γ : Env} {Q : Post [i64]} {X : XPost} {mCur : Mem 64} (hSort : Γ.Has
    "bvpoly_sort" sortSpec) (hZero : Γ.Has "bvpoly_check_zero" checkZeroSpec) {scr soaPtr cB aB mBv
    : BitVec 64} {w : Nat} {t0' t1' t2' al' : BitVec 64} {sC soa2 : List (BitVec 64)} {Rem Rrest
    InvMem : Mem 64 → Prop} (hw : ValidWidth w) (hmE : mBv = widthMask w) (hsoaPtr : soaPtr = scr +
    1024#64) (hc30 : cB.toNat < 2 ^ 30) (haccLe : aB.toNat ≤ cB.toNat) (hsoa1L : sC.length = 3 *
    cB.toNat) (hs2L : soa2.length = 3 * cB.toNat) (hUA : SUnAll scr cB.toNat Rem Rrest InvMem)
    (hmCur : SPairM scr cB.toNat t0' t1' t2' al' sC soa2 Rem Rrest mCur) (hDone : ∀ (rc : BitVec 64)
    (m3 : Mem 64), (rc = 0#64 ∨ rc = 1#64) → InvMem m3 → (rc = 1#64 → ∀ env : Nat → BitVec w,
    evalPoly env (termsSlice sC cB.toNat 0 aB.toNat) = 0#w) → Q (rc, ()) m3) : wp Γ Q X (.call (as
    := [i64, i64, i64]) (bs := [i64]) "bvpoly_sort" (Arg.var soaPtr, Arg.var cB, Arg.var aB, ()) fun
    _ => .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bvpoly_check_zero" (Arg.var soaPtr,
    Arg.var cB, Arg.var aB, Arg.var mBv, ()) fun r => .ret (Arg.var r.fst, ())) mCur := by
  subst hsoaPtr; unfold SPairM at hmCur
  have hlen6 : (sC ++ soa2).length = 6 * cB.toNat := by
    rw [List.length_append, hsoa1L, hs2L, ← Nat.add_mul]
  have hmSort : (array (t := i64) (scr + 1024#64) (sC ++ soa2) ⋆ (region scr 768 ⋆ array (t := i64)
    (scr + 768#64) [t0', t1', t2', al'] ⋆ region (scr + 800#64) 224 ⋆ Rem ⋆ Rrest)) mCur :=
    bv_merge_soa hsoa1L (by fperm hmCur)
  c0_hcall hSort
  refine ⟨sC ++ soa2, _, hmSort, hlen6, haccLe, hc30, ?_⟩
  intro soaS m3 hsoaSL hperm hm3
  have hsoaSL' : soaS.length = 6 * cB.toNat := hsoaSL.trans hlen6
  c0_hcall hZero
  refine ⟨soaS, w, _, hm3, Nat.le_trans (Nat.mul_le_mul_right _ (d_true rfl : 3 ≤ 6))
    (Nat.le_of_eq hsoaSL'.symm), haccLe, hc30, hw, hmE, ?_⟩
  intro rc h01 hzeroOk; dsimp only; fsteps_straight
  refine hDone rc m3 h01 (hUA t0' t1' t2' al' soaS m3 hsoaSL'
    (by unfold SAllM; fperm hm3)) fun hrc1 env => ?_
  have h0 := hzeroOk hrc1 env
  rwa [evalPoly_perm _ hperm, ts_app_l sC soa2 cB.toNat aB.toNat hsoa1L haccLe] at h0
private def mkNSZ (scrV capV accV pPtr maskV : Val i64) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (Arg.var scrV, Arg.imm 1024, ())) fun p13 =>
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "cpc_bv_neg_poly_acc"
    (Arg.var pPtr, Arg.var p13.fst, Arg.var capV, Arg.var accV, ()) fun p14 =>
  .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
    (Arg.var p14.fst, Arg.imm 18446744073709551615, ())) fun p15 =>
  .jnz (Arg.var p15.fst) (.ret (Arg.imm 0, ()))
    (.let_ (Op.mk (.add i64) (Arg.var scrV, Arg.imm 1024, ())) fun p16 =>
      .call (as := [i64, i64, i64]) (bs := [i64]) "bvpoly_sort"
        (Arg.var p16.fst, Arg.var capV, Arg.var p14.fst, ()) fun _ =>
      .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bvpoly_check_zero"
        (Arg.var p16.fst, Arg.var capV, Arg.var p14.fst, Arg.var maskV, ()) fun r =>
      .ret (Arg.var r.fst, ()))
private theorem wp_soa_nsz {Γ : Env} {Q : Post [i64]} {X : XPost} {m1 : Mem 64}
    (hNeg : Γ.Has "cpc_bv_neg_poly_acc" cpcBvNegPolyAccSpec)
    (hSort : Γ.Has "bvpoly_sort" sortSpec) (hZero : Γ.Has "bvpoly_check_zero" checkZeroSpec)
    {cPtr pPtr scr cB aB mBv : BitVec 64} {cert : List UInt8} {pO w : Nat} {pWs soa1' soa2 : List
    (BitVec 64)} {poly : List BvTerm} {t0' t1' t2' al' : BitVec 64} {Rem RnoC Rrest InvMem : Mem
    64 → Prop} (hR : Rrest = (bytes cPtr cert ⋆ RnoC)) (hcF : cPtr.toNat + cert.length < 2 ^ 64)
    (hpP : pPtr = cPtr + BitVec.ofNat 64 pO) (hpB : pO + 8 * pWs.length ≤ cert.length) (hbo :
    bytesOf (t := i64) pWs = (cert.drop pO).take (8 * pWs.length))
    (hparse : parsePolyAt pWs 0 = some (poly, pWs.length)) (hw : ValidWidth w)
    (hmE : mBv = widthMask w) (hcP : 0 < cB.toNat) (hc30 : cB.toNat < 2 ^ 30)
    (hfit2 : (scr + 1024#64).toNat + 24 * cB.toNat < 2 ^ 64) (haccLe : aB.toNat ≤
    cB.toNat) (hs1' : soa1'.length = 3 * cB.toNat) (hs2L : soa2.length = 3 * cB.toNat) (hr0 : ∀ m',
    InvMem m' → Q (0#64, ()) m') (hUP : SUnPair scr cB.toNat Rem Rrest InvMem) (hUA : SUnAll scr
    cB.toNat Rem Rrest InvMem) (hm1 : SPairM scr cB.toNat t0' t1' t2' al' soa1' soa2 Rem Rrest m1)
    (hDone : ∀ (rc : BitVec 64) (m3 : Mem 64), (rc = 0#64 ∨ rc = 1#64) → InvMem m3 → (rc = 1#64 → ∀
    env : Nat → BitVec w, evalPoly env (termsSlice soa1' cB.toNat 0 aB.toNat) = evalPoly env poly) →
    Q (rc, ()) m3) : wp Γ Q X (mkNSZ scr cB aB pPtr mBv) m1 := by
  unfold mkNSZ; unfold SPairM at hm1; rw [hR] at hm1
  have hmNeg : (bytes cPtr cert ⋆ array (t := i64) (scr + 1024#64) soa1' ⋆ (region scr 768 ⋆ array
    (t := i64) (scr + 768#64) [t0', t1', t2', al'] ⋆ region (scr + 800#64) 224 ⋆ array (t := i64)
    (scr + 1024#64 + BitVec.ofNat 64 (24 * cB.toNat)) soa2 ⋆ Rem ⋆ RnoC)) m1 :=
    by fperm hm1
  fsteps_straight; c0_hcall hNeg
  refine ⟨cPtr, cert, pO, pWs, soa1', poly, _, hcF, hpP, hpB, hbo, hparse, hcP, hc30, hs1',
    haccLe, hfit2, hmNeg, ?_⟩
  intro r2 soa1'' m2 hs1'' hm2 hnOk; dsimp only
  have hm2P : SPairM scr cB.toNat t0' t1' t2' al' soa1'' soa2 Rem Rrest m2 :=
    by unfold SPairM; rw [hR]; fperm hm2
  fguard_ok (hr0 m2 (hUP t0' t1' t2' al' soa1'' soa2 m2 hs1'' hs2L hm2P)) => hr2Ne
  obtain ⟨_, hr2Le, hev2⟩ := hnOk hr2Ne
  fsteps_straight; refine wp_soa_sz hSort hZero hw hmE rfl hc30 hr2Le hs1'' hs2L hUA hm2P fun rc m3
    h01 hm3 hzero => hDone rc m3 h01 hm3 fun hrc1 env => ?_
  have h0 := hzero hrc1 env; rw [hev2 w (validWidth_le64 hw)] at h0; exact eq_of_sub0 h0

private c0_subexpr_slice! polyMatchSlice from cpc_bv_check_poly_match_body at []
  cut [kPmAcc at [to_group, body 0, to_jnz, jnzF, after_call "bvpoly_width_mask", to_jnz, jnzF]]
private c0_subexpr_slice! diffEqSlice from cpc_bv_check_diff_eq_body at []
  cut [kDeAcc at [to_group, body 0, to_jnz, jnzF, after_call "bvpoly_width_mask", to_jnz, jnzF]]
private c0_subexpr_slice! sopSlice from cpc_bv_check_sop_body at []
  cut [kSopGen at [to_group, body 0, to_jnz, jnzF, after_call "bvpoly_width_mask", to_jnz, jnzF,
         to_group, body 0],
       kSopFast at [to_group, body 0, to_jnz, jnzF, after_call "bvpoly_width_mask", to_jnz, jnzF,
         to_group, entry]]

public theorem cpc_bv_check_poly_match_wp (Γ : Env) (hMask : Γ.Has "bvpoly_width_mask"
    widthMaskSpec) (hSort : Γ.Has "bvpoly_sort" sortSpec) (hZero : Γ.Has "bvpoly_check_zero"
    checkZeroSpec) (hAcc : Γ.Has "cpc_bv_accum_expr" cpcBvAccumExprSpec) (hNeg : Γ.Has
    "cpc_bv_neg_poly_acc" cpcBvNegPolyAccSpec) : ∀ xs m Q X, cpcBvCheckPolyMatchSpec xs m Q X →
    Func.wp Γ cpc_bv_check_poly_match_body xs m Q X := by
  rintro ⟨wPtr, tid, vmPtr, nvAndW, pPtr, ⟨⟩⟩ m Q X ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0, cert,
    p, rom, c, aS, aSy, aN, ws, vmO, pO, pWs, poly, F, hctx, hwFit, hwL, hstEq, hw, hvmP, hvmO,
    htLt, htS, hpP, hpB, hbo, hparse, hm, hQ⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
  have hr0 : ∀ m', WMem iPtr cPtr wPtr wLen in0 cert p c ws F m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (d_true rfl))
  obtain ⟨_, hcF, _, _, _, _, _, _, _⟩ := soa_ctx hctx hwFit hwL hstEq
  fsplit_wp polyMatchSlice_eq
  refine wp_let_tail fun kPmAcc hkPmAcc => ?_
  unfold polyMatchSlice
  refine wp_soa_pre hctx hwFit hwL hstEq hm (hr0 m hm) fun swB hswR hsw32 hswGe => ?_
  fsteps_straight; c0_hcall hMask; intro mBv hmaskOk; dsimp only; fguard_ok (hr0 m hm) => hmN
  have hmE : mBv = widthMask w := (hmaskOk hmN).2
  rw [← hkPmAcc]
  refine wp_soa_acc1 hAcc hctx hwFit hwL hstEq hw hvmP hvmO htLt htS hswR hsw32 hswGe hm hr0 fun
    hcP hc30 _ hfit2 r1 t0' t1' t2' al' soa1' soa2 Rem m1 _ hr1Le hs1' hs2L hUP hUA hm1 hev1 => ?_
  refine wp_soa_nsz hNeg hSort hZero (RnoC := bytes wPtr ws.state.toBytes ⋆ CpcRws wPtr wl ws ⋆
    bytes iPtr in0 ⋆ F) (by fperm) hcF hpP hpB hbo hparse hw hmE hcP hc30 hfit2 hr1Le hs1' hs2L
    hr0 hUP hUA hm1 fun rc m3 h01 hm3 hok => hQ rc m3 h01 hm3 fun hrc1 val hHom => ?_
  rw [← hev1 val hHom]; exact hok hrc1 _
public theorem cpc_bv_check_diff_eq_wp (Γ : Env) (hMask : Γ.Has "bvpoly_width_mask" widthMaskSpec)
    (hSort : Γ.Has "bvpoly_sort" sortSpec) (hZero : Γ.Has "bvpoly_check_zero" checkZeroSpec) (hAcc :
    Γ.Has "cpc_bv_accum_expr" cpcBvAccumExprSpec) (hNeg : Γ.Has "cpc_bv_neg_poly_acc"
    cpcBvNegPolyAccSpec) : ∀ xs m Q X, cpcBvCheckDiffEqSpec xs m Q X → Func.wp Γ
    cpc_bv_check_diff_eq_body xs m Q X := by
  rintro ⟨wPtr, t1t2, vmPtr, nvAndW, pPtr, ⟨⟩⟩ m Q X ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0, cert,
    p, rom, c, aS, aSy, aN, ws, vmO, pO, pWs, poly, F, hctx, hwFit, hwL, hstEq, hw, hvmP, hvmO,
    ht1Lt, ht2Lt, ht1Sort, ht2Sort, hpP, hpB, hbo, hparse, hm, hQ⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let scr := wPtr + BitVec.ofNat 64 wl.scratchOff; let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
  have hr0 : ∀ m', WMem iPtr cPtr wPtr wLen in0 cert p c ws F m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (d_true rfl))
  obtain ⟨_, hcF, _, _, _, _, _, _, _⟩ := soa_ctx hctx hwFit hwL hstEq
  fsplit_wp diffEqSlice_eq
  refine wp_let_tail fun kDeAcc hkDeAcc => ?_
  unfold diffEqSlice
  refine wp_soa_pre hctx hwFit hwL hstEq hm (hr0 m hm) fun swB hswR hsw32 hswGe => ?_
  fsteps_straight; c0_hcall hMask; intro mBv hmaskOk; dsimp only; fguard_ok (hr0 m hm) => hmN
  have hmE : mBv = widthMask w := (hmaskOk hmN).2
  rw [← hkDeAcc]
  refine wp_soa_acc1 hAcc hctx hwFit hwL hstEq hw hvmP hvmO ht1Lt ht1Sort hswR hsw32 hswGe hm hr0
    fun hcP hc30 hfit1 hfit2 r1 t0' t1' t2' al1 soa1' soa2 Rem m1 hr1Al hr1Le hs1' hs2L hUP hUA hm1
    hev1 => ?_
  let cB := (swB - (1024 : Val i64)) >>> (OfNat.ofNat 6 : Nat)
  have hpk := bvp_pk_nv_cap (lo := nvAndW &&& (255 : Val i64)) (hi := cB) (and_ff32 _)
    (Nat.lt_trans hc30 (d_true rfl))
  have hm1Acc : (bytes iPtr in0 ⋆ bytes cPtr cert ⋆ bytes wPtr ws.state.toBytes ⋆ region scr 768 ⋆
    array (t := i64) (scr + 768#64) [t0', t1', t2', al1] ⋆ region (scr + 800#64) 224 ⋆
    array (t := i64) (scr + 1024#64) soa1' ⋆ (array (t := i64)
      (scr + 1024#64 + BitVec.ofNat 64 (24 * cB.toNat)) soa2 ⋆ Rem ⋆ CpcRws wPtr wl ws ⋆ F)) m1 :=
    bvp_spair_to_acc hm1
  fsteps_straight; c0_hcall hAcc
  refine ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0, cert, p, rom, c, aS, aSy, aN, ws.state, vmO, w,
    t0', t1', t2', al1, soa1', _, hctx, hstEq, hw, hvmP, by rw [hpk.1]; exact hvmO, ht2Lt,
    ht2Sort, by rw [hpk.2]; exact hcP, by rw [hpk.2]; exact hc30, by rw [hpk.2]; exact hs1',
    by rw [hpk.2, ← hr1Al]; exact hr1Le, by rw [hpk.2]; exact hfit1, hm1Acc, ?_⟩
  intro r2 t0'' t1'' t2'' al2 soa1'' m2 hs1'' hm2 hacc2Ok; rw [hpk.2] at hs1''
  dsimp (config := { zeta := false }) only
  have hm2P : SPairM scr cB.toNat t0'' t1'' t2'' al2 soa1'' soa2 Rem (bytes wPtr ws.state.toBytes ⋆
      CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆ bytes cPtr cert ⋆ F) m2 := by fperm [SPairM] hm2
  fguard_ok (hr0 m2 (hUP t0'' t1'' t2'' al2 soa1'' soa2 m2 hs1'' hs2L hm2P)) => hr2Ne
  obtain ⟨_, _, hr2Le, hev2⟩ := hacc2Ok hr2Ne
  rw [hpk.2] at hr2Le
  refine wp_soa_nsz hNeg hSort hZero (RnoC := bytes wPtr ws.state.toBytes ⋆ CpcRws wPtr wl ws ⋆
    bytes iPtr in0 ⋆ F) (by fperm) hcF hpP hpB hbo hparse hw hmE hcP hc30 hfit2 hr2Le hs1'' hs2L
    hr0 hUP hUA hm2P fun rc m4 h01 hm4 hok => hQ rc m4 h01 hm4 fun hrc1 val hHom => ?_
  have h2 := hev2 val hHom; rw [hpk.1, hpk.2, ← hr1Al] at h2
  rw [show (255 : Val i64) = 0xFF#64 from rfl] at h2
  change evalPoly _ (termsSlice soa1'' cB.toNat 0 r2.toNat) = evalPoly _ (termsSlice soa1' cB.toNat
    0 r1.toNat) + (0xFFFFFFFFFFFFFFFF#64).truncate w *
    val (BitVec.setWidth 32 (t1t2 >>> 32)).toNat at h2
  rw [hev1 val hHom, truncate_neg_one (validWidth_le64 hw), BitVec.neg_mul, BitVec.one_mul, ←
    BitVec.sub_eq_add_neg] at h2
  rw [← h2]; exact hok hrc1 _
public theorem cpc_bv_check_sop_wp (Γ : Env) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hAux64
    : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec) (hMask : Γ.Has "bvpoly_width_mask" widthMaskSpec)
    (hMulAcc : Γ.Has "bvpoly_mul_acc" mulAccSpec) (hSort : Γ.Has "bvpoly_sort" sortSpec) (hZero :
    Γ.Has "bvpoly_check_zero" checkZeroSpec) (hAcc : Γ.Has "cpc_bv_accum_expr" cpcBvAccumExprSpec)
    (hMatch : Γ.Has "cpc_bv_check_poly_match" cpcBvCheckPolyMatchSpec) : ∀ xs m Q X,
    cpcBvCheckSopSpec xs m Q X → Func.wp Γ cpc_bv_check_sop_body xs m Q X := by
  rintro ⟨wPtr, tid, vmPtr, nvAndW, bpPtr, pCnt, ⟨⟩⟩ m Q X ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0,
    cert, p, rom, c, aS, aSy, aN, ws, vmO, bpOff, endPos, bpWs, prods, F, hctx, hwFit, hwL, hstEq,
    hw, hvmP, hvmO, htLt, htS, hbpPtr, hbpBnd, hbo, hpairs, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let rS := wLen.toNat - wl.scratchOff; let scr := wPtr + BitVec.ofNat 64 wl.scratchOff
  let nVars := (nvAndW &&& 0xFF#64).toNat; let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
  let stW0 := pCnt &&& 0xFFFFFFFF#64; let cntB := pCnt >>> 32
  let InvMem := WMem iPtr cPtr wPtr wLen in0 cert p c ws F
  have hr0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (d_true rfl))
  obtain ⟨hdag, hcF, hnbE, _, _, hstIn0, hstCert, _, _⟩ := soa_ctx hctx hwFit hwL hstEq
  have hmSt : (bytes wPtr ws.state.toBytes ⋆
      (region scr rS ⋆ CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆ bytes cPtr cert ⋆ F)) m :=
    bvp_wmem_iff.mp hm
  have hmC : (bytes cPtr cert ⋆ (bytes iPtr in0 ⋆ CpcWork.At wPtr wl rS ws ⋆ F)) m :=
    (by fperm hm)
  have hmBufs : ∀ {mx}, InvMem mx → (cpcBufs true iPtr in0 cPtr cert ⋆
      (CpcWork.At wPtr wl rS ws ⋆ F)) mx := fun h => by
    dsimp only [InvMem] at h; unfold WMem at h; unfold cpcBufs; simp only [↓reduceIte]; fperm h
  fsplit_wp sopSlice_eq
  refine wp_let_tail2 fun kSopGen kSopFast hkSopGen hkSopFast => ?_
  unfold sopSlice
  refine wp_soa_pre hctx hwFit hwL hstEq hm (hr0 m hm) fun swB hswR hsw32 hswGe => ?_
  fsteps_straight; c0_hcall hMask; intro mBv hmaskOk; dsimp only; fguard_ok (hr0 m hm) => hmN
  have hmE : mBv = widthMask w := (hmaskOk hmN).2
  fsteps_straight
  refine wp_join_state (fun _ : Unit => ()) (fun _ mA => InvMem mA) (fun _ _ mA hmA => ?_) (fun Jgen
    hJgen => ?_)
  · (try dsimp only [Blocks.get]); rw [← hkSopGen]
    refine wp_soa_acc1 hAcc hctx hwFit hwL hstEq hw hvmP hvmO htLt htS hswR hsw32 hswGe hmA hr0 fun
      _ hc30 _ _ r0 t0' t1' t2' al' soa1_0 soa2 Rem m1 _ hr0Le hs1_0 hs2L hUP hUA hm1 hev0 => ?_
    let cB := (swB - (1024 : Val i64)) >>> (OfNat.ofNat 6 : Nat)
    let Rloop : Mem 64 → Prop :=
      array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * cB.toNat)) soa2 ⋆
      region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0', t1', t2', al'] ⋆
      region (scr + 800#64) 224 ⋆ Rem ⋆ bytes wPtr ws.state.toBytes ⋆ CpcRws wPtr wl ws ⋆
      bytes iPtr in0 ⋆ F
    obtain ⟨Rcert, hcertArr⟩ := bvp_cert_bp_arr hcF hbpPtr hbpBnd hbo
    let vmT := auxVmapTids (cert.drop vmO) 0 nVars; fsteps_straight
    refine wp_loop_inv (ts := [i64, i64, i64]) (fun st ml =>
        st.2.2.1.toNat ≤ cntB.toNat ∧ st.1.toNat ≤ cB.toNat ∧
        ∃ (done rest : List (List BvTerm × List BvTerm)) (sC : List (BitVec 64)), prods = done ++
          rest ∧ parsePairsAt bpWs (cntB.toNat - st.2.2.1.toNat) st.2.1.toNat = some (rest, endPos)
          ∧ sC.length = 3 * cB.toNat ∧ (bytes cPtr cert ⋆ array (t := i64) (scr + 1024#64) sC ⋆
          Rloop) ml ∧ ∀ val : Nat → BitVec w, IsBvHom d w val →
            let env := fun v => val (vmT.getD v 0).toNat
            evalPoly env (termsSlice sC cB.toNat 0 st.1.toNat) = val tid.toNat - evalSop env done)
      (fun st _ => cntB.toNat - st.2.2.1.toNat)
      (fun Jl hJl => by
        fsteps_straight
        refine hJl (r0, _, 0#64, ()) m1 ⟨Nat.zero_le _, hr0Le, [], prods, soa1_0, rfl, ?_,
          hs1_0, spairm_iff_rloop.mpr hm1, fun val hHom => ?_⟩
        · change parsePairsAt bpWs (cntB.toNat - 0) (pCnt &&& (4294967295 : Val i64)).toNat = _
          rw [Nat.sub_zero, show (4294967295 : Val i64) = 0xFFFFFFFF#64 from rfl]; exact hpairs
        · dsimp only [evalSop]; rw [BitVec.sub_zero]; exact hev0 val hHom)
      (fun Jl ⟨aB, posBv, jBv, ⟨⟩⟩ ml ⟨hjLe, haccLe, done, rest, sC, hpEq, hremP, hsoaL, hmL, hevL⟩
        ihL => ?_)
    fguard_split hjLt hjGe
    · change jBv.toNat < cntB.toNat at hjLt
      rw [(Nat.sub_add_cancel (Nat.sub_pos_of_lt hjLt)).symm] at hremP
      obtain ⟨a, b, p2N, p3N, rest', haP, hbP, hrP, hrestEq⟩ := bvp_pairsS_el hremP
      obtain ⟨hp1Lt, hn1Le, hp2Def, hp2Le, haS⟩ := bvp_poly_pos_el haP
      obtain ⟨hp2Lt, hn2Le, hp3Def, hp3Le, hbS⟩ := bvp_poly_pos_el hbP
      have hp1Le2 : posBv.toNat ≤ p2N :=
        hp2Def ▸ Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _)
      have hp2Le3 : p2N ≤ p3N :=
        hp3Def ▸ Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _)
      have h8p1 := mul8_lt64 hcF hbpBnd (Nat.le_of_lt hp1Lt)
      have h8p2 := mul8_lt64 hcF hbpBnd hp2Le
      have hsh1 := bvp_shl3_nat h8p1
      have hmCL : (bytes cPtr cert ⋆ (array (t := i64) (scr + 1024#64) sC ⋆ Rloop)) ml :=
        by fperm hmL
      fsteps_straight; c0_hcall hAux64
      refine ⟨cPtr, cert, bpOff, _, hbpPtr, hcF, hsh1 ▸ off_mul8_add8_le hbpBnd hp1Lt, hmCL, ?_⟩
      dsimp only
      let p2Bv := posBv + (1 : Val i64) +
        (3 : Val i64) * auxRd64 cert (bpOff + (posBv <<< (OfNat.ofNat 3 : Nat)).toNat)
      have hp2Eq : p2Bv.toNat = p2N := bvp_pos_eq hcF hbpBnd hbo rfl hp1Lt hp2Le hp2Def
      have hsh2 : (p2Bv <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * p2N := by
        rw [bvp_shl3_nat (hp2Eq ▸ h8p2), hp2Eq]
      fsteps_straight; c0_hcall hAux64
      refine ⟨cPtr, cert, bpOff, _, hbpPtr, hcF, hsh2 ▸ off_mul8_add8_le hbpBnd hp2Lt, hmCL, ?_⟩
      dsimp only
      have hspArr := arr64_sp2 bpPtr bpWs posBv.toNat p2N p3N hp1Le2 hp2Le3 hp3Le
        (mul8_lt64 hcF hbpBnd (Nat.le_refl _))
      have ho1 : bpPtr + posBv * (8 : Val i64) = bpPtr + BitVec.ofNat 64 (8 * posBv.toNat) :=
        by rw [mul8_ofNat h8p1]
      have ho2 : bpPtr + p2Bv * (8 : Val i64) = bpPtr + BitVec.ofNat 64 (8 * p2N) :=
        by rw [mul8_ofNat (hp2Eq ▸ h8p2), hp2Eq]
      let ws1 := (bpWs.drop posBv.toNat).take (p2N - posBv.toNat)
      let ws2 := (bpWs.drop p2N).take (p3N - p2N)
      have hmMul : (array (t := i64) (bpPtr + posBv * (8 : Val i64)) ws1 ⋆ array (t := i64)
        (bpPtr + p2Bv * (8 : Val i64)) ws2 ⋆ array (t := i64) (scr + 1024#64) sC ⋆
        (array (t := i64) bpPtr (bpWs.take posBv.toNat) ⋆ array (t := i64)
          (bpPtr + BitVec.ofNat 64 (8 * p3N)) (bpWs.drop p3N) ⋆ Rcert ⋆ Rloop)) ml := by
        have h1 := hmL; rw [hcertArr, hspArr] at h1; rw [ho1, ho2]
        dsimp only [ws1, ws2]; fperm h1
      fsteps_straight; c0_hcall hMulAcc
      refine ⟨ws1, ws2, sC, a, b, _, hmMul, haS, hbS,
        poly_sub_lt30 hp2Le hp2Def hn1Le, poly_sub_lt30 hp3Le hp3Def hn2Le,
        Nat.le_of_eq hsoaL.symm, haccLe, hc30, ?_⟩
      intro rN soaN mN hsoaNL hmN hmOk
      have hmJ : (bytes cPtr cert ⋆ array (t := i64) (scr + 1024#64) soaN ⋆ Rloop) mN := by
        rw [ho1, ho2] at hmN; rw [hcertArr, hspArr]
        dsimp only [ws1, ws2] at hmN; fperm hmN
      dsimp (config := { zeta := false }) only
      fguard_ok (hr0 mN (hUP t0' t1' t2' al' soaN soa2 mN (by rw [hsoaNL]; exact hsoaL) hs2L
          (spairm_iff_rloop.mp hmJ))) => hrNNe
      obtain ⟨_, hrNLe, hevN⟩ := hmOk hrNNe
      fsteps_straight
      let p3Bv := p2Bv + (1 : Val i64) +
        (3 : Val i64) * auxRd64 cert (bpOff + (p2Bv <<< (OfNat.ofNat 3 : Nat)).toNat)
      have hp3Eq : p3Bv.toNat = p3N := bvp_pos_eq hcF hbpBnd hbo hp2Eq hp2Lt hp3Le hp3Def
      have hj1 : (jBv + 1#64).toNat = jBv.toNat + 1 :=
        cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt hjLt cntB.isLt)
      refine ihL (rN, p3Bv, jBv + 1#64, ()) mN
        (by dsimp only; rw [hj1]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _))
        ⟨hj1.symm ▸ hjLt, hrNLe, done ++ [(a, b)], rest', soaN,
          by rw [hpEq, hrestEq, List.append_assoc]; rfl,
          by rw [hj1, hp3Eq, ← Nat.sub_sub]; exact hrP,
          by rw [hsoaNL]; exact hsoaL, hmJ, fun val hHom => ?_⟩
      dsimp only; let env := fun v => val (vmT.getD v 0).toNat
      have hne := hevN w (validWidth_le64 hw) env
      change evalPoly env (termsSlice soaN cB.toNat 0 rN.toNat) = evalPoly env (termsSlice sC
        cB.toNat 0 aB.toNat) + (0xFFFFFFFFFFFFFFFF#64).truncate w *
        (evalPoly env a * evalPoly env b) at hne
      rw [hevL val hHom, truncate_neg_one (validWidth_le64 hw), BitVec.neg_mul, BitVec.one_mul, ←
        BitVec.sub_eq_add_neg] at hne
      rw [hne, evSop_app]; dsimp only [evalSop]
      simp only [BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]; rfl
    · have hjEq : cntB.toNat = jBv.toNat := Nat.le_antisymm hjGe hjLe
      rw [hjEq, Nat.sub_self] at hremP
      obtain ⟨rfl, _⟩ := bvp_pairs0_el hremP; rw [List.append_nil] at hpEq; subst hpEq
      fsteps_straight
      refine wp_soa_sz hSort hZero hw hmE rfl hc30 haccLe hsoaL hs2L hUA
        (spairm_iff_rloop.mp hmL) fun rc m3 h01 hm3 hzero
        => hQ rc m3 h01 hm3 fun hrc1 val hHom => ?_
      have h0 := hzero hrc1 (fun v => val (vmT.getD v 0).toNat)
      rw [hevL val hHom] at h0; exact eq_of_sub0 h0
  · rw [← hkSopFast]
    fguard => hcnt1Eq _; rotate_left; · fsteps_straight; exact hJgen () m hm
    have hcnt1 : cntB.toNat = 1 := by rw [show cntB = 1#64 from hcnt1Eq]; rfl
    fsteps_straight; refine wp_load_state_0 hmSt rfl ?_; fsteps_straight; rw [hstIn0]
    refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (d_true rfl) ws.state.slice_cert_ptr ?_;
      fsteps_straight; rw [hstCert]
    obtain ⟨nr, hnr⟩ := bvp_nodeRec?_of_lt htLt
    have hnb := nodeRec_bounds_of_rawDagCtx hctx htLt hnr; dsimp only at hnb
    rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, _, _, _, _⟩
    have hchSorts := bvp_ch_sorts hctx htLt hnr; fsteps_straight; c0_hcall hAddr
    refine ⟨true, in0, cert, _, hdag, by rw [hnbE]; exact htLt, hmBufs hm, ?_⟩
    obtain ⟨Rnode, hmN⟩ := focus_rawNodeRec hdag (by rw [hnbE]; exact htLt) (hmBufs hm)
    let raw := rawNodeRec in0 cert tid.toNat
    change (bytes (rawNodeAddr iPtr cPtr in0 cert tid.toNat) raw.toBytes ⋆ Rnode) m at hmN
    dsimp only; c0_hstep_nobound; fsteps_straight
    refine wp_ld_nr_opar hmN (congrArg (_ + ·) rfl) ?_
    fguard => hopMulEq _; rotate_left; · fsteps_straight; exact hJgen () m hm
    have hopArEq : raw.op_ar = (BitVec.ofNat 32 NodeOp.bvmul.toUInt16.toNat ||| 0x20000#32) :=
      hopMulEq
    obtain ⟨har2, hopMul⟩ := bvp_dec_ar_op .inline2 NodeOp.bvmul.toUInt16 harEq hopEq
      (by rw [hopArEq]; rfl) (by rw [hopArEq]; rfl)
    rcases hchSorts.2 w htS har2 (Or.inr (Or.inr hopMul)) with ⟨h0T, h1T, h0S, h1S⟩
    have ha0Lt : nr.a0.toNat < d.nNodes := Nat.lt_trans h0T htLt
    have ha1Lt : nr.a1.toNat < d.nNodes := Nat.lt_trans h1T htLt
    have hpairs1 : parsePairsAt bpWs 1 stW0.toNat = some (prods, endPos) := by rwa [← hcnt1]
    obtain ⟨a, b, p2N, p3N, rest0, haP, hbP, hr0P, hpE⟩ := bvp_pairsS_el hpairs1
    obtain ⟨rfl, _⟩ := bvp_pairs0_el hr0P
    obtain ⟨hp1Lt, _, hp2Def, hp2Le, haS⟩ := bvp_poly_pos_el haP
    obtain ⟨_, _, hp3Def, hp3Le, hbS⟩ := bvp_poly_pos_el hbP
    have hp1Le2 : stW0.toNat ≤ p2N :=
      hp2Def ▸ Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _)
    have hp2Le3 : p2N ≤ p3N :=
      hp3Def ▸ Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _)
    have h8s := mul8_lt64 hcF hbpBnd (Nat.le_of_lt hp1Lt)
    have h8p2 := mul8_lt64 hcF hbpBnd hp2Le
    let stW := pCnt &&& (4294967295 : Val i64)
    have hstWEq : stW = stW0 := rfl
    have hsh1 : (stW <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * stW0.toNat :=
      by rw [hstWEq]; exact bvp_shl3_nat h8s
    fsteps_straight; c0_hcall hAux64
    refine ⟨cPtr, cert, bpOff, _, hbpPtr, hcF, hsh1 ▸ off_mul8_add8_le hbpBnd hp1Lt, hmC, ?_⟩
    dsimp only
    let p2Bv := stW + (1 : Val i64) +
      (3 : Val i64) * auxRd64 cert (bpOff + (stW <<< (OfNat.ofNat 3 : Nat)).toNat)
    have hp2Eq : p2Bv.toNat = p2N := bvp_pos_eq hcF hbpBnd hbo rfl hp1Lt hp2Le hp2Def
    obtain ⟨hsub1L, hbo1⟩ := bvp_cert_bo_sub hbo (lo := stW0.toNat) (hi := p2N) hp1Le2 hp2Le
    obtain ⟨hsub2L, hbo2⟩ := bvp_cert_bo_sub hbo (lo := p2N) (hi := p3N) hp2Le3 hp3Le
    c0_hstep_nobound; fsteps_straight; refine wp_ld_nr_a0 hmN rfl ?_
    rw [ha0Eq]; fsteps_straight; c0_hcall hMatch
    refine ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0, cert, p, rom, c, aS, aSy, aN, ws, vmO, bpOff +
      8 * stW0.toNat, (bpWs.drop stW0.toNat).take (p2N - stW0.toNat), a, F, hctx, hwFit, hwL, hstEq,
      hw, hvmP, hvmO, ha0Lt, h0S,
      by rw [hbpPtr]; change cPtr + _ + (stW0 <<< (OfNat.ofNat 3 : Nat)) = _
         rw [bvp_shl3_ofNat h8s, BitVec.add_assoc, ← BitVec.ofNat_add],
      hsub1L.symm ▸ off_mul8_sub_le hbpBnd hp1Le2 hp2Le, hbo1, haS, hm, ?_⟩
    intro rc1 m1 _ hm1 hok1; dsimp only
    fguard => hrc1 _; rotate_left; · fsteps_straight; exact hJgen () m1 hm1
    obtain ⟨_, hmNode1⟩ := focus_rawNodeRec hdag (by rw [hnbE]; exact htLt) (hmBufs hm1)
    change (bytes (rawNodeAddr iPtr cPtr in0 cert tid.toNat) raw.toBytes ⋆ _) m1 at hmNode1
    fsteps_straight; refine wp_ld_nr_a1 hmNode1 (congrArg (_ + ·) rfl) ?_
    rw [ha1Eq]; fsteps_straight; c0_hcall hMatch
    refine ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0, cert, p, rom, c, aS, aSy, aN, ws, vmO, bpOff +
      8 * p2N, (bpWs.drop p2N).take (p3N - p2N), b, F, hctx, hwFit, hwL, hstEq, hw, hvmP, hvmO,
      ha1Lt, h1S, by rw [hbpPtr, bvp_shl3_ofNat (hp2Eq ▸ h8p2), hp2Eq, BitVec.add_assoc,
        ← BitVec.ofNat_add], hsub2L.symm ▸ off_mul8_sub_le hbpBnd hp2Le3 hp3Le, hbo2, hbS, hm1, ?_⟩
    intro rc2 m2 _ hm2 hok2; dsimp only
    fguard_split hrc2 =>
      refine hQ 1#64 m2 (Or.inr rfl) hm2 fun _ val hHom => ?_
      have hmul := (hHom.2 tid.toNat htLt nr hnr htS).2.2.2.1 har2 hopMul
      have hk1 : val nr.a0.toNat = evalPoly _ a := hok1 hrc1 val hHom
      have hk2 : val nr.a1.toNat = evalPoly _ b := hok2 hrc2 val hHom
      rw [hpE, hmul, hk1, hk2]; simp only [evalSop, BitVec.add_zero]
    fsteps_straight; exact hJgen () m2 hm2

#assert_std3 cpc_bv_check_poly_match_wp
#assert_std3 cpc_bv_check_diff_eq_wp
#assert_std3 cpc_bv_check_sop_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
