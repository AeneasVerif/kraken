/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.PropSls.Proofs1
public import LeanQbe.T.Examples.Bitblast.Spec.Validate
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# `Bitblast.PropSls.Proofs2`: WP Proofs for `ev_copy_bytes`, `ev_validate_bvp1`, & `ev_load_bvm1`

Proves `Func.wp` (`<= std3`, `0` `sorry`) for `ev_copy_bytes_wp`, `ev_validate_bvp1_wp`, and
`ev_load_bvm1_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.PropSls

open Std Std.ExtHashMap Std.Tactic.BVDecide LeanQbe.T FC.Head
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Proofs.Lib LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Rewrite LeanQbe.T.Examples.Bitblast.PropSls.Host

@[expose] public def evCopyBytesSpec : Spec [i64, i64, i64] [] :=
  fun ⟨dst, src, n, ⟨⟩⟩ mem Q _ =>
    ∃ (ds ss : List UInt8) (R : Mem 64 → Prop),
      (bytes dst ds ⋆ bytes src ss ⋆ R) mem ∧
      n.toNat = ds.length ∧
      n.toNat = ss.length ∧
      n.toNat < 2 ^ 60 ∧
      ∀ mem', (bytes dst ss ⋆ bytes src ss ⋆ R) mem' → Q () mem'

/-! ## 1. Pure `Nat`, `BitVec`, `Sep`, & Step Micro-Kit -/

private theorem p2_zext (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem p2_ult_t {w : Nat} {a b : BitVec w} (h : a.ult b = true) : a.toNat < b.toNat := by
  simpa only [BitVec.ult, decide_eq_true_eq] using h
private theorem p2_ult_f {w : Nat} {a b : BitVec w} (h : a.ult b = false) : b.toNat ≤ a.toNat :=
  Nat.le_of_not_lt (by simpa only [BitVec.ult, decide_eq_false_iff_not] using h)
private theorem p2_ule_t {a b : BitVec 64} (h : a.ule b = true) : a.toNat ≤ b.toNat := by
  simpa only [BitVec.ule, decide_eq_true_eq] using h
private theorem p2_add1 {w : Nat} {k : BitVec w} {n : Nat}
    (hlt : k.toNat < n) (hn : n < 2 ^ w) : (k + BitVec.ofNat w 1).toNat = k.toNat + 1 := by
  have h1 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)) hn
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlt hn)]
private theorem p2_step_all {P : Nat → Prop} {k : Nat}
    (hprev : ∀ j < k, P j) (hk : P k) : ∀ j < k + 1, P j := fun j hj => by
  by_cases hjk : j = k
  · exact hjk ▸ hk
  · exact hprev j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjk)
private theorem p2_fit4 {a b len : Nat} (h : 4 * b = len) (hle : a + 1 ≤ b) : 4 * a + 4 ≤ len :=
  (Nat.mul_succ 4 a).symm ▸ h ▸ Nat.mul_le_mul_left 4 hle
private theorem p2_sep_p4_1 {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) :
    (A ⋆ (B ⋆ C ⋆ D)) m := by rw [sep_assoc A B C, sep_assoc A (B ⋆ C) D] at h; exact h
private theorem p2_sep_p4_2 {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) :
    (B ⋆ (A ⋆ C ⋆ D)) m := by
  rw [sep_comm A B, sep_assoc B A C, sep_assoc B (A ⋆ C) D] at h; exact h
private theorem p2_sep_p4_3 {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) :
    (C ⋆ (A ⋆ B ⋆ D)) m := by rw [sep_comm (A ⋆ B) C, sep_assoc C (A ⋆ B) D] at h; exact h
private theorem vars_off_bv (k : BitVec 32) :
    ((8#64 + (k.setWidth 64 <<< (1 : Nat))) : BitVec 64).toNat = 8 + 2 * k.toNat ∧
    ((8#64 + (k.setWidth 64 <<< (1 : Nat)) + 1#64) : BitVec 64).toNat = 8 + 2 * k.toNat + 1 := by
  have hk2 : 2 * k.toNat < 2 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left k.isLt (by decide)
  have h0 : (8#64 + (k.setWidth 64 <<< (1 : Nat))).toNat = 8 + 2 * k.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, p2_zext, Nat.shiftLeft_eq,
      show 2 ^ 1 = 2 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt (Nat.lt_trans hk2 (by decide)),
      show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk2 8) (by decide))]
  exact ⟨h0, by rw [BitVec.toNat_add, h0, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.add_lt_add_left hk2 8) 1)
      (by decide))]⟩
private theorem p2_var_fit {bs : List UInt8} {k : Nat}
    (htot : 4 * (8 + 2 * u32At bs 2 + u32At bs 4 + 5 * u32At bs 3) = bs.length)
    (hk : k < u32At bs 2) :
    4 * (8 + 2 * k) + 4 ≤ bs.length ∧ 4 * (8 + 2 * k + 1) + 4 ≤ bs.length := by
  have h1 : 8 + 2 * k + 1 + 1 ≤ 8 + 2 * u32At bs 2 + u32At bs 4 + 5 * u32At bs 3 := by
    have h2 : 8 + 2 * k + 1 + 1 ≤ 8 + 2 * u32At bs 2 := by
      rw [Nat.add_assoc, Nat.add_assoc]
      exact Nat.add_le_add_left ((Nat.mul_succ 2 k).symm ▸ Nat.mul_le_mul_left 2 hk) 8
    exact Nat.le_trans h2 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  exact ⟨p2_fit4 htot (Nat.le_trans (Nat.le_succ _) h1), p2_fit4 htot h1⟩
private theorem p2_node_fit {bs : List UInt8} {i : Nat}
    (htot : 4 * (8 + 2 * u32At bs 2 + u32At bs 4 + 5 * u32At bs 3) = bs.length)
    (hi : i < u32At bs 3) :
    4 * (nodesOff (u32At bs 2) (u32At bs 4) + 5 * i) + 4 ≤ bs.length ∧
    4 * (nodesOff (u32At bs 2) (u32At bs 4) + 5 * i + 1) + 4 ≤ bs.length := by
  have h5 : nodesOff (u32At bs 2) (u32At bs 4) + 5 * i + 5 ≤
      8 + 2 * u32At bs 2 + u32At bs 4 + 5 * u32At bs 3 := by
    dsimp only [nodesOff]; rw [Nat.add_assoc]
    exact Nat.add_le_add_left ((Nat.mul_succ 5 i).symm ▸ Nat.mul_le_mul_left 5 hi) _
  exact ⟨p2_fit4 htot (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 5) _) h5),
    p2_fit4 htot (Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 5) _) h5)⟩
private theorem p2_node_idx_bv {nv nc : Nat} {i : BitVec 32}
    (hnv : nv < 2 ^ 32) (hnc : nc < 2 ^ 32) :
    let nw := 8#64 + ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)) +
      (BitVec.ofNat 32 nc).setWidth 64
    (nw + i.setWidth 64 * 5#64).toNat = nodesOff nv nc + 5 * i.toNat ∧
    (nw + i.setWidth 64 * 5#64 + 1#64).toNat = nodesOff nv nc + 5 * i.toNat + 1 := by
  intro nw; have hv := (vars_off_bv (BitVec.ofNat 32 nv)).1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv] at hv
  have hnw_lt : 8 + 2 * nv + nc < 8 + 2 * 2 ^ 32 + 2 ^ 32 :=
    Nat.add_lt_add (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hnv (by decide)) 8) hnc
  have h5i : 5 * i.toNat < 5 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left i.isLt (by decide)
  have hsum : nodesOff nv nc + 5 * i.toNat + 1 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.add_lt_add hnw_lt h5i) 1) (by decide)
  have h0 : (nw + i.setWidth 64 * 5#64).toNat = nodesOff nv nc + 5 * i.toNat := by
    dsimp only [nodesOff] at hsum ⊢
    rw [BitVec.toNat_add, BitVec.toNat_add, hv, p2_zext, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnc,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hnw_lt (by decide)), BitVec.toNat_mul, p2_zext,
      show (5#64 : BitVec 64).toNat = 5 from rfl, Nat.mul_comm i.toNat 5,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h5i (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_succ _) hsum)]
  exact ⟨h0, by rw [BitVec.toNat_add, h0, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt hsum]⟩
private theorem bvm1_tot_nat {tw : Nat} (htw : tw < 2 ^ 32) :
    (4#64 + (BitVec.ofNat 32 tw).setWidth 64).toNat = 4 + tw := by
  rw [BitVec.toNat_add, p2_zext, show (4#64 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt htw,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left htw 4) (by decide))]
private theorem bvm1_tot_words_len {tw : Nat} {modelLen : BitVec 64} {len : Nat}
    (htw : tw < 2 ^ 32) (hmlen : modelLen.toNat = len)
    (heq : ((4#64 + (BitVec.ofNat 32 tw).setWidth 64) <<< (2 : Nat)) = modelLen) :
    4 * (4 + tw) = len := by
  have h1 := congrArg BitVec.toNat heq
  have hlt := Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left htw 4) (by decide : 0 < 4)
  rwa [BitVec.toNat_shiftLeft, bvm1_tot_nat htw, Nat.shiftLeft_eq, show 2 ^ 2 = 4 from rfl,
    Nat.mul_comm, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt (by decide)), hmlen] at h1
private theorem bvm1_nw_toNat {vw : Nat} (hvw : vw ≤ 64) :
    (((BitVec.ofNat 32 vw).setWidth 64 + 31#64) >>> (5 : Nat)).toNat = (vw + 31) / 32 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, p2_zext,
    show (31#64 : BitVec 64).toNat = 31 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hvw (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hvw 31) (by decide)),
    Nat.shiftRight_eq_div_pow]
private theorem bvm1_set_masked {progBs : List UInt8} {vs' : List (BitVec 64)}
    {k : Nat} (hk : k < vs'.length) (v2 : BitVec 64)
    (hprev : ∀ j < k, (vs'.getD j 0#64) &&& mask64 (u32At progBs (8 + 2 * j + 1)) =
      vs'.getD j 0#64) :
    ∀ j < k + 1,
      let vs'' := vs'.set k (v2 &&& mask64 (BitVec.ofNat 32 (u32At progBs (8 + 2 * k + 1))).toNat)
      (vs''.getD j 0#64) &&& mask64 (u32At progBs (8 + 2 * j + 1)) = vs''.getD j 0#64 :=
  p2_step_all (fun j hj => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Nat.ne_of_gt hj)]
      exact hprev j hj) (by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hk, Option.getD_some,
      bv32_u32At_toNat, BitVec.and_assoc]; exact congrArg (v2 &&& ·) BitVec.and_self)
private theorem store_bytes_at {base : BitVec 64} {bs : List UInt8} {i : Nat} (b : UInt8)
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    storeOk m i8 (base + BitVec.ofNat 64 i) ∧ (bytes base (bs.set i b) ⋆ R)
      (storeMem m i8 (base + BitVec.ofNat 64 i) (BitVec.ofNat 8 b.toNat)) := by
  have hf : ∀ (xs : List UInt8) (hx : i < xs.length), xs.length ≤ 2 ^ 64 →
      bytes base xs = (Eq ((Int.toBytes 1 (xs[i].toNat : Int)).At (base + BitVec.ofNat 64 i)) ⋆
        (bytes base (xs.take i) ⋆ bytes (base + BitVec.ofNat 64 i + 1#64) (xs.drop (i + 1)))) :=
    fun xs hx hxl => by
      have htk := List.length_take_of_le (l := xs) (Nat.le_of_lt hx)
      have htl : 1 + (xs.drop (i + 1)).length ≤ xs.length := by
        rw [List.length_drop, Nat.add_comm]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 i) _)
          (Nat.le_of_eq (Nat.sub_add_cancel hx))
      conv => lhs; change Eq (xs.At base)
              rw [show xs = xs.take i ++ ([xs[i]] ++ xs.drop (i + 1)) by
                rw [List.singleton_append, ← List.drop_eq_getElem_cons hx, List.take_append_drop]]
      rw [eq_append_At base _ _ (by rw [htk, List.length_append, List.length_singleton,
            List.length_drop, ← Nat.add_assoc, Nat.add_sub_of_le hx]; exact hxl), htk,
          eq_append_At _ [xs[i]] _ (by rw [List.length_singleton]; exact Nat.le_trans htl hxl),
          toBytes_u8, List.length_singleton, show BitVec.ofNat 64 1 = 1#64 from rfl]
      exact sep_comm_l (bytes base (xs.take i)) _ _
  have hm1 : (Eq ((Int.toBytes 1 (bs[i].toNat : Int)).At (base + BitVec.ofNat 64 i)) ⋆
      ((bytes base (bs.take i) ⋆ bytes (base + BitVec.ofNat 64 i + 1#64) (bs.drop (i + 1))) ⋆ R))
      m := by rw [hf bs hi hlen, sep_assoc] at hm; exact hm
  obtain ⟨hok, hst⟩ := store_toBytes_bits (n := 8) (BitVec.ofNat 8 b.toNat) rfl (by decide) hm1
  have hi' : i < (bs.set i b).length := by rw [List.length_set]; exact hi
  refine ⟨hok, ?_⟩
  rw [hf (bs.set i b) hi' (by rw [List.length_set]; exact hlen), List.getElem_set_self hi',
    List.take_set_of_le (Nat.le_refl i), List.drop_set_of_lt (Nat.lt_succ_self i), sep_assoc]
  rwa [show (BitVec.ofNat 8 b.toNat).toNat = b.toNat by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.toNat_lt]] at hst
private theorem wp_ev_rd32_at {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {hint : InlineHint}
    (hRd : Γ.Has "ev_rd32" evRd32Spec) {pArg idx : Arg Val i64} {vp vidx : BitVec 64} {off : Nat}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hp : pArg.val = vp) (hi : idx.val = vidx) (hm : (bytes vp bs ⋆ R) m) (hoff : vidx.toNat = off)
    (hfit : 4 * off + 4 ≤ bs.length) (hlen : bs.length < 2 ^ 40)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32At bs off), ())) m) :
    wp Γ Q X (.call "ev_rd32" (as := [i64, i64]) (bs := [i32]) (hint := hint) (pArg, idx, ()) k)
      m := by
  subst hp hi; exact wp_call_of_spec _ _ (hRd (pArg.val, idx.val, ()) m _ X
    ⟨bs, R, hm, by rwa [hoff], Nat.lt_trans hlen (by decide), by rwa [hoff]⟩)
private theorem wp_vars_base {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {idx : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (8#64 + (idx.setWidth 64 <<< (1 : Nat)), ())) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p1 => .let_ ⟨.sext 32 64, (.imm 1#32, ())⟩
      fun p2 => .let_ ⟨.shl i64, (.var p1.1, .var p2.1, ())⟩ fun p3 =>
      .let_ ⟨.add i64, (.imm 8#64, .var p3.1, ())⟩ k) m :=
  head_wp_zext (va := idx) rfl (by decide) <| head_wp_sext (va := 1#32) rfl (by decide) <|
  head_wp_shl_imm (va := idx.setWidth 64) rfl rfl <|
  head_wp_add (va := 8#64) (vb := idx.setWidth 64 <<< (1 : Nat)) rfl rfl hk
private theorem wp_vars_rd32_1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hRd : Γ.Has "ev_rd32" evRd32Spec) {ptr : BitVec 64} {idx : BitVec 32}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hm : (bytes ptr bs ⋆ R) m) (hfit : 4 * (8 + 2 * idx.toNat + 1) + 4 ≤ bs.length)
    (hlen : bs.length < 2 ^ 40)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32At bs (8 + 2 * idx.toNat + 1)), ())) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p1 => .let_ ⟨.sext 32 64, (.imm 1#32, ())⟩
      fun p2 => .let_ ⟨.shl i64, (.var p1.1, .var p2.1, ())⟩ fun p3 =>
      .let_ ⟨.add i64, (.imm 8#64, .var p3.1, ())⟩ fun p4 =>
      .let_ ⟨.add i64, (.var p4.1, .imm 1#64, ())⟩ fun p5 =>
      .call "ev_rd32" (as := [i64, i64]) (bs := [i32]) (.var ptr, .var p5.1, ()) k) m :=
  wp_vars_base <| head_wp_add (va := 8#64 + (idx.setWidth 64 <<< (1 : Nat))) (vb := 1#64) rfl rfl <|
  wp_ev_rd32_at hRd rfl rfl hm (vars_off_bv idx).2 hfit hlen hk
private theorem p2_idx64_addr (ptr : BitVec 64) (idx : BitVec 32) :
    ptr + idx.setWidth 64 * 8#64 = ptr + BitVec.ofNat 64 (i64.bytes * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, p2_zext, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm,
    BitVec.toNat_ofNat]; rfl
private theorem wp_idx_load64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ptr : BitVec 64} {xs : List (BitVec 64)} {F : Mem 64 → Prop} {mem : Mem 64}
    (hm : (array (t := i64) ptr xs ⋆ F) mem) {idx : BitVec 32} (hidx : idx.toNat < xs.length)
    {k : BitVec 64 → Expr Val Cont rs} (hk : wp Γ Q X (k (xs.getD idx.toNat 0#64)) mem) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p1 => .let_ ⟨.mul i64, (.var p1.1, .imm 8#64,
      ())⟩ fun p2 => .let_ ⟨.add i64, (.var ptr, .var p2.1, ())⟩ fun p3 =>
      .load i64 (.var p3.1) k) mem := by
  have hld : loadVal mem i64 (ptr + idx.setWidth 64 * 8#64) = some (xs.getD idx.toNat 0#64) := by
    rw [p2_idx64_addr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    exact loadVal_array (by decide) hidx hm
  exact head_wp_zext (va := idx) rfl (by decide) <| head_wp_mul (va := idx.setWidth 64) (vb := 8#64)
    rfl rfl <| head_wp_add (va := ptr) (vb := idx.setWidth 64 * 8#64) rfl rfl <|
    head_wp_load rfl hld hk
private theorem wp_ne_ret_false {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {e : Expr Val Cont [.bool]}
    (ha : a.val = va) (hb : b.val = vb) (hf : Q (false, ()) m) (hk : va = vb → wp Γ Q X e m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (a, b, ())⟩ fun p =>
      .jnz (.var p.1) (.ret (.imm false, ())) e) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz (vc := va != vb) rfl (fun _ => head_wp_ret rfl hf)
    fun h => hk (bne_eq_false_iff_eq.mp h)
private theorem wp_ugt_ret_false {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {e : Expr Val Cont [.bool]}
    (ha : a.val = va) (hb : b.val = vb) (hf : Q (false, ()) m)
    (hk : va.toNat ≤ vb.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt (.bits n) .bool rfl, (a, b, ())⟩ fun p =>
      .jnz (.var p.1) (.ret (.imm false, ())) e) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz (vc := vb.ult va) rfl (fun _ => head_wp_ret rfl hf)
    fun h => hk (p2_ult_f h)
private theorem wp_u32_for_pure {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {lim : BitVec 32} {body : Tup Cont [[i32]] → Tup Val [i32] → Expr Val Cont rs}
    {after : Expr Val Cont rs} (Inv : Nat → Prop) (h0 : Inv 0)
    (hstep : ∀ (J : Cont [i32]) (k : BitVec 32), k.toNat < lim.toNat → Inv k.toNat →
      (Inv (k.toNat + 1) → J (k + 1#32, ()) m) → wp Γ Q X (body (J, ()) (k, ())) m)
    (hdone : Inv lim.toNat → wp Γ Q X after m) :
    wp Γ Q X (.group (sig := [[i32]]) (fun Js => .cons (fun p : Tup Val [i32] =>
      .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.1, .var lim, ())⟩ fun pc =>
      .jnz (.var pc.1) (body Js p) after) .nil)
      fun Js => .jump Js.1 (.imm 0#32, ())) m :=
  wp_while_state_pure (α := BitVec 32) (fun k => (k, ())) (fun k => lim.toNat - k.toNat)
    (fun k => k.toNat ≤ lim.toNat ∧ Inv k.toNat)
    (fun _ hJ => head_wp_jump rfl rfl (hJ 0#32 ⟨Nat.zero_le _, h0⟩))
    (fun J k ⟨hkle, hinv⟩ ih => by
      rw [Blocks.get_here]
      refine head_wp_cmp_ult (va := k) (vb := lim) rfl rfl <| head_wp_jnz (vc := k.ult lim) rfl
        (fun hc => ?_) fun hc => hdone (Nat.le_antisymm hkle (p2_ult_f hc) ▸ hinv)
      have hklt : k.toNat < lim.toNat := p2_ult_t hc
      have hk1 : (k + 1#32).toNat = k.toNat + 1 := p2_add1 hklt lim.isLt
      exact hstep J k hklt hinv fun hinv' => ih (k + 1#32)
        (hk1 ▸ Nat.sub_lt_sub_left hklt (Nat.lt_succ_self _)) ⟨hk1 ▸ hklt, hk1 ▸ hinv'⟩)
private theorem wp_join_i64_same {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[i64]] → Blocks Val Cont rs [[i64]]}
    {entry : Tup Cont [[i64]] → Expr Val Cont rs}
    (hb : ∀ (J : Cont [i64]) (v : BitVec 64),
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m)
    (he : ∀ J : Cont [i64], (∀ v, J (v, ()) m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i64]]) bodies entry) m :=
  wp_join_state (ts := [i64]) (fun v : BitVec 64 => (v, ())) (fun _ m' => m = m')
    (fun J v _ hm => hm ▸ hb J v) (fun J hJ => he J fun v => hJ v m rfl)

/-! ## 2. WP Proof for `ev_copy_bytes` -/

public theorem ev_copy_bytes_wp (Γ : Env) :
    ∀ xs m Q X, evCopyBytesSpec xs m Q X → Func.wp Γ ev_copy_bytes_body xs m Q X := by
  rintro ⟨dst, src, n, ⟨⟩⟩ mem Q X ⟨ds, ss, R, hm, hnds, hnss, hfit, hQ⟩
  dsimp only [Func.wp, ev_copy_bytes_body]
  have hfit64 : n.toNat < 2 ^ 64 := Nat.lt_trans hfit (by decide)
  refine wp_while_state1 (α := BitVec 64) id (fun i => n.toNat - i.toNat)
    (fun i ml => ∃ ds' : List UInt8, ds'.length = ds.length ∧ i.toNat ≤ n.toNat ∧
      ds'.take i.toNat = ss.take i.toNat ∧ (bytes dst ds' ⋆ bytes src ss ⋆ R) ml)
    (fun _ hJ => head_wp_jump rfl rfl (hJ 0#64 mem ⟨ds, rfl, Nat.zero_le _, rfl, hm⟩))
    (fun _ i ml ⟨ds', hdl, hle, htk, hml⟩ ih => by
      rw [Blocks.get_here]
      refine head_wp_cmp_ult (va := i) (vb := n) rfl rfl <|
        head_wp_jnz (vc := i.ult n) rfl (fun hc => ?_) fun hc => ?_
      · have hilt : i.toNat < n.toNat := p2_ult_t hc
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := p2_add1 hilt hfit64
        have hiss : i.toNat < ss.length := hnss ▸ hilt
        have hids : i.toNat < ds'.length := hdl.symm ▸ hnds ▸ hilt
        have hld : loadVal ml i8 (src + i) = some (BitVec.ofNat 8 (ss[i.toNat]'hiss).toNat) :=
          (congrArg (src + ·) (by simp) : src + i = src + BitVec.ofNat 64 i.toNat) ▸
            load_bytes_at hiss (Nat.le_of_lt (hnss ▸ hfit64))
              (by rw [sep_comm (bytes dst ds'), sep_assoc] at hml; exact hml)
        have hst := store_bytes_at (ss[i.toNat]'hiss) hids
          (Nat.le_of_lt (hdl.symm ▸ hnds ▸ hfit64)) (by rw [sep_assoc] at hml; exact hml)
        refine head_wp_add (va := dst) (vb := i) rfl rfl <| head_wp_add (va := src) (vb := i)
          rfl rfl <| head_wp_load rfl hld <| head_wp_store rfl (congrArg (dst + ·) (by simp)) hst
          fun m' hm' => head_wp_add (va := i) (vb := 1#64) rfl rfl <| head_wp_jump rfl rfl
            (ih (i + 1#64) m' (hi1 ▸ Nat.sub_lt_sub_left hilt (Nat.lt_succ_self _))
              ⟨ds'.set i.toNat (ss[i.toNat]'hiss), by rw [List.length_set]; exact hdl, hi1 ▸ hilt,
                ?_, by rw [sep_assoc]; exact hm'⟩)
        rw [hi1]; apply List.ext_getElem?; intro j; by_cases hj : j < i.toNat + 1
        · rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj]
          by_cases hji : j = i.toNat
          · subst hji; rw [List.getElem?_set_self hids, List.getElem?_eq_getElem hiss]
          · have hjlt : j < i.toNat := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hji
            rw [List.getElem?_set_ne (Nat.ne_of_gt hjlt)]
            have h := congrArg (·[j]?) htk
            rwa [List.getElem?_take_of_lt hjlt, List.getElem?_take_of_lt hjlt] at h
        · simp only [List.getElem?_take, hj, ↓reduceIte]
      · have hds_eq : ds' = ss := by
          rw [← List.take_length (l := ds'), ← List.take_length (l := ss), hdl, ← hnds, ← hnss,
            ← Nat.le_antisymm hle (p2_ult_f hc)]; exact htk
        exact head_wp_ret rfl (hQ ml (hds_eq ▸ hml)))

/-! ## 3. WP Proof for `ev_validate_bvp1` (Composing with `bvValidateSpec`) -/

public theorem ev_validate_bvp1_wp (Γ : Env)
    (hVal : Γ.Has "bv_validate" bvValidateSpec) (hRd : Γ.Has "ev_rd32" evRd32Spec) :
    ∀ xs m Q X, evValidateBvp1Spec xs m Q X → Func.wp Γ ev_validate_bvp1_body xs m Q X := by
  rintro ⟨progPtr, progLen, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hplen, hlen, hQ⟩
  dsimp only [Func.wp, ev_validate_bvp1_body]
  have hfalse : Q (false, ()) mem := hQ false (fun h => by cases h)
  refine head_wp_call rfl <| hVal (progPtr, progLen, ()) mem _ X ⟨bs, R, hplen, hm, fun r hr =>
    head_wp_jnz (vc := r) rfl (fun hrt => ?_) fun _ => head_wp_ret rfl hfalse⟩
  have ⟨_, _, hvalid⟩ := hr.mp hrt; have htot := hvalid.total_len; have hge32 := hvalid.len_ge
  let nv := u32At bs 2; let nn := u32At bs 3; let nc := u32At bs 4
  have hnv_n := bv32_u32At_toNat bs 2; have hnn_n := bv32_u32At_toNat bs 3
  have hnv_lt := u32At_lt bs 2; have hnc_lt := u32At_lt bs 4
  have hf32 : ∀ d < 8, 4 * d + 4 ≤ bs.length := fun d hd =>
    (Nat.mul_succ 4 d).symm ▸ Nat.le_trans (Nat.mul_le_mul_left 4 hd) hge32
  refine wp_ev_rd32_at (off := 2) hRd rfl rfl hm rfl (hf32 2 (by decide)) hlen <|
    wp_ev_rd32_at (off := 3) hRd rfl rfl hm rfl (hf32 3 (by decide)) hlen <|
    wp_ev_rd32_at (off := 4) hRd rfl rfl hm rfl (hf32 4 (by decide)) hlen ?_
  refine wp_u32_for_pure (fun k => ∀ j < k, u32At bs (8 + 2 * j + 1) ≤ 64)
    (fun _ h => by cases h) (fun _ k hklt hvars ih => by
      have hklt' : k.toNat < nv := by rwa [hnv_n] at hklt
      exact wp_vars_rd32_1 hRd hm (p2_var_fit htot hklt').2 hlen <|
        wp_ugt_ret_false (va := BitVec.ofNat 32 _) (vb := 64#32) rfl rfl hfalse fun hle64 =>
        head_wp_add (va := k) (vb := 1#32) rfl rfl <| head_wp_jump rfl rfl
          (ih (p2_step_all hvars (by rwa [bv32_u32At_toNat] at hle64))))
    fun hvars => ?_
  refine wp_vars_base <| head_wp_zext (va := BitVec.ofNat 32 nc) rfl (by decide) <|
    head_wp_add (va := 8#64 + ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)))
      (vb := (BitVec.ofNat 32 nc).setWidth 64) rfl rfl ?_
  let nw := 8#64 + ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)) +
    (BitVec.ofNat 32 nc).setWidth 64
  refine wp_u32_for_pure (fun i => ∀ j < i, u32At bs (nodesOff nv nc + 5 * j) < opEq →
      u32At bs (nodesOff nv nc + 5 * j + 1) ≤ 64) (fun _ h => by cases h)
    (fun _ i hilt hnds ih2 => by
      have hilt' : i.toNat < nn := by rwa [hnn_n] at hilt
      have ⟨hb0, hb1⟩ := p2_node_idx_bv (i := i) hnv_lt hnc_lt
      have ⟨hf0, hf1⟩ := p2_node_fit htot hilt'
      refine head_wp_zext (va := i) rfl (by decide) <| head_wp_mul (va := i.setWidth 64)
        (vb := 5#64) rfl rfl <| head_wp_add (va := nw) (vb := i.setWidth 64 * 5#64) rfl rfl <|
        wp_ev_rd32_at hRd rfl rfl hm hb0 hf0 hlen <| head_wp_add (va := nw + i.setWidth 64 * 5#64)
        (vb := 1#64) rfl rfl <| wp_ev_rd32_at hRd rfl rfl hm hb1 hf1 hlen ?_
      exact wp_join0 (fun m1 => mem = m1 ∧ (u32At bs (nodesOff nv nc + 5 * i.toNat) < opEq →
          u32At bs (nodesOff nv nc + 5 * i.toNat + 1) ≤ 64))
        (fun _ m1 ⟨hm1, hstep⟩ => by
          subst hm1; rw [Blocks.get_here]
          exact head_wp_add (va := i) (vb := 1#32) rfl rfl <|
            head_wp_jump rfl rfl (ih2 (p2_step_all hnds hstep)))
        fun _ hJc => head_wp_cmp_ult (va := BitVec.ofNat 32 _) (vb := 22#32) rfl rfl <|
          head_wp_jnz (vc := (BitVec.ofNat 32 _).ult 22#32) rfl
            (fun _ => wp_ugt_ret_false (va := BitVec.ofNat 32 _) (vb := 64#32) rfl rfl hfalse
              fun hw64 => head_wp_jump rfl rfl (hJc mem ⟨rfl, fun _ => by
                rwa [bv32_u32At_toNat] at hw64⟩))
            fun hge => head_wp_jump rfl rfl (hJc mem ⟨rfl, fun hlt => by
              have h := p2_ult_f hge; rw [bv32_u32At_toNat] at h
              exact absurd hlt (Nat.not_lt.mpr h)⟩))
    fun hnds => head_wp_ret rfl (hQ true fun _ =>
      ⟨hvalid, hnv_n ▸ hvars, fun j hj => hnds j (hnn_n.symm ▸ hj)⟩)

/-! ## 4. WP Proof for `ev_load_bvm1` -/

public theorem ev_load_bvm1_wp (Γ : Env)
    (hRd : Γ.Has "ev_rd32" evRd32Spec) (hMask : Γ.Has "ev_mask64" evMask64Spec) :
    ∀ xs m Q X, evLoadBvm1Spec xs m Q X → Func.wp Γ ev_load_bvm1_body xs m Q X := by
  rintro ⟨progPtr, nVars, modelPtr, modelLen, varValsPtr, ⟨⟩⟩ mem Q X
    ⟨progBs, modelBs, vs0, R, hm, hvalid, hnv, hmlen, hmfit, hpfit, hvsLen, hQ⟩
  dsimp only [Func.wp, ev_load_bvm1_body]
  have hfalse : ∀ vs' m', vs'.length = vs0.length →
      (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ array (t := i64) varValsPtr vs' ⋆ R) m' →
      Q (false, ()) m' := fun vs' m' hl hm' => hQ false vs' m' hl hm' (fun h => by cases h)
  have hf0 := hfalse vs0 mem rfl hm; have htotP := hvalid.valid.total_len
  refine head_wp_cmp_eq (va := modelPtr) (vb := 0#64) rfl rfl <|
    head_wp_jnz (vc := modelPtr == 0#64) rfl (fun _ => head_wp_ret rfl hf0) fun _ =>
    head_wp_cmp_ult (va := modelLen) (vb := 16#64) rfl rfl <|
    head_wp_jnz (vc := modelLen.ult 16#64) rfl (fun _ => head_wp_ret rfl hf0) fun hge16b =>
    head_wp_and (va := modelLen) (vb := 3#64) rfl rfl <| wp_ne_ret_false (va := modelLen &&& 3#64)
    (vb := 0#64) rfl rfl hf0 fun _ => head_wp_sub (va := 18446744073709551615#64) (vb := modelPtr)
    rfl rfl <| wp_ugt_ret_false (va := modelLen) (vb := 18446744073709551615#64 - modelPtr) rfl rfl
    hf0 fun _ => ?_
  have hge16 : 16 ≤ modelBs.length := by have h := p2_ult_f hge16b; rwa [hmlen] at h
  have hmf : ∀ d < 4, 4 * d + 4 ≤ modelBs.length := fun d hd =>
    (Nat.mul_succ 4 d).symm ▸ Nat.le_trans (Nat.mul_le_mul_left 4 hd) hge16
  refine wp_ev_rd32_at (off := 0) hRd rfl rfl (p2_sep_p4_2 hm) rfl (hmf 0 (by decide)) hmfit <|
    wp_ne_ret_false (va := BitVec.ofNat 32 _) (vb := 827151938#32) rfl rfl hf0 fun _ =>
    wp_ev_rd32_at (off := 1) hRd rfl rfl (p2_sep_p4_2 hm) rfl (hmf 1 (by decide)) hmfit <|
    wp_ne_ret_false (va := BitVec.ofNat 32 _) (vb := 1#32) rfl rfl hf0 fun _ =>
    wp_ev_rd32_at (off := 2) hRd rfl rfl (p2_sep_p4_2 hm) rfl (hmf 2 (by decide)) hmfit <|
    wp_ne_ret_false (va := BitVec.ofNat 32 _) (vb := nVars) rfl rfl hf0 fun _ =>
    wp_ev_rd32_at (off := 3) hRd rfl rfl (p2_sep_p4_2 hm) rfl (hmf 3 (by decide)) hmfit ?_
  let tw := u32At modelBs 3; let totBv : BitVec 64 := 4#64 + (BitVec.ofNat 32 tw).setWidth 64
  have htw_lt : tw < 2 ^ 32 := u32At_lt modelBs 3
  have h4tw64 : 4 + tw < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left htw_lt 4) (by decide)
  refine head_wp_zext (va := BitVec.ofNat 32 tw) rfl (by decide) <| head_wp_add (va := 4#64)
    (vb := (BitVec.ofNat 32 tw).setWidth 64) rfl rfl <| head_wp_sext (va := 2#32) rfl (by decide) <|
    head_wp_shl_imm (va := totBv) rfl rfl <| wp_ne_ret_false (va := totBv <<< (2 : Nat))
    (vb := modelLen) rfl rfl hf0 fun hmlEq => ?_
  have hmlen_eq : 4 * (4 + tw) = modelBs.length := bvm1_tot_words_len htw_lt hmlen hmlEq
  refine wp_while_state (ts := [i64, i32]) (α := BitVec 64 × BitVec 32)
    (fun st => (st.1, st.2, ())) (fun st => nVars.toNat - st.2.toNat)
    (fun st ml => ∃ vs' : List (BitVec 64), vs'.length = vs0.length ∧ st.2.toNat ≤ nVars.toNat ∧
      st.1.toNat ≤ 4 + tw ∧ (∀ j < st.2.toNat,
        (vs'.getD j 0#64) &&& mask64 (u32At progBs (8 + 2 * j + 1)) = vs'.getD j 0#64) ∧
      (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ array (t := i64) varValsPtr vs' ⋆ R) ml)
    (fun _ hJ => head_wp_jump rfl rfl (hJ (4#64, 0#32) mem ⟨vs0, rfl, Nat.zero_le _,
      Nat.le_add_right 4 tw, fun _ h => absurd h (Nat.not_lt_zero _), hm⟩))
    (fun _ ⟨pos, k⟩ ml ⟨vs', hvsl, hkle, hposle, hmasked, hml⟩ ih => by
      rw [Blocks.get_here]
      refine head_wp_cmp_ult (va := k) (vb := nVars) rfl rfl <|
        head_wp_jnz (vc := k.ult nVars) rfl (fun hc => ?_) fun hc => ?_
      · have hklt : k.toNat < nVars.toNat := p2_ult_t hc
        have hklt_p : k.toNat < u32At progBs 2 := hnv ▸ hklt
        have hklt_vs : k.toNat < vs'.length := hvsl.symm ▸ hvsLen.symm ▸ hklt
        have hk1 : (k + 1#32).toNat = k.toNat + 1 := p2_add1 hklt nVars.isLt
        let vw := u32At progBs (8 + 2 * k.toNat + 1)
        have hvw_le64 : vw ≤ 64 := hvalid.vars_le64 k.toNat hklt_p
        let nwBv : BitVec 64 := ((BitVec.ofNat 32 vw).setWidth 64 + 31#64) >>> (5 : Nat)
        have hnw_le2 : nwBv.toNat ≤ 2 := by
          rw [show nwBv.toNat = (vw + 31) / 32 from bvm1_nw_toNat hvw_le64]
          exact Nat.div_le_div_right (c := 32) (Nat.add_le_add_right hvw_le64 31)
        have hpos_add : (pos + nwBv).toNat = pos.toNat + nwBv.toNat := by
          have hlt := Nat.add_lt_add_right (Nat.add_lt_add_left htw_lt 4) 2
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hposle hnw_le2)
            (Nat.lt_of_lt_of_le hlt (by decide)))]
        refine wp_vars_rd32_1 hRd (p2_sep_p4_1 hml) (p2_var_fit htotP hklt_p).2 hpfit <|
          head_wp_zext (va := BitVec.ofNat 32 vw) rfl (by decide) <|
          head_wp_add (va := (BitVec.ofNat 32 vw).setWidth 64) (vb := 31#64) rfl rfl <|
          head_wp_sext (va := 5#32) rfl (by decide) <| head_wp_lshr_imm
          (va := (BitVec.ofNat 32 vw).setWidth 64 + 31#64) rfl rfl <| head_wp_add (va := pos)
          (vb := nwBv) rfl rfl <| head_wp_zext (va := BitVec.ofNat 32 tw) rfl (by decide) <|
          head_wp_add (va := 4#64) (vb := (BitVec.ofNat 32 tw).setWidth 64) rfl rfl <|
          wp_ugt_ret_false (va := pos + nwBv) (vb := totBv) rfl rfl (hfalse vs' ml hvsl hml)
            fun hpos_ok => ?_
        have hpos_nw : pos.toNat + nwBv.toNat ≤ 4 + tw := by
          rwa [hpos_add, bvm1_tot_nat htw_lt] at hpos_ok
        refine wp_join_i64_same (fun _ v1 => by
            rw [Blocks.get_here]
            refine wp_join_i64_same (fun _ v2 => by
                rw [Blocks.get_here]
                refine head_wp_zext (va := k) rfl (by decide) <| head_wp_mul (va := k.setWidth 64)
                  (vb := 8#64) rfl rfl <| head_wp_add (va := varValsPtr)
                  (vb := k.setWidth 64 * 8#64) rfl rfl <| head_wp_call
                  (vs := (BitVec.ofNat 32 vw, ())) rfl <| hMask _ _ _ _ ?_
                dsimp only [evMask64Spec]
                exact head_wp_and (va := v2) (vb := mask64 (BitVec.ofNat 32 vw).toNat) rfl rfl <|
                  head_wp_store rfl (p2_idx64_addr varValsPtr k)
                    (store_array _ (by decide) hklt_vs (p2_sep_p4_3 hml)) fun m' hm' =>
                  head_wp_add (va := pos) (vb := nwBv) rfl rfl <| head_wp_add (va := k) (vb := 1#32)
                  rfl rfl <| head_wp_jump rfl rfl (ih (pos + nwBv, k + 1#32) m'
                    (hk1 ▸ Nat.sub_lt_sub_left hklt (Nat.lt_succ_self _))
                    ⟨vs'.set k.toNat (v2 &&& mask64 (BitVec.ofNat 32 vw).toNat),
                      by rw [List.length_set]; exact hvsl, hk1 ▸ hklt, hpos_add ▸ hpos_nw,
                      hk1 ▸ bvm1_set_masked hklt_vs v2 hmasked,
                      by rw [← sep_assoc _ (_ ⋆ _) R, sep_comm _ (_ ⋆ _)] at hm'; exact hm'⟩))
              fun _ hJ2 => head_wp_cmp_uge (va := nwBv) (vb := 2#64) rfl rfl <|
                head_wp_jnz (vc := (2#64).ule nwBv) rfl (fun h2 => by
                  have hp1_le := Nat.le_trans (Nat.add_le_add_left (p2_ule_t h2) pos.toNat) hpos_nw
                  have hp1 : (pos + 1#64).toNat = pos.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ _) hp1_le)
                        h4tw64)]
                  exact head_wp_add (va := pos) (vb := 1#64) rfl rfl <| wp_ev_rd32_at hRd rfl rfl
                    (p2_sep_p4_2 hml) hp1 (p2_fit4 hmlen_eq hp1_le) hmfit <| head_wp_zext
                    (va := BitVec.ofNat 32 _) rfl (by decide) <| head_wp_sext (va := 32#32) rfl
                    (by decide) <| head_wp_shl_imm (va := (BitVec.ofNat 32 _).setWidth 64) rfl
                    rfl <| head_wp_or (va := v1) (vb := (BitVec.ofNat 32 _).setWidth 64 <<< 32)
                    rfl rfl <| head_wp_jump rfl rfl (hJ2 _))
                fun _ => head_wp_jump rfl rfl (hJ2 v1))
          fun _ hJ1 => head_wp_cmp_uge (va := nwBv) (vb := 1#64) rfl rfl <|
            head_wp_jnz (vc := (1#64).ule nwBv) rfl (fun h1 => wp_ev_rd32_at (off := pos.toNat) hRd
              rfl rfl (p2_sep_p4_2 hml) rfl (p2_fit4 hmlen_eq
                (Nat.le_trans (Nat.add_le_add_left (p2_ule_t h1) pos.toNat) hpos_nw)) hmfit <|
              head_wp_zext (va := BitVec.ofNat 32 _) rfl (by decide) <|
              head_wp_jump rfl rfl (hJ1 _))
            fun _ => head_wp_jump rfl rfl (hJ1 0#64)
      · have hkeq : k.toNat = nVars.toNat := Nat.le_antisymm hkle (p2_ult_f hc)
        have hmaskedAll : ∀ j < u32At progBs 2,
            (vs'.getD j 0#64) &&& mask64 (u32At progBs (8 + 2 * j + 1)) = vs'.getD j 0#64 :=
          hnv ▸ hkeq ▸ hmasked
        refine head_wp_zext (va := BitVec.ofNat 32 tw) rfl (by decide) <| head_wp_add (va := 4#64)
          (vb := (BitVec.ofNat 32 tw).setWidth 64) rfl rfl <| wp_ne_ret_false (va := pos)
          (vb := totBv) rfl rfl (hfalse vs' ml hvsl hml) fun _ => ?_
        refine wp_u32_for_pure (fun i => ∀ p < i, ∀ q < p,
            u32At progBs (8 + 2 * q) = u32At progBs (8 + 2 * p) →
            u32At progBs (8 + 2 * q + 1) = u32At progBs (8 + 2 * p + 1) ∧
            vs'.getD q 0#64 = vs'.getD p 0#64) (fun _ h => by cases h) (fun _ i hilt hdup ih2 => by
          have hilt_p : i.toNat < u32At progBs 2 := hnv ▸ hilt
          have hilt_vs : i.toNat < vs'.length := hvsl.symm ▸ hvsLen.symm ▸ hilt
          refine wp_vars_base (wp_ev_rd32_at hRd rfl rfl (p2_sep_p4_1 hml) (vars_off_bv i).1
            (p2_var_fit htotP hilt_p).1 hpfit <| wp_vars_rd32_1 hRd (p2_sep_p4_1 hml)
            (p2_var_fit htotP hilt_p).2 hpfit ?_)
          exact wp_u32_for_pure (fun j => ∀ q < j,
              u32At progBs (8 + 2 * q) = u32At progBs (8 + 2 * i.toNat) →
              u32At progBs (8 + 2 * q + 1) = u32At progBs (8 + 2 * i.toNat + 1) ∧
              vs'.getD q 0#64 = vs'.getD i.toNat 0#64) (fun _ h => by cases h)
            (fun _ j hjlt hjdup ih3 => by
              have hjlt_p : j.toNat < u32At progBs 2 := Nat.lt_trans hjlt hilt_p
              have hjlt_vs : j.toNat < vs'.length := Nat.lt_trans hjlt hilt_vs
              refine wp_vars_base (wp_ev_rd32_at hRd rfl rfl (p2_sep_p4_1 hml) (vars_off_bv j).1
                (p2_var_fit htotP hjlt_p).1 hpfit ?_)
              exact wp_join0 (fun mJ => ml = mJ ∧
                  (u32At progBs (8 + 2 * j.toNat) = u32At progBs (8 + 2 * i.toNat) →
                    u32At progBs (8 + 2 * j.toNat + 1) = u32At progBs (8 + 2 * i.toNat + 1) ∧
                    vs'.getD j.toNat 0#64 = vs'.getD i.toNat 0#64))
                (fun _ mJ ⟨hmJ, hcur⟩ => by
                  subst hmJ; rw [Blocks.get_here]
                  exact head_wp_add (va := j) (vb := 1#32) rfl rfl <|
                    head_wp_jump rfl rfl (ih3 (p2_step_all hjdup hcur)))
                fun _ hJ4 => head_wp_cmp_eq (va := BitVec.ofNat 32 _) (vb := BitVec.ofNat 32 _)
                  rfl rfl <| head_wp_jnz (vc := BitVec.ofNat 32 _ == BitVec.ofNat 32 _) rfl
                    (fun _ => wp_vars_rd32_1 hRd (p2_sep_p4_1 hml) (p2_var_fit htotP hjlt_p).2
                      hpfit <| wp_ne_ret_false (va := BitVec.ofNat 32 _) (vb := BitVec.ofNat 32 _)
                      rfl rfl (hfalse vs' ml hvsl hml) fun hwEq => wp_idx_load64 (p2_sep_p4_3 hml)
                      hjlt_vs <| wp_idx_load64 (p2_sep_p4_3 hml) hilt_vs <| wp_ne_ret_false
                      (va := vs'.getD j.toNat 0#64) (vb := vs'.getD i.toNat 0#64) rfl rfl
                      (hfalse vs' ml hvsl hml) fun hvEq => head_wp_jump rfl rfl (hJ4 ml ⟨rfl,
                        fun _ => ⟨by have h := congrArg BitVec.toNat hwEq
                                     rwa [bv32_u32At_toNat, bv32_u32At_toNat] at h, hvEq⟩⟩))
                    fun hne => head_wp_jump rfl rfl (hJ4 ml ⟨rfl, fun heq => by
                      rw [heq, beq_self_eq_true] at hne; cases hne⟩))
            fun hjdup => head_wp_add (va := i) (vb := 1#32) rfl rfl <|
              head_wp_jump rfl rfl (ih2 (p2_step_all hdup hjdup)))
          fun hdup => head_wp_ret rfl (hQ true vs' ml hvsl hml fun _ =>
            ⟨hvsl.trans (hvsLen.trans hnv), hmaskedAll, hnv ▸ hdup⟩))

end LeanQbe.T.Examples.Bitblast.PropSls
