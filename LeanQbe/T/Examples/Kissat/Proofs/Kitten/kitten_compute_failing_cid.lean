/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2FailCidJ
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.SubExprSyntax
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kitten_compute_failing_cid`
(`Proofs.Kitten.kitten_compute_failing_cid`)

Pure `O(1)` `FC.Head` + `MemLemmas` + `ControlComb` proof.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC.Ext FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Src.Kitten

/-! ## 0. Pure Arithmetic, Separation & `FC.Head` Micro-Kit -/

private theorem kcf_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem kcf_addr4 (b : BitVec 64) {x : BitVec 32} {i : Nat} (hi : x.toNat = i) :
    b + x.setWidth 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * i) := by
  subst hi; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, kcf_z64, show (4#64 : BitVec 64).toNat = 4 from rfl,
    BitVec.toNat_ofNat, Nat.mul_comm]; rfl

private theorem kcf_addr4_s0 (b : BitVec 64) :
    b + (0#32).signExtend 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * 0) := rfl

private theorem kcf_mul2_div2 (n : Nat) : (2 * n) / 2 = n := Nat.mul_div_right n (by decide)
private theorem kcf_mul2_succ_div2 (n : Nat) : (2 * n + 1) / 2 = n := by
  rw [Nat.mul_add_div (by decide : 0 < 2)]; rfl
private theorem kcf_div2_even {n : Nat} (hm : n % 2 = 0) : 2 * (n / 2) = n := by
  have hd := Nat.div_add_mod n 2; rw [hm, Nat.add_zero] at hd; exact hd
private theorem kcf_div2_odd {n : Nat} (hm : n % 2 = 1) : 2 * (n / 2) + 1 = n := by
  have hd := Nat.div_add_mod n 2; rw [hm] at hd; exact hd
private theorem kcf_div2_lt {a b : Nat} (h : a < 2 * b) : a / 2 < b :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (Nat.mul_comm 2 b ▸ h)
private theorem kcf_lt_of_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem kcf_lt1_elim {P : Nat → Prop} (h0 : P 0) :
    ∀ i < (1#32 : BitVec 32).toNat, P i := fun _ hi => Nat.lt_one_iff.mp hi ▸ h0
private theorem kcf_getD {α : Type} {xs : List α} {i : Nat} {d : α} (hi : i < xs.length) :
    xs[i]'hi = xs[i]?.getD d := by rw [List.getElem?_eq_getElem hi, Option.getD_some]
private theorem kcf_getD_set_self {xs : List (BitVec 32)} {i : Nat} {v d : BitVec 32}
    (hi : i < xs.length) : (xs.set i v)[i]?.getD d = v := by rw [List.getElem?_set_self hi]; rfl
private theorem kcf_getD_set_ne {xs : List (BitVec 32)} {i j : Nat} {v d : BitVec 32}
    (hne : i ≠ j) : (xs.set i v)[j]?.getD d = xs[j]?.getD d := by rw [List.getElem?_set_ne hne]

private theorem kcf_lshr1 (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem kcf_add1_32 {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem kcf_sub1_32 {x : BitVec 32} (h : 0 < x.toNat) :
    (x - 1#32).toNat = x.toNat - 1 := by
  have h1 : (1#32 : BitVec 32).toNat ≤ x.toNat := h
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)]; rfl
private theorem kcf_sub1_add1_nat {x : BitVec 32} (h : 0 < x.toNat) :
    (x - 1#32).toNat + 1 = x.toNat := by rw [kcf_sub1_32 h, Nat.sub_add_cancel h]
private theorem kcf_sub1_add1 {x : BitVec 32} (h : 0 < x.toNat) : (x - 1#32) + 1#32 = x :=
  BitVec.eq_of_toNat_eq (by
    rw [kcf_add1_32 (kcf_sub1_add1_nat h ▸ x.isLt), kcf_sub1_add1_nat h])
private theorem kcf_bv32_ne0 {x : BitVec 32} (h : 0 < x.toNat) : x ≠ 0#32 :=
  fun hz => Nat.ne_of_gt h (by rw [hz]; rfl)
private theorem kcf_bv32_pos {x : BitVec 32} (h : x ≠ 0#32) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)
private theorem kcf_bv32_eq0 {x : BitVec 32} (h : x.toNat ≤ 0) : x = 0#32 :=
  BitVec.eq_of_toNat_eq (Nat.le_zero.mp h)
private theorem kcf_bv32_ne_ff {x : BitVec 32} {n : Nat} (hx : x.toNat < n)
    (hn : n ≤ (0xFFFFFFFF#32 : BitVec 32).toNat) : x ≠ 0xFFFFFFFF#32 :=
  fun h => Nat.lt_irrefl _ (h ▸ Nat.lt_of_lt_of_le hx hn)

private theorem kcf_tidx_add1 {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {tidx' : BitVec 32} (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (ht : tidx'.toNat < ks.trl_end.toNat) : (tidx' + 1#32).toNat = tidx'.toNat + 1 :=
  kcf_add1_32 (Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.succ_le_of_lt ht)
      (Nat.le_trans hinv.assign.trl_end_le (kittenInv_clauses_at hE hinv hmv).nv_le))
    (Nat.lt_of_le_of_lt (kittenSub_effV_bounds hE).2.1 (by decide)))

private theorem kcf_evalLitVal_xor1 (β : Nat → Bool) (l : Nat) :
    evalLitVal β (l ^^^ 1) = !evalLitVal β l := by
  unfold evalLitVal litVar litSign
  rcases k1_nat_xor1_cases l with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hd : (l + 1) / 2 = l / 2 := by
      rw [← kcf_div2_even h1, kcf_mul2_succ_div2, kcf_mul2_div2]
    have hm : (l + 1) % 2 = 1 := by rw [← kcf_div2_even h1, Nat.mul_add_mod]
    rw [h2, hd, hm, h1]; cases β (l / 2) <;> rfl
  · have hd : (l - 1) / 2 = l / 2 := by
      rw [← kcf_div2_odd h1, Nat.add_sub_cancel, kcf_mul2_div2, kcf_mul2_succ_div2]
    have hm : (l - 1) % 2 = 0 := by
      rw [← kcf_div2_odd h1, Nat.add_sub_cancel, Nat.mul_mod_right]
    rw [h2, hd, hm, h1]; cases β (l / 2) <;> rfl

private theorem kcf_xor1_of_same_div2 {a b : Nat} (hdiv : a / 2 = b / 2) (hne : a ≠ b) :
    a = b ^^^ 1 := by
  rcases k1_nat_xor1_cases b with ⟨hb, hx⟩ | ⟨hb, hx⟩
  · rcases Nat.mod_two_eq_zero_or_one a with ha | ha
    · exact absurd (by rw [← kcf_div2_even ha, hdiv, kcf_div2_even hb]) hne
    · rw [hx, ← kcf_div2_odd ha, hdiv, kcf_div2_even hb]
  · rcases Nat.mod_two_eq_zero_or_one a with ha | ha
    · rw [hx, ← kcf_div2_even ha, hdiv, ← kcf_div2_odd hb, Nat.add_sub_cancel, kcf_mul2_succ_div2]
    · exact absurd (by rw [← kcf_div2_odd ha, hdiv, kcf_div2_odd hb]) hne

private theorem kcf_pos_of_true {ks : KittenState} {fls : List (BitVec 32)} {k : Nat}
    (h : KcfPos ks fls k = true) :
    (fls[(ks.trl[k]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
    0 < (ks.lvlArr[(ks.trl[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat :=
  let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩

private theorem kcf_pos_true {ks : KittenState} {fls : List (BitVec 32)} {k : Nat}
    (h1 : (fls[(ks.trl[k]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32)
    (h2 : 0 < (ks.lvlArr[(ks.trl[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat) :
    KcfPos ks fls k = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true h1, decide_eq_true h2⟩

private theorem kcf_pos_false {ks : KittenState} {fls : List (BitVec 32)} {k : Nat}
    (h1 : (fls[(ks.trl[k]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) = 0#32) :
    KcfPos ks fls k = false := by
  unfold KcfPos KcfMarked; rw [h1]; rfl

private theorem kcf_marked_true_iff {ks : KittenState} {fls : List (BitVec 32)} {k : Nat} :
    KcfMarked ks fls k = true ↔
      (fls[(ks.trl[k]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 := decide_eq_true_iff
private theorem kcf_sep_r1 {A B C : Mem 64 → Prop} {m : Mem 64} (h : ((A ⋆ B) ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := sep_assoc A B C ▸ h
private theorem kcf_kittenMem_to_k2Cf {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (kittenMem E kPtr ks ⋆ R) m) :
    K2CfMem E kPtr ks R m := by
  rw [kittenMem_eq_analyze] at hm
  exact k2Analyze_to_k2Cf <| kcf_sep_r1 <| kcf_sep_r1 <| kcf_sep_r1 <| kcf_sep_r1 <| kcf_sep_r1 <|
    kcf_sep_r1 <| kcf_sep_r1 <| kcf_sep_r1 <| kcf_sep_r1 <| kcf_sep_r1 hm
private theorem kcf_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; loadVal_frame hm (hl hp)
private theorem kcf_ld_r {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, Q m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  kcf_ld_l (sep_comm P Q ▸ h) hl
private theorem kcf_ld_r4 {A B C D E : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m)
    (hl : ∀ {m1}, E m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  kcf_ld_r h fun h => kcf_ld_r h fun h => kcf_ld_r h fun h => kcf_ld_r h hl
private theorem kcf_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; let ⟨hok, hp'⟩ := hs hp
  ⟨storeOk_frame hm hok, sep_eq_subst hp' (storeMem_frame hm hok v)⟩
private theorem kcf_st_r {P Q Q' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, Q m1 → storeOk m1 t a ∧ Q' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ Q') (storeMem m t a v) :=
  let ⟨hok, h'⟩ := kcf_st_l (sep_comm P Q ▸ h) hs; ⟨hok, sep_comm Q' P ▸ h'⟩
private theorem kcf_st_r4 {A B C D E E' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m)
    (hs : ∀ {m1}, E m1 → storeOk m1 t a ∧ E' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A ⋆ (B ⋆ (C ⋆ (D ⋆ E')))) (storeMem m t a v) :=
  kcf_st_r h fun h => kcf_st_r h fun h => kcf_st_r h fun h => kcf_st_r h hs

section MemOps
variable {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState} {R : Mem 64 → Prop} {m : Mem 64}
private theorem kcf_ld_hdr {i : Nat} (hi : i < (kittenHdrWords ks).length)
    (hm : K2CfMem E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * i)) = some ((kittenHdrWords ks)[i]'hi) :=
  loadVal_array (by decide) hi hm
private theorem kcf_ld_rsn {i : Nat} (hi : i < ks.rsn.length) (hm : K2CfMem E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oRsn) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.rsn[i]'hi) :=
  kcf_ld_r hm fun h => kcf_ld_r h fun h => loadVal_array (by decide) hi h
private theorem kcf_ld_trl {i : Nat} (hi : i < ks.trl.length) (hm : K2CfMem E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oTrl) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.trl[i]'hi) :=
  kcf_ld_r hm fun h => kcf_ld_r h fun h => kcf_ld_r h fun h => loadVal_array (by decide) hi h
private theorem kcf_ld_flags {i : Nat} (hi : i < ks.flags.length) (hm : K2CfMem E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oFlags) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.flags[i]'hi) := kcf_ld_r4 hm fun h => loadVal_array (by decide) hi h
private theorem kcf_ld_clOff {i : Nat} (hi : i < ks.clOff.length) (hm : K2CfMem E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oClOff) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.clOff[i]'hi) :=
  kcf_ld_r4 hm fun h => kcf_ld_r4 h fun h => kcf_ld_r h fun h => loadVal_array (by decide) hi h
private theorem kcf_ld_clSz {i : Nat} (hi : i < ks.clSz.length) (hm : K2CfMem E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oClSz) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.clSz[i]'hi) :=
  kcf_ld_r4 hm fun h => kcf_ld_r4 h fun h => kcf_ld_r h fun h => kcf_ld_r h fun h =>
    loadVal_array (by decide) hi h
private theorem kcf_st_flags {i : Nat} (v : BitVec 32) (hi : i < ks.flags.length)
    (hm : K2CfMem E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oFlags) + BitVec.ofNat 64 (i32.bytes * i)) ∧
      K2CfMem E kPtr { ks with flags := ks.flags.set i v } R
        (storeMem m i32
          (kPtr + BitVec.ofNat 64 (4 * E.oFlags) + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  kcf_st_r4 hm fun h => store_array (t := i32) v (by decide) hi h
private theorem kcf_st_ana {i : Nat} (v : BitVec 32) (hi : i < ks.ana.length)
    (hm : K2CfMem E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oAna) + BitVec.ofNat 64 (i32.bytes * i)) ∧
      K2CfMem E kPtr { ks with ana := ks.ana.set i v } R
        (storeMem m i32
          (kPtr + BitVec.ofNat 64 (4 * E.oAna) + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  kcf_st_r4 hm fun h => kcf_st_r h fun h => store_array (t := i32) v (by decide) hi h
private theorem kcf_st_kl {i : Nat} (v : BitVec 32) (hi : i < ks.kl.length)
    (hm : K2CfMem E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oKl) + BitVec.ofNat 64 (i32.bytes * i)) ∧
      K2CfMem E kPtr { ks with kl := ks.kl.set i v } R
        (storeMem m i32
          (kPtr + BitVec.ofNat 64 (4 * E.oKl) + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  kcf_st_r4 hm fun h => kcf_st_r h fun h => kcf_st_r h fun h =>
    store_array (t := i32) v (by decide) hi h
end MemOps

section HeadComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
private theorem kcf_wp_addr4 {base : BitVec 64} {idx : Arg Val i32} {i : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs} (hi : idx.val.toNat = i)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (i32.bytes * i), ())) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    kcf_addr4 base hi ▸ hk
private theorem kcf_wp_addr4_s0 {base : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (i32.bytes * 0), ())) m) :
    wp Γ Q X (.let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ k) m :=
  head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    kcf_addr4_s0 base ▸ hk
private theorem kcf_wp_st_m {a : BitVec 64} {v : Arg Val i32} {vv : BitVec 32}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs} (hv : v.val = vv)
    (hs : storeOk m i32 a ∧ P (storeMem m i32 a vv)) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var a) k) m := ⟨hs.1, hk _ (hv ▸ hs.2)⟩
private theorem kcf_wp_ld32 {base : BitVec 64} {idx : Arg Val i32} {i : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) = some v)
    (hi : idx.val.toNat = i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ fun p3 => .load i32 (.var p3.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load (kcf_addr4 base hi) hl hk
private theorem kcf_wp_ptr_step {base res : BitVec 64} {idx : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (heq : base + idx.val.setWidth 64 * 4#64 = res) (hk : wp Γ Q X (k (res, ())) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <| heq ▸ hk
private theorem kcf_wp_ptr_add {base res : BitVec 64} {a b : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (heq : base + (a.val + b.val).setWidth 64 * 4#64 = res) (hk : wp Γ Q X (k (res, ())) m) :
    wp Γ Q X (.let_ ⟨.add i32, (a, b, ())⟩ fun p0 =>
      .let_ ⟨.zext 32 64, (.var p0.1, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ k) m :=
  head_wp_add rfl rfl <| kcf_wp_ptr_step heq hk
private theorem kcf_wp_ptr_lin {base res : BitVec 64} {c a b : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (heq : base + (c.val + a.val * b.val).setWidth 64 * 4#64 = res)
    (hk : wp Γ Q X (k (res, ())) m) :
    wp Γ Q X (.let_ ⟨.mul i32, (a, b, ())⟩ fun pm =>
      .let_ ⟨.add i32, (c, .var pm.1, ())⟩ fun pa =>
      .let_ ⟨.zext 32 64, (.var pa.1, ())⟩ fun pz =>
      .let_ ⟨.mul i64, (.var pz.1, .imm 4, ())⟩ fun p4 =>
      .let_ ⟨.add i64, (.var base, .var p4.1, ())⟩ k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| kcf_wp_ptr_step heq hk
private theorem kcf_wp_ptr_cloff {base res : BitVec 64} {mv mc : BitVec 32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (heq : base + (32#32 + 12#32 * mv + (mv >>> (1 : Nat)) + (mc <<< (2 : Nat))).setWidth 64 *
      4#64 = res) (hk : wp Γ Q X (k (res, ())) m) :
    wp Γ Q X (.let_ ⟨.mul i32, (.imm 12, .var mv, ())⟩ fun p0 =>
      .let_ ⟨.add i32, (.imm 32, .var p0.1, ())⟩ fun p1 =>
      .let_ ⟨.lshr i32, (.var mv, .imm 1, ())⟩ fun p2 =>
      .let_ ⟨.add i32, (.var p1.1, .var p2.1, ())⟩ fun p3 =>
      .let_ ⟨.shl i32, (.var mc, .imm 2, ())⟩ fun p4 =>
      .let_ ⟨.add i32, (.var p3.1, .var p4.1, ())⟩ fun p5 =>
      .let_ ⟨.zext 32 64, (.var p5.1, ())⟩ fun p6 =>
      .let_ ⟨.mul i64, (.var p6.1, .imm 4, ())⟩ fun p7 =>
      .let_ ⟨.add i64, (.var base, .var p7.1, ())⟩ k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_lshr_imm (c := 1) rfl (by decide) <|
  head_wp_add rfl rfl <| head_wp_shl_imm (c := 2) rfl (by decide) <| head_wp_add rfl rfl <|
  kcf_wp_ptr_step heq hk
private theorem kcf_wp_ptr_mul_step {base res : BitVec 64} {a b : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (heq : base + (a.val * b.val).setWidth 64 * 4#64 = res) (hk : wp Γ Q X (k (res, ())) m) :
    wp Γ Q X (.let_ ⟨.mul i32, (a, b, ())⟩ fun pm =>
      .let_ ⟨.zext 32 64, (.var pm.1, ())⟩ fun pz =>
      .let_ ⟨.mul i64, (.var pz.1, .imm 4, ())⟩ fun p4 =>
      .let_ ⟨.add i64, (.var base, .var p4.1, ())⟩ k) m :=
  head_wp_mul rfl rfl <| kcf_wp_ptr_step heq hk
private theorem kcf_jnz_eq {a b : Arg Val i32} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem kcf_jnz_ne {a b : Arg Val i32} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i32 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem kcf_jnz_ugt {a b : Arg Val i32} {e₁ e₂ : Expr Val Cont rs}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
end HeadComb

/-! ## 1. Pure Soundness Preservation Helpers -/

private theorem kcf_fal_mono {kl0 kl' : List (BitVec 32)} {nkl0 nkl' : BitVec 32} {effV : Nat}
    {β : Nat → Bool}
    (hkl0_len : kl0.length = effV) (hkl'_len : kl'.length = effV)
    (hnk_le0 : nkl0.toNat ≤ effV) (hnk_le' : nkl'.toNat ≤ effV)
    (hkl_mono_n : nkl0.toNat ≤ nkl'.toNat) (hkl_mono : ∀ i < nkl0.toNat, kl'[i]? = kl0[i]?)
    (hfal' : ∀ l ∈ (kl'.take nkl'.toNat).map BitVec.toNat, evalLitVal β l = false) :
    ∀ l ∈ (kl0.take nkl0.toNat).map BitVec.toNat, evalLitVal β l = false := by
  intro l hl; apply hfal'; rw [List.mem_map] at hl ⊢
  obtain ⟨x, hx, rfl⟩ := hl; rw [List.mem_take_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hi0 := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hi_k0 : i < kl0.length := hkl0_len.symm ▸ Nat.lt_of_lt_of_le hi0 hnk_le0
  have hi_k' : i < kl'.length :=
    hkl'_len.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi0 hkl_mono_n) hnk_le'
  have heq := Option.some.inj
    ((List.getElem?_eq_getElem hi_k').symm.trans ((hkl_mono i hi0).trans
      (List.getElem?_eq_getElem hi_k0)))
  refine ⟨kl'[i]'hi_k', List.mem_take_iff_getElem.mpr
    ⟨i, Nat.lt_min.mpr ⟨Nat.lt_of_lt_of_le hi0 hkl_mono_n, hi_k'⟩, rfl⟩, by rw [heq]⟩

section PureSound
variable {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}

private theorem kcf_sound_init {fls0 kl0 : List (BitVec 32)} {failed : BitVec 32} {j_fv : Nat}
    (hE : E.Valid) (hf_lt : failed.toNat < 2 * ks.nv.toNat) (hj_lt : j_fv < ks.trl_end.toNat)
    (hj_eq : (ks.trl[j_fv]?.getD 0#32).toNat = failed.toNat ^^^ 1)
    (hkl0_len : kl0.length = E.effV) (hkl0 : kl0[0]? = some (failed ^^^ 1#32))
    (hfl0_fv : (fls0[failed.toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32) :
    KcfSoundInv P ks ks.trl_end fls0 kl0 1#32 := by
  have h0_eff : 0 < E.effV := Nat.lt_of_lt_of_le (by decide) (kittenSub_effV_bounds hE).1
  intro β _ hfal
  have h0 : 0 < kl0.length := hkl0_len.symm ▸ h0_eff
  have hmem : (failed.toNat ^^^ 1) ∈ (kl0.take (1#32 : BitVec 32).toNat).map BitVec.toNat := by
    rw [List.mem_map]
    refine ⟨failed ^^^ 1#32, List.mem_iff_getElem.mpr ⟨0, ?_, ?_⟩, (k1_bv32_xor1_lt hf_lt).1⟩
    · rw [List.length_take, hkl0_len]; exact Nat.lt_min.mpr ⟨by decide, h0_eff⟩
    · rw [List.getElem_take]; exact Option.some.inj ((List.getElem?_eq_getElem h0).symm.trans hkl0)
  refine ⟨j_fv, hj_lt, kcf_marked_true_iff.mpr ?_, by rw [hj_eq]; exact hfal _ hmem⟩
  rw [hj_eq, k1a_xor1_div2]; exact hfl0_fv

private theorem kcf_sound_resolve {fls0 fls' kl0 kl' : List (BitVec 32)}
    {tidx' r nkl0 nkl' : BitVec 32}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (htidx'_lt : tidx'.toNat < ks.trl_end.toNat)
    (hr_eq : ks.rsn[(ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = r)
    (hr_lt : r.toNat < ks.nc.toNat)
    (hnk_le0 : nkl0.toNat ≤ E.effV) (hnk_le' : nkl'.toNat ≤ E.effV)
    (hkl0_len : kl0.length = E.effV) (hkl'_len : kl'.length = E.effV)
    (hkl_mono_n : nkl0.toNat ≤ nkl'.toNat) (hkl_mono : ∀ i < nkl0.toNat, kl'[i]? = kl0[i]?)
    (hfl_mono : ∀ w < ks.nv.toNat, (fls0[w]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      (fls'[w]?.getD 0#32 &&& 2#32) ≠ 0#32)
    (hr_mk : ∀ k < kittenClauseSize ks r.toNat,
      (fls'[(ks.arena[kittenClauseOff ks r.toNat + k]?.getD 0#32).toNat / 2]?.getD 0#32 &&&
        2#32) ≠ 0#32)
    (hsnd : KcfSoundInv P ks (tidx' + 1#32) fls0 kl0 nkl0) :
    KcfSoundInv P ks tidx' fls' kl' nkl' := by
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  have ht1 := kcf_tidx_add1 hE hinv hmv htidx'_lt
  intro β hP hfal'
  obtain ⟨j, hj_lt, hmk0, heval_j⟩ :=
    hsnd β hP (kcf_fal_mono hkl0_len hkl'_len hnk_le0 hnk_le' hkl_mono_n hkl_mono hfal')
  rw [ht1] at hj_lt
  by_cases hjeq : j = tidx'.toNat
  · subst hjeq
    have hsound_r := (hcl.cl_wf r.toNat hr_lt).2.2.1 β hP
    rw [← clauseEvalVal_iff, clauseEvalVal, List.any_eq_true] at hsound_r
    obtain ⟨x, hx_mem, hx_true⟩ := hsound_r
    have hx_ne : x ≠ (ks.trl[tidx'.toNat]?.getD 0#32).toNat := fun heq => by
      rw [heq, heval_j] at hx_true; cases hx_true
    have hhr := hinv.reasons tidx'.toNat htidx'_lt
    dsimp only at hhr; rw [hr_eq] at hhr
    rcases hhr with hff | ⟨_, _, hres⟩
    · exact absurd hff (kcf_bv32_ne_ff hr_lt
        (Nat.le_trans hcl.nc_le (Nat.le_trans (kittenSub_maxCl_bounds hE).2 (by decide))))
    · obtain ⟨k, hk_lt, hk_eq⟩ := hres x hx_mem hx_ne
      refine ⟨k, hk_lt, kcf_marked_true_iff.mpr ?_,
        by rw [hk_eq, kcf_evalLitVal_xor1, hx_true]; rfl⟩
      unfold kittenClauseLits at hx_mem; rw [List.mem_map] at hx_mem
      obtain ⟨bv, hbv_mem, rfl⟩ := hx_mem; rw [List.mem_take_iff_getElem] at hbv_mem
      obtain ⟨idx, hidx_lt, rfl⟩ := hbv_mem
      have hidx_sz := Nat.lt_of_lt_of_le hidx_lt (Nat.min_le_left _ _)
      have har_lt : kittenClauseOff ks r.toNat + idx < ks.arena.length := hsh.arena_len.symm ▸
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx_sz _)
          (Nat.le_trans (hcl.cl_wf r.toNat hr_lt).1 hcl.alen_le)
      have hmk_idx := hr_mk idx hidx_sz
      rw [← kcf_getD har_lt] at hmk_idx
      rw [hk_eq, k1a_xor1_div2, List.getElem_drop]; exact hmk_idx
  · have hj_lt' := kcf_lt_of_lt_succ_ne hj_lt hjeq
    have hj_trl := hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt (Nat.lt_trans hj_lt' htidx'_lt)
      (hsh.trl_len.symm ▸ Nat.le_trans hinv.assign.trl_end_le hcl.nv_le))
    exact ⟨j, hj_lt', kcf_marked_true_iff.mpr
      (hfl_mono _ (kcf_div2_lt hj_trl) (kcf_marked_true_iff.mp hmk0)), heval_j⟩

private theorem kcf_sound_decision {fls kl kl' : List (BitVec 32)} {tidx' nkl nkl' : BitVec 32}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks) (htidx'_lt : tidx'.toNat < ks.trl_end.toNat)
    (hnkl1' : nkl'.toNat = nkl.toNat + 1) (hnk_le' : nkl'.toNat ≤ E.effV)
    (hkl_len : kl.length = E.effV) (hkl'_len : kl'.length = E.effV)
    (hkl_old : ∀ i < nkl.toNat, kl'[i]? = kl[i]?)
    (hdiv : (kl'[nkl.toNat]?.getD 0#32).toNat / 2 = (ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2)
    (hval2 : ks.vals[(kl'[nkl.toNat]?.getD 0#32).toNat]? = some 2#8)
    (hsnd : KcfSoundInv P ks (tidx' + 1#32) fls kl nkl) :
    KcfSoundInv P ks tidx' fls kl' nkl' := by
  have ht1 := kcf_tidx_add1 hE hinv hmv htidx'_lt
  have hnk_le : nkl.toNat ≤ nkl'.toNat := hnkl1' ▸ Nat.le_succ _
  intro β hP hfal'
  obtain ⟨j, hj_lt, hmk, heval_j⟩ := hsnd β hP
    (kcf_fal_mono hkl_len hkl'_len (Nat.le_trans hnk_le hnk_le') hnk_le' hnk_le hkl_old hfal')
  rw [ht1] at hj_lt
  by_cases hjeq : j = tidx'.toNat
  · subst hjeq; exfalso
    have htl_val1 := (hsync tidx'.toNat htidx'_lt).1
    have hne : (kl'[nkl.toNat]?.getD 0#32).toNat ≠ (ks.trl[tidx'.toNat]?.getD 0#32).toNat := by
      intro heq; rw [heq, htl_val1] at hval2; exact absurd (Option.some.inj hval2) (by decide)
    have hn_lt' : nkl.toNat < nkl'.toNat := hnkl1' ▸ Nat.lt_succ_self _
    have hn_lt : nkl.toNat < kl'.length := hkl'_len.symm ▸ Nat.lt_of_lt_of_le hn_lt' hnk_le'
    have hmem_new : (kl'[nkl.toNat]?.getD 0#32).toNat ∈ (kl'.take nkl'.toNat).map BitVec.toNat := by
      rw [List.mem_map]
      exact ⟨kl'[nkl.toNat]'hn_lt,
        List.mem_take_iff_getElem.mpr ⟨nkl.toNat, Nat.lt_min.mpr ⟨hn_lt', hn_lt⟩, rfl⟩,
        congrArg BitVec.toNat (kcf_getD hn_lt)⟩
    have hfal_new := hfal' _ hmem_new
    rw [kcf_xor1_of_same_div2 hdiv hne, kcf_evalLitVal_xor1, heval_j] at hfal_new; cases hfal_new
  · exact ⟨j, kcf_lt_of_lt_succ_ne hj_lt hjeq, hmk, heval_j⟩
end PureSound

/-! ## 2. Open-Variable Resolution Invariant & Pure Step Lemmas -/

private def kcfState (ks : KittenState) (fls ana kl ar : List (BitVec 32)) : KittenState :=
  { ks with flags := fls, ana := ana, kl := kl, arena := ar }

private def KcfBndInv (E : KittenSub) (ks : KittenState) (na nkl nant tidx : BitVec 32)
    (fls ana kl ar : List (BitVec 32)) : Prop :=
  tidx.toNat ≤ ks.trl_end.toNat ∧ na.toNat ≤ E.effV ∧ nkl.toNat ≤ E.effV ∧ 1 ≤ nkl.toNat ∧
  fls.length = E.effV ∧ ana.length = E.effV ∧ kl.length = E.effV ∧ ar.length = E.acap ∧
  (∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?) ∧ ks.alen.toNat + nant.toNat ≤ E.acap ∧
  (∀ j < nant.toNat, (ar[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat)

private def KcfAnaTrackInv (E : KittenSub) (ks : KittenState) (na : BitVec 32)
    (fls ana : List (BitVec 32)) : Prop :=
  (∀ w, ks.nv.toNat ≤ w → w < E.effV → fls[w]? = ks.flags[w]?) ∧
  (∀ i < na.toNat, (ana[i]?.getD 0#32).toNat < ks.nv.toNat) ∧
  (∀ i < na.toNat, (fls[(ana[i]?.getD 0#32).toNat]?.getD 0#32 &&& 2#32) ≠ 0#32) ∧
  ((ana.take na.toNat).map BitVec.toNat).Nodup ∧
  (∀ w < ks.nv.toNat, (fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32 →
    ∃ i < na.toNat, (ana[i]?.getD 0#32).toNat = w)

private def KcfKlInv (ks : KittenState) (failed opn nkl nant tidx : BitVec 32)
    (fls kl : List (BitVec 32)) : Prop :=
  kl[0]? = some (failed ^^^ 1#32) ∧
  (∀ k < nkl.toNat, (kl[k]?.getD 0#32).toNat < 2 * ks.nv.toNat) ∧
  ((opn ≠ 0#32 ∨ 0 < nant.toNat) → ((kl.take nkl.toNat).map (fun x => x.toNat / 2)).Nodup) ∧
  (∀ i < nkl.toNat, (fls[(kl[i]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32) ∧
  (∀ i < nkl.toNat, (kl[i]?.getD 0#32).toNat / 2 = failed.toNat / 2 ∨
    ks.lvlArr[(kl[i]?.getD 0#32).toNat / 2]?.getD 0#32 = 0#32 ∨
    ∃ p, tidx.toNat ≤ p ∧ p < ks.trl_end.toNat ∧
      (ks.trl[p]?.getD 0#32).toNat / 2 = (kl[i]?.getD 0#32).toNat / 2)

private def KcfCountInv (P : (Nat → Bool) → Prop) (ks : KittenState) (failed : BitVec 32)
    (j_fv : Nat) (opn nkl nant tidx : BitVec 32) (fls kl : List (BitVec 32)) : Prop :=
  (j_fv < tidx.toNat →
    (∀ w < ks.nv.toNat, (fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32 → w = failed.toNat / 2) ∧
    nkl = 1#32 ∧ nant = 0#32 ∧ opn = 1#32) ∧
  (0 < (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat →
    opn.toNat = (List.range tidx.toNat).countP (KcfPos ks fls)) ∧
  (ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32 →
    opn = if j_fv < tidx.toNat then 1#32 else 0#32) ∧
  KcfSoundInv P ks tidx fls kl nkl

private def KcfOpnInv (E : KittenSub) (P : (Nat → Bool) → Prop) (ks : KittenState)
    (failed : BitVec 32) (j_fv : Nat)
    (na opn nkl nant tidx : BitVec 32) (fls ana kl ar : List (BitVec 32)) : Prop :=
  KcfBndInv E ks na nkl nant tidx fls ana kl ar ∧
  KcfAnaTrackInv E ks na fls ana ∧
  KcfKlInv ks failed opn nkl nant tidx fls kl ∧
  KcfCountInv P ks failed j_fv opn nkl nant tidx fls kl

private def KcfOpnTup : Type :=
  ((BitVec 32 × BitVec 32) × (BitVec 32 × BitVec 32 × BitVec 32)) ×
    ((List (BitVec 32) × List (BitVec 32)) × (List (BitVec 32) × List (BitVec 32)))

private theorem kcf_exists_pos_of_countP {n : Nat} {p : Nat → Bool}
    (h : 0 < (List.range n).countP p) : ∃ k < n, p k = true :=
  Classical.byContradiction fun hno =>
    Nat.ne_of_gt h <| List.countP_eq_zero.mpr fun k hk ht =>
      hno ⟨k, List.mem_range.mp hk, ht⟩

section OpnInv
variable {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
  {failed na opn nkl nant tidx : BitVec 32} {j_fv : Nat} {fls ana kl ar : List (BitVec 32)}

private theorem kcf_opn_tidx_le
    (h : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar) :
    tidx.toNat ≤ ks.trl_end.toNat := h.1.1
private theorem kcf_opn_nk_pos
    (h : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar) :
    1 ≤ nkl.toNat := h.1.2.2.2.1
private theorem kcf_opn_fl_len
    (h : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar) :
    fls.length = E.effV := h.1.2.2.2.2.1
private theorem kcf_opn_kl_len
    (h : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar) :
    kl.length = E.effV := h.1.2.2.2.2.2.2.1
private theorem kcf_opn_ar_len
    (h : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar) :
    ar.length = E.acap := h.1.2.2.2.2.2.2.2.1
private theorem kcf_opn_ar_old
    (h : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar) :
    ∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]? := h.1.2.2.2.2.2.2.2.2.1
private theorem kcf_opn_nant_le
    (h : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar) :
    ks.alen.toNat + nant.toNat ≤ E.acap := h.1.2.2.2.2.2.2.2.2.2.1
private theorem kcf_opn_ant_ok
    (h : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar) :
    ∀ j < nant.toNat, (ar[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat :=
  h.1.2.2.2.2.2.2.2.2.2.2

private theorem kcf_opn_exit_entails
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks)
    (hf_lt : failed.toNat < 2 * ks.nv.toNat) (hf_val : ks.vals[failed.toNat]? = some 2#8)
    (hoi : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar)
    (hdone : opn = 0#32 ∨ tidx = 0#32) :
    kittenSemEntails P ((kl.take nkl.toNat).map BitVec.toNat) :=
  let ⟨⟨ht_le, _, _, hnk1, _, _, hkl_l, _⟩, _, ⟨hkl0, _⟩, ⟨_, hopn_p, _, hsnd⟩⟩ := hoi
  kcf_entails_of_exit hE hinv hmv hsync hf_lt hf_val hnk1 ht_le hkl0 hkl_l hopn_p hsnd hdone

private theorem kcf_opn_to_jinv {nant1 : BitVec 32} {ar1 : List (BitVec 32)}
    (ht_sub : (tidx - 1#32).toNat + 1 = tidx.toNat) (hopn_pos : 0 < opn.toNat)
    (har1_len : ar1.length = E.acap) (har1_old : ∀ i < ks.alen.toNat, ar1[i]? = ks.arena[i]?)
    (hnant1_le : ks.alen.toNat + nant1.toNat ≤ E.acap)
    (hant1_ok : ∀ j < nant1.toNat, (ar1[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat)
    (hopn'_pos : 0 < (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat →
      (opn - 1#32).toNat = (List.range (tidx - 1#32).toNat).countP (KcfPos ks fls))
    (hopn'_zero : ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32 → opn - 1#32 = 0#32)
    (hoi : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar) :
    KcfJInv E ks failed (tidx - 1#32) fls kl nkl na (opn - 1#32) nkl nant1 fls ana kl ar1 := by
  rcases hoi with ⟨⟨_, hna, hnk, hnk1, hfl, hana, hkl, _⟩,
    ⟨hfl_t, hana_lt, hana_mk, hana_nd, hseen⟩, ⟨hkl0, hkl_lt, hkl_nd, hkl_mk, hkl_src⟩, _⟩
  have ht'_le_t : (tidx - 1#32).toNat ≤ tidx.toNat := ht_sub ▸ Nat.le_succ _
  exact ⟨hna, hnk, hnk1, hfl, hana, hkl, har1_len, har1_old, hnant1_le, hant1_ok, hfl_t,
    fun _ _ h => h, hana_lt, hana_mk, hana_nd, hseen, hkl0, hkl_lt, Nat.le_refl _,
    fun _ _ => rfl, hkl_nd (Or.inl (kcf_bv32_ne0 hopn_pos)), hkl_mk,
    fun i hi => by
      rcases hkl_src i hi with h1 | h2 | ⟨p, hp1, hp2, hp3⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨p, Nat.le_trans ht'_le_t hp1, hp2, hp3⟩),
    hopn'_pos, hopn'_zero⟩

private theorem kcf_opn_of_jinv {r na' opn' nkl' nant' : BitVec 32}
    {fls' ana' kl' ar' : List (BitVec 32)}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (ht'_add : (tidx - 1#32) + 1#32 = tidx)
    (ht'_lt : (tidx - 1#32).toNat < ks.trl_end.toNat) (ht'_le_jf : (tidx - 1#32).toNat ≤ j_fv)
    (hr_eq : ks.rsn[(ks.trl[(tidx - 1#32).toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = r)
    (hr_lt : r.toNat < ks.nc.toNat)
    (hoi : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar)
    (hji' : KcfJInv E ks failed (tidx - 1#32) fls kl nkl na' opn' nkl' nant' fls' ana' kl' ar')
    (hr_mk : ∀ k < kittenClauseSize ks r.toNat,
      (fls'[(ks.arena[kittenClauseOff ks r.toNat + k]?.getD 0#32).toNat / 2]?.getD 0#32 &&&
        2#32) ≠ 0#32) :
    KcfOpnInv E P ks failed j_fv na' opn' nkl' nant' (tidx - 1#32) fls' ana' kl' ar' := by
  have ⟨⟨_, _, hnk, _, _, _, hkl, _⟩, _, _, ⟨_, _, _, hsnd⟩⟩ := hoi
  exact ⟨⟨Nat.le_of_lt ht'_lt, hji'.hna_le, hji'.hnk_le, hji'.hnk_pos, hji'.hfl_len,
      hji'.hana_len, hji'.hkl_len, hji'.har_len, hji'.har_old, hji'.hnant_le, hji'.hant_ok⟩,
    ⟨hji'.hfl_tail, hji'.hana_lt, hji'.hana_mk, hji'.hana_nd, hji'.hseen⟩,
    ⟨hji'.hkl0, hji'.hkl_lt, fun _ => hji'.hkl_nd, hji'.hkl_mk, hji'.hkl_src⟩,
    ⟨fun hlt => absurd hlt (Nat.not_lt.mpr ht'_le_jf), hji'.hopn_pos,
     fun hf0 => by rw [hji'.hopn_zero hf0]; exact (k1a_ite_f (Nat.not_lt.mpr ht'_le_jf)).symm,
     kcf_sound_resolve hE hinv hmv ht'_lt hr_eq hr_lt hnk hji'.hnk_le hkl hji'.hkl_len
       hji'.hkl_mono_n hji'.hkl_mono hji'.hfl_mono hr_mk (ht'_add.symm ▸ hsnd)⟩⟩

private theorem kcf_opn_res_lvl0_of_opn
    (hj_eq : (ks.trl[j_fv]?.getD 0#32).toNat = failed.toNat ^^^ 1)
    (ht_sub : (tidx - 1#32).toNat + 1 = tidx.toNat) (ht'_le_jf : (tidx - 1#32).toNat ≤ j_fv)
    (hopn_pos : 0 < opn.toNat)
    (hoi : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar)
    (hf0 : ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32) :
    ks.lvlArr[(ks.trl[(tidx - 1#32).toNat]?.getD 0#32).toNat / 2]?.getD 0#32 = 0#32 := by
  have ho0 := hoi.2.2.2.2.2.1 hf0
  have hlt_jf : j_fv < tidx.toNat := Classical.byContradiction fun h => by
    rw [k1a_ite_f h] at ho0; exact kcf_bv32_ne0 hopn_pos ho0
  have hlt_jf' : j_fv < (tidx - 1#32).toNat + 1 := ht_sub ▸ hlt_jf
  have heq_jf := Nat.le_antisymm ht'_le_jf (Nat.le_of_lt_succ hlt_jf')
  rw [heq_jf, hj_eq, k1a_xor1_div2]; exact hf0

private theorem kcf_cleanup_of_opn {Γ : Env} {Q : Post [i32]} {X : XPost}
    {kPtr : BitVec 64} {R : Mem 64 → Prop} {m' : Mem 64}
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks)
    (hoi : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar)
    (hent : kittenSemEntails P ((kl.take nkl.toNat).map BitVec.toNat))
    (hm' : K2CfMem E kPtr (kcfState ks fls ana kl ar) R m')
    (hQ : ∀ cid ks' m', KittenInv E.cap P ks' → KittenTrailSynced ks' →
      kittenTailEq E.cap ks ks' → ks'.nv = ks.nv → ks'.lvl = ks.lvl →
      ks'.nassump = ks.nassump → ks'.assump = ks.assump →
      ks'.incons = ks.incons → ks'.neq = ks.neq →
      (cid = 0xFFFFFFFF#32 ∨ cid.toNat < ks'.nc.toNat) →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (cid, ()) m') :
    wp Γ Q X (kcfCleanupLearnExpr E kPtr na nkl nant ks.nc ks.alen ks.acap) m' := by
  rcases hoi with ⟨⟨_, hna, hnk, hnk1, hfl, hana, hkl, har, har_o, hnant, hant⟩,
    ⟨hfl_t, hana_lt, _, _, hseen⟩, ⟨_, hkl_lt, _⟩, _⟩
  exact kcf_cleanup_learn_wp hAddTicks hE hinv hmv hsync har_o har hna hnk hnk1 hfl hana hkl
    hseen hana_lt hfl_t hnant hant hkl_lt (fun _ => hent) hm' hQ

private theorem kcf_opn_v_not_kl {tidx' v : BitVec 32}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hj_lt : j_fv < ks.trl_end.toNat)
    (hj_eq : (ks.trl[j_fv]?.getD 0#32).toNat = failed.toNat ^^^ 1)
    (ht_sub : tidx'.toNat + 1 = tidx.toNat) (ht'_lt : tidx'.toNat < ks.trl_end.toNat)
    (ht'_lt_jf : tidx'.toNat < j_fv) (hopn_pos : 0 < opn.toNat)
    (hv_eq : v.toNat = (ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2)
    (hoi : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar) :
    v.toNat ∉ (kl.take nkl.toNat).map (fun x => x.toNat / 2) := by
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  rcases hoi with ⟨hb, _, hkl, hct⟩
  have hnot_j : ¬ j_fv < tidx.toNat := Nat.not_lt.mpr (ht_sub ▸ Nat.succ_le_of_lt ht'_lt_jf)
  have hfv_pos : 0 < (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat := by
    by_cases hf0 : ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32
    · have h0 := hct.2.2.1 hf0; rw [k1a_ite_f hnot_j] at h0; exact absurd h0 (kcf_bv32_ne0 hopn_pos)
    · exact kcf_bv32_pos hf0
  obtain ⟨k, hk_lt, hk_pos⟩ := kcf_exists_pos_of_countP (hct.2.1 hfv_pos ▸ hopn_pos)
  have hk_lt' : k < tidx'.toNat + 1 := ht_sub ▸ hk_lt
  have hv_lvl_pos := Nat.lt_of_lt_of_le (kcf_pos_of_true hk_pos).2
    (hinv.assign.trl_lvl_mono k tidx'.toNat (Nat.le_of_lt_succ hk_lt') ht'_lt)
  intro hmem; rw [List.mem_map] at hmem; obtain ⟨x, hx, hxv⟩ := hmem
  rw [List.mem_take_iff_getElem] at hx; obtain ⟨i, hi, rfl⟩ := hx
  have hi_n := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hi_k : i < kl.length := hb.2.2.2.2.2.2.1.symm ▸ Nat.lt_of_lt_of_le hi_n hb.2.2.1
  have hsrc := hkl.2.2.2.2 i hi_n
  rw [← kcf_getD hi_k, hxv, hv_eq] at hsrc
  rcases hsrc with h1 | h2 | ⟨p, hp1, hp2, hp3⟩
  · have hneq := kitten_trl_nodup_var_ne hsh hcl.nv_le hinv.assign ht'_lt hj_lt
      (Nat.ne_of_lt ht'_lt_jf)
    rw [hj_eq, k1a_xor1_div2] at hneq; exact hneq h1
  · rw [h2] at hv_lvl_pos; exact Nat.lt_irrefl 0 hv_lvl_pos
  · exact kitten_trl_nodup_var_ne hsh hcl.nv_le hinv.assign ht'_lt hp2
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le (ht_sub ▸ Nat.lt_succ_self _) hp1)) hp3.symm

private theorem kcf_opn_init_inv
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hf_lt : failed.toNat < 2 * ks.nv.toNat) (hj_lt : j_fv < ks.trl_end.toNat)
    (hj_eq : (ks.trl[j_fv]?.getD 0#32).toNat = failed.toNat ^^^ 1)
    (hfv_fl : (failed >>> (1 : Nat)).toNat < ks.flags.length)
    (h0_ana : 0 < ks.ana.length) (h0_kl : 0 < ks.kl.length) :
    let fls0 := ks.flags.set (failed >>> (1 : Nat)).toNat
      ((ks.flags[(failed >>> (1 : Nat)).toNat]'hfv_fl) ||| 2#32)
    let ana0 := ks.ana.set 0 (failed >>> (1 : Nat))
    let kl0 := ks.kl.set 0 (failed ^^^ 1#32)
    KcfOpnInv E P ks failed j_fv 1#32 1#32 1#32 0#32 ks.trl_end fls0 ana0 kl0 ks.arena := by
  have hev := kittenSub_effV_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hfv_div := kcf_lshr1 failed
  have hfv_lt : (failed >>> (1 : Nat)).toNat < ks.nv.toNat := hfv_div ▸ kcf_div2_lt hf_lt
  have h1_eff : 1 ≤ E.effV := Nat.le_trans (by decide) hev.1
  let fls0 := ks.flags.set (failed >>> (1 : Nat)).toNat
    ((ks.flags[(failed >>> (1 : Nat)).toNat]'hfv_fl) ||| 2#32)
  let ana0 := ks.ana.set 0 (failed >>> (1 : Nat))
  let kl0 := ks.kl.set 0 (failed ^^^ 1#32)
  have hfl0_len : fls0.length = E.effV := by rw [List.length_set, hsh.flags_len]
  have hana0_len : ana0.length = E.effV := by rw [List.length_set, hsh.ana_len]
  have hkl0_len : kl0.length = E.effV := by rw [List.length_set, hsh.kl_len]
  have hfl0_fv : (fls0[failed.toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 := by
    have h := kcf_getD_set_self (v := (ks.flags[(failed >>> (1 : Nat)).toNat]'hfv_fl) ||| 2#32)
      (d := 0#32) hfv_fl
    rw [← hfv_div]; exact h.symm ▸ k1a_fl_or2_and2_nz _
  have hfl0_only : ∀ w < ks.nv.toNat,
      (fls0[w]?.getD 0#32 &&& 2#32) ≠ 0#32 → w = failed.toNat / 2 := fun w hw hnz =>
    Classical.byContradiction fun hwf =>
      (kcf_getD_set_ne (hfv_div ▸ Ne.symm hwf) ▸ hnz) (hcl.flags_clean w hw)
  have hkl0_0 : kl0[0]? = some (failed ^^^ 1#32) := List.getElem?_set_self h0_kl
  have htake1 : ∀ (xs : List (BitVec 32)) (x : BitVec 32), xs.length = E.effV →
      xs[0]? = some x → xs.take 1 = [x] := fun xs x hlen h0 => by
    apply List.ext_getElem
    · rw [List.length_take, hlen, Nat.min_eq_left h1_eff]; rfl
    · intro i hi _
      have hi0 : i = 0 :=
        Nat.lt_one_iff.mp (by rwa [List.length_take, hlen, Nat.min_eq_left h1_eff] at hi)
      subst hi0; rw [List.getElem_take, List.getElem_singleton]
      exact Option.some.inj ((List.getElem?_eq_getElem (hlen.symm ▸ h1_eff)).symm.trans h0)
  have hcp0 := kcf_countP_pos_init hE hinv hmv (fv := failed.toNat / 2)
    ⟨j_fv, hj_lt, by rw [hj_eq, k1a_xor1_div2]⟩
  refine ⟨⟨Nat.le_refl _, h1_eff, h1_eff, Nat.le_refl 1, hfl0_len, hana0_len, hkl0_len,
      hsh.arena_len, fun _ _ => rfl, Nat.add_zero _ ▸ hcl.alen_le,
      fun _ hj => absurd hj (Nat.not_lt_zero _)⟩,
    ⟨fun w hw1 _ => List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hfv_lt hw1)),
      kcf_lt1_elim (by rw [kcf_getD_set_self h0_ana]; exact hfv_lt),
      kcf_lt1_elim (by
        rw [kcf_getD_set_self h0_ana, kcf_getD_set_self hfv_fl]; exact k1a_fl_or2_and2_nz _),
      by change (ana0.take 1).map BitVec.toNat |>.Nodup
         rw [htake1 ana0 _ hana0_len (List.getElem?_set_self h0_ana)]
         exact List.pairwise_singleton _ _,
      fun w hw hnz => ⟨0, by decide, by
        rw [kcf_getD_set_self h0_ana, hfv_div]; exact (hfl0_only w hw hnz).symm⟩⟩,
    ⟨hkl0_0, kcf_lt1_elim (by rw [kcf_getD_set_self h0_kl]; exact (k1_bv32_xor1_lt hf_lt).2),
      fun _ => by
        change ((kl0.take 1).map (fun x => x.toNat / 2)).Nodup
        rw [htake1 kl0 _ hkl0_len hkl0_0]; exact List.pairwise_singleton _ _,
      kcf_lt1_elim (by
        rw [kcf_getD_set_self h0_kl, (k1_bv32_xor1_lt hf_lt).1]
        change (fls0[(failed.toNat ^^^ 1) / 2]?.getD 0#32 &&& 2#32) ≠ 0#32
        rw [k1a_xor1_div2]; exact hfl0_fv),
      kcf_lt1_elim (Or.inl (by
        rw [kcf_getD_set_self h0_kl, (k1_bv32_xor1_lt hf_lt).1]; exact k1a_xor1_div2 _))⟩,
    ⟨fun _ => ⟨hfl0_only, rfl, rfl, rfl⟩,
      fun hpos => (by rw [kcf_getD hfv_fl, hfv_div]; exact hcp0 hpos : _ = 1).symm,
      fun _ => by rw [k1a_ite_t hj_lt],
      kcf_sound_init hE hf_lt hj_lt hj_eq hkl0_len hkl0_0 hfl0_fv⟩⟩

private theorem kcf_opn_skip_inv
    (hf_lt : failed.toNat < 2 * ks.nv.toNat)
    (hj_eq : (ks.trl[j_fv]?.getD 0#32).toNat = failed.toNat ^^^ 1)
    (ht_sub : (tidx - 1#32).toNat + 1 = tidx.toNat)
    (ht'_lt : (tidx - 1#32).toNat < ks.trl_end.toNat)
    (hfl0 : (fls[(ks.trl[(tidx - 1#32).toNat]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) = 0#32)
    (hoi : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar) :
    KcfOpnInv E P ks failed j_fv na opn nkl nant (tidx - 1#32) fls ana kl ar := by
  rcases hoi with ⟨hb, ha, hkl, hct⟩
  have ht'_le_t : (tidx - 1#32).toNat ≤ tidx.toNat := ht_sub ▸ Nat.le_succ _
  refine ⟨⟨Nat.le_of_lt ht'_lt, hb.2⟩, ha,
    ⟨hkl.1, hkl.2.1, hkl.2.2.1, hkl.2.2.2.1, fun i hi => by
      rcases hkl.2.2.2.2 i hi with h1 | h2 | ⟨p, hp1, hp2, hp3⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨p, Nat.le_trans ht'_le_t hp1, hp2, hp3⟩)⟩,
    ⟨fun hlt => hct.1 (Nat.lt_of_lt_of_le hlt ht'_le_t), fun hpos => by
        rw [hct.2.1 hpos, ← ht_sub, List.range_succ, List.countP_append, List.countP_singleton,
          kcf_pos_false hfl0]; rfl,
      fun hf0 => by
        rw [hct.2.2.1 hf0]
        have hne_jfv : (tidx - 1#32).toNat ≠ j_fv := fun heq => by
          have hne0 := hkl.2.2.2.1 0 hb.2.2.2.1
          rw [hkl.1, Option.getD_some, (k1_bv32_xor1_lt hf_lt).1] at hne0
          change (fls[(failed.toNat ^^^ 1) / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 at hne0
          rw [k1a_xor1_div2] at hne0; rw [heq, hj_eq, k1a_xor1_div2] at hfl0; exact hne0 hfl0
        by_cases h1 : j_fv < (tidx - 1#32).toNat
        · rw [k1a_ite_t h1, k1a_ite_t (Nat.lt_of_lt_of_le h1 ht'_le_t)]
        · rw [k1a_ite_f h1, k1a_ite_f (fun h2 => h1 (kcf_lt_of_lt_succ_ne (ht_sub ▸ h2)
            (Ne.symm hne_jfv)))]
      , fun β hP hfal => by
        obtain ⟨j, hj_lt', hmkj, hevj⟩ := hct.2.2.2 β hP hfal
        by_cases hje : j = (tidx - 1#32).toNat
        · subst hje; exact absurd hfl0 (kcf_marked_true_iff.mp hmkj)
        · exact ⟨j, kcf_lt_of_lt_succ_ne (ht_sub ▸ hj_lt') hje, hmkj, hevj⟩⟩⟩

private theorem kcf_opn_count_dec
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hj_lt : j_fv < ks.trl_end.toNat)
    (hj_eq : (ks.trl[j_fv]?.getD 0#32).toNat = failed.toNat ^^^ 1)
    (ht_sub : (tidx - 1#32).toNat + 1 = tidx.toNat)
    (ht'_lt : (tidx - 1#32).toNat < ks.trl_end.toNat) (hopn_pos : 0 < opn.toNat)
    (hv_lt : (ks.trl[(tidx - 1#32).toNat]?.getD 0#32).toNat / 2 < ks.nv.toNat)
    (hfl_nz : (fls[(ks.trl[(tidx - 1#32).toNat]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32)
    (hoi : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar) :
    (tidx - 1#32).toNat ≤ j_fv ∧
    (0 < (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat →
      (opn - 1#32).toNat = (List.range (tidx - 1#32).toNat).countP (KcfPos ks fls)) ∧
    (ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32 → opn - 1#32 = 0#32) := by
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  rcases hoi with ⟨_, _, _, hct⟩
  refine ⟨Nat.le_of_not_lt fun hgt => by
      have hvar_eq := (hct.1 (Nat.lt_trans hgt (ht_sub ▸ Nat.lt_succ_self _))).1 _ hv_lt hfl_nz
      have hneq := kitten_trl_nodup_var_ne hsh hcl.nv_le hinv.assign ht'_lt hj_lt (Nat.ne_of_gt hgt)
      rw [hj_eq, k1a_xor1_div2] at hneq; exact hneq hvar_eq,
    fun hfv_pos => by
      have hopn_eq := hct.2.1 hfv_pos
      obtain ⟨k, hk_lt, hk_pos⟩ := kcf_exists_pos_of_countP (hopn_eq ▸ hopn_pos)
      have hk_lt' : k < (tidx - 1#32).toNat + 1 := ht_sub ▸ hk_lt
      have hcp_t := kcf_pos_true hfl_nz (Nat.lt_of_lt_of_le (kcf_pos_of_true hk_pos).2
        (hinv.assign.trl_lvl_mono k (tidx - 1#32).toNat (Nat.le_of_lt_succ hk_lt') ht'_lt))
      rw [← ht_sub, List.range_succ, List.countP_append, List.countP_singleton, hcp_t] at hopn_eq
      rw [kcf_sub1_32 hopn_pos, hopn_eq]; exact Nat.add_sub_cancel _ 1,
    fun hf0 => by
      have ho0 := hct.2.2.1 hf0
      by_cases hlt : j_fv < tidx.toNat
      · rw [k1a_ite_t hlt] at ho0; rw [ho0]; rfl
      · rw [k1a_ite_f hlt] at ho0; exact absurd ho0 (kcf_bv32_ne0 hopn_pos)⟩

private theorem kcf_opn_dec_nkl_lt {tidx' v : BitVec 32}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hj_lt : j_fv < ks.trl_end.toNat)
    (hj_eq : (ks.trl[j_fv]?.getD 0#32).toNat = failed.toNat ^^^ 1)
    (ht_sub : tidx'.toNat + 1 = tidx.toNat) (ht'_lt : tidx'.toNat < ks.trl_end.toNat)
    (ht'_le_jf : tidx'.toNat ≤ j_fv) (hopn_pos : 0 < opn.toNat) (hv_lt : v.toNat < ks.nv.toNat)
    (hv_eq : v.toNat = (ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2)
    (hoi : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar) :
    nkl.toNat < E.effV := by
  have hev := kittenSub_effV_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  by_cases heq_jf : tidx'.toNat = j_fv
  · rw [(hoi.2.2.2.1 (ht_sub ▸ heq_jf ▸ Nat.lt_succ_self _)).2.1]
    exact Nat.lt_of_lt_of_le (by decide) hev.1
  · have hv_not := kcf_opn_v_not_kl hE hinv hmv hj_lt hj_eq ht_sub ht'_lt
      (Nat.lt_of_le_of_ne ht'_le_jf heq_jf) hopn_pos hv_eq hoi
    have hnd' : (v.toNat :: (kl.take nkl.toNat).map (fun x => x.toNat / 2)).Nodup :=
      List.nodup_cons.mpr ⟨hv_not, hoi.2.2.1.2.2.1 (Or.inl (kcf_bv32_ne0 hopn_pos))⟩
    have hsub : ∀ w ∈ (v.toNat :: (kl.take nkl.toNat).map (fun x => x.toNat / 2)),
        w < ks.nv.toNat := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw
      · exact hv_lt
      · rw [List.mem_map] at hw; obtain ⟨x, hx, rfl⟩ := hw
        rw [List.mem_take_iff_getElem] at hx; obtain ⟨i, hi, rfl⟩ := hx
        have hi_n := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
        have hi_k : i < kl.length := (kcf_opn_kl_len hoi).symm ▸ Nat.lt_of_lt_of_le hi_n hoi.1.2.2.1
        have hlt := hoi.2.2.1.2.1 i hi_n; rw [← kcf_getD hi_k] at hlt; exact kcf_div2_lt hlt
    have hlen := kcf_nodup_subset_length hnd' hsub
    rw [List.length_cons, List.length_map, List.length_take, kcf_opn_kl_len hoi,
      Nat.min_eq_left hoi.1.2.2.1] at hlen
    exact Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hlen) hcl.nv_le

private theorem kcf_opn_dec_inv {nkl' tidx' v : BitVec 32} {kl' : List (BitVec 32)}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks) (hj_lt : j_fv < ks.trl_end.toNat)
    (hj_eq : (ks.trl[j_fv]?.getD 0#32).toNat = failed.toNat ^^^ 1)
    (ht_sub : tidx'.toNat + 1 = tidx.toNat) (ht'_add : tidx' + 1#32 = tidx)
    (ht'_lt : tidx'.toNat < ks.trl_end.toNat) (ht'_le_jf : tidx'.toNat ≤ j_fv)
    (hopn_pos : 0 < opn.toNat) (hv_eq : v.toNat = (ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2)
    (hfl_nz : (fls[(ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32)
    (hopn'_pos : 0 < (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat →
      (opn - 1#32).toNat = (List.range tidx'.toNat).countP (KcfPos ks fls))
    (hopn'_zero : ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32 → opn - 1#32 = 0#32)
    (hoi : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar)
    (hnkl1' : nkl'.toNat = nkl.toNat + 1) (hnk_le' : nkl'.toNat ≤ E.effV)
    (hnk_pos' : 1 ≤ nkl'.toNat) (hkl'_len : kl'.length = E.effV)
    (hkl'_0 : kl'[0]? = kl[0]?) (hkl'_old : ∀ i < nkl.toNat, kl'[i]? = kl[i]?)
    (hkl'_self : (kl'[nkl.toNat]?.getD 0#32).toNat < 2 * ks.nv.toNat)
    (hkl'_div : (kl'[nkl.toNat]?.getD 0#32).toNat / 2 = v.toNat)
    (hkl'_val2 : ks.vals[2 * v.toNat]? ≠ some 0#8 →
      ks.vals[(kl'[nkl.toNat]?.getD 0#32).toNat]? = some 2#8) :
    KcfOpnInv E P ks failed j_fv na (opn - 1#32) nkl' nant tidx' fls ana kl' ar := by
  rcases hoi with ⟨hb, ha, hkl, hct⟩
  have hval_2v_nz : ks.vals[2 * v.toNat]? ≠ some 0#8 := fun hz => by
    have hs := hsync tidx'.toNat ht'_lt
    rcases Nat.mod_two_eq_zero_or_one (ks.trl[tidx'.toNat]?.getD 0#32).toNat with hm | hm
    · rw [hv_eq, kcf_div2_even hm, hs.1] at hz; exact absurd (Option.some.inj hz) (by decide)
    · have h2v : 2 * v.toNat = (ks.trl[tidx'.toNat]?.getD 0#32).toNat ^^^ 1 :=
        kcf_xor1_of_same_div2 (by rw [kcf_mul2_div2, hv_eq])
          (fun heq => by rw [← heq, Nat.mul_mod_right] at hm; cases hm)
      rw [h2v, hs.2] at hz; exact absurd (Option.some.inj hz) (by decide)
  have hdiv_new : (kl'[nkl.toNat]?.getD 0#32).toNat / 2 =
      (ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2 := by rw [hkl'_div, hv_eq]
  have hsnd' := kcf_sound_decision hE hinv hmv hsync ht'_lt hnkl1' hnk_le'
    hb.2.2.2.2.2.2.1 hkl'_len hkl'_old hdiv_new (hkl'_val2 hval_2v_nz) (ht'_add ▸ hct.2.2.2)
  have hkl'_nd : (opn - 1#32 ≠ 0#32 ∨ 0 < nant.toNat) →
      ((kl'.take nkl'.toNat).map (fun x => x.toNat / 2)).Nodup := by
    intro hor
    have hne_jf : tidx'.toNat ≠ j_fv := fun heq => by
      have hbf := hct.1 (ht_sub ▸ heq ▸ Nat.lt_succ_self _)
      rcases hor with ho1 | hn1
      · exact ho1 (by rw [hbf.2.2.2]; rfl)
      · rw [hbf.2.2.1] at hn1; exact Nat.lt_irrefl 0 hn1
    have hv_not := kcf_opn_v_not_kl hE hinv hmv hj_lt hj_eq ht_sub ht'_lt
      (Nat.lt_of_le_of_ne ht'_le_jf hne_jf) hopn_pos hv_eq ⟨hb, ha, hkl, hct⟩
    have hlen_tk : (kl.take nkl.toNat).length = nkl.toNat := by
      rw [List.length_take, hb.2.2.2.2.2.2.1, Nat.min_eq_left hb.2.2.1]
    have hnkl_lt' : nkl.toNat < kl'.length :=
      hkl'_len.symm ▸ Nat.lt_of_lt_of_le (hnkl1' ▸ Nat.lt_succ_self _) hnk_le'
    have hkl'_tk : kl'.take nkl'.toNat = kl.take nkl.toNat ++ [kl'[nkl.toNat]?.getD 0#32] := by
      apply List.ext_getElem
      · rw [List.length_take, hkl'_len, Nat.min_eq_left hnk_le', List.length_append, hlen_tk,
          List.length_singleton, hnkl1']
      · intro i hi1 _
        have hi_lt : i < nkl.toNat + 1 := by
          rwa [List.length_take, hkl'_len, Nat.min_eq_left hnk_le', hnkl1'] at hi1
        by_cases hin : i = nkl.toNat
        · subst hin
          rw [List.getElem_take, List.getElem_append_right (Nat.le_of_eq hlen_tk)]
          simp only [hlen_tk, Nat.sub_self, List.getElem_singleton, ← kcf_getD hnkl_lt']
        · have hi_n := kcf_lt_of_lt_succ_ne hi_lt hin
          have hi_k0 : i < kl.length := hb.2.2.2.2.2.2.1.symm ▸ Nat.lt_of_lt_of_le hi_n hb.2.2.1
          have hi_k' := Nat.lt_trans hi_n hnkl_lt'
          have heq := Option.some.inj
            ((List.getElem?_eq_getElem hi_k').symm.trans ((hkl'_old i hi_n).trans
              (List.getElem?_eq_getElem hi_k0)))
          rw [List.getElem_take, heq, List.getElem_append_left (hlen_tk.symm ▸ hi_n),
            List.getElem_take]
    rw [hkl'_tk, List.map_append, List.map_singleton, hkl'_div, List.nodup_append]
    exact ⟨hkl.2.2.1 (Or.inl (kcf_bv32_ne0 hopn_pos)), List.pairwise_singleton _ _,
      fun x hx y hy hxy => hv_not (List.mem_singleton.mp hy ▸ hxy ▸ hx)⟩
  have ht'_le_t : tidx'.toNat ≤ tidx.toNat := ht_sub ▸ Nat.le_succ _
  refine ⟨⟨Nat.le_of_lt ht'_lt, hb.2.1, hnk_le', hnk_pos', hb.2.2.2.2.1, hb.2.2.2.2.2.1,
      hkl'_len, hb.2.2.2.2.2.2.2⟩, ha,
    ⟨hkl'_0.trans hkl.1, fun k hk => by
        rw [hnkl1'] at hk; by_cases hkn : k = nkl.toNat
        · subst hkn; exact hkl'_self
        · have hk' := kcf_lt_of_lt_succ_ne hk hkn; rw [hkl'_old k hk']; exact hkl.2.1 k hk',
      hkl'_nd, fun i hi => by
        rw [hnkl1'] at hi; by_cases hin : i = nkl.toNat
        · subst hin; rw [hdiv_new]; exact hfl_nz
        · have hi' := kcf_lt_of_lt_succ_ne hi hin; rw [hkl'_old i hi']; exact hkl.2.2.2.1 i hi',
      fun i hi => by
        rw [hnkl1'] at hi; by_cases hin : i = nkl.toNat
        · subst hin; exact Or.inr (Or.inr ⟨tidx'.toNat, Nat.le_refl _, ht'_lt, hdiv_new.symm⟩)
        · have hi' := kcf_lt_of_lt_succ_ne hi hin; rw [hkl'_old i hi']
          rcases hkl.2.2.2.2 i hi' with h1 | h2 | ⟨p, hp1, hp2, hp3⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨p, Nat.le_trans ht'_le_t hp1, hp2, hp3⟩)⟩,
    ⟨fun hlt => absurd hlt (Nat.not_lt.mpr ht'_le_jf), hopn'_pos,
      fun hf0 => by rw [hopn'_zero hf0, k1a_ite_f (Nat.not_lt.mpr ht'_le_jf)], hsnd'⟩⟩
end OpnInv

/-! ## 3. Sliced Phases & Main WP Proof -/

private c0_subexpr_slice! kcfEntrySub from kitten_compute_failing_cid_body at []
  cut [cont at [to_group]]

private theorem kcfAfterEntry_eq : True := trivial
private c0_subexpr! kcfAfterEntry from kitten_compute_failing_cid_body at [to_group]

private c0_subexpr_slice! kcfSelectSub from kcfAfterEntry at []
  cut [kResolve at [body 0, to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]]

private theorem kcfAfterSelect_eq : True := trivial
private c0_subexpr! kcfAfterSelect from kcfAfterEntry at
  [body 0, to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr_slice! kcfResProSub from kcfAfterSelect at []
  cut [cont at [to_group]]

private theorem kcfAfterPro_eq : True := trivial
private c0_subexpr! kcfAfterPro from kcfAfterSelect at [to_group]

private theorem kcfOpnLoopRaw_eq : True := trivial
private c0_subexpr! kcfOpnLoopRaw from kcfAfterPro at [entry]

private c0_subexpr_slice! kcfOpnShellSub from kcfOpnLoopRaw at []
  cut [kDec at [body 0, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzT],
       kRes at [body 0, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]]

private theorem kcf_entry_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {R : Mem 64 → Prop} {m0 : Mem 64}
    {cont : Val i32 → Val i32 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i32 →
      Expr Val Cont [i32]}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hm0' : K2CfMem E kPtr ks R m0)
    (hCont : wp Γ Q X (cont E.mv32 E.mc32
      (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
      (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) (kPtr + BitVec.ofNat 64 (4 * E.oFlags))
      (kPtr + BitVec.ofNat 64 (4 * E.oAna)) (kPtr + BitVec.ofNat 64 (4 * E.oKl))
      (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) (kPtr + BitVec.ofNat 64 (4 * E.oVals))
      (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
      (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.nassump) m0) :
    wp Γ Q X (kcfEntrySub kPtr cont) m0 := by
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have hhdr_lt : ∀ i < 32, i < (kittenHdrWords ks).length := fun _ hi => hkh.symm ▸ hi
  have h21 : (kittenHdrWords ks)[21]'(hhdr_lt 21 (by decide)) = E.mv32 := hmv
  have h23 : (kittenHdrWords ks)[23]'(hhdr_lt 23 (by decide)) = E.mc32 := hcl.max_cl_eq
  have hld21 : loadVal m0 i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 21)) = some E.mv32 :=
    h21 ▸ kcf_ld_hdr (i := 21) (hhdr_lt 21 (by decide)) hm0'
  have hld23 : loadVal m0 i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 23)) = some E.mc32 :=
    h23 ▸ kcf_ld_hdr (i := 23) (hhdr_lt 23 (by decide)) hm0'
  unfold kcfEntrySub
  exact kcf_wp_ld32 hld21 rfl <| kcf_wp_ld32 hld23 rfl <|
    kcf_wp_ptr_step (k1_ptr_lvl (E := E) kPtr) <| kcf_wp_ptr_add (k1_ptr_rsn kPtr hE) <|
    kcf_wp_ptr_lin (k1_ptr_trl kPtr hE) <| kcf_wp_ptr_lin (k1_ptr_flags kPtr hE) <|
    kcf_wp_ptr_lin (k1_ptr_ana kPtr hE) <| kcf_wp_ptr_lin (k1_ptr_kl kPtr hE) <|
    kcf_wp_ptr_lin (kcf_ptr_assump kPtr hE) <| kcf_wp_ptr_lin (k1_ptr_vals kPtr hE) <|
    kcf_wp_ptr_cloff (k2a_ptr_cloff kPtr hE) <| kcf_wp_ptr_step (kcf_ptr_clsz kPtr hE) <|
    kcf_wp_ptr_step (kcf_ptr_wtail kPtr hE) <| kcf_wp_ptr_mul_step (kcf_ptr_arena kPtr hE) <|
    kcf_wp_ld32 (kcf_ld_hdr (i := 15) (hhdr_lt 15 (by decide)) hm0') rfl hCont

private theorem kcf_select_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {fail_lit : BitVec 32} {R : Mem 64 → Prop} {m0 : Mem 64}
    {kResolve : Val i32 → Expr Val Cont [i32]}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hfl_ok : KcfLitOk ks fail_lit) (hm0' : K2CfMem E kPtr ks R m0)
    (hQ_unch : ∀ cid, (cid = 0xFFFFFFFF#32 ∨ cid.toNat < ks.nc.toNat) → Q (cid, ()) m0)
    (hRes : ∀ failed : BitVec 32,
      failed.toNat < 2 * ks.nv.toNat → ks.vals[failed.toNat]? = some 2#8 →
      wp Γ Q X (kResolve failed) m0) :
    wp Γ Q X (kcfSelectSub fail_lit
      (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
      (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) (kPtr + BitVec.ofNat 64 (4 * E.oVals))
      ks.nassump kResolve) m0 := by
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  unfold kcfSelectSub
  refine wp_unroll_group fun JsExit hJsExit =>
    kcf_assump_loop_wp hE hinv hmv hfl_ok hm0' fun z0 dec_f any_f i_out hz0 hdec hany =>
      hJsExit (z0, dec_f, any_f, i_out, ()) m0 ?_
  clear hJsExit; rw [Blocks.get_here]; dsimp only
  refine wp_unroll_group fun JsSel hJsSel => ?_
  have hsel : ∀ failed, KcfLitOk ks failed → JsSel (failed, ()) m0 := fun failed hfailed => by
    refine hJsSel (failed, ()) m0 ?_; clear hJsSel; rw [Blocks.get_here]; dsimp only
    refine kcf_jnz_eq (fun _ => head_wp_ret rfl (hQ_unch 0xFFFFFFFF#32 (Or.inl rfl)))
      fun hf_ne => ?_
    have hf_pair := hfailed.resolve_left hf_ne
    have hfv_lt : (failed >>> (1 : Nat)).toNat < ks.nv.toNat :=
      kcf_lshr1 failed ▸ kcf_div2_lt hf_pair.1
    refine kcf_jnz_ne (fun _ => ?_) fun _ =>
      kcf_jnz_ne (fun _ => head_wp_ret rfl (hQ_unch 0xFFFFFFFF#32 (Or.inl rfl)))
        fun _ => hRes failed hf_pair.1 hf_pair.2
    have hfv_rsn : (failed >>> (1 : Nat)).toNat < ks.rsn.length :=
      hsh.rsn_len.symm ▸ Nat.lt_of_lt_of_le hfv_lt hcl.nv_le
    exact head_wp_lshr_imm (c := 1) rfl (by decide) <|
      kcf_wp_ld32 (kcf_ld_rsn hfv_rsn hm0') rfl <| head_wp_ret rfl <|
        hQ_unch _ (kcf_getD hfv_rsn ▸ kcf_rsn_bound hE hinv hmv hfv_lt)
  clear hJsSel
  refine kcf_jnz_ne (fun _ => head_wp_jump rfl rfl (hsel z0 hz0)) fun _ =>
    wp_unroll_group fun Js2 hJs2 => ?_
  have hcont2 : ∀ f, KcfLitOk ks f → Js2 (f, ()) m0 := fun f hf =>
    hJs2 (f, ()) m0 (by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hsel f hf))
  clear hJs2
  exact kcf_jnz_ne (fun _ => head_wp_jump rfl rfl (hcont2 dec_f hdec)) fun _ =>
    head_wp_jump rfl rfl (hcont2 any_f hany)

private theorem kcf_res_pro_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {failed : BitVec 32} {R : Mem 64 → Prop} {m0 : Mem 64}
    {cont : Val i32 → Val i32 → Val i32 → Val i32 → Expr Val Cont [i32]}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks)
    (hf_lt : failed.toNat < 2 * ks.nv.toNat) (hf_val : ks.vals[failed.toNat]? = some 2#8)
    (hm0' : K2CfMem E kPtr ks R m0)
    (hCont : ∀ (j_fv : Nat) (fls0 ana0 kl0 : List (BitVec 32)) (m1 : Mem 64),
      j_fv < ks.trl_end.toNat → (ks.trl[j_fv]?.getD 0#32).toNat = failed.toNat ^^^ 1 →
      KcfOpnInv E P ks failed j_fv 1#32 1#32 1#32 0#32 ks.trl_end fls0 ana0 kl0 ks.arena →
      K2CfMem E kPtr (kcfState ks fls0 ana0 kl0 ks.arena) R m1 →
      wp Γ Q X (cont ks.nc ks.alen ks.acap ks.trl_end) m1) :
    wp Γ Q X (kcfResProSub kPtr
      (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) (kPtr + BitVec.ofNat 64 (4 * E.oAna))
      (kPtr + BitVec.ofNat 64 (4 * E.oKl)) failed cont) m0 := by
  have hev := kittenSub_effV_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have hhdr_lt : ∀ i < 32, i < (kittenHdrWords ks).length := fun _ hi => hkh.symm ▸ hi
  have hfv_lt : (failed >>> (1 : Nat)).toNat < ks.nv.toNat := kcf_lshr1 failed ▸ kcf_div2_lt hf_lt
  have hfv_fl : (failed >>> (1 : Nat)).toNat < ks.flags.length :=
    hsh.flags_len.symm ▸ Nat.lt_of_lt_of_le hfv_lt hcl.nv_le
  have h0_ana : 0 < ks.ana.length := hsh.ana_len.symm ▸ Nat.lt_of_lt_of_le (by decide) hev.1
  have h0_kl : 0 < ks.kl.length := hsh.kl_len.symm ▸ Nat.lt_of_lt_of_le (by decide) hev.1
  let fls0 := ks.flags.set (failed >>> (1 : Nat)).toNat
    ((ks.flags[(failed >>> (1 : Nat)).toNat]'hfv_fl) ||| 2#32)
  let ana0 := ks.ana.set 0 (failed >>> (1 : Nat))
  let kl0 := ks.kl.set 0 (failed ^^^ 1#32)
  unfold kcfResProSub
  refine head_wp_lshr_imm (c := 1) rfl (by decide) <| kcf_wp_addr4 rfl <|
    kcf_wp_ld32 (kcf_ld_flags hfv_fl hm0') rfl <| head_wp_or rfl rfl <|
    kcf_wp_st_m rfl (kcf_st_flags _ hfv_fl hm0') fun m_fl hm_fl =>
    kcf_wp_addr4_s0 <| kcf_wp_st_m rfl
      (kcf_st_ana (ks := { ks with flags := fls0 }) _ h0_ana hm_fl) fun m_an hm_an =>
    kcf_wp_addr4_s0 <| head_wp_xor rfl rfl <| kcf_wp_st_m rfl
      (kcf_st_kl (ks := { ks with flags := fls0, ana := ana0 }) _ h0_kl hm_an) fun m1 hm1 => ?_
  clear hm0' hm_fl hm_an
  let ks1 := kcfState ks fls0 ana0 kl0 ks.arena
  refine kcf_wp_ld32 (kcf_ld_hdr (ks := ks1) (i := 1) (hhdr_lt 1 (by decide)) hm1) rfl <|
    kcf_wp_ld32 (kcf_ld_hdr (ks := ks1) (i := 13) (hhdr_lt 13 (by decide)) hm1) rfl <|
    kcf_wp_ld32 (kcf_ld_hdr (ks := ks1) (i := 14) (hhdr_lt 14 (by decide)) hm1) rfl <|
    kcf_wp_ld32 (kcf_ld_hdr (ks := ks1) (i := 4) (hhdr_lt 4 (by decide)) hm1) rfl ?_
  obtain ⟨j_fv, hj_lt, hj_eq⟩ := kitten_falsified_to_trail hinv.assign hsync hf_lt hf_val
  exact hCont j_fv fls0 ana0 kl0 m1 hj_lt hj_eq
    (kcf_opn_init_inv hE hinv hmv hf_lt hj_lt hj_eq hfv_fl h0_ana h0_kl) hm1

private def KcfStepPre (E : KittenSub) (P : (Nat → Bool) → Prop) (kPtr : BitVec 64)
    (ks : KittenState) (failed na opn nkl nant tidx : BitVec 32) (j_fv : Nat)
    (fls ana kl ar : List (BitVec 32)) (R : Mem 64 → Prop) (m_i : Mem 64) : Prop :=
  (tidx - 1#32).toNat + 1 = tidx.toNat ∧ (tidx - 1#32) + 1#32 = tidx ∧
  (tidx - 1#32).toNat < ks.trl_end.toNat ∧ (tidx - 1#32).toNat ≤ j_fv ∧ 0 < opn.toNat ∧
  (fls[(ks.trl[(tidx - 1#32).toNat]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
  (0 < (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat →
    (opn - 1#32).toNat = (List.range (tidx - 1#32).toNat).countP (KcfPos ks fls)) ∧
  (ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32 → opn - 1#32 = 0#32) ∧
  KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar ∧
  K2CfMem E kPtr (kcfState ks fls ana kl ar) R m_i

section OpnPhase
variable {Γ : Env} {Q : Post [i32]} {X : XPost} {E : KittenSub} {P : (Nat → Bool) → Prop}
  {kPtr : BitVec 64} {ks : KittenState} {failed : BitVec 32} {j_fv : Nat} {R : Mem 64 → Prop}

private theorem kcf_opn_shell_wp {fls0 ana0 kl0 : List (BitVec 32)}
    {JsC : Cont [i32, i32, i32, i32, i32]} {m1 : Mem 64}
    {kDec kRes : Val i32 → Val i32 → Val i32 → Val i32 → Val i32 →
      Tup Cont [[i32, i32, i32, i32]] → Expr Val Cont [i32]}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks)
    (hf_lt : failed.toNat < 2 * ks.nv.toNat) (hf_val : ks.vals[failed.toNat]? = some 2#8)
    (hj_lt : j_fv < ks.trl_end.toNat)
    (hj_eq : (ks.trl[j_fv]?.getD 0#32).toNat = failed.toNat ^^^ 1)
    (hoi0 : KcfOpnInv E P ks failed j_fv 1#32 1#32 1#32 0#32 ks.trl_end fls0 ana0 kl0 ks.arena)
    (hm1 : K2CfMem E kPtr (kcfState ks fls0 ana0 kl0 ks.arena) R m1)
    (hExit : ∀ na opn nkl nant tidx fls ana kl ar m',
      KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar →
      kittenSemEntails P ((kl.take nkl.toNat).map BitVec.toNat) →
      K2CfMem E kPtr (kcfState ks fls ana kl ar) R m' →
      JsC (na, opn, nkl, nant, tidx, ()) m')
    (hDec : ∀ JsM na opn nkl nant tidx v fls ana kl ar m_i,
      v.toNat < ks.nv.toNat → v.toNat = (ks.trl[(tidx - 1#32).toNat]?.getD 0#32).toNat / 2 →
      KcfStepPre E P kPtr ks failed na opn nkl nant tidx j_fv fls ana kl ar R m_i →
      (∀ nkl' kl' m',
        KcfOpnInv E P ks failed j_fv na (opn - 1#32) nkl' nant (tidx - 1#32) fls ana kl' ar →
        K2CfMem E kPtr (kcfState ks fls ana kl' ar) R m' →
        JsM (na, opn - 1#32, nkl', nant, ()) m') →
      wp Γ Q X (kDec na nkl nant v (opn - 1#32) (JsM, ())) m_i)
    (hRes : ∀ JsM na opn nkl nant tidx r fls ana kl ar m_i,
      ks.rsn[(ks.trl[(tidx - 1#32).toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = r →
      r.toNat < ks.nc.toNat →
      KcfStepPre E P kPtr ks failed na opn nkl nant tidx j_fv fls ana kl ar R m_i →
      (∀ na' opn' nkl' nant' fls' ana' kl' ar' m2,
        KcfOpnInv E P ks failed j_fv na' opn' nkl' nant' (tidx - 1#32) fls' ana' kl' ar' →
        K2CfMem E kPtr (kcfState ks fls' ana' kl' ar') R m2 →
        JsM (na', opn', nkl', nant', ()) m2) →
      wp Γ Q X (kRes na nkl nant (opn - 1#32) r (JsM, ())) m_i) :
    wp Γ Q X (kcfOpnShellSub (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
      (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) (kPtr + BitVec.ofNat 64 (4 * E.oFlags))
      ks.trl_end (JsC, ()) kDec kRes) m1 := by
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hnv := hcl.nv_le
  have hte_eff : ks.trl_end.toNat ≤ E.effV := Nat.le_trans hinv.assign.trl_end_le hnv
  unfold kcfOpnShellSub
  refine wp_while_state (ts := [i32, i32, i32, i32, i32]) (α := KcfOpnTup)
    (fun s => (s.1.1.1, s.1.1.2, s.1.2.1, s.1.2.2.1, s.1.2.2.2, ()))
    (fun s => s.1.2.2.2.toNat)
    (fun s m =>
      KcfOpnInv E P ks failed j_fv s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2.1 s.1.2.2.2
        s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 ∧
      K2CfMem E kPtr (kcfState ks s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2) R m)
    (fun _ hL => head_wp_jump rfl rfl <|
      hL (((1#32, 1#32), (1#32, 0#32, ks.trl_end)), ((fls0, ana0), (kl0, ks.arena))) m1
        ⟨hoi0, hm1⟩) ?_
  rintro L ⟨⟨⟨na, opn⟩, ⟨nkl, nant, tidx⟩⟩, ⟨⟨fls, ana⟩, ⟨kl, ar⟩⟩⟩ m_i ⟨hoi, hm_i⟩ ih
  clear hm1 hoi0
  rw [Blocks.get_here]; dsimp only at hoi hm_i
  refine kcf_jnz_ugt ?_ fun hopn_le0 => head_wp_jump rfl rfl <|
    hExit na opn nkl nant tidx fls ana kl ar m_i hoi
      (kcf_opn_exit_entails hE hinv hmv hsync hf_lt hf_val hoi
        (Or.inl (kcf_bv32_eq0 hopn_le0))) hm_i
  intro hopn_pos
  refine kcf_jnz_eq (fun ht0 => head_wp_jump rfl rfl <|
    hExit na opn nkl nant tidx fls ana kl ar m_i hoi
      (kcf_opn_exit_entails hE hinv hmv hsync hf_lt hf_val hoi (Or.inr ht0)) hm_i) fun ht_ne0 => ?_
  have ht_pos := kcf_bv32_pos ht_ne0
  have ht_sub := kcf_sub1_add1_nat ht_pos
  have ht'_add := kcf_sub1_add1 ht_pos
  have ht'_lt : (tidx - 1#32).toNat < ks.trl_end.toNat :=
    Nat.lt_of_lt_of_le (ht_sub ▸ Nat.lt_succ_self _) (kcf_opn_tidx_le hoi)
  have ht'_trl : (tidx - 1#32).toNat < ks.trl.length :=
    hsh.trl_len.symm ▸ Nat.lt_of_lt_of_le ht'_lt hte_eff
  let plit := ks.trl[(tidx - 1#32).toNat]'ht'_trl
  have hplit : plit = ks.trl[(tidx - 1#32).toNat]?.getD 0#32 := kcf_getD ht'_trl
  have htl_lt : plit.toNat < 2 * ks.nv.toNat := hinv.assign.trl_lt _
    (hplit.symm ▸ kitten_mem_trailLits_of_lt ht'_lt (hsh.trl_len.symm ▸ hte_eff))
  have hv_div : (plit >>> (1 : Nat)).toNat = plit.toNat / 2 := kcf_lshr1 plit
  have hv_eq : (plit >>> (1 : Nat)).toNat =
      (ks.trl[(tidx - 1#32).toNat]?.getD 0#32).toNat / 2 := by rw [hv_div, hplit]
  have hv_lt : (plit >>> (1 : Nat)).toNat < ks.nv.toNat := hv_div ▸ kcf_div2_lt htl_lt
  have hv_fl : (plit >>> (1 : Nat)).toNat < fls.length :=
    (kcf_opn_fl_len hoi).symm ▸ Nat.lt_of_lt_of_le hv_lt hnv
  let ks_i := kcfState ks fls ana kl ar
  refine head_wp_sub rfl rfl <|
    kcf_wp_ld32 (kcf_ld_trl (ks := ks_i) ht'_trl hm_i) rfl <|
    head_wp_lshr_imm (c := 1) rfl (by decide) <|
    kcf_wp_ld32 (kcf_ld_flags (ks := ks_i) hv_fl hm_i) rfl <| head_wp_and rfl rfl <|
    kcf_jnz_eq (fun hc => head_wp_jump rfl rfl <|
      ih (((na, opn), (nkl, nant, tidx - 1#32)), ((fls, ana), (kl, ar))) m_i
        (ht_sub ▸ Nat.lt_succ_self _)
        ⟨kcf_opn_skip_inv hf_lt hj_eq ht_sub ht'_lt
          (by rw [← hv_eq, ← kcf_getD hv_fl]; exact hc) hoi, hm_i⟩) fun hc => ?_
  have hfl_nz : (fls[(ks.trl[(tidx - 1#32).toNat]?.getD 0#32).toNat / 2]?.getD
      0#32 &&& 2#32) ≠ 0#32 := by rw [← hv_eq, ← kcf_getD hv_fl]; exact hc
  obtain ⟨ht'_le_jf, hopn'_pos, hopn'_zero⟩ :=
    kcf_opn_count_dec hE hinv hmv hj_lt hj_eq ht_sub ht'_lt hopn_pos (hv_eq ▸ hv_lt) hfl_nz hoi
  have hpre : KcfStepPre E P kPtr ks failed na opn nkl nant tidx j_fv fls ana kl ar R m_i :=
    ⟨ht_sub, ht'_add, ht'_lt, ht'_le_jf, hopn_pos, hfl_nz, hopn'_pos, hopn'_zero, hoi, hm_i⟩
  have hv_rsn : (plit >>> (1 : Nat)).toNat < ks.rsn.length :=
    hsh.rsn_len.symm ▸ Nat.lt_of_lt_of_le hv_lt hnv
  refine head_wp_sub rfl rfl <| kcf_wp_ld32 (kcf_ld_rsn (ks := ks_i) hv_rsn hm_i) rfl <|
    wp_unroll_group fun JsM hJsM => ?_
  have hJump : ∀ na' opn' nkl' nant' fls' ana' kl' ar' m2,
      KcfOpnInv E P ks failed j_fv na' opn' nkl' nant' (tidx - 1#32) fls' ana' kl' ar' →
      K2CfMem E kPtr (kcfState ks fls' ana' kl' ar') R m2 →
      JsM (na', opn', nkl', nant', ()) m2 := fun na' opn' nkl' nant' fls' ana' kl' ar' m2
      hoi' hm2 => hJsM (na', opn', nkl', nant', ()) m2 (by
        rw [Blocks.get_here]; exact head_wp_jump rfl rfl <|
          ih (((na', opn'), (nkl', nant', tidx - 1#32)), ((fls', ana'), (kl', ar'))) m2
            (ht_sub ▸ Nat.lt_succ_self _) ⟨hoi', hm2⟩)
  clear hJsM
  refine kcf_jnz_eq (fun _ => hDec JsM na opn nkl nant tidx (plit >>> (1 : Nat)) fls ana kl ar m_i
      hv_lt hv_eq hpre fun nkl' kl' m2 hoi' hm2 =>
        hJump na (opn - 1#32) nkl' nant fls ana kl' ar m2 hoi' hm2)
    fun hne => ?_
  have hr_lt : (ks.rsn[(plit >>> (1 : Nat)).toNat]'hv_rsn).toNat < ks.nc.toNat :=
    (kcf_getD hv_rsn ▸ kcf_rsn_bound hE hinv hmv hv_lt).resolve_left hne
  have hr_eq : ks.rsn[(ks.trl[(tidx - 1#32).toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
      ks.rsn[(plit >>> (1 : Nat)).toNat]'hv_rsn := by rw [← hv_eq, ← kcf_getD hv_rsn]
  exact hRes JsM na opn nkl nant tidx (ks.rsn[(plit >>> (1 : Nat)).toNat]'hv_rsn) fls ana kl ar m_i
    hr_eq hr_lt hpre hJump

end OpnPhase

public theorem kitten_compute_failing_cid_wp (Γ : Env)
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec) :
    ∀ args m Q X, kittenComputeFailingCidSpec args m Q X →
      Func.wp Γ kitten_compute_failing_cid_body args m Q X := by
  rintro ⟨kPtr, fail_lit, ⟨⟩⟩ m0 Q X
    ⟨E, P, ks, R, hE, hinv, hsync, hmv, hfl_bnd, hfl_val, hm0, hQ⟩
  have hev := kittenSub_effV_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hca_eq : ks.acap.toNat = E.acap := by
    rw [hcl.acap_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hac.2 (by decide))]
  have hfl_ok : KcfLitOk ks fail_lit := by
    rcases hfl_bnd with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨hlt, hfl_val (kcf_bv32_ne_ff hlt
        (Nat.le_trans (Nat.mul_le_mul_left 2 hcl.nv_le)
          (Nat.le_trans (Nat.mul_le_mul_left 2 hev.2.1) (by decide))))⟩
  have hm0' : K2CfMem E kPtr ks R m0 := kcf_kittenMem_to_k2Cf hm0
  have hQ_unch : ∀ cid, (cid = 0xFFFFFFFF#32 ∨ cid.toNat < ks.nc.toNat) → Q (cid, ()) m0 :=
    fun cid hcid => hQ cid ks m0 hinv hsync (kittenTailEq_refl E.cap ks) rfl rfl rfl rfl rfl rfl
      hcid hm0
  clear hm0
  let p := fun o => kPtr + BitVec.ofNat 64 (4 * o)
  fsplit_wp (kcf_entry_wp hE hinv hmv hm0')
  change wp Γ Q X (kcfAfterEntry kPtr fail_lit E.mv32 E.mc32 (p E.oLvl) (p E.oRsn) (p E.oTrl)
    (p E.oFlags) (p E.oAna) (p E.oKl) (p E.oAssump) (p E.oVals) (p E.oClOff) (p E.oClSz)
    (p E.oArena) ks.nassump) m0
  fsplit_wp kcfSelectSub_eq
  refine kcf_select_wp hE hinv hmv hfl_ok hm0' hQ_unch fun failed hf_lt hf_val => ?_
  change wp Γ Q X (kcfAfterSelect kPtr E.mv32 E.mc32 (p E.oLvl) (p E.oRsn) (p E.oTrl) (p E.oFlags)
    (p E.oAna) (p E.oKl) (p E.oVals) (p E.oClOff) (p E.oClSz) (p E.oArena) failed) m0
  fsplit_wp kcfResProSub_eq
  refine kcf_res_pro_wp hE hinv hmv hsync hf_lt hf_val hm0'
    fun j_fv fls0 ana0 kl0 m1 hj_lt hj_eq hoi0 hm1 => ?_
  change wp Γ Q X (kcfAfterPro kPtr E.mv32 E.mc32 (p E.oLvl) (p E.oRsn) (p E.oTrl) (p E.oFlags)
    (p E.oAna) (p E.oKl) (p E.oVals) (p E.oClOff) (p E.oClSz) (p E.oArena) ks.nc ks.alen ks.acap
    ks.trl_end) m1
  refine wp_unroll_group fun JsC hJsC => ?_
  change wp Γ Q X (kcfOpnLoopRaw E.mv32 (p E.oLvl) (p E.oRsn) (p E.oTrl) (p E.oFlags) (p E.oAna)
    (p E.oKl) (p E.oVals) (p E.oClOff) (p E.oClSz) (p E.oArena) ks.alen ks.acap ks.trl_end
    (JsC, ())) m1
  fsplit_wp kcfOpnShellSub_eq
  refine kcf_opn_shell_wp hE hinv hmv hsync hf_lt hf_val hj_lt hj_eq hoi0 hm1 ?_ ?_ ?_
  · intro na opn nkl nant tidx fls ana kl ar m' hoi hent hm'
    refine hJsC (na, opn, nkl, nant, tidx, ()) m' ?_; rw [Blocks.get_here]
    exact kcf_cleanup_of_opn hAddTicks hE hinv hmv hsync hoi hent hm' hQ
  · intro JsM na opn nkl nant tidx v fls ana kl ar m_i hv_lt hv_eq hpre hNext
    rcases hpre with ⟨ht_sub, ht'_add, ht'_lt, ht'_le_jf, hopn_pos, hfl_nz, hopn'_pos, hopn'_zero,
      hoi, hm_i⟩
    have hnkl_lt := kcf_opn_dec_nkl_lt hE hinv hmv hj_lt hj_eq ht_sub ht'_lt ht'_le_jf
      hopn_pos hv_lt hv_eq hoi
    exact wp_unroll_group fun JsA hJsA =>
      kcf_j_step_add_lit hE hinv hmv hv_lt hnkl_lt (kcf_opn_nk_pos hoi) (kcf_opn_kl_len hoi) hm_i
        fun nkl' kl' m2 hnkl1' hnk_le' hnk_pos' hkl'_len hkl'_0 hkl'_old hkl'_self hkl'_div
          hkl'_val2 hm2 => hJsA (nkl', ()) m2 (by
            rw [Blocks.get_here]; exact head_wp_jump rfl rfl <|
              hNext nkl' kl' m2
                (kcf_opn_dec_inv hE hinv hmv hsync hj_lt hj_eq ht_sub ht'_add ht'_lt ht'_le_jf
                  hopn_pos hv_eq hfl_nz hopn'_pos hopn'_zero hoi hnkl1' hnk_le' hnk_pos'
                  hkl'_len hkl'_0 hkl'_old hkl'_self hkl'_div hkl'_val2) hm2)
  · intro JsM na opn nkl nant tidx r fls ana kl ar m_i hr_eq hr_lt hpre hNext
    rcases hpre with ⟨ht_sub, ht'_add, ht'_lt, ht'_le_jf, hopn_pos, hfl_nz, hopn'_pos, hopn'_zero,
      hoi, hm_i⟩
    refine wp_unroll_group fun JsP hJsP => ?_
    have hm_ar := hm_i; dsimp only [K2CfMem] at hm_ar; rw [kcf_swap_arena] at hm_ar
    refine kcf_push_ant_wp hac.2 hca_eq (kcf_opn_ar_len hoi) (kcf_opn_ar_old hoi)
      (kcf_opn_nant_le hoi) (kcf_opn_ant_ok hoi) hr_lt hm_ar
      fun nant1 ar1 m_p har1_len har1_old hnant1_le _ _ hant1_ok hm1_ar => ?_
    rw [← kcf_swap_arena] at hm1_ar
    refine hJsP (nant1, ()) m_p ?_; clear hJsP; rw [Blocks.get_here]; dsimp only
    have hr_co : r.toNat < ks.clOff.length :=
      hsh.clOff_len.symm ▸ Nat.lt_of_lt_of_le hr_lt hcl.nc_le
    have hr_cs : r.toNat < ks.clSz.length :=
      hsh.clSz_len.symm ▸ Nat.lt_of_lt_of_le hr_lt hcl.nc_le
    let ks_ar1 := kcfState ks fls ana kl ar1
    refine kcf_wp_ld32 (kcf_ld_clOff (ks := ks_ar1) hr_co hm1_ar) rfl <|
      kcf_wp_ld32 (kcf_ld_clSz (ks := ks_ar1) hr_cs hm1_ar) rfl <| head_wp_and rfl rfl ?_
    have hcoff : (ks.clOff[r.toNat]'hr_co).toNat = kittenClauseOff ks r.toNat := by
      unfold kittenClauseOff; rw [kcf_getD hr_co]
    have hcsz : ((ks.clSz[r.toNat]'hr_cs) &&& 16383#32).toNat = kittenClauseSize ks r.toNat := by
      unfold kittenClauseSize; rw [kcf_getD hr_cs]
    exact kcf_j_loop_wp hE hinv hmv ht'_lt hr_eq hr_lt hcoff hcsz hfl_nz
      (kcf_opn_res_lvl0_of_opn hj_eq ht_sub ht'_le_jf hopn_pos hoi)
      (kcf_opn_to_jinv ht_sub hopn_pos har1_len har1_old hnant1_le hant1_ok hopn'_pos
        hopn'_zero hoi)
      hm1_ar fun na' opn' nkl' nant' fls' ana' kl' ar' m2 hji' hr_mk hm2 =>
      hNext na' opn' nkl' nant' fls' ana' kl' ar' m2
        (kcf_opn_of_jinv hE hinv hmv ht'_add ht'_lt ht'_le_jf hr_eq hr_lt hoi hji' hr_mk) hm2

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
