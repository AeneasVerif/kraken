/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lucky
public import LeanQbe.T.Examples.Kissat.Src.Lucky
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lucky.Basic
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_lucky_order` (`Proofs.Lucky.kissat_lucky_order`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Lucky

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lucky LeanQbe.T.Examples.Kissat.Src.Lucky

private theorem lo_func_wp {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h
private theorem lo_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem lo_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem lo_add1_lt {a b : BitVec 64} (h : a.toNat < b.toNat) :
    a.toNat < (a + 1#64).toNat := by
  rw [lo_add64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) b.isLt)]; exact Nat.lt_succ_self _
private theorem lo_sub1 {a b : BitVec 64} (h : a.toNat < b.toNat) :
    b.toNat - (a + 1#64).toNat < b.toNat - a.toNat := Nat.sub_lt_sub_left h (lo_add1_lt h)
private theorem lo_add1_le {a b : BitVec 64} (h : a.toNat < b.toNat) :
    (a + 1#64).toNat ≤ b.toNat := by
  rw [lo_add64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) b.isLt)]; exact Nat.succ_le_of_lt h
private theorem lo_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]
private theorem lo_mask30 (x m : BitVec 32) (hm : m.toNat < 2 ^ 30) :
    ((x &&& m).setWidth 64).toNat < 2 ^ 30 := by
  rw [lo_z64, BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt (Nat.and_le_right (n := x.toNat) (m := m.toNat)) hm
private theorem lo_lt_le {a b c d : Nat} (h1 : a < b) (h2 : b ≤ c) (h3 : c ≤ d) : a < d :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 h2) h3

private def OrdMem (hp : BitVec 64) (h : FullHdr) (ord tmk ext : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) : Prop := (LuckyOrderMem hp h ord tmk ext ⋆ R) m
private def OrdState (hp : BitVec 64) (h : FullHdr) (oLen tLen : Nat)
    (ext : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ ord1 tmk1 : List (BitVec 32),
    ord1.length = oLen ∧ tmk1.length = tLen ∧ OrdMem hp h ord1 tmk1 ext R m
private def PermOk (h : FullHdr) (hp : Bool) (omv : BitVec 64) : Prop :=
  hp = true → omv.toNat ≤ h.max_vars.toNat ∧ 1 + omv.toNat ≤ h.extend_len.toNat ∧
    h.extend_len.toNat ≤ h.extend_cap.toNat

private theorem lo_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem lo_hdr_base {h : FullHdr} {hp val : BitVec 64} {off : Nat} {m : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h.At hp = m) : loadVal m i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m := hh; rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem lo_ord_iff (hp : BitVec 64) (h : FullHdr) (ord tmk ext : List (BitVec 32))
    (R : Mem 64 → Prop) : OrdMem hp h ord tmk ext R = (array (t := i32) h.tarjan_reach ord ⋆
      ((array (t := i32) h.tarjan_mark tmk ⋆ (array (t := i32) h.extend_stk ext ⋆ R)) ⋆
        Eq (h.At hp))) := by
  funext m; simp only [OrdMem, LuckyOrderMem, sep_assoc, sep_comm (Eq (h.At hp))]
private theorem lo_tmk_iff (hp : BitVec 64) (h : FullHdr) (ord tmk ext : List (BitVec 32))
    (R : Mem 64 → Prop) : OrdMem hp h ord tmk ext R = (array (t := i32) h.tarjan_mark tmk ⋆
      ((array (t := i32) h.extend_stk ext ⋆ R) ⋆
        (Eq (h.At hp) ⋆ array (t := i32) h.tarjan_reach ord))) := by
  funext m; simp only [OrdMem, LuckyOrderMem, sep_assoc, sep_comm (Eq (h.At hp) ⋆ _)]
private theorem lo_ext_iff (hp : BitVec 64) (h : FullHdr) (ord tmk ext : List (BitVec 32))
    (R : Mem 64 → Prop) : OrdMem hp h ord tmk ext R = (array (t := i32) h.extend_stk ext ⋆
      (R ⋆ ((Eq (h.At hp) ⋆ array (t := i32) h.tarjan_reach ord) ⋆
        array (t := i32) h.tarjan_mark tmk))) := by
  funext m; dsimp only [OrdMem, LuckyOrderMem]
  rw [sep_assoc, sep_comm _ (array (t := i32) h.extend_stk ext ⋆ R), sep_assoc]

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
variable {hp : BitVec 64} {h : FullHdr} {ord tmk ext : List (BitVec 32)} {R : Mem 64 → Prop}

private theorem lo_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : OrdMem hp h ord tmk ext R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl (lo_ld_l hm fun h1 => lo_ld_l h1 fun h2 =>
    lo_ld_l h2 fun h3 => lo_ld_l h3 fun h4 => lo_hdr_base hoff hs h4) hk
private theorem lo_ld32 {base idx : BitVec 64} {xs : List (BitVec 32)} {S : Mem 64 → Prop} {n : Nat}
    {k : Val i32 → Expr Val Cont rs} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ S) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (lo_addr4 hn) hlt hm hk
private theorem lo_st32_at {base idx : BitVec 64} {xs : List (BitVec 32)} {S : Mem 64 → Prop}
    {n : Nat} {v : Arg Val i32} {a : Arg Val i64} {k : Expr Val Cont rs}
    (ha : a.val = base + idx * 4#64) (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ S) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n v.val) ⋆ S) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v a k) m :=
  wp_store_array (t := i32) (by decide) (ha.trans (lo_addr4 hn)) hlt hm hk
private theorem lo_st_tmk {idx : BitVec 64} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < tmk.length) (hm : OrdMem hp h ord tmk ext R m)
    (hk : ∀ m', OrdMem hp h ord (tmk.set n v.val) ext R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.tarjan_mark, .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    lo_st32_at rfl hn hlt (lo_tmk_iff hp h ord tmk ext R ▸ hm) fun m' hm' =>
      hk m' ((lo_tmk_iff hp h ord _ ext R).symm ▸ hm')
private theorem lo_mul4 {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var x, .imm 4#64, ())) k) m := head_wp_mul rfl rfl hk
private theorem lo_addI {x c : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x + c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var x, .imm c, ())) k) m := head_wp_add rfl rfl hk
private theorem lo_addL {c x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (c + x, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.imm c, .var x, ())) k) m := head_wp_add rfl rfl hk
private theorem lo_addV {x y : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x + y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var x, .var y, ())) k) m := head_wp_add rfl rfl hk
private theorem lo_andI {x c : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x &&& c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i32) (.var x, .imm c, ())) k) m := head_wp_and rfl rfl hk
private theorem lo_z32 {x : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) k) m := head_wp_zext rfl (by decide) hk
private theorem lo_t32 {x : BitVec 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x.setWidth 32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 64 32) (.var x, ())) k) m := head_wp_trunc rfl (by decide) hk
private theorem lo_ult {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem lo_ule {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem lo_eq32 {a b : Arg Val i32} {e₁ e₂ : Expr Val Cont rs}
    (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => hT) (fun _ => hF)
private theorem lo_loop1 {b : BitVec 64} {oLen tLen : Nat}
    {bodies : Tup Cont [[i64]] → Blocks Val Cont rs [[i64]]}
    {entry : Tup Cont [[i64]] → Expr Val Cont rs}
    (hEnt : ∀ J : Cont [i64], (∀ x ml, OrdState hp h oLen tLen ext R ml → J (x, ()) ml) →
      wp Γ Q X (entry (J, ())) m)
    (hBody : ∀ (J : Cont [i64]) (x : BitVec 64) (ml : Mem 64) (o1 t1 : List (BitVec 32)),
      o1.length = oLen → t1.length = tLen → OrdMem hp h o1 t1 ext R ml →
      (∀ (y : BitVec 64) ml', b.toNat - y.toNat < b.toNat - x.toNat →
        OrdState hp h oLen tLen ext R ml' → J (y, ()) ml') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (x, ())) ml) :
    wp Γ Q X (.group bodies entry) m :=
  wp_loop_inv (ts := [i64]) (fun _ ml => OrdState hp h oLen tLen ext R ml)
    (fun xs _ => b.toNat - xs.1.toNat) (fun J hJ => hEnt J fun x ml hst => hJ (x, ()) ml hst)
    (fun J ⟨x, ⟨⟩⟩ ml ⟨o1, t1, ho1, ht1, hm1⟩ ih =>
      hBody J x ml o1 t1 ho1 ht1 hm1 fun y ml' hlt hst => ih (y, ()) ml' hlt hst)
private theorem lo_join_n {oLen tLen : Nat}
    {bodies : Tup Cont [[i64]] → Blocks Val Cont rs [[i64]]}
    {entry : Tup Cont [[i64]] → Expr Val Cont rs}
    (hB : ∀ (J : Cont [i64]) xs mn, xs.1.toNat ≤ h.cur_vars.toNat ∧
      OrdState hp h oLen tLen ext R mn → wp Γ Q X (Blocks.get (bodies (J, ())) .here xs) mn)
    (hE : ∀ J : Cont [i64], (∀ xs mn, xs.1.toNat ≤ h.cur_vars.toNat ∧
      OrdState hp h oLen tLen ext R mn → J xs mn) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group bodies entry) m :=
  wp_join_group (ts := [i64])
    (fun xs mn => xs.1.toNat ≤ h.cur_vars.toNat ∧ OrdState hp h oLen tLen ext R mn) hB hE

end HeadKit

public theorem kissat_lucky_order_wp (Γ : Env) :
    ∀ a m Q X, luckyOrderSpec a m Q X →
      Func.wp Γ kissat_lucky_order_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ord, tmk, ext, R, hok, hm, hQ⟩
  have hec_lt : h.extend_cap.toNat < 2 ^ 28 := hok.extend_cap_lt
  have hcv_le := hok.cur_vars_le; have hord_len := hok.ord_len
  have htmk_len := hok.tmk_len; have hext_len := hok.ext_len
  have hm0 : OrdMem hp h ord tmk ext R m := hm
  refine lo_func_wp rfl <| lo_hdr (by decide) h.slice_cur_vars hm0 <|
    lo_hdr (by decide) h.slice_max_vars hm0 <| lo_hdr (by decide) h.slice_tarjan_reach hm0 <|
    lo_hdr (by decide) h.slice_tarjan_mark hm0 <| lo_hdr (by decide) h.slice_extend_stk hm0 <|
    lo_hdr (by decide) h.slice_extend_len hm0 ?_
  refine wp_join_group (ts := [.bool, i64]) (fun xs m1 => m = m1 ∧ PermOk h xs.1 xs.2.1) ?_ ?_
  · rintro _ ⟨has_perm, orig_mv, ⟨⟩⟩ m1 ⟨rfl, hperm⟩; rw [Blocks.get_here]; dsimp only
    refine head_wp_jnz rfl (fun hhas => ?_) (fun _ => ?_)
    · obtain ⟨homv_le, h1omv_le, hlen_le⟩ := hperm hhas
      have hlen_lt28 : h.extend_len.toNat < 2 ^ 28 := Nat.lt_of_le_of_lt hlen_le hec_lt
      have hlen64 : h.extend_len.toNat < 2 ^ 64 := Nat.lt_trans hlen_lt28 (by decide)
      refine lo_loop1 (b := orig_mv) (fun _ hEL => head_wp_jump rfl rfl
        (hEL _ _ ⟨ord, tmk, rfl, rfl, hm0⟩)) fun _ e ml o1 t1 ho1 ht1 hm1 hEL => ?_
      rw [Blocks.get_here]; dsimp only
      refine lo_ult (fun he_lt => ?_) (fun _ => ?_)
      · have he1_lt : 1 + e.toNat < h.extend_len.toNat :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left he_lt 1) h1omv_le
        exact lo_mul4 <| lo_addV <| lo_addL <|
          lo_ld32 (lo_add64 (Nat.lt_trans he1_lt hlen64)) (lo_lt_le he1_lt hlen_le hext_len)
            (lo_ext_iff hp h o1 t1 ext R ▸ hm1) <|
          lo_st32_at rfl rfl (ho1.symm ▸ lo_lt_le he_lt homv_le hord_len)
            (lo_ord_iff hp h o1 t1 ext R ▸ hm1) fun m2 hm2 => lo_addI <|
          head_wp_jump rfl rfl (hEL _ _ (lo_sub1 he_lt)
            ⟨_, t1, List.length_set.trans ho1, ht1, (lo_ord_iff hp h _ t1 ext R).symm ▸ hm2⟩)
      · refine lo_addL <| wp_loop_inv (ts := [i64, i64])
          (fun _ mp => OrdState hp h ord.length tmk.length ext R mp)
          (fun xs _ => h.extend_len.toNat - xs.2.1.toNat)
          (fun _ hPL => head_wp_jump rfl rfl (hPL _ _ ⟨o1, t1, ho1, ht1, hm1⟩)) ?_
        rintro _ ⟨_, p, ⟨⟩⟩ mp ⟨o2, t2, ho2, ht2, hm2⟩ hPL; rw [Blocks.get_here]; dsimp only
        refine lo_ult (fun hp_lt => ?_) (fun _ => ?_)
        · have hp_ext : p.toNat < ext.length := lo_lt_le hp_lt hlen_le hext_len
          have hp28 : p.toNat < 2 ^ 28 := Nat.lt_trans hp_lt hlen_lt28
          refine lo_ld32 rfl hp_ext (lo_ext_iff hp h o2 t2 ext R ▸ hm2) ?_
          refine wp_join_group (ts := [i64, i64])
            (fun xs mx => p.toNat < xs.2.1.toNat ∧ OrdState hp h ord.length tmk.length ext R mx)
            (fun _ _ mx ⟨hgt, hstx⟩ => by
              rw [Blocks.get_here]
              exact head_wp_jump rfl rfl (hPL _ _ (Nat.sub_lt_sub_left hp_lt hgt) hstx)) ?_
          intro _ hPNext
          refine head_wp_or rfl rfl <| head_wp_and rfl rfl <| head_wp_or rfl rfl <| lo_eq32 ?_ ?_
          · refine lo_andI <| lo_z32 ?_
            let ncv : BitVec 64 := (ext[p.toNat]'hp_ext &&& 1073741823#32).setWidth 64
            have hncv30 : ncv.toNat < 2 ^ 30 := lo_mask30 _ _ (by decide)
            refine wp_join_group (ts := [i64, i64])
              (fun xs mx => p.toNat < xs.2.1.toNat ∧ OrdState hp h ord.length tmk.length ext R mx)
              (fun _ _ mx hr => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hPNext _ _ hr))
              ?_
            intro _ hPC
            refine wp_join_group (ts := [])
              (fun _ mx => OrdState hp h ord.length tmk.length ext R mx)
              (fun _ _ mx hstx => by
                rw [Blocks.get_here]
                exact lo_addI <| head_wp_jump rfl rfl (hPC _ _ ⟨lo_add1_lt hp_lt, hstx⟩)) ?_
            intro _ hPBad
            refine lo_ule (fun _ => ?_)
              (fun _ => head_wp_jump rfl rfl (hPBad _ _ ⟨o2, t2, ho2, ht2, hm2⟩))
            have hp1_n : (p + 1#64).toNat = p.toNat + 1 :=
              lo_add64 (Nat.lt_trans (Nat.add_lt_add_right hp28 1) (by decide))
            have hp1ncv_n : (p + 1#64 + ncv).toNat = p.toNat + 1 + ncv.toNat := by
              rw [lo_add64, hp1_n]; rw [hp1_n]
              exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right hp28 1) hncv30) (by decide)
            refine lo_addI <| lo_addV <| lo_ule (fun hle => ?_)
              (fun _ => head_wp_jump rfl rfl (hPBad _ _ ⟨o2, t2, ho2, ht2, hm2⟩))
            change (p + 1#64 + ncv).toNat ≤ h.extend_len.toNat at hle; rw [hp1ncv_n] at hle
            refine lo_loop1 (b := h.max_vars) (fun _ hZL => head_wp_jump rfl rfl
              (hZL _ _ ⟨o2, t2, ho2, ht2, hm2⟩)) fun _ z mz o3 t3 ho3 ht3 hm3 hZL => ?_
            rw [Blocks.get_here]; dsimp only
            refine lo_ult (fun hz_lt => lo_st_tmk rfl (ht3.symm ▸ Nat.lt_of_lt_of_le hz_lt htmk_len)
              hm3 fun m4 hm4 => lo_addI <| head_wp_jump rfl rfl (hZL _ _ (lo_sub1 hz_lt)
                ⟨o3, _, ho3, List.length_set.trans ht3, hm4⟩)) (fun _ => ?_)
            refine lo_loop1 (b := ncv) (fun _ hKL => head_wp_jump rfl rfl
              (hKL _ _ ⟨o3, t3, ho3, ht3, hm3⟩)) fun _ k mk o4 t4 ho4 ht4 hm4 hKL => ?_
            rw [Blocks.get_here]; dsimp only
            refine lo_ult (fun hk_lt => ?_) (fun _ => ?_)
            · have hp1k_lt : p.toNat + 1 + k.toNat < h.extend_len.toNat :=
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt (p.toNat + 1)) hle
              have hp1k_n : (p + 1#64 + k).toNat = p.toNat + 1 + k.toNat := by
                rw [lo_add64 (by rw [hp1_n]; exact Nat.lt_trans hp1k_lt hlen64), hp1_n]
              refine lo_addI <| lo_addV <| lo_ld32 hp1k_n (lo_lt_le hp1k_lt hlen_le hext_len)
                (lo_ext_iff hp h o4 t4 ext R ▸ hm4) ?_
              refine wp_join_group (ts := [])
                (fun _ m4 => OrdState hp h ord.length tmk.length ext R m4)
                (fun _ _ m4 hst4 => by
                  rw [Blocks.get_here]
                  exact lo_addI <| head_wp_jump rfl rfl (hKL _ _ (lo_sub1 hk_lt) hst4)) ?_
              intro _ hKN
              refine lo_z32 <| lo_ult (fun hov => lo_z32 <| lo_mul4 <| lo_addV <| lo_t32 <|
                lo_st32_at rfl (lo_z64 _) (ht4.symm ▸ Nat.lt_of_lt_of_le (lo_z64 _ ▸ hov) htmk_len)
                  (lo_tmk_iff hp h o4 t4 ext R ▸ hm4) fun m5 hm5 => head_wp_jump rfl rfl (hKN _ _
                    ⟨o4, _, ho4, List.length_set.trans ht4,
                      (lo_tmk_iff hp h o4 _ ext R).symm ▸ hm5⟩))
                (fun _ => head_wp_jump rfl rfl (hKN _ _ ⟨o4, t4, ho4, ht4, hm4⟩))
            · refine lo_loop1 (b := orig_mv) (fun _ hE2 => head_wp_jump rfl rfl
                (hE2 _ _ ⟨o4, t4, ho4, ht4, hm4⟩)) fun _ e2 me o5 t5 ho5 ht5 hm5 hE2 => ?_
              rw [Blocks.get_here]; dsimp only
              refine lo_ult (fun he2 => ?_) (fun _ => ?_)
              · refine lo_ld32 rfl (ho5.symm ▸ lo_lt_le he2 homv_le hord_len)
                  (lo_ord_iff hp h o5 t5 ext R ▸ hm5) ?_
                refine wp_join_group (ts := [i32])
                  (fun _ mv => OrdState hp h ord.length tmk.length ext R mv)
                  (fun _ _ mv ⟨o6, t6, ho6, ht6, hm6⟩ => by
                    rw [Blocks.get_here]
                    exact lo_st32_at (idx := e2) rfl rfl (ho6.symm ▸ lo_lt_le he2 homv_le hord_len)
                      (lo_ord_iff hp h o6 t6 ext R ▸ hm6) fun m7 hm7 => lo_addI <|
                      head_wp_jump rfl rfl (hE2 _ _ (lo_sub1 he2)
                        ⟨_, t6, List.length_set.trans ho6, ht6,
                          (lo_ord_iff hp h _ t6 ext R).symm ▸ hm7⟩)) ?_
                intro _ hCur
                exact lo_z32 <| lo_ult (fun hcur_lt => lo_z32 <| lo_ld32 (lo_z64 _)
                  (ht5.symm ▸ Nat.lt_of_lt_of_le (lo_z64 _ ▸ hcur_lt) htmk_len)
                  (lo_tmk_iff hp h o5 t5 ext R ▸ hm5) <|
                  head_wp_jump rfl rfl (hCur _ _ ⟨o5, t5, ho5, ht5, hm5⟩))
                  (fun _ => head_wp_jump rfl rfl (hCur _ _ ⟨o5, t5, ho5, ht5, hm5⟩))
              · refine lo_addI <| lo_addV <|
                  head_wp_jump rfl rfl (hPC _ _ ⟨?_, o5, t5, ho5, ht5, hm5⟩)
                change p.toNat < (p + 1#64 + ncv).toNat; rw [hp1ncv_n]
                exact Nat.lt_of_lt_of_le (Nat.lt_succ_self p.toNat) (Nat.le_add_right _ _)
          · refine lo_addI <| wp_loop_inv (ts := [i64])
              (fun xs ms => p.toNat < xs.1.toNat ∧ OrdState hp h ord.length tmk.length ext R ms)
              (fun xs _ => h.extend_len.toNat - xs.1.toNat)
              (fun _ hS => head_wp_jump rfl rfl (hS _ _ ⟨lo_add1_lt hp_lt, o2, t2, ho2, ht2, hm2⟩))
              ?_
            rintro _ ⟨p1, ⟨⟩⟩ ms ⟨hp1, os, ts, hos, hts, hms⟩ hS; rw [Blocks.get_here]; dsimp only
            refine lo_ult (fun hp1_lt => lo_ld32 rfl (lo_lt_le hp1_lt hlen_le hext_len)
              (lo_ext_iff hp h os ts ext R ▸ hms) <| lo_andI <| lo_eq32 (lo_addI <|
                head_wp_jump rfl rfl (hS _ _ (lo_sub1 hp1_lt)
                  ⟨Nat.lt_trans hp1 (lo_add1_lt hp1_lt), os, ts, hos, hts, hms⟩))
                (head_wp_jump rfl rfl (hPNext _ _ ⟨hp1, os, ts, hos, hts, hms⟩)))
              (fun _ => head_wp_jump rfl rfl (hPNext _ _ ⟨hp1, os, ts, hos, hts, hms⟩))
        · refine lo_loop1 (b := h.cur_vars) (fun _ hZL => head_wp_jump rfl rfl
            (hZL _ _ ⟨o2, t2, ho2, ht2, hm2⟩)) fun _ z mz o3 t3 ho3 ht3 hm3 hZL => ?_
          rw [Blocks.get_here]; dsimp only
          refine lo_ult (fun hz_lt => lo_st_tmk rfl (ht3.symm ▸ lo_lt_le hz_lt hcv_le htmk_len) hm3
            fun m4 hm4 => lo_addI <| head_wp_jump rfl rfl (hZL _ _ (lo_sub1 hz_lt)
              ⟨o3, _, ho3, List.length_set.trans ht3, hm4⟩)) (fun _ => ?_)
          refine wp_loop_inv (ts := [i64, i64])
            (fun xs md => xs.2.1.toNat ≤ h.cur_vars.toNat ∧
              OrdState hp h ord.length tmk.length ext R md)
            (fun xs _ => orig_mv.toNat - xs.1.toNat)
            (fun _ hDL => head_wp_jump rfl rfl (hDL _ _ ⟨Nat.zero_le _, o3, t3, ho3, ht3, hm3⟩)) ?_
          rintro _ ⟨e3, n, ⟨⟩⟩ md ⟨hnl, o4, t4, ho4, ht4, hm4⟩ hDL; rw [Blocks.get_here]; dsimp only
          refine lo_ult (fun he3_lt => ?_) (fun _ => ?_)
          · refine lo_ld32 rfl (ho4.symm ▸ lo_lt_le he3_lt homv_le hord_len)
              (lo_ord_iff hp h o4 t4 ext R ▸ hm4) <| lo_join_n (fun _ _ mn hstn => by
                rw [Blocks.get_here]; exact lo_addI <| head_wp_jump rfl rfl
                  (hDL _ _ (lo_sub1 he3_lt) hstn)) fun _ hDN => ?_
            refine lo_z32 <| lo_ult (fun hiv_lt => ?_)
              (fun _ => head_wp_jump rfl rfl (hDN _ _ ⟨hnl, o4, t4, ho4, ht4, hm4⟩))
            have hiv_tmk : (o4[e3.toNat]'(ho4.symm ▸ lo_lt_le he3_lt homv_le hord_len)).toNat <
                t4.length := ht4.symm ▸ lo_lt_le (lo_z64 _ ▸ hiv_lt) hcv_le htmk_len
            exact lo_z32 <| lo_ld32 (lo_z64 _) hiv_tmk (lo_tmk_iff hp h o4 t4 ext R ▸ hm4) <|
              lo_eq32 (lo_ult (fun hn_lt => lo_z32 <| lo_st_tmk (lo_z64 _) hiv_tmk hm4 fun m5 hm5 =>
                lo_mul4 <| lo_addV <| lo_st32_at rfl rfl (ho4.symm ▸ lo_lt_le hn_lt hcv_le hord_len)
                  (lo_ord_iff hp h o4 _ ext R ▸ hm5) fun m6 hm6 => lo_addI <|
                head_wp_jump rfl rfl (hDN _ _ ⟨lo_add1_le hn_lt, _, _,
                  List.length_set.trans ho4, List.length_set.trans ht4,
                  (lo_ord_iff hp h _ _ ext R).symm ▸ hm6⟩))
                (fun _ => head_wp_jump rfl rfl (hDN _ _ ⟨hnl, o4, t4, ho4, ht4, hm4⟩)))
                (head_wp_jump rfl rfl (hDN _ _ ⟨hnl, o4, t4, ho4, ht4, hm4⟩))
          · refine wp_loop_inv (ts := [i64, i64])
              (fun xs mv => xs.1.toNat ≤ h.cur_vars.toNat ∧
                OrdState hp h ord.length tmk.length ext R mv)
              (fun xs _ => h.cur_vars.toNat - xs.2.1.toNat)
              (fun _ hVL => head_wp_jump rfl rfl (hVL _ _ ⟨hnl, o4, t4, ho4, ht4, hm4⟩)) ?_
            rintro _ ⟨n2, v, ⟨⟩⟩ mv ⟨hn2_le, o5, t5, ho5, ht5, hm5⟩ hVL
            rw [Blocks.get_here]; dsimp only
            refine lo_ult (fun hv_lt => lo_join_n (fun _ _ mn hstn => by
              rw [Blocks.get_here]; exact lo_addI <| head_wp_jump rfl rfl
                (hVL _ _ (lo_sub1 hv_lt) hstn)) fun _ hVN => lo_ld32 rfl
                (ht5.symm ▸ lo_lt_le hv_lt hcv_le htmk_len) (lo_tmk_iff hp h o5 t5 ext R ▸ hm5) <|
                lo_eq32 (lo_ult (fun hn2_lt => lo_mul4 <| lo_addV <| lo_t32 <|
                  lo_st32_at rfl rfl (ho5.symm ▸ lo_lt_le hn2_lt hcv_le hord_len)
                    (lo_ord_iff hp h o5 t5 ext R ▸ hm5) fun m6 hm6 => lo_addI <|
                  head_wp_jump rfl rfl (hVN _ _ ⟨lo_add1_le hn2_lt, _, t5,
                    List.length_set.trans ho5, ht5, (lo_ord_iff hp h _ t5 ext R).symm ▸ hm6⟩))
                  (fun _ => head_wp_jump rfl rfl (hVN _ _ ⟨hn2_le, o5, t5, ho5, ht5, hm5⟩)))
                  (head_wp_jump rfl rfl (hVN _ _ ⟨hn2_le, o5, t5, ho5, ht5, hm5⟩)))
              (fun _ => head_wp_ret rfl <| hQ n2 o5 t5 mv ho5 ht5 hn2_le hm5)
    · refine lo_loop1 (b := h.cur_vars) (fun _ hFL => head_wp_jump rfl rfl
        (hFL _ _ ⟨ord, tmk, rfl, rfl, hm0⟩)) fun _ v ml o1 t1 ho1 ht1 hm1 hFL => ?_
      rw [Blocks.get_here]; dsimp only
      refine lo_ult (fun hv_lt => lo_mul4 <| lo_addV <| lo_t32 <|
        lo_st32_at rfl rfl (ho1.symm ▸ lo_lt_le hv_lt hcv_le hord_len)
          (lo_ord_iff hp h o1 t1 ext R ▸ hm1) fun m2 hm2 => lo_addI <|
        head_wp_jump rfl rfl (hFL _ _ (lo_sub1 hv_lt)
          ⟨_, t1, List.length_set.trans ho1, ht1, (lo_ord_iff hp h _ t1 ext R).symm ▸ hm2⟩))
        (fun _ => head_wp_ret rfl <| hQ h.cur_vars o1 t1 ml ho1 ht1 (Nat.le_refl _) hm1)
  · intro _ hPJ
    refine head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun ht => ?_)
      (fun _ => head_wp_jump rfl rfl (hPJ _ _ ⟨rfl, fun hf => Bool.noConfusion hf⟩))
    refine lo_hdr (by decide) h.slice_extend_cap hm0 <| lo_ule (fun hlen_le => ?_)
      (fun _ => head_wp_jump rfl rfl (hPJ _ _ ⟨rfl, fun hf => Bool.noConfusion hf⟩))
    have h0_ext : 0 < ext.length := lo_lt_le (of_decide_eq_true ht) hlen_le hext_len
    refine head_wp_sext rfl (by decide) <|
      lo_ld32 (by decide) h0_ext (lo_ext_iff hp h ord tmk ext R ▸ hm0) <|
      wp_join_group (ts := [.bool, i64]) (fun xs m1 => m = m1 ∧ PermOk h xs.1 xs.2.1)
        (fun _ _ _ hst => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hPJ _ _ hst)) ?_
    intro _ hI1
    refine head_wp_or rfl rfl <| head_wp_or rfl rfl <| head_wp_and rfl rfl <| head_wp_or rfl rfl <|
      lo_eq32 (lo_andI <| lo_z32 ?_)
        (head_wp_jump rfl rfl (hI1 _ _ ⟨rfl, fun hf => Bool.noConfusion hf⟩))
    let omv : BitVec 64 := (ext[0]'h0_ext &&& 536870911#32).setWidth 64
    refine wp_join_group (ts := [.bool]) (fun xs m1 => m = m1 ∧ PermOk h xs.1 omv)
      (fun _ _ _ hst => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hI1 _ _ hst)) ?_
    intro _ hI2
    refine lo_ule (fun homv_le => ?_)
      (fun _ => head_wp_jump rfl rfl (hI2 _ _ ⟨rfl, fun hf => Bool.noConfusion hf⟩))
    have h1omv_n : (1#64 + omv).toNat = 1 + omv.toNat :=
      lo_add64 (Nat.lt_trans (Nat.add_lt_add_left (lo_mask30 _ _ (by decide)) 1) (by decide))
    exact lo_addL <| lo_ule (fun h1omv_le => head_wp_jump rfl rfl
      (hI2 _ _ ⟨rfl, fun _ => ⟨homv_le, h1omv_n ▸ h1omv_le, hlen_le⟩⟩))
      (fun _ => head_wp_jump rfl rfl (hI2 _ _ ⟨rfl, fun hf => Bool.noConfusion hf⟩))

end LeanQbe.T.Examples.Kissat.Proofs.Lucky
