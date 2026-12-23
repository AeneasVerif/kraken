/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Substitute
public import LeanQbe.T.Examples.Kissat.Src.Substitute
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.TarjanInv
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.TarjanSteps
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.TarjanDfsLoop
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Head-Rule WP Soundness Proof for `kissat_determine_representatives`
(`Proofs.Substitute.kissat_determine_representatives`)

Verifies `kissat_determine_representatives_body` against `tarjanSccSpecWith F` and
`Spec.Substitute.tarjanSccSpec` using direct `FC.Head` + `BytesLemmas` + `ControlComb` proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Src.Substitute LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure Predicates & `FC.Head` Micro-Kit -/

private def TarjanInitPure (h0 : FullHdr) (vs0 vs : ArrVals) (i : Nat) : Prop :=
  ArrLensOk h0 tarjanSccArrs vs ∧
  vs.flags = vs0.flags ∧ vs.watch_vec = vs0.watch_vec ∧ vs.watch_stk = vs0.watch_stk ∧
  i ≤ 2 * h0.cur_vars.toNat ∧
  ∀ l < i, vs.repr[l]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
    (vs.tarjan_mark[l]?.getD 0#32).toNat = 0 ∧ (vs.tarjan_reach[l]?.getD 0#32).toNat = 0

private def TarjanOuterPure (F_cur : List (List Nat)) (ar : List (BitVec 32))
    (h0 h : FullHdr) (vs0 vs : ArrVals) (reached root : Nat) : Prop :=
  root ≤ 2 * h0.cur_vars.toNat ∧ TarjanLoopBase F_cur h0 h vs0 vs ∧
  (h.inconsistent = 0#64 →
    h.tmp_cnt.toNat = 0 ∧ TarjanDfsInv F_cur ar h0 h vs0 vs 0 1 reached 0)

private def TarjanFillPure (F_cur : List (List Nat)) (h0 hf h : FullHdr)
    (vs0 vsf vs : ArrVals) (idx : Nat) : Prop :=
  TarjanHdrEq h0 h ∧ ArrLensOk h tarjanSccArrs vs ∧
  h.inconsistent = hf.inconsistent ∧ h.res_sz = hf.res_sz ∧ vs.shrink_stk = vsf.shrink_stk ∧
  vs.flags = vs0.flags ∧ vs.watch_vec = vs0.watch_vec ∧ vs.watch_stk = vs0.watch_stk ∧
  idx ≤ 2 * h0.cur_vars.toNat ∧ PartialReprInv F_cur h0.cur_vars.toNat vs.repr ∧
  ∀ l < idx, vs.repr[l]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
    vs.tarjan_mark[l]?.getD 0#32 = 0#32 ∧ vs.tarjan_reach[l]?.getD 0#32 = 0#32

private def TrOpen (F : SubstExtraFrame) (hp : BitVec 64) (h0 h : FullHdr)
    (fl wv rp ws sh wso ws1 ws2 tmk trc : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h0.flags fl ⋆ array (t := i32) h0.watch_vec wv ⋆
  array (t := i32) h0.repr rp ⋆ array (t := i32) h0.watch_stk ws ⋆
  array (t := i32) h0.shrink_stk sh ⋆ array (t := i32) h0.wsort wso ⋆
  array (t := i32) h0.work_stk1 ws1 ⋆ array (t := i32) h0.work_stk2 ws2 ⋆
  array (t := i32) h0.tarjan_mark tmk ⋆ array (t := i32) h0.tarjan_reach trc ⋆ F hp h0 ⋆ R

section Kit
private theorem tr_2cv_lt32 {h0 : FullHdr} (hb0 : DenseHdrBounds h0) :
    2 * h0.cur_vars.toNat < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hb0.cur_vars_le)
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hb0.max_vars_lt (by decide : 0 < 2)) (by decide))
private theorem tr_lt_2mv {h0 : FullHdr} (hb0 : DenseHdrBounds h0) {n : Nat}
    (h : n < 2 * h0.cur_vars.toNat) : n < 2 * h0.max_vars.toNat :=
  Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left 2 hb0.cur_vars_le)
private theorem tr_add1_64 {x : BitVec 64} {n : Nat} (h : x.toNat < n) (hn : n < 2 ^ 32) :
    (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add1_toNat (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) hn) (by decide))
private theorem tr_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem tr_sw32 {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    x.setWidth 32 = BitVec.ofNat 32 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [bv64_setWidth32_toNat hx, bv32_ofNat_toNat hx])
private theorem tr_add1_32 {x : BitVec 32} (hx : x.toNat + 1 < 2 ^ 32) :
    x + 1#32 = BitVec.ofNat 32 (x.toNat + 1) :=
  BitVec.eq_of_toNat_eq (by rw [bv32_add1_bv_toNat hx, bv32_ofNat_toNat hx])
private theorem tr_div2_lt {a m : Nat} (h : a < 2 * m) : a / 2 < m :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (Nat.mul_comm 2 m ▸ h)
private theorem tr_addr4 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) := by
  subst hn; congr 1
  exact BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm])
private theorem tr_getD {α : Type} {xs : List α} {i : Nat} {d : α} (hi : i < xs.length) :
    xs[i]'hi = xs[i]?.getD d := by rw [List.getElem?_eq_getElem hi, Option.getD_some]
private theorem tr_alen {h0 h : FullHdr} {vs : ArrVals} (he : TarjanHdrEq h0 h)
    (hl : ArrLensOk h tarjanSccArrs vs) (a : ArrayFieldTag) (ha : a ∈ tarjanSccArrs) :
    (vs a).length = expectedArrLen h0 a := by
  rw [← expectedArrLen_congr_hdr (tarjanHdrEq_denseFrame he).cfg]; exact hl a ha

variable {A A' B B' C D E R : Mem 64 → Prop} {m : Mem 64} {G : Prop} {P : Mem 64 → Prop}
private theorem sep_ar (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by rw [← sep_assoc]; exact h
private theorem sep_al (h : (A ⋆ (B ⋆ C)) m) : ((A ⋆ B) ⋆ C) m := by rw [sep_assoc]; exact h
private theorem ex_l (h : ∃ R, ((A ⋆ B) ⋆ R) m) : ∃ R, (A ⋆ R) m :=
  let ⟨R, h⟩ := h; ⟨B ⋆ R, sep_ar h⟩
private theorem ex_l2 (h : ∃ R, (((A ⋆ B) ⋆ C) ⋆ R) m) : ∃ R, (A ⋆ R) m := ex_l (ex_l h)
private theorem ex_l4 (h : ∃ R, (((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) ⋆ R) m) : ∃ R, (A ⋆ R) m :=
  ex_l2 (ex_l2 h)
private theorem ex_r (h : ∃ R, ((A ⋆ B) ⋆ R) m) : ∃ R, (B ⋆ R) m :=
  let ⟨R, h⟩ := h; ⟨A ⋆ R, sep_ar (sep_comm A B ▸ h)⟩
private theorem sep_l_u (f : ∀ {R}, (A ⋆ R) m → (∀ m', (A' ⋆ R) m' → P m') → G)
    (h : ((A ⋆ B) ⋆ R) m) (hk : ∀ m', ((A' ⋆ B) ⋆ R) m' → P m') : G :=
  f (sep_ar h) fun m' hm' => hk m' (sep_al hm')
private theorem sep_l2_u (f : ∀ {R}, (A ⋆ R) m → (∀ m', (A' ⋆ R) m' → P m') → G)
    (h : (((A ⋆ B) ⋆ C) ⋆ R) m) (hk : ∀ m', (((A' ⋆ B) ⋆ C) ⋆ R) m' → P m') : G :=
  sep_l_u (sep_l_u f) h hk
private theorem sep_l4_u (f : ∀ {R}, (A ⋆ R) m → (∀ m', (A' ⋆ R) m' → P m') → G)
    (h : (((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) ⋆ R) m)
    (hk : ∀ m', (((((A' ⋆ B) ⋆ C) ⋆ D) ⋆ E) ⋆ R) m' → P m') : G := sep_l2_u (sep_l2_u f) h hk
private theorem sep_r_u (f : ∀ {R}, (B ⋆ R) m → (∀ m', (B' ⋆ R) m' → P m') → G)
    (h : ((A ⋆ B) ⋆ R) m) (hk : ∀ m', ((A ⋆ B') ⋆ R) m' → P m') : G :=
  f (sep_ar (sep_comm A B ▸ h)) fun m' hm' => hk m' (sep_comm B' A ▸ sep_al hm')

variable {F : SubstExtraFrame} {hp : BitVec 64} {h0 h h' : FullHdr} {vs : ArrVals}
  {fl wv rp ws sh wso ws1 ws2 tmk trc : List (BitVec 32)}
  {Γ : Env} {Q : Post [i64]} {X : XPost}
private theorem to_tr (hm : TarjanSccOpen F hp h0 h vs R m) :
    TrOpen F hp h0 h vs.flags vs.watch_vec vs.repr vs.watch_stk vs.shrink_stk vs.wsort
      vs.work_stk1 vs.work_stk2 vs.tarjan_mark vs.tarjan_reach R m := hm
private theorem of_tr (hm : TrOpen F hp h0 h vs.flags vs.watch_vec vs.repr vs.watch_stk
    vs.shrink_stk vs.wsort vs.work_stk1 vs.work_stk2 vs.tarjan_mark vs.tarjan_reach R m) :
    TarjanSccOpen F hp h0 h vs R m := hm

private theorem tr_jnz_ult {x y : BitVec 64} {e₁ e₂ : Expr Val Cont [i64]}
    (ht : x.toNat < y.toNat → wp Γ Q X e₁ m) (hf : y.toNat ≤ x.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var x, .var y, ())) fun b =>
      .jnz (.var b.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => ht (by unfold BitVec.ult at h; exact of_decide_eq_true h))
    (fun h => hf (by unfold BitVec.ult at h; exact Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem tr_jnz_eq {n : Nat} {x c : BitVec n} {e₁ e₂ : Expr Val Cont [i64]}
    (ht : x = c → wp Γ Q X e₁ m) (hf : x ≠ c → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var x, .imm c, ())) fun b =>
      .jnz (.var b.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun h => ht (beq_iff_eq.mp h)) (fun h => hf (beq_eq_false_iff_ne.mp h))

private theorem tr_ld_h {off : Nat} {val : BitVec 64} {k : BitVec 64 → Expr Val Cont [i64]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : TrOpen F hp h0 h fl wv rp ws sh wso ws1 ws2 tmk trc R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m := by
  rcases ex_l (ex_l2 (ex_l4 (ex_l4 ⟨R, hm⟩))) with ⟨R', hm'⟩
  refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R') m := hm'
  rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk

private theorem tr_st_hdr {off : Nat} {v0 val : BitVec 64} {v : Arg Val i64}
    {k : Expr Val Cont [i64]} (hv : v.val = val) (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 val.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.1) k) m := by
  subst hv; refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem tr_st_h {off : Nat} {v0 val : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont [i64]}
    (hv : v.val = val) (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 val.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hm : TrOpen F hp h0 h fl wv rp ws sh wso ws1 ws2 tmk trc R m)
    (hk : ∀ m', TrOpen F hp h0 h' fl wv rp ws sh wso ws1 ws2 tmk trc R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.1) k) m :=
  sep_l4_u (sep_l4_u (sep_l2_u (sep_l_u (fun h1 k1 => tr_st_hdr hv hoff hslice hupd h1 k1)))) hm hk

private theorem tr_ld32 {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {k : BitVec 32 → Expr Val Cont [i64]} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : ∃ R, (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  Exists.elim hm fun _ h => head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (tr_addr4 hn) hlt h hk

private theorem tr_st32 {base idx : BitVec 64} {v : Arg Val i32} {val : BitVec 32}
    {xs : List (BitVec 32)} {n : Nat} {k : Expr Val Cont [i64]} (hv : v.val = val)
    (hn : idx.toNat = n) (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m := by
  subst hv; exact head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (tr_addr4 hn) hlt hm hk

private theorem tr_st32_trunc {base idx v64 : BitVec 64} {val : BitVec 32}
    {xs : List (BitVec 32)} {n : Nat} {k : Expr Val Cont [i64]} (hv : v64.setWidth 32 = val)
    (hn : idx.toNat = n) (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p =>
      .let_ (Op.mk (.trunc 64 32) (.var v64, ())) fun v =>
      .store (t := i32) (.var v.1) (.var p.1) k) m := by
  subst hv; exact head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i32) (by decide) (tr_addr4 hn) hlt hm hk

private theorem tr_ld_h3 {o0 o1 o2 : Nat} {v0 v1 v2 : BitVec 64}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (ho0 : o0 + 8 ≤ 1152) (hs0 : (h.toBytes.drop o0).take 8 = Int.toBytes 8 v0.toInt)
    (ho1 : o1 + 8 ≤ 1152) (hs1 : (h.toBytes.drop o1).take 8 = Int.toBytes 8 v1.toInt)
    (ho2 : o2 + 8 ≤ 1152) (hs2 : (h.toBytes.drop o2).take 8 = Int.toBytes 8 v2.toInt)
    (hm : TrOpen F hp h0 h fl wv rp ws sh wso ws1 ws2 tmk trc R m) (hk : wp Γ Q X (k v0 v1 v2) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 o0), ())) fun p0 =>
      .load i64 (.var p0.1) fun x0 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 o1), ())) fun p1 =>
      .load i64 (.var p1.1) fun x1 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 o2), ())) fun p2 =>
      .load i64 (.var p2.1) fun x2 => k x0 x1 x2) m :=
  tr_ld_h ho0 hs0 hm <| tr_ld_h ho1 hs1 hm <| tr_ld_h ho2 hs2 hm hk

private theorem tr_root_guard {root : BitVec 64} {e_enter e_s1 e_s2 : Expr Val Cont [i64]}
    (hm : TrOpen F hp h0 h fl wv rp ws sh wso ws1 ws2 tmk trc R m)
    (htmk : root.toNat < tmk.length) (hfl : root.toNat / 2 < fl.length)
    (h1 : tmk[root.toNat]'htmk ≠ 0#32 → wp Γ Q X e_s1 m)
    (h2 : tmk[root.toNat]'htmk = 0#32 → ((fl[root.toNat / 2]'hfl) &&& 1#32) = 0#32 →
      wp Γ Q X e_s2 m)
    (h3 : tmk[root.toNat]'htmk = 0#32 → ((fl[root.toNat / 2]'hfl) &&& 1#32) ≠ 0#32 →
      wp Γ Q X e_enter m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var root, .imm 4#64, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (.var h0.tarjan_mark, .var o1.1, ())) fun p1 =>
      .load i32 (.var p1.1) fun tm =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var tm, .imm 0#32, ())) fun b1 =>
      .jnz (.var b1.1) (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
        .let_ (Op.mk (.lshr i64) (.var root, .var s.1, ())) fun d =>
        .let_ (Op.mk (.mul i64) (.var d.1, .imm 4#64, ())) fun o2 =>
        .let_ (Op.mk (.add i64) (.var h0.flags, .var o2.1, ())) fun p2 =>
        .load i32 (.var p2.1) fun fv => .let_ (Op.mk (.and i32) (.var fv, .imm 1#32, ())) fun af =>
        .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var af.1, .imm 0#32, ())) fun b2 =>
        .jnz (.var b2.1) e_enter e_s2) e_s1) m :=
  tr_ld32 rfl htmk (ex_r (ex_l2 ⟨R, hm⟩)) <| tr_jnz_eq (fun htm =>
    head_wp_sext_lit (by decide) (by decide : (1#32).signExtend 64 = 1#64) <|
    head_wp_lshr_imm rfl (by decide : (1#64).toNat % 64 = 1) <|
    tr_ld32 (tarjan_u64_ushr1_toNat root) hfl (ex_r (ex_l2 (ex_l4 (ex_l4 ⟨R, hm⟩)))) <|
    head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
      (fun hn => h3 htm (bne_iff_ne.mp hn)) (fun hz => h2 htm (bne_eq_false_iff_eq.mp hz))) h1

private theorem tr_root_init {root : BitVec 64} {reached rt32 r32 : BitVec 32} {off : Nat}
    {k : Tup Val [i32] → Tup Val [i32] → Expr Val Cont [i64]}
    (hm : TrOpen F hp h0 h fl wv rp ws sh wso ws1 ws2 tmk trc R m)
    (hws2 : 0 < ws2.length) (hwso : 0 < wso.length) (htmk : root.toNat < tmk.length)
    (htrc : root.toNat < trc.length) (hws1 : 0 < ws1.length) (htop0 : h.tmp_cnt.toNat = 0)
    (hrt32 : root.setWidth 32 = rt32) (hr32 : reached + 1#32 = r32) (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 h.tmp_cnt.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 (1#64).toInt ++ h.toBytes.drop (off + 8) =
      (h.set_tmp_cnt 1#64).toBytes)
    (hk : ∀ m', TrOpen F hp h0 (h.set_tmp_cnt 1#64) fl wv rp ws sh (wso.set 0 0#32)
      (ws1.set 0 rt32) (ws2.set 0 rt32) (tmk.set root.toNat r32) (trc.set root.toNat r32) R m' →
      wp Γ Q X (k (reached + 1#32, ()) (reached + 1#32, ())) m') :
    wp Γ Q X (.let_ (Op.mk (.add i32) (.var reached, .imm 1#32, ())) fun mr =>
      .let_ (Op.mk (.sext 32 64) (.imm 0#32, ())) fun z1 =>
      .let_ (Op.mk (.mul i64) (.var z1.1, .imm 4#64, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (.var h0.work_stk2, .var o1.1, ())) fun p1 =>
      .let_ (Op.mk (.trunc 64 32) (.var root, ())) fun r1 =>
      .store (t := i32) (.var r1.1) (.var p1.1)
      (.let_ (Op.mk (.sext 32 64) (.imm 0#32, ())) fun z2 =>
      .let_ (Op.mk (.mul i64) (.var z2.1, .imm 4#64, ())) fun o2 =>
      .let_ (Op.mk (.add i64) (.var h0.wsort, .var o2.1, ())) fun p2 =>
      .store (t := i32) (.imm 0#32) (.var p2.1)
      (.let_ (Op.mk (.add i32) (.var reached, .imm 1#32, ())) fun rc =>
      .let_ (Op.mk (.mul i64) (.var root, .imm 4#64, ())) fun o3 =>
      .let_ (Op.mk (.add i64) (.var h0.tarjan_mark, .var o3.1, ())) fun p3 =>
      .store (t := i32) (.var rc.1) (.var p3.1)
      (.let_ (Op.mk (.mul i64) (.var root, .imm 4#64, ())) fun o4 =>
      .let_ (Op.mk (.add i64) (.var h0.tarjan_reach, .var o4.1, ())) fun p4 =>
      .store (t := i32) (.var rc.1) (.var p4.1)
      (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p5 =>
      .load i64 (.var p5.1) fun tc1 => .let_ (Op.mk (.mul i64) (.var tc1, .imm 4#64, ())) fun o5 =>
      .let_ (Op.mk (.add i64) (.var h0.work_stk1, .var o5.1, ())) fun p6 =>
      .let_ (Op.mk (.trunc 64 32) (.var root, ())) fun r2 =>
      .store (t := i32) (.var r2.1) (.var p6.1)
      (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p7 =>
      .load i64 (.var p7.1) fun tc2 => .let_ (Op.mk (.add i64) (.var tc2, .imm 1#64, ())) fun tc3 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p8 =>
      .store (t := i64) (.var tc3.1) (.var p8.1) (k mr rc))))))) m := by
  have htc_z : h.tmp_cnt = 0#64 := BitVec.eq_of_toNat_eq htop0
  have htc1 : h.tmp_cnt + 1#64 = 1#64 := by rw [htc_z]; rfl
  exact head_wp_add rfl rfl <|
    head_wp_sext_lit (by decide) (by decide : (0#32).signExtend 64 = 0#64) <|
    sep_l2_u (sep_l_u (sep_r_u (fun h1 k1 => tr_st32_trunc hrt32 rfl hws2 h1 k1))) hm
    fun m1 hm1 => head_wp_sext_lit (by decide) (by decide : (0#32).signExtend 64 = 0#64) <|
    sep_l4_u (sep_l_u (sep_r_u (fun h2 k2 => tr_st32 rfl rfl hwso h2 k2))) hm1
    fun m2 hm2 => head_wp_add rfl rfl <|
    sep_l2_u (sep_r_u (fun h3 k3 => tr_st32 hr32 rfl htmk h3 k3)) hm2 fun m3 hm3 =>
    sep_l_u (sep_r_u (fun h4 k4 => tr_st32 hr32 rfl htrc h4 k4)) hm3 fun m4 hm4 =>
    tr_ld_h hoff hslice hm4 <|
    sep_l4_u (sep_r_u (fun h5 k5 => tr_st32_trunc hrt32 htop0 hws1 h5 k5)) hm4
    fun m5 hm5 => tr_ld_h hoff hslice hm5 <| head_wp_add rfl rfl <|
    tr_st_h htc1 hoff hslice hupd hm5 hk

private theorem tarjanScc_close_ant {F : SubstExtraFrame} (hF : TarjanExtraFrameOk F)
    {hp s_ticks : BitVec 64} {h0 h4 : FullHdr} (heq : TarjanHdrEq h0 h4) {vs : ArrVals}
    {R : Mem 64 → Prop} {mk : Mem 64} (hm : TarjanSccOpen F hp h0 (h4.set_ant_sz s_ticks) vs R mk) :
    (SubstMem hp (h4.set_ant_sz s_ticks) tarjanSccArrs vs ⋆
      F hp (h4.set_ant_sz s_ticks) ⋆ R) mk := by
  let h4' := h4.set_ant_sz s_ticks; have hfr := (tarjanHdrEq_denseFrame heq).cfg
  have htarj : h4' = (((h0.set_tmp_cnt h4'.tmp_cnt).set_inconsistent h4'.inconsistent).set_res_sz
      h4'.res_sz).set_ant_sz h4'.ant_sz := by dsimp only [h4']; rw [heq]; cases h0; rfl
  rw [← hF hp h0 h4' htarj]
  dsimp only [SubstMem, tarjanSccArrs, ArrSet, List.map, ArrSet.sepL, arrAtom]
  have h1 : h4'.flags = h0.flags := congrArg FullHdrCfg.flags hfr
  have h2 : h4'.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hfr
  have h3 : h4'.repr = h0.repr := congrArg FullHdrCfg.repr hfr
  have h4w : h4'.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hfr
  have h5 : h4'.shrink_stk = h0.shrink_stk := congrArg FullHdrCfg.shrink_stk hfr
  have h6 : h4'.wsort = h0.wsort := congrArg FullHdrCfg.wsort hfr
  have h7 : h4'.work_stk1 = h0.work_stk1 := congrArg FullHdrCfg.work_stk1 hfr
  have h8 : h4'.work_stk2 = h0.work_stk2 := congrArg FullHdrCfg.work_stk2 hfr
  have h9 : h4'.tarjan_mark = h0.tarjan_mark := congrArg FullHdrCfg.tarjan_mark hfr
  have h10 : h4'.tarjan_reach = h0.tarjan_reach := congrArg FullHdrCfg.tarjan_reach hfr
  rw [h1, h2, h3, h4w, h5, h6, h7, h8, h9, h10, sep_emp, ← sep_assoc, ← sep_assoc,
    ← sep_assoc, ← sep_assoc, ← sep_assoc, ← sep_assoc, ← sep_assoc, ← sep_assoc, ← sep_assoc]
  exact hm
end Kit

/-! ## 2. Main Framed & Canonical WP Soundness Theorems -/

/-- Framed WP soundness proof for `kissat_determine_representatives`. -/
public theorem kissat_determine_representatives_wp_framed (Γ : Env) (F : SubstExtraFrame)
    (P_w : List (List Nat) → List (BitVec 32) → List (BitVec 32) → Prop)
    (hF : TarjanExtraFrameOk F)
    (hPop : Γ.Has "kissat_tarjan_pop_scc" (tarjanPopSccSpecWith F P_w)) :
    ∀ args m Q X, tarjanSccSpecWith F P_w args m Q X →
      Func.wp Γ kissat_determine_representatives_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F_cur, h0, ar, vs0, R, hb0, hlen0, hPw, hwat0, hinc0_u, hm0, hQ⟩
  have h2cv32 := tr_2cv_lt32 hb0
  have hnl_eq : (h0.cur_vars <<< 1#64).toNat = 2 * h0.cur_vars.toNat :=
    tarjan_u64_shl1_toNat h0.cur_vars (Nat.lt_trans h2cv32 (by decide))
  have hm := to_tr (tarjanScc_mem_open hF (tarjanHdrEq_refl h0) hm0)
  clear hm0; unfold Func.wp kissat_determine_representatives_body
  refine tr_ld_h (by decide) (FullHdr.slice_cur_vars h0) hm <|
    head_wp_sext_lit (by decide) (by decide : (1#32).signExtend 64 = 1#64) <|
    head_wp_shl_imm (va := h0.cur_vars) rfl (by decide : (1#64).toNat % 64 = 1) <|
    tr_ld_h3 (by decide) (FullHdr.slice_repr h0) (by decide) (FullHdr.slice_tarjan_mark h0)
      (by decide) (FullHdr.slice_tarjan_reach h0) hm <|
    tr_ld_h3 (by decide) (FullHdr.slice_work_stk1 h0) (by decide) (FullHdr.slice_work_stk2 h0)
      (by decide) (FullHdr.slice_wsort h0) hm <|
    tr_ld_h3 (by decide) (FullHdr.slice_watch_vec h0) (by decide) (FullHdr.slice_watch_stk h0)
      (by decide) (FullHdr.slice_flags h0) hm ?_
  refine wp_loop_inv (ts := [i64])
    (fun p ml => ∃ vs, TarjanInitPure h0 vs0 vs p.1.toNat ∧ TarjanSccOpen F hp h0 h0 vs R ml)
    (fun p _ => 2 * h0.cur_vars.toNat - p.1.toNat) ?_ ?_
  · intro _ hJ
    exact head_wp_jump rfl rfl <| hJ (0#64, ()) m
      ⟨vs0, ⟨hlen0, rfl, rfl, rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
        of_tr hm⟩
  rintro _ ⟨i, ⟨⟩⟩ ml ⟨vs, hpi, hml⟩ hJ
  clear hm; have hml := to_tr hml
  rcases hpi with ⟨hlen_i, hfl_i, hwv_i, hws_i, hi_le, hinit⟩
  rw [Blocks.get_here]; dsimp only
  refine tr_jnz_ult (fun hc => ?_) (fun hc => ?_)
  · have hi_lt : i.toNat < 2 * h0.cur_vars.toNat := hnl_eq ▸ hc
    have hi_mv : i.toNat < 2 * h0.max_vars.toNat := tr_lt_2mv hb0 hi_lt
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := tr_add1_64 hi_lt h2cv32
    refine sep_l4_u (sep_l4_u (sep_r_u (fun h hk =>
      tr_st32 rfl rfl ((hlen_i .repr (by decide)).symm ▸ hi_mv) h hk))) hml fun m1 hm1 =>
      sep_l2_u (sep_r_u (fun h hk =>
        tr_st32 rfl rfl ((hlen_i .tarjan_mark (by decide)).symm ▸ hi_mv) h hk)) hm1 fun m2 hm2 =>
      sep_l_u (sep_r_u (fun h hk =>
        tr_st32 rfl rfl ((hlen_i .tarjan_reach (by decide)).symm ▸ hi_mv) h hk)) hm2 fun m3 hm3 =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      hJ (i + 1#64, ()) m3 (hi1.symm ▸ tr_sub_succ hi_lt) ?_
    obtain ⟨hlen1, hinit1⟩ := tarjan_init_step hb0 hlen_i hi_lt hinit
    exact ⟨{ vs with
        repr := vs.repr.set i.toNat 0xFFFFFFFF#32, tarjan_mark := vs.tarjan_mark.set i.toNat 0#32
        tarjan_reach := vs.tarjan_reach.set i.toNat 0#32 },
      ⟨hlen1, hfl_i, hwv_i, hws_i, hi1.symm ▸ Nat.succ_le_of_lt hi_lt, hi1.symm ▸ hinit1⟩,
      of_tr hm3⟩
  · have hi_eq : i.toNat = 2 * h0.cur_vars.toNat := Nat.le_antisymm hi_le (hnl_eq ▸ hc)
    refine tr_st_h rfl (by decide) (FullHdr.slice_tmp_cnt h0) (FullHdr.set_tmp_cnt_toBytes h0 0#64)
      hml fun m_tc hm_tc => tr_st_h rfl (by decide) (FullHdr.slice_res_sz (h0.set_tmp_cnt 0#64))
      (FullHdr.set_res_sz_toBytes (h0.set_tmp_cnt 0#64) 0#64) hm_tc fun m_rs hm_rs => ?_
    refine wp_loop_inv (ts := [i32, i64, i64])
      (fun p ml2 => ∃ h vs', TarjanOuterPure F_cur ar h0 h vs0 vs' p.1.toNat p.2.2.1.toNat ∧
        TarjanSccOpen F hp h0 h vs' R ml2)
      (fun p _ => 2 * h0.cur_vars.toNat - p.2.2.1.toNat) ?_ ?_
    · intro _ hJ2
      have he := tarjan_empty_dfs_inv (ar := ar) hlen_i hfl_i hwv_i hws_i hinc0_u
        (fun l hl => hinit l (hi_eq.symm ▸ hl))
      exact head_wp_jump rfl rfl <| hJ2 (0#32, 0#64, 0#64, ()) m_rs
        ⟨(h0.set_tmp_cnt 0#64).set_res_sz 0#64, vs, ⟨Nat.zero_le _, he.1, he.2⟩, of_tr hm_rs⟩
    rintro _ ⟨reached, s_ticks, root, ⟨⟩⟩ ml2 ⟨h, vs2, ⟨hrt_le, hbase, hdfs_imp⟩, hml2⟩ hJ2
    clear hml hinit hJ; have hml2 := to_tr hml2
    rw [Blocks.get_here]; dsimp only
    refine wp_join0 (fun mj => ∃ hf vsf,
      TarjanLoopBase F_cur h0 hf vs0 vsf ∧ TarjanSccOpen F hp h0 hf vsf R mj) ?_ ?_
    · rintro _ mj ⟨hf, vsf, hbasef, hmj⟩
      clear hml2 hbase hdfs_imp hJ2; rw [Blocks.get_here]
      refine wp_loop_inv (ts := [i64])
        (fun p mk => ∃ h4 vs4, TarjanFillPure F_cur h0 hf h4 vs0 vsf vs4 p.1.toNat ∧
          TarjanSccOpen F hp h0 h4 vs4 R mk)
        (fun p _ => 2 * h0.cur_vars.toNat - p.1.toNat) ?_ ?_
      · intro _ hJ4
        exact head_wp_jump rfl rfl <| hJ4 (0#64, ()) mj
          ⟨hf, vsf, ⟨hbasef.1, hbasef.2.1, rfl, rfl, rfl, hbasef.2.2.1, hbasef.2.2.2.1,
            hbasef.2.2.2.2.1, Nat.zero_le _, hbasef.2.2.2.2.2.2.1,
            fun _ h => absurd h (Nat.not_lt_zero _)⟩, hmj⟩
      rintro _ ⟨idx, ⟨⟩⟩ mk ⟨h4, vs4, hpf, hmk⟩ hJ4
      clear hmj; have hmk := to_tr hmk
      rcases hpf with ⟨hhdr, hlen, hinc, hrsz, hsh, hfl, hwv, hws, hidx_le, hpr, hfill⟩
      have hrp4 : vs4.repr.length = 2 * h0.max_vars.toNat := tr_alen hhdr hlen .repr (by decide)
      rw [Blocks.get_here]; dsimp only
      refine tr_jnz_ult (fun hc => ?_) (fun hc => ?_)
      · have hidx_lt : idx.toNat < 2 * h0.cur_vars.toNat := hnl_eq ▸ hc
        have hidx_mv : idx.toNat < 2 * h0.max_vars.toNat := tr_lt_2mv hb0 hidx_lt
        have hidx1 : (idx + 1#64).toNat = idx.toNat + 1 := tr_add1_64 hidx_lt h2cv32
        refine wp_join0 (fun m4a => ∃ vs5, ArrLensOk h4 tarjanSccArrs vs5 ∧
          vs5.shrink_stk = vsf.shrink_stk ∧ vs5.flags = vs0.flags ∧ vs5.watch_vec = vs0.watch_vec ∧
          vs5.watch_stk = vs0.watch_stk ∧ vs5.tarjan_mark = vs4.tarjan_mark ∧
          vs5.tarjan_reach = vs4.tarjan_reach ∧ PartialReprInv F_cur h0.cur_vars.toNat vs5.repr ∧
          vs5.repr[idx.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
          (∀ l < idx.toNat, vs5.repr[l]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) ∧
          TarjanSccOpen F hp h0 h4 vs5 R m4a) ?_ ?_
        · rintro _ m4a ⟨vs5, hlen5, hsh5, hfl5, hwv5, hws5, htmk5e, htrc5e, hpr5, hfi, hfp, hm4a⟩
          clear hmk; have hm4a := to_tr hm4a; rw [Blocks.get_here]
          refine sep_l2_u (sep_r_u (fun h hk => tr_st32 rfl rfl
            ((tr_alen hhdr hlen5 .tarjan_mark (by decide)).symm ▸ hidx_mv) h hk)) hm4a
            fun m5 hm5 => sep_l_u (sep_r_u (fun h hk => tr_st32 rfl rfl
              ((tr_alen hhdr hlen5 .tarjan_reach (by decide)).symm ▸ hidx_mv) h hk)) hm5
            fun m6 hm6 => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
              hJ4 (idx + 1#64, ()) m6 (hidx1.symm ▸ tr_sub_succ hidx_lt) ?_
          obtain ⟨hlen6, hfill6⟩ := tarjan_fill_zero_step hb0 hhdr hlen5 hfi
            (fun l hl => ⟨hfp l hl, by rw [htmk5e]; exact (hfill l hl).2.1,
              by rw [htrc5e]; exact (hfill l hl).2.2⟩) hidx_lt
          exact ⟨h4, { vs5 with
              tarjan_mark := vs5.tarjan_mark.set idx.toNat 0#32
              tarjan_reach := vs5.tarjan_reach.set idx.toNat 0#32 },
            ⟨hhdr, hlen6, hinc, hrsz, hsh5, hfl5, hwv5, hws5,
              hidx1.symm ▸ Nat.succ_le_of_lt hidx_lt, hpr5, hidx1.symm ▸ hfill6⟩, of_tr hm6⟩
        · intro _ hRep
          have hrp_lt : idx.toNat < vs4.repr.length := hrp4.symm ▸ hidx_mv
          refine tr_ld32 rfl hrp_lt (ex_r (ex_l4 (ex_l4 ⟨R, hmk⟩))) <|
            tr_jnz_eq (fun _ => ?_) (fun hne => ?_)
          · refine sep_l4_u (sep_l4_u (sep_r_u (fun h hk =>
              tr_st32_trunc (tr_sw32 (Nat.lt_trans hidx_lt h2cv32)) rfl hrp_lt h hk))) hmk
              fun m5 hm5 => head_wp_jump rfl rfl <| hRep m5 ?_
            obtain ⟨hlen5, hpr5, hfi, hfp⟩ :=
              tarjan_fill_set_repr hb0 hhdr hlen hpr (fun l hl => (hfill l hl).1) hidx_lt
            exact ⟨{ vs4 with repr := vs4.repr.set idx.toNat (BitVec.ofNat 32 idx.toNat) },
              hlen5, hsh, hfl, hwv, hws, rfl, rfl, hpr5, hfi, hfp, of_tr hm5⟩
          · exact head_wp_jump rfl rfl <| hRep mk ⟨vs4, hlen, hsh, hfl, hwv, hws, rfl, rfl, hpr,
              (by rw [← tr_getD hrp_lt]; exact hne), fun l hl => (hfill l hl).1, of_tr hmk⟩
      · have hidx_eq : idx.toNat = 2 * h0.cur_vars.toNat := Nat.le_antisymm hidx_le (hnl_eq ▸ hc)
        refine tr_st_h rfl (by decide) (FullHdr.slice_ant_sz h4)
          (FullHdr.set_ant_sz_toBytes h4 s_ticks) hmk fun m_ant hm_ant =>
          tr_ld_h (by decide) (FullHdr.slice_res_sz (h4.set_ant_sz s_ticks)) hm_ant <|
          head_wp_ret rfl ?_
        let h4' := h4.set_ant_sz s_ticks
        have h4_eq : h4' =
            (((h0.set_tmp_cnt h4.tmp_cnt).set_inconsistent h4.inconsistent).set_res_sz
              h4.res_sz).set_ant_sz s_ticks := congrArg (·.set_ant_sz s_ticks) hhdr
        let vs' : ArrVals := { vs0 with
          repr := vs4.repr, tarjan_mark := vs4.tarjan_mark, tarjan_reach := vs4.tarjan_reach,
          work_stk1 := vs4.work_stk1, work_stk2 := vs4.work_stk2, wsort := vs4.wsort,
          shrink_stk := vs4.shrink_stk }
        have hlen' : ArrLensOk h4 tarjanSccArrs vs' :=
          tarjan_arrLensOk_upd hhdr hhdr hlen rfl rfl rfl rfl rfl rfl rfl hfl.symm hwv.symm hws.symm
        have hlen4' : ArrLensOk h4' tarjanSccArrs vs' := fun a ha => by
          rw [expectedArrLen_congr_hdr (rfl : h4.CfgEq h4')]; exact hlen' a ha
        have hclose : (SubstMem hp h4' tarjanSccArrs vs' ⋆ F hp h4' ⋆ R) m_ant := by
          refine tarjanScc_close_ant hF hhdr (of_tr ?_)
          dsimp only [vs']; rw [← hfl, ← hwv, ← hws]; exact hm_ant
        exact hQ h4.res_sz h4.tmp_cnt h4.inconsistent h4.res_sz s_ticks vs4.repr vs4.tarjan_mark
          vs4.tarjan_reach vs4.work_stk1 vs4.work_stk2 vs4.wsort vs4.shrink_stk m_ant
          (h4_eq ▸ hlen4') rfl (by rw [hrsz]; exact hbasef.2.2.2.2.2.1)
          (fun hne => hbasef.2.2.2.2.2.2.2.2 (hinc ▸ hne))
          (by rw [hsh, hrsz]; exact hbasef.2.2.2.2.2.2.2.1)
          (fun _ => tarjan_fill_to_reprEquiv hb0 hrp4 hpr fun l hl => (hfill l (hidx_eq ▸ hl)).1)
          (fun l hl => (hfill l (hidx_eq ▸ hl)).2) (h4_eq ▸ hclose)
    intro _ hExit
    refine tr_jnz_ult (fun hc1 => ?_) (fun _ =>
      head_wp_jump rfl rfl <| hExit ml2 ⟨h, vs2, hbase, of_tr hml2⟩)
    refine tr_ld_h (by decide) (FullHdr.slice_inconsistent h) hml2 <|
      tr_jnz_eq (fun hinc_z => ?_) (fun _ =>
        head_wp_jump rfl rfl <| hExit ml2 ⟨h, vs2, hbase, of_tr hml2⟩)
    have hrt_lt : root.toNat < 2 * h0.cur_vars.toNat := hnl_eq ▸ hc1
    have hrt_mv : root.toNat < 2 * h0.max_vars.toNat := tr_lt_2mv hb0 hrt_lt
    have hrt1 : (root + 1#64).toNat = root.toNat + 1 := tr_add1_64 hrt_lt h2cv32
    obtain ⟨htop0, hdfs⟩ := hdfs_imp hinc_z
    refine wp_join_group (ts := [i32, i64])
      (fun p mj => ∃ h' vs', TarjanLoopBase F_cur h0 h' vs0 vs' ∧
        (h'.inconsistent = 0#64 → h'.tmp_cnt.toNat = 0 ∧
          TarjanDfsInv F_cur ar h0 h' vs0 vs' 0 1 p.1.toNat 0) ∧
        TarjanSccOpen F hp h0 h' vs' R mj) ?_ ?_
    · rintro _ ⟨rch', s_ticks', ⟨⟩⟩ mj ⟨h', vs', hbase', hdfs', hmj⟩
      clear hml2; rw [Blocks.get_here]; dsimp only
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hJ2 (rch', s_ticks', root + 1#64, ()) mj (hrt1.symm ▸ tr_sub_succ hrt_lt)
          ⟨h', vs', ⟨hrt1.symm ▸ Nat.succ_le_of_lt hrt_lt, hbase', hdfs'⟩, hmj⟩
    intro Jskip hSkip
    have htmk_lt : root.toNat < vs2.tarjan_mark.length :=
      (tr_alen hbase.1 hbase.2.1 .tarjan_mark (by decide)).symm ▸ hrt_mv
    have htrc_lt : root.toNat < vs2.tarjan_reach.length :=
      (tr_alen hbase.1 hbase.2.1 .tarjan_reach (by decide)).symm ▸ hrt_mv
    have hfl_lt : root.toNat / 2 < vs2.flags.length :=
      (tr_alen hbase.1 hbase.2.1 .flags (by decide)).symm ▸ tr_div2_lt hrt_mv
    have h0_mv : 0 < 2 * h0.max_vars.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hrt_mv
    refine tr_root_guard hml2 htmk_lt hfl_lt
      (fun _ => head_wp_jump rfl rfl <| hSkip (reached, s_ticks, ()) ml2
        ⟨h, vs2, hbase, hdfs_imp, of_tr hml2⟩)
      (fun _ _ => head_wp_jump rfl rfl <| hSkip (reached, s_ticks, ()) ml2
        ⟨h, vs2, hbase, hdfs_imp, of_tr hml2⟩)
      (fun htm hfl_nz => ?_)
    have htmk0 : (vs2.tarjan_mark[root.toNat]?.getD 0#32).toNat = 0 := by
      rw [← tr_getD htmk_lt, htm]; rfl
    have hact_rt : activeLit h0 vs0 root.toNat := by
      refine ⟨hrt_lt, ?_⟩; rw [← hbase.2.2.1, ← tr_getD hfl_lt]; exact hfl_nz
    have hr_lt32 : reached.toNat + 1 < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (hdfs.reached_lt_of_unvisited hrt_lt htmk0)) h2cv32
    have hr1 : (reached + 1#32).toNat = reached.toNat + 1 := bv32_add1_bv_toNat hr_lt32
    refine tr_root_init hml2
      ((tr_alen hbase.1 hbase.2.1 .work_stk2 (by decide)).symm ▸ h0_mv)
      ((tr_alen hbase.1 hbase.2.1 .wsort (by decide)).symm ▸ h0_mv) htmk_lt htrc_lt
      ((tr_alen hbase.1 hbase.2.1 .work_stk1 (by decide)).symm ▸ h0_mv) htop0
      (tr_sw32 (Nat.lt_trans hrt_lt h2cv32)) (tr_add1_32 hr_lt32) (by decide)
      (FullHdr.slice_tmp_cnt h) (FullHdr.set_tmp_cnt_toBytes h 1#64) fun m6 hm6 => ?_
    have hinit_r := tarjan_init_root hb0 hwat0 hdfs htop0 hact_rt htmk0
    exact tarjan_dfs_loop hF hPop hb0 hPw hwat0 hnl_eq hrt_lt hr1 hinit_r.2 (of_tr hm6)
      (fun rch' st' mj hpost => hSkip (rch', st', ()) mj hpost)

/-- Canonical FrameCalc WP soundness proof for `kissat_determine_representatives`. -/
public theorem kissat_determine_representatives_wp (Γ : Env)
    (hPop : Γ.Has "kissat_tarjan_pop_scc" tarjanPopSccSpec) :
    ∀ args m Q X, tarjanSccSpec args m Q X →
      Func.wp Γ kissat_determine_representatives_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F_cur, h, ar, vs, R, hb, hlen, hwat, hinc, hm, hQ⟩
  refine kissat_determine_representatives_wp_framed Γ substEmpFrame (fun _ _ _ => True)
    substEmpFrame_tarjan_ok
    (fun a m' Q' X' hs => hPop a m' Q' X' (tarjanPopSccSpecWith_of_spec a m' Q' X' hs))
    (hp, ()) m Q X ⟨F_cur, h, ar, vs, R, hb, hlen, trivial, hwat, hinc,
      (by dsimp only [substEmpFrame]; rw [sep_emp]; exact hm),
      fun r tc' inc' rsz' asz' repr' tmk' trc' ws1' ws2' wsort' sstk' m' hl' hr hrl hiu hus hrep
          hclr hm' =>
        hQ r tc' inc' rsz' asz' repr' tmk' trc' ws1' ws2' wsort' sstk' m' hl' hr hrl hiu hus hrep
          hclr (by dsimp only [substEmpFrame] at hm'; rw [sep_emp] at hm'; exact hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
