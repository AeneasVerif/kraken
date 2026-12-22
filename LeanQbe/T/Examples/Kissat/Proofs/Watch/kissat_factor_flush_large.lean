/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Deps
public import LeanQbe.T.Examples.Kissat.Src.Watch
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_factor_flush_large`
(`Proofs.Watch.kissat_factor_flush_large`)

Verifies `Src.Watch.kissat_factor_flush_large_body` against `Spec.Watch.factorFlushLargeSpec`
via direct `O(1)` `FC.Head` steps.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

private def FfMem (hp : BitVec 64) (h : FullHdr) (wu : BitVec 64)
    (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((h.set_wusable wu).At hp) ⋆
    (array (t := i32) h.watch_vec wvec ⋆
      (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.wsort wsort ⋆ R)))

private theorem ff_set_wu_self (h : FullHdr) : h.set_wusable h.wusable = h := by cases h; rfl
private theorem ff_set_wu_wu (h : FullHdr) (a b : BitVec 64) :
    (h.set_wusable a).set_wusable b = h.set_wusable b := by cases h; rfl
private theorem ff_set_wlen_self (h : FullHdr) : h.set_wlen h.wlen = h := by cases h; rfl

private theorem ffMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h watchPushArrs vs ⋆ R) m) :
    FfMem hp h h.wusable vs.watch_vec vs.watch_stk vs.wsort R m := by
  rw [FfMem, ff_set_wu_self]
  simpa only [watchPushArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp, sep_assoc]
    using hm

private theorem ffMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FfMem hp (h.set_wlen wlen') wu' wvec' wstk' wsort' R m) :
    (Eq ((factorFlushHdr h wlen' wu').At hp) ⋆ ArrSet (factorFlushHdr h wlen' wu') watchPushArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') ⋆ R) m := by
  have harr : ArrSet (factorFlushHdr h wlen' wu') watchPushArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') =
      (array (t := i32) (h.set_wlen wlen').watch_vec wvec' ⋆
        (array (t := i32) (h.set_wlen wlen').watch_stk wstk' ⋆
          array (t := i32) (h.set_wlen wlen').wsort wsort')) := by
    simp only [watchPushArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp]; rfl
  rw [harr]; simpa only [FfMem, factorFlushHdr, sep_assoc] using hm

/-! ## 1. Pure Arithmetic & `FC.Head` Memory Micro-Kit -/

private theorem ff_add_lt_of_lt_sub {a b c : Nat} (hle : a ≤ c) (hlt : b < c - a) : a + b < c := by
  have h := Nat.add_lt_add_left hlt a; rwa [Nat.add_sub_of_le hle] at h
private theorem ff_mul2_add1_lt {l cv mx : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mx) :
    2 * l + 1 < 4 * mx := by
  have h1 : 2 * (l + 1) ≤ 2 * (2 * cv) := Nat.mul_le_mul_left 2 hl
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans h1 (Nat.mul_le_mul_left 4 hcv))
private theorem ff_addr4 (b idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq (by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm])
private theorem ff_ofNat_add1 (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := (BitVec.ofNat_add n 1).symm
private theorem ff_shl1_ofNat {l : Nat} (h : 2 * l < 2 ^ 64) :
    (BitVec.ofNat 64 l <<< (1 : Nat)).toNat = 2 * l := by
  have hl64 : l < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left l (by decide)) h
  rw [wt_bv64_shl1 (by rw [wt_bv64_ofNat hl64]; exact h), wt_bv64_ofNat hl64]
private theorem ff_shl1_add1_ofNat {l : Nat} (h : 2 * l + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 l <<< (1 : Nat) + 1#64).toNat = 2 * l + 1 := by
  have h2 : 2 * l < 2 ^ 64 := Nat.lt_trans (Nat.lt_succ_self _) h
  rw [wt_bv64_add1 (by rw [ff_shl1_ofNat h2]; exact h), ff_shl1_ofNat h2]

private theorem ff_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem ff_ld_r {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, Q m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  ff_ld_l (sep_comm P Q ▸ hm) hl
private theorem ff_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem ff_st_r {P Q Q' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hs : ∀ {m1}, Q m1 → storeOk m1 t a ∧ Q' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ Q') (storeMem m t a v) :=
  let ⟨h1, h2⟩ := ff_st_l (sep_comm P Q ▸ hm) hs; ⟨h1, sep_comm Q' P ▸ h2⟩
private theorem ff_hdr_sl {hp : BitVec 64} {h0 : FullHdr} {v : BitVec 64} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt)
    (hh : h0.At hp = m1) :
    (bytes (hp + BitVec.ofNat 64 off) (Int.toBytes 8 v.toInt) ⋆
      (bytes hp (h0.toBytes.take off) ⋆
        bytes (hp + BitVec.ofNat 64 (off + 8)) (h0.toBytes.drop (off + 8)))) m1 := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; exact hsp ▸ (show bytes hp h0.toBytes m1 from hh)
private theorem ff_hdr_st_base {hp : BitVec 64} {h0 h1 : FullHdr} {v0 v : BitVec 64} {off : Nat}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h0.At hp = m1) : storeOk m1 i64 (hp + BitVec.ofNat 64 off) ∧
    Eq (h1.At hp) (storeMem m1 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h0; have hr := store_cell64 v (ff_hdr_sl hoff hs hh)
  refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hupd, bytes_slice_replace hp h0.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2

section HeadKit
variable {Γ : Env} {Q : Post []} {X : XPost} {hp : BitVec 64} {h : FullHdr} {wu : BitVec 64}
  {wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
private theorem ff_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont []}
    (hoff : off + 8 ≤ 1152)
    (hs : ((h.set_wusable wu).toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : FfMem hp h wu wvec wstk wsort R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl <|
    head_wp_load rfl (ff_ld_l hm fun h1 => loadVal_cell64 (ff_hdr_sl hoff hs h1)) hk
private theorem ff_st_wu {v : Val i64} {k : Expr Val Cont []}
    (hm : FfMem hp h wu wvec wstk wsort R m)
    (hk : ∀ m', FfMem hp h v wvec wstk wsort R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 464), ())) fun p =>
      .store (.var v) (.var p.1) k) m := by
  have hs := ff_st_l hm (ff_hdr_st_base (v := v) (by decide) (h.set_wusable wu).slice_wusable
    (by rw [(h.set_wusable wu).set_wusable_toBytes v, ff_set_wu_wu]))
  exact head_wp_add rfl rfl ⟨hs.1, hk _ hs.2⟩
private theorem ff_ld32 {base idx : BitVec 64} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont []} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl (ff_addr4 base idx hn ▸ hl) hk
private theorem ff_ld_wvec {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : FfMem hp h wu wvec wstk wsort R m) (hn : idx.toNat = n) (hi : n < wvec.length) :
    wp Γ Q X (k (wvec[n]'hi)) m → wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ()))
      fun o => .let_ (Op.mk (.add i64) (.var h.watch_vec, .var o.1, ())) fun p =>
        .load i32 (.var p.1) k) m :=
  ff_ld32 hn (ff_ld_r hm (loadVal_array (by decide) hi))
private theorem ff_ld_wstk {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : FfMem hp h wu wvec wstk wsort R m) (hn : idx.toNat = n) (hi : n < wstk.length) :
    wp Γ Q X (k (wstk[n]'hi)) m → wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ()))
      fun o => .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o.1, ())) fun p =>
        .load i32 (.var p.1) k) m :=
  ff_ld32 hn (ff_ld_r hm fun h1 => ff_ld_r h1 (loadVal_array (by decide) hi))
private theorem ff_st_wvec_sub {idx a b : BitVec 64} {n : Nat} {k : Expr Val Cont []}
    (hm : FfMem hp h wu wvec wstk wsort R m) (hn : idx.toNat = n) (hi : n < wvec.length)
    (hk : ∀ m', FfMem hp h wu (wvec.set n ((a - b).setWidth 32)) wstk wsort R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_vec, .var o.1, ())) fun p =>
      .let_ (Op.mk (.sub i64) (.var a, .var b, ())) fun d =>
      .let_ (Op.mk (.trunc 64 32) (.var d.1, ())) fun tv =>
        .store (.var tv.1) (.var p.1) k) m :=
  let hs := ff_st_r hm (store_array (t := i32) ((a - b).setWidth 32) (by decide) hi)
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_sub (va := a) (vb := b) rfl rfl <|
    head_wp_trunc (va := a - b) rfl (by decide)
    ⟨ff_addr4 h.watch_vec idx hn ▸ hs.1, hk _ (ff_addr4 h.watch_vec idx hn ▸ hs.2)⟩
private theorem ff_st_wstk {idx : BitVec 64} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont []}
    (hm : FfMem hp h wu wvec wstk wsort R m) (hn : idx.toNat = n) (hi : n < wstk.length)
    (hk : ∀ m', FfMem hp h wu wvec (wstk.set n v.val) wsort R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o.1, ())) fun p =>
        .store v (.var p.1) k) m :=
  let hs := ff_st_r hm fun h1 => ff_st_r h1 (store_array v.val (by decide) hi)
  head_wp_mul rfl rfl <| head_wp_add rfl rfl
    ⟨ff_addr4 h.watch_stk idx hn ▸ hs.1, hk _ (ff_addr4 h.watch_stk idx hn ▸ hs.2)⟩
private theorem ff_shl1 {a : BitVec 64} {k : K1 [] i64} (h : wp Γ Q X (k (a <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun p =>
      .let_ (Op.mk (.shl i64) (.var a, .var p.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl (by decide) h
private theorem ff_add {a b : BitVec 64} {k : K1 [] i64} (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .var b, ())) k) m :=
  head_wp_add (va := a) (vb := b) rfl rfl h
private theorem ff_add1 {a : BitVec 64} {k : K1 [] i64} (h : wp Γ Q X (k (a + 1#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .imm 1#64, ())) k) m :=
  head_wp_add (va := a) (vb := 1#64) rfl rfl h
private theorem ff_zext {a : BitVec 32} {k : K1 [] i64} (h : wp Γ Q X (k (a.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var a, ())) k) m :=
  head_wp_zext (va := a) rfl (by decide) h
private theorem ff_jmp_add1 {J : Cont [i64]} {n : Nat}
    (h : J (BitVec.ofNat 64 (n + 1), ()) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var (BitVec.ofNat 64 n), .imm 1#64, ())) fun p =>
      .jump J (.var p.1, ())) m :=
  ff_add1 <| head_wp_jump rfl rfl (by dsimp only [Arg.val, vals]; rw [ff_ofNat_add1]; exact h)
private theorem ff_jnz_ult {a b : BitVec 64} {e1 e2 : Expr Val Cont []}
    (h1 : a.toNat < b.toNat → wp Γ Q X e1 m) (h2 : b.toNat ≤ a.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var a, .var b, ())) fun p =>
      .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_ult (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by rw [BitVec.ult] at h; exact of_decide_eq_true h))
    (fun h => h2 (Nat.le_of_not_lt (by rw [BitVec.ult] at h; exact of_decide_eq_false h)))
private theorem ff_jnz_ugt {a : BitVec 64} {b : Arg Val i64} {e1 e2 : Expr Val Cont []}
    (h1 : b.val.toNat < a.toNat → wp Γ Q X e1 m) (h2 : a.toNat ≤ b.val.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var a, b, ())) fun p =>
      .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_ugt (va := a) (vb := b.val) rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by rw [BitVec.ult] at h; exact of_decide_eq_true h))
    (fun h => h2 (Nat.le_of_not_lt (by rw [BitVec.ult] at h; exact of_decide_eq_false h)))
end HeadKit

/-! ## 2. Slice Invariants & Exit Helpers -/

private def SliceFilteredFrom (wvec0 wstk0 : List (BitVec 32)) (l : Nat)
    (wstk : List (BitVec 32)) (off sz : Nat) : Prop :=
  ∀ k < sz, ∃ w0, wstk[off + k]? = some w0 ∧
    (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
    ∃ k0 < watchSize wvec0 l, wstk0[watchOff wvec0 l + k0]? = some w0

private theorem sliceFilteredFrom_relocate {wvec0 wstk0 wstk wstk' : List (BitVec 32)}
    {l off off' sz : Nat} (hw : ∀ k < sz, wstk'[off' + k]? = wstk[off + k]?)
    (h : SliceFilteredFrom wvec0 wstk0 l wstk off sz) :
    SliceFilteredFrom wvec0 wstk0 l wstk' off' sz := fun k hk =>
  let ⟨w0, h1, h2, h3, h4⟩ := h k hk; ⟨w0, (hw k hk).trans h1, h2, h3, h4⟩

private theorem sliceFilteredFrom_ne_sentinel {wvec0 wstk0 wstk : List (BitVec 32)}
    {l off sz : Nat} (h : SliceFilteredFrom wvec0 wstk0 l wstk off sz) :
    ∀ idx < sz, wstk[off + idx]? ≠ some 0xFFFFFFFF#32 := fun idx hk =>
  let ⟨w0, h1, _, hne, _⟩ := h idx hk; by simpa [h1] using hne

private def FfOuterInv (cv mx wlen wc : Nat) (wvec0 wstk0 : List (BitVec 32))
    (l : Nat) (wvec wstk : List (BitVec 32)) : Prop :=
  l ≤ 2 * cv ∧ wvec.length = 4 * mx ∧ wstk.length = wc ∧
  WatchStackLayout cv wlen wvec wstk ∧
  (∀ j < l, SliceFilteredFrom wvec0 wstk0 j wstk (watchOff wvec j) (watchSize wvec j)) ∧
  (∀ j, l ≤ j → j < 2 * cv →
    watchOff wvec j = watchOff wvec0 j ∧ watchSize wvec j = watchSize wvec0 j ∧
    ∀ k < watchSize wvec0 j, wstk[watchOff wvec0 j + k]? = wstk0[watchOff wvec0 j + k]?)

private theorem ff_disj_out {off sz o s k : Nat} (hk : k < s)
    (hd : o + s ≤ off ∨ off + sz ≤ o) : o + k < off ∨ off + sz ≤ o + k :=
  hd.elim (fun h1 => Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk o) h1))
    (fun h2 => Or.inr (Nat.le_trans h2 (Nat.le_add_right o k)))

private theorem ff_step_keep_post {cv mx wlen wc l off sz q : Nat}
    {wvec0 wstk0 wvec wstk wstk1 wstk2 : List (BitVec 32)}
    (hl : l < 2 * cv) (hcv : cv ≤ mx) (hwv : wvec.length = 4 * mx) (hwl2 : wstk2.length = wc)
    (hlay : WatchStackLayout cv wlen wvec wstk)
    (hoff : off = watchOff wvec l) (hsz : sz = watchSize wvec l)
    (hq_ge : off ≤ q) (hq_le : q ≤ off + sz) (hsz32 : q - off < 2 ^ 32)
    (hout1 : ∀ idx, idx < off ∨ off + sz ≤ idx → wstk1[idx]? = wstk[idx]?)
    (hout2 : ∀ idx, idx < q ∨ off + sz ≤ idx → wstk2[idx]? = wstk1[idx]?)
    (hfilt1 : SliceFilteredFrom wvec0 wstk0 l wstk1 off (q - off))
    (hall : ∀ j < l, SliceFilteredFrom wvec0 wstk0 j wstk (watchOff wvec j) (watchSize wvec j))
    (hrem : ∀ j, l ≤ j → j < 2 * cv →
      watchOff wvec j = watchOff wvec0 j ∧ watchSize wvec j = watchSize wvec0 j ∧
      ∀ k < watchSize wvec0 j, wstk[watchOff wvec0 j + k]? = wstk0[watchOff wvec0 j + k]?) :
    FfOuterInv cv mx wlen wc wvec0 wstk0 (l + 1)
      (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))) wstk2 := by
  let wvec' := wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))
  have hwv1 : 2 * l + 1 < wvec.length := hwv ▸ ff_mul2_add1_lt hl hcv
  have hout : ∀ idx, idx < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ idx →
      wstk2[idx]? = wstk[idx]? := fun idx hi => by
    rw [← hoff, ← hsz] at hi
    exact hi.elim
      (fun h => (hout2 idx (Or.inl (Nat.lt_of_lt_of_le h hq_ge))).trans (hout1 idx (Or.inl h)))
      (fun h => (hout2 idx (Or.inr h)).trans (hout1 idx (Or.inr h)))
  have hfilt2 : SliceFilteredFrom wvec0 wstk0 l wstk2 off (q - off) :=
    sliceFilteredFrom_relocate (fun k hk => hout2 (off + k) (Or.inl (ff_add_lt_of_lt_sub hq_ge hk)))
      hfilt1
  have hns : ∀ idx < q - off, wstk2[watchOff wvec l + idx]? ≠ some 0xFFFFFFFF#32 := fun idx hk =>
    hoff ▸ sliceFilteredFrom_ne_sentinel hfilt2 idx hk
  have hlay' := watchStackLayout_shrink_slice hlay hl hwv1
    (hsz ▸ Nat.sub_le_of_le_add (Nat.add_comm off sz ▸ hq_le)) hsz32 hout hns
  refine ⟨hl, by simp [hwv], hwl2, hlay', fun j hj => ?_, fun j hj1 hj2 => ?_⟩
  · by_cases hjl : j = l
    · subst hjl; rw [watchOff_set_size_self, watchSize_set_size_self hwv1, ← hoff,
        wt_bv32_ofNat hsz32]; exact hfilt2
    · have hjlt : j < l := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjl
      rw [watchOff_set_size_other hjl, watchSize_set_size_other hjl]
      by_cases hj0 : watchSize wvec j = 0
      · intro k hk; exact absurd (hj0 ▸ hk) (Nat.not_lt_zero k)
      · by_cases hl0 : sz = 0
        · exact sliceFilteredFrom_relocate (fun k _ => hout (watchOff wvec j + k)
            (by rw [← hoff, ← hsz, hl0, Nat.add_zero]; exact Nat.lt_or_ge _ off)) (hall j hjlt)
        · have hd := hlay.disjoint j l (Nat.lt_trans hjlt hl) hl hjl
            (Nat.pos_of_ne_zero hj0) (hsz ▸ Nat.pos_of_ne_zero hl0)
          exact sliceFilteredFrom_relocate (fun k hk => hout (watchOff wvec j + k)
            (ff_disj_out hk hd)) (hall j hjlt)
  · have hjl : j ≠ l := Nat.ne_of_gt hj1
    obtain ⟨hj_off, hj_sz, hj_eq⟩ := hrem j (Nat.le_of_succ_le hj1) hj2
    refine ⟨by rw [watchOff_set_size_other hjl, hj_off],
      by rw [watchSize_set_size_other hjl, hj_sz], fun k hk => ?_⟩
    have hjpos : 0 < watchSize wvec j := Nat.lt_of_le_of_lt (Nat.zero_le k) (hj_sz ▸ hk)
    by_cases hl0 : sz = 0
    · exact (hout (watchOff wvec0 j + k)
        (by rw [← hoff, ← hsz, hl0, Nat.add_zero]; exact Nat.lt_or_ge _ off)).trans (hj_eq k hk)
    · have hd := hlay.disjoint j l hj2 hl hjl hjpos (hsz ▸ Nat.pos_of_ne_zero hl0)
      exact (hout (watchOff wvec0 j + k) (hj_off ▸ ff_disj_out (hj_sz ▸ hk) hd)).trans (hj_eq k hk)

private def FfExitQ (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (Q : Post []) : Prop :=
  ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64) (m' : Mem 64),
    let h' := factorFlushHdr h wlen' wu'
    let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    WatchHdrBounds h' → ArrLensOk h' watchPushArrs vs' →
    WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
    (∀ l < 2 * h'.cur_vars.toNat, ∀ k < watchSize wvec' l,
      ∃ w0, wstk'[watchOff wvec' l + k]? = some w0 ∧
        (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
        ∃ k0 < watchSize vs.watch_vec l, vs.watch_stk[watchOff vs.watch_vec l + k0]? = some w0) →
    (Eq (h'.At hp) ⋆ ArrSet h' watchPushArrs vs' ⋆ R) m' → Q () m'

private theorem ff_set_out {xs ys : List (BitVec 32)} {lo hi pos : Nat} {v : BitVec 32}
    (hlo : lo ≤ pos) (hhi : pos ≤ hi) (hout : ∀ idx, idx < lo ∨ hi ≤ idx → xs[idx]? = ys[idx]?) :
    ∀ idx, idx < lo ∨ hi + 1 ≤ idx → (xs.set pos v)[idx]? = ys[idx]? := fun idx hidx => by
  rcases hidx with h1 | h2
  · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 hlo))]; exact hout idx (Or.inl h1)
  · rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_le_of_lt hhi h2))]
    exact hout idx (Or.inr (Nat.le_of_succ_le h2))

private theorem ff_exit_nodefrag {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {wvec wstk : List (BitVec 32)} {wu : BitVec 64} {m : Mem 64} {Q : Post []}
    (hb : WatchHdrBounds h) (hlen : ArrLensOk h watchPushArrs vs)
    (hinv : FfOuterInv h.cur_vars.toNat h.max_vars.toNat h.wlen.toNat h.wcap.toNat
      vs.watch_vec vs.watch_stk (2 * h.cur_vars.toNat) wvec wstk)
    (hm : FfMem hp h wu wvec wstk vs.wsort R m) (hQ : FfExitQ hp h vs R Q) : Q () m := by
  rcases hinv with ⟨_, hwv, hwl, hlay, hall, _⟩
  have hcfg : h.CfgEq (factorFlushHdr h h.wlen wu) := rfl
  exact hQ wvec wstk vs.wsort h.wlen wu m ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le⟩
    (wt_arrLensOk_set (wt_arrLensOk_set (wt_arrLensOk_set (wt_arrLensOk_congr_hdr hcfg hlen)
      (by rw [expectedArrLen_congr_hdr hcfg]; exact hwv))
      (by rw [expectedArrLen_congr_hdr hcfg]; exact hwl))
      (by rw [expectedArrLen_congr_hdr hcfg]; exact hlen .wsort (by decide)))
    hlay hall (ffMem_to_arrSet (by simpa only [ff_set_wlen_self] using hm))

private theorem ff_exit_defrag {Γ : Env} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {wvec wstk : List (BitVec 32)} {wu : BitVec 64}
    {m : Mem 64} {Q : Post []} {X : XPost}
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hb : WatchHdrBounds h) (hlen : ArrLensOk h watchPushArrs vs)
    (hinv : FfOuterInv h.cur_vars.toNat h.max_vars.toNat h.wlen.toNat h.wcap.toNat
      vs.watch_vec vs.watch_stk (2 * h.cur_vars.toNat) wvec wstk)
    (hm : FfMem hp h wu wvec wstk vs.wsort R m) (hQ : FfExitQ hp h vs R Q) :
    Γ "kissat_defrag_vectors" [i64] [] (hp, ()) m (fun () m' => Q () m') X := by
  rcases hinv with ⟨_, hwv, hwl, hlay, hall, _⟩
  let h0 := h.set_wusable wu; let vs0 := (vs.set .watch_vec wvec).set .watch_stk wstk
  have hcfg0 : h.CfgEq h0 := rfl
  have hm0 : (Eq (h0.At hp) ⋆ ArrSet h0 watchPushArrs vs0 ⋆ R) m := by
    have harr : ArrSet h0 watchPushArrs vs0 = (array (t := i32) h.watch_vec wvec ⋆
        (array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort vs.wsort)) := by
      simp only [watchPushArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp, vs0]; rfl
    rw [harr]; simpa only [FfMem, sep_assoc] using hm
  refine hDefrag (hp, ()) m (fun () m' => Q () m') X
    ⟨h0, vs0, R, ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le⟩,
      wt_arrLensOk_set (a := .watch_stk) (xs := wstk)
        (wt_arrLensOk_set (a := .watch_vec) (xs := wvec) (wt_arrLensOk_congr_hdr hcfg0 hlen)
          (by rw [expectedArrLen_congr_hdr hcfg0]; exact hwv))
        (by rw [expectedArrLen_congr_hdr hcfg0]; exact hwl), hlay, hm0, ?_⟩
  intro wvec' wstk' wsort' wlen' m'; dsimp only
  have hd_eq : defragHdr h0 wlen' = factorFlushHdr h wlen' 0#64 := by cases h; rfl
  intro hb' hlen' hlay' _ hslice hm'; rw [hd_eq] at hb' hlen' hlay' hm'
  have hvs_eq : ((vs0.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort' =
      ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort' := by cases vs; rfl
  rw [hvs_eq] at hlen' hm'
  exact hQ wvec' wstk' wsort' wlen' 0#64 m' hb' hlen' hlay' (fun l hl =>
    let ⟨hsz_eq, hcont⟩ := hslice l hl
    hsz_eq ▸ sliceFilteredFrom_relocate hcont (hall l hl)) hm'

/-! ## 3. Main WP Proof (`kissat_factor_flush_large_wp`) -/

/-- WP soundness proof for `kissat_factor_flush_large` against
`Spec.Watch.factorFlushLargeSpec`. -/
public theorem kissat_factor_flush_large_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec) :
    ∀ a m Q X, factorFlushLargeSpec a m Q X →
      Func.wp Γ kissat_factor_flush_large_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, vs, R, hb, hlen, hlay0, hm0, hQ⟩
  have hmem0 := ffMem_of_arrSet hm0; clear hm0
  have hcv := hb.cur_vars_le; have hwle := hb.wlen_le
  have h2mx := wt_watchHdrBounds_max_vars_lt32 hb; have hwc32 := wt_watchHdrBounds_wcap_lt32 hb
  have h2cv64 : 2 * h.cur_vars.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv) h2mx) (by decide)
  have h4mx64 : 4 * h.max_vars.toNat < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_pos_left h2mx (by decide : 0 < 2)
    rw [← Nat.mul_assoc] at this; exact Nat.lt_trans this (by decide)
  have hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat := wt_bv64_shl1 h2cv64
  have hself := ff_set_wu_self h
  dsimp only [Func.wp, kissat_factor_flush_large_body]
  refine ff_ld_hdr (val := h.cur_vars) (by decide) (hself ▸ h.slice_cur_vars) hmem0 <| ff_shl1 <|
    ff_ld_hdr (val := h.watch_vec) (by decide) (hself ▸ h.slice_watch_vec) hmem0 <|
    ff_ld_hdr (val := h.watch_stk) (by decide) (hself ▸ h.slice_watch_stk) hmem0 ?_
  refine wp_while_state1 (t := i64) (α := Nat × List (BitVec 32) × List (BitVec 32) × BitVec 64)
    (fun st => BitVec.ofNat 64 st.1) (fun st => 2 * h.cur_vars.toNat - st.1)
    (fun st ml => FfMem hp h st.2.2.2 st.2.1 st.2.2.1 vs.wsort R ml ∧
      FfOuterInv h.cur_vars.toNat h.max_vars.toNat h.wlen.toNat h.wcap.toNat
        vs.watch_vec vs.watch_stk st.1 st.2.1 st.2.2.1) ?_ ?_
  · intro J hJ
    exact head_wp_jump rfl rfl <| hJ (0, vs.watch_vec, vs.watch_stk, h.wusable) m0
      ⟨hmem0, Nat.zero_le _, hlen .watch_vec (by decide), hlen .watch_stk (by decide), hlay0,
        fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ => ⟨rfl, rfl, fun _ _ => rfl⟩⟩
  · intro J ⟨l, wvec, wstk, wu⟩ ml ⟨hml, hl_le, hwv_l, hwl_l, hlay_l, hall_l, hrem_l⟩ ih
    rw [Blocks.get_here]; dsimp only
    have hl64 : l < 2 ^ 64 := Nat.lt_of_le_of_lt hl_le h2cv64
    refine ff_jnz_ult ?_ ?_
    · intro hlt_bv
      have hl_lt : l < 2 * h.cur_vars.toNat := by rwa [wt_bv64_ofNat hl64, hnlits] at hlt_bv
      have h2l1_lt := ff_mul2_add1_lt hl_lt hcv
      have hwv1 : 2 * l + 1 < wvec.length := hwv_l ▸ h2l1_lt
      have hwv0 : 2 * l < wvec.length := Nat.lt_trans (Nat.lt_succ_self _) hwv1
      have h2l1_64 : 2 * l + 1 < 2 ^ 64 := Nat.lt_trans h2l1_lt h4mx64
      have h2l_64 : 2 * l < 2 ^ 64 := Nat.lt_trans (Nat.lt_succ_self _) h2l1_64
      let off := watchOff wvec l; let sz := watchSize wvec l
      have hoff_eq : off = wvec[2 * l].toNat := by
        unfold off watchOff; rw [List.getElem?_eq_getElem hwv0, Option.getD_some]
      have hsz_eq : sz = wvec[2 * l + 1].toNat := by
        unfold sz watchSize; rw [List.getElem?_eq_getElem hwv1, Option.getD_some]
      have hbd_wc : off + sz ≤ h.wcap.toNat := Nat.le_trans (hlay_l.bounds l hl_lt) hwle
      have hbd_64 : off + sz < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt hbd_wc hwc32) (by decide)
      have hoff_64 : off < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right off sz) hbd_64
      obtain ⟨hl_off0, hl_sz0, hl_eq0⟩ := hrem_l l (Nat.le_refl _) hl_lt
      refine ff_shl1 <| ff_ld_wvec hml (ff_shl1_ofNat h2l_64) hwv0 <| ff_zext <|
        ff_shl1 <| ff_add1 <| ff_ld_wvec hml (ff_shl1_add1_ofNat h2l1_64) hwv1 <| ff_zext ?_
      refine wp_join0 (fun m_next =>
        ∃ wvec' wstk' wu', FfMem hp h wu' wvec' wstk' vs.wsort R m_next ∧
          FfOuterInv h.cur_vars.toNat h.max_vars.toNat h.wlen.toNat h.wcap.toNat
            vs.watch_vec vs.watch_stk (l + 1) wvec' wstk') ?_ ?_
      · intro _ m_next ⟨wvec', wstk', wu', hm_n, hinv_n⟩
        rw [Blocks.get_here]
        exact ff_jmp_add1 <| ih (l + 1, wvec', wstk', wu') m_next
          (Nat.sub_lt_sub_left hl_lt (Nat.lt_succ_self l)) ⟨hm_n, hinv_n⟩
      · intro Js hJs
        refine ff_jnz_ugt ?_ ?_
        · intro _
          have hoff_bv : wvec[2 * l].setWidth 64 = BitVec.ofNat 64 off :=
            BitVec.eq_of_toNat_eq (by rw [wt_bv32_setWidth64, wt_bv64_ofNat hoff_64, hoff_eq])
          have hend_toNat : (wvec[2 * l].setWidth 64 + wvec[2 * l + 1].setWidth 64).toNat =
              off + sz := by
            rw [BitVec.toNat_add, wt_bv32_setWidth64, wt_bv32_setWidth64, ← hoff_eq, ← hsz_eq,
              Nat.mod_eq_of_lt hbd_64]
          refine ff_add <| wp_while_state (ts := [i64, i64]) (α := Nat × Nat × List (BitVec 32))
            (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, ()))
            (fun st => off + sz - st.1)
            (fun st m1 => FfMem hp h wu wvec st.2.2 vs.wsort R m1 ∧
              off ≤ st.2.1 ∧ st.2.1 ≤ st.1 ∧ st.1 ≤ off + sz ∧ st.2.2.length = h.wcap.toNat ∧
              (∀ idx, idx < off ∨ st.1 ≤ idx → st.2.2[idx]? = wstk[idx]?) ∧
              SliceFilteredFrom vs.watch_vec vs.watch_stk l st.2.2 off (st.2.1 - off)) ?_ ?_
          · intro J1 hJ1
            refine head_wp_jump rfl rfl ?_; dsimp only [Arg.val, vals]; rw [hoff_bv]
            exact hJ1 (off, off, wstk) ml
              ⟨hml, Nat.le_refl _, Nat.le_refl _, Nat.le_add_right off sz, hwl_l,
                fun _ _ => rfl, fun k hk => absurd (Nat.sub_self off ▸ hk) (Nat.not_lt_zero k)⟩
          · intro J1 ⟨p, q, wstk1⟩ m1 ⟨hm1, hq_ge, hq_le, hp_le, hwl1, hout1, hfilt1⟩ ih1
            rw [Blocks.get_here]; dsimp only
            have hp64 : p < 2 ^ 64 := Nat.lt_of_le_of_lt hp_le hbd_64
            have hq64 : q < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans hq_le hp_le) hbd_64
            refine ff_jnz_ult ?_ ?_
            · intro hp_bv
              have hp_lt : p < off + sz := by rwa [wt_bv64_ofNat hp64, hend_toNat] at hp_bv
              have hp_w : p < wstk1.length := hwl1 ▸ Nat.lt_of_lt_of_le hp_lt hbd_wc
              refine ff_ld_wstk hm1 (wt_bv64_ofNat hp64) hp_w <| ff_add1 <|
                wp_join_state1 (t := i64) (α := Nat × List (BitVec 32))
                  (fun st => BitVec.ofNat 64 st.1)
                  (fun st mn => FfMem hp h wu wvec st.2 vs.wsort R mn ∧
                    off ≤ st.1 ∧ st.1 ≤ p + 1 ∧ st.2.length = h.wcap.toNat ∧
                    (∀ idx, idx < off ∨ p + 1 ≤ idx → st.2[idx]? = wstk[idx]?) ∧
                    SliceFilteredFrom vs.watch_vec vs.watch_stk l st.2 off (st.1 - off)) ?_ ?_
              · intro _ ⟨q', wstk'⟩ mn ⟨hmn, hq'1, hq'2, hwl', hout', hf'⟩
                rw [Blocks.get_here]; dsimp only
                refine head_wp_jump rfl rfl ?_; dsimp only [Arg.val, vals]; rw [ff_ofNat_add1]
                exact ih1 (p + 1, q', wstk') mn (Nat.sub_lt_sub_left hp_lt (Nat.lt_succ_self p))
                  ⟨hmn, hq'1, hq'2, hp_lt, hwl', hout', hf'⟩
              · intro Jk hJk
                refine head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl ?_ ?_
                · intro hfl_b
                  have hfl : (wstk1[p] &&& 0x80000000#32) ≠ 0#32 := by simpa using hfl_b
                  have hq_w : q < wstk1.length :=
                    hwl1 ▸ Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hq_le hp_lt) hbd_wc
                  let w0 := wstk1[p]'hp_w
                  have hw0_at_wstk : wstk[p]? = some w0 := by
                    rw [← hout1 p (Or.inr (Nat.le_refl _))]; exact List.getElem?_eq_getElem hp_w
                  have hp_ge : off ≤ p := Nat.le_trans hq_ge hq_le
                  have hp_sub_sz : p - off < sz := Nat.sub_lt_left_of_lt_add hp_ge hp_lt
                  have hne : w0 ≠ 0xFFFFFFFF#32 := fun heq => by
                    have hns := hlay_l.no_sentinel l hl_lt (p - off) hp_sub_sz
                    change wstk[off + (p - off)]? ≠ some 0xFFFFFFFF#32 at hns
                    rw [Nat.add_sub_of_le hp_ge, hw0_at_wstk, heq] at hns; exact hns rfl
                  have hw0_orig : vs.watch_stk[watchOff vs.watch_vec l + (p - off)]? = some w0 := by
                    rw [← hl_eq0 (p - off) (hl_sz0 ▸ hp_sub_sz), ← hl_off0]
                    change wstk[off + (p - off)]? = some w0
                    rw [Nat.add_sub_of_le hp_ge, hw0_at_wstk]
                  let wstk' := wstk1.set q w0
                  have hfilt' : SliceFilteredFrom vs.watch_vec vs.watch_stk l wstk' off
                      (q + 1 - off) := fun k hk => by
                    rw [Nat.add_comm q 1, Nat.add_sub_assoc hq_ge 1, Nat.add_comm 1] at hk
                    by_cases hkq : k = q - off
                    · subst hkq
                      refine ⟨w0, ?_, hfl, hne, p - off, hl_sz0 ▸ hp_sub_sz, hw0_orig⟩
                      dsimp only [wstk']; rw [Nat.add_sub_of_le hq_ge, List.getElem?_set_self hq_w]
                    · have hklt : k < q - off := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkq
                      obtain ⟨w1, h1, h2, h3, h4⟩ := hfilt1 k hklt
                      refine ⟨w1, ?_, h2, h3, h4⟩
                      dsimp only [wstk']
                      rw [List.getElem?_set_ne (Nat.ne_of_gt (ff_add_lt_of_lt_sub hq_ge hklt))]
                      exact h1
                  refine ff_st_wstk hm1 (wt_bv64_ofNat hq64) hq_w fun m_st hm_st =>
                    ff_jmp_add1 <| hJk (q + 1, wstk') m_st
                      ⟨hm_st, Nat.le_trans hq_ge (Nat.le_succ q), Nat.succ_le_succ hq_le,
                        by simp [wstk', hwl1], ff_set_out hq_ge hq_le hout1, hfilt'⟩
                · intro _
                  exact head_wp_jump rfl rfl <| hJk (q, wstk1) m1
                    ⟨hm1, hq_ge, Nat.le_trans hq_le (Nat.le_succ p), hwl1,
                      fun idx hidx => hout1 idx (hidx.elim Or.inl
                        (fun h2 => Or.inr (Nat.le_of_succ_le h2))), hfilt1⟩
            · intro hp_ge_bv
              have hp_eq : p = off + sz :=
                Nat.le_antisymm hp_le (by rwa [wt_bv64_ofNat hp64, hend_toNat] at hp_ge_bv)
              subst hp_eq
              refine wp_while_state1 (t := i64) (α := Nat × List (BitVec 32))
                (fun st => BitVec.ofNat 64 st.1) (fun st => off + sz - st.1)
                (fun st m2 => FfMem hp h wu wvec st.2 vs.wsort R m2 ∧
                  q ≤ st.1 ∧ st.1 ≤ off + sz ∧ st.2.length = h.wcap.toNat ∧
                  (∀ idx, idx < q ∨ st.1 ≤ idx → st.2[idx]? = wstk1[idx]?)) ?_ ?_
              · intro J2 hJ2
                exact head_wp_jump rfl rfl <| hJ2 (q, wstk1) m1
                  ⟨hm1, Nat.le_refl _, hq_le, hwl1, fun _ _ => rfl⟩
              · intro J2 ⟨r, wstk2⟩ m2 ⟨hm2, hr_ge, hr_le, hwl2, hout2⟩ ih2
                rw [Blocks.get_here]; dsimp only
                have hr64 : r < 2 ^ 64 := Nat.lt_of_le_of_lt hr_le hbd_64
                refine ff_jnz_ult ?_ ?_
                · intro hr_bv
                  have hr_lt : r < off + sz := by rwa [wt_bv64_ofNat hr64, hend_toNat] at hr_bv
                  have hr_w : r < wstk2.length := hwl2 ▸ Nat.lt_of_lt_of_le hr_lt hbd_wc
                  exact ff_st_wstk hm2 (wt_bv64_ofNat hr64) hr_w fun m_st hm_st =>
                    ff_jmp_add1 <| ih2 (r + 1, wstk2.set r 0xFFFFFFFF#32) m_st
                      (Nat.sub_lt_sub_left hr_lt (Nat.lt_succ_self r))
                      ⟨hm_st, Nat.le_trans hr_ge (Nat.le_succ r), hr_lt, by simp [hwl2],
                        ff_set_out hr_ge (Nat.le_refl r) hout2⟩
                · intro hr_ge_bv
                  have hr_eq : r = off + sz :=
                    Nat.le_antisymm hr_le (by rwa [wt_bv64_ofNat hr64, hend_toNat] at hr_ge_bv)
                  subst hr_eq
                  have hsz32 : q - off < 2 ^ 32 :=
                    Nat.lt_of_le_of_lt (Nat.sub_le_of_le_add (Nat.add_comm off sz ▸ hq_le))
                      (hsz_eq ▸ wvec[2 * l + 1].isLt)
                  have hqoff_bv : (BitVec.ofNat 64 q - wvec[2 * l].setWidth 64).setWidth 32 =
                      BitVec.ofNat 32 (q - off) := BitVec.eq_of_toNat_eq (by
                    have hsub : (BitVec.ofNat 64 q - wvec[2 * l].setWidth 64).toNat = q - off := by
                      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                        rw [wt_bv32_setWidth64, wt_bv64_ofNat hq64, ← hoff_eq]; exact hq_ge)),
                        wt_bv64_ofNat hq64, wt_bv32_setWidth64, ← hoff_eq]
                    rw [wt_bv64_setWidth32 (hsub ▸ hsz32), hsub, wt_bv32_ofNat hsz32])
                  refine ff_shl1 <| ff_add1 <|
                    ff_st_wvec_sub hm2 (ff_shl1_add1_ofNat h2l1_64) hwv1 fun m3 hm3 =>
                    ff_ld_hdr (by decide) (h.set_wusable wu).slice_wusable hm3 <|
                    head_wp_sub rfl rfl <| head_wp_add rfl rfl <|
                    ff_st_wu hm3 fun m4 hm4 => head_wp_jump rfl rfl ?_
                  rw [hqoff_bv] at hm4
                  exact hJs m4 ⟨wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off)), wstk2, _, hm4,
                    ff_step_keep_post hl_lt hcv hwv_l hwl2 hlay_l rfl rfl hq_ge hq_le hsz32
                      hout1 hout2 hfilt1 hall_l hrem_l⟩
        · intro hsz0_bv
          have hsz0 : sz = 0 := Nat.le_zero.mp (by rwa [wt_bv32_setWidth64, ← hsz_eq] at hsz0_bv)
          refine head_wp_jump rfl rfl <| hJs ml ⟨wvec, wstk, wu, hml, hl_lt, hwv_l, hwl_l, hlay_l,
            fun j hj => ?_, fun j hj1 hj2 => hrem_l j (Nat.le_of_succ_le hj1) hj2⟩
          by_cases hjl : j = l
          · subst hjl; intro k hk; exact absurd (hsz0 ▸ hk) (Nat.not_lt_zero k)
          · exact hall_l j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjl)
    · intro hl_ge_bv
      have hl_eq : l = 2 * h.cur_vars.toNat :=
        Nat.le_antisymm hl_le (by rwa [wt_bv64_ofNat hl64, hnlits] at hl_ge_bv)
      subst hl_eq
      have hinv_end : FfOuterInv h.cur_vars.toNat h.max_vars.toNat h.wlen.toNat h.wcap.toNat
          vs.watch_vec vs.watch_stk (2 * h.cur_vars.toNat) wvec wstk :=
        ⟨hl_le, hwv_l, hwl_l, hlay_l, hall_l, hrem_l⟩
      refine wp_join0 (fun m_end => Q () m_end)
        (fun _ _ hq => by rw [Blocks.get_here]; exact head_wp_ret rfl hq)
        (fun Je hJe => ff_ld_hdr (by decide) (h.set_wusable wu).slice_wusable hml <|
          head_wp_mul rfl rfl <|
          ff_ld_hdr (by decide) (h.set_wusable wu).slice_wcap hml <| ff_jnz_ugt
            (fun _ => head_wp_call rfl <| ff_exit_defrag hDefrag hb hlen hinv_end hml
              fun wvec' wstk' wsort' wlen' wu' m' hb' hlen' hlay' hfilt' hm' =>
                hJe m' (hQ wvec' wstk' wsort' wlen' wu' m' hb' hlen' hlay' hfilt' hm'))
            (fun _ => head_wp_jump rfl rfl <| hJe ml (ff_exit_nodefrag hb hlen hinv_end hml hQ)))

end LeanQbe.T.Examples.Kissat.Proofs.Watch
