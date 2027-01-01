/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Watch.BinUnwatchHelpers
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Soundness Proof for `kissat_remove_binary_watch` (`Proofs.Watch.kissat_remove_binary_watch`)

Verifies `Src.Watch.kissat_remove_binary_watch_body` against `Spec.Watch.removeBinaryWatchSpec`
via direct `O(1)` `FC.Head` steps.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

/-! ## 1. Memory Predicate, Arithmetic & `FC.Head` Micro-Kit -/

private def RbMem (hp : BitVec 64) (h : FullHdr) (wu : BitVec 64)
    (wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((h.set_wusable wu).toBytes.At hp) ⋆
    (array (t := i32) h.watch_vec wvec ⋆ (array (t := i32) h.watch_stk wstk ⋆ R))

private theorem rb_set_wu_self (h : FullHdr) : h.set_wusable h.wusable = h := by cases h; rfl

private theorem rbMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.toBytes.At hp) ⋆ ArrSet h watchBaseArrs vs ⋆ R) m) :
    RbMem hp h h.wusable vs.watch_vec vs.watch_stk R m := by
  rw [RbMem, rb_set_wu_self]; rw [wt_arrSet_watchBaseArrs] at hm; simpa only [sep_assoc] using hm

private theorem rbMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {wvec' wstk' : List (BitVec 32)} {wu' : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RbMem hp h wu' wvec' wstk' R m) :
    (Eq ((h.set_wusable wu').toBytes.At hp) ⋆
      ArrSet (h.set_wusable wu') watchBaseArrs
        ((vs.set .watch_vec wvec').set .watch_stk wstk') ⋆ R) m := by
  rw [wt_arrSet_watchBaseArrs]
  change (Eq _ ⋆ (array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk') ⋆ R) m
  simpa only [RbMem, sep_assoc] using hm

private theorem rb_addr4 (b idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq (by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm])

private theorem rb_ofNat_add1 (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := (BitVec.ofNat_add n 1).symm
private theorem rb_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem rb_ld_r {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, Q m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  rb_ld_l (sep_comm P Q ▸ hm) hl
private theorem rb_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem rb_st_r {P Q Q' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hs : ∀ {m1}, Q m1 → storeOk m1 t a ∧ Q' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ Q') (storeMem m t a v) :=
  let ⟨h1, h2⟩ := rb_st_l (sep_comm P Q ▸ hm) hs; ⟨h1, sep_comm Q' P ▸ h2⟩

section HeadKit
variable {Γ : Env} {Q : Post []} {X : XPost} {hp : BitVec 64} {h : FullHdr} {wu : BitVec 64}
  {wvec wstk : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
private theorem rb_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont []}
    (hoff : off + 8 ≤ 1152)
    (hs : ((h.set_wusable wu).toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : RbMem hp h wu wvec wstk R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m := head_wp_add rfl rfl <| head_wp_load rfl (rb_ld_l hm fun h1 => by
  have hbl := FullHdr.toBytes_length (h.set_wusable wu)
  have hsp := bytes_slice hp _ off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; exact loadVal_cell64 (hsp ▸ (show bytes hp _ _ from h1))) hk
private theorem rb_st_wu {v : Val i64} {k : Expr Val Cont []}
    (hm : RbMem hp h wu wvec wstk R m)
    (hk : ∀ m', RbMem hp h v wvec wstk R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 464), ())) fun p =>
      .store (.var v) (.var p.1) k) m := by
  have hs := rb_st_l hm fun h1 => by
    have hbl := FullHdr.toBytes_length (h.set_wusable wu)
    have hsp := bytes_slice hp (h.set_wusable wu).toBytes 464 8 (hbl.symm ▸ by decide)
      (hbl.symm ▸ by decide)
    rw [(h.set_wusable wu).slice_wusable] at hsp
    have hr := store_cell64 v (hsp ▸ (show bytes hp _ _ from h1))
    refine ⟨hr.1, ?_⟩; show bytes hp (h.set_wusable v).toBytes _
    have hu : (h.set_wusable wu).set_wusable v = h.set_wusable v := by cases h; rfl
    rw [← hu, ← (h.set_wusable wu).set_wusable_toBytes v,
      bytes_slice_replace hp _ (Int.toBytes 8 v.toInt) 464 8 (hbl.symm ▸ by decide)
        (Int.toBytes_length _ _) (hbl.symm ▸ by decide)]
    exact hr.2
  exact head_wp_add rfl rfl ⟨hs.1, hk _ hs.2⟩
private theorem rb_ld_wvec {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : RbMem hp h wu wvec wstk R m) (hn : idx.toNat = n) (hi : n < wvec.length)
    (hk : wp Γ Q X (k (wvec[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_vec, .var o.1, ())) fun p =>
        .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl
    (rb_addr4 h.watch_vec idx hn ▸ rb_ld_r hm (loadVal_array (t := i32) (by decide) hi)) hk
private theorem rb_ld_wstk {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : RbMem hp h wu wvec wstk R m) (hn : idx.toNat = n) (hi : n < wstk.length)
    (hk : wp Γ Q X (k (wstk[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o.1, ())) fun p =>
        .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl
    (rb_addr4 h.watch_stk idx hn ▸
      rb_ld_r hm fun h1 => rb_ld_r h1 (loadVal_array (t := i32) (by decide) hi)) hk
private theorem rb_st_wstk {idx : BitVec 64} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont []}
    (hm : RbMem hp h wu wvec wstk R m) (hn : idx.toNat = n) (hi : n < wstk.length)
    (hk : ∀ m', RbMem hp h wu wvec (wstk.set n v.val) R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o.1, ())) fun p => .store v (.var p.1) k) m :=
  let hs := rb_st_r hm fun h1 => rb_st_r h1 (store_array (t := i32) v.val (by decide) hi)
  head_wp_mul rfl rfl <| head_wp_add rfl rfl
    ⟨rb_addr4 h.watch_stk idx hn ▸ hs.1, hk _ (rb_addr4 h.watch_stk idx hn ▸ hs.2)⟩
private theorem rb_copy_wstk {idxD idxS : BitVec 64} {nD nS : Nat} {k : Expr Val Cont []}
    (hm : RbMem hp h wu wvec wstk R m) (hD : idxD.toNat = nD) (hS : idxS.toNat = nS)
    (hiD : nD < wstk.length) (hiS : nS < wstk.length)
    (hk : ∀ m', RbMem hp h wu wvec (wstk.set nD (wstk[nS]'hiS)) R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idxD, .imm 4#64, ())) fun oD =>
      .let_ (Op.mk (.add i64) (.var h.watch_stk, .var oD.1, ())) fun pD =>
      .let_ (Op.mk (.mul i64) (.var idxS, .imm 4#64, ())) fun oS =>
      .let_ (Op.mk (.add i64) (.var h.watch_stk, .var oS.1, ())) fun pS =>
      .load i32 (.var pS.1) fun ld => .store (.var ld) (.var pD.1) k) m :=
  let hl := rb_ld_r hm fun h1 => rb_ld_r h1 (loadVal_array (t := i32) (by decide) hiS)
  let hs := rb_st_r hm fun h1 => rb_st_r h1 (store_array (t := i32) (wstk[nS]'hiS) (by decide) hiD)
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (rb_addr4 h.watch_stk idxS hS ▸ hl)
    ⟨rb_addr4 h.watch_stk idxD hD ▸ hs.1, hk _ (rb_addr4 h.watch_stk idxD hD ▸ hs.2)⟩
private theorem rb_st_wvec_sub1 {idx a : BitVec 64} {n : Nat} {k : Expr Val Cont []}
    (hm : RbMem hp h wu wvec wstk R m) (hn : idx.toNat = n) (hi : n < wvec.length)
    (hk : ∀ m', RbMem hp h wu (wvec.set n ((a - 1#64).setWidth 32)) wstk R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_vec, .var o.1, ())) fun p =>
      .let_ (Op.mk (.sub i64) (.var a, .imm 1#64, ())) fun d =>
      .let_ (Op.mk (.trunc 64 32) (.var d.1, ())) fun tv => .store (.var tv.1) (.var p.1) k) m :=
  let hs := rb_st_r hm (store_array (t := i32) ((a - 1#64).setWidth 32) (by decide) hi)
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_sub (va := a) (vb := 1#64) rfl rfl <|
    head_wp_trunc (va := a - 1#64) rfl (by decide)
    ⟨rb_addr4 h.watch_vec idx hn ▸ hs.1, hk _ (rb_addr4 h.watch_vec idx hn ▸ hs.2)⟩
private theorem rb_shl1 {a : BitVec 64} {k : K1 [] i64} (h : wp Γ Q X (k (a <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun p =>
      .let_ (Op.mk (.shl i64) (.var a, .var p.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl (by decide) h
private theorem rb_add1 {a : BitVec 64} {k : K1 [] i64} (h : wp Γ Q X (k (a + 1#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .imm 1#64, ())) k) m :=
  head_wp_add (va := a) (vb := 1#64) rfl rfl h
private theorem rb_zext {a : BitVec 32} {k : K1 [] i64} (h : wp Γ Q X (k (a.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var a, ())) k) m :=
  head_wp_zext (va := a) rfl (by decide) h
private theorem rb_jnz_ult {a b : BitVec 64} {e1 e2 : Expr Val Cont []}
    (h1 : a.toNat < b.toNat → wp Γ Q X e1 m) (h2 : b.toNat ≤ a.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var a, .var b, ())) fun p =>
      .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_ult (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by rw [BitVec.ult] at h; exact of_decide_eq_true h))
    (fun h => h2 (Nat.le_of_not_lt (by rw [BitVec.ult] at h; exact of_decide_eq_false h)))
end HeadKit

/-! ## 2. Exit Postcondition & Loop Invariant -/

private def RbExitQ (hp : BitVec 64) (h : FullHdr) (lit : BitVec 32) (vs : ArrVals)
    (R : Mem 64 → Prop) (Q : Post []) : Prop :=
  ∀ (wvec' wstk' : List (BitVec 32)) (wu' : BitVec 64) (m' : Mem 64),
    have h' := h.set_wusable wu'; have vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
    ArrLensOk h' watchBaseArrs vs' →
    (lit.toNat < 2 * h.cur_vars.toNat →
      watchOff wvec' lit.toNat = watchOff vs.watch_vec lit.toNat ∧
      watchSize wvec' lit.toNat ≤ watchSize vs.watch_vec lit.toNat) →
    (∀ l, l < 2 * h.cur_vars.toNat → l ≠ lit.toNat →
      watchOff wvec' l = watchOff vs.watch_vec l ∧ watchSize wvec' l = watchSize vs.watch_vec l) →
    (∀ idx, idx < h.wcap.toNat → (lit.toNat < 2 * h.cur_vars.toNat →
        idx < watchOff vs.watch_vec lit.toNat ∨
        watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ idx) →
      wstk'[idx]? = vs.watch_stk[idx]?) →
    (∀ F_cur alen ar, WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
        (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
      WatchSliceOk F_cur h'.cur_vars.toNat alen ar wstk' lit.toNat
        (watchOff wvec' lit.toNat) (watchSize wvec' lit.toNat)) →
    (∀ F_cur alen ar, DenseWatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
        (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
      DenseWatchSliceOk F_cur h'.cur_vars.toNat alen ar wstk' lit.toNat
        (watchOff wvec' lit.toNat) (watchSize wvec' lit.toNat)) →
    (WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
      WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk') →
    (∀ F_cur alen ar, ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk →
      ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar wvec' wstk') →
    (∀ F_cur alen ar, WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
        (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
      (Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat)
        (watchSize wvec' lit.toNat)).Sublist
        (Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
          (watchSize vs.watch_vec lit.toNat))) →
    (Eq (h'.toBytes.At hp) ⋆ ArrSet h' watchBaseArrs vs' ⋆ R) m' → Q PUnit.unit m'

private theorem removeBinaryWatch_noop {h : FullHdr} {lit : BitVec 32} {vs : ArrVals}
    {hp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hlen : ArrLensOk h watchBaseArrs vs) (hm : RbMem hp h h.wusable vs.watch_vec vs.watch_stk R m)
    (hQ : RbExitQ hp h lit vs R Q) : Q PUnit.unit m :=
  hQ vs.watch_vec vs.watch_stk h.wusable m
    (wt_arrLensOk_congr_hdr rfl (wt_arrLensOk_set (wt_arrLensOk_set hlen
      (wt_arrLensOk_get hlen (a := .watch_vec) (by decide)))
      (wt_arrLensOk_get hlen (a := .watch_stk) (by decide))))
    (fun _ => ⟨rfl, Nat.le_refl _⟩) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => rfl)
    (fun _ _ _ hs => hs) (fun _ _ _ hs => hs) (fun hlay => hlay)
    (fun _ _ _ hmw => hmw) (fun _ _ _ _ => .refl _) (rbMem_to_arrSet hm)

private theorem removeBinaryWatch_finish {h : FullHdr} {lit : BitVec 32} {vs : ArrVals}
    {hp : BitVec 64} {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post []}
    {wstk' : List (BitVec 32)} {wu' : BitVec 64} {q0 : Nat} {w0 : BitVec 32}
    (hlen : ArrLensOk h watchBaseArrs vs) (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (h2l1 : 2 * lit.toNat + 1 < vs.watch_vec.length)
    (hbd_lit : watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ h.wlen.toNat)
    (hsz_pos : 0 < watchSize vs.watch_vec lit.toNat)
    (hq0_ge : watchOff vs.watch_vec lit.toNat ≤ q0)
    (hq0_lt : q0 < watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat)
    (hw0 : vs.watch_stk[q0]? = some w0) (hw0_bin : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hwstk_len : wstk'.length = h.wcap.toNat)
    (hpre : ∀ i, watchOff vs.watch_vec lit.toNat ≤ i → i < q0 → wstk'[i]? = vs.watch_stk[i]?)
    (hsh : ∀ i, q0 ≤ i →
      i < watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat - 1 →
      wstk'[i]? = vs.watch_stk[i + 1]?)
    (hout : ∀ idx, (idx < watchOff vs.watch_vec lit.toNat ∨
        watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ idx) →
      wstk'[idx]? = vs.watch_stk[idx]?)
    (hm' : RbMem hp h wu' (vs.watch_vec.set (2 * lit.toNat + 1)
      (BitVec.ofNat 32 (watchSize vs.watch_vec lit.toNat - 1))) wstk' R m')
    (hQ : RbExitQ hp h lit vs R Q) : Q PUnit.unit m' := by
  let wvec' := vs.watch_vec.set (2 * lit.toNat + 1)
    (BitVec.ofNat 32 (watchSize vs.watch_vec lit.toNat - 1))
  have hsz_eq' : watchSize vs.watch_vec lit.toNat =
      (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat := by
    unfold watchSize; rw [List.getElem?_eq_getElem h2l1, Option.getD_some]
  have hoff_self : watchOff wvec' lit.toNat = watchOff vs.watch_vec lit.toNat :=
    watchOff_set_size_self _
  have hsz_lt32 : watchSize vs.watch_vec lit.toNat - 1 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (hsz_eq' ▸ (vs.watch_vec[2 * lit.toNat + 1]'h2l1).isLt)
  have hsz_self : watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat - 1 := by
    rw [watchSize_set_size_self h2l1, wt_bv32_ofNat hsz_lt32]
  have hwvec_len' : wvec'.length = expectedArrLen h .watch_vec := by
    rw [List.length_set]; exact wt_arrLensOk_get hlen (a := .watch_vec) (by decide)
  have hlay_fn : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec' wstk' := fun hlay =>
    wt_watchStackLayout_erase_slice hlay hlit h2l1 hsz_pos hq0_ge hq0_lt hout hpre hsh
  refine hQ wvec' wstk' wu' m'
    (wt_arrLensOk_congr_hdr rfl (wt_arrLensOk_set (wt_arrLensOk_set hlen hwvec_len') hwstk_len))
    (fun _ => ⟨hoff_self, hsz_self ▸ Nat.sub_le _ 1⟩)
    (fun l _ hne => ⟨watchOff_set_size_other hne _, watchSize_set_size_other hne _⟩)
    (fun idx _ hid => hout idx (hid hlit))
    (fun _ _ _ hs => hoff_self ▸ hsz_self ▸
      watchSliceOk_erase1 hq0_ge hq0_lt hw0 hw0_bin hpre hsh hs)
    (fun _ _ _ hds => hoff_self ▸ hsz_self ▸
      denseWatchSliceOk_erase1 hq0_ge hq0_lt hw0 hw0_bin hpre hsh hds)
    hlay_fn
    (fun _ _ _ hmw => wt_modeWatchesInv_erase_slice hlit h2l1 hbd_lit hsz_pos hout hlay_fn
      (fun _ _ _ hs => watchSliceOk_erase1 hq0_ge hq0_lt hw0 hw0_bin hpre hsh hs)
      (fun _ _ _ hds => denseWatchSliceOk_erase1 hq0_ge hq0_lt hw0 hw0_bin hpre hsh hds) hmw)
    (fun _ _ _ hs => by
      rw [hoff_self, hsz_self, arenaWatchLargePairs_erase1 hq0_ge hq0_lt hw0 hw0_bin hpre hsh hs]
      exact .refl _)
    (rbMem_to_arrSet hm')

private def RemInv (off sz wcap : Nat) (wstk0 : List (BitVec 32))
    (p q : Nat) (rem : Bool) (wstkL : List (BitVec 32)) : Prop :=
  wstkL.length = wcap ∧ off ≤ p ∧ p ≤ off + sz ∧
  (∀ idx, idx < off ∨ off + sz ≤ idx → wstkL[idx]? = wstk0[idx]?) ∧
  (∀ idx, p ≤ idx → idx < off + sz → wstkL[idx]? = wstk0[idx]?) ∧
  (if rem = false then q = p ∧ ∀ idx, off ≤ idx → idx < p → wstkL[idx]? = wstk0[idx]?
  else ∃ q0, off ≤ q0 ∧ q0 < p ∧ q + 1 = p ∧
    ((wstk0[q0]?.getD 0#32) &&& 0x80000000#32) ≠ 0#32 ∧
    (∀ idx, off ≤ idx → idx < q0 → wstkL[idx]? = wstk0[idx]?) ∧
    (∀ idx, q0 ≤ idx → idx < q → wstkL[idx]? = wstk0[idx + 1]?))

private theorem remInv_q_le_p {off sz wcap p q : Nat} {rem : Bool}
    {wstk0 wstkL : List (BitVec 32)} (h : RemInv off sz wcap wstk0 p q rem wstkL) :
    off ≤ q ∧ q ≤ p := by
  rcases h with ⟨_, hp_ge, _, _, _, hcase⟩
  cases rem
  · obtain ⟨hqp, _⟩ := hcase; exact ⟨hqp ▸ hp_ge, Nat.le_of_eq hqp⟩
  · obtain ⟨q0, h1, h2, h3, _⟩ := hcase; rw [← h3] at h2
    exact ⟨Nat.le_trans h1 (Nat.le_of_lt_succ h2), Nat.le_trans (Nat.le_succ q) (Nat.le_of_eq h3)⟩

private theorem rb_set_out {xs ys : List (BitVec 32)} {off hi q : Nat} {v : BitVec 32}
    (hq1 : off ≤ q) (hq2 : q < hi) (hout : ∀ idx, idx < off ∨ hi ≤ idx → xs[idx]? = ys[idx]?) :
    ∀ idx, idx < off ∨ hi ≤ idx → (xs.set q v)[idx]? = ys[idx]? := fun idx h => by
  rw [List.getElem?_set_ne (h.elim (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 hq1))
    (fun h2 => Nat.ne_of_lt (Nat.lt_of_lt_of_le hq2 h2)))]; exact hout idx h

private theorem remInv_copy_word {off sz wcap p q : Nat} {rem : Bool}
    {wstk0 wstkL : List (BitVec 32)} (hbd : off + sz ≤ wcap) (hp_lt : p < off + sz)
    (h : RemInv off sz wcap wstk0 p q rem wstkL) :
    RemInv off sz wcap wstk0 (p + 1) (q + 1) rem
      (wstkL.set q (wstkL[p]'(Nat.lt_of_lt_of_le hp_lt (h.1 ▸ hbd)))) := by
  have ⟨hq_ge, hq_le⟩ := remInv_q_le_p h
  rcases h with ⟨hlen, hp_ge, _, hout, htail, hcase⟩
  have hp_w : p < wstkL.length := Nat.lt_of_lt_of_le hp_lt (hlen ▸ hbd)
  have hq_lt : q < off + sz := Nat.lt_of_le_of_lt hq_le hp_lt
  have hq_w : q < wstkL.length := Nat.lt_of_lt_of_le hq_lt (hlen ▸ hbd)
  have hval : wstk0[p]? = some (wstkL[p]'hp_w) := by
    rw [← htail p (Nat.le_refl _) hp_lt, List.getElem?_eq_getElem hp_w]
  refine ⟨by rw [List.length_set]; exact hlen, Nat.le_trans hp_ge (Nat.le_succ p), hp_lt,
    rb_set_out hq_ge hq_lt hout, fun idx h1 h2 => by
      rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_le_of_lt hq_le h1))]
      exact htail idx (Nat.le_of_succ_le h1) h2, ?_⟩
  cases rem
  · rcases hcase with ⟨hqp, hpre⟩
    refine ⟨congrArg (· + 1) hqp, fun idx h1 h2 => ?_⟩
    by_cases hi : idx = q
    · subst hi; rw [List.getElem?_set_self hq_w]
      exact ((congrArg (fun k => wstk0[k]?) hqp).trans hval).symm
    · rw [List.getElem?_set_ne (Ne.symm hi)]
      exact hpre idx h1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h2) (hqp ▸ hi))
  · obtain ⟨q0, hq0_ge, hq0_lt, hqp, hbin, hpre, hsh⟩ := hcase
    have hq0_le_q : q0 ≤ q := by rw [← hqp] at hq0_lt; exact Nat.le_of_lt_succ hq0_lt
    refine ⟨q0, hq0_ge, Nat.lt_succ_of_lt hq0_lt, congrArg (· + 1) hqp, hbin,
      fun idx h1 h2 => by
        rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le h2 hq0_le_q))]
        exact hpre idx h1 h2, fun idx h1 h2 => ?_⟩
    by_cases hi : idx = q
    · subst hi; rw [List.getElem?_set_self hq_w]
      exact ((congrArg (fun k => wstk0[k]?) hqp).trans hval).symm
    · rw [List.getElem?_set_ne (Ne.symm hi)]
      exact hsh idx h1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h2) hi)

private theorem remInv_mark_removed {off sz wcap p q : Nat}
    {wstk0 wstkL : List (BitVec 32)} (hbd : off + sz ≤ wcap) (hp_lt : p < off + sz)
    (h : RemInv off sz wcap wstk0 p q false wstkL)
    (hbin : ((wstkL[p]'(Nat.lt_of_lt_of_le hp_lt (h.1 ▸ hbd))) &&& 0x80000000#32) ≠ 0#32) :
    RemInv off sz wcap wstk0 (p + 1) q true
      (wstkL.set q (wstkL[p]'(Nat.lt_of_lt_of_le hp_lt (h.1 ▸ hbd)))) := by
  rcases h with ⟨hlen, hp_ge, _, hout, htail, hqp, hpre⟩
  have hp_w : p < wstkL.length := Nat.lt_of_lt_of_le hp_lt (hlen ▸ hbd)
  have hval : wstk0[p]? = some (wstkL[p]'hp_w) := by
    rw [← htail p (Nat.le_refl _) hp_lt, List.getElem?_eq_getElem hp_w]
  refine ⟨by rw [List.length_set]; exact hlen, Nat.le_trans hp_ge (Nat.le_succ p), hp_lt,
    rb_set_out (hqp ▸ hp_ge) (hqp ▸ hp_lt) hout, fun idx h1 h2 => by
      rw [List.getElem?_set_ne (Nat.ne_of_lt (hqp ▸ h1))]
      exact htail idx (Nat.le_of_succ_le h1) h2, p, hp_ge, Nat.lt_succ_self p,
    congrArg (· + 1) hqp, by rw [hval, Option.getD_some]; exact hbin,
    fun idx h1 h2 => by rw [List.getElem?_set_ne (Nat.ne_of_gt (hqp ▸ h2))]; exact hpre idx h1 h2,
    fun idx h1 h2 => absurd (Nat.lt_of_le_of_lt h1 (hqp ▸ h2)) (Nat.lt_irrefl p)⟩

/-! ## 3. Main WP Proof (`kissat_remove_binary_watch_wp`) -/

/-- WP soundness proof for `kissat_remove_binary_watch` against
`Spec.Watch.removeBinaryWatchSpec`. -/
public theorem kissat_remove_binary_watch_wp (Γ : Env) :
    ∀ a m Q X, removeBinaryWatchSpec a m Q X →
      Func.wp Γ kissat_remove_binary_watch_body a m Q X := by
  rintro ⟨hp, lit, other, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hbd, hm, hQ⟩
  have hmem0 := rbMem_of_arrSet hm; clear hm
  have hcv := hb.cur_vars_le; have hwle := hb.wlen_le
  have h2mx := wt_watchHdrBounds_max_vars_lt32 hb; have hwc32 := wt_watchHdrBounds_wcap_lt32 hb
  have h2cv64 : 2 * h.cur_vars.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv) h2mx) (by decide)
  have hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat := wt_bv64_shl1 h2cv64
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hws_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hself := rb_set_wu_self h
  dsimp only [Func.wp, kissat_remove_binary_watch_body]
  refine rb_zext <| rb_ld_hdr (val := h.cur_vars) (by decide) (hself ▸ h.slice_cur_vars) hmem0 <|
    rb_shl1 <| head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
      (fun _ => head_wp_ret rfl (removeBinaryWatch_noop hlen hmem0 hQ)) ?_
  intro hlit_f
  have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
    have hlt := Nat.lt_of_not_ge (by rw [BitVec.ule] at hlit_f; exact of_decide_eq_false hlit_f)
    dsimp only [Arg.val] at hlt; rwa [wt_bv32_setWidth64, hnlits] at hlt
  have h2l1 : 2 * lit.toNat + 1 < vs.watch_vec.length := by
    have h1 := Nat.mul_le_mul_left 2 hlit_lt; rw [Nat.mul_succ, ← Nat.mul_assoc] at h1
    exact hwv_len ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans h1 (Nat.mul_le_mul_left 4 hcv))
  have h2l : 2 * lit.toNat < vs.watch_vec.length := Nat.lt_trans (Nat.lt_succ_self _) h2l1
  let off := watchOff vs.watch_vec lit.toNat; let sz := watchSize vs.watch_vec lit.toNat
  have hoff_eq : (vs.watch_vec[2 * lit.toNat]'h2l).toNat = off := by
    unfold off watchOff; rw [List.getElem?_eq_getElem h2l, Option.getD_some]
  have hsz_eq : (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat = sz := by
    unfold sz watchSize; rw [List.getElem?_eq_getElem h2l1, Option.getD_some]
  have hbd_lit := hbd hlit_lt; have hbd_cap := Nat.le_trans hbd_lit hwle
  have hbd_64 : off + sz < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt hbd_cap hwc32) (by decide)
  have hoff_64 : off < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right off sz) hbd_64
  refine rb_ld_hdr (val := h.watch_vec) (by decide) (hself ▸ h.slice_watch_vec) hmem0 <|
    rb_ld_hdr (val := h.watch_stk) (by decide) (hself ▸ h.slice_watch_stk) hmem0 <|
    rb_zext <| rb_shl1 <| rb_ld_wvec hmem0 (wt_bv64_shl1_lit lit) h2l <| rb_zext <|
    rb_zext <| rb_shl1 <| rb_add1 <| rb_ld_wvec hmem0 (wt_bv64_shl1_add1_lit lit) h2l1 <| rb_zext <|
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
      (fun _ => head_wp_ret rfl (removeBinaryWatch_noop hlen hmem0 hQ)) ?_
  intro hsz_f
  have hsz_pos : 0 < sz := Nat.pos_of_ne_zero fun h0 => beq_eq_false_iff_ne.mp hsz_f <|
    BitVec.eq_of_toNat_eq (by dsimp only [Arg.val]; rw [wt_bv32_setWidth64, hsz_eq, h0]; rfl)
  have hoff_bv : (vs.watch_vec[2 * lit.toNat]'h2l).setWidth 64 = BitVec.ofNat 64 off :=
    BitVec.eq_of_toNat_eq (by rw [wt_bv32_setWidth64, wt_bv64_ofNat hoff_64, hoff_eq])
  have hend_toNat : ((vs.watch_vec[2 * lit.toNat]'h2l).setWidth 64 +
      (vs.watch_vec[2 * lit.toNat + 1]'h2l1).setWidth 64).toNat = off + sz := by
    rw [BitVec.toNat_add, wt_bv32_setWidth64, wt_bv32_setWidth64, hoff_eq, hsz_eq,
      Nat.mod_eq_of_lt hbd_64]
  let Inv := RemInv off sz h.wcap.toNat vs.watch_stk
  let Mem := fun w => RbMem hp h h.wusable vs.watch_vec w R
  refine head_wp_add (va := (vs.watch_vec[2 * lit.toNat]'h2l).setWidth 64)
    (vb := (vs.watch_vec[2 * lit.toNat + 1]'h2l1).setWidth 64) rfl rfl <|
    wp_while_state (ts := [i64, i64, .bool]) (α := Nat × Nat × Bool × List (BitVec 32))
      (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, st.2.2.1, ()))
      (fun st => off + sz - st.1)
      (fun st mL => Inv st.1 st.2.1 st.2.2.1 st.2.2.2 ∧ Mem st.2.2.2 mL) ?_ ?_
  · intro L hL
    refine head_wp_jump rfl rfl ?_; dsimp only [Arg.val, vals]; rw [hoff_bv]
    exact hL (off, off, false, vs.watch_stk) m
      ⟨⟨hws_len, Nat.le_refl _, Nat.le_add_right off sz, fun _ _ => rfl, fun _ _ _ => rfl,
        ⟨rfl, fun _ _ _ => rfl⟩⟩, hmem0⟩
  · rintro L ⟨p, q, rem, wstkL⟩ mL ⟨hinv, hmL⟩ ih
    rw [Blocks.get_here]; dsimp only
    have ⟨hq_ge, hq_le⟩ := remInv_q_le_p hinv
    have hL_len : wstkL.length = h.wcap.toNat := hinv.1; have hp_le : p ≤ off + sz := hinv.2.2.1
    have hp64 : p < 2 ^ 64 := Nat.lt_of_le_of_lt hp_le hbd_64
    have hq64 : q < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans hq_le hp_le) hbd_64
    refine rb_jnz_ult ?_ ?_
    · intro hp_bv
      have hp_lt : p < off + sz := by rwa [wt_bv64_ofNat hp64, hend_toNat] at hp_bv
      have hp_w : p < wstkL.length := Nat.lt_of_lt_of_le hp_lt (hL_len ▸ hbd_cap)
      have hq_w : q < wstkL.length :=
        Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hq_le hp_lt) (hL_len ▸ hbd_cap)
      let w0 := wstkL[p]'hp_w; let wstk1 := wstkL.set q w0
      have hinv1 := remInv_copy_word hbd_cap hp_lt hinv
      refine rb_ld_wstk hmL (wt_bv64_ofNat hp64) hp_w <|
        rb_st_wstk hmL (wt_bv64_ofNat hq64) hq_w fun m1 hm1 => rb_add1 <| rb_add1 <|
        wp_join_state (ts := [i64, i64, .bool]) (α := Nat × Nat × Bool × List (BitVec 32))
          (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, st.2.2.1, ()))
          (fun st m' => p < st.1 ∧ Inv st.1 st.2.1 st.2.2.1 st.2.2.2 ∧ Mem st.2.2.2 m') ?_ ?_
      · rintro _ ⟨p', q', rem', wstk'⟩ m' ⟨hgt, hinv', hm'⟩
        rw [Blocks.get_here]; dsimp only
        exact head_wp_jump rfl rfl <| ih (p', q', rem', wstk') m'
          (Nat.sub_lt_sub_left hp_lt hgt) ⟨hinv', hm'⟩
      · intro Js hJs
        refine head_wp_and rfl rfl <| head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl ?_ ?_
        · intro _
          refine wp_join_state (ts := [i64, i64]) (α := Nat × Nat × List (BitVec 32))
            (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, ()))
            (fun st m' => p < st.1 ∧ Inv st.1 st.2.1 rem st.2.2 ∧ Mem st.2.2 m') ?_ ?_
          · rintro _ ⟨p', q', wstk'⟩ m' ⟨hgt, hinv', hm'⟩
            rw [Blocks.get_here]; dsimp only
            exact head_wp_jump rfl rfl <| hJs (p', q', rem, wstk') m' ⟨hgt, hinv', hm'⟩
          · intro J2 hJ2
            have hp1_64 : p + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hp_lt hbd_64
            have hq1_64 : q + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.succ_le_succ hq_le) hp1_64
            refine rb_jnz_ult ?_ ?_
            · intro hp1_bv
              have hp1_lt : p + 1 < off + sz := by
                rwa [rb_ofNat_add1, wt_bv64_ofNat hp1_64, hend_toNat] at hp1_bv
              have hp1_w : p + 1 < wstk1.length := by
                rw [List.length_set]; exact Nat.lt_of_lt_of_le hp1_lt (hL_len ▸ hbd_cap)
              have hq1_w : q + 1 < wstk1.length := by
                rw [List.length_set]
                exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.succ_le_succ hq_le) hp1_lt)
                  (hL_len ▸ hbd_cap)
              refine rb_copy_wstk hm1 (by rw [rb_ofNat_add1, wt_bv64_ofNat hq1_64])
                (by rw [rb_ofNat_add1, wt_bv64_ofNat hp1_64]) hq1_w hp1_w fun m2 hm2 =>
                rb_add1 <| rb_add1 <| head_wp_jump rfl rfl ?_
              dsimp only [Arg.val, vals]; rw [rb_ofNat_add1, rb_ofNat_add1, rb_ofNat_add1,
                rb_ofNat_add1]
              exact hJ2 (p + 2, q + 2, wstk1.set (q + 1) (wstk1[p + 1]'hp1_w)) m2
                ⟨Nat.lt_trans (Nat.lt_succ_self p) (Nat.lt_succ_self (p + 1)),
                  remInv_copy_word hbd_cap hp1_lt hinv1, hm2⟩
            · intro _
              exact head_wp_jump rfl rfl (by
                dsimp only [Arg.val, vals]; rw [rb_ofNat_add1, rb_ofNat_add1]
                exact hJ2 (p + 1, q + 1, wstk1) m1 ⟨Nat.lt_succ_self p, hinv1, hm1⟩)
        · intro hbin_f
          have hbin : (w0 &&& 0x80000000#32) ≠ 0#32 := beq_eq_false_iff_ne.mp hbin_f
          refine wp_join_state (ts := [i64, .bool]) (α := Nat × Bool)
            (fun st => (BitVec.ofNat 64 st.1, st.2, ()))
            (fun st m' => Inv (p + 1) st.1 st.2 wstk1 ∧ Mem wstk1 m') ?_ ?_
          · rintro _ ⟨q', rem'⟩ m' ⟨hinv', hm'⟩
            rw [Blocks.get_here]; dsimp only
            exact head_wp_jump rfl rfl (by
              dsimp only [Arg.val, vals]; rw [rb_ofNat_add1]
              exact hJs (p + 1, q', rem', wstk1) m' ⟨Nat.lt_succ_self p, hinv', hm'⟩)
          · intro J3 hJ3
            refine head_wp_jnz rfl
              (fun _ => head_wp_jump rfl rfl (by
                dsimp only [Arg.val, vals]; rw [rb_ofNat_add1]
                exact hJ3 (q + 1, rem) m1 ⟨hinv1, hm1⟩))
              fun hrem_f => by
                subst hrem_f
                refine head_wp_and rfl rfl <| head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
                  (fun _ => head_wp_sub rfl rfl <| head_wp_jump rfl rfl (by
                    dsimp only [Arg.val, vals]
                    rw [show BitVec.ofNat 64 q + 1#64 - 1 = BitVec.ofNat 64 q from
                      BitVec.add_sub_cancel _ 1#64]
                    exact hJ3 (q, true) m1 ⟨remInv_mark_removed hbd_cap hp_lt hinv hbin, hm1⟩))
                  fun _ => head_wp_jump rfl rfl (by
                    dsimp only [Arg.val, vals]; rw [rb_ofNat_add1]
                    exact hJ3 (q + 1, false) m1 ⟨hinv1, hm1⟩)
    · intro hp_ge_bv
      have hp_eq : p = off + sz :=
        Nat.le_antisymm hp_le (by rwa [wt_bv64_ofNat hp64, hend_toNat] at hp_ge_bv)
      subst hp_eq; refine head_wp_jnz rfl ?_ ?_
      · intro hrem_t; subst hrem_t
        rcases hinv with ⟨_, _, _, hout, _, q0, hq0_ge, hq0_lt, hqp, hq0_bin, hpre, hsh⟩
        have hq_eq : q = off + sz - 1 := Nat.eq_sub_of_add_eq hqp
        have hq_lt : q < off + sz := Nat.lt_of_lt_of_le (Nat.lt_succ_self q) (Nat.le_of_eq hqp)
        have hq_w : q < wstkL.length := Nat.lt_of_lt_of_le hq_lt (hL_len ▸ hbd_cap)
        have hq0_w : q0 < vs.watch_stk.length := Nat.lt_of_lt_of_le hq0_lt (hws_len ▸ hbd_cap)
        have hq0_le_q : q0 ≤ q := by rw [← hqp] at hq0_lt; exact Nat.le_of_lt_succ hq0_lt
        have hw0_bin : ((vs.watch_stk[q0]'hq0_w) &&& 0x80000000#32) ≠ 0#32 := by
          rwa [List.getElem?_eq_getElem hq0_w, Option.getD_some] at hq0_bin
        have hsz_m1 : ((vs.watch_vec[2 * lit.toNat + 1]'h2l1).setWidth 64 - 1#64).setWidth 32 =
            BitVec.ofNat 32 (sz - 1) := by
          have hsub : ((vs.watch_vec[2 * lit.toNat + 1]'h2l1).setWidth 64 - 1#64).toNat =
              sz - 1 := by
            rw [wt_bv64_sub1 (by rw [wt_bv32_setWidth64, hsz_eq]; exact hsz_pos),
              wt_bv32_setWidth64, hsz_eq]
          have hlt32 := Nat.lt_of_le_of_lt (Nat.sub_le sz 1)
            (hsz_eq ▸ (vs.watch_vec[2 * lit.toNat + 1]'h2l1).isLt)
          exact BitVec.eq_of_toNat_eq (by
            rw [wt_bv64_setWidth32 (hsub ▸ hlt32), hsub, wt_bv32_ofNat hlt32])
        refine rb_st_wstk hmL (wt_bv64_ofNat hq64) hq_w fun m1 hm1 =>
          rb_zext <| rb_shl1 <| rb_add1 <|
          rb_st_wvec_sub1 hm1 (wt_bv64_shl1_add1_lit lit) h2l1 fun m2 hm2 =>
          rb_ld_hdr (val := h.wusable) (by decide) (hself ▸ h.slice_wusable) hm2 <|
          rb_add1 <| rb_st_wu hm2 fun m3 hm3 => head_wp_ret rfl ?_
        rw [hsz_m1] at hm3
        exact removeBinaryWatch_finish (wu' := h.wusable + 1#64) hlen hlit_lt h2l1 hbd_lit hsz_pos
          hq0_ge hq0_lt (List.getElem?_eq_getElem hq0_w) hw0_bin
          (by rw [List.length_set]; exact hL_len)
          (fun i h1 h2 => by
            rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le h2 hq0_le_q))]
            exact hpre i h1 h2)
          (fun i h1 h2 => by
            rw [List.getElem?_set_ne (Nat.ne_of_gt (hq_eq ▸ h2))]; exact hsh i h1 (hq_eq ▸ h2))
          (rb_set_out hq_ge hq_lt hout) hm3 hQ
      · intro hrem_f; subst hrem_f; rcases hinv with ⟨_, _, _, hout, _, _, hpre⟩
        have hwstk_eq : wstkL = vs.watch_stk := List.ext_getElem? fun idx =>
          if h1 : idx < off then hout idx (Or.inl h1)
          else if h2 : off + sz ≤ idx then hout idx (Or.inr h2)
          else hpre idx (Nat.le_of_not_lt h1) (Nat.lt_of_not_ge h2)
        rw [hwstk_eq] at hmL; exact head_wp_ret rfl (removeBinaryWatch_noop hlen hmL hQ)

end LeanQbe.T.Examples.Kissat.Proofs.Watch
