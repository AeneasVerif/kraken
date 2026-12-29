/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAutoLemmas
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Head-Rule WP Soundness Proof for `kissat_init_fresh_variable`
(`Proofs.Internal.kissat_init_fresh_variable`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal

/-! ## 1. Pure Arithmetic, List & Header Lemmas -/

private theorem ifv_z64 (v : BitVec 32) : (v.setWidth 64).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]

private theorem ifv_shl1 (v : BitVec 32) : (v.setWidth 64 <<< (1 : Nat)).toNat = 2 * v.toNat := by
  have h2 : 2 * v.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left v.isLt (by decide)) (by decide)
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ifv_z64, show 2 ^ 1 = 2 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt h2]

private theorem ifv_shl2 (v : BitVec 32) : (v.setWidth 64 <<< (2 : Nat)).toNat = 4 * v.toNat := by
  have h4 : 4 * v.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left v.isLt (by decide)) (by decide)
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ifv_z64, show 2 ^ 2 = 4 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt h4]

private theorem ifv_shl2_add (v : BitVec 32) {k : Nat} (hk : k < 4) :
    ((v.setWidth 64 <<< (2 : Nat)) + BitVec.ofNat 64 k).toNat = 4 * v.toNat + k := by
  have hk64 : k < 2 ^ 64 := Nat.lt_trans hk (by decide)
  have hlt : 4 * v.toNat + k < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left v.isLt (by decide)) hk) (by decide)
  rw [BitVec.toNat_add, ifv_shl2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hlt]

private theorem ifv_shl1_or1 (v : BitVec 32) :
    ((v.setWidth 64 <<< (1 : Nat)) ||| 1#64).toNat = 2 * v.toNat + 1 := by
  rw [BitVec.toNat_or, ifv_shl1]
  change (2 * v.toNat) ||| 1 = 2 * v.toNat + 1
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero =>
    rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.mul_add_mod]
    exact Bool.or_true _
  | succ i' =>
    rw [Nat.testBit_or, Nat.testBit_succ (x := 1), show 1 / 2 = 0 from rfl, Nat.zero_testBit,
      Bool.or_false, Nat.testBit_succ, Nat.testBit_succ,
      Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_add_div (by decide : 0 < 2),
      show 1 / 2 = 0 from rfl, Nat.add_zero]

private theorem ifv_shl1_32_div2 (v : BitVec 32) : (v <<< (1 : Nat)).toNat / 2 ≤ v.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 1 = 2 from rfl]
  exact Nat.le_trans (Nat.div_le_div_right (Nat.mod_le _ _))
    (by rw [Nat.mul_div_cancel _ (by decide)]; exact Nat.le_refl _)

private theorem ifv_lt_2mul {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b := by
  have h1 : 2 * a + 2 ≤ 2 * b := Nat.mul_succ 2 a ▸ Nat.mul_le_mul_left 2 h
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * a + 1)) h1

private theorem ifv_lt_4mul {a b k : Nat} (h : a < b) (hk : k < 4) : 4 * a + k < 4 * b := by
  have h1 : 4 * a + 4 ≤ 4 * b := Nat.mul_succ 4 a ▸ Nat.mul_le_mul_left 4 h
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (4 * a)) h1

private theorem ifv_addr_mul (b idx : BitVec 64) {s n : Nat} (hs : s < 2 ^ 64)
    (hn : idx.toNat = n) : b + idx * BitVec.ofNat 64 s = b + BitVec.ofNat 64 (s * n) := by
  subst hn; congr 1
  exact BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs,
      Nat.mul_comm])

private theorem ifv_addr1 (b idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    b + idx = b + BitVec.ofNat 64 (1 * n) := by
  subst hn; congr 1
  exact BitVec.eq_of_toNat_eq (by rw [Nat.one_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt idx.isLt])

private theorem ifv_div_ne {d fv k i : Nat} (hd : 0 < d) (hk : k < d) (hne : i / d ≠ fv) :
    d * fv + k ≠ i := fun h => hne <| h ▸ by
  rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hk, Nat.add_zero]

private theorem ifv_add_ne {x a b : Nat} (h : a ≠ b) : x + a ≠ x + b :=
  fun heq => h (Nat.add_left_cancel heq)

private theorem ifv_wvec4_at {xs : List (BitVec 32)} {fv k : Nat}
    (hbd : 4 * fv + 3 < xs.length) (hk : k < 4) :
    ((((xs.set (4 * fv) 0#32).set (4 * fv + 1) 0#32).set (4 * fv + 2) 0#32).set
      (4 * fv + 3) 0#32)[4 * fv + k]?.getD 1#32 = 0#32 := by
  have h0 : 4 * fv < xs.length := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hbd
  have h1 : 4 * fv + 1 < xs.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _)
    (Nat.le_of_lt hbd)
  have h2 : 4 * fv + 2 < xs.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _)
    (Nat.le_of_lt hbd)
  have hne : ∀ {a b : Nat}, a ≠ b → 4 * fv + a ≠ 4 * fv + b := fun hab => ifv_add_ne hab
  match k with
  | 0 =>
    rw [List.getElem?_set_ne (hne (by decide)), List.getElem?_set_ne (hne (by decide)),
      List.getElem?_set_ne (hne (by decide)), Nat.add_zero, List.getElem?_set_self h0]; rfl
  | 1 =>
    rw [List.getElem?_set_ne (hne (by decide)), List.getElem?_set_ne (hne (by decide)),
      List.getElem?_set_self (by rw [List.length_set]; exact h1)]; rfl
  | 2 =>
    rw [List.getElem?_set_ne (hne (by decide)),
      List.getElem?_set_self (by rw [List.length_set, List.length_set]; exact h2)]; rfl
  | 3 =>
    rw [List.getElem?_set_self
      (by rw [List.length_set, List.length_set, List.length_set]; exact hbd)]; rfl
  | _ + 4 => exact absurd hk (Nat.not_lt.mpr (Nat.le_add_left 4 _))

private theorem ifv_wvec4_oth {xs : List (BitVec 32)} {fv i : Nat} (hne : i / 4 ≠ fv) :
    ((((xs.set (4 * fv) 0#32).set (4 * fv + 1) 0#32).set (4 * fv + 2) 0#32).set
      (4 * fv + 3) 0#32)[i]? = xs[i]? := by
  have hd : ∀ {k : Nat}, k < 4 → 4 * fv + k ≠ i := fun hk => ifv_div_ne (by decide) hk hne
  rw [List.getElem?_set_ne (hd (by decide)), List.getElem?_set_ne (hd (by decide)),
    List.getElem?_set_ne (hd (by decide)),
    List.getElem?_set_ne (by rw [← Nat.add_zero (4 * fv)]; exact hd (by decide))]

private theorem ifv_vals2_at0 {xs : List (BitVec 8)} {fv : Nat} (hbd : 2 * fv + 1 < xs.length) :
    ((xs.set (2 * fv) 0#8).set (2 * fv + 1) 0#8)[2 * fv]?.getD 1#8 = 0#8 := by
  have h0 : 2 * fv < xs.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt hbd)
  rw [List.getElem?_set_ne (by rw [← Nat.add_zero (2 * fv)]; exact ifv_add_ne (by decide)),
    List.getElem?_set_self h0]; rfl

private theorem ifv_vals2_at1 {xs : List (BitVec 8)} {fv : Nat} (hbd : 2 * fv + 1 < xs.length) :
    ((xs.set (2 * fv) 0#8).set (2 * fv + 1) 0#8)[2 * fv + 1]?.getD 1#8 = 0#8 := by
  rw [List.getElem?_set_self (by rw [List.length_set]; exact hbd)]; rfl

private theorem ifv_vals2_oth {xs : List (BitVec 8)} {fv i : Nat} (hne : i / 2 ≠ fv) :
    ((xs.set (2 * fv) 0#8).set (2 * fv + 1) 0#8)[i]? = xs[i]? := by
  have hd : ∀ {k : Nat}, k < 2 → 2 * fv + k ≠ i := fun hk => ifv_div_ne (by decide) hk hne
  rw [List.getElem?_set_ne (hd (by decide)),
    List.getElem?_set_ne (by rw [← Nat.add_zero (2 * fv)]; exact hd (by decide))]

private theorem ifv_hdr_comm (h : FullHdr) (ql qf hl : BitVec 64) :
    (((h.set_q_last ql).set_q_first qf).set_heap_len hl).set_unassigned
        ((((h.set_q_last ql).set_q_first qf).set_heap_len hl).unassigned + 1#64) =
      (((h.set_unassigned (h.unassigned + 1#64)).set_heap_len hl).set_q_first qf).set_q_last ql :=
  by cases h; rfl

private theorem ifv_hdr_cfg4 (h : FullHdr) (unass hl qf ql : BitVec 64) :
    ((((h.set_unassigned unass).set_heap_len hl).set_q_first qf).set_q_last ql).cfg = h.cfg := by
  cases h; rfl

private theorem ifv_hdr_cfg2 (h : FullHdr) (ql qf : BitVec 64) :
    ((h.set_q_last ql).set_q_first qf).cfg = h.cfg := by cases h; rfl

private theorem ifv_hdr_cfg3 (h : FullHdr) (ql qf hl : BitVec 64) :
    (((h.set_q_last ql).set_q_first qf).set_heap_len hl).cfg = h.cfg := by cases h; rfl

private theorem ifv_set_hl_self (h : FullHdr) (ql qf : BitVec 64) :
    ((h.set_q_last ql).set_q_first qf).set_heap_len h.heap_len =
      (h.set_q_last ql).set_q_first qf := by cases h; rfl

private theorem ifv_set_ql_self (h : FullHdr) : h.set_q_last h.q_last = h := by cases h; rfl

private theorem ifv_cv_q2 (h : FullHdr) (ql qf : BitVec 64) :
    ((h.set_q_last ql).set_q_first qf).cur_vars = h.cur_vars := by cases h; rfl

/-! ## 2. Compact Heap Regions & Separation Helpers -/

private def IfvFrozen (c : FullHdrCfg) (vals mrk ph ptgt pbst wbst : List (BitVec 8))
    (lvl rsns wvec : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i32) c.watch_vec wvec ⋆ (array (t := i8) c.values vals ⋆
    (array (t := i8) c.mark mrk ⋆ (array (t := i8) c.phases ph ⋆
      (array (t := i8) c.phases_target ptgt ⋆ (array (t := i8) c.phases_best pbst ⋆
        (array (t := i8) c.walk_best wbst ⋆ (array (t := i32) c.level lvl ⋆
          array (t := i32) c.reason rsns)))))))

private def IfvActive (c : FullHdrCfg) (fl gu qp qn qs hp ps : List (BitVec 32))
    (sc : List (BitVec 64)) : Mem 64 → Prop :=
  array (t := i32) c.pos ps ⋆ (array (t := i32) c.glue_used gu ⋆ (array64 c.score sc ⋆
    (array (t := i32) c.flags fl ⋆ (array (t := i32) c.q_prev qp ⋆
      (array (t := i32) c.q_next qn ⋆ (array (t := i32) c.q_stamp qs ⋆
        array (t := i32) c.heap hp))))))

private theorem ifv_mem_split (p : BitVec 64) (h : FullHdr)
    (vals mrk ph ptgt pbst wbst : List (BitVec 8))
    (fl lvl rsns wvec qp qn qs hp ps gu : List (BitVec 32)) (sc : List (BitVec 64))
    (R : Mem 64 → Prop) :
    (initFreshVarMem p h vals mrk ph ptgt pbst wbst fl lvl rsns wvec qp qn qs hp ps gu sc ⋆ R) =
      (Eq (h.At p) ⋆ (IfvFrozen h.cfg vals mrk ph ptgt pbst wbst lvl rsns wvec ⋆
        (IfvActive h.cfg fl gu qp qn qs hp ps sc ⋆ R))) := by
  unfold initFreshVarMem IfvFrozen IfvActive; sep_perm

private theorem ifv_mem_cfg {p : BitVec 64} {h1 h2 : FullHdr} (hc : h1.cfg = h2.cfg)
    (vals mrk ph ptgt pbst wbst : List (BitVec 8))
    (fl lvl rsns wvec qp qn qs hp ps gu : List (BitVec 32)) (sc : List (BitVec 64))
    (R : Mem 64 → Prop) :
    (initFreshVarMem p h1 vals mrk ph ptgt pbst wbst fl lvl rsns wvec qp qn qs hp ps gu sc ⋆ R) =
      (Eq (h1.At p) ⋆ (IfvFrozen h2.cfg vals mrk ph ptgt pbst wbst lvl rsns wvec ⋆
        (IfvActive h2.cfg fl gu qp qn qs hp ps sc ⋆ R))) := by
  rw [ifv_mem_split, hc]

private theorem ifv_heap_cfg {p : BitVec 64} {h1 h2 : FullHdr} (hc : h1.cfg = h2.cfg)
    (hp ps : List (BitVec 32)) (sc : List (BitVec 64)) (R : Mem 64 → Prop) :
    (HeapMem p h1 hp ps sc ⋆ R) =
      (Eq (h1.At p) ⋆ ((array (t := i32) h2.heap hp ⋆
        (array (t := i32) h2.pos ps ⋆ array64 h2.score sc)) ⋆ R)) := by
  have h1' : h1.heap = h2.heap := congrArg FullHdrCfg.heap hc
  have h2' : h1.pos = h2.pos := congrArg FullHdrCfg.pos hc
  have h3' : h1.score = h2.score := congrArg FullHdrCfg.score hc
  unfold HeapMem; rw [h1', h2', h3']; sep_perm

private theorem ifv_ps_to_h {Ps Gu Sc Fl Qp Qn Qs Hp H R0 : Mem 64 → Prop} :
    (Ps ⋆ (Gu ⋆ (Sc ⋆ (Fl ⋆ (Qp ⋆ (Qn ⋆ (Qs ⋆ (Hp ⋆ (H ⋆ R0))))))))) =
      (H ⋆ (Gu ⋆ (Sc ⋆ (Fl ⋆ (Qp ⋆ (Qn ⋆ (Qs ⋆ (Hp ⋆ (Ps ⋆ R0))))))))) := by
  sep_perm

private theorem ifv_act_to_fg {H Gu Sc Fl Qp Qn Qs Hp Ps R0 : Mem 64 → Prop} :
    (Sc ⋆ (H ⋆ (Gu ⋆ (Fl ⋆ (Qp ⋆ (Qn ⋆ (Qs ⋆ (Hp ⋆ (Ps ⋆ R0))))))))) =
      (H ⋆ (Fl ⋆ (Gu ⋆ (Qp ⋆ (Qn ⋆ (Qs ⋆ (Hp ⋆ (Ps ⋆ (Sc ⋆ R0))))))))) := by
  sep_perm

private theorem ifv_fg_to_q {H Fl Gu Qp Qn Qs Hp Ps Sc R0 : Mem 64 → Prop} :
    (H ⋆ (Fl ⋆ (Gu ⋆ (Qp ⋆ (Qn ⋆ (Qs ⋆ (Hp ⋆ (Ps ⋆ (Sc ⋆ R0))))))))) =
      (Qp ⋆ (H ⋆ (Qn ⋆ (Qs ⋆ ((Fl ⋆ Gu) ⋆ ((Hp ⋆ (Ps ⋆ Sc)) ⋆ R0)))))) := by
  sep_perm

private theorem ifv_q_to_heap {H Qp Qn Qs FlGu HpPsSc R0 : Mem 64 → Prop} :
    (Qs ⋆ (H ⋆ (Qp ⋆ (Qn ⋆ (FlGu ⋆ (HpPsSc ⋆ R0)))))) =
      (H ⋆ (HpPsSc ⋆ (FlGu ⋆ ((Qp ⋆ (Qn ⋆ Qs)) ⋆ R0)))) := by
  sep_perm

private theorem ifv_heap_to_act {H Hp Ps Sc Fl Gu Qp Qn Qs Rf R : Mem 64 → Prop} :
    (H ⋆ ((Hp ⋆ (Ps ⋆ Sc)) ⋆ ((Fl ⋆ Gu) ⋆ ((Qp ⋆ (Qn ⋆ Qs)) ⋆ (Rf ⋆ R))))) =
      (H ⋆ (Rf ⋆ ((Ps ⋆ (Gu ⋆ (Sc ⋆ (Fl ⋆ (Qp ⋆ (Qn ⋆ (Qs ⋆ Hp))))))) ⋆ R))) := by
  sep_perm

/-! ## 3. Continuation-Polymorphic `FC.Head` Step Kit -/

section Kit
variable {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}

private theorem sep_swap2 {A B R : Mem 64 → Prop} (h : (A ⋆ (B ⋆ R)) m) : (B ⋆ (A ⋆ R)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h

private theorem sep_rot3 {A B C D : Mem 64 → Prop} (h : (A ⋆ (B ⋆ (C ⋆ D))) m) :
    (C ⋆ (A ⋆ (B ⋆ D))) m := by
  rw [← sep_assoc] at h; have h1 := sep_swap2 h; rw [sep_assoc] at h1; exact h1

private theorem sep_rot3_inv {A B C D : Mem 64 → Prop} (h : (C ⋆ (A ⋆ (B ⋆ D))) m) :
    (A ⋆ (B ⋆ (C ⋆ D))) m := by
  rw [← sep_assoc A B D] at h; have h1 := sep_swap2 h; rw [sep_assoc] at h1; exact h1

private theorem sep_rot4 {A B C D E : Mem 64 → Prop} (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m) :
    (D ⋆ (A ⋆ (B ⋆ (C ⋆ E)))) m := by
  rw [← sep_assoc B C, ← sep_assoc A] at h; have h1 := sep_swap2 h
  rw [sep_assoc, sep_assoc] at h1; exact h1

private theorem sep_f1 {A A' B R : Mem 64 → Prop} {G : Prop} {P : Mem 64 → Prop}
    (f : ∀ {R'}, (A ⋆ R') m → (∀ m', (A' ⋆ R') m' → P m') → G)
    (h : ((A ⋆ B) ⋆ R) m) (hk : ∀ m', ((A' ⋆ B) ⋆ R) m' → P m') : G :=
  f (sep_assoc A B R ▸ h) fun m' hm' => hk m' ((sep_assoc A' B R).symm ▸ hm')

private theorem sep_f2 {A B B' R : Mem 64 → Prop} {G : Prop} {P : Mem 64 → Prop}
    (f : ∀ {R'}, (B ⋆ R') m → (∀ m', (B' ⋆ R') m' → P m') → G)
    (h : ((A ⋆ B) ⋆ R) m) (hk : ∀ m', ((A ⋆ B') ⋆ R) m' → P m') : G :=
  f (sep_assoc B A R ▸ (sep_comm A B ▸ h)) fun m' hm' =>
    hk m' (sep_comm B' A ▸ ((sep_assoc B' A R).symm ▸ hm'))

private theorem ifv_ld_h {p : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : BitVec 64 → Expr Val Cont []}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At p) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var p, .imm (BitVec.ofNat 64 off), ())) fun a =>
      .load i64 (.var a.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice p h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : (bytes p h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk

private theorem ifv_ld_h3 {p : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {o0 o1 o2 : Nat} {v0 v1 v2 : BitVec 64}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont []}
    (ho0 : o0 + 8 ≤ 1152) (hs0 : (h.toBytes.drop o0).take 8 = Int.toBytes 8 v0.toInt)
    (ho1 : o1 + 8 ≤ 1152) (hs1 : (h.toBytes.drop o1).take 8 = Int.toBytes 8 v1.toInt)
    (ho2 : o2 + 8 ≤ 1152) (hs2 : (h.toBytes.drop o2).take 8 = Int.toBytes 8 v2.toInt)
    (hm : (Eq (h.At p) ⋆ R) m) (hk : wp Γ Q X (k v0 v1 v2) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var p, .imm (BitVec.ofNat 64 o0), ())) fun p0 =>
      .load i64 (.var p0.1) fun x0 =>
      .let_ (Op.mk (.add i64) (.var p, .imm (BitVec.ofNat 64 o1), ())) fun p1 =>
      .load i64 (.var p1.1) fun x1 =>
      .let_ (Op.mk (.add i64) (.var p, .imm (BitVec.ofNat 64 o2), ())) fun p2 =>
      .load i64 (.var p2.1) fun x2 => k x0 x1 x2) m :=
  ifv_ld_h ho0 hs0 hm <| ifv_ld_h ho1 hs1 hm <| ifv_ld_h ho2 hs2 hm hk

private theorem ifv_st_h {p : BitVec 64} {h h' : FullHdr} {R : Mem 64 → Prop} {off : Nat}
    {v0 val : BitVec 64} {k : Expr Val Cont []}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 val.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hm : (Eq (h.At p) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At p) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var p, .imm (BitVec.ofNat 64 off), ())) fun a =>
      .store (t := i64) (.var val) (.var a.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice p h.toBytes off 8 hlen hfit; rw [hs] at hsp
  have hm1 : (bytes p h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm'' => hk m' ?_
  show (bytes p h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace p h.toBytes (Int.toBytes 8 val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm''

private theorem ifv_st32_idx {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {v : Arg Val i32} {val : BitVec 32} {R : Mem 64 → Prop} {k : Expr Val Cont []}
    (hv : v.val = val) (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun a =>
      .store (t := i32) v (.var a.1) k) m := by
  subst hv
  exact head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (ifv_addr_mul base idx (by decide) hn) hlt hm hk

private theorem ifv_st32_z {base : BitVec 64} {idx : BitVec 32} {xs : List (BitVec 32)}
    {v : Arg Val i32} {val : BitVec 32} {R : Mem 64 → Prop} {k : Expr Val Cont []}
    (hv : v.val = val) (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set idx.toNat val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun a =>
      .store (t := i32) v (.var a.1) k) m :=
  head_wp_zext rfl (by decide) <| ifv_st32_idx hv (ifv_z64 idx) hlt hm hk

private theorem ifv_st_wvec4 {base : BitVec 64} {fv : BitVec 32} {wvec : List (BitVec 32)}
    {R : Mem 64 → Prop} {k : Expr Val Cont []}
    (hbd : 4 * fv.toNat + 3 < wvec.length) (hm : (array (t := i32) base wvec ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base
      ((((wvec.set (4 * fv.toNat) 0#32).set (4 * fv.toNat + 1) 0#32).set
        (4 * fv.toNat + 2) 0#32).set (4 * fv.toNat + 3) 0#32) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (.var fv, ())) fun p0 =>
       .let_ (Op.mk (.sext 32 64) (.imm 2#32, ())) fun p1 =>
       .let_ (Op.mk (.shl i64) (.var p0.1, .var p1.1, ())) fun p2 =>
       .let_ (Op.mk (.mul i64) (.var p2.1, .imm 4#64, ())) fun p3 =>
       .let_ (Op.mk (.add i64) (.var base, .var p3.1, ())) fun p4 =>
       .store (t := i32) (.imm 0#32) (.var p4.1)
       (.let_ (Op.mk (.zext 32 64) (.var fv, ())) fun q0 =>
        .let_ (Op.mk (.sext 32 64) (.imm 2#32, ())) fun q1 =>
        .let_ (Op.mk (.shl i64) (.var q0.1, .var q1.1, ())) fun q2 =>
        .let_ (Op.mk (.add i64) (.var q2.1, .imm 1#64, ())) fun q3 =>
        .let_ (Op.mk (.mul i64) (.var q3.1, .imm 4#64, ())) fun q4 =>
        .let_ (Op.mk (.add i64) (.var base, .var q4.1, ())) fun q5 =>
        .store (t := i32) (.imm 0#32) (.var q5.1)
        (.let_ (Op.mk (.zext 32 64) (.var fv, ())) fun r0 =>
         .let_ (Op.mk (.sext 32 64) (.imm 2#32, ())) fun r1 =>
         .let_ (Op.mk (.shl i64) (.var r0.1, .var r1.1, ())) fun r2 =>
         .let_ (Op.mk (.add i64) (.var r2.1, .imm 2#64, ())) fun r3 =>
         .let_ (Op.mk (.mul i64) (.var r3.1, .imm 4#64, ())) fun r4 =>
         .let_ (Op.mk (.add i64) (.var base, .var r4.1, ())) fun r5 =>
         .store (t := i32) (.imm 0#32) (.var r5.1)
         (.let_ (Op.mk (.zext 32 64) (.var fv, ())) fun s0 =>
          .let_ (Op.mk (.sext 32 64) (.imm 2#32, ())) fun s1 =>
          .let_ (Op.mk (.shl i64) (.var s0.1, .var s1.1, ())) fun s2 =>
          .let_ (Op.mk (.add i64) (.var s2.1, .imm 3#64, ())) fun s3 =>
          .let_ (Op.mk (.mul i64) (.var s3.1, .imm 4#64, ())) fun s4 =>
          .let_ (Op.mk (.add i64) (.var base, .var s4.1, ())) fun s5 =>
          .store (t := i32) (.imm 0#32) (.var s5.1) k)))) m := by
  have hw0 : 4 * fv.toNat < wvec.length := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hbd
  have hw1 : 4 * fv.toNat + 1 < wvec.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) (Nat.le_of_lt hbd)
  have hw2 : 4 * fv.toNat + 2 < wvec.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) (Nat.le_of_lt hbd)
  exact head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 2) rfl (by decide) <|
    ifv_st32_idx (val := 0#32) rfl (ifv_shl2 fv) hw0 hm fun m1 hm1 =>
    head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 2) rfl (by decide) <| head_wp_add rfl rfl <|
    ifv_st32_idx (val := 0#32) rfl (ifv_shl2_add fv (by decide : 1 < 4))
      (by rw [List.length_set]; exact hw1) hm1 fun m2 hm2 =>
    head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 2) rfl (by decide) <| head_wp_add rfl rfl <|
    ifv_st32_idx (val := 0#32) rfl (ifv_shl2_add fv (by decide : 2 < 4))
      (by rw [List.length_set, List.length_set]; exact hw2) hm2 fun m3 hm3 =>
    head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 2) rfl (by decide) <| head_wp_add rfl rfl <|
    ifv_st32_idx (val := 0#32) rfl (ifv_shl2_add fv (by decide : 3 < 4))
      (by rw [List.length_set, List.length_set, List.length_set]; exact hbd) hm3 hk

private theorem ifv_st_vals2 {base : BitVec 64} {fv : BitVec 32} {vals : List (BitVec 8)}
    {R : Mem 64 → Prop} {k : Expr Val Cont []}
    (hbd : 2 * fv.toNat + 1 < vals.length) (hm : (array (t := i8) base vals ⋆ R) m)
    (hk : ∀ m', (array (t := i8) base
      ((vals.set (2 * fv.toNat) 0#8).set (2 * fv.toNat + 1) 0#8) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (.var fv, ())) fun p0 =>
       .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun p1 =>
       .let_ (Op.mk (.shl i64) (.var p0.1, .var p1.1, ())) fun p2 =>
       .let_ (Op.mk (.add i64) (.var base, .var p2.1, ())) fun p3 =>
       .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p4 =>
       .store (t := i8) (.var p4.1) (.var p3.1)
       (.let_ (Op.mk (.zext 32 64) (.var fv, ())) fun q0 =>
        .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun q1 =>
        .let_ (Op.mk (.shl i64) (.var q0.1, .var q1.1, ())) fun q2 =>
        .let_ (Op.mk (.or i64) (.var q2.1, .imm 1#64, ())) fun q3 =>
        .let_ (Op.mk (.add i64) (.var base, .var q3.1, ())) fun q4 =>
        .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun q5 =>
        .store (t := i8) (.var q5.1) (.var q4.1) k)) m := by
  have hv0 : 2 * fv.toNat < vals.length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt hbd)
  exact head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 1) rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i8) (by decide) (ifv_addr1 base _ (ifv_shl1 fv)) hv0 hm fun m1 hm1 =>
    head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 1) rfl (by decide) <| head_wp_or rfl rfl <| head_wp_add rfl rfl <|
    head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i8) (by decide) (ifv_addr1 base _ (ifv_shl1_or1 fv))
      (by rw [List.length_set]; exact hbd) hm1 hk

private theorem ifv_st8_tr {base : BitVec 64} {idx : BitVec 32} {xs : List (BitVec 8)}
    {v32 : BitVec 32} {val : BitVec 8} {R : Mem 64 → Prop} {k : Expr Val Cont []}
    (hv : v32.setWidth 8 = val) (hlt : idx.toNat < xs.length)
    (hm : (array (t := i8) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i8) base (xs.set idx.toNat val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
      .let_ (Op.mk (.add i64) (.var base, .var z.1, ())) fun a =>
      .let_ (Op.mk (.trunc 32 8) (.imm v32, ())) fun v =>
      .store (t := i8) (.var v.1) (.var a.1) k) m := by
  subst hv
  exact head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i8) (by decide) (ifv_addr1 base _ (ifv_z64 idx)) hlt hm hk

private theorem ifv_prologue_stores {c : FullHdrCfg} {fv : BitVec 32}
    {vals mrk ph ptgt pbst wbst : List (BitVec 8)} {lvl rsns wvec : List (BitVec 32)}
    {R : Mem 64 → Prop} {k : Expr Val Cont []}
    (hw3 : 4 * fv.toNat + 3 < wvec.length) (hv1 : 2 * fv.toNat + 1 < vals.length)
    (hmrk : fv.toNat < mrk.length) (hph : fv.toNat < ph.length)
    (hptgt : fv.toNat < ptgt.length) (hpbst : fv.toNat < pbst.length)
    (hwbst : fv.toNat < wbst.length) (hlvl : fv.toNat < lvl.length)
    (hrsns : fv.toNat < rsns.length)
    (hm : (IfvFrozen c vals mrk ph ptgt pbst wbst lvl rsns wvec ⋆ R) m)
    (hk : ∀ m', (IfvFrozen c ((vals.set (2 * fv.toNat) 0#8).set (2 * fv.toNat + 1) 0#8)
      (mrk.set fv.toNat 0#8) (ph.set fv.toNat 0#8) (ptgt.set fv.toNat 0#8)
      (pbst.set fv.toNat 0#8) (wbst.set fv.toNat 1#8) (lvl.set fv.toNat 0#32)
      (rsns.set fv.toNat 0xFFFFFFFF#32)
      ((((wvec.set (4 * fv.toNat) 0#32).set (4 * fv.toNat + 1) 0#32).set
        (4 * fv.toNat + 2) 0#32).set (4 * fv.toNat + 3) 0#32) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (.var fv, ())) fun p0 =>
       .let_ (Op.mk (.sext 32 64) (.imm 2#32, ())) fun p1 =>
       .let_ (Op.mk (.shl i64) (.var p0.1, .var p1.1, ())) fun p2 =>
       .let_ (Op.mk (.mul i64) (.var p2.1, .imm 4#64, ())) fun p3 =>
       .let_ (Op.mk (.add i64) (.var c.watch_vec, .var p3.1, ())) fun p4 =>
       .store (t := i32) (.imm 0#32) (.var p4.1)
       (.let_ (Op.mk (.zext 32 64) (.var fv, ())) fun q0 =>
        .let_ (Op.mk (.sext 32 64) (.imm 2#32, ())) fun q1 =>
        .let_ (Op.mk (.shl i64) (.var q0.1, .var q1.1, ())) fun q2 =>
        .let_ (Op.mk (.add i64) (.var q2.1, .imm 1#64, ())) fun q3 =>
        .let_ (Op.mk (.mul i64) (.var q3.1, .imm 4#64, ())) fun q4 =>
        .let_ (Op.mk (.add i64) (.var c.watch_vec, .var q4.1, ())) fun q5 =>
        .store (t := i32) (.imm 0#32) (.var q5.1)
        (.let_ (Op.mk (.zext 32 64) (.var fv, ())) fun r0 =>
         .let_ (Op.mk (.sext 32 64) (.imm 2#32, ())) fun r1 =>
         .let_ (Op.mk (.shl i64) (.var r0.1, .var r1.1, ())) fun r2 =>
         .let_ (Op.mk (.add i64) (.var r2.1, .imm 2#64, ())) fun r3 =>
         .let_ (Op.mk (.mul i64) (.var r3.1, .imm 4#64, ())) fun r4 =>
         .let_ (Op.mk (.add i64) (.var c.watch_vec, .var r4.1, ())) fun r5 =>
         .store (t := i32) (.imm 0#32) (.var r5.1)
         (.let_ (Op.mk (.zext 32 64) (.var fv, ())) fun s0 =>
          .let_ (Op.mk (.sext 32 64) (.imm 2#32, ())) fun s1 =>
          .let_ (Op.mk (.shl i64) (.var s0.1, .var s1.1, ())) fun s2 =>
          .let_ (Op.mk (.add i64) (.var s2.1, .imm 3#64, ())) fun s3 =>
          .let_ (Op.mk (.mul i64) (.var s3.1, .imm 4#64, ())) fun s4 =>
          .let_ (Op.mk (.add i64) (.var c.watch_vec, .var s4.1, ())) fun s5 =>
          .store (t := i32) (.imm 0#32) (.var s5.1)
          (.let_ (Op.mk (.zext 32 64) (.var fv, ())) fun v0 =>
           .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun v1 =>
           .let_ (Op.mk (.shl i64) (.var v0.1, .var v1.1, ())) fun v2 =>
           .let_ (Op.mk (.add i64) (.var c.values, .var v2.1, ())) fun v3 =>
           .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun v4 =>
           .store (t := i8) (.var v4.1) (.var v3.1)
           (.let_ (Op.mk (.zext 32 64) (.var fv, ())) fun u0 =>
            .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun u1 =>
            .let_ (Op.mk (.shl i64) (.var u0.1, .var u1.1, ())) fun u2 =>
            .let_ (Op.mk (.or i64) (.var u2.1, .imm 1#64, ())) fun u3 =>
            .let_ (Op.mk (.add i64) (.var c.values, .var u3.1, ())) fun u4 =>
            .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun u5 =>
            .store (t := i8) (.var u5.1) (.var u4.1)
            (.let_ (Op.mk (.zext 32 64) (.var fv, ())) fun m0 =>
             .let_ (Op.mk (.add i64) (.var c.mark, .var m0.1, ())) fun m1 =>
             .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun m2 =>
             .store (t := i8) (.var m2.1) (.var m1.1)
             (.let_ (Op.mk (.zext 32 64) (.var fv, ())) fun h0 =>
              .let_ (Op.mk (.add i64) (.var c.phases, .var h0.1, ())) fun h1 =>
              .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun h2 =>
              .store (t := i8) (.var h2.1) (.var h1.1)
              (.let_ (Op.mk (.zext 32 64) (.var fv, ())) fun t0 =>
               .let_ (Op.mk (.add i64) (.var c.phases_target, .var t0.1, ())) fun t1 =>
               .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun t2 =>
               .store (t := i8) (.var t2.1) (.var t1.1)
               (.let_ (Op.mk (.zext 32 64) (.var fv, ())) fun b0 =>
                .let_ (Op.mk (.add i64) (.var c.phases_best, .var b0.1, ())) fun b1 =>
                .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun b2 =>
                .store (t := i8) (.var b2.1) (.var b1.1)
                (.let_ (Op.mk (.zext 32 64) (.var fv, ())) fun w0 =>
                 .let_ (Op.mk (.add i64) (.var c.walk_best, .var w0.1, ())) fun w1 =>
                 .let_ (Op.mk (.trunc 32 8) (.imm 1#32, ())) fun w2 =>
                 .store (t := i8) (.var w2.1) (.var w1.1)
                 (.let_ (Op.mk (.zext 32 64) (.var fv, ())) fun l0 =>
                  .let_ (Op.mk (.mul i64) (.var l0.1, .imm 4#64, ())) fun l1 =>
                  .let_ (Op.mk (.add i64) (.var c.level, .var l1.1, ())) fun l2 =>
                  .store (t := i32) (.imm 0#32) (.var l2.1)
                  (.let_ (Op.mk (.zext 32 64) (.var fv, ())) fun z0 =>
                   .let_ (Op.mk (.mul i64) (.var z0.1, .imm 4#64, ())) fun z1 =>
                   .let_ (Op.mk (.add i64) (.var c.reason, .var z1.1, ())) fun z2 =>
                   .store (t := i32) (.imm 4294967295#32) (.var z2.1) k))))))))))))) m := by
  unfold IfvFrozen at hm hk
  refine sep_f1 (fun hm0 hk0 => ifv_st_wvec4 hw3 hm0 hk0) hm fun m1 hm1 =>
    sep_f2 (sep_f1 fun hm0 hk0 => ifv_st_vals2 hv1 hm0 hk0) hm1 fun m2 hm2 =>
    sep_f2 (sep_f2 (sep_f1 fun hm0 hk0 => ifv_st8_tr rfl hmrk hm0 hk0)) hm2 fun m3 hm3 =>
    sep_f2 (sep_f2 (sep_f2 (sep_f1 fun hm0 hk0 => ifv_st8_tr rfl hph hm0 hk0))) hm3 fun m4 hm4 =>
    sep_f2 (sep_f2 (sep_f2 (sep_f2 (sep_f1 fun hm0 hk0 => ifv_st8_tr rfl hptgt hm0 hk0)))) hm4
      fun m5 hm5 =>
    sep_f2 (sep_f2 (sep_f2 (sep_f2 (sep_f2 (sep_f1 fun hm0 hk0 =>
      ifv_st8_tr rfl hpbst hm0 hk0))))) hm5 fun m6 hm6 =>
    sep_f2 (sep_f2 (sep_f2 (sep_f2 (sep_f2 (sep_f2 (sep_f1 fun hm0 hk0 =>
      ifv_st8_tr rfl hwbst hm0 hk0)))))) hm6 fun m7 hm7 =>
    sep_f2 (sep_f2 (sep_f2 (sep_f2 (sep_f2 (sep_f2 (sep_f2 (sep_f1 fun hm0 hk0 =>
      ifv_st32_z (val := 0#32) rfl hlvl hm0 hk0))))))) hm7 fun m8 hm8 =>
    sep_f2 (sep_f2 (sep_f2 (sep_f2 (sep_f2 (sep_f2 (sep_f2 (sep_f2 fun hm0 hk0 =>
      ifv_st32_z (val := 0xFFFFFFFF#32) rfl hrsns hm0 hk0))))))) hm8 hk

end Kit

/-! ## 4. Main WP Soundness Theorem -/

/-- WP soundness proof for `kissat_init_fresh_variable`. -/
public theorem kissat_init_fresh_variable_wp (Γ : Env)
    (hInv : Γ.Has "f64u_inv_u64" f64uInvU64Spec)
    (hSub : Γ.Has "f64u_sub" f64uSubSpec)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (hPush : Γ.Has "kissat_push_heap" pushHeapSpec) :
    ∀ a m Q X, kissatInitFreshVariableSpec a m Q X →
      Func.wp Γ kissat_init_fresh_variable_body a m Q X := by
  rintro ⟨p, fv, ⟨⟩⟩ m Q X ⟨h, vals, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, wvec,
    qp, qn, qs, hp, ps, gu, sc, R, hcv32, hfv, hvals, hwvec, hmrk, hph, hptgt, hpbst, hwbst,
    hfl, hlvl, hrsns, hqp, hqn, hqs, hhp, hps, hgu, hsc, hm, hQ⟩
  rw [ifv_mem_split] at hm
  unfold Func.wp kissat_init_fresh_variable_body
  refine ifv_ld_h3 (by decide) h.slice_values (by decide) h.slice_mark
    (by decide) h.slice_flags hm <|
    ifv_ld_h3 (by decide) h.slice_level (by decide) h.slice_reason
    (by decide) h.slice_pos hm <|
    ifv_ld_h3 (by decide) h.slice_q_prev (by decide) h.slice_q_next
    (by decide) h.slice_q_stamp hm <|
    ifv_ld_h3 (by decide) h.slice_phases (by decide) h.slice_phases_target
    (by decide) h.slice_phases_best hm <|
    ifv_ld_h3 (by decide) h.slice_walk_best (by decide) h.slice_watch_vec
    (by decide) h.slice_score hm ?_
  have hw3 : 4 * fv.toNat + 3 < wvec.length :=
    Nat.lt_of_lt_of_le (ifv_lt_4mul hfv (by decide : 3 < 4)) hwvec
  have hv1 : 2 * fv.toNat + 1 < vals.length := Nat.lt_of_lt_of_le (ifv_lt_2mul hfv) hvals
  refine ifv_prologue_stores hw3 hv1 (Nat.lt_of_lt_of_le hfv hmrk) (Nat.lt_of_lt_of_le hfv hph)
    (Nat.lt_of_lt_of_le hfv hptgt) (Nat.lt_of_lt_of_le hfv hpbst) (Nat.lt_of_lt_of_le hfv hwbst)
    (Nat.lt_of_lt_of_le hfv hlvl) (Nat.lt_of_lt_of_le hfv hrsns) (sep_swap2 hm) fun m1 hm1 => ?_
  let vals1 := (vals.set (2 * fv.toNat) 0#8).set (2 * fv.toNat + 1) 0#8
  let mrk1 := mrk.set fv.toNat 0#8
  let ph1 := ph.set fv.toNat 0#8
  let ptgt1 := ptgt.set fv.toNat 0#8
  let pbst1 := pbst.set fv.toNat 0#8
  let wbst1 := wbst.set fv.toNat 1#8
  let lvl1 := lvl.set fv.toNat 0#32
  let rsns1 := rsns.set fv.toNat 0xFFFFFFFF#32
  let wvec1 := (((wvec.set (4 * fv.toNat) 0#32).set (4 * fv.toNat + 1) 0#32).set
    (4 * fv.toNat + 2) 0#32).set (4 * fv.toNat + 3) 0#32
  let Rf := IfvFrozen h.cfg vals1 mrk1 ph1 ptgt1 pbst1 wbst1 lvl1 rsns1 wvec1
  have hm1_ps : (array (t := i32) h.pos ps ⋆ (array (t := i32) h.glue_used gu ⋆
      (array64 h.score sc ⋆ (array (t := i32) h.flags fl ⋆ (array (t := i32) h.q_prev qp ⋆
        (array (t := i32) h.q_next qn ⋆ (array (t := i32) h.q_stamp qs ⋆
          (array (t := i32) h.heap hp ⋆ (Eq (h.At p) ⋆ (Rf ⋆ R)))))))))) m1 := by
    have h1 := sep_rot3 (sep_swap2 hm1); unfold IfvActive at h1
    simpa only [sep_assoc] using h1
  clear hm hm1
  refine ifv_st32_z (val := 0xFFFFFFFF#32) rfl (Nat.lt_of_lt_of_le hfv hps) hm1_ps
    fun m2 hm2 => ?_
  let ps1 := ps.set fv.toNat 0xFFFFFFFF#32
  have hm2_h := ifv_ps_to_h ▸ hm2
  clear hm1_ps hm2
  have hgu31 : 31 < gu.length := hgu.symm ▸ (by decide)
  refine ifv_ld_h (by decide) h.slice_glue_used hm2_h <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide) rfl hgu31 (sep_swap2 hm2_h) ?_
  refine wp_join_group (ts := [i32]) (fun _ mk => mk = m2) ?_ ?_
  · rintro _ ⟨k, ⟨⟩⟩ _ rfl
    rw [Blocks.get_here]
    have hgu31_a : h.glue_used + 31#64 * 4#64 = h.glue_used + BitVec.ofNat 64 (i32.bytes * 31) :=
      rfl
    refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      wp_store_array (t := i32) (by decide) hgu31_a hgu31 (sep_swap2 hm2_h) fun m3 hm3 => ?_
    let gu_k := gu.set 31 k
    have hm3' := sep_rot3 (sep_swap2 hm3)
    clear hm2_h hm3
    refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_zext rfl (by decide) <|
      head_wp_call rfl (hInv _ m3 _ X fun inv_r =>
      head_wp_call rfl (hSub _ m3 _ X fun sc_r =>
      wp_store_array64 (ifv_addr_mul h.score _ (by decide) (ifv_z64 fv))
        (Nat.lt_of_lt_of_le hfv hsc) hm3' fun m4 hm4 => ?_))
    let sc1 := sc.set fv.toNat sc_r
    have hm4_m := ifv_act_to_fg ▸ hm4
    clear hm3' hm4
    refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_or (va := 1#32) (vb := 8#32) rfl rfl <|
      head_wp_or (va := 1#32 ||| 8#32) (vb := 16#32) rfl rfl <|
      wp_store_array (t := i32) (by decide) (ifv_addr_mul h.flags _ (by decide) (ifv_z64 fv))
        (Nat.lt_of_lt_of_le hfv hfl) (sep_swap2 hm4_m) fun m5 hm5 => ?_
    let fl0 := fl.set fv.toNat (1#32 ||| 8#32 ||| 16#32)
    have hm5' := sep_swap2 hm5; clear hm4_m hm5
    refine head_wp_shl_imm (va := fv) (c := 1) rfl (by decide) <|
      head_wp_call (vs := (p, fv <<< (1 : Nat), ())) rfl ?_
    have hnot_le : ¬ h.cur_vars.toNat ≤ (fv <<< (1 : Nat)).toNat / 2 :=
      Nat.not_le.mpr (Nat.lt_of_le_of_lt (ifv_shl1_32_div2 fv) hfv)
    have hfl0_len : h.cur_vars.toNat ≤ fl0.length := by rw [List.length_set]; exact hfl
    have hguk_len : gu_k.length = 64 := by rw [List.length_set]; exact hgu
    refine hMark _ m5 _ X ⟨h, fl0, gu_k, _, hcv32, hfl0_len, hguk_len, by
      rw [sep_assoc, sep_assoc]; exact hm5', ?_⟩
    rw [ite_eq_right (fun hc => absurd hc hnot_le)]; dsimp only; intro m6 hm6
    let lit_m := fv <<< (1 : Nat)
    let v_m := lit_m.toNat / 2
    let fv_m := fl0[v_m]?.getD 0#32
    let fbit_m := if (lit_m &&& 1#32) ≠ 0#32 then 64#32 else 32#32
    let fl1 := fl0.set v_m (fv_m ||| 8#32 ||| fbit_m)
    let gu1 := if (fv_m &&& fbit_m) = 0#32 then extSet64List gu_k 24 (extGet64Val gu_k 24 + 1#64)
      else gu_k
    have hfl1_len : fl1.length = fl.length := by rw [List.length_set, List.length_set]
    have hgu1_len : gu1.length = 64 := by
      dsimp only [gu1]
      by_cases hc : (fv_m &&& fbit_m) = 0#32
      · simp only [hc, ↓reduceIte, extSet64List, List.length_set, hguk_len]
      · simp only [hc, ↓reduceIte, hguk_len]
    have hgu1_23 : gu1[23]? = gu[23]? := by
      have h23_k : gu_k[23]? = gu[23]? := List.getElem?_set_ne (by decide)
      dsimp only [gu1]
      by_cases hc : (fv_m &&& fbit_m) = 0#32
      · simp only [hc, ↓reduceIte, extSet64List]
        rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]; exact h23_k
      · simp only [hc, ↓reduceIte, h23_k]
    rw [sep_assoc, sep_assoc] at hm6
    clear hm5'
    refine ifv_ld_h (by decide) h.slice_q_first hm6 <| head_wp_trunc rfl (by decide) ?_
    let old_f : BitVec 32 := h.q_first.setWidth 32
    have hm6_qp := ifv_fg_to_q ▸ hm6; clear hm6
    refine ifv_st32_z (val := 0xFFFFFFFF#32) rfl (Nat.lt_of_lt_of_le hfv hqp) hm6_qp
      fun m7 hm7 => ?_
    let qp0 := qp.set fv.toNat 0xFFFFFFFF#32
    have hqp0_len : qp0.length = qp.length := List.length_set
    have hm7_h := sep_swap2 hm7; clear hm6_qp hm7
    let RfQ := (array (t := i32) h.flags fl1 ⋆ array (t := i32) h.glue_used gu1) ⋆
      ((array (t := i32) h.heap hp ⋆ (array (t := i32) h.pos ps1 ⋆ array64 h.score sc1)) ⋆
        (Rf ⋆ R))
    refine wp_join_group (ts := []) (fun _ m8 =>
      ∃ (ql' : BitVec 64) (qp1 qn1 : List (BitVec 32)),
        qp1.length = qp.length ∧ qn1.length = qn.length ∧
        (Eq ((h.set_q_last ql').At p) ⋆ (array (t := i32) h.q_prev qp1 ⋆
          (array (t := i32) h.q_next qn1 ⋆ (array (t := i32) h.q_stamp qs ⋆ RfQ)))) m8) ?_ ?_
    · rintro _ ⟨⟩ m8 ⟨ql', qp1, qn1, lqp1, lqn1, hm8⟩
      rw [Blocks.get_here]
      let hq1 := h.set_q_last ql'
      refine head_wp_zext rfl (by decide) <|
        ifv_st_h (h' := hq1.set_q_first (fv.setWidth 64)) (by decide) hq1.slice_q_first
          (hq1.set_q_first_toBytes _) hm8 fun m9 hm9 => ?_
      let hq2 := hq1.set_q_first (fv.setWidth 64)
      refine ifv_st32_z (val := 0#32) rfl (Nat.lt_of_lt_of_le hfv hqs) (sep_rot4 hm9)
        fun m10 hm10 => ?_
      let qs1 := qs.set fv.toNat 0#32
      have hm10_h := ifv_q_to_heap ▸ hm10
      clear hm8 hm9 hm10
      refine wp_join_group (ts := []) (fun _ m11 =>
        ∃ (hl' : BitVec 64) (hp1 ps2 : List (BitVec 32)),
          hp1.length = hp.length ∧ ps2.length = ps.length ∧
          (Eq ((hq2.set_heap_len hl').At p) ⋆
            ((array (t := i32) h.heap hp1 ⋆ (array (t := i32) h.pos ps2 ⋆ array64 h.score sc1)) ⋆
            ((array (t := i32) h.flags fl1 ⋆ array (t := i32) h.glue_used gu1) ⋆
            ((array (t := i32) h.q_prev qp1 ⋆ (array (t := i32) h.q_next qn1 ⋆
              array (t := i32) h.q_stamp qs1)) ⋆ (Rf ⋆ R))))) m11) ?_ ?_
      · rintro _ ⟨⟩ m11 ⟨hl', hp1, ps2, lhp1, lps2, hm11⟩
        rw [Blocks.get_here]
        let hq3 := hq2.set_heap_len hl'
        refine ifv_ld_h (by decide) hq3.slice_unassigned hm11 <| head_wp_add rfl rfl <|
          ifv_st_h (h' := hq3.set_unassigned (hq3.unassigned + 1#64)) (by decide)
            hq3.slice_unassigned (hq3.set_unassigned_toBytes _) hm11 fun m12 hm12 =>
          head_wp_ret rfl ?_
        have hm12_fin : (initFreshVarMem p
            ((((h.set_unassigned (h.unassigned + 1#64)).set_heap_len hl').set_q_first
              (fv.setWidth 64)).set_q_last ql')
            vals1 mrk1 ph1 ptgt1 pbst1 wbst1 fl1 lvl1 rsns1 wvec1
            qp1 qn1 qs1 hp1 ps2 gu1 sc1 ⋆ R) m12 := by
          rw [ifv_mem_cfg (ifv_hdr_cfg4 h _ hl' _ ql'), ← ifv_hdr_comm h ql' (fv.setWidth 64) hl']
          exact ifv_heap_to_act ▸ hm12
        exact hQ (h.unassigned + 1#64) hl' (fv.setWidth 64) ql'
          vals1 mrk1 ph1 ptgt1 pbst1 wbst1 fl1 lvl1 rsns1 wvec1
          qp1 qn1 qs1 hp1 ps2 gu1 sc1 m12
          (by rw [List.length_set, List.length_set]) List.length_set List.length_set
          List.length_set List.length_set List.length_set hfl1_len List.length_set
          List.length_set
          (by rw [List.length_set, List.length_set, List.length_set, List.length_set])
          lqp1 lqn1 List.length_set lhp1 lps2 hgu1_len hgu1_23 List.length_set
          (ifv_vals2_at0 hv1) (ifv_vals2_at1 hv1) (fun l _ hne => ifv_vals2_oth hne)
          (by rw [List.getElem?_set_self (Nat.lt_of_lt_of_le hfv hmrk)]; rfl)
          (fun v _ hne => List.getElem?_set_ne hne.symm)
          (by rw [List.getElem?_set_self (Nat.lt_of_lt_of_le hfv hlvl)]; rfl)
          (fun v _ hne => List.getElem?_set_ne hne.symm)
          (by rw [List.getElem?_set_self (Nat.lt_of_lt_of_le hfv hrsns)]; rfl)
          (fun v _ hne => List.getElem?_set_ne hne.symm)
          (fun k' hk' => ifv_wvec4_at hw3 hk') (fun i _ hne => ifv_wvec4_oth hne)
          hm12_fin
      · intro J2 hJ2
        have hself_hl := ifv_set_hl_self h ql' (fv.setWidth 64)
        have hcv_q2 := ifv_cv_q2 h ql' (fv.setWidth 64)
        refine ifv_ld_h (by decide) hq2.slice_stable hm10_h <|
          head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun _ => ?_) (fun _ => ?_)
        · refine head_wp_call (vs := (p, fv, ())) rfl (hPush _ m10 _ X ⟨hq2, hp, ps1, sc1, _,
            ⟨hcv_q2 ▸ hcv32, hcv_q2 ▸ hhp, by rw [hcv_q2, List.length_set]; exact hps,
              by rw [hcv_q2, List.length_set]; exact hsc⟩,
            by rw [ifv_heap_cfg (ifv_hdr_cfg2 h ql' _)]; exact hm10_h,
            fun hl' hp' ps' m11 lhp' lps' hm11 =>
              head_wp_jump rfl rfl <| hJ2 () m11 ⟨hl', hp', ps', lhp',
                lps'.trans List.length_set,
                by rw [ifv_heap_cfg (ifv_hdr_cfg3 h ql' _ hl')] at hm11; exact hm11⟩⟩)
        · exact head_wp_jump rfl rfl <| hJ2 () m10 ⟨h.heap_len, hp, ps1, rfl, List.length_set,
            hself_hl.symm ▸ hm10_h⟩
    · intro J1 hJ1
      refine head_wp_zext rfl (by decide) <| ifv_ld_h (by decide) h.slice_cur_vars hm7_h <|
        head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun hlt_b => ?_) (fun _ => ?_)
      · have hold_lt : old_f.toNat < h.cur_vars.toNat := by
          unfold BitVec.ult at hlt_b; dsimp only [Arg.val] at hlt_b
          simpa only [ifv_z64] using of_decide_eq_true hlt_b
        refine ifv_st32_z (val := old_f) rfl (Nat.lt_of_lt_of_le hfv hqn) (sep_rot3 hm7_h)
          fun m8a hm8a => ?_
        have hm8a_qp : (array (t := i32) h.q_prev qp0 ⋆
            (Eq (h.At p) ⋆ (array (t := i32) h.q_next (qn.set fv.toNat old_f) ⋆
              (array (t := i32) h.q_stamp qs ⋆ RfQ)))) m8a :=
          sep_rot3 (sep_swap2 hm8a)
        refine ifv_st32_z (val := fv) rfl (by rw [hqp0_len]; exact Nat.lt_of_lt_of_le hold_lt hqp)
          hm8a_qp fun m8b hm8b => head_wp_jump rfl rfl <| hJ1 () m8b
            ⟨h.q_last, qp0.set old_f.toNat fv, qn.set fv.toNat old_f,
              by rw [List.length_set, hqp0_len], List.length_set,
              ifv_set_ql_self h ▸ sep_swap2 hm8b⟩
      · refine ifv_st32_z (val := 0xFFFFFFFF#32) rfl (Nat.lt_of_lt_of_le hfv hqn) (sep_rot3 hm7_h)
          fun m8a hm8a => head_wp_zext rfl (by decide) <|
          ifv_st_h (h' := h.set_q_last (fv.setWidth 64)) (by decide) h.slice_q_last
            (h.set_q_last_toBytes _) (sep_swap2 hm8a) fun m8b hm8b =>
          head_wp_jump rfl rfl <| hJ1 () m8b
            ⟨fv.setWidth 64, qp0, qn.set fv.toNat 0xFFFFFFFF#32, hqp0_len, List.length_set,
              sep_rot3_inv (sep_swap2 hm8b)⟩
  · intro Jk hJk
    refine head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
      (fun _ => head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJk (_, ()) m2 rfl))
      (fun _ => head_wp_jump rfl rfl (hJk (_, ()) m2 rfl))

end LeanQbe.T.Examples.Kissat.Proofs.Internal
