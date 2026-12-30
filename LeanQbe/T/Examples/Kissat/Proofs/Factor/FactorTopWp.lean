/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.FactorTopHelpers
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Phase WP Helpers for `kissat_factor` (`Proofs.Factor.FactorTopWp`)

Exit-cleanup and touched-literal re-evaluation phase WP proofs for `kissat_factor`
(`O(1)` `FC.Head` proofs, `0` `public section`, `0` `FullMem`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor

/-! ## 0. Pure `Nat`/`BitVec`, Separation, `ArrSet` & `FC.Head` Micro-Kit -/

section Kit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem ft_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem ft_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem ft_add1_64 {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := ft_add64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) hn)
private theorem ft_add32 {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem ft_add1_32 {x : BitVec 32} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := ft_add32 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) hn)
private theorem ft_sub1_64 {x : BitVec 64} (h : 0 < x.toNat) : (x - 1#64).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
private theorem ft_sub1_32 {x : BitVec 32} (h : 0 < x.toNat) : (x - 1#32).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
private theorem ft_sub_step {n k : Nat} (h : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self k)
private theorem ft_lt30 {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 30 :=
  Nat.lt_trans h (by decide)
private theorem ft_lt32 {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 32 :=
  Nat.lt_trans h (by decide)
private theorem ft_2lt64 {n : Nat} (h : n < 2 * dimacsBound) : 2 * n < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem ft_addr8 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 8#64 = b + BitVec.ofNat 64 (8 * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), hn, Nat.mul_comm]
private theorem ft_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]
private theorem ft_addr1 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx = b + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change idx.toNat = (BitVec.ofNat 64 (1 * n)).toNat
    rw [Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt]
private theorem ft_getD_eq {α : Type} (d : α) {xs : List α} {i j : Nat}
    (hij : i = j) (hi : i < xs.length) : xs[i]'hi = xs[j]?.getD d := by
  subst hij; rw [List.getElem?_eq_getElem hi]; rfl

private theorem ft_assoc {A B C : Mem 64 → Prop} (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m :=
  sep_assoc A B C ▸ h
private theorem ft_unassoc {A B C : Mem 64 → Prop} (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m :=
  (sep_assoc A B C).symm ▸ h
private theorem ft_rot2 {A B C : Mem 64 → Prop} (h : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem ft_rot3 {A B C D : Mem 64 → Prop} (h : (A ⋆ (B ⋆ (C ⋆ D))) m) :
    (C ⋆ (A ⋆ (B ⋆ D))) m := ft_rot2 (sep_mono_r (fun _ => ft_rot2) h)
private theorem ft_unrot3 {A B C D : Mem 64 → Prop} (h : (C ⋆ (A ⋆ (B ⋆ D))) m) :
    (A ⋆ (B ⋆ (C ⋆ D))) m := sep_mono_r (fun _ => ft_rot2) (ft_rot2 h)
private theorem ft_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem ft_ld_r {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, S m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  ft_ld_l (sep_comm P S ▸ hm) hl
private theorem ft_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem ft_ld32_r {P R : Mem 64 → Prop} {a idx : BitVec 64} {xs : List (BitVec 32)}
    {i : Nat} (hn : idx.toNat = i) (hi : i < xs.length)
    (hm : (P ⋆ (array (t := i32) a xs ⋆ R)) m) :
    loadVal m i32 (a + idx * 4#64) = some (xs[i]'hi) :=
  ft_addr4 hn ▸ ft_ld_r hm (loadVal_array (t := i32) (by decide) hi)
private theorem ft_ld32_rr {P Q R : Mem 64 → Prop} {a idx : BitVec 64} {xs : List (BitVec 32)}
    {i : Nat} (hn : idx.toNat = i) (hi : i < xs.length)
    (hm : (P ⋆ (Q ⋆ (array (t := i32) a xs ⋆ R))) m) :
    loadVal m i32 (a + idx * 4#64) = some (xs[i]'hi) :=
  ft_ld_r hm (ft_ld32_r hn hi)
private theorem ft_hdr_ld_base {hp : BitVec 64} {h0 : FullHdr} {val : BitVec 64} {off : Nat}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hh : h0.At hp = m1) :
    loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h0.toBytes m1 := hh; rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem ft_hdr_st_base {hp : BitVec 64} {h0 h1 : FullHdr} {v0 v : BitVec 64} {off : Nat}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h0.At hp = m1) : storeOk m1 i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h1.At hp) (storeMem m1 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h0.toBytes m1 := hh; rw [hsp] at hm1
  have hr := store_cell64 v hm1; refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hupd, bytes_slice_replace hp h0.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2
private theorem ft_ld_hdr {hp : BitVec 64} {h0 : FullHdr} {S : Mem 64 → Prop}
    {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h0.At hp) ⋆ S) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl (ft_ld_l hm (ft_hdr_ld_base hoff hs)) hk
private theorem ft_st_hdr {hp : BitVec 64} {h0 h1 : FullHdr} {S : Mem 64 → Prop}
    {off : Nat} {v0 v : BitVec 64} {k : Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hm : (Eq (h0.At hp) ⋆ S) m) (hk : ∀ m', (Eq (h1.At hp) ⋆ S) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) (.var v) (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_store rfl rfl (ft_st_l hm (ft_hdr_st_base hoff hs hupd)) hk
private theorem ft_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ft_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ft_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl (fun ht => hT (eq_of_beq ht))
    (fun hf => hF (ne_of_beq_false hf))
private theorem ft_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl (fun ht => hT (bne_iff_ne.mp ht))
    (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem ft_arrSet_heap (h : FullHdr) (vs : ArrVals) :
    ArrSet h facHeapArrs vs = (array (t := i32) h.heap vs.heap ⋆
      array (t := i32) h.pos vs.pos ⋆ array64 h.score vs.score) := by
  change (array (t := i32) h.heap vs.heap ⋆
    (array (t := i32) h.pos vs.pos ⋆ (array64 h.score vs.score ⋆ emp))) = _
  rw [sep_emp, ← sep_assoc]
private theorem ft_arrSet_gu (h : FullHdr) (vs : ArrVals) :
    ArrSet h [.glue_used] vs = array (t := i32) h.glue_used vs.glue_used := by
  change (array (t := i32) h.glue_used vs.glue_used ⋆ emp) = _; rw [sep_emp]
private theorem ft_arrSet_stamp (h : FullHdr) (vs : ArrVals) :
    ArrSet h facStampArrs vs =
      (array (t := i32) h.q_next vs.q_next ⋆ array (t := i32) h.q_stamp vs.q_stamp) := by
  change (array (t := i32) h.q_next vs.q_next ⋆
    (array (t := i32) h.q_stamp vs.q_stamp ⋆ emp)) = _; rw [sep_emp]
private theorem ft_arrSet_endZero (h : FullHdr) (vs : ArrVals) :
    ArrSet h facEndZeroArrs vs =
      (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
        array (t := i32) h.tarjan_reach vs.tarjan_reach) := by
  change (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
    (array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ emp)) = _; rw [sep_emp]
private theorem ft_arrSet_clear (h : FullHdr) (vs : ArrVals) :
    ArrSet h facClearArrs vs =
      (array (t := i8) h.lit_mark vs.lit_mark ⋆ array (t := i32) h.work_stk2 vs.work_stk2) := by
  change (array (t := i8) h.lit_mark vs.lit_mark ⋆
    (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ emp)) = _; rw [sep_emp]
private theorem ft_arrSet_updLoop (h : FullHdr) (vs : ArrVals) :
    ArrSet h facUpdLoopArrs vs =
      (ArrSet h factorUpdLitArrs vs ⋆ array (t := i32) h.work_stk2 vs.work_stk2) := by
  change (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.repr vs.repr ⋆
    (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
      (array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ emp))))) =
    ((array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.repr vs.repr ⋆
      (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
        (array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ emp)))) ⋆
      array (t := i32) h.work_stk2 vs.work_stk2)
  rw [sep_emp, sep_emp, sep_assoc, sep_assoc, sep_assoc]
private theorem ft_arrSet_touch (h : FullHdr) (vs : ArrVals) :
    ArrSet h facTouchArrs vs = (array (t := i8) h.lit_mark vs.lit_mark ⋆
      array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf) := by
  change (array (t := i8) h.lit_mark vs.lit_mark ⋆ (array (t := i32) h.arena vs.arena ⋆
    (array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ emp)))) = _
  rw [sep_emp, ← sep_assoc, ← sep_assoc]
private theorem ft_heap_carve_mem {hp : BitVec 64} {h : FullHdr} {hp_c ps_c : List (BitVec 32)}
    {sc_c : List (BitVec 64)} {Rh : Mem 64 → Prop}
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.heap hp_c ⋆ array (t := i32) h.pos ps_c ⋆
      array64 h.score sc_c) ⋆ Rh) m) : (Heap.HeapMem hp h hp_c ps_c sc_c ⋆ Rh) m := by
  dsimp only [Heap.HeapMem]; rwa [← sep_assoc (Eq (h.At hp)), ← sep_assoc (Eq (h.At hp))] at hm
private theorem ft_heap_uncarve_mem {hp : BitVec 64} {h : FullHdr} {hp_c ps_c : List (BitVec 32)}
    {sc_c : List (BitVec 64)} {Rh : Mem 64 → Prop}
    (hm : (Heap.HeapMem hp h hp_c ps_c sc_c ⋆ Rh) m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.heap hp_c ⋆ array (t := i32) h.pos ps_c ⋆
      array64 h.score sc_c) ⋆ Rh) m := by
  dsimp only [Heap.HeapMem] at hm; rwa [sep_assoc (Eq (h.At hp)), sep_assoc (Eq (h.At hp))] at hm
private theorem ft_heap_score_in {hp : BitVec 64} {h : FullHdr} {hp_c ps_c : List (BitVec 32)}
    {sc_c : List (BitVec 64)} {Rh : Mem 64 → Prop}
    (hm : (Heap.HeapMem hp h hp_c ps_c sc_c ⋆ Rh) m) :
    (array64 h.score sc_c ⋆
      ((Eq (h.At hp) ⋆ array (t := i32) h.heap hp_c ⋆ array (t := i32) h.pos ps_c) ⋆ Rh)) m := by
  dsimp only [Heap.HeapMem] at hm
  rw [sep_comm _ (array64 h.score sc_c), sep_assoc] at hm; exact hm
private theorem ft_heap_score_out {hp : BitVec 64} {h : FullHdr} {hp_c ps_c : List (BitVec 32)}
    {sc_c : List (BitVec 64)} {Rh : Mem 64 → Prop}
    (hm : (array64 h.score sc_c ⋆
      ((Eq (h.At hp) ⋆ array (t := i32) h.heap hp_c ⋆ array (t := i32) h.pos ps_c) ⋆ Rh)) m) :
    (Heap.HeapMem hp h hp_c ps_c sc_c ⋆ Rh) m := by
  dsimp only [Heap.HeapMem]
  rw [← sep_assoc, sep_comm (array64 h.score sc_c)] at hm; exact hm
private theorem ft_carve2 {H A B R : Mem 64 → Prop} (hm : (H ⋆ (A ⋆ B) ⋆ R) m) :
    (H ⋆ (A ⋆ (B ⋆ R))) m := by rwa [sep_assoc H, sep_assoc A] at hm
private theorem ft_uncarve2 {H A B R : Mem 64 → Prop} (hm : (H ⋆ (A ⋆ (B ⋆ R))) m) :
    (H ⋆ (A ⋆ B) ⋆ R) m := by rwa [← sep_assoc A, ← sep_assoc H] at hm
private theorem ft_touch_in {H Lm Ar Ws2 Sb R : Mem 64 → Prop}
    (hm : (H ⋆ (Lm ⋆ Ar ⋆ Ws2 ⋆ Sb) ⋆ R) m) : (Lm ⋆ Ws2 ⋆ (Ar ⋆ (Sb ⋆ (H ⋆ R)))) m := by
  have h1 : (H ⋆ (Lm ⋆ (Ar ⋆ (Ws2 ⋆ (Sb ⋆ R))))) m := by
    rwa [sep_assoc H, sep_assoc ((Lm ⋆ Ar) ⋆ Ws2), sep_assoc (Lm ⋆ Ar), sep_assoc Lm] at hm
  exact ft_unassoc (fac_touch_carve_swap h1)
private theorem ft_touch_out {H Lm Ar Ws2 Sb R : Mem 64 → Prop}
    (hm : (Lm ⋆ Ws2 ⋆ (Ar ⋆ (Sb ⋆ (H ⋆ R)))) m) : (H ⋆ (Lm ⋆ Ar ⋆ Ws2 ⋆ Sb) ⋆ R) m := by
  have h2 := fac_touch_uncarve_swap (ft_assoc hm)
  rwa [← sep_assoc Lm, ← sep_assoc (Lm ⋆ Ar), ← sep_assoc ((Lm ⋆ Ar) ⋆ Ws2), ← sep_assoc H] at h2

end Kit

@[expose] public noncomputable def facUnbumpFreshLoopExpr {rs : List Ty}
    (hp initCv scPtr fi0 : BitVec 64)
    (cont : Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun (p1 : Tup Val [i64]) =>
    cLet (OpCode.cmp CmpOp.ugt i64) (Arg.var p1.fst, Arg.var initCv, PUnit.unit) fun pc =>
    Expr.jnz (Arg.var pc.fst)
      (cLet (OpCode.sub i64) (Arg.var p1.fst, Arg.imm 1, PUnit.unit) fun p2 =>
       Expr.group (sig := [[]]) (fun Jif => Blocks.cons (fun _ =>
         Expr.jump Js.fst (Arg.var p2.fst, PUnit.unit)) Blocks.nil) fun Jif =>
       cLet (OpCode.mul i64) (Arg.var p2.fst, Arg.imm 8, PUnit.unit) fun m1 =>
       cLet (OpCode.add i64) (Arg.var scPtr, Arg.var m1.fst, PUnit.unit) fun a1 =>
       cLd i64 (Arg.var a1.fst) fun ld =>
       cLet (OpCode.cmp CmpOp.ne i64) (Arg.var ld, Arg.imm 0, PUnit.unit) fun pne =>
       Expr.jnz (Arg.var pne.fst)
         (cLet (OpCode.mul i64) (Arg.var p2.fst, Arg.imm 8, PUnit.unit) fun m2 =>
          cLet (OpCode.add i64) (Arg.var scPtr, Arg.var m2.fst, PUnit.unit) fun a2 =>
          cSt i64 (Arg.imm (t := i64) 0) (Arg.var a2.fst)
          (cLet (OpCode.trunc 64 32) (Arg.var p2.fst, PUnit.unit) fun p3 =>
           Expr.call (as := [i64, i32]) (bs := []) "kissat_bubble_down"
             (Arg.var hp, Arg.var p3.fst, PUnit.unit) fun _ =>
           Expr.jump Jif.fst PUnit.unit))
         (Expr.jump Jif.fst PUnit.unit))
      cont)
    Blocks.nil) fun Js => Expr.jump Js.fst (Arg.var fi0, PUnit.unit)

@[expose] public noncomputable def facUnbumpFreshExpr {rs : List Ty} (hp initCv : BitVec 64)
    (cont : Expr Val Cont rs) : Expr Val Cont rs :=
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 216, PUnit.unit) fun p =>
  cLd i64 (Arg.var p.fst) fun scPtr =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 776, PUnit.unit) fun p =>
  cLd i64 (Arg.var p.fst) fun fi0 =>
  facUnbumpFreshLoopExpr hp initCv scPtr fi0 cont

private theorem fac_unbump_fresh_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hBubbleDown : Γ.Has "kissat_bubble_down" Heap.bubbleDownSpec)
    {hp initCv : BitVec 64} {h_e : FullHdr} {vs_e : ArrVals} {R : Mem 64 → Prop}
    {m_e : Mem 64} {cont : Expr Val Cont rs}
    (hb_e : FactorHdrBounds h_e) (hlen_e : ArrLensOk h_e factorAllArrs vs_e)
    (hm_e : (Eq (h_e.At hp) ⋆ ArrSet h_e factorAllArrs vs_e ⋆ R) m_e)
    (hcont : ∀ (hp' ps' : List (BitVec 32)) (sc' : List (BitVec 64)) (m' : Mem 64),
      hp'.length = h_e.max_vars.toNat → ps'.length = h_e.max_vars.toNat →
      sc'.length = h_e.max_vars.toNat →
      (Eq (h_e.At hp) ⋆ ArrSet h_e factorAllArrs (facSetHeap vs_e hp' ps' sc') ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (facUnbumpFreshLoopExpr hp initCv h_e.score h_e.cur_vars cont) m_e := by
  dsimp only [facUnbumpFreshLoopExpr, cLet, cLd, cSt]
  have hcv_mv := hb_e.cur_vars_le
  have hcv32 : h_e.cur_vars.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hcv_mv (factorHdrBounds_max_vars_lt32 hb_e)
  have hhp_l : vs_e.heap.length = h_e.max_vars.toNat := hlen_e .heap (by decide)
  have hps_l : vs_e.pos.length = h_e.max_vars.toNat := hlen_e .pos (by decide)
  have hsc_l : vs_e.score.length = h_e.max_vars.toNat := hlen_e .score (by decide)
  have hm_h := arrSet_carve_sep facHeapArrs_sub factorAllArrs_nodup facHeapArrs_nodup hm_e
  generalize hRh : ArrSet h_e (factorAllArrs.filter fun x =>
    decide ¬x ∈ facHeapArrs) vs_e ⋆ R = Rh
  rw [hRh, ft_arrSet_heap] at hm_h
  have hm_h' := ft_heap_carve_mem hm_h
  clear hm_h hm_e
  apply wp_while_state1 (fun x : BitVec 64 => x) (fun fi => fi.toNat)
    (fun fi mx => fi.toNat ≤ h_e.cur_vars.toNat ∧
      ∃ hp_c ps_c sc_c, hp_c.length = h_e.max_vars.toNat ∧ ps_c.length = h_e.max_vars.toNat ∧
        sc_c.length = h_e.max_vars.toNat ∧ (Heap.HeapMem hp h_e hp_c ps_c sc_c ⋆ Rh) mx)
  · intro Js hJs
    exact head_wp_jump rfl rfl (hJs h_e.cur_vars m_e
      ⟨Nat.le_refl _, vs_e.heap, vs_e.pos, vs_e.score, hhp_l, hps_l, hsc_l, hm_h'⟩)
  · rintro Js fi mx ⟨hfi_le, hp_c, ps_c, sc_c, hhp_c, hps_c, hsc_c, hmx⟩ hrec
    rw [Blocks.get_here]; dsimp only
    refine ft_jnz_ugt rfl rfl (fun hfi_gt => ?_) (fun _ => ?_)
    · have hfi_pos : 0 < fi.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hfi_gt
      have hfi1 : (fi - 1#64).toNat = fi.toNat - 1 := ft_sub1_64 hfi_pos
      have hfi_dec : (fi - 1#64).toNat < fi.toNat := hfi1 ▸ Nat.sub_lt hfi_pos (by decide)
      have hfi1_le : (fi - 1#64).toNat ≤ h_e.cur_vars.toNat :=
        hfi1 ▸ Nat.le_trans (Nat.sub_le _ _) hfi_le
      have hfi1_lt : (fi - 1#64).toNat < sc_c.length :=
        hsc_c.symm ▸ Nat.lt_of_lt_of_le hfi_dec (Nat.le_trans hfi_le hcv_mv)
      refine head_wp_sub rfl rfl ?_
      apply wp_join0 (fun m1 => ∃ hp1 ps1 sc1,
        hp1.length = h_e.max_vars.toNat ∧ ps1.length = h_e.max_vars.toNat ∧
        sc1.length = h_e.max_vars.toNat ∧ (Heap.HeapMem hp h_e hp1 ps1 sc1 ⋆ Rh) m1)
      · rintro Jif m1 ⟨hp1, ps1, sc1, lhp1, lps1, lsc1, hm1⟩
        rw [Blocks.get_here]
        exact head_wp_jump rfl rfl
          (hrec (fi - 1#64) m1 hfi_dec ⟨hfi1_le, hp1, ps1, sc1, lhp1, lps1, lsc1, hm1⟩)
      · intro Jif hJif; dsimp only
        refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
          wp_load_array64 (ft_addr8 rfl) hfi1_lt (ft_heap_score_in hmx) <|
          ft_jnz_ne rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl
            (hJif mx ⟨hp_c, ps_c, sc_c, hhp_c, hps_c, hsc_c, hmx⟩))
        refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
          wp_store_array64 (ft_addr8 rfl) hfi1_lt (ft_heap_score_in hmx) fun m1 hm1 =>
          head_wp_trunc rfl (by decide) <| head_wp_call rfl ?_
        have lsc1 : (sc_c.set (fi - 1#64).toNat 0#64).length = h_e.max_vars.toNat :=
          List.length_set.trans hsc_c
        refine hBubbleDown (hp, (fi - 1#64).setWidth 32, ()) m1 _ _
          ⟨h_e, hp_c, ps_c, sc_c.set (fi - 1#64).toNat 0#64, Rh,
            ⟨hcv32, hhp_c.symm ▸ hcv_mv, hps_c.symm ▸ hcv_mv, lsc1.symm ▸ hcv_mv⟩,
            ft_heap_score_out hm1, fun hp1 ps1 m2 lhp1 lps1 hm2 =>
              head_wp_jump rfl rfl (hJif m2
                ⟨hp1, ps1, sc_c.set (fi - 1#64).toNat 0#64,
                  lhp1.trans hhp_c, lps1.trans hps_c, lsc1, hm2⟩)⟩
    · clear hrec
      let vs_u := facSetHeap vs_e hp_c ps_c sc_c
      have hm_u1 : (Eq (h_e.At hp) ⋆ ArrSet h_e facHeapArrs vs_u ⋆ Rh) mx := by
        rw [ft_arrSet_heap]; exact ft_heap_uncarve_mem hmx
      rw [← hRh] at hm_u1
      exact hcont hp_c ps_c sc_c mx hhp_c hps_c hsc_c
        (arrSet_uncarve_sep facHeapArrs_sub factorAllArrs_nodup facHeapArrs_nodup
          (FullHdr.CfgEq.refl h_e) (fun a ha hna => facSetHeap_out a ha hna) hm_u1)

@[expose] public noncomputable def facStampAndFlushExpr (hp : BitVec 64) (hsz : BitVec 32) :
    Expr Val Cont [i64] :=
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 776, PUnit.unit) fun p =>
  cLd i64 (Arg.var p.fst) fun cv3 =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 376, PUnit.unit) fun p =>
  cLd i64 (Arg.var p.fst) fun qn =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 384, PUnit.unit) fun p =>
  cLd i64 (Arg.var p.fst) fun qs =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 608, PUnit.unit) fun p =>
  cLd i64 (Arg.var p.fst) fun qf =>
  Expr.group (sig := [[i64, i64]]) (fun Js1 => Blocks.cons
    (fun (p : Tup Val [i64, i64]) =>
    Expr.group (sig := [[]]) (fun Js2 => Blocks.cons (fun _ =>
      cLet (OpCode.add i64) (Arg.var hp, Arg.imm 640, PUnit.unit) fun p3 =>
      cSt i64 (Arg.var p.snd.fst) (Arg.var p3.fst)
      (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 616, PUnit.unit) fun p4 =>
       cLd i64 (Arg.var p4.fst) fun ql =>
       cLet (OpCode.add i64) (Arg.var hp, Arg.imm 624, PUnit.unit) fun p5 =>
       cSt i64 (Arg.var ql) (Arg.var p5.fst)
       (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 632, PUnit.unit) fun p6 =>
        cSt i64 (Arg.var p.snd.fst) (Arg.var p6.fst)
        (Expr.group (sig := [[]]) (fun Js3 => Blocks.cons (fun _ =>
          Expr.call (as := [i64]) (bs := []) "kissat_factor_flush_large"
            (Arg.var hp, PUnit.unit) fun _ => Expr.ret (Arg.imm (t := i64) 1, PUnit.unit))
          Blocks.nil) fun Js3 =>
         cLet (OpCode.cmp CmpOp.eq i32) (Arg.var hsz, Arg.imm 0, PUnit.unit) fun pz =>
         Expr.jnz (Arg.var pz.fst)
           (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 760, PUnit.unit) fun po =>
            cLd i64 (Arg.var po.fst) fun oom =>
            cLet (OpCode.cmp CmpOp.eq i64) (Arg.var oom, Arg.imm 0, PUnit.unit) fun po0 =>
            Expr.jnz (Arg.var po0.fst)
              (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 1024, PUnit.unit) fun pi =>
               cLd i64 (Arg.var pi.fst) fun inc =>
               cLet (OpCode.cmp CmpOp.eq i64) (Arg.var inc, Arg.imm 0, PUnit.unit)
                 fun pi0 =>
               Expr.jnz (Arg.var pi0.fst)
                 (Expr.call (as := [i64, i64]) (bs := [i64]) "kissat_ext_get64"
                   (Arg.var hp, Arg.imm 24, PUnit.unit) fun v66 =>
                  Expr.call (as := [i64, i64, i64]) (bs := []) "kissat_ext_set64"
                   (Arg.var hp, Arg.imm 26, Arg.var v66.fst, PUnit.unit) fun _ =>
                  Expr.jump Js3.fst PUnit.unit)
                 (Expr.jump Js3.fst PUnit.unit))
              (Expr.jump Js3.fst PUnit.unit))
           (Expr.jump Js3.fst PUnit.unit)))))
      Blocks.nil) fun Js2 =>
    cLet (OpCode.cmp CmpOp.ult i64) (Arg.var p.fst, Arg.var cv3, PUnit.unit) fun p2 =>
    Expr.jnz (Arg.var p2.fst)
      (cLet (OpCode.cmp CmpOp.ult i64) (Arg.var p.snd.fst, Arg.var cv3, PUnit.unit)
        fun p3 =>
       Expr.jnz (Arg.var p3.fst)
         (cLet (OpCode.add i64) (Arg.var p.snd.fst, Arg.imm 1, PUnit.unit) fun p4 =>
          cLet (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, PUnit.unit) fun p5 =>
          cLet (OpCode.add i64) (Arg.var qs, Arg.var p5.fst, PUnit.unit) fun p6 =>
          cLet (OpCode.trunc 64 32) (Arg.var p4.fst, PUnit.unit) fun p7 =>
          cSt i32 (Arg.var p7.fst) (Arg.var p6.fst)
          (cLet (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, PUnit.unit) fun p8 =>
           cLet (OpCode.add i64) (Arg.var qn, Arg.var p8.fst, PUnit.unit) fun p9 =>
           cLd i32 (Arg.var p9.fst) fun nx =>
           cLet (OpCode.zext 32 64) (Arg.var nx, PUnit.unit) fun p10 =>
           Expr.jump Js1.fst (Arg.var p10.fst, Arg.var p4.fst, PUnit.unit)))
         (Expr.jump Js2.fst PUnit.unit))
      (Expr.jump Js2.fst PUnit.unit))
    Blocks.nil) fun Js1 =>
  Expr.jump Js1.fst (Arg.var qf, Arg.imm (t := i64) 0, PUnit.unit)

@[expose] public noncomputable def facEndExitExpr (hp initCv tmPtr trPtr : BitVec 64)
    (hsz : BitVec 32) :
    Expr Val Cont [i64] :=
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 776, PUnit.unit) fun p =>
  cLd i64 (Arg.var p.fst) fun cv1 =>
  cLet (OpCode.sext 32 64) (Arg.imm (t := i32) 1, PUnit.unit) fun sh =>
  cLet (OpCode.shl i64) (Arg.var cv1, Arg.var sh.fst, PUnit.unit) fun nl =>
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun (p1 : Tup Val [i64]) =>
    cLet (OpCode.cmp CmpOp.ult i64) (Arg.var p1.fst, Arg.var nl.fst, PUnit.unit) fun pc =>
    Expr.jnz (Arg.var pc.fst)
      (cLet (OpCode.mul i64) (Arg.var p1.fst, Arg.imm 4, PUnit.unit) fun m1 =>
       cLet (OpCode.add i64) (Arg.var tmPtr, Arg.var m1.fst, PUnit.unit) fun a1 =>
       cSt i32 (Arg.imm (t := i32) 0) (Arg.var a1.fst)
       (cLet (OpCode.mul i64) (Arg.var p1.fst, Arg.imm 4, PUnit.unit) fun m2 =>
        cLet (OpCode.add i64) (Arg.var trPtr, Arg.var m2.fst, PUnit.unit) fun a2 =>
        cSt i32 (Arg.imm (t := i32) 0) (Arg.var a2.fst)
        (cLet (OpCode.add i64) (Arg.var p1.fst, Arg.imm 1, PUnit.unit) fun p2 =>
         Expr.jump Js.fst (Arg.var p2.fst, PUnit.unit))))
      (facUnbumpFreshExpr hp initCv (facStampAndFlushExpr hp hsz)))
    Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm (t := i64) 0, PUnit.unit)

private theorem fac_end_ext_save_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hExtGet : Γ.Has "kissat_ext_get64" Limits.extGet64Spec)
    (hExtSet : Γ.Has "kissat_ext_set64" Limits.extSet64Spec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h hf : FullHdr} {vs vs_f : ArrVals} {R : Mem 64 → Prop}
    {hp : BitVec 64} {hsz : BitVec 32} {m'f : Mem 64} {Js3 : Cont []}
    (hlenf : ArrLensOk hf factorAllArrs vs_f) (hwf : FactorWitnessInv F0 F_cur hf vs_f)
    (hnod_e : ArenaVarsNodup hf.arena_len.toNat vs_f.arena)
    (hmrkf : MrkZero hf vs_f) (hlmf : LmZero hf vs_f)
    (h_refs : ∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
      r ∈ arenaClauseRefs vs_f.arena hf.arena_len.toNat)
    (hgu23_ez : vs_f.glue_used[23]? = vs.glue_used[23]?)
    (hm_all : (Eq (hf.At hp) ⋆ ArrSet hf factorAllArrs vs_f ⋆ R) m'f)
    (hJs3 : ∀ st m', ArrLensOk hf factorAllArrs st ∧ FactorWitnessInv F0 F_cur hf st ∧
      ArenaVarsNodup hf.arena_len.toNat st.arena ∧ MrkZero hf st ∧ LmZero hf st ∧
      (∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
        r ∈ arenaClauseRefs st.arena hf.arena_len.toNat) ∧
      st.glue_used[23]? = vs.glue_used[23]? ∧
      (Eq (hf.At hp) ⋆ ArrSet hf factorAllArrs st ⋆ R) m' → Js3 () m') :
    wp Γ Q X
      (cLet (OpCode.cmp CmpOp.eq i32) (Arg.var hsz, Arg.imm 0, PUnit.unit) fun pz =>
       Expr.jnz (Arg.var pz.fst)
         (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 760, PUnit.unit) fun po =>
          cLd i64 (Arg.var po.fst) fun oom =>
          cLet (OpCode.cmp CmpOp.eq i64) (Arg.var oom, Arg.imm 0, PUnit.unit) fun po0 =>
          Expr.jnz (Arg.var po0.fst)
            (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 1024, PUnit.unit) fun pi =>
             cLd i64 (Arg.var pi.fst) fun inc =>
             cLet (OpCode.cmp CmpOp.eq i64) (Arg.var inc, Arg.imm 0, PUnit.unit) fun pi0 =>
             Expr.jnz (Arg.var pi0.fst)
               (Expr.call (as := [i64, i64]) (bs := [i64]) "kissat_ext_get64"
                 (Arg.var hp, Arg.imm 24, PUnit.unit) fun v66 =>
                Expr.call (as := [i64, i64, i64]) (bs := []) "kissat_ext_set64"
                 (Arg.var hp, Arg.imm 26, Arg.var v66.fst, PUnit.unit) fun _ =>
                Expr.jump Js3 PUnit.unit)
               (Expr.jump Js3 PUnit.unit))
            (Expr.jump Js3 PUnit.unit))
         (Expr.jump Js3 PUnit.unit)) m'f := by
  dsimp only [cLet, cLd]
  have hpkg : ArrLensOk hf factorAllArrs vs_f ∧ FactorWitnessInv F0 F_cur hf vs_f ∧
      ArenaVarsNodup hf.arena_len.toNat vs_f.arena ∧ MrkZero hf vs_f ∧ LmZero hf vs_f ∧
      (∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
        r ∈ arenaClauseRefs vs_f.arena hf.arena_len.toNat) ∧
      vs_f.glue_used[23]? = vs.glue_used[23]? ∧
      (Eq (hf.At hp) ⋆ ArrSet hf factorAllArrs vs_f ⋆ R) m'f :=
    ⟨hlenf, hwf, hnod_e, hmrkf, hlmf, h_refs, hgu23_ez, hm_all⟩
  have hgu_len : vs_f.glue_used.length = 64 := hlenf .glue_used (by decide)
  have hm_gu := arrSet_carve_sep (sub := [.glue_used]) (parent := factorAllArrs)
    (by decide) factorAllArrs_nodup (by decide) hm_all
  generalize hRgu : ArrSet hf (factorAllArrs.filter fun x =>
    decide ¬x ∈ ([.glue_used] : List ArrayFieldTag)) vs_f ⋆ R = Rgu
  rw [hRgu, ft_arrSet_gu] at hm_gu
  clear hm_all
  refine ft_jnz_eq rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJs3 vs_f m'f hpkg))
  refine ft_ld_hdr (by decide) hf.slice_oom (ft_assoc hm_gu) <|
    ft_jnz_eq rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJs3 vs_f m'f hpkg))
  refine ft_ld_hdr (by decide) hf.slice_inconsistent (ft_assoc hm_gu) <|
    ft_jnz_eq rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJs3 vs_f m'f hpkg))
  refine head_wp_call rfl <| hExtGet (hp, 24#64, ()) m'f _ _
    ⟨hf, vs_f.glue_used, Rgu, hgu_len, hm_gu, ?_⟩
  refine head_wp_call rfl <| hExtSet (hp, 26#64, _, ()) m'f _ _
    ⟨hf, vs_f.glue_used, Rgu, hgu_len, hm_gu, fun m_set hm_set => ?_⟩
  let gu' := if (26#64 : BitVec 64).toNat < 63 then
    Limits.extSet64List vs_f.glue_used 26
      (if (24#64 : BitVec 64).toNat < 63 then Limits.extGet64Val vs_f.glue_used 24 else 0#64)
    else vs_f.glue_used
  let vs_s := vs_f.set .glue_used gu'
  have hgu_len' : gu'.length = vs_f.glue_used.length := by
    dsimp only [gu']; rw [ite_eq_left (by decide)]
    simp only [Limits.extSet64List, List.length_set]
  have hgu23_s : vs_s.glue_used[23]? = vs.glue_used[23]? := by
    have h1 : gu'[23]? = vs_f.glue_used[23]? := by
      dsimp only [gu']; rw [ite_eq_left (by decide)]; simp only [Limits.extSet64List]
      rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
    exact h1.trans hgu23_ez
  have hm_s1 : (Eq (hf.At hp) ⋆ ArrSet hf [.glue_used] vs_s ⋆ Rgu) m_set := by
    rw [ft_arrSet_gu]; exact hm_set
  rw [← hRgu] at hm_s1
  have hm_set' : (Eq (hf.At hp) ⋆ ArrSet hf factorAllArrs vs_s ⋆ R) m_set :=
    arrSet_uncarve_sep (sub := [.glue_used]) (parent := factorAllArrs)
      (by decide) factorAllArrs_nodup (by decide) (FullHdr.CfgEq.refl hf)
      (fun a _ hna => ArrVals.get_set_ne vs_f (fun heq => hna (by subst heq; decide)) _) hm_s1
  exact head_wp_jump rfl rfl <| hJs3 vs_s m_set
    ⟨arrLensOk_set hlenf .glue_used gu' (hgu_len'.trans hgu_len),
      fac_witnessInv_arrs hwf rfl rfl rfl rfl rfl rfl rfl rfl, hnod_e,
      mrkZero_of_eq hmrkf rfl (fun _ _ => rfl), lmZero_of_eq hlmf rfl (fun _ _ => rfl),
      h_refs, hgu23_s, hm_set'⟩

private theorem fac_stamp_and_flush_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hExtGet : Γ.Has "kissat_ext_get64" Limits.extGet64Spec)
    (hExtSet : Γ.Has "kissat_ext_set64" Limits.extSet64Spec)
    (hFlush : Γ.Has "kissat_factor_flush_large" factorFlushLargeSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h_e : FullHdr} {vs vs_ez : ArrVals} {R : Mem 64 → Prop}
    {hp : BitVec 64} {hsz : BitVec 32} {mz : Mem 64}
    (hb_e : FactorHdrBounds h_e) (hlen_ez : ArrLensOk h_e factorAllArrs vs_ez)
    (hw_ez : FactorWitnessInv F0 F_cur h_e vs_ez)
    (hnod_e : ArenaVarsNodup h_e.arena_len.toNat vs_ez.arena)
    (hmrk_ez : MrkZero h_e vs_ez) (hlm_ez : LmZero h_e vs_ez) (hdm_e : h_e.dense_mode ≠ 0#64)
    (h_cv_le : h.cur_vars.toNat ≤ h_e.cur_vars.toNat)
    (h_al_le : h.arena_len.toNat ≤ h_e.arena_len.toNat)
    (h_refs : ∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
      r ∈ arenaClauseRefs vs_ez.arena h_e.arena_len.toNat)
    (h_te_le : h.trail_end.toNat ≤ h_e.trail_end.toNat)
    (hgu23_ez : vs_ez.glue_used[23]? = vs.glue_used[23]?)
    (hlw0_e : h_e.cur_level = 0#64)
    (h_is_all : h_e = factorAllHdr h h_e.cur_vars h_e.arena_len h_e.arena_garbage h_e.wlen
      h_e.wusable h_e.trail_end h_e.unassigned h_e.unflushed h_e.num_irred h_e.num_binary
      h_e.heap_len h_e.q_first h_e.q_last h_e.inconsistent h_e.oom h_e.bva_cnt h_e.q_cur_stamp
      h_e.q_search_idx h_e.q_search_stamp h_e.ant_sz h_e.res_sz)
    (hm_ez_un : (Eq (h_e.At hp) ⋆ ArrSet h_e factorAllArrs vs_ez ⋆ R) mz)
    (hQ : ∀ (res cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
        qcs' qsi' qss' asz' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := factorAllHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' qcs' qsi' qss' asz' rsz'
      FactorHdrBounds h' → ArrLensOk h' factorAllArrs vs' →
        (∃ F_cur', Level0WitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → LmZero h' vs' →
        h'.dense_mode ≠ 0#64 → h.cur_vars.toNat ≤ h'.cur_vars.toNat →
        h.arena_len.toNat ≤ h'.arena_len.toNat →
        (∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
          r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        vs'.glue_used[23]? = vs.glue_used[23]? → res = 1#64 →
        (Eq (h'.At hp) ⋆ ArrSet h' factorAllArrs vs' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (facStampAndFlushExpr hp hsz) mz := by
  dsimp only [facStampAndFlushExpr, cLet, cLd, cSt]
  have hcv_mv := hb_e.cur_vars_le
  have hm_st := arrSet_carve_sep facStampArrs_sub factorAllArrs_nodup facStampArrs_nodup hm_ez_un
  generalize hRst : ArrSet h_e (factorAllArrs.filter fun x =>
    decide ¬x ∈ facStampArrs) vs_ez ⋆ R = Rst
  rw [hRst, ft_arrSet_stamp] at hm_st
  have hm_st' := ft_carve2 hm_st
  clear hm_st hm_ez_un
  have hqn_l : vs_ez.q_next.length = h_e.max_vars.toNat := hlen_ez .q_next (by decide)
  have hqs_l : vs_ez.q_stamp.length = h_e.max_vars.toNat := hlen_ez .q_stamp (by decide)
  refine ft_ld_hdr (by decide) h_e.slice_cur_vars hm_st' <|
    ft_ld_hdr (by decide) h_e.slice_q_next hm_st' <|
    ft_ld_hdr (by decide) h_e.slice_q_stamp hm_st' <|
    ft_ld_hdr (by decide) h_e.slice_q_first hm_st' ?_
  apply wp_while_state (α := BitVec 64 × BitVec 64) (fun st => (st.1, st.2, ()))
    (fun st => h_e.cur_vars.toNat - st.2.toNat)
    (fun st mx => st.2.toNat ≤ h_e.cur_vars.toNat ∧ ∃ qs, qs.length = h_e.max_vars.toNat ∧
      (Eq (h_e.At hp) ⋆ (array (t := i32) h_e.q_next vs_ez.q_next ⋆
        (array (t := i32) h_e.q_stamp qs ⋆ Rst))) mx)
  · intro Js hJs
    exact head_wp_jump rfl rfl
      (hJs (h_e.q_first, 0#64) mz ⟨Nat.zero_le _, vs_ez.q_stamp, hqs_l, hm_st'⟩)
  · rintro Js ⟨p, s⟩ ms ⟨hs_le, qs_c, hqs_c, hms⟩ hrecs
    rw [Blocks.get_here]; dsimp only
    apply wp_join_state0 (α := List (BitVec 32))
      (fun qs' mx => qs'.length = h_e.max_vars.toNat ∧
        (Eq (h_e.At hp) ⋆ (array (t := i32) h_e.q_next vs_ez.q_next ⋆
          (array (t := i32) h_e.q_stamp qs' ⋆ Rst))) mx)
    · rintro Jexit qs_e m_ex ⟨hqse, hm_ex⟩
      rw [Blocks.get_here]
      let h1 := h_e.set_q_cur_stamp s
      let h2 := h1.set_q_search_idx h_e.q_last
      let hf := h2.set_q_search_stamp s
      refine ft_st_hdr (by decide) h_e.slice_q_cur_stamp (h_e.set_q_cur_stamp_toBytes s)
        hm_ex fun m1 hm1 => ft_ld_hdr (by decide) h1.slice_q_last hm1 <|
        ft_st_hdr (by decide) h1.slice_q_search_idx (h1.set_q_search_idx_toBytes h_e.q_last)
          hm1 fun m2 hm2 => ft_st_hdr (by decide) h2.slice_q_search_stamp
          (h2.set_q_search_stamp_toBytes s) hm2 fun m'f hm'f => ?_
      have hcfg_f : h_e.CfgEq hf := rfl
      let vs_f := vs_ez.set .q_stamp qs_e
      have hbf : FactorHdrBounds hf :=
        { toDenseHdrBounds :=
            { max_vars_lt := hb_e.max_vars_lt, arena_cap_lt := hb_e.arena_cap_lt
              wcap_lt := hb_e.wcap_lt, cur_vars_le := hb_e.cur_vars_le
              arena_len_le := hb_e.arena_len_le, wlen_le := hb_e.wlen_le
              trail_end_le := hb_e.trail_end_le, propagated_le := hb_e.propagated_le }
          scratch_cap_lt := hb_e.scratch_cap_lt }
      have hlenf : ArrLensOk hf factorAllArrs vs_f := facSetQStamp_arrLensOk hcfg_f hlen_ez hqse
      have hwf : FactorWitnessInv F0 F_cur hf vs_f :=
        fac_witnessInv_arrs (fac_witnessInv_hdr hw_ez hlw0_e rfl rfl rfl rfl rfl)
          rfl rfl rfl rfl rfl rfl rfl rfl
      have hmrkf : MrkZero hf vs_f := mrkZero_of_eq hmrk_ez rfl (fun _ _ => rfl)
      have hlmf : LmZero hf vs_f := lmZero_of_eq hlm_ez rfl (fun _ _ => rfl)
      have hhf_all : hf = factorAllHdr h h_e.cur_vars h_e.arena_len h_e.arena_garbage h_e.wlen
          h_e.wusable h_e.trail_end h_e.unassigned h_e.unflushed h_e.num_irred h_e.num_binary
          h_e.heap_len h_e.q_first h_e.q_last h_e.inconsistent h_e.oom h_e.bva_cnt s h_e.q_last s
          h_e.ant_sz h_e.res_sz := by
        change ((h_e.set_q_cur_stamp s).set_q_search_idx h_e.q_last).set_q_search_stamp s = _
        rw [h_is_all]; cases h; rfl
      have hmf_1 : (Eq (hf.At hp) ⋆ ArrSet hf facStampArrs vs_f ⋆ Rst) m'f := by
        rw [ft_arrSet_stamp]; exact ft_uncarve2 hm'f
      rw [← hRst] at hmf_1
      have hm_all : (Eq (hf.At hp) ⋆ ArrSet hf factorAllArrs vs_f ⋆ R) m'f :=
        arrSet_uncarve_sep facStampArrs_sub factorAllArrs_nodup facStampArrs_nodup hcfg_f
          (fun a ha hna => facSetQStamp_out a ha hna) hmf_1
      apply wp_join_state0 (α := ArrVals) (fun vf mx =>
        ArrLensOk hf factorAllArrs vf ∧ FactorWitnessInv F0 F_cur hf vf ∧
        ArenaVarsNodup hf.arena_len.toNat vf.arena ∧ MrkZero hf vf ∧ LmZero hf vf ∧
        (∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
          r ∈ arenaClauseRefs vf.arena hf.arena_len.toNat) ∧
        vf.glue_used[23]? = vs.glue_used[23]? ∧
        (Eq (hf.At hp) ⋆ ArrSet hf factorAllArrs vf ⋆ R) mx)
      · rintro Js3 vf m_f ⟨hlen_f, hw_f, hnod_f, hmrk_f, hlm_f, hreff, hgu23_f, hm_f⟩
        rw [Blocks.get_here]
        have hfl_arr := factorFlushLargeArr_of_spec factorAllArrs hFlush
        refine head_wp_call rfl <| hfl_arr (hp, ()) m_f _ _
          ⟨hf, F_cur, vf, R, watchPushArrs_sub_all, factorAllArrs_nodup,
            factorHdrBounds_toWatch hbf, hlen_f, factorWatchesInv_toBinFlush hw_f.watches,
            hm_f, ?_⟩
        intro wvec' wstk' ws' wlen' wu' m' h' vs' hb' hlen' hinv' hm'
        have hflush_eq : h' = factorAllHdr h hf.cur_vars hf.arena_len hf.arena_garbage wlen' wu'
            hf.trail_end hf.unassigned hf.unflushed hf.num_irred hf.num_binary hf.heap_len
            hf.q_first hf.q_last hf.inconsistent hf.oom hf.bva_cnt hf.q_cur_stamp hf.q_search_idx
            hf.q_search_stamp hf.ant_sz hf.res_sz := by
          change factorFlushHdr hf wlen' wu' = _; rw [hhf_all]; rfl
        have hb'' : FactorHdrBounds h' := factorHdrBounds_ofWatch hbf hb'
        have hlw' : Level0WitnessInv F0 F_cur h' vs' :=
          fac_witnessInv_of_flush_exit hw_f hlw0_e rfl rfl rfl rfl hdm_e
            rfl rfl rfl rfl rfl rfl (hinv' h'.arena_len.toNat vs'.arena).1
        exact head_wp_ret rfl <| hQ 1#64 hf.cur_vars hf.arena_len hf.arena_garbage wlen' wu'
          hf.trail_end hf.unassigned hf.unflushed hf.num_irred hf.num_binary hf.heap_len
          hf.q_first hf.q_last hf.inconsistent hf.oom hf.bva_cnt hf.q_cur_stamp hf.q_search_idx
          hf.q_search_stamp hf.ant_sz hf.res_sz vs' m'
          (hflush_eq ▸ hb'') (hflush_eq ▸ hlen') ⟨F_cur, hflush_eq ▸ hlw'⟩
          (hflush_eq ▸ hnod_f) (hflush_eq ▸ mrkZero_of_eq hmrk_f rfl (fun _ _ => rfl))
          (hflush_eq ▸ lmZero_of_eq hlm_f rfl (fun _ _ => rfl)) (hflush_eq ▸ hdm_e)
          h_cv_le h_al_le (hflush_eq ▸ hreff) h_te_le hgu23_f rfl (hflush_eq ▸ hm')
      · intro Js3 hJs3; dsimp only
        exact fac_end_ext_save_wp hExtGet hExtSet hlenf hwf hnod_e hmrkf
          hlmf h_refs hgu23_ez hm_all hJs3
    · intro Jexit hJexit; dsimp only
      refine ft_jnz_ult rfl rfl (fun hp_lt => ?_)
        (fun _ => head_wp_jump rfl rfl (hJexit qs_c ms ⟨hqs_c, hms⟩))
      refine ft_jnz_ult rfl rfl (fun hs_lt => ?_)
        (fun _ => head_wp_jump rfl rfl (hJexit qs_c ms ⟨hqs_c, hms⟩))
      have hp_qs : p.toNat < qs_c.length := hqs_c.symm ▸ Nat.lt_of_lt_of_le hp_lt hcv_mv
      have hp_qn : p.toNat < vs_ez.q_next.length := hqn_l.symm ▸ Nat.lt_of_lt_of_le hp_lt hcv_mv
      have hs1 : (s + 1#64).toNat = s.toNat + 1 := ft_add1_64 hs_lt h_e.cur_vars.isLt
      refine head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        head_wp_trunc rfl (by decide) <|
        wp_store_array (t := i32) (by decide) (ft_addr4 rfl) hp_qs (ft_rot3 hms) fun m's hm_s =>
        head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        wp_load_array (t := i32) (by decide) (ft_addr4 rfl) hp_qn (ft_rot2 (ft_unrot3 hm_s)) <|
        head_wp_zext rfl (by decide) <| head_wp_jump rfl rfl ?_
      exact hrecs ((vs_ez.q_next[p.toNat]'hp_qn).setWidth 64, s + 1#64) m's
        (hs1.symm ▸ ft_sub_step hs_lt)
        ⟨hs1.symm ▸ Nat.succ_le_of_lt hs_lt, qs_c.set p.toNat ((s + 1#64).setWidth 32),
          List.length_set.trans hqs_c, ft_unrot3 hm_s⟩

public theorem fac_end_exit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hExtGet : Γ.Has "kissat_ext_get64" Limits.extGet64Spec)
    (hExtSet : Γ.Has "kissat_ext_set64" Limits.extSet64Spec)
    (hFlush : Γ.Has "kissat_factor_flush_large" factorFlushLargeSpec)
    (hBubbleDown : Γ.Has "kissat_bubble_down" Heap.bubbleDownSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h_e : FullHdr} {vs vs_e : ArrVals} {R : Mem 64 → Prop}
    {hp initCv tmPtr trPtr : BitVec 64} {hsz : BitVec 32} {m_e : Mem 64}
    (htm_p : tmPtr = h_e.tarjan_mark) (htr_p : trPtr = h_e.tarjan_reach)
    (hb_e : FactorHdrBounds h_e) (hlen_e : ArrLensOk h_e factorAllArrs vs_e)
    (hw_e : FactorWitnessInv F0 F_cur h_e vs_e)
    (hnod_e : ArenaVarsNodup h_e.arena_len.toNat vs_e.arena)
    (hmrk_e : MrkZero h_e vs_e) (hlm_e : LmZero h_e vs_e) (hdm_e : h_e.dense_mode ≠ 0#64)
    (h_cv_le : h.cur_vars.toNat ≤ h_e.cur_vars.toNat)
    (h_al_le : h.arena_len.toNat ≤ h_e.arena_len.toNat)
    (h_refs : ∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
      r ∈ arenaClauseRefs vs_e.arena h_e.arena_len.toNat)
    (h_te_le : h.trail_end.toNat ≤ h_e.trail_end.toNat)
    (h_gu23 : vs_e.glue_used[23]? = vs.glue_used[23]?)
    (hlw0_e : h_e.cur_level = 0#64)
    (h_is_all : h_e = factorAllHdr h h_e.cur_vars h_e.arena_len h_e.arena_garbage h_e.wlen
      h_e.wusable h_e.trail_end h_e.unassigned h_e.unflushed h_e.num_irred h_e.num_binary
      h_e.heap_len h_e.q_first h_e.q_last h_e.inconsistent h_e.oom h_e.bva_cnt h_e.q_cur_stamp
      h_e.q_search_idx h_e.q_search_stamp h_e.ant_sz h_e.res_sz)
    (hm_e : (Eq (h_e.At hp) ⋆ ArrSet h_e factorAllArrs vs_e ⋆ R) m_e)
    (hQ : ∀ (res cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
        qcs' qsi' qss' asz' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := factorAllHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' qcs' qsi' qss' asz' rsz'
      FactorHdrBounds h' → ArrLensOk h' factorAllArrs vs' →
        (∃ F_cur', Level0WitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → LmZero h' vs' →
        h'.dense_mode ≠ 0#64 → h.cur_vars.toNat ≤ h'.cur_vars.toNat →
        h.arena_len.toNat ≤ h'.arena_len.toNat →
        (∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
          r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        vs'.glue_used[23]? = vs.glue_used[23]? → res = 1#64 →
        (Eq (h'.At hp) ⋆ ArrSet h' factorAllArrs vs' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (facEndExitExpr hp initCv tmPtr trPtr hsz) m_e := by
  rw [htm_p, htr_p]
  dsimp only [facEndExitExpr, facUnbumpFreshExpr, cLet, cLd, cSt]
  have hcv_mv := hb_e.cur_vars_le
  have hcv_lt31 : h_e.cur_vars.toNat < 2 ^ 31 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hcv_mv (ft_lt30 hb_e.max_vars_lt)) (by decide)
  have hnl : (h_e.cur_vars <<< (1 : Nat)).toNat = 2 * h_e.cur_vars.toNat :=
    fac_bv64_shl1_toNat hcv_lt31
  have hm_ez := arrSet_carve_sep facEndZeroArrs_sub factorAllArrs_nodup facEndZeroArrs_nodup hm_e
  generalize hRez : ArrSet h_e (factorAllArrs.filter fun x =>
    decide ¬x ∈ facEndZeroArrs) vs_e ⋆ R = Rez
  rw [hRez, ft_arrSet_endZero] at hm_ez
  have hm_ez' := ft_carve2 hm_ez
  clear hm_ez hm_e
  have htm_l : vs_e.tarjan_mark.length = 2 * h_e.max_vars.toNat := hlen_e .tarjan_mark (by decide)
  have htr_l : vs_e.tarjan_reach.length = 2 * h_e.max_vars.toNat := hlen_e .tarjan_reach (by decide)
  refine ft_ld_hdr (by decide) h_e.slice_cur_vars hm_ez' <|
    head_wp_sext_lit (by decide) rfl <| head_wp_shl_imm rfl rfl ?_
  apply wp_while_state1 (fun x : BitVec 64 => x) (fun zi => 2 * h_e.cur_vars.toNat - zi.toNat)
    (fun zi mx => zi.toNat ≤ 2 * h_e.cur_vars.toNat ∧
      ∃ tm tr, tm.length = 2 * h_e.max_vars.toNat ∧ tr.length = 2 * h_e.max_vars.toNat ∧
        (Eq (h_e.At hp) ⋆ (array (t := i32) h_e.tarjan_mark tm ⋆
          (array (t := i32) h_e.tarjan_reach tr ⋆ Rez))) mx)
  · intro Jz hJz
    exact head_wp_jump rfl rfl
      (hJz 0#64 m_e ⟨Nat.zero_le _, vs_e.tarjan_mark, vs_e.tarjan_reach, htm_l, htr_l, hm_ez'⟩)
  · rintro Jz zi mz ⟨hzi_le, tm_z, tr_z, htmz, htrz, hmz⟩ hrecz
    rw [Blocks.get_here]; dsimp only
    refine ft_jnz_ult rfl rfl (fun hzi_lt' => ?_) (fun _ => ?_)
    · have hzi_lt : zi.toNat < 2 * h_e.cur_vars.toNat := hnl ▸ hzi_lt'
      have hzi_2mv : zi.toNat < 2 * h_e.max_vars.toNat :=
        Nat.lt_of_lt_of_le hzi_lt (Nat.mul_le_mul_left 2 hcv_mv)
      have hzi1 : (zi + 1#64).toNat = zi.toNat + 1 :=
        ft_add1_64 hzi_lt (ft_2lt64 (Nat.lt_of_le_of_lt hcv_mv hb_e.max_vars_lt))
      refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        wp_store_array (t := i32) (by decide) (ft_addr4 rfl) (htmz.symm ▸ hzi_2mv) (ft_rot2 hmz)
          fun m1 hm1 => head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        wp_store_array (t := i32) (by decide) (ft_addr4 rfl) (htrz.symm ▸ hzi_2mv)
          (ft_rot3 (ft_rot2 hm1)) fun m2 hm2 => head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
      exact hrecz (zi + 1#64) m2 (hzi1.symm ▸ ft_sub_step hzi_lt)
        ⟨hzi1.symm ▸ Nat.succ_le_of_lt hzi_lt, tm_z.set zi.toNat 0#32, tr_z.set zi.toNat 0#32,
          List.length_set.trans htmz, List.length_set.trans htrz, ft_unrot3 hm2⟩
    · clear hrecz
      refine ft_ld_hdr (by decide) h_e.slice_score hmz <|
        ft_ld_hdr (by decide) h_e.slice_cur_vars hmz ?_
      let vs_ez0 := facSetTmTr vs_e tm_z tr_z
      have hm_ez0 : (Eq (h_e.At hp) ⋆ ArrSet h_e factorAllArrs vs_ez0 ⋆ R) mz :=
        arrSet_uncarve_sep (vs := vs_e) (vs' := vs_ez0)
          facEndZeroArrs_sub factorAllArrs_nodup facEndZeroArrs_nodup
          (FullHdr.CfgEq.refl h_e) (fun a ha hna => facSetTmTr_out a ha hna)
          (by rw [ft_arrSet_endZero, hRez]; exact ft_uncarve2 hmz)
      clear hmz hm_ez' hRez Rez
      have hlen_ez0 : ArrLensOk h_e factorAllArrs vs_ez0 :=
        facSetTmTr_arrLensOk hlen_e htmz htrz
      refine fac_unbump_fresh_wp hBubbleDown hb_e hlen_ez0 hm_ez0 ?_
      intro hp_u ps_u sc_u mz lhp_u lps_u lsc_u hm_ez_un
      let vs_ez := facSetHeap vs_ez0 hp_u ps_u sc_u
      have hw_ez0 : FactorWitnessInv F0 F_cur h_e vs_ez0 :=
        fac_witnessInv_arrs hw_e rfl rfl rfl rfl rfl rfl rfl rfl
      have hmrk_ez0 : MrkZero h_e vs_ez0 := mrkZero_of_eq hmrk_e rfl (fun _ _ => rfl)
      have hlm_ez0 : LmZero h_e vs_ez0 := lmZero_of_eq hlm_e rfl (fun _ _ => rfl)
      exact fac_stamp_and_flush_wp hExtGet hExtSet hFlush hb_e
        (facSetHeap_arrLensOk hlen_ez0 lhp_u lps_u lsc_u)
        (fac_witnessInv_arrs hw_ez0 rfl rfl rfl rfl rfl rfl rfl rfl) hnod_e
        (mrkZero_of_eq hmrk_ez0 rfl (fun _ _ => rfl))
        (lmZero_of_eq hlm_ez0 rfl (fun _ _ => rfl)) hdm_e h_cv_le h_al_le h_refs h_te_le
        h_gu23 hlw0_e h_is_all hm_ez_un hQ

@[expose] public noncomputable def facTouchPushExpr {rs : List Ty} (cap lmPtr ws2Ptr : BitVec 64)
    (candLit : BitVec 32) (nt : BitVec 64) (J : Cont [i64]) : Expr Val Cont rs :=
  cLet (OpCode.zext 32 64) (Arg.var candLit, PUnit.unit) fun p67 =>
  cLet (OpCode.cmp CmpOp.ult i64) (Arg.var p67.fst, Arg.var cap, PUnit.unit) fun p68 =>
  Expr.jnz (Arg.var p68.fst)
    (cLet (OpCode.zext 32 64) (Arg.var candLit, PUnit.unit) fun p69 =>
     cLet (OpCode.add i64) (Arg.var lmPtr, Arg.var p69.fst, PUnit.unit) fun p70 =>
     cLd (Ty.bits 8) (Arg.var p70.fst) fun ld =>
     cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, PUnit.unit) fun p71 =>
     cLet (OpCode.zext 8 32) (Arg.var ld, PUnit.unit) fun p72 =>
     cLet (OpCode.zext 8 32) (Arg.var p71.fst, PUnit.unit) fun p73 =>
     cLet (OpCode.cmp CmpOp.eq i32) (Arg.var p72.fst, Arg.var p73.fst, PUnit.unit) fun p74 =>
     Expr.jnz (Arg.var p74.fst)
       (cLet (OpCode.cmp CmpOp.ult i64) (Arg.var nt, Arg.var cap, PUnit.unit) fun p75 =>
        Expr.jnz (Arg.var p75.fst)
          (cLet (OpCode.zext 32 64) (Arg.var candLit, PUnit.unit) fun p76 =>
           cLet (OpCode.add i64) (Arg.var lmPtr, Arg.var p76.fst, PUnit.unit) fun p77 =>
           cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 1, PUnit.unit) fun p78 =>
           cSt (Ty.bits 8) (Arg.var p78.fst) (Arg.var p77.fst)
           (cLet (OpCode.mul i64) (Arg.var nt, Arg.imm 4, PUnit.unit) fun p79 =>
            cLet (OpCode.add i64) (Arg.var ws2Ptr, Arg.var p79.fst, PUnit.unit) fun p80 =>
            cSt i32 (Arg.var candLit) (Arg.var p80.fst)
            (cLet (OpCode.add i64) (Arg.var nt, Arg.imm 1, PUnit.unit) fun p =>
             Expr.jump J (Arg.var p.fst, PUnit.unit))))
          (Expr.jump J (Arg.var nt, PUnit.unit)))
       (Expr.jump J (Arg.var nt, PUnit.unit)))
    (Expr.jump J (Arg.var nt, PUnit.unit))

private theorem fac_touch_push_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {cap lmPtr ws2Ptr : BitVec 64} {candLit : BitVec 32} {nt : BitVec 64}
    {J : Cont [i64]} {m : Mem 64} {mv : Nat} {tmk : List (BitVec 8)}
    {tlits : List (BitVec 32)} {R : Mem 64 → Prop}
    (hmv : mv < 2 * dimacsBound) (hcap_le : cap.toNat ≤ 2 * mv)
    (htmk_l : tmk.length = 2 * mv) (htlits_l : tlits.length = 2 * mv)
    (hnt_le : nt.toNat ≤ cap.toNat)
    (htinv : FactorTouchInv cap.toNat mv nt.toNat tmk tlits)
    (hm : (array (t := Ty.bits 8) lmPtr tmk ⋆ array (t := i32) ws2Ptr tlits ⋆ R) m)
    (hJ : ∀ (nt' : BitVec 64) (tmk' : List (BitVec 8)) (tlits' : List (BitVec 32)) (m' : Mem 64),
      nt'.toNat ≤ cap.toNat → tmk'.length = 2 * mv → tlits'.length = 2 * mv →
      FactorTouchInv cap.toNat mv nt'.toNat tmk' tlits' →
      (array (t := Ty.bits 8) lmPtr tmk' ⋆ array (t := i32) ws2Ptr tlits' ⋆ R) m' →
      J (nt', PUnit.unit) m') :
    wp Γ Q X (facTouchPushExpr cap lmPtr ws2Ptr candLit nt J) m := by
  dsimp only [facTouchPushExpr, cLet, cLd, cSt]
  have hm' := ft_assoc hm
  refine head_wp_zext rfl (by decide) <| ft_jnz_ult rfl rfl (fun hc_lt' => ?_)
    (fun _ => head_wp_jump rfl rfl (hJ nt tmk tlits m hnt_le htmk_l htlits_l htinv hm))
  have hcand_lt : candLit.toNat < cap.toNat := ft_z64 candLit ▸ hc_lt'
  have hcand_tmk : candLit.toNat < tmk.length :=
    htmk_l.symm ▸ Nat.lt_of_lt_of_le hcand_lt hcap_le
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide) (ft_addr1 (ft_z64 candLit)) hcand_tmk hm' <|
    head_wp_trunc_lit (by decide) rfl <| head_wp_zext rfl (by decide) <|
    head_wp_zext_lit (by decide) rfl <| ft_jnz_eq rfl rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl (hJ nt tmk tlits m hnt_le htmk_l htlits_l htinv hm))
  refine ft_jnz_ult rfl rfl (fun hnt_lt => ?_)
    (fun _ => head_wp_jump rfl rfl (hJ nt tmk tlits m hnt_le htmk_l htlits_l htinv hm))
  have hnt_tl : nt.toNat < tlits.length := htlits_l.symm ▸ Nat.lt_of_lt_of_le hnt_lt hcap_le
  have hnt1 : (nt + 1#64).toNat = nt.toNat + 1 :=
    ft_add1_64 hnt_lt (Nat.lt_of_le_of_lt hcap_le (ft_2lt64 hmv))
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_trunc_lit (by decide) rfl <|
    wp_store_array (t := i8) (by decide) (ft_addr1 (ft_z64 candLit)) hcand_tmk hm' fun m1 hm1 =>
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (ft_addr4 rfl) hnt_tl (ft_rot2 hm1) fun m2 hm2 =>
    head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
  exact hJ (nt + 1#64) (tmk.set candLit.toNat 1#8) (tlits.set nt.toNat candLit) m2
    (hnt1.symm ▸ Nat.succ_le_of_lt hnt_lt) (List.length_set.trans htmk_l)
    (List.length_set.trans htlits_l) (hnt1.symm ▸ factorTouchInv_push htinv hcap_le hcand_lt hnt_lt)
    (ft_unassoc (ft_rot2 hm2))

@[expose] public noncomputable def facClearUpdExpr {rs : List Ty}
    (hp tmPtr trPtr rpPtr cap lmPtr ws2Ptr : BitVec 64)
    (hsz : BitVec 32) (nt : BitVec 64) (J : Cont [i32]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64]]) (fun Js2 => Blocks.cons (fun (p50 : Tup Val [i64]) =>
    cLet (OpCode.cmp CmpOp.ult i64) (Arg.var p50.fst, Arg.var nt, PUnit.unit) fun p51 =>
    Expr.jnz (Arg.var p51.fst)
      (cLet (OpCode.mul i64) (Arg.var p50.fst, Arg.imm 4, PUnit.unit) fun p =>
       cLet (OpCode.add i64) (Arg.var ws2Ptr, Arg.var p.fst, PUnit.unit) fun p =>
       cLd i32 (Arg.var p.fst) fun ld =>
       cLet (OpCode.zext 32 64) (Arg.var ld, PUnit.unit) fun p =>
       cLet (OpCode.add i64) (Arg.var lmPtr, Arg.var p.fst, PUnit.unit) fun p =>
       cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, PUnit.unit) fun p52 =>
       cSt (Ty.bits 8) (Arg.var p52.fst) (Arg.var p.fst)
       (cLet (OpCode.add i64) (Arg.var p50.fst, Arg.imm 1, PUnit.unit) fun p =>
        Expr.jump Js2.fst (Arg.var p.fst, PUnit.unit)))
      (Expr.group (sig := [[i32, i64]]) (fun Js3 => Blocks.cons (fun (p : Tup Val [i32, i64]) =>
         cLet (OpCode.cmp CmpOp.ult i64) (Arg.var p.snd.fst, Arg.var nt, PUnit.unit) fun p52 =>
         Expr.jnz (Arg.var p52.fst)
           (cLet (OpCode.zext 32 64) (Arg.var p.fst, PUnit.unit) fun p53 =>
            cLet (OpCode.sext 32 64) (Arg.imm (t := i32) 32, PUnit.unit) fun p54 =>
            cLet (OpCode.shl i64) (Arg.var p53.fst, Arg.var p54.fst, PUnit.unit) fun p55 =>
            cLet (OpCode.mul i64) (Arg.var p.snd.fst, Arg.imm 4, PUnit.unit) fun p56 =>
            cLet (OpCode.add i64) (Arg.var ws2Ptr, Arg.var p56.fst, PUnit.unit) fun p57 =>
            cLd i32 (Arg.var p57.fst) fun ld =>
            cLet (OpCode.zext 32 64) (Arg.var ld, PUnit.unit) fun p58 =>
            cLet (OpCode.or i64) (Arg.var p55.fst, Arg.var p58.fst, PUnit.unit) fun p59 =>
            Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i32])
              "kissat_factor_update_literal"
              (Arg.var hp, Arg.var tmPtr, Arg.var trPtr, Arg.var rpPtr,
               Arg.var cap, Arg.var p59.fst, PUnit.unit) fun p60 =>
            cLet (OpCode.add i64) (Arg.var p.snd.fst, Arg.imm 1, PUnit.unit) fun p =>
            Expr.jump Js3.fst (Arg.var p60.fst, Arg.var p.fst, PUnit.unit))
           (Expr.jump J (Arg.var p.fst, PUnit.unit)))
         Blocks.nil) fun Js => Expr.jump Js.fst (Arg.var hsz, Arg.imm (t := i64) 0, PUnit.unit)))
    Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm (t := i64) 0, PUnit.unit)

private theorem fac_clear_upd_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec)
    {hp tmPtr trPtr rpPtr cap lmPtr ws2Ptr : BitVec 64} {hsz : BitVec 32} {nt : BitVec 64}
    {J : Cont [i32]} {m : Mem 64} {h_t : FullHdr} {vs_t : ArrVals} {R : Mem 64 → Prop}
    {tmk : List (BitVec 8)} {tlits : List (BitVec 32)}
    (htm_p : tmPtr = h_t.tarjan_mark) (htr_p : trPtr = h_t.tarjan_reach)
    (hrp_p : rpPtr = h_t.repr) (hcap_p : cap = h_t.cur_vars <<< 1#64)
    (hlm_p : lmPtr = h_t.lit_mark) (hws2_p : ws2Ptr = h_t.work_stk2)
    (hb_t : FactorHdrBounds h_t) (hlen_t : ArrLensOk h_t factorAllArrs vs_t)
    (hhsz_le : hsz.toNat ≤ 2 * h_t.cur_vars.toNat)
    (htm_lt : ∀ i < hsz.toNat, (vs_t.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_t.cur_vars.toNat)
    (htmk_l : tmk.length = 2 * h_t.max_vars.toNat)
    (htlits_l : tlits.length = 2 * h_t.max_vars.toNat)
    (hnt_le : nt.toNat ≤ 2 * h_t.cur_vars.toNat)
    (htinv : FactorTouchInv (2 * h_t.cur_vars.toNat) h_t.max_vars.toNat nt.toNat tmk tlits)
    (hm : (Eq (h_t.At hp) ⋆ ArrSet h_t factorAllArrs (facSetClear vs_t tmk tlits) ⋆ R) m)
    (hJ : ∀ (hsz' : BitVec 32) (vs' : ArrVals) (m' : Mem 64),
      hsz'.toNat ≤ 2 * h_t.cur_vars.toNat → ArrLensOk h_t factorAllArrs vs' → LmZero h_t vs' →
      (∀ a ∈ factorAllArrs, a ∉ facUpdLoopArrs → a ≠ .lit_mark → vs'.get a = vs_t.get a) →
      vs'.watch_vec = vs_t.watch_vec →
      (∀ i < hsz'.toNat, (vs'.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_t.cur_vars.toNat) →
      (Eq (h_t.At hp) ⋆ ArrSet h_t factorAllArrs vs' ⋆ R) m' → J (hsz', PUnit.unit) m') :
    wp Γ Q X (facClearUpdExpr hp tmPtr trPtr rpPtr cap lmPtr ws2Ptr hsz nt J) m := by
  dsimp only [facClearUpdExpr, cLet, cLd, cSt]
  have hcv_mv := hb_t.cur_vars_le
  have h2cv_2mv : 2 * h_t.cur_vars.toNat ≤ 2 * h_t.max_vars.toNat := Nat.mul_le_mul_left 2 hcv_mv
  have hcap_val : cap.toNat = 2 * h_t.cur_vars.toNat :=
    hcap_p ▸ fac_bv64_shl1_toNat
      (Nat.lt_trans (Nat.lt_of_le_of_lt hcv_mv (ft_lt30 hb_t.max_vars_lt)) (by decide))
  have hm_cl := arrSet_carve_sep facClearArrs_sub factorAllArrs_nodup facClearArrs_nodup hm
  generalize hRcl : ArrSet h_t (factorAllArrs.filter fun x =>
    decide ¬x ∈ facClearArrs) (facSetClear vs_t tmk tlits) ⋆ R = Rcl
  rw [hRcl, ft_arrSet_clear] at hm_cl
  have hm_cl' : (Eq (h_t.At hp) ⋆ (array (t := i8) lmPtr tmk ⋆
      (array (t := i32) ws2Ptr tlits ⋆ Rcl))) m := hlm_p ▸ hws2_p ▸ ft_carve2 hm_cl
  clear hm_cl hm
  apply wp_while_state1 (fun ui : BitVec 64 => ui) (fun ui => nt.toNat - ui.toNat)
    (fun ui mx => ui.toNat ≤ nt.toNat ∧
      ∃ tmk_c, tmk_c.length = 2 * h_t.max_vars.toNat ∧
        FactorTouchClearInv h_t.max_vars.toNat ui.toNat nt.toNat tmk_c tlits ∧
        (Eq (h_t.At hp) ⋆ (array (t := i8) lmPtr tmk_c ⋆
          (array (t := i32) ws2Ptr tlits ⋆ Rcl))) mx)
  · intro Jc hJc
    exact head_wp_jump rfl rfl
      (hJc 0#64 m ⟨Nat.zero_le _, tmk, htmk_l, factorTouchInv_to_clear htinv h2cv_2mv, hm_cl'⟩)
  · rintro Jc ui mc ⟨hui_le, tmk_c, htmk_c, hcinv, hmc⟩ hrecc
    rw [Blocks.get_here]; dsimp only
    refine ft_jnz_ult rfl rfl (fun hui_lt => ?_) (fun hnt_le_ui => ?_)
    · have hui_tl : ui.toNat < tlits.length :=
        htlits_l.symm ▸ Nat.lt_of_lt_of_le hui_lt (Nat.le_trans hnt_le h2cv_2mv)
      have hlit_at : tlits[ui.toNat]'hui_tl = tlits[ui.toNat]?.getD 0#32 :=
        ft_getD_eq 0#32 rfl hui_tl
      have hlit_lt : (tlits[ui.toNat]'hui_tl).toNat < tmk_c.length :=
        htmk_c.symm ▸ hlit_at.symm ▸ Nat.lt_of_lt_of_le (htinv.2.2.2.1 ui.toNat hui_lt) h2cv_2mv
      have hui1 : (ui + 1#64).toNat = ui.toNat + 1 := ft_add1_64 hui_lt nt.isLt
      refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        wp_load_array (t := i32) (by decide) (ft_addr4 rfl) hui_tl (ft_rot3 hmc) <|
        head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_trunc_lit (by decide) rfl <|
        wp_store_array (t := i8) (i := (tlits[ui.toNat]'hui_tl).toNat)
          (by decide) (ft_addr1 (ft_z64 _)) hlit_lt (ft_rot2 hmc)
          fun m1 hm1 => head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
      refine hrecc (ui + 1#64) m1 (hui1.symm ▸ ft_sub_step hui_lt)
        ⟨hui1.symm ▸ Nat.succ_le_of_lt hui_lt, _, List.length_set.trans htmk_c, ?_, ft_rot2 hm1⟩
      dsimp only [Arg.val]; rw [hui1, hlit_at]
      exact factorTouchClearInv_step hcinv hui_lt
    · have hui_eq : ui.toNat = nt.toNat := Nat.le_antisymm hui_le hnt_le_ui
      clear hrecc
      let vs_cl := facSetClear vs_t tmk_c tlits
      have hm_lm : (Eq (h_t.At hp) ⋆ ArrSet h_t factorAllArrs vs_cl ⋆ R) mc :=
        arrSet_uncarve_sep facClearArrs_sub factorAllArrs_nodup facClearArrs_nodup
          (FullHdr.CfgEq.refl h_t)
          (fun a ha hna => by rw [facSetClear_clear_out a ha hna, facSetClear_clear_out a ha hna])
          (vs := facSetClear vs_t tmk tlits) (vs' := vs_cl)
          (by rw [hRcl, ft_arrSet_clear]; exact ft_uncarve2 (hlm_p ▸ hws2_p ▸ hmc))
      have hlen_cl : ArrLensOk h_t factorAllArrs vs_cl :=
        facSetClear_arrLensOk hlen_t htmk_c htlits_l
      have hlm_z : LmZero h_t vs_cl := factorTouchClearInv_done (hui_eq ▸ hcinv) rfl
      clear hmc hRcl Rcl hm_cl' hcinv
      have hm_u := arrSet_carve_sep facUpdLoopArrs_sub factorAllArrs_nodup
        facUpdLoopArrs_nodup hm_lm
      generalize hRu : ArrSet h_t (factorAllArrs.filter fun x =>
        decide ¬x ∈ facUpdLoopArrs) vs_cl ⋆ R = Ru
      rw [hRu, ft_arrSet_updLoop] at hm_u
      have hm_u' : (Eq (h_t.At hp) ⋆ ArrSet h_t factorUpdLitArrs vs_cl ⋆
          (array (t := i32) ws2Ptr tlits ⋆ Ru)) mc := by
        rw [← sep_assoc (Eq (h_t.At hp)), sep_assoc _ _ Ru] at hm_u; exact hws2_p ▸ hm_u
      clear hm_u hm_lm
      have hrp_l : vs_cl.repr.length = 2 * h_t.max_vars.toNat := hlen_cl .repr (by decide)
      have htm_l : vs_cl.tarjan_mark.length = 2 * h_t.max_vars.toNat :=
        hlen_cl .tarjan_mark (by decide)
      have htr_l : vs_cl.tarjan_reach.length = 2 * h_t.max_vars.toNat :=
        hlen_cl .tarjan_reach (by decide)
      apply wp_while_state (α := BitVec 32 × BitVec 64) (fun st => (st.1, st.2, ()))
        (fun st => nt.toNat - st.2.toNat)
        (fun st mx => st.2.toNat ≤ nt.toNat ∧ st.1.toNat ≤ 2 * h_t.cur_vars.toNat ∧
          ∃ rp_u tm_u tr_u, rp_u.length = 2 * h_t.max_vars.toNat ∧
            tm_u.length = 2 * h_t.max_vars.toNat ∧ tr_u.length = 2 * h_t.max_vars.toNat ∧
            (∀ i < st.1.toNat, (tm_u[i]?.getD 0#32).toNat < 2 * h_t.cur_vars.toNat) ∧
            (Eq (h_t.At hp) ⋆ ArrSet h_t factorUpdLitArrs (facSetUpd vs_cl rp_u tm_u tr_u) ⋆
              (array (t := i32) ws2Ptr tlits ⋆ Ru)) mx)
      · intro Ju hJu
        have hsame : facSetUpd vs_cl vs_cl.repr vs_cl.tarjan_mark vs_cl.tarjan_reach = vs_cl := by
          cases vs_cl; rfl
        exact head_wp_jump rfl rfl (hJu (hsz, 0#64) mc
          ⟨Nat.zero_le _, hhsz_le, vs_cl.repr, vs_cl.tarjan_mark, vs_cl.tarjan_reach,
            hrp_l, htm_l, htr_l, htm_lt, hsame.symm ▸ hm_u'⟩)
      · rintro Ju ⟨hu, ui_u⟩ mu ⟨hui_u_le, hhu_le, rp_u, tm_u, tr_u, hrpu, htmu, htru,
          htm_u, hmu⟩ hrecu
        rw [Blocks.get_here]; dsimp only
        refine ft_jnz_ult rfl rfl (fun hui_lt => ?_) (fun _ => ?_)
        · have hui_tl : ui_u.toNat < tlits.length :=
            htlits_l.symm ▸ Nat.lt_of_lt_of_le hui_lt (Nat.le_trans hnt_le h2cv_2mv)
          have hlit_at : tlits[ui_u.toNat]'hui_tl = tlits[ui_u.toNat]?.getD 0#32 :=
            ft_getD_eq 0#32 rfl hui_tl
          have hlit_nat : (tlits[ui_u.toNat]'hui_tl).toNat < 2 * h_t.cur_vars.toNat :=
            hlit_at.symm ▸ htinv.2.2.2.1 ui_u.toNat hui_lt
          let vs_u := facSetUpd vs_cl rp_u tm_u tr_u
          have hlen_u : ArrLensOk h_t factorUpdLitArrs vs_u :=
            fun a ha => facSetUpd_arrLensOk hlen_cl hrpu htmu htru a
              ((by decide : factorUpdLitArrs ⊆ factorAllArrs) ha)
          refine head_wp_zext rfl (by decide) <| head_wp_sext_lit (by decide) rfl <|
            head_wp_shl_imm rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
            head_wp_load rfl (ft_ld32_r rfl hui_tl hmu) <|
            head_wp_zext rfl (by decide) <| head_wp_or rfl rfl <| head_wp_call rfl ?_
          refine hUpd (hp, tmPtr, trPtr, rpPtr, cap, _, ()) mu _ _
            ⟨h_t, vs_u, array (t := i32) ws2Ptr tlits ⋆ Ru, hb_t.max_vars_lt, hcv_mv,
              hlen_u, htm_p, htr_p, hrp_p, hcap_val, ?_, ?_, ?_, hmu, ?_⟩
          · change (BitVec.setWidth 32 ((hu.setWidth 64 <<< 32#64) |||
              (tlits[ui_u.toNat]'hui_tl).setWidth 64)).toNat < 2 * h_t.cur_vars.toNat
            rw [fac_bv64_pack_lo]; exact hlit_nat
          · change (BitVec.setWidth 32 (((hu.setWidth 64 <<< 32#64) |||
              (tlits[ui_u.toNat]'hui_tl).setWidth 64) >>> 32#64)).toNat ≤ 2 * h_t.cur_vars.toNat
            rw [fac_bv64_pack_hi]; exact hhu_le
          · change ∀ i < (BitVec.setWidth 32 (((hu.setWidth 64 <<< 32#64) |||
              (tlits[ui_u.toNat]'hui_tl).setWidth 64) >>> 32#64)).toNat,
              (vs_u.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_t.cur_vars.toNat
            rw [fac_bv64_pack_hi]; exact htm_u
          · intro hsz' rp' tm' tr' m' vs' hlen' hhsz' htm' hm'
            have hui1 : (ui_u + 1#64).toNat = ui_u.toNat + 1 := ft_add1_64 hui_lt nt.isLt
            have hsame' : vs' = facSetUpd vs_cl rp' tm' tr' := by
              dsimp only [vs', vs_u, facSetUpd]; cases vs_cl; rfl
            exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
              hrecu (hsz', ui_u + 1#64) m' (hui1.symm ▸ ft_sub_step hui_lt)
                ⟨hui1.symm ▸ Nat.succ_le_of_lt hui_lt, hhsz', rp', tm', tr',
                  hlen' .repr (by decide), hlen' .tarjan_mark (by decide),
                  hlen' .tarjan_reach (by decide), htm', hsame' ▸ hm'⟩
        · clear hrecu
          let vs_u := facSetUpd vs_cl rp_u tm_u tr_u
          have hm_1 : (Eq (h_t.At hp) ⋆ ArrSet h_t facUpdLoopArrs vs_u ⋆ Ru) mu := by
            rw [ft_arrSet_updLoop]
            have h1 : (Eq (h_t.At hp) ⋆ ArrSet h_t factorUpdLitArrs vs_u ⋆
                (array (t := i32) h_t.work_stk2 tlits ⋆ Ru)) mu := hws2_p ▸ hmu
            rw [← sep_assoc, sep_assoc (Eq (h_t.At hp))] at h1; exact h1
          rw [← hRu] at hm_1
          have hm_fin := arrSet_uncarve_sep facUpdLoopArrs_sub factorAllArrs_nodup
            facUpdLoopArrs_nodup (FullHdr.CfgEq.refl h_t)
            (fun a ha hna => facSetUpd_out a ha hna) (vs := vs_cl) (vs' := vs_u) hm_1
          have hout_u : ∀ a ∈ factorAllArrs, a ∉ facUpdLoopArrs → a ≠ .lit_mark →
              vs_u.get a = vs_t.get a := fun a ha hna hnl => by
            change (facSetUpd vs_cl rp_u tm_u tr_u).get a = vs_t.get a
            rw [facSetUpd_out a ha hna]
            have hna_cl : a ∉ facClearArrs := by
              simp only [facClearArrs, List.mem_cons, List.not_mem_nil, or_false]
              rintro (rfl | rfl)
              · exact hnl rfl
              · exact hna (by decide)
            exact facSetClear_clear_out a ha hna_cl
          exact head_wp_jump rfl rfl <| hJ hu vs_u mu hhu_le
            (facSetUpd_arrLensOk hlen_cl hrpu htmu htru)
            (lmZero_of_eq hlm_z rfl (fun _ _ => rfl)) hout_u rfl htm_u hm_fin

@[expose] public noncomputable def facTouchWordExpr {rs : List Ty}
    (cap lmPtr ws2Ptr arPtr : BitVec 64) (qLit ldw : BitVec 32)
    (nt : BitVec 64) (J : Cont [i64]) : Expr Val Cont rs :=
  cLet (OpCode.and i32) (Arg.var ldw, Arg.imm 2147483648, PUnit.unit) fun p =>
  cLet (OpCode.cmp CmpOp.ne i32) (Arg.var p.fst, Arg.imm 0, PUnit.unit) fun p =>
  Expr.jnz (Arg.var p.fst)
    (cLet (OpCode.and i32) (Arg.var ldw, Arg.imm 2147483647, PUnit.unit) fun p =>
     Expr.group (sig := [[i64]]) (fun Jsi => Blocks.cons (fun (pi : Tup Val [i64]) =>
       Expr.jump J (Arg.var pi.fst, PUnit.unit))
       Blocks.nil) fun Jsi =>
     facTouchPushExpr cap lmPtr ws2Ptr p.fst nt Jsi.fst)
    (cLet (OpCode.zext 32 64) (Arg.var ldw, PUnit.unit) fun p =>
     cLet (OpCode.add i64) (Arg.var p.fst, Arg.imm 2, PUnit.unit) fun p =>
     cLet (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, PUnit.unit) fun p =>
     cLet (OpCode.add i64) (Arg.var arPtr, Arg.var p.fst, PUnit.unit) fun p =>
     cLd i32 (Arg.var p.fst) fun ld16 =>
     Expr.group (sig := [[i64, i32]]) (fun Jsc => Blocks.cons
       (fun (pc : Tup Val [i64, i32]) =>
       cLet (OpCode.cmp CmpOp.ult i32) (Arg.var pc.snd.fst, Arg.var ld16, PUnit.unit) fun p67 =>
       Expr.jnz (Arg.var p67.fst)
         (cLet (OpCode.zext 32 64) (Arg.var ldw, PUnit.unit) fun p68 =>
          cLet (OpCode.add i64) (Arg.var p68.fst, Arg.imm 3, PUnit.unit) fun p69 =>
          cLet (OpCode.zext 32 64) (Arg.var pc.snd.fst, PUnit.unit) fun p70 =>
          cLet (OpCode.add i64) (Arg.var p69.fst, Arg.var p70.fst, PUnit.unit) fun p71 =>
          cLet (OpCode.mul i64) (Arg.var p71.fst, Arg.imm 4, PUnit.unit) fun p72 =>
          cLet (OpCode.add i64) (Arg.var arPtr, Arg.var p72.fst, PUnit.unit) fun p73 =>
          cLd i32 (Arg.var p73.fst) fun ldc =>
          Expr.group (sig := [[i64]]) (fun Jscl => Blocks.cons
            (fun (p74 : Tup Val [i64]) =>
            cLet (OpCode.add i32) (Arg.var pc.snd.fst, Arg.imm 1, PUnit.unit) fun pnext =>
            Expr.jump Jsc.fst (Arg.var p74.fst, Arg.var pnext.fst, PUnit.unit))
            Blocks.nil) fun Jscl =>
          cLet (OpCode.cmp CmpOp.ne i32) (Arg.var ldc, Arg.var qLit, PUnit.unit) fun p74 =>
          Expr.jnz (Arg.var p74.fst)
            (facTouchPushExpr cap lmPtr ws2Ptr ldc pc.fst Jscl.fst)
            (Expr.jump Jscl.fst (Arg.var pc.fst, PUnit.unit)))
         (Expr.jump J (Arg.var pc.fst, PUnit.unit)))
       Blocks.nil) fun Jsc =>
     Expr.jump Jsc.fst (Arg.var nt, Arg.imm (t := i32) 0, PUnit.unit))

private theorem fac_touch_word_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {cap lmPtr ws2Ptr arPtr : BitVec 64} {qLit ldw : BitVec 32} {nt : BitVec 64}
    {J : Cont [i64]} {m : Mem 64} {cur_cv mv al : Nat}
    {tmk : List (BitVec 8)} {tlits ar : List (BitVec 32)} {R : Mem 64 → Prop}
    (hmv : mv < 2 * dimacsBound) (_hcap_v : cap.toNat = 2 * cur_cv)
    (hcap_le : cap.toNat ≤ 2 * mv)
    (htmk_l : tmk.length = 2 * mv) (htlits_l : tlits.length = 2 * mv)
    (hal_lt : al < 2 * dimacsBound) (hal_le : al ≤ ar.length)
    (hnt_le : nt.toNat ≤ cap.toNat)
    (htinv : FactorTouchInv cap.toNat mv nt.toNat tmk tlits)
    (hrow : FactorRowRefOk cur_cv mv al ar ldw)
    (hwf_ref : ldw.toNat ∈ arenaClauseRefs ar al →
      ldw.toNat + 3 + arenaClauseSize ar ldw.toNat ≤ al)
    (hm : (array (t := Ty.bits 8) lmPtr tmk ⋆ array (t := i32) ws2Ptr tlits ⋆
      array (t := i32) arPtr ar ⋆ R) m)
    (hJ : ∀ (nt' : BitVec 64) (tmk' : List (BitVec 8)) (tlits' : List (BitVec 32))
        (m' : Mem 64),
      nt'.toNat ≤ cap.toNat → tmk'.length = 2 * mv → tlits'.length = 2 * mv →
      FactorTouchInv cap.toNat mv nt'.toNat tmk' tlits' →
      (array (t := Ty.bits 8) lmPtr tmk' ⋆ array (t := i32) ws2Ptr tlits' ⋆
        array (t := i32) arPtr ar ⋆ R) m' →
      J (nt', PUnit.unit) m') :
    wp Γ Q X (facTouchWordExpr cap lmPtr ws2Ptr arPtr qLit ldw nt J) m := by
  dsimp only [facTouchWordExpr, cLet, cLd]
  let WState : BitVec 64 → Mem 64 → Prop := fun nt' mx =>
    nt'.toNat ≤ cap.toNat ∧ ∃ tmk' tlits',
      tmk'.length = 2 * mv ∧ tlits'.length = 2 * mv ∧
      FactorTouchInv cap.toNat mv nt'.toNat tmk' tlits' ∧
      (array (t := i8) lmPtr tmk' ⋆ array (t := i32) ws2Ptr tlits' ⋆
        (array (t := i32) arPtr ar ⋆ R)) mx
  have hmW := ft_assoc hm
  refine head_wp_and rfl rfl <| ft_jnz_ne rfl rfl (fun _ => ?_) (fun hw_zero => ?_)
  · refine head_wp_and rfl rfl ?_
    apply wp_join_state1 (fun x : BitVec 64 => x) WState
    · rintro Jsi nti mi ⟨hnti_le, tmk_i, tlits_i, htmk_i, htlits_i, htinv_i, hmi⟩
      rw [Blocks.get_here]
      exact head_wp_jump rfl rfl
        (hJ nti tmk_i tlits_i mi hnti_le htmk_i htlits_i htinv_i (ft_unassoc hmi))
    · intro Jsi hJsi; dsimp only
      exact fac_touch_push_wp hmv hcap_le htmk_l htlits_l hnt_le htinv hmW
        (fun nt' tmk' tlits' m' hnt' htmk' htlits' htinv' hm' =>
          hJsi nt' m' ⟨hnt', tmk', tlits', htmk', htlits', htinv', hm'⟩)
  · have hhref : ldw.toNat ∈ arenaClauseRefs ar al := by
      unfold FactorRowRefOk at hrow
      rw [ite_eq_right (fun h => h hw_zero)] at hrow; exact hrow.1
    have hcs_next := hwf_ref hhref
    let clen := arenaClauseSize ar ldw.toNat
    have hal32 : al < 2 ^ 32 := ft_lt32 hal_lt
    have hal64 : al < 2 ^ 64 := Nat.lt_trans hal32 (by decide)
    have hw2_al : ldw.toNat + 2 < al :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _)
        (Nat.le_add_right _ _)) hcs_next
    have hw2_ar : ldw.toNat + 2 < ar.length := Nat.lt_of_lt_of_le hw2_al hal_le
    have hw2_eq : (ldw.setWidth 64 + 2#64).toNat = ldw.toNat + 2 := by
      rw [ft_add64 (by rw [ft_z64]; exact Nat.lt_trans hw2_al hal64), ft_z64]; rfl
    have hclen_nat : (ar[ldw.toNat + 2]'hw2_ar).toNat = clen := by
      rw [ft_getD_eq 0#32 rfl hw2_ar]; rfl
    have hclen_le : clen ≤ al := Nat.le_trans (Nat.le_add_left _ _) hcs_next
    refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_load rfl (ft_ld32_r hw2_eq hw2_ar hmW) ?_
    apply wp_while_state (α := BitVec 64 × BitVec 32) (fun st => (st.1, st.2, ()))
      (fun st => clen - st.2.toNat) (fun st mx => st.2.toNat ≤ clen ∧ WState st.1 mx)
    · intro Jc hJc
      exact head_wp_jump rfl rfl
        (hJc (nt, 0#32) m ⟨Nat.zero_le _, hnt_le, tmk, tlits, htmk_l, htlits_l, htinv, hmW⟩)
    · rintro Jc ⟨ntc, li⟩ mc ⟨hli_le, hntc_le, tmk_c, tlits_c, htmk_c, htlits_c,
        htinv_c, hmc⟩ hrecc
      rw [Blocks.get_here]; dsimp only
      refine ft_jnz_ult rfl rfl (fun hli_lt' => ?_) (fun _ => head_wp_jump rfl rfl
        (hJ ntc tmk_c tlits_c mc hntc_le htmk_c htlits_c htinv_c (ft_unassoc hmc)))
      have hli_lt : li.toNat < clen := hclen_nat ▸ hli_lt'
      have hli1 : (li + 1#32).toNat = li.toNat + 1 :=
        ft_add1_32 hli_lt (Nat.lt_of_le_of_lt hclen_le hal32)
      have hw3li_al : ldw.toNat + 3 + li.toNat < al :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hli_lt _) hcs_next
      have hw3li_ar : ldw.toNat + 3 + li.toNat < ar.length := Nat.lt_of_lt_of_le hw3li_al hal_le
      have hw3_eq : (ldw.setWidth 64 + 3#64).toNat = ldw.toNat + 3 := by
        rw [ft_add64 (by
          rw [ft_z64]
          exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hcs_next) hal64),
          ft_z64]; rfl
      have hw3li_eq : (ldw.setWidth 64 + 3#64 + li.setWidth 64).toNat =
          ldw.toNat + 3 + li.toNat := by
        rw [ft_add64 (by rw [hw3_eq, ft_z64]; exact Nat.lt_trans hw3li_al hal64), hw3_eq, ft_z64]
      refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        head_wp_load rfl (ft_ld32_r hw3li_eq hw3li_ar hmc) ?_
      apply wp_join_state1 (fun x : BitVec 64 => x) WState
      · rintro Jscl ntcl mcl ⟨hntcl_le, tmk_cl, tlits_cl, htmk_cl, htlits_cl, htinv_cl, hmcl⟩
        rw [Blocks.get_here]
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hrecc (ntcl, li + 1#32) mcl (hli1.symm ▸ ft_sub_step hli_lt)
            ⟨hli1.symm ▸ Nat.succ_le_of_lt hli_lt, hntcl_le, tmk_cl, tlits_cl, htmk_cl,
              htlits_cl, htinv_cl, hmcl⟩
      · intro Jscl hJscl; dsimp only
        refine ft_jnz_ne rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl
          (hJscl ntc mc ⟨hntc_le, tmk_c, tlits_c, htmk_c, htlits_c, htinv_c, hmc⟩))
        exact fac_touch_push_wp hmv hcap_le htmk_c htlits_c hntc_le htinv_c hmc
          (fun nt' tmk' tlits' m' hnt' htmk' htlits' htinv' hm' =>
            hJscl nt' m' ⟨hnt', tmk', tlits', htmk', htlits', htinv', hm'⟩)

@[expose] public noncomputable def facTouchRowExpr {rs : List Ty}
    (sbPtr arPtr cap lmPtr ws2Ptr : BitVec 64) (scBv qIdx : BitVec 32)
    (nt : BitVec 64) (Js1 : Cont [i64, i32]) : Expr Val Cont rs :=
  cLet (OpCode.zext 32 64) (Arg.var qIdx, PUnit.unit) fun p50 =>
  cLet (OpCode.mul i64) (Arg.var p50.fst, Arg.imm 4, PUnit.unit) fun p51 =>
  cLet (OpCode.add i64) (Arg.var sbPtr, Arg.var p51.fst, PUnit.unit) fun p52 =>
  cLd i32 (Arg.var p52.fst) fun ld13 =>
  cLet (OpCode.xor i32) (Arg.var ld13, Arg.imm 1, PUnit.unit) fun p53 =>
  Expr.group (sig := [[i64]]) (fun Jsq => Blocks.cons (fun (p54 : Tup Val [i64]) =>
    Expr.group (sig := [[i64]]) (fun Jsnq => Blocks.cons (fun (p55 : Tup Val [i64]) =>
      cLet (OpCode.add i32) (Arg.var scBv, Arg.var qIdx, PUnit.unit) fun p56 =>
      cLet (OpCode.zext 32 64) (Arg.var p56.fst, PUnit.unit) fun p57 =>
      cLet (OpCode.mul i64) (Arg.var p57.fst, Arg.imm 4, PUnit.unit) fun p58 =>
      cLet (OpCode.add i64) (Arg.var sbPtr, Arg.var p58.fst, PUnit.unit) fun p59 =>
      cLd i32 (Arg.var p59.fst) fun ld14 =>
      cLet (OpCode.mul i32) (Arg.imm 2, Arg.var scBv, PUnit.unit) fun p60 =>
      cLet (OpCode.add i32) (Arg.var p60.fst, Arg.var qIdx, PUnit.unit) fun p61 =>
      cLet (OpCode.zext 32 64) (Arg.var p61.fst, PUnit.unit) fun p62 =>
      cLet (OpCode.mul i64) (Arg.var p62.fst, Arg.imm 4, PUnit.unit) fun p63 =>
      cLet (OpCode.add i64) (Arg.var sbPtr, Arg.var p63.fst, PUnit.unit) fun p64 =>
      cLd i32 (Arg.var p64.fst) fun ld15 =>
      Expr.group (sig := [[i64, i32]]) (fun Jsr => Blocks.cons
        (fun (p65 : Tup Val [i64, i32]) =>
        cLet (OpCode.cmp CmpOp.ult i32) (Arg.var p65.snd.fst, Arg.var ld15, PUnit.unit) fun p66 =>
        Expr.jnz (Arg.var p66.fst)
          (cLet (OpCode.add i32) (Arg.var ld14, Arg.var p65.snd.fst, PUnit.unit) fun p =>
           cLet (OpCode.zext 32 64) (Arg.var p.fst, PUnit.unit) fun p =>
           cLet (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, PUnit.unit) fun p =>
           cLet (OpCode.add i64) (Arg.var sbPtr, Arg.var p.fst, PUnit.unit) fun p =>
           cLd i32 (Arg.var p.fst) fun ldw =>
           Expr.group (sig := [[i64]]) (fun Jsw => Blocks.cons (fun (pw : Tup Val [i64]) =>
             cLet (OpCode.add i32) (Arg.var p65.snd.fst, Arg.imm 1, PUnit.unit) fun p67 =>
             Expr.jump Jsr.fst (Arg.var pw.fst, Arg.var p67.fst, PUnit.unit))
             Blocks.nil) fun Jsw =>
           facTouchWordExpr cap lmPtr ws2Ptr arPtr ld13 ldw p65.fst Jsw.fst)
          (Expr.jump Js1 (Arg.var p65.fst, Arg.var qIdx, PUnit.unit)))
        Blocks.nil) fun Jsr =>
      Expr.jump Jsr.fst (Arg.var p55.fst, Arg.imm (t := i32) 0, PUnit.unit))
      Blocks.nil) fun Jsnq =>
    facTouchPushExpr cap lmPtr ws2Ptr p53.fst p54.fst Jsnq.fst)
    Blocks.nil) fun Jsq =>
  facTouchPushExpr cap lmPtr ws2Ptr ld13 nt Jsq.fst

private theorem fac_touch_row_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {sbPtr arPtr cap lmPtr ws2Ptr : BitVec 64} {scBv qIdx : BitVec 32} {nt : BitVec 64}
    {Js1 : Cont [i64, i32]} {m : Mem 64} {cur_cv mv al scCap : Nat}
    {tmk : List (BitVec 8)} {tlits ar sb : List (BitVec 32)} {R : Mem 64 → Prop}
    (hmv : mv < 2 * dimacsBound) (hcap_v : cap.toNat = 2 * cur_cv)
    (hcap_le : cap.toNat ≤ 2 * mv)
    (htmk_l : tmk.length = 2 * mv) (htlits_l : tlits.length = 2 * mv)
    (hal_lt : al < 2 * dimacsBound) (hal_le : al ≤ ar.length)
    (hsc_lt : scCap < 2 * dimacsBound) (hsb_l : sb.length = scCap)
    (hsc_val : scBv.toNat = factorStepsCap scCap)
    (hq_lt : qIdx.toNat < factorStepsCap scCap)
    (hnt_le : nt.toNat ≤ cap.toNat)
    (htinv : FactorTouchInv cap.toNat mv nt.toNat tmk tlits)
    (hro_qn : (sb[factorStepsCap scCap + qIdx.toNat]?.getD 0#32).toNat +
      (sb[2 * factorStepsCap scCap + qIdx.toNat]?.getD 0#32).toNat ≤ scCap)
    (hrow : ∀ qi < (sb[2 * factorStepsCap scCap + qIdx.toNat]?.getD 0#32).toNat,
      FactorRowRefOk cur_cv mv al ar
        (sb[(sb[factorStepsCap scCap + qIdx.toNat]?.getD 0#32).toNat + qi]?.getD 0#32))
    (hwf_ref : ∀ r ∈ arenaClauseRefs ar al, r + 3 + arenaClauseSize ar r ≤ al)
    (hm : (array (t := Ty.bits 8) lmPtr tmk ⋆ array (t := i32) ws2Ptr tlits ⋆
      array (t := i32) arPtr ar ⋆ array (t := i32) sbPtr sb ⋆ R) m)
    (hJs1 : ∀ (nt' : BitVec 64) (tmk' : List (BitVec 8)) (tlits' : List (BitVec 32))
        (m' : Mem 64),
      nt'.toNat ≤ cap.toNat → tmk'.length = 2 * mv → tlits'.length = 2 * mv →
      FactorTouchInv cap.toNat mv nt'.toNat tmk' tlits' →
      (array (t := Ty.bits 8) lmPtr tmk' ⋆ array (t := i32) ws2Ptr tlits' ⋆
        array (t := i32) arPtr ar ⋆ array (t := i32) sbPtr sb ⋆ R) m' →
      Js1 (nt', qIdx, PUnit.unit) m') :
    wp Γ Q X (facTouchRowExpr sbPtr arPtr cap lmPtr ws2Ptr scBv qIdx nt Js1) m := by
  dsimp only [facTouchRowExpr, cLet, cLd]
  have h3sc := fac_steps_cap_le_div3 scCap
  let sc := factorStepsCap scCap
  have hsc32 : scCap < 2 ^ 32 := ft_lt32 hsc_lt
  have h2sc_3sc : 2 * sc ≤ 3 * sc := Nat.mul_le_mul_right sc (by decide : 2 ≤ 3)
  have hsc_2sc : sc ≤ 2 * sc := Nat.le_mul_of_pos_left sc (by decide : 0 < 2)
  have hq_sb : qIdx.toNat < sb.length :=
    hsb_l.symm ▸ Nat.lt_of_lt_of_le hq_lt (Nat.le_trans (Nat.le_trans hsc_2sc h2sc_3sc) h3sc)
  let RState : BitVec 64 → Mem 64 → Prop := fun nt' mx =>
    nt'.toNat ≤ cap.toNat ∧ ∃ tmk' tlits',
      tmk'.length = 2 * mv ∧ tlits'.length = 2 * mv ∧
      FactorTouchInv cap.toNat mv nt'.toNat tmk' tlits' ∧
      (array (t := i8) lmPtr tmk' ⋆ array (t := i32) ws2Ptr tlits' ⋆
        (array (t := i32) arPtr ar ⋆ (array (t := i32) sbPtr sb ⋆ R))) mx
  have hmR : (array (t := i8) lmPtr tmk ⋆ array (t := i32) ws2Ptr tlits ⋆
      (array (t := i32) arPtr ar ⋆ (array (t := i32) sbPtr sb ⋆ R))) m :=
    ft_assoc (ft_assoc hm)
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (ft_ld32_rr (ft_z64 qIdx) hq_sb hmR) <| head_wp_xor rfl rfl ?_
  apply wp_join_state1 (fun x : BitVec 64 => x) RState
  · rintro Jsq nt2 m2 ⟨hnt2_le, tmk_2, tlits_2, htmk_2, htlits_2, htinv_2, hm2⟩
    rw [Blocks.get_here]; dsimp only
    apply wp_join_state1 (fun x : BitVec 64 => x) RState
    · rintro Jsnq nt3 m3 ⟨hnt3_le, tmk_3, tlits_3, htmk_3, htlits_3, htinv_3, hm3⟩
      rw [Blocks.get_here]; dsimp only
      have hsc_q_lt : sc + qIdx.toNat < scCap :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq_lt sc)
          (Nat.le_trans (Nat.two_mul sc ▸ h2sc_3sc) h3sc)
      have h2sc_q_lt : 2 * sc + qIdx.toNat < scCap := by
        have h1 : 2 * sc + qIdx.toNat < 2 * sc + sc := Nat.add_lt_add_left hq_lt (2 * sc)
        rw [show 2 * sc + sc = 3 * sc from (Nat.succ_mul 2 sc).symm] at h1
        exact Nat.lt_of_lt_of_le h1 h3sc
      have hsc_q : (scBv + qIdx).toNat = sc + qIdx.toNat := by
        rw [ft_add32 (by rw [hsc_val]; exact Nat.lt_trans hsc_q_lt hsc32), hsc_val]
      have h2sc_mul : (2#32 * scBv).toNat = 2 * sc := by
        rw [BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl, hsc_val,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans h2sc_3sc h3sc) hsc32)]
      have h2sc_q : (2#32 * scBv + qIdx).toNat = 2 * sc + qIdx.toNat := by
        rw [ft_add32 (by rw [h2sc_mul]; exact Nat.lt_trans h2sc_q_lt hsc32), h2sc_mul]
      have hro_sb : sc + qIdx.toNat < sb.length := hsb_l.symm ▸ hsc_q_lt
      have hqn_sb : 2 * sc + qIdx.toNat < sb.length := hsb_l.symm ▸ h2sc_q_lt
      let ro := (sb[sc + qIdx.toNat]?.getD 0#32).toNat
      let qn := (sb[2 * sc + qIdx.toNat]?.getD 0#32).toNat
      have hro_eq : sb[sc + qIdx.toNat]'hro_sb = sb[sc + qIdx.toNat]?.getD 0#32 :=
        ft_getD_eq 0#32 rfl hro_sb
      have hqn_eq : sb[2 * sc + qIdx.toNat]'hqn_sb = sb[2 * sc + qIdx.toNat]?.getD 0#32 :=
        ft_getD_eq 0#32 rfl hqn_sb
      refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
        head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        head_wp_load rfl (ft_ld32_rr ((ft_z64 _).trans hsc_q) hro_sb hm3) <|
        head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
        head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        head_wp_load rfl (ft_ld32_rr ((ft_z64 _).trans h2sc_q) hqn_sb hm3) ?_
      apply wp_while_state (α := BitVec 64 × BitVec 32) (fun st => (st.1, st.2, ()))
        (fun st => qn - st.2.toNat) (fun st mx => st.2.toNat ≤ qn ∧ RState st.1 mx)
      · intro Jr hJr
        exact head_wp_jump rfl rfl (hJr (nt3, 0#32) m3
          ⟨Nat.zero_le _, hnt3_le, tmk_3, tlits_3, htmk_3, htlits_3, htinv_3, hm3⟩)
      · rintro Jr ⟨ntr, qi⟩ mr ⟨hqi_le, hntr_le, tmk_r, tlits_r, htmk_r, htlits_r,
          htinv_r, hmr⟩ hrecr
        rw [Blocks.get_here]; dsimp only
        refine ft_jnz_ult rfl rfl (fun hqi_lt' => ?_) (fun _ => head_wp_jump rfl rfl
          (hJs1 ntr tmk_r tlits_r mr hntr_le htmk_r htlits_r htinv_r (ft_unassoc (ft_unassoc hmr))))
        have hqi_lt : qi.toNat < qn := by
          change qi.toNat < (sb[2 * sc + qIdx.toNat]?.getD 0#32).toNat
          rw [← hqn_eq]; exact hqi_lt'
        have hro_qi_sc : ro + qi.toNat < scCap :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hqi_lt ro) hro_qn
        have hro_qi_sb : ro + qi.toNat < sb.length := hsb_l.symm ▸ hro_qi_sc
        have hro_qi : (sb[sc + qIdx.toNat]'hro_sb + qi).toNat = ro + qi.toNat := by
          rw [ft_add32 (by rw [hro_eq]; exact Nat.lt_trans hro_qi_sc hsc32), hro_eq]
        have hqi1 : (qi + 1#32).toNat = qi.toNat + 1 :=
          ft_add1_32 hqi_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left qn ro) hro_qn) hsc32)
        refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
          head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
          head_wp_load rfl (ft_ld32_rr ((ft_z64 _).trans hro_qi) hro_qi_sb hmr) ?_
        apply wp_join_state1 (fun x : BitVec 64 => x) RState
        · rintro Jsw ntw mw ⟨hntw_le, tmk_w, tlits_w, htmk_w, htlits_w, htinv_w, hmw⟩
          rw [Blocks.get_here]
          exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            hrecr (ntw, qi + 1#32) mw (hqi1.symm ▸ ft_sub_step hqi_lt)
              ⟨hqi1.symm ▸ Nat.succ_le_of_lt hqi_lt, hntw_le, tmk_w, tlits_w, htmk_w,
                htlits_w, htinv_w, hmw⟩
        · intro Jsw hJsw; dsimp only
          have hrow_qi : FactorRowRefOk cur_cv mv al ar (sb[ro + qi.toNat]'hro_qi_sb) :=
            (ft_getD_eq 0#32 rfl hro_qi_sb).symm ▸ hrow qi.toNat hqi_lt
          exact fac_touch_word_wp (cur_cv := cur_cv) (mv := mv) (al := al) hmv hcap_v hcap_le
            htmk_r htlits_r hal_lt hal_le hntr_le htinv_r hrow_qi (fun hr => hwf_ref _ hr)
            (ft_unassoc hmr)
            (fun nt' tmk' tlits' m' hnt' htmk' htlits' htinv' hm' =>
              hJsw nt' m' ⟨hnt', tmk', tlits', htmk', htlits', htinv', ft_assoc hm'⟩)
    · intro Jsnq hJsnq; dsimp only
      exact fac_touch_push_wp hmv hcap_le htmk_2 htlits_2 hnt2_le htinv_2 hm2
        (fun nt' tmk' tlits' m' hnt' htmk' htlits' htinv' hm' =>
          hJsnq nt' m' ⟨hnt', tmk', tlits', htmk', htlits', htinv', hm'⟩)
  · intro Jsq hJsq; dsimp only
    exact fac_touch_push_wp hmv hcap_le htmk_l htlits_l hnt_le htinv hmR
      (fun nt' tmk' tlits' m' hnt' htmk' htlits' htinv' hm' =>
        hJsq nt' m' ⟨hnt', tmk', tlits', htmk', htlits', htinv', hm'⟩)

@[expose] public noncomputable def facTouchScanExpr {rs : List Ty}
    (hp tmPtr trPtr rpPtr : BitVec 64) (hsz : BitVec 32)
    (J : Cont [i32]) : Expr Val Cont rs :=
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 920, PUnit.unit) fun p36 =>
  cLd i64 (Arg.var p36.fst) fun ld =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 112, PUnit.unit) fun p37 =>
  cLd i64 (Arg.var p37.fst) fun ld7 =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 928, PUnit.unit) fun p38 =>
  cLd i64 (Arg.var p38.fst) fun ld8 =>
  Expr.call (as := [i64]) (bs := [i32]) "kissat_factor_steps_cap"
    (Arg.var ld8, PUnit.unit) fun p39 =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 1144, PUnit.unit) fun p40 =>
  cLd i64 (Arg.var p40.fst) fun ld9 =>
  cLet (OpCode.trunc 64 32) (Arg.var ld9, PUnit.unit) fun p41 =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 776, PUnit.unit) fun p42 =>
  cLd i64 (Arg.var p42.fst) fun ld10 =>
  cLet (OpCode.sext 32 64) (Arg.imm (t := i32) 1, PUnit.unit) fun p43 =>
  cLet (OpCode.shl i64) (Arg.var ld10, Arg.var p43.fst, PUnit.unit) fun p44 =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 808, PUnit.unit) fun p45 =>
  cLd i64 (Arg.var p45.fst) fun ld11 =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 856, PUnit.unit) fun p46 =>
  cLd i64 (Arg.var p46.fst) fun ld12 =>
  cLet (OpCode.add i32) (Arg.var p41.fst, Arg.imm 1, PUnit.unit) fun p47 =>
  Expr.group (sig := [[i64, i32]]) (fun Js1 => Blocks.cons (fun (p48 : Tup Val [i64, i32]) =>
    cLet (OpCode.cmp CmpOp.ugt i32) (Arg.var p48.snd.fst, Arg.imm 0, PUnit.unit) fun p49 =>
    Expr.jnz (Arg.var p49.fst)
      (cLet (OpCode.sub i32) (Arg.var p48.snd.fst, Arg.imm 1, PUnit.unit) fun p =>
       facTouchRowExpr ld ld7 p44.fst ld11 ld12 p39.fst p.fst p48.fst Js1.fst)
      (facClearUpdExpr hp tmPtr trPtr rpPtr p44.fst ld11 ld12 hsz p48.fst J))
    Blocks.nil) fun Js1 =>
  Expr.jump Js1.fst (Arg.imm (t := i64) 0, Arg.var p47.fst, PUnit.unit)

public theorem fac_touch_scan_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp tmPtr trPtr rpPtr : BitVec 64} {hsz : BitVec 32} {J : Cont [i32]} {m : Mem 64}
    {h_t : FullHdr} {vs_t : ArrVals} {R : Mem 64 → Prop} {bk : Nat}
    (htm_p : tmPtr = h_t.tarjan_mark) (htr_p : trPtr = h_t.tarjan_reach)
    (hrp_p : rpPtr = h_t.repr)
    (hb_t : FactorHdrBounds h_t) (hlen_t : ArrLensOk h_t factorAllArrs vs_t)
    (hw_t : FactorWitnessInv F0 F_cur h_t vs_t) (hlm_t : LmZero h_t vs_t)
    (hhsz_le : hsz.toNat ≤ 2 * h_t.cur_vars.toNat)
    (htm_lt : ∀ i < hsz.toNat, (vs_t.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_t.cur_vars.toNat)
    (hbva : FactorBvaCommittedOk h_t vs_t bk)
    (hm : (Eq (h_t.At hp) ⋆ ArrSet h_t factorAllArrs vs_t ⋆ R) m)
    (hJ : ∀ (hsz' : BitVec 32) (vs' : ArrVals) (m' : Mem 64),
      hsz'.toNat ≤ 2 * h_t.cur_vars.toNat →
      ArrLensOk h_t factorAllArrs vs' → LmZero h_t vs' →
      (∀ a ∈ factorAllArrs, a ∉ facUpdLoopArrs → a ≠ .lit_mark → vs'.get a = vs_t.get a) →
      vs'.watch_vec = vs_t.watch_vec →
      (∀ i < hsz'.toNat, (vs'.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_t.cur_vars.toNat) →
      (Eq (h_t.At hp) ⋆ ArrSet h_t factorAllArrs vs' ⋆ R) m' →
      J (hsz', PUnit.unit) m') :
    wp Γ Q X (facTouchScanExpr hp tmPtr trPtr rpPtr hsz J) m := by
  dsimp only [facTouchScanExpr, cLet, cLd, cSt]
  have hcv_mv := hb_t.cur_vars_le
  have hal_le := hb_t.arena_len_le
  rcases hbva with ⟨hbk_sc, hrsz_eq, hbva_q⟩
  let sc := factorStepsCap h_t.scratch_cap.toNat
  have h3sc : 3 * sc ≤ h_t.scratch_cap.toNat := fac_steps_cap_le_div3 _
  have hsc_le : sc ≤ h_t.scratch_cap.toNat :=
    Nat.le_trans (Nat.le_mul_of_pos_left sc (by decide : 0 < 3)) h3sc
  have hsc32 : h_t.scratch_cap.toNat < 2 ^ 32 := ft_lt32 hb_t.scratch_cap_lt
  have hsc_lt32 : sc < 2 ^ 32 := Nat.lt_of_le_of_lt hsc_le hsc32
  have hbk_lt32 : bk < 2 ^ 32 := Nat.lt_trans hbk_sc hsc_lt32
  have hbk_lt64 : bk < 2 ^ 64 := Nat.lt_trans hbk_lt32 (by decide)
  have har_l : vs_t.arena.length = h_t.arena_cap.toNat := hlen_t .arena (by decide)
  have hsb_l : vs_t.scratch_buf.length = h_t.scratch_cap.toNat := hlen_t .scratch_buf (by decide)
  have hlm_l : vs_t.lit_mark.length = 2 * h_t.max_vars.toNat := hlen_t .lit_mark (by decide)
  have hws2_l : vs_t.work_stk2.length = 2 * h_t.max_vars.toNat := hlen_t .work_stk2 (by decide)
  have hcap_nl : (h_t.cur_vars <<< (1 : Nat)).toNat = 2 * h_t.cur_vars.toNat :=
    fac_bv64_shl1_toNat
      (Nat.lt_trans (Nat.lt_of_le_of_lt hcv_mv (ft_lt30 hb_t.max_vars_lt)) (by decide))
  have hrsz_trunc : (h_t.res_sz.setWidth 32 + 1#32).toNat = bk + 1 := by
    rw [hrsz_eq, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hbk_lt64, Nat.mod_eq_of_lt hbk_lt32,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hbk_sc) hsc_lt32)]
  have hm_hdr := ft_assoc hm
  refine ft_ld_hdr (by decide) h_t.slice_scratch_buf hm_hdr <|
    ft_ld_hdr (by decide) h_t.slice_arena hm_hdr <|
    ft_ld_hdr (by decide) h_t.slice_scratch_cap hm_hdr <|
    head_wp_call rfl <| hCap (h_t.scratch_cap, ()) m _ _ <|
    ft_ld_hdr (by decide) h_t.slice_res_sz hm_hdr <| head_wp_trunc rfl (by decide) <|
    ft_ld_hdr (by decide) h_t.slice_cur_vars hm_hdr <|
    head_wp_sext_lit (by decide) rfl <| head_wp_shl_imm rfl rfl <|
    ft_ld_hdr (by decide) h_t.slice_lit_mark hm_hdr <|
    ft_ld_hdr (by decide) h_t.slice_work_stk2 hm_hdr <| head_wp_add rfl rfl ?_
  have hm_t := arrSet_carve_sep facTouchArrs_sub factorAllArrs_nodup facTouchArrs_nodup hm
  generalize hRt : ArrSet h_t (factorAllArrs.filter fun x =>
    decide ¬x ∈ facTouchArrs) vs_t ⋆ R = Rt
  rw [hRt, ft_arrSet_touch] at hm_t
  have hm_t'' := ft_touch_in hm_t
  clear hm_t hm hm_hdr
  apply wp_while_state (α := BitVec 64 × BitVec 32) (fun st => (st.1, st.2, ()))
    (fun st => st.2.toNat)
    (fun st mx => st.2.toNat ≤ bk + 1 ∧ st.1.toNat ≤ 2 * h_t.cur_vars.toNat ∧
      ∃ tmk' tlits', tmk'.length = 2 * h_t.max_vars.toNat ∧
        tlits'.length = 2 * h_t.max_vars.toNat ∧
        FactorTouchInv (2 * h_t.cur_vars.toNat) h_t.max_vars.toNat st.1.toNat tmk' tlits' ∧
        (array (t := i8) h_t.lit_mark tmk' ⋆ array (t := i32) h_t.work_stk2 tlits' ⋆
          (array (t := i32) h_t.arena vs_t.arena ⋆
            (array (t := i32) h_t.scratch_buf vs_t.scratch_buf ⋆
              (Eq (h_t.At hp) ⋆ Rt)))) mx)
  · intro J1 hJ1
    exact head_wp_jump rfl rfl <| hJ1 (0#64, h_t.res_sz.setWidth 32 + 1#32) m
      ⟨hrsz_trunc.symm ▸ Nat.le_refl _, Nat.zero_le _, vs_t.lit_mark, vs_t.work_stk2,
        hlm_l, hws2_l, factorTouchInv_init hlm_l hws2_l hlm_t, hm_t''⟩
  · rintro J1 ⟨nt, idx⟩ ms ⟨hidx_le, hnt_le, tmk_1, tlits_1, htmk_1, htlits_1, htinv_1, hms⟩ hrec1
    rw [Blocks.get_here]; dsimp only
    refine ft_jnz_ugt rfl rfl (fun hidx_pos => ?_) (fun _ => ?_)
    · have hidx1 : (idx - 1#32).toNat = idx.toNat - 1 := ft_sub1_32 hidx_pos
      have hidx_dec : (idx - 1#32).toNat < idx.toNat := hidx1 ▸ Nat.sub_lt hidx_pos (by decide)
      have hq_le : (idx - 1#32).toNat ≤ bk := hidx1 ▸ Nat.sub_le_of_le_add hidx_le
      obtain ⟨_, hro_qn, hrow⟩ := hbva_q (idx - 1#32).toNat hq_le
      have hsc_bv : (BitVec.ofNat 32 sc).toNat = sc := Nat.mod_eq_of_lt hsc_lt32
      refine head_wp_sub rfl rfl <| fac_touch_row_wp (cur_cv := h_t.cur_vars.toNat)
        (mv := h_t.max_vars.toNat) (al := h_t.arena_len.toNat) (scCap := h_t.scratch_cap.toNat)
        (nt := nt) hb_t.max_vars_lt hcap_nl (hcap_nl.symm ▸ Nat.mul_le_mul_left 2 hcv_mv)
        htmk_1 htlits_1 (Nat.lt_of_le_of_lt hal_le hb_t.arena_cap_lt) (har_l.symm ▸ hal_le)
        hb_t.scratch_cap_lt hsb_l hsc_bv (Nat.lt_of_le_of_lt hq_le hbk_sc) (hcap_nl.symm ▸ hnt_le)
        (hcap_nl.symm ▸ htinv_1) hro_qn hrow
        (fun r hr => Nat.le_trans (hw_t.arena.refs_wf r hr).2.2.1 (hw_t.arena.refs_wf r hr).2.2.2.1)
        (ft_unassoc (ft_unassoc hms)) fun nt' tmk' tlits' m' hnt' htmk' htlits' htinv' hm' =>
          hrec1 (nt', idx - 1#32) m' hidx_dec
            ⟨Nat.le_trans (Nat.le_of_lt hidx_dec) hidx_le, hcap_nl ▸ hnt', tmk', tlits', htmk',
              htlits', hcap_nl ▸ htinv', ft_assoc (ft_assoc hm')⟩
    · clear hrec1
      have hm_cl_in : (Eq (h_t.At hp) ⋆ ArrSet h_t factorAllArrs
          (facSetClear vs_t tmk_1 tlits_1) ⋆ R) ms :=
        arrSet_uncarve_sep facTouchArrs_sub factorAllArrs_nodup facTouchArrs_nodup
          (FullHdr.CfgEq.refl h_t) (fun a ha hna => facSetClear_touch_out a ha hna)
          (by rw [hRt, ft_arrSet_touch]; exact ft_touch_out hms)
      exact fac_clear_upd_wp hUpd htm_p htr_p hrp_p rfl rfl rfl hb_t hlen_t hhsz_le htm_lt
        htmk_1 htlits_1 hnt_le htinv_1 hm_cl_in hJ

end LeanQbe.T.Examples.Kissat.Proofs.Factor
