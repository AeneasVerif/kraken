/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDecompWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Exact `VkBigInt` Add/Sub & Schoolbook Mul WP Proofs (`VKernelCurvedSsiBigIntWp`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`)
Tier-1 full functional WP proofs for the two remaining `VkBigInt` micro-kernel helpers (fns 3–4):
- `brep_vkssi_bi_add_sub_wp` (exact signed `vkAlgNumVal` add/sub with aliasing allowed, monotonic
  arena extension, canonical trimmed `VkSsiNumInArena` output)
- `brep_vkssi_bi_mul_wp` (exact schoolbook base-`2^32` product `vkAlgNumVal = va * vb` with carry
  bound `< 2^32`, monotonic arena extension, canonical trimmed `VkSsiNumInArena` output)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Arithmetic, Opaque-Store, & Arena Commit Helpers -/

private theorem vkSsi_limb_getD_eq_getElem {ls : List Nat} {i : Nat} (hi : i < ls.length) :
    ls.getD i 0 = ls[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem vkSsi_pos_of_ofNat_ne_zero {n : Nat} (hn : n < 2 ^ 64)
    (h : decide (BitVec.ofNat 64 n = (0 : BitVec 64)) = false) : 0 < n := by
  have hne : BitVec.ofNat 64 n ≠ 0#64 := vkSsi_eq_false h
  cases n with
  | zero => exact absurd rfl hne
  | succ _ => exact Nat.succ_pos _

private theorem vkSsi_zero_of_ofNat_eq_zero {n : Nat} (hn : n < 2 ^ 64)
    (h : decide (BitVec.ofNat 64 n = (0 : BitVec 64)) = true) : n = 0 := by
  have heq := congrArg BitVec.toNat (of_decide_eq_true h)
  rw [vkSsi_bv64_ofNat_toNat hn] at heq; exact heq

private theorem vkSsi_xor1_le1 {n : Nat} (hn : n ≤ 1) :
    (BitVec.ofNat 64 n ^^^ 1#64).toNat ≤ 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;> decide

private theorem vkSsi_xor_le1 {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    (BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b).toNat ≤ 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> decide

private theorem vkSsi_bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

private theorem vkSsi_u64_addr_add (limbsPtr : BitVec 64) (a b : BitVec 64)
    (h : a.toNat + b.toNat < 2 ^ 64) :
    limbsPtr + (a + b) * (8 : BitVec 64) =
      limbsPtr + BitVec.ofNat 64 (8 * (a.toNat + b.toNat)) := by
  have h1 : (8 : BitVec 64) = BitVec.ofNat 64 (8 * 1) := by decide
  rw [h1, vkSsi_addr_stride, Nat.one_mul, vkSsi_bv64_add_toNat h]

private theorem vkSsi_bi_mul_carry_lt {wa wb old carry : Nat}
    (hwa : wa < vkAlgLimbBase) (hwb : wb < vkAlgLimbBase)
    (hold : old < vkAlgLimbBase) (hcarry : carry < vkAlgLimbBase) :
    wa * wb < 2 ^ 64 ∧
    old + (wa * wb) % vkAlgLimbBase + carry < 2 ^ 64 ∧
    (wa * wb) / vkAlgLimbBase +
      (old + (wa * wb) % vkAlgLimbBase + carry) / vkAlgLimbBase < vkAlgLimbBase := by
  have hBPos : 0 < vkAlgLimbBase := by unfold vkAlgLimbBase; decide
  have hBB : vkAlgLimbBase * vkAlgLimbBase = 2 ^ 64 := by
    have h1 : vkAlgLimbBase = 2 ^ 32 := by unfold vkAlgLimbBase; rfl
    rw [h1, ← Nat.pow_add]
  have hSubSq : (vkAlgLimbBase - 1) * (vkAlgLimbBase - 1) +
      (vkAlgLimbBase - 1) + (vkAlgLimbBase - 1) + 1 = vkAlgLimbBase * vkAlgLimbBase := by
    have h1 : vkAlgLimbBase = (vkAlgLimbBase - 1) + 1 := by omega
    conv => rhs; rw [h1]
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have hprodLe : wa * wb ≤ (vkAlgLimbBase - 1) * (vkAlgLimbBase - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hModLt : (wa * wb) % vkAlgLimbBase < vkAlgLimbBase := Nat.mod_lt _ hBPos
  have hdivMod : (wa * wb) / vkAlgLimbBase * vkAlgLimbBase + (wa * wb) % vkAlgLimbBase =
      wa * wb := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (wa * wb) vkAlgLimbBase
  have haccDiv : (old + (wa * wb) % vkAlgLimbBase + carry) / vkAlgLimbBase * vkAlgLimbBase ≤
      old + (wa * wb) % vkAlgLimbBase + carry := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  have hSumLt : wa * wb + old + carry < vkAlgLimbBase * vkAlgLimbBase := by omega
  have htot : ((wa * wb) / vkAlgLimbBase +
      (old + (wa * wb) % vkAlgLimbBase + carry) / vkAlgLimbBase) * vkAlgLimbBase <
      vkAlgLimbBase * vkAlgLimbBase := by
    rw [Nat.add_mul]; omega
  exact ⟨by omega, by omega, Nat.lt_of_mul_lt_mul_right htot⟩

private theorem vkSsi_arena_commit_wf {st : VkAlgArenaState} {ls : List Nat} {rlen : Nat}
    (hwf : st.Wf) (hlen : ls.length = st.cap) (hcap : st.len + rlen ≤ st.cap)
    (hpre : ∀ i, i < st.len → ls.getD i 0 = st.limbs.getD i 0)
    (hnew : ∀ k, k < rlen → ls.getD (st.len + k) 0 < vkAlgLimbBase) :
    let st' : VkAlgArenaState := ⟨ls, st.len + rlen, st.cap⟩
    st'.Wf ∧ st.Extends st' := by
  refine ⟨⟨hcap, hwf.2.1, hlen, fun i hi => ?_⟩, ⟨rfl, by dsimp only; omega, hpre⟩⟩
  dsimp only at hi ⊢
  by_cases hlt : i < st.len
  · rw [hpre i hlt]; exact hwf.2.2.2 i hlt
  · have h1 := hnew (i - st.len) (by omega)
    rwa [show st.len + (i - st.len) = i by omega] at h1

private theorem vkSsi_bi_numInArena_committed {st : VkAlgArenaState} {ls : List Nat}
    {rlen neg : Nat} (hlen : ls.length = st.cap) (hcap : st.len + rlen ≤ st.cap) (hneg : neg ≤ 1)
    (hnew : ∀ k, k < rlen → ls.getD (st.len + k) 0 < vkAlgLimbBase)
    (htop : 0 < rlen → 0 < ls.getD (st.len + rlen - 1) 0) :
    let st' : VkAlgArenaState := ⟨ls, st.len + rlen, st.cap⟩
    let res : VkAlgNumModel :=
      ⟨if rlen = 0 then 0 else st.len, rlen, if rlen = 0 then 0 else neg, 0⟩
    VkSsiNumInArena st' res := by
  dsimp only
  by_cases hr0 : rlen = 0
  · subst hr0; simp only [ite_true]; exact vkSsiNumInArena_zero _
  · simp only [hr0, ite_false]
    refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      hneg, fun h => absurd h hr0, hnew, htop⟩

private theorem vkSsi_bi_room_of_ugt_false {st : VkAlgArenaState} {needBv : BitVec 64}
    (hle : st.len ≤ st.cap) (hcap : st.cap ≤ vkAlgMaxCount)
    (h : (BitVec.ofNat 64 st.cap - BitVec.ofNat 64 st.len).ult needBv = false) :
    st.len + needBv.toNat ≤ st.cap := by
  have hStLenEq : (BitVec.ofNat 64 st.len).toNat = st.len :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)
  have hStCapEq : (BitVec.ofNat 64 st.cap).toNat = st.cap :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)
  have hng := vkSsi_ugt_false h
  have hsub : (BitVec.ofNat 64 st.cap - BitVec.ofNat 64 st.len).toNat = st.cap - st.len := by
    rw [vkSsi_bv64_sub_toNat (by rw [hStLenEq, hStCapEq]; omega), hStCapEq, hStLenEq]
  omega

private theorem vkSsi_bi_load_pre {limbsPtr : BitVec 64} {st : VkAlgArenaState} {ls : List Nat}
    {offBv iBv : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hlsLen : ls.length = st.cap) (hstLen : st.len ≤ st.cap) (hstCap : st.cap ≤ vkAlgMaxCount)
    (hidx : offBv.toNat + iBv.toNat < st.len)
    (hpre : ∀ k, k < st.len → ls.getD k 0 = st.limbs.getD k 0)
    (hbnd : st.limbs.getD (offBv.toNat + iBv.toNat) 0 < vkAlgLimbBase)
    (hm : (VkSsiU64ArrayAt limbsPtr ls ⋆ F) m) :
    ∃ v : BitVec 64,
      loadVal m i64 (limbsPtr + (offBv + iBv) * (8 : BitVec 64)) = some v ∧
      v.toNat = st.limbs.getD (offBv.toNat + iBv.toNat) 0 ∧
      v.toNat < vkAlgLimbBase := by
  have hlt : offBv.toNat + iBv.toNat < ls.length := by omega
  have hld := vkSsiU64ArrayAt_load (i := offBv.toNat + iBv.toNat) hlt hm
  have hAddr := vkSsi_u64_addr_add limbsPtr offBv iBv (by unfold vkAlgMaxCount at *; omega)
  rw [← hAddr] at hld
  have hEq := hpre (offBv.toNat + iBv.toNat) hidx
  rw [vkSsi_limb_getD_eq_getElem hlt] at hEq
  refine ⟨BitVec.ofNat 64 (ls[offBv.toNat + iBv.toNat]'hlt), hld, ?_, ?_⟩
  · rw [vkSsi_bv64_ofNat_toNat (by unfold vkAlgLimbBase at hbnd; omega)]; exact hEq
  · rw [vkSsi_bv64_ofNat_toNat (by unfold vkAlgLimbBase at hbnd; omega), hEq]; exact hbnd

private theorem vkSsi_limbs_set_prefix {st : VkAlgArenaState} {ls : List Nat} {idx v : Nat}
    (hlsLen : ls.length = st.cap) (hidx : st.len + idx < st.cap) (hv : v < vkAlgLimbBase)
    (hpre : ∀ k, k < st.len → ls.getD k 0 = st.limbs.getD k 0)
    (hnew : ∀ k, k < idx → ls.getD (st.len + k) 0 < vkAlgLimbBase) :
    (ls.set (st.len + idx) v).length = st.cap ∧
    (∀ k, k < st.len → (ls.set (st.len + idx) v).getD k 0 = st.limbs.getD k 0) ∧
    (∀ k, k < idx + 1 → (ls.set (st.len + idx) v).getD (st.len + k) 0 < vkAlgLimbBase) := by
  refine ⟨by simp [hlsLen], fun k hk => ?_, fun k hk => ?_⟩
  · rw [vkSsi_list_getD_set_ne (by omega) (by omega)]; exact hpre k hk
  · by_cases hki : k = idx
    · subst hki; rw [vkSsi_list_getD_set_self (by omega)]; exact hv
    · rw [vkSsi_list_getD_set_ne (by omega) (by omega)]; exact hnew k (by omega)

private theorem vkSsi_numSlot_open {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiNumSlot p ⋆ F) m) :
    ∃ w0 w1 w2 w3 : BitVec 64,
      (cell64 p w0 ⋆ (cell64 (p + (8 : BitVec 64)) w1 ⋆
        (cell64 (p + (16 : BitVec 64)) w2 ⋆ (cell64 (p + (24 : BitVec 64)) w3 ⋆ F)))) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hlen, ha⟩, hF⟩ := sep_iff.mp hm
  match ws, hlen, ha with
  | [w0, w1, w2, w3], _, ha =>
    rw [vkSsi_array64_four_eq] at ha
    exact ⟨w0, w1, w2, w3, fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : ((_ ⋆ _) ⋆ F) m)⟩

private theorem vkSsi_numAt_close {p : BitVec 64} (n : VkAlgNumModel) {F : Mem 64 → Prop}
    {m : Mem 64} (hn : n.off < 2 ^ 64 ∧ n.len < 2 ^ 64 ∧ n.neg < 2 ^ 64 ∧ n.pad < 2 ^ 64)
    (hm : (cell64 p (BitVec.ofNat 64 n.off) ⋆
      (cell64 (p + (8 : BitVec 64)) (BitVec.ofNat 64 n.len) ⋆
      (cell64 (p + (16 : BitVec 64)) (BitVec.ofNat 64 n.neg) ⋆
        (cell64 (p + (24 : BitVec 64)) (BitVec.ofNat 64 n.pad) ⋆ F)))) m) :
    (VkSsiNumAt p n ⋆ F) m := by
  have h1 : (array64 p (vkSsiNumWords n) ⋆ F) m := by
    unfold vkSsiNumWords; rw [vkSsi_array64_four_eq]; exact fperm% hm
  obtain ⟨m1, m2, hu, hdj, ha, hF⟩ := sep_iff.mp h1
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, ha⟩, hF⟩

private theorem vkSsi_wp_store_num_off {Γ : Env} {Q : Post [i64]} {X : XPost}
    {p w0 w1 w2 w3 v : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont [i64]}
    (hm : (cell64 p w0 ⋆ (cell64 (p + (8 : BitVec 64)) w1 ⋆
      (cell64 (p + (16 : BitVec 64)) w2 ⋆ (cell64 (p + (24 : BitVec 64)) w3 ⋆ F)))) m)
    (hk : ∀ m', (cell64 p v ⋆ (cell64 (p + (8 : BitVec 64)) w1 ⋆
      (cell64 (p + (16 : BitVec 64)) w2 ⋆ (cell64 (p + (24 : BitVec 64)) w3 ⋆ F)))) m' →
      wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var p) k) m := by
  obtain ⟨ok, hm'⟩ := store_cell64 v hm; exact ⟨ok, hk _ hm'⟩

private theorem vkSsi_wp_store_num_len {Γ : Env} {Q : Post [i64]} {X : XPost}
    {p w0 w1 w2 w3 v : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont [i64]}
    (hm : (cell64 p w0 ⋆ (cell64 (p + (8 : BitVec 64)) w1 ⋆
      (cell64 (p + (16 : BitVec 64)) w2 ⋆ (cell64 (p + (24 : BitVec 64)) w3 ⋆ F)))) m)
    (hk : ∀ m', (cell64 p w0 ⋆ (cell64 (p + (8 : BitVec 64)) v ⋆
      (cell64 (p + (16 : BitVec 64)) w2 ⋆ (cell64 (p + (24 : BitVec 64)) w3 ⋆ F)))) m' →
      wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var (p + (8 : BitVec 64))) k) m := by
  obtain ⟨ok, hm'⟩ := store_cell64 v (fperm% hm : (cell64 (p + (8 : BitVec 64)) w1 ⋆ _) m)
  dsimp only [wp, Arg.val]; exact ⟨ok, hk _ (fperm% hm')⟩

private theorem vkSsi_wp_store_num_neg {Γ : Env} {Q : Post [i64]} {X : XPost}
    {p w0 w1 w2 w3 v : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont [i64]}
    (hm : (cell64 p w0 ⋆ (cell64 (p + (8 : BitVec 64)) w1 ⋆
      (cell64 (p + (16 : BitVec 64)) w2 ⋆ (cell64 (p + (24 : BitVec 64)) w3 ⋆ F)))) m)
    (hk : ∀ m', (cell64 p w0 ⋆ (cell64 (p + (8 : BitVec 64)) w1 ⋆
      (cell64 (p + (16 : BitVec 64)) v ⋆ (cell64 (p + (24 : BitVec 64)) w3 ⋆ F)))) m' →
      wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var (p + (16 : BitVec 64))) k) m := by
  obtain ⟨ok, hm'⟩ := store_cell64 v (fperm% hm : (cell64 (p + (16 : BitVec 64)) w2 ⋆ _) m)
  dsimp only [wp, Arg.val]; exact ⟨ok, hk _ (fperm% hm')⟩

private theorem vkSsi_wp_store_num_pad0 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {p w3 : BitVec 64} (n : VkAlgNumModel) {F : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [i64]}
    (hn : n.off < 2 ^ 64 ∧ n.len < 2 ^ 64 ∧ n.neg < 2 ^ 64 ∧ n.pad = 0)
    (hm : (cell64 p (BitVec.ofNat 64 n.off) ⋆
      (cell64 (p + (8 : BitVec 64)) (BitVec.ofNat 64 n.len) ⋆
      (cell64 (p + (16 : BitVec 64)) (BitVec.ofNat 64 n.neg) ⋆
      (cell64 (p + (24 : BitVec 64)) w3 ⋆ F)))) m)
    (hk : ∀ m', (VkSsiNumAt p n ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.imm (0 : BitVec 64))
      (Arg.var (p + (24 : BitVec 64))) k) m := by
  obtain ⟨ok, hm'⟩ := store_cell64 (0 : BitVec 64)
    (fperm% hm : (cell64 (p + (24 : BitVec 64)) w3 ⋆ _) m)
  have hpad : BitVec.ofNat 64 n.pad = (0 : BitVec 64) := by rw [hn.2.2.2]; rfl
  have hm'' : (VkSsiNumAt p n ⋆ F) (storeMem m i64 (p + (24 : BitVec 64)) (0 : BitVec 64)) :=
    vkSsi_numAt_close n ⟨hn.1, hn.2.1, hn.2.2.1, by rw [hn.2.2.2]; decide⟩
      (by rw [hpad]; exact fperm% hm')
  dsimp only [wp, Arg.val]; exact ⟨ok, hk _ hm''⟩

private theorem vkSsi_wp_store_num_all4_ret1 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {p v0 v1 v2 : BitVec 64} (n : VkAlgNumModel) {F : Mem 64 → Prop} {m : Mem 64}
    (hn : n.off < 2 ^ 64 ∧ n.len < 2 ^ 64 ∧ n.neg < 2 ^ 64 ∧ n.pad = 0)
    (hv0 : v0 = BitVec.ofNat 64 n.off) (hv1 : v1 = BitVec.ofNat 64 n.len)
    (hv2 : v2 = BitVec.ofNat 64 n.neg)
    (hm : (VkSsiNumSlot p ⋆ F) m)
    (hk : ∀ m', (VkSsiNumAt p n ⋆ F) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.var v0) (Arg.var p)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var p, Arg.imm 8, ()) } fun p1 =>
          Expr.store (t := i64) (Arg.var v1) (Arg.var p1.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p, Arg.imm 16, ()) } fun p2 =>
              Expr.store (t := i64) (Arg.var v2) (Arg.var p2.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var p, Arg.imm 24, ()) } fun p3 =>
                  Expr.store (t := i64) (Arg.imm 0) (Arg.var p3.fst)
                    (Expr.ret (Arg.imm 1, ())))))) m := by
  subst hv0; subst hv1; subst hv2
  obtain ⟨w0, w1, w2, w3, hOpen⟩ := vkSsi_numSlot_open hm
  apply vkSsi_wp_store_num_off hOpen; intro m1 hm1
  dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_num_len hm1; intro m2 hm2
  dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_num_neg hm2; intro m3 hm3
  dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_num_pad0 n hn hm3; intro m4 hm4
  simp only [wp_ret, vals, Arg.val]; exact hk m4 hm4

private theorem vkSsi_wp_store_num_neg_pad0_ret1 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {p w2 w3 v1 : BitVec 64} (n : VkAlgNumModel) {F : Mem 64 → Prop} {m : Mem 64}
    (hn : n.off < 2 ^ 64 ∧ n.len < 2 ^ 64 ∧ n.neg < 2 ^ 64 ∧ n.pad = 0)
    (hv1 : v1 = BitVec.ofNat 64 n.len)
    (hm : (cell64 p (BitVec.ofNat 64 n.off) ⋆
      (cell64 (p + (8 : BitVec 64)) v1 ⋆
      (cell64 (p + (16 : BitVec 64)) w2 ⋆ (cell64 (p + (24 : BitVec 64)) w3 ⋆ F)))) m)
    (hk : ∀ m', (VkSsiNumAt p n ⋆ F) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p, Arg.imm 16, ()) } fun p2 =>
        Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 n.neg)) (Arg.var p2.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var p, Arg.imm 24, ()) } fun p3 =>
            Expr.store (t := i64) (Arg.imm 0) (Arg.var p3.fst)
              (Expr.ret (Arg.imm 1, ())))) m := by
  rw [hv1] at hm
  dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_num_neg hm; intro m1 hm1
  dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_num_pad0 n hn hm1; intro m2 hm2
  simp only [wp_ret, vals, Arg.val]; exact hk m2 hm2

private theorem vkSsi_wp_store_arena_len {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr rlBv : BitVec 64} {st : VkAlgArenaState} {ls : List Nat}
    {F : Mem 64 → Prop} {ml : Mem 64} {k : Expr Val Cont [i64]}
    (hwf' : (⟨ls, st.len + rlBv.toNat, st.cap⟩ : VkAlgArenaState).Wf)
    (hstCap : st.cap ≤ vkAlgMaxCount) (hroom : st.len + rlBv.toNat ≤ st.cap)
    (hm : (array64 arenaPtr
        [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
      (VkSsiU64ArrayAt limbsPtr ls ⋆ F)) ml)
    (hk : ∀ m1, (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr
        ⟨ls, st.len + rlBv.toNat, st.cap⟩ ⋆ F) m1 → wp Γ Q X k m1) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 st.len + rlBv))
      (Arg.var (arenaPtr + (8 : BitVec 64))) k) ml := by
  obtain ⟨okAl, hmAl⟩ := store_array64 (BitVec.ofNat 64 st.len + rlBv) (i := 1) (by simp)
    (fperm% hm : (array64 arenaPtr _ ⋆ _) ml)
  simp only [List.set_cons_succ, List.set_cons_zero] at okAl hmAl
  have hStLenEq : (BitVec.ofNat 64 st.len).toNat = st.len :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)
  have hLenEq : BitVec.ofNat 64 st.len + rlBv = BitVec.ofNat 64 (st.len + rlBv.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [vkSsi_bv64_add_toNat (by rw [hStLenEq]; unfold vkAlgMaxCount at *; omega),
      hStLenEq, vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)]
  rw [hLenEq] at hmAl
  have hmCl := vkSsiArenaLimbsAt_close hwf' (fperm% hmAl)
  rw [← hLenEq] at hmCl
  exact ⟨okAl, hk _ hmCl⟩

private theorem vkSsi_bi_trim_top_load {limbsPtr : BitVec 64} {st : VkAlgArenaState}
    {ls : List Nat} {rlBv : BitVec 64} {F : Mem 64 → Prop} {ml : Mem 64}
    (hlsLen : ls.length = st.cap) (hstCap : st.cap ≤ vkAlgMaxCount)
    (hroom : st.len + rlBv.toNat ≤ st.cap) (hrlPos : 0 < rlBv.toNat)
    (hm : (VkSsiU64ArrayAt limbsPtr ls ⋆ F) ml) :
    loadVal ml i64 (limbsPtr + (BitVec.ofNat 64 st.len + rlBv - 1#64) * (8 : BitVec 64)) =
      some (BitVec.ofNat 64 (ls[st.len + rlBv.toNat - 1]'(by omega))) := by
  have hStLenEq : (BitVec.ofNat 64 st.len).toNat = st.len :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)
  have hAdd : (BitVec.ofNat 64 st.len + rlBv).toNat = st.len + rlBv.toNat := by
    rw [vkSsi_bv64_add_toNat (by rw [hStLenEq]; unfold vkAlgMaxCount at *; omega), hStLenEq]
  have hSub : (BitVec.ofNat 64 st.len + rlBv - 1#64).toNat = st.len + rlBv.toNat - 1 := by
    rw [vkSsi_bv64_sub1_toNat (by omega), hAdd]
  have hld := vkSsiU64ArrayAt_load (i := st.len + rlBv.toNat - 1) (by omega) hm
  have h1 : (8 : BitVec 64) = BitVec.ofNat 64 (8 * 1) := by decide
  rw [h1, vkSsi_addr_stride, Nat.one_mul, hSub]; exact hld

private theorem vkSsi_bi_trim_elem_pos {ls : List Nat} {idx : Nat} (hi : idx < ls.length)
    (hbnd : ls.getD idx 0 < vkAlgLimbBase)
    (hne : decide (BitVec.ofNat 64 (ls[idx]'hi) = (0 : BitVec 64)) = false) :
    0 < ls.getD idx 0 := by
  rw [vkSsi_limb_getD_eq_getElem hi] at hbnd ⊢
  exact vkSsi_pos_of_ofNat_ne_zero (by unfold vkAlgLimbBase at hbnd; omega) hne

private theorem vkSsi_store_num_zero_cont {outPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    {P : Mem 64 → Prop} (hm : (VkSsiNumSlot outPtr ⋆ F) m)
    (hk : ∀ m', (VkSsiNumAt outPtr ⟨0, 0, 0, 0⟩ ⋆ F) m' → P m') :
    let m1 := storeMem m i64 outPtr 0#64
    let m2 := storeMem m1 i64 (outPtr + (8 : BitVec 64)) 0#64
    let m3 := storeMem m2 i64 (outPtr + (16 : BitVec 64)) 0#64
    let m4 := storeMem m3 i64 (outPtr + (24 : BitVec 64)) 0#64
    storeOk m i64 outPtr ∧ storeOk m1 i64 (outPtr + (8 : BitVec 64)) ∧
    storeOk m2 i64 (outPtr + (16 : BitVec 64)) ∧ storeOk m3 i64 (outPtr + (24 : BitVec 64)) ∧
    P m4 := by
  obtain ⟨ok0, ok1, ok2, ok3, hmOut⟩ := vkSsiNumSlot_store ⟨0, 0, 0, 0⟩ (by decide) hm
  exact ⟨ok0, ok1, ok2, ok3, hk _ hmOut⟩

private theorem vkSsi_bi_cond_bv {rlBv v : BitVec 64} {n : Nat}
    (hv : v = BitVec.ofNat 64 n) :
    (decide (rlBv = (0 : BitVec 64)) = true →
      (0 : BitVec 64) = BitVec.ofNat 64 (if rlBv.toNat = 0 then 0 else n)) ∧
    (decide (rlBv = (0 : BitVec 64)) = false →
      v = BitVec.ofNat 64 (if rlBv.toNat = 0 then 0 else n)) := by
  refine ⟨fun h0 => by simp [of_decide_eq_true h0], fun hNe => ?_⟩
  have hNz : rlBv.toNat ≠ 0 := fun hz =>
    vkSsi_eq_false hNe (BitVec.eq_of_toNat_eq (by simp [hz]))
  simp [hNz, hv]

/-! ### 1b. Exact Limb-Slice Value Algebra for Tier-1 `bi_add_sub` & `bi_mul` -/

private def vkSsiSliceVal (ls : List Nat) (off len : Nat) : Nat :=
  vkAlgLimbsVal ((ls.drop off).take len)

private theorem vkSsiSliceVal_eq_num (ls : List Nat) (n : VkAlgNumModel) :
    vkSsiSliceVal ls n.off n.len = vkAlgLimbsVal (vkAlgNumSlice ls n) := rfl

private theorem vkSsiSliceVal_zero (ls : List Nat) (off : Nat) :
    vkSsiSliceVal ls off 0 = 0 := rfl

private theorem vkSsi_take_drop_succ {ls : List Nat} {off len : Nat}
    (h : off + len < ls.length) :
    (ls.drop off).take (len + 1) = (ls.drop off).take len ++ [ls.getD (off + len) 0] := by
  have hlt : len < (ls.drop off).length := by simp; omega
  rw [List.take_succ_eq_append_getElem hlt, List.getElem_drop,
    vkSsi_limb_getD_eq_getElem h]

private theorem vkSsiSliceVal_succ {ls : List Nat} {off len : Nat}
    (h : off + len < ls.length) :
    vkSsiSliceVal ls off (len + 1) =
      vkSsiSliceVal ls off len + vkAlgLimbBase ^ len * ls.getD (off + len) 0 := by
  unfold vkSsiSliceVal
  rw [vkSsi_take_drop_succ h, vkAlgLimbsVal_snoc, List.length_take, List.length_drop,
    Nat.min_eq_left (by omega)]

private theorem vkSsiSliceVal_ext {ls1 ls2 : List Nat} {off len : Nat}
    (h1 : off + len ≤ ls1.length) (h2 : off + len ≤ ls2.length)
    (heq : ∀ k, k < len → ls1.getD (off + k) 0 = ls2.getD (off + k) 0) :
    vkSsiSliceVal ls1 off len = vkSsiSliceVal ls2 off len := by
  induction len with
  | zero => rfl
  | succ k ih =>
    rw [vkSsiSliceVal_succ (by omega), vkSsiSliceVal_succ (by omega),
      ih (by omega) (by omega) (fun j hj => heq j (by omega)), heq k (by omega)]

private theorem vkSsiSliceVal_set_succ {ls : List Nat} {off i v : Nat}
    (h : off + i < ls.length) :
    vkSsiSliceVal (ls.set (off + i) v) off (i + 1) =
      vkSsiSliceVal ls off i + vkAlgLimbBase ^ i * v := by
  rw [vkSsiSliceVal_succ (by simp; omega), vkSsi_list_getD_set_self h]
  congr 1
  exact vkSsiSliceVal_ext (by simp; omega) (by omega)
    (fun k hk => vkSsi_list_getD_set_ne (by omega) (by omega))

private theorem vkSsiSliceVal_set_at {ls : List Nat} {off len k v : Nat}
    (hk : k < len) (h : off + len ≤ ls.length) :
    vkSsiSliceVal (ls.set (off + k) v) off len + vkAlgLimbBase ^ k * ls.getD (off + k) 0 =
      vkSsiSliceVal ls off len + vkAlgLimbBase ^ k * v := by
  induction len with
  | zero => cases hk
  | succ m ih =>
    rw [vkSsiSliceVal_succ (by simp; omega), vkSsiSliceVal_succ (by omega)]
    by_cases hkm : k = m
    · subst hkm
      rw [vkSsi_list_getD_set_self (by omega)]
      have hpre := vkSsiSliceVal_ext (ls1 := ls.set (off + k) v) (ls2 := ls) (off := off)
        (len := k) (by simp; omega) (by omega)
        (fun j hj => vkSsi_list_getD_set_ne (by omega) (by omega))
      rw [hpre]; omega
    · rw [vkSsi_list_getD_set_ne (by omega) (by omega)]
      have hih := ih (by omega) (by omega)
      omega

private theorem vkSsi_numTake_succ {ls : List Nat} {off len i : Nat}
    (h : off + len ≤ ls.length) :
    vkAlgLimbsVal (((ls.drop off).take len).take (i + 1)) =
      vkAlgLimbsVal (((ls.drop off).take len).take i) +
      vkAlgLimbBase ^ i * (if i < len then ls.getD (off + i) 0 else 0) := by
  by_cases hi : i < len
  · have hlt : i < ((ls.drop off).take len).length := by
      rw [List.length_take, List.length_drop]; omega
    rw [List.take_succ_eq_append_getElem hlt, vkAlgLimbsVal_snoc, List.length_take,
      Nat.min_eq_left (by omega), List.getElem_take, List.getElem_drop,
      vkSsi_limb_getD_eq_getElem (by omega)]
    simp only [hi, ↓reduceIte]
  · have hge : ((ls.drop off).take len).length ≤ i := by
      rw [List.length_take, List.length_drop]; omega
    rw [List.take_of_length_le (by omega), List.take_of_length_le hge,
      ite_eq_right (fun hc => absurd hc hi), Nat.mul_zero, Nat.add_zero]

private theorem vkSsiSliceVal_all_zero {ls : List Nat} {off n : Nat}
    (h : off + n ≤ ls.length) (hz : ∀ k, k < n → ls.getD (off + k) 0 = 0) :
    vkSsiSliceVal ls off n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [vkSsiSliceVal_succ (by omega), ih (by omega) (fun j hj => hz j (by omega)),
      hz k (by omega), Nat.mul_zero, Nat.add_zero]

private theorem vkSsiSliceVal_trim_zero {ls : List Nat} {off rl : Nat}
    (hrl : 0 < rl) (h : off + rl ≤ ls.length) (hz : ls.getD (off + rl - 1) 0 = 0) :
    vkSsiSliceVal ls off (rl - 1) = vkSsiSliceVal ls off rl := by
  have h1 : rl = (rl - 1) + 1 := by omega
  conv => rhs; rw [h1]
  rw [vkSsiSliceVal_succ (by omega), show off + (rl - 1) = off + rl - 1 by omega, hz,
    Nat.mul_zero, Nat.add_zero]

private theorem vkSsiSliceVal_lt_pow {ls : List Nat} {off len : Nat}
    (h : off + len ≤ ls.length) (hb : ∀ k, k < len → ls.getD (off + k) 0 < vkAlgLimbBase) :
    vkSsiSliceVal ls off len < vkAlgLimbBase ^ len := by
  unfold vkSsiSliceVal
  have hlen : ((ls.drop off).take len).length = len := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have h1 := vkAlgLimbsVal_lt_pow ((ls.drop off).take len) fun w hw => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    have hk' : k < len := by omega
    rw [List.getElem_take, List.getElem_drop, ← vkSsi_limb_getD_eq_getElem (by omega)]
    exact hb k hk'
  rwa [hlen] at h1

private theorem vkSsi_bi_mul_step_val {ls : List Nat} {off len wa wb old carry i j baseVal : Nat}
    (h : off + len ≤ ls.length) (hij : i + j < len)
    (hold : old = ls.getD (off + (i + j)) 0)
    (hIH : vkSsiSliceVal ls off len + vkAlgLimbBase ^ (i + j) * carry = baseVal) :
    let prod := wa * wb
    let acc := old + prod % vkAlgLimbBase + carry
    let carry' := prod / vkAlgLimbBase + acc / vkAlgLimbBase
    vkSsiSliceVal (ls.set (off + (i + j)) (acc % vkAlgLimbBase)) off len +
        vkAlgLimbBase ^ (i + j + 1) * carry' =
      baseVal + vkAlgLimbBase ^ i * wa * (vkAlgLimbBase ^ j * wb) := by
  intro prod acc carry'
  have hB : 0 < vkAlgLimbBase := by unfold vkAlgLimbBase; decide
  have hdivP : vkAlgLimbBase * (prod / vkAlgLimbBase) + prod % vkAlgLimbBase = prod :=
    Nat.div_add_mod prod vkAlgLimbBase
  have hdivA : vkAlgLimbBase * (acc / vkAlgLimbBase) + acc % vkAlgLimbBase = acc :=
    Nat.div_add_mod acc vkAlgLimbBase
  have hCore : acc % vkAlgLimbBase + vkAlgLimbBase * carry' = old + carry + prod := by
    dsimp only [carry', acc] at hdivA ⊢
    rw [Nat.mul_add]
    omega
  have hSet := vkSsiSliceVal_set_at (ls := ls) (off := off) (len := len) (k := i + j)
    (v := acc % vkAlgLimbBase) hij h
  rw [← hold] at hSet
  have hPow1 : vkAlgLimbBase ^ (i + j + 1) = vkAlgLimbBase ^ (i + j) * vkAlgLimbBase :=
    Nat.pow_succ _ _
  have hPow2 : vkAlgLimbBase ^ (i + j) = vkAlgLimbBase ^ i * vkAlgLimbBase ^ j :=
    Nat.pow_add _ _ _
  have hMulCore : vkAlgLimbBase ^ (i + j) * (acc % vkAlgLimbBase) +
      vkAlgLimbBase ^ (i + j + 1) * carry' =
      vkAlgLimbBase ^ (i + j) * old + vkAlgLimbBase ^ (i + j) * carry +
      vkAlgLimbBase ^ (i + j) * prod := by
    rw [hPow1, Nat.mul_assoc, ← Nat.mul_add, hCore, Nat.mul_add, Nat.mul_add]
  have hProdTerm : vkAlgLimbBase ^ (i + j) * prod =
      vkAlgLimbBase ^ i * wa * (vkAlgLimbBase ^ j * wb) := by
    rw [hPow2]; dsimp only [prod]
    calc vkAlgLimbBase ^ i * vkAlgLimbBase ^ j * (wa * wb)
        = vkAlgLimbBase ^ i * (vkAlgLimbBase ^ j * wa * wb) := by
          rw [Nat.mul_assoc, Nat.mul_assoc]
      _ = vkAlgLimbBase ^ i * (wa * vkAlgLimbBase ^ j * wb) := by
          rw [Nat.mul_comm (vkAlgLimbBase ^ j) wa]
      _ = vkAlgLimbBase ^ i * wa * (vkAlgLimbBase ^ j * wb) := by
          rw [Nat.mul_assoc, Nat.mul_assoc]
  omega

private theorem vkSsi_numVal_of_committed {ls : List Nat} {off rlen neg mag : Nat}
    (hMag : vkSsiSliceVal ls off rlen = mag) :
    let res : VkAlgNumModel :=
      ⟨if rlen = 0 then 0 else off, rlen, if rlen = 0 then 0 else neg, 0⟩
    vkAlgNumVal ls res = if neg = 1 then -(mag : Int) else (mag : Int) := by
  dsimp only [vkAlgNumVal]
  by_cases hr0 : rlen = 0
  · subst hr0
    simp only [↓reduceIte, vkAlgNumSlice, List.take_zero, vkAlgLimbsVal]
    rw [vkSsiSliceVal_zero] at hMag; subst hMag
    split <;> simp
  · simp only [hr0, ↓reduceIte]
    change (if neg = 1 then -(vkSsiSliceVal ls off rlen : Int)
      else (vkSsiSliceVal ls off rlen : Int)) = _
    rw [hMag]

private theorem vkSsi_intSign_ofInt_toInt (z : Int) :
    (BitVec.ofInt 64 (vkAlgIntSign z)).toInt = vkAlgIntSign z := by
  have hB : -2 ^ 63 ≤ vkAlgIntSign z ∧ vkAlgIntSign z < 2 ^ 63 := by
    unfold vkAlgIntSign; split <;> (try split) <;> omega
  have h1 : (2 ^ (64 - 1) : Int) = 2 ^ 63 := by decide
  have h2 : (2 ^ 64 : Int) = 2 * 2 ^ 63 := by decide
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem vkSsi_len_le_of_limbsVal_lt {st : VkAlgArenaState} {x y : VkAlgNumModel}
    (hx : VkSsiNumInArena st x) (hy : VkSsiNumInArena st y)
    (hlt : vkAlgLimbsVal (vkAlgNumSlice st.limbs x) < vkAlgLimbsVal (vkAlgNumSlice st.limbs y)) :
    x.len ≤ y.len := by
  refine Classical.byContradiction fun hgt => ?_
  have h1 : y.len < x.len := by omega
  have hSla := vkAlgNumSlice_length hx.2.1 hx.2.2.1
  have hSlb := vkAlgNumSlice_length hy.2.1 hy.2.2.1
  have hTopX : 0 < (vkAlgNumSlice st.limbs x).getD ((vkAlgNumSlice st.limbs x).length - 1) 0 := by
    rw [hSla, vkAlgNumSlice_getD hx.2.1 hx.2.2.1 (by omega)]
    have ht := hx.2.2.2.2.2.2 (by omega)
    rwa [show x.off + (x.len - 1) = x.off + x.len - 1 by omega]
  have hgtVal := vkSsiLimbsVal_lt_of_len_lt (vkSsi_slice_all_lt_base hy.2) hTopX (by omega)
  omega

private theorem vkSsi_bi_diff_sign_eq0 {aNeg nb : Nat} {flipBv : BitVec 64} {magA magB : Nat}
    {vb : Int} (haNeg : aNeg ≤ 1) (hnbLe1 : nb ≤ 1) (hNe : aNeg ≠ nb) (hEq : magA = magB)
    (hnbVal : (if nb = 1 then -(magB : Int) else (magB : Int)) =
      if flipBv = 0#64 then vb else -vb) :
    (0 : Int) = if flipBv = 0#64 then (if aNeg = 1 then -(magA : Int) else (magA : Int)) + vb
      else (if aNeg = 1 then -(magA : Int) else (magA : Int)) - vb := by
  rw [hEq] at *
  by_cases ha1 : aNeg = 1 <;> by_cases hfl : flipBv = 0#64
  · have hnb0 : nb ≠ 1 := by omega
    simp only [ha1, hnb0, hfl, ↓reduceIte] at hnbVal ⊢; omega
  · have hnb0 : nb ≠ 1 := by omega
    simp only [ha1, hnb0, hfl, ↓reduceIte] at hnbVal ⊢; omega
  · have hnb1 : nb = 1 := by omega
    simp only [ha1, hnb1, hfl, ↓reduceIte] at hnbVal ⊢; omega
  · have hnb1 : nb = 1 := by omega
    simp only [ha1, hnb1, hfl, ↓reduceIte] at hnbVal ⊢; omega

private theorem vkSsi_bi_diff_sign_lt {aNeg nb : Nat} {flipBv : BitVec 64} {magA magB : Nat}
    {vb : Int} (haNeg : aNeg ≤ 1) (hnbLe1 : nb ≤ 1) (hNe : aNeg ≠ nb) (hAB : magA < magB)
    (hnbVal : (if nb = 1 then -(magB : Int) else (magB : Int)) =
      if flipBv = 0#64 then vb else -vb) :
    (if nb = 1 then -((magB - magA : Nat) : Int) else ((magB - magA : Nat) : Int)) =
      if flipBv = 0#64 then (if aNeg = 1 then -(magA : Int) else (magA : Int)) + vb
      else (if aNeg = 1 then -(magA : Int) else (magA : Int)) - vb := by
  by_cases ha1 : aNeg = 1 <;> by_cases hfl : flipBv = 0#64
  · have hnb0 : nb ≠ 1 := by omega
    simp only [ha1, hnb0, hfl, ↓reduceIte] at hnbVal ⊢; omega
  · have hnb0 : nb ≠ 1 := by omega
    simp only [ha1, hnb0, hfl, ↓reduceIte] at hnbVal ⊢; omega
  · have hnb1 : nb = 1 := by omega
    simp only [ha1, hnb1, hfl, ↓reduceIte] at hnbVal ⊢; omega
  · have hnb1 : nb = 1 := by omega
    simp only [ha1, hnb1, hfl, ↓reduceIte] at hnbVal ⊢; omega

private theorem vkSsi_bi_diff_sign_gt {aNeg nb : Nat} {flipBv : BitVec 64} {magA magB : Nat}
    {vb : Int} (haNeg : aNeg ≤ 1) (hnbLe1 : nb ≤ 1) (hNe : aNeg ≠ nb) (hBA : magB < magA)
    (hnbVal : (if nb = 1 then -(magB : Int) else (magB : Int)) =
      if flipBv = 0#64 then vb else -vb) :
    (if aNeg = 1 then -((magA - magB : Nat) : Int) else ((magA - magB : Nat) : Int)) =
      if flipBv = 0#64 then (if aNeg = 1 then -(magA : Int) else (magA : Int)) + vb
      else (if aNeg = 1 then -(magA : Int) else (magA : Int)) - vb := by
  by_cases ha1 : aNeg = 1 <;> by_cases hfl : flipBv = 0#64
  · have hnb0 : nb ≠ 1 := by omega
    simp only [ha1, hnb0, hfl, ↓reduceIte] at hnbVal ⊢; omega
  · have hnb0 : nb ≠ 1 := by omega
    simp only [ha1, hnb0, hfl, ↓reduceIte] at hnbVal ⊢; omega
  · have hnb1 : nb = 1 := by omega
    simp only [ha1, hnb1, hfl, ↓reduceIte] at hnbVal ⊢; omega
  · have hnb1 : nb = 1 := by omega
    simp only [ha1, hnb1, hfl, ↓reduceIte] at hnbVal ⊢; omega

private theorem vkSsi_bi_cmp_sgn_lt {magA magB : Nat}
    (h : (BitVec.ofInt 64 (vkAlgIntSign ((magA : Int) - (magB : Int)))).slt
      (0 : BitVec 64) = true) :
    magA < magB := by
  rw [BitVec.slt_iff_toInt_lt, vkSsi_intSign_ofInt_toInt,
    show (0 : BitVec 64).toInt = 0 by decide] at h
  unfold vkAlgIntSign at h; split at h
  · omega
  · split at h <;> omega

private theorem vkSsi_bi_cmp_sgn_gt {magA magB : Nat}
    (hNe : vkAlgIntSign ((magA : Int) - (magB : Int)) ≠ 0)
    (h : (BitVec.ofInt 64 (vkAlgIntSign ((magA : Int) - (magB : Int)))).slt
      (0 : BitVec 64) = false) :
    magB < magA := by
  have hnt : ¬ (BitVec.ofInt 64 (vkAlgIntSign ((magA : Int) - (magB : Int)))).slt
      (0 : BitVec 64) = true := by rw [h]; decide
  rw [BitVec.slt_iff_toInt_lt, vkSsi_intSign_ofInt_toInt,
    show (0 : BitVec 64).toInt = 0 by decide] at hnt
  unfold vkAlgIntSign at hnt hNe; split at hnt
  · omega
  · split at hnt
    · omega
    · exfalso; simp_all

private theorem vkSsi_bi_sub_finish_val {st : VkAlgArenaState} {ls : List Nat}
    {bo bl so sl bor : Nat} (hlsLen : ls.length = st.cap) (hstL : st.limbs.length = st.cap)
    (_hstLen : st.len ≤ st.cap) (hroom : st.len + bl ≤ st.cap)
    (_hboLe : bo + bl ≤ st.len) (_hsoLe : so + sl ≤ st.len) (hslLeBl : sl ≤ bl) (hborLe : bor ≤ 1)
    (hnew : ∀ k, k < bl → ls.getD (st.len + k) 0 < vkAlgLimbBase)
    (hSmlLtBig : vkSsiSliceVal st.limbs so sl < vkSsiSliceVal st.limbs bo bl)
    (hSubInv : vkSsiSliceVal ls st.len bl +
        vkAlgLimbsVal (((st.limbs.drop so).take sl).take bl) =
      vkAlgLimbsVal (((st.limbs.drop bo).take bl).take bl) + vkAlgLimbBase ^ bl * bor) :
    vkSsiSliceVal ls st.len bl = vkSsiSliceVal st.limbs bo bl - vkSsiSliceVal st.limbs so sl := by
  have hTakeBig : ((st.limbs.drop bo).take bl).take bl = (st.limbs.drop bo).take bl :=
    List.take_of_length_le (by rw [List.length_take, List.length_drop]; omega)
  have hTakeSml : ((st.limbs.drop so).take sl).take bl = (st.limbs.drop so).take sl :=
    List.take_of_length_le (by rw [List.length_take, List.length_drop]; omega)
  rw [hTakeBig, hTakeSml] at hSubInv
  have hResLt := vkSsiSliceVal_lt_pow (ls := ls) (off := st.len) (len := bl) (by omega) hnew
  change vkSsiSliceVal ls st.len bl + vkSsiSliceVal st.limbs so sl =
    vkSsiSliceVal st.limbs bo bl + vkAlgLimbBase ^ bl * bor at hSubInv
  have hBor0 : bor = 0 := by
    by_cases hb0 : bor = 0
    · exact hb0
    · have hb1 : bor = 1 := by omega
      rw [hb1, Nat.mul_one] at hSubInv; omega
  rw [hBor0, Nat.mul_zero, Nat.add_zero] at hSubInv; omega

private theorem vkSsi_bi_add_step_alg {ls : List Nat} {st : VkAlgArenaState} {a b : VkAlgNumModel}
    {waBv wbBv carryBv iBv : BitVec 64}
    (hlsLen : ls.length = st.cap) (hstL : st.limbs.length = st.cap) (hstLen : st.len ≤ st.cap)
    (hidx : st.len + iBv.toNat < st.cap) (haOff : a.off + a.len ≤ st.len)
    (hbOff : b.off + b.len ≤ st.len) (hwaLt : waBv.toNat < vkAlgLimbBase)
    (hwbLt : wbBv.toNat < vkAlgLimbBase) (hcLe : carryBv.toNat ≤ 1)
    (hwaVal : waBv.toNat = if iBv.toNat < a.len then st.limbs.getD (a.off + iBv.toNat) 0 else 0)
    (hwbVal : wbBv.toNat = if iBv.toNat < b.len then st.limbs.getD (b.off + iBv.toNat) 0 else 0)
    (hValL : vkSsiSliceVal ls st.len iBv.toNat + vkAlgLimbBase ^ iBv.toNat * carryBv.toNat =
      vkAlgLimbsVal ((vkAlgNumSlice st.limbs a).take iBv.toNat) +
      vkAlgLimbsVal ((vkAlgNumSlice st.limbs b).take iBv.toNat)) :
    let sBv := waBv + wbBv + carryBv
    (sBv &&& 0xFFFFFFFF#64).toNat < vkAlgLimbBase ∧
    (sBv >>> 32#64).toNat ≤ 1 ∧
    vkSsiSliceVal (ls.set (st.len + iBv.toNat) (sBv &&& 0xFFFFFFFF#64).toNat)
        st.len (iBv.toNat + 1) +
      vkAlgLimbBase ^ (iBv.toNat + 1) * (sBv >>> 32#64).toNat =
      vkAlgLimbsVal ((vkAlgNumSlice st.limbs a).take (iBv.toNat + 1)) +
      vkAlgLimbsVal ((vkAlgNumSlice st.limbs b).take (iBv.toNat + 1)) := by
  intro sBv
  have hS1 := vkSsi_bv64_add_toNat (a := waBv) (b := wbBv) (by unfold vkAlgLimbBase at *; omega)
  have hS2 := vkSsi_bv64_add_toNat (a := waBv + wbBv) (b := carryBv)
    (by unfold vkAlgLimbBase at *; omega)
  have hSTo : (waBv + wbBv + carryBv).toNat = waBv.toNat + wbBv.toNat + carryBv.toNat :=
    hS2.trans (by rw [hS1])
  have hMask := vkSsi_bv64_mask32_toNat (waBv + wbBv + carryBv)
  have hShr := vkSsi_bv64_shr32_toNat (waBv + wbBv + carryBv)
  refine ⟨by rw [hMask]; exact Nat.mod_lt _ (by unfold vkAlgLimbBase; decide),
    by rw [hShr, hSTo]; unfold vkAlgLimbBase at *; omega, ?_⟩
  unfold vkAlgNumSlice at hValL ⊢
  dsimp only [sBv]
  rw [vkSsiSliceVal_set_succ (by omega), hMask, hShr,
    vkSsi_numTake_succ (by omega), vkSsi_numTake_succ (by omega),
    ← hwaVal, ← hwbVal, Nat.pow_succ, Nat.mul_assoc]
  have hdm := Nat.div_add_mod (waBv + wbBv + carryBv).toNat vkAlgLimbBase
  have hMulS : vkAlgLimbBase ^ iBv.toNat * ((waBv + wbBv + carryBv).toNat % vkAlgLimbBase) +
      vkAlgLimbBase ^ iBv.toNat *
        (vkAlgLimbBase * ((waBv + wbBv + carryBv).toNat / vkAlgLimbBase)) =
      vkAlgLimbBase ^ iBv.toNat * (waBv + wbBv + carryBv).toNat := by
    rw [← Nat.mul_add, Nat.add_comm, hdm]
  rw [hSTo, Nat.mul_add, Nat.mul_add] at hMulS
  rw [hSTo]; omega

private theorem vkSsi_bi_same_sign_val {ls' : List Nat} {st : VkAlgArenaState}
    {a b : VkAlgNumModel} {flipBv nbBv : BitVec 64} {rlen : Nat}
    (hNegEq : a.neg = nbBv.toNat)
    (hnbVal : (if nbBv.toNat = 1 then -(vkAlgLimbsVal (vkAlgNumSlice st.limbs b) : Int)
      else (vkAlgLimbsVal (vkAlgNumSlice st.limbs b) : Int)) =
      if flipBv = 0#64 then vkAlgNumVal st.limbs b else -vkAlgNumVal st.limbs b)
    (hMagC : vkSsiSliceVal ls' st.len rlen =
      vkAlgLimbsVal (vkAlgNumSlice st.limbs a) + vkAlgLimbsVal (vkAlgNumSlice st.limbs b)) :
    vkAlgNumVal ls' ⟨st.len, rlen, a.neg, 0⟩ =
      if flipBv = 0#64 then vkAlgNumVal st.limbs a + vkAlgNumVal st.limbs b
      else vkAlgNumVal st.limbs a - vkAlgNumVal st.limbs b := by
  have h1 : vkAlgNumVal ls' ⟨st.len, rlen, a.neg, 0⟩ =
      if a.neg = 1 then
        -((vkAlgLimbsVal (vkAlgNumSlice st.limbs a) +
           vkAlgLimbsVal (vkAlgNumSlice st.limbs b) : Nat) : Int)
      else
        ((vkAlgLimbsVal (vkAlgNumSlice st.limbs a) +
          vkAlgLimbsVal (vkAlgNumSlice st.limbs b) : Nat) : Int) := by
    unfold vkAlgNumVal
    change (if a.neg = 1 then -(vkSsiSliceVal ls' st.len rlen : Int)
      else (vkSsiSliceVal ls' st.len rlen : Int)) = _
    rw [hMagC]
  rw [h1]; unfold vkAlgNumVal at hnbVal ⊢; dsimp only at hnbVal ⊢; rw [← hNegEq] at hnbVal
  by_cases hneg1 : a.neg = 1 <;> by_cases hfl : flipBv = 0#64 <;>
    simp only [hneg1, hfl, ↓reduceIte] at hnbVal ⊢ <;> omega

private theorem vkSsi_bi_add_top_pos {ls : List Nat} {st : VkAlgArenaState}
    {waBv wbBv carryBv iBv mlenBv : BitVec 64} {aLen bLen : Nat}
    (hlsLen : ls.length = st.cap) (hroom : st.len + mlenBv.toNat ≤ st.cap)
    (hLast : iBv.toNat + 1 = mlenBv.toNat) (hmlen : mlenBv.toNat = max aLen bLen)
    (hwaLt : waBv.toNat < vkAlgLimbBase) (hwbLt : wbBv.toNat < vkAlgLimbBase)
    (hcLe : carryBv.toNat ≤ 1)
    (hwaTop : iBv.toNat + 1 = aLen → 0 < waBv.toNat)
    (hwbTop : iBv.toNat + 1 = bLen → 0 < wbBv.toNat)
    (hC0 : ((waBv + wbBv + carryBv) >>> 32#64).toNat = 0) :
    0 < (ls.set (st.len + iBv.toNat) ((waBv + wbBv + carryBv) &&& 0xFFFFFFFF#64).toNat).getD
      (st.len + mlenBv.toNat - 1) 0 := by
  have hS1 := vkSsi_bv64_add_toNat (a := waBv) (b := wbBv) (by unfold vkAlgLimbBase at *; omega)
  have hS2 := vkSsi_bv64_add_toNat (a := waBv + wbBv) (b := carryBv)
    (by unfold vkAlgLimbBase at *; omega)
  have hSTo : (waBv + wbBv + carryBv).toNat = waBv.toNat + wbBv.toNat + carryBv.toNat :=
    hS2.trans (by rw [hS1])
  have hPosSum : 0 < (waBv + wbBv + carryBv).toNat := by
    by_cases hA : aLen = mlenBv.toNat
    · have := hwaTop (by omega); omega
    · have := hwbTop (by omega); omega
  rw [show st.len + mlenBv.toNat - 1 = st.len + iBv.toNat by omega,
    vkSsi_list_getD_set_self (by omega), vkSsi_bv64_mask32_toNat]
  rw [vkSsi_bv64_shr32_toNat] at hC0
  rw [Nat.mod_eq_of_lt (by unfold vkAlgLimbBase at *; omega)]; exact hPosSum

private theorem vkSsi_bi_sub_step_ge_alg {ls : List Nat} {st : VkAlgArenaState}
    {boBv blBv soBv slBv waBv wbBv borBv iBv : BitVec 64}
    (hlsLen : ls.length = st.cap) (hstL : st.limbs.length = st.cap) (hstLen : st.len ≤ st.cap)
    (hidx : st.len + iBv.toNat < st.cap) (hboLe : boBv.toNat + blBv.toNat ≤ st.len)
    (hsoLe : soBv.toNat + slBv.toNat ≤ st.len) (hiLt : iBv.toNat < blBv.toNat)
    (hwaLt : waBv.toNat < vkAlgLimbBase) (hwbLt : wbBv.toNat < vkAlgLimbBase)
    (hborLe : borBv.toNat ≤ 1) (hGeN : (wbBv + borBv).toNat ≤ waBv.toNat)
    (hwaEq : waBv.toNat = st.limbs.getD (boBv.toNat + iBv.toNat) 0)
    (hwbEq : wbBv.toNat =
      if iBv.toNat < slBv.toNat then st.limbs.getD (soBv.toNat + iBv.toNat) 0 else 0)
    (hSubInv : vkSsiSliceVal ls st.len iBv.toNat +
        vkAlgLimbsVal (((st.limbs.drop soBv.toNat).take slBv.toNat).take iBv.toNat) =
      vkAlgLimbsVal (((st.limbs.drop boBv.toNat).take blBv.toNat).take iBv.toNat) +
      vkAlgLimbBase ^ iBv.toNat * borBv.toNat) :
    (waBv - (wbBv + borBv)).toNat < vkAlgLimbBase ∧
    vkSsiSliceVal (ls.set (st.len + iBv.toNat) (waBv - (wbBv + borBv)).toNat)
        st.len (iBv.toNat + 1) +
      vkAlgLimbsVal (((st.limbs.drop soBv.toNat).take slBv.toNat).take (iBv.toNat + 1)) =
      vkAlgLimbsVal (((st.limbs.drop boBv.toNat).take blBv.toNat).take (iBv.toNat + 1)) +
      vkAlgLimbBase ^ (iBv.toNat + 1) * (0 : BitVec 64).toNat := by
  have hSubV := vkSsi_bv64_add_toNat (a := wbBv) (b := borBv) (by unfold vkAlgLimbBase at *; omega)
  have hDiffEq : (waBv - (wbBv + borBv)).toNat = waBv.toNat - (wbBv.toNat + borBv.toNat) := by
    rw [vkSsi_bv64_sub_toNat hGeN, hSubV]
  refine ⟨by omega, ?_⟩
  rw [vkSsiSliceVal_set_succ (by omega), vkSsi_numTake_succ (by omega),
    vkSsi_numTake_succ (by omega), ← hwaEq, ← hwbEq, hDiffEq,
    show (0 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]
  simp only [hiLt, ↓reduceIte]
  have hstep : vkAlgLimbBase ^ iBv.toNat * (waBv.toNat - (wbBv.toNat + borBv.toNat)) +
      vkAlgLimbBase ^ iBv.toNat * wbBv.toNat + vkAlgLimbBase ^ iBv.toNat * borBv.toNat =
      vkAlgLimbBase ^ iBv.toNat * waBv.toNat := by
    rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
  omega

private theorem vkSsi_bi_sub_step_lt_alg {ls : List Nat} {st : VkAlgArenaState}
    {boBv blBv soBv slBv waBv wbBv borBv iBv : BitVec 64}
    (hlsLen : ls.length = st.cap) (hstL : st.limbs.length = st.cap) (hstLen : st.len ≤ st.cap)
    (hidx : st.len + iBv.toNat < st.cap) (hboLe : boBv.toNat + blBv.toNat ≤ st.len)
    (hsoLe : soBv.toNat + slBv.toNat ≤ st.len) (hiLt : iBv.toNat < blBv.toNat)
    (hwaLt : waBv.toNat < vkAlgLimbBase) (hwbLt : wbBv.toNat < vkAlgLimbBase)
    (hborLe : borBv.toNat ≤ 1) (hwaLtS : waBv.toNat < (wbBv + borBv).toNat)
    (hwaEq : waBv.toNat = st.limbs.getD (boBv.toNat + iBv.toNat) 0)
    (hwbEq : wbBv.toNat =
      if iBv.toNat < slBv.toNat then st.limbs.getD (soBv.toNat + iBv.toNat) 0 else 0)
    (hSubInv : vkSsiSliceVal ls st.len iBv.toNat +
        vkAlgLimbsVal (((st.limbs.drop soBv.toNat).take slBv.toNat).take iBv.toNat) =
      vkAlgLimbsVal (((st.limbs.drop boBv.toNat).take blBv.toNat).take iBv.toNat) +
      vkAlgLimbBase ^ iBv.toNat * borBv.toNat) :
    (waBv + (4294967296 : BitVec 64) - (wbBv + borBv)).toNat < vkAlgLimbBase ∧
    vkSsiSliceVal (ls.set (st.len + iBv.toNat)
        (waBv + (4294967296 : BitVec 64) - (wbBv + borBv)).toNat)
        st.len (iBv.toNat + 1) +
      vkAlgLimbsVal (((st.limbs.drop soBv.toNat).take slBv.toNat).take (iBv.toNat + 1)) =
      vkAlgLimbsVal (((st.limbs.drop boBv.toNat).take blBv.toNat).take (iBv.toNat + 1)) +
      vkAlgLimbBase ^ (iBv.toNat + 1) * (1 : BitVec 64).toNat := by
  have hSubV := vkSsi_bv64_add_toNat (a := wbBv) (b := borBv) (by unfold vkAlgLimbBase at *; omega)
  have hAddB : (waBv + (4294967296 : BitVec 64)).toNat = waBv.toNat + vkAlgLimbBase := by
    rw [vkSsi_bv64_add_toNat
      (by unfold vkAlgLimbBase at *; change waBv.toNat + 4294967296 < _; omega)]; rfl
  have hDiffEq : (waBv + (4294967296 : BitVec 64) - (wbBv + borBv)).toNat =
      waBv.toNat + vkAlgLimbBase - (wbBv.toNat + borBv.toNat) := by
    rw [vkSsi_bv64_sub_toNat (by rw [hAddB, hSubV]; unfold vkAlgLimbBase at *; omega), hAddB, hSubV]
  refine ⟨by rw [hDiffEq]; unfold vkAlgLimbBase at *; omega, ?_⟩
  rw [vkSsiSliceVal_set_succ (by omega), vkSsi_numTake_succ (by omega),
    vkSsi_numTake_succ (by omega), ← hwaEq, ← hwbEq, hDiffEq,
    show (1 : BitVec 64).toNat = 1 from rfl, Nat.mul_one, Nat.pow_succ]
  simp only [hiLt, ↓reduceIte]
  have hleSub : wbBv.toNat + borBv.toNat ≤ waBv.toNat + vkAlgLimbBase := by
    have h1 : wbBv.toNat + 1 ≤ vkAlgLimbBase := hwbLt
    have h2 : wbBv.toNat + borBv.toNat ≤ vkAlgLimbBase :=
      Nat.le_trans (Nat.add_le_add_left hborLe wbBv.toNat) h1
    exact Nat.le_trans h2 (Nat.le_add_left vkAlgLimbBase waBv.toNat)
  have hstep : vkAlgLimbBase ^ iBv.toNat *
        (waBv.toNat + vkAlgLimbBase - (wbBv.toNat + borBv.toNat)) +
      vkAlgLimbBase ^ iBv.toNat * wbBv.toNat + vkAlgLimbBase ^ iBv.toNat * borBv.toNat =
      vkAlgLimbBase ^ iBv.toNat * waBv.toNat + vkAlgLimbBase ^ iBv.toNat * vkAlgLimbBase := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    exact congrArg (vkAlgLimbBase ^ iBv.toNat * ·)
      (by rw [Nat.add_assoc]; exact Nat.sub_add_cancel hleSub)
  omega

private theorem vkSsi_bi_load_or_zero_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {limbsPtr iBv : BitVec 64} {st : VkAlgArenaState} {ls : List Nat} {n : VkAlgNumModel}
    {F : Mem 64 → Prop} {ml : Mem 64} {J : Cont [i64]}
    (hIn : VkSsiNumInArena st n) (hnPos : 0 < n.len)
    (hnO64 : n.off < 2 ^ 64) (hnL64 : n.len < 2 ^ 64)
    (hlsLen : ls.length = st.cap) (hstLen : st.len ≤ st.cap) (hstCap : st.cap ≤ vkAlgMaxCount)
    (hpre : ∀ k, k < st.len → ls.getD k 0 = st.limbs.getD k 0)
    (hm : (VkSsiU64ArrayAt limbsPtr ls ⋆ F) ml)
    (hJ : ∀ v : BitVec 64, v.toNat < vkAlgLimbBase →
      v.toNat = (if iBv.toNat < n.len then st.limbs.getD (n.off + iBv.toNat) 0 else 0) →
      (iBv.toNat + 1 = n.len → 0 < v.toNat) → J (v, ()) ml) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                   args := (Arg.var iBv, Arg.var (BitVec.ofNat 64 n.len), ()) } fun b =>
       Expr.jnz (Arg.var b.fst)
         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var (BitVec.ofNat 64 n.off), Arg.var iBv, ()) } fun a1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var a1.fst, Arg.imm 8, ()) } fun a2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var limbsPtr, Arg.var a2.fst, ()) } fun a3 =>
          Expr.load i64 (Arg.var a3.fst) fun w => Expr.jump J (Arg.var w, ()))
         (Expr.jump J (Arg.imm 0, ()))) ml := by
  have hnOEq := vkSsi_bv64_ofNat_toNat hnO64; have hnLEq := vkSsi_bv64_ofNat_toNat hnL64
  have hnOff := hIn.1
  dsimp only [wp_let, wp_jnz, wp_jump, wp_load, Op.wp, OpCode.wp, lift2, liftCmp,
    CmpOp.evalBits, vals, Arg.val]
  constructor
  · intro hILt
    have hiLt : iBv.toNat < n.len := by simpa [hnLEq] using vkSsi_ult_true hILt
    obtain ⟨v, hld, hvEq, hvLt⟩ := vkSsi_bi_load_pre (offBv := BitVec.ofNat 64 n.off) (iBv := iBv)
      hlsLen hstLen hstCap (by rw [hnOEq]; omega) hpre
      (by rw [hnOEq]; exact hIn.2.2.2.2.2.1 _ hiLt) hm
    refine ⟨v, hld, hJ v hvLt (by simp [hiLt, hvEq, hnOEq]) fun hEq => ?_⟩
    have h2 := hIn.2.2.2.2.2.2 hnPos
    rw [show n.off + n.len - 1 = n.off + iBv.toNat by omega] at h2; rw [hnOEq] at hvEq; omega
  · intro hIGe
    have hge := vkSsi_ult_false hIGe; rw [hnLEq] at hge
    exact hJ 0#64 (by unfold vkAlgLimbBase; decide)
      (by simp [show ¬ iBv.toNat < n.len by omega]) (fun _ => by omega)

private theorem vkSsi_bi_mul_sign_val (na nb mA mB : Nat) (ha : na ≤ 1) (hb : nb ≤ 1) :
    (if (BitVec.ofNat 64 na ^^^ BitVec.ofNat 64 nb).toNat = 1 then
      -((mA * mB : Nat) : Int) else ((mA * mB : Nat) : Int)) =
    (if na = 1 then -(mA : Int) else (mA : Int)) *
    (if nb = 1 then -(mB : Int) else (mB : Int)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;>
    simp [Int.natCast_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg]

private theorem vkSsi_bi_trim_commit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr outPtr rnBv initRlBv : BitVec 64}
    {st : VkAlgArenaState} {ls : List Nat} {F : Mem 64 → Prop} {ml : Mem 64}
    {targetMag : Nat} {targetVal : Int}
    (hwf : st.Wf) (hlsLen : ls.length = st.cap) (hroom : st.len + initRlBv.toNat ≤ st.cap)
    (hrnLe1 : rnBv.toNat ≤ 1)
    (hpre : ∀ k, k < st.len → ls.getD k 0 = st.limbs.getD k 0)
    (hnew : ∀ k, k < initRlBv.toNat → ls.getD (st.len + k) 0 < vkAlgLimbBase)
    (hMagInit : vkSsiSliceVal ls st.len initRlBv.toNat = targetMag)
    (hSignVal : (if rnBv.toNat = 1 then -(targetMag : Int) else (targetMag : Int)) = targetVal)
    (hm : (array64 arenaPtr
        [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
      (VkSsiU64ArrayAt limbsPtr ls ⋆ (VkSsiNumSlot outPtr ⋆ F))) ml)
    (hDone : ∀ (st' : VkAlgArenaState) (res : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkSsiNumInArena st' res →
      vkAlgNumVal st'.limbs res = targetVal →
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiNumAt outPtr res ⋆ F) m' →
      Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
        Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var (BitVec.ofNat 64 st.len), Arg.var p.fst, ()) } fun nl =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var arenaPtr, Arg.imm 8, ()) } fun ap =>
          Expr.store (t := i64) (Arg.var nl.fst) (Arg.var ap.fst)
            (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun po =>
              Expr.store (t := i64) (Arg.var po.fst) (Arg.var outPtr)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var outPtr, Arg.imm 8, ()) } fun op1 =>
                 Expr.store (t := i64) (Arg.var p.fst) (Arg.var op1.fst)
                   (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pn =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var outPtr, Arg.imm 16, ()) } fun op2 =>
                     Expr.store (t := i64) (Arg.var pn.fst) (Arg.var op2.fst)
                       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var outPtr, Arg.imm 24, ()) } fun op3 =>
                        Expr.store (t := i64) (Arg.imm 0) (Arg.var op3.fst)
                          (Expr.ret (Arg.imm 1, ())))) Blocks.nil)
                     (fun Jn =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                   args := (Arg.var p.fst, Arg.imm 0, ()) } fun b =>
                       Expr.jnz (Arg.var b.fst) (Expr.jump Jn.fst (Arg.imm 0, ()))
                         (Expr.jump Jn.fst (Arg.var rnBv, ())))))) Blocks.nil)
              (fun Jo =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                            args := (Arg.var p.fst, Arg.imm 0, ()) } fun b =>
                Expr.jnz (Arg.var b.fst) (Expr.jump Jo.fst (Arg.imm 0, ()))
                  (Expr.jump Jo.fst (Arg.var (BitVec.ofNat 64 st.len), ()))))) Blocks.nil)
          (fun Je =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                        args := (Arg.var p.fst, Arg.imm 0, ()) } fun b1 =>
            Expr.jnz (Arg.var b1.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var (BitVec.ofNat 64 st.len), Arg.var p.fst, ()) } fun s1 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                           args := (Arg.var s1.fst, Arg.imm 1, ()) } fun s2 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var s2.fst, Arg.imm 8, ()) } fun s3 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var limbsPtr, Arg.var s3.fst, ()) } fun s4 =>
               Expr.load i64 (Arg.var s4.fst) fun w =>
               Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                           args := (Arg.var w, Arg.imm 0, ()) } fun b2 =>
               Expr.jnz (Arg.var b2.fst)
                 (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                              args := (Arg.var p.fst, Arg.imm 1, ()) } fun r1 =>
                  Expr.jump Js.fst (Arg.var r1.fst, ()))
                 (Expr.jump Je.fst ()))
              (Expr.jump Je.fst ()))) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.var initRlBv, ()))) ml := by
  have hstCap := hwf.2.1
  floop_inv
    (inv := fun (rlBv, ()) mlT =>
      mlT = ml ∧ rlBv.toNat ≤ initRlBv.toNat ∧ vkSsiSliceVal ls st.len rlBv.toNat = targetMag)
    (μ := fun (rlBv, ()) => rlBv.toNat)
  · fjump; exact ⟨rfl, Nat.le_refl _, hMagInit⟩
  rename_i ihT hrLe hMagT
  apply wp_join_group (ts := []) (P := fun () mlE =>
    mlE = ml ∧ (0 < rlBv.toNat → 0 < ls.getD (st.len + rlBv.toNat - 1) 0))
  · rintro _Je ⟨⟩ mlE ⟨rfl, hTop⟩
    obtain ⟨hwf', hext'⟩ := vkSsi_arena_commit_wf (rlen := rlBv.toNat)
      hwf hlsLen (by omega) hpre (fun k hk => hnew k (by omega))
    have hInRes := vkSsi_bi_numInArena_committed (neg := rnBv.toNat)
      hlsLen (by omega) hrnLe1 (fun k hk => hnew k (by omega)) hTop
    let res : VkAlgNumModel :=
      ⟨if rlBv.toNat = 0 then 0 else st.len, rlBv.toNat,
       if rlBv.toNat = 0 then 0 else rnBv.toNat, 0⟩
    have hValRes : vkAlgNumVal ls res = targetVal :=
      (vkSsi_numVal_of_committed hMagT).trans hSignVal
    simp only [Blocks.get]; dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
    apply vkSsi_wp_store_arena_len hwf' hstCap (by omega) hm; intro m1 hm1
    obtain ⟨w0, w1, w2, w3, hOpen⟩ :=
      vkSsi_numSlot_open (fperm% hm1 : (VkSsiNumSlot outPtr ⋆ _) m1)
    apply wp_join_group (ts := [i64]) (P := fun (offBv, ()) mlO =>
      mlO = m1 ∧ offBv = BitVec.ofNat 64 res.off)
    · rintro _Jo ⟨offBv, ⟨⟩⟩ mlO ⟨rfl, rfl⟩
      simp only [Blocks.get]; apply vkSsi_wp_store_num_off hOpen; intro m2 hm2
      dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
      apply vkSsi_wp_store_num_len hm2; intro m3 hm3
      apply wp_join_group (ts := [i64]) (P := fun (negBv, ()) mlN =>
        mlN = m3 ∧ negBv = BitVec.ofNat 64 res.neg)
      · rintro _Jn ⟨negBv, ⟨⟩⟩ mlN ⟨rfl, rfl⟩
        simp only [Blocks.get]; apply vkSsi_wp_store_num_neg_pad0_ret1 res
          ⟨by dsimp [res]; split <;> (unfold vkAlgMaxCount at *; omega),
           by dsimp [res]; unfold vkAlgMaxCount at *; omega,
           by dsimp [res]; split <;> omega, rfl⟩ (by simp [res]) hm3
        intro m5 hm5
        exact hDone ⟨ls, st.len + rlBv.toNat, st.cap⟩ res m5 hwf' hext' hInRes hValRes (fperm% hm5)
      · intro Jn hJn
        dsimp only [wp, Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits, vals, Arg.val]
        obtain ⟨h0, h1⟩ := vkSsi_bi_cond_bv (rlBv := rlBv) (v := rnBv)
          (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
        exact ⟨fun h => hJn _ m3 ⟨rfl, h0 h⟩, fun h => hJn _ m3 ⟨rfl, h1 h⟩⟩
    · intro Jo hJo
      dsimp only [wp, Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits, vals, Arg.val]
      obtain ⟨h0, h1⟩ := vkSsi_bi_cond_bv (rlBv := rlBv) (v := BitVec.ofNat 64 st.len) rfl
      exact ⟨fun h => hJo _ m1 ⟨rfl, h0 h⟩, fun h => hJo _ m1 ⟨rfl, h1 h⟩⟩
  · intro Je hJe
    dsimp only [wp_let, wp_jnz, wp_jump, wp_load, Op.wp, OpCode.wp, lift2, liftCmp,
      CmpOp.evalBits, vals, Arg.val]
    refine ⟨fun hRlPos => ?_, fun hRl0 => by
      have := vkSsi_ult_false hRl0; simp at this; exact hJe () ml ⟨rfl, fun h => by omega⟩⟩
    have hrlPos : 0 < rlBv.toNat := vkSsi_ult_true hRlPos
    have hld := vkSsi_bi_trim_top_load hlsLen hstCap (by omega) hrlPos
      (fperm% hm : (VkSsiU64ArrayAt limbsPtr ls ⋆ _) ml)
    have hrlSub := vkSsi_bv64_sub1_toNat hrlPos
    refine ⟨_, hld, fun hTop0 => ?_,
      fun hNe => hJe () ml ⟨rfl, fun _ => vkSsi_bi_trim_elem_pos (by omega)
        (by rw [show st.len + rlBv.toNat - 1 = st.len + (rlBv.toNat - 1) by omega]
            exact hnew _ (by omega)) hNe⟩⟩
    have hTopZero : ls.getD (st.len + rlBv.toNat - 1) 0 = 0 := by
      rw [vkSsi_limb_getD_eq_getElem (by omega)]
      have hbnd : ls[st.len + rlBv.toNat - 1]'(by omega) < vkAlgLimbBase := by
        rw [← vkSsi_limb_getD_eq_getElem (by omega),
          show st.len + rlBv.toNat - 1 = st.len + (rlBv.toNat - 1) by omega]
        exact hnew _ (by omega)
      exact vkSsi_zero_of_ofNat_eq_zero (by unfold vkAlgLimbBase at hbnd; omega) hTop0
    exact ihT (rlBv - 1#64, ()) ml (by dsimp only; omega)
      ⟨rfl, by dsimp only; omega, by
        dsimp only; rw [hrlSub, vkSsiSliceVal_trim_zero hrlPos (by omega) hTopZero, hMagT]⟩

/-! ## 2. `brep_vkssi_bi_add_sub` WP Proof (fn 3) -/

/-- 3. [Tier 1] `brep_vkssi_bi_add_sub` exact signed addition/subtraction WP (aliasing allowed). -/
public theorem brep_vkssi_bi_add_sub_wp (Γ : Env)
    (hCmp : Γ.Has "brep_vkssi_bi_cmp_mag" brepVkSsiBiCmpMagSpec) :
    ∀ xs m Q X, brepVkSsiBiAddSubSpec xs m Q X →
      Func.wp Γ brep_vkssi_bi_add_sub.body xs m Q X := by
  dsimp [brep_vkssi_bi_add_sub]
  rintro ⟨arenaPtr, aPtr, bPtr, flipBv, outPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hRoA, hRoB, hm0, hQ⟩
  obtain ⟨hwf, hmOpen⟩ := vkSsiArenaLimbsAt_open (fperm% hm0)
  have hstLen := hwf.1; have hstCap := hwf.2.1; have hstL := hwf.2.2.1
  have haOff : a.off + a.len ≤ st.len := hInA.1; have hbOff : b.off + b.len ≤ st.len := hInB.1
  have haNeg : a.neg ≤ 1 := hInA.2.2.2.1; have hbNeg : b.neg ≤ 1 := hInB.2.2.2.1
  obtain ⟨hAL, hALen, hACap, _⟩ := vkSsiArenaHdr_loads (fperm% hmOpen : (array64 arenaPtr _ ⋆ _) m)
  obtain ⟨haO64, haL64, haN64, _, hla0, hla1, hla2, _⟩ := hRoA
  obtain ⟨hbO64, hbL64, hbN64, _, hlb0, hlb1, hlb2, _⟩ := hRoB
  have hCapOk : Q (5#64, ()) m :=
    hQ 5#64 st m (Or.inr rfl) hwf (vkSsiArenaExtends_refl st) (fun hc => by cases hc)
      (fun _ => ⟨rfl, rfl⟩)
  have hStLenEq : (BitVec.ofNat 64 st.len).toNat = st.len :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)
  have haOEq := vkSsi_bv64_ofNat_toNat haO64; have haLEq := vkSsi_bv64_ofNat_toNat haL64
  have haNEq := vkSsi_bv64_ofNat_toNat haN64; have hbOEq := vkSsi_bv64_ofNat_toNat hbO64
  have hbLEq := vkSsi_bv64_ofNat_toNat hbL64; have hbNEq := vkSsi_bv64_ofNat_toNat hbN64
  let va := vkAlgNumVal st.limbs a; let vb := vkAlgNumVal st.limbs b
  let target : Int := if flipBv = 0#64 then va + vb else va - vb
  unfold Func.wp brep_vkssi_bi_add_sub_body
  dsimp only [wp_let, wp_jnz, wp_load, Op.wp, OpCode.wp, lift2, liftCmp,
    CmpOp.evalBits, vals, Arg.val]
  refine ⟨_, hla0, _, hla1, _, hla2, _, hlb0, _, hlb1, _, hlb2, ?_, ?_⟩
  · intro hLb0
    have hvb0 : vb = 0 :=
      (vkAlgNumVal_eq_zero_iff hInB.2).mpr (vkSsi_zero_of_ofNat_eq_zero hbL64 hLb0)
    obtain ⟨w0, w1, w2, w3, hOpen⟩ := vkSsi_numSlot_open (fperm% hm0 : (VkSsiNumSlot outPtr ⋆ _) m)
    apply vkSsi_wp_store_num_off hOpen; intro m1 hm1
    dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
    apply vkSsi_wp_store_num_len hm1; intro m2 hm2
    apply wp_join_group (ts := [i64]) (P := fun (rnegBv, ()) ml =>
      ml = m2 ∧ rnegBv = BitVec.ofNat 64 a.neg)
    · rintro _J ⟨rnegBv, ⟨⟩⟩ ml ⟨rfl, rfl⟩
      simp only [Blocks.get]; apply vkSsi_wp_store_num_neg_pad0_ret1 ⟨a.off, a.len, a.neg, 0⟩
        ⟨haO64, haL64, haN64, rfl⟩ rfl hm2; intro m4 hm4
      exact hQ 1#64 st m4 (Or.inl rfl) hwf (vkSsiArenaExtends_refl st)
        (fun _ => ⟨⟨a.off, a.len, a.neg, 0⟩, hInA,
          by change va = target; dsimp only [target]; rw [hvb0]; split <;> omega, fperm% hm4⟩)
        (fun hc => by cases hc)
    · intro J hJ; dsimp only [wp, Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits, vals, Arg.val]
      exact ⟨fun hLa0 => hJ _ m2
          ⟨rfl, by simp [hInA.2.2.2.2.1 (vkSsi_zero_of_ofNat_eq_zero haL64 hLa0)]⟩,
        fun _ => hJ _ m2 ⟨rfl, rfl⟩⟩
  · intro hLbNe
    have hbPos : 0 < b.len := vkSsi_pos_of_ofNat_ne_zero hbL64 hLbNe
    apply wp_join_group (ts := [i64]) (P := fun (nbBv, ()) ml =>
      ml = m ∧ nbBv.toNat ≤ 1 ∧
      (if nbBv.toNat = 1 then -(vkAlgLimbsVal (vkAlgNumSlice st.limbs b) : Int)
       else (vkAlgLimbsVal (vkAlgNumSlice st.limbs b) : Int)) =
        if flipBv = 0#64 then vb else -vb)
    · rintro _Jnb ⟨nbBv, ⟨⟩⟩ ml ⟨rfl, hnbLe1, hnbVal⟩
      simp only [Blocks.get]; dsimp only [wp_let, wp_jnz, wp_load,
        Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
      constructor
      · intro hLa0
        have haZero : a.len = 0 := vkSsi_zero_of_ofNat_eq_zero haL64 hLa0
        have hva0 : va = 0 := (vkAlgNumVal_eq_zero_iff hInA.2).mpr haZero
        let resB : VkAlgNumModel := ⟨b.off, b.len, nbBv.toNat, 0⟩
        have hInResB : VkSsiNumInArena st resB :=
          ⟨hbOff, hInB.2.1, hInB.2.2.1, hnbLe1, fun h => by dsimp [resB] at h; omega,
           hInB.2.2.2.2.2.1, hInB.2.2.2.2.2.2⟩
        apply vkSsi_wp_store_num_all4_ret1 resB ⟨hbO64, hbL64, by dsimp [resB]; omega, rfl⟩
          rfl rfl (by simp [resB]) (fperm% hm0 : (VkSsiNumSlot outPtr ⋆ _) ml)
        intro m4 hm4
        exact hQ 1#64 st m4 (Or.inl rfl) hwf (vkSsiArenaExtends_refl st)
          (fun _ => ⟨resB, hInResB, by
            change (if nbBv.toNat = 1 then -(vkAlgLimbsVal (vkAlgNumSlice st.limbs b) : Int)
              else (vkAlgLimbsVal (vkAlgNumSlice st.limbs b) : Int)) = target
            rw [hnbVal]; dsimp only [target]; rw [hva0]; split <;> omega, fperm% hm4⟩)
          (fun hc => by cases hc)
      · -- Both a.len > 0 and b.len > 0
        intro hLaNe
        have haPos : 0 < a.len := vkSsi_pos_of_ofNat_ne_zero haL64 hLaNe
        refine ⟨_, hALen, _, hAL, ?_, ?_⟩
        · -- Branch 3: na == nb -> magnitude addition
          intro hSameNeg
          have hNegEq : a.neg = nbBv.toNat := by
            have h := congrArg BitVec.toNat (of_decide_eq_true hSameNeg)
            rwa [haNEq] at h
          apply wp_join_group (ts := [i64]) (P := fun (mlenBv, ()) ml1 =>
            ml1 = ml ∧ mlenBv.toNat = max a.len b.len)
          · rintro _Jm ⟨mlenBv, ⟨⟩⟩ ml1 ⟨rfl, hmlenEq⟩
            have hmlenPos : 0 < mlenBv.toNat := by omega
            have hmlenLe : mlenBv.toNat ≤ st.len := by omega
            have hneedEq : (mlenBv + (1 : BitVec 64)).toNat = mlenBv.toNat + 1 :=
              vkSsi_bv64_add1_toNat (by unfold vkAlgMaxCount at *; omega)
            simp only [Blocks.get]; dsimp only [wp_let, wp_jnz, wp_ret, wp_load,
              Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
            refine ⟨_, hACap, fun _ => hCapOk, fun _ => ⟨_, hACap, fun _ => hCapOk,
              fun hNeedOk => ?_⟩⟩
            have hRoom : st.len + (mlenBv.toNat + 1) ≤ st.cap := by
              have h := vkSsi_bi_room_of_ugt_false hstLen hstCap hNeedOk; omega
            floop_inv
              (inv := fun (carryBv, iBv, ()) mlL =>
                ∃ ls : List Nat,
                  iBv.toNat ≤ mlenBv.toNat ∧ carryBv.toNat ≤ 1 ∧ ls.length = st.cap ∧
                  (∀ k, k < st.len → ls.getD k 0 = st.limbs.getD k 0) ∧
                  (∀ k, k < iBv.toNat → ls.getD (st.len + k) 0 < vkAlgLimbBase) ∧
                  (iBv.toNat = mlenBv.toNat → carryBv.toNat = 0 →
                    0 < ls.getD (st.len + mlenBv.toNat - 1) 0) ∧
                  vkSsiSliceVal ls st.len iBv.toNat + vkAlgLimbBase ^ iBv.toNat * carryBv.toNat =
                    vkAlgLimbsVal ((vkAlgNumSlice st.limbs a).take iBv.toNat) +
                    vkAlgLimbsVal ((vkAlgNumSlice st.limbs b).take iBv.toNat) ∧
                  (array64 arenaPtr
                    [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
                   (VkSsiU64ArrayAt limbsPtr ls ⋆ (VkSsiNumSlot outPtr ⋆ R))) mlL)
              (μ := fun (_, iBv, ()) => mlenBv.toNat - iBv.toNat)
            · fjump
              exact ⟨st.limbs, Nat.zero_le _, Nat.zero_le _, hstL, fun _ _ => rfl,
                fun _ hk => by simp at hk, fun _ => by omega,
                by simp [vkSsiSliceVal_zero, vkAlgLimbsVal], fperm% hmOpen⟩
            rename_i mlL ihA ls hiLe hcLe hlsLen hpre hnew htop hValL hmL
            constructor
            · intro hILt
              have hiLt : iBv.toNat < mlenBv.toNat := vkSsi_ult_true hILt
              apply wp_join_group (ts := [i64]) (P := fun (waBv, ()) mlWa =>
                mlWa = mlL ∧ waBv.toNat < vkAlgLimbBase ∧
                waBv.toNat =
                  (if iBv.toNat < a.len then st.limbs.getD (a.off + iBv.toNat) 0 else 0) ∧
                (iBv.toNat + 1 = a.len → 0 < waBv.toNat))
              · rintro _Jwa ⟨waBv, ⟨⟩⟩ mlWa ⟨rfl, hwaLt, hwaVal, hwaTop⟩
                apply wp_join_group (ts := [i64]) (P := fun (wbBv, ()) mlWb =>
                  mlWb = mlWa ∧ wbBv.toNat < vkAlgLimbBase ∧
                  wbBv.toNat =
                    (if iBv.toNat < b.len then st.limbs.getD (b.off + iBv.toNat) 0 else 0) ∧
                  (iBv.toNat + 1 = b.len → 0 < wbBv.toNat))
                · rintro _Jwb ⟨wbBv, ⟨⟩⟩ mlWb ⟨rfl, hwbLt, hwbVal, hwbTop⟩
                  let sBv := waBv + wbBv + carryBv
                  obtain ⟨hLoLt, hHiLe1, hAddVal'⟩ := vkSsi_bi_add_step_alg hlsLen hstL hstLen
                    (by omega) haOff hbOff hwaLt hwbLt hcLe hwaVal hwbVal hValL
                  obtain ⟨okSt, hmSt⟩ := vkSsiU64ArrayAt_store (i := st.len + iBv.toNat)
                    (v := (sBv &&& 0xFFFFFFFF#64).toNat) (by omega)
                    (by unfold vkAlgLimbBase at hLoLt; omega)
                    (fperm% hmL : (VkSsiU64ArrayAt limbsPtr ls ⋆ _) mlWb)
                  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hmSt
                  have hAddr := vkSsi_u64_addr_add limbsPtr (BitVec.ofNat 64 st.len) iBv
                    (by rw [hStLenEq]; unfold vkAlgMaxCount at *; omega)
                  rw [hStLenEq] at hAddr
                  have hi1 := vkSsi_bv64_add1_toNat (x := iBv) (by unfold vkAlgMaxCount at *; omega)
                  obtain ⟨hL', hP', hN'⟩ := vkSsi_limbs_set_prefix hlsLen (by omega) hLoLt hpre hnew
                  simp only [Blocks.get]
                  dsimp only [wp_let, wp_store, wp_jump, Op.wp, OpCode.wp, lift2, vals, Arg.val]
                  rw [hAddr]
                  refine ⟨okSt, ihA (sBv >>> 32#64, iBv + 1#64, ()) _ (by dsimp only; omega)
                    ⟨ls.set (st.len + iBv.toNat) (sBv &&& 0xFFFFFFFF#64).toNat,
                     by dsimp only; omega, by dsimp only; exact hHiLe1, hL', hP',
                     by dsimp only; rwa [hi1], fun hLast hC0 =>
                       vkSsi_bi_add_top_pos hlsLen (by omega) (by dsimp only at hLast; omega)
                         hmlenEq hwaLt hwbLt hcLe hwaTop hwbTop hC0,
                     by dsimp only; rwa [hi1], fperm% hmSt⟩⟩
                · intro Jwb hJwb
                  exact vkSsi_bi_load_or_zero_wp hInB hbPos hbO64 hbL64 hlsLen hstLen hstCap hpre
                    (fperm% hmL : (VkSsiU64ArrayAt limbsPtr ls ⋆ _) mlWa)
                    (fun v h1 h2 h3 => hJwb (v, ()) mlWa ⟨rfl, h1, h2, h3⟩)
              · intro Jwa hJwa
                exact vkSsi_bi_load_or_zero_wp hInA haPos haO64 haL64 hlsLen hstLen hstCap hpre
                  (fperm% hmL : (VkSsiU64ArrayAt limbsPtr ls ⋆ _) mlL)
                  (fun v h1 h2 h3 => hJwa (v, ()) mlL ⟨rfl, h1, h2, h3⟩)
            · intro hIGe
              have hiEq : iBv.toNat = mlenBv.toNat := by
                dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hIGe
                have := vkSsi_ult_false hIGe; omega
              rw [hiEq,
                List.take_of_length_le (by rw [vkAlgNumSlice_length hInA.2.1 hInA.2.2.1]; omega),
                List.take_of_length_le (by rw [vkAlgNumSlice_length hInB.2.1 hInB.2.2.1]; omega)]
                at hValL
              apply wp_join_group (ts := [i64]) (P := fun (rlenBv, ()) mlC =>
                ∃ ls' : List Nat,
                  rlenBv.toNat ≤ mlenBv.toNat + 1 ∧ 0 < rlenBv.toNat ∧ ls'.length = st.cap ∧
                  (∀ k, k < st.len → ls'.getD k 0 = st.limbs.getD k 0) ∧
                  (∀ k, k < rlenBv.toNat → ls'.getD (st.len + k) 0 < vkAlgLimbBase) ∧
                  0 < ls'.getD (st.len + rlenBv.toNat - 1) 0 ∧
                  vkSsiSliceVal ls' st.len rlenBv.toNat =
                    vkAlgLimbsVal (vkAlgNumSlice st.limbs a) +
                    vkAlgLimbsVal (vkAlgNumSlice st.limbs b) ∧
                  (array64 arenaPtr
                    [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
                   (VkSsiU64ArrayAt limbsPtr ls' ⋆ (VkSsiNumSlot outPtr ⋆ R))) mlC)
              · rintro _Jc ⟨rlenBv, ⟨⟩⟩ mlC
                  ⟨ls', hrLe, hrPos, hlsLen', hpre', hnew', htop', hMagC, hmC⟩
                obtain ⟨hwf', hext'⟩ := vkSsi_arena_commit_wf hwf hlsLen' (by omega) hpre' hnew'
                let res : VkAlgNumModel := ⟨st.len, rlenBv.toNat, a.neg, 0⟩
                have hInRes : VkSsiNumInArena ⟨ls', st.len + rlenBv.toNat, st.cap⟩ res :=
                  ⟨by dsimp [res]; omega, by dsimp [res]; omega, by dsimp [res]; omega, haNeg,
                   fun h => by dsimp [res] at h; omega, hnew', fun _ => htop'⟩
                have hValRes : vkAlgNumVal ls' res = target :=
                  vkSsi_bi_same_sign_val hNegEq hnbVal hMagC
                simp only [Blocks.get]; dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
                apply vkSsi_wp_store_arena_len hwf' hstCap (by omega) hmC; intro m1 hm1
                apply vkSsi_wp_store_num_all4_ret1 res
                  ⟨by dsimp [res]; unfold vkAlgMaxCount at *; omega,
                   by dsimp [res]; unfold vkAlgMaxCount at *; omega, haN64, rfl⟩
                  rfl (by simp [res]) rfl (fperm% hm1 : (VkSsiNumSlot outPtr ⋆ _) m1)
                intro m5 hm5
                exact hQ 1#64 ⟨ls', st.len + rlenBv.toNat, st.cap⟩ m5 (Or.inl rfl) hwf' hext'
                  (fun _ => ⟨res, hInRes, hValRes, fperm% hm5⟩) (fun hc => by cases hc)
              · intro Jc hJc
                dsimp only [wp_let, wp_jnz, wp_jump, wp_store,
                  Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
                constructor
                · intro hCNe
                  have hcPos : 0 < carryBv.toNat := Classical.byContradiction fun h0 =>
                    of_decide_eq_true hCNe (BitVec.eq_of_toNat_eq (by simp; omega))
                  have hcLtB : carryBv.toNat < vkAlgLimbBase := by unfold vkAlgLimbBase; omega
                  obtain ⟨okSt, hmSt⟩ := vkSsiU64ArrayAt_store (i := st.len + mlenBv.toNat)
                    (v := carryBv.toNat) (by omega) (by unfold vkAlgLimbBase at hcLtB; omega)
                    (fperm% hmL : (VkSsiU64ArrayAt limbsPtr ls ⋆ _) mlL)
                  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hmSt
                  have hAddr := vkSsi_u64_addr_add limbsPtr (BitVec.ofNat 64 st.len) mlenBv
                    (by rw [hStLenEq]; unfold vkAlgMaxCount at *; omega)
                  rw [hStLenEq] at hAddr; rw [hAddr]
                  obtain ⟨hL', hP', hN'⟩ := vkSsi_limbs_set_prefix (idx := mlenBv.toNat)
                    hlsLen (by omega) hcLtB hpre (fun k hk => hnew k (by omega))
                  refine ⟨okSt, hJc _ _ ⟨ls.set (st.len + mlenBv.toNat) carryBv.toNat,
                    by rw [hneedEq]; omega, by rw [hneedEq]; omega, hL', hP',
                    by rw [hneedEq]; exact hN', by
                      rw [show st.len + (mlenBv + (1 : BitVec 64)).toNat - 1 =
                          st.len + mlenBv.toNat by omega, vkSsi_list_getD_set_self (by omega)]
                      exact hcPos, by
                      rw [hneedEq, vkSsiSliceVal_set_succ (by omega)]; exact hValL,
                    fperm% hmSt⟩⟩
                · intro hC0
                  have hc0 : carryBv.toNat = 0 := by simp [vkSsi_ne_false hC0]
                  rw [hc0, Nat.mul_zero, Nat.add_zero] at hValL
                  exact hJc _ mlL ⟨ls, by omega, hmlenPos, hlsLen, hpre,
                    fun k hk => hnew k (by omega), htop hiEq hc0, hValL, hmL⟩
          · intro Jm hJm; dsimp only [wp, Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits, vals, Arg.val]
            exact ⟨fun hGe => hJm _ ml ⟨rfl, by
                simp only [BitVec.ule, decide_eq_true_eq, haLEq, hbLEq] at hGe; rw [haLEq]; omega⟩,
              fun hLt => hJm _ ml ⟨rfl, by
                simp only [BitVec.ule, decide_eq_false_iff_not, haLEq, hbLEq] at hLt
                rw [hbLEq]; omega⟩⟩
        · -- Branch 4: na != nb -> compare magnitudes & subtract
          intro hDiffNeg
          have hNegNe : a.neg ≠ nbBv.toNat := fun heq =>
            of_decide_eq_false hDiffNeg (BitVec.eq_of_toNat_eq (by rw [haNEq, heq]))
          apply wp_call_of_spec; apply hCmp
          dsimp only [vals, Arg.val, brepVkSsiBiCmpMagSpec]
          refine ⟨st.limbs,
            vkSsiU64ArrayAt_to_ro (by unfold vkAlgMaxCount at *; omega)
              (fperm% hmOpen : (VkSsiU64ArrayAt limbsPtr st.limbs ⋆ _) ml),
            ⟨by rw [haOEq]; exact hInA.2.1, by rw [haOEq, haLEq]; exact hInA.2.2.1,
             Nat.zero_le 1, fun _ => rfl, by rw [haOEq, haLEq]; exact hInA.2.2.2.2.2.1,
             by rw [haOEq, haLEq]; exact hInA.2.2.2.2.2.2⟩,
            ⟨by rw [hbOEq]; exact hInB.2.1, by rw [hbOEq, hbLEq]; exact hInB.2.2.1,
             Nat.zero_le 1, fun _ => rfl, by rw [hbOEq, hbLEq]; exact hInB.2.2.2.2.2.1,
             by rw [hbOEq, hbLEq]; exact hInB.2.2.2.2.2.2⟩, ?_⟩
          let magA := vkAlgLimbsVal (vkAlgNumSlice st.limbs a)
          let magB := vkAlgLimbsVal (vkAlgNumSlice st.limbs b)
          have hSlaEq : vkAlgNumSlice st.limbs ⟨(BitVec.ofNat 64 a.off).toNat,
              (BitVec.ofNat 64 a.len).toNat, 0, 0⟩ = vkAlgNumSlice st.limbs a := by
            unfold vkAlgNumSlice; rw [haOEq, haLEq]
          have hSlbEq : vkAlgNumSlice st.limbs ⟨(BitVec.ofNat 64 b.off).toNat,
              (BitVec.ofNat 64 b.len).toNat, 0, 0⟩ = vkAlgNumSlice st.limbs b := by
            unfold vkAlgNumSlice; rw [hbOEq, hbLEq]
          rw [hSlaEq, hSlbEq]
          dsimp only [wp_let, wp_jnz, Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits, vals, Arg.val]
          constructor
          · intro hCmp0
            have hSgn0 : vkAlgIntSign ((magA : Int) - (magB : Int)) = 0 := by
              have h := congrArg BitVec.toInt (of_decide_eq_true hCmp0)
              rw [vkSsi_intSign_ofInt_toInt, show (0 : BitVec 64).toInt = 0 by decide] at h; exact h
            have hMagEq : magA = magB := by
              unfold vkAlgIntSign at hSgn0; split at hSgn0 <;> (try split at hSgn0) <;> omega
            simp only [wp_store]; apply vkSsi_store_num_zero_cont (fperm% hm0)
            intro m' hm'
            exact hQ 1#64 st m' (Or.inl rfl) hwf (vkSsiArenaExtends_refl st)
              (fun _ => ⟨⟨0, 0, 0, 0⟩, vkSsiNumInArena_zero st, by
                change (0 : Int) = target; dsimp only [target, va]; unfold vkAlgNumVal
                exact vkSsi_bi_diff_sign_eq0 haNeg hnbLe1 hNegNe hMagEq hnbVal, fperm% hm'⟩)
              (fun hc => by cases hc)
          · intro hCmpNe0
            have hSgnNe0 : vkAlgIntSign ((magA : Int) - (magB : Int)) ≠ 0 := fun h0 =>
              of_decide_eq_false hCmpNe0 (by rw [h0]; rfl)
            apply wp_join_group (ts := [i64, i64, i64, i64, i64])
              (P := fun (boBv, blBv, soBv, slBv, rnBv, ()) ml1 =>
                ml1 = ml ∧ rnBv.toNat ≤ 1 ∧ slBv.toNat ≤ blBv.toNat ∧
                boBv.toNat + blBv.toNat ≤ st.len ∧ soBv.toNat + slBv.toNat ≤ st.len ∧
                (∀ k, k < blBv.toNat → st.limbs.getD (boBv.toNat + k) 0 < vkAlgLimbBase) ∧
                (∀ k, k < slBv.toNat → st.limbs.getD (soBv.toNat + k) 0 < vkAlgLimbBase) ∧
                vkSsiSliceVal st.limbs soBv.toNat slBv.toNat <
                  vkSsiSliceVal st.limbs boBv.toNat blBv.toNat ∧
                (if rnBv.toNat = 1 then
                    -((vkSsiSliceVal st.limbs boBv.toNat blBv.toNat -
                       vkSsiSliceVal st.limbs soBv.toNat slBv.toNat : Nat) : Int)
                 else
                    ((vkSsiSliceVal st.limbs boBv.toNat blBv.toNat -
                      vkSsiSliceVal st.limbs soBv.toNat slBv.toNat : Nat) : Int)) = target)
            · rintro _Js ⟨boBv, blBv, soBv, slBv, rnBv, ⟨⟩⟩ ml1
                ⟨rfl, hrnLe1, hslLeBl, hboLe, hsoLe, hboB, hsoB, hSmlLtBig, hSignTarget⟩
              simp only [Blocks.get]; dsimp only [wp_let, wp_jnz, wp_ret, wp_load,
                Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
              refine ⟨_, hACap, fun _ => hCapOk, fun _ =>
                ⟨_, hACap, fun _ => hCapOk, fun hRoomOk => ?_⟩⟩
              have hRoom := vkSsi_bi_room_of_ugt_false hstLen hstCap hRoomOk
              floop_inv
                (inv := fun (borBv, iBv, ()) mlL =>
                  ∃ ls : List Nat,
                    iBv.toNat ≤ blBv.toNat ∧ borBv.toNat ≤ 1 ∧ ls.length = st.cap ∧
                    (∀ k, k < st.len → ls.getD k 0 = st.limbs.getD k 0) ∧
                    (∀ k, k < iBv.toNat → ls.getD (st.len + k) 0 < vkAlgLimbBase) ∧
                    vkSsiSliceVal ls st.len iBv.toNat +
                      vkAlgLimbsVal (((st.limbs.drop soBv.toNat).take slBv.toNat).take iBv.toNat) =
                      vkAlgLimbsVal (((st.limbs.drop boBv.toNat).take blBv.toNat).take iBv.toNat) +
                      vkAlgLimbBase ^ iBv.toNat * borBv.toNat ∧
                    (array64 arenaPtr
                      [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
                     (VkSsiU64ArrayAt limbsPtr ls ⋆ (VkSsiNumSlot outPtr ⋆ R))) mlL)
                (μ := fun (_, iBv, ()) => blBv.toNat - iBv.toNat)
              · fjump
                exact ⟨st.limbs, Nat.zero_le _, Nat.zero_le _, hstL, fun _ _ => rfl,
                  fun _ hk => by simp at hk, by simp [vkSsiSliceVal_zero, vkAlgLimbsVal],
                  fperm% hmOpen⟩
              rename_i mlL ihS ls hiLe hborLe hlsLen hpre hnew hSubInv hmL
              constructor
              · intro hILt
                have hiLt : iBv.toNat < blBv.toNat := vkSsi_ult_true hILt
                obtain ⟨waBv, hldA, hwaEq, hwaLt⟩ := vkSsi_bi_load_pre (offBv := boBv) (iBv := iBv)
                  hlsLen hstLen hstCap (by omega) hpre (hboB _ hiLt)
                  (fperm% hmL : (VkSsiU64ArrayAt limbsPtr ls ⋆ _) mlL)
                dsimp only [wp_let, wp_load, Op.wp, OpCode.wp, lift2, vals, Arg.val]
                refine ⟨waBv, hldA, ?_⟩
                apply wp_join_group (ts := [i64]) (P := fun (wbBv, ()) mlWb =>
                  mlWb = mlL ∧ wbBv.toNat < vkAlgLimbBase ∧
                  wbBv.toNat =
                    if iBv.toNat < slBv.toNat then st.limbs.getD (soBv.toNat + iBv.toNat) 0 else 0)
                · rintro _Jwb ⟨wbBv, ⟨⟩⟩ mlWb ⟨rfl, hwbLt, hwbEq⟩
                  have hAddrSt := vkSsi_u64_addr_add limbsPtr (BitVec.ofNat 64 st.len) iBv
                    (by rw [hStLenEq]; unfold vkAlgMaxCount at *; omega)
                  rw [hStLenEq] at hAddrSt
                  have hi1 := vkSsi_bv64_add1_toNat (x := iBv) (by unfold vkAlgMaxCount at *; omega)
                  apply wp_join_group (ts := [i64]) (P := fun (bor'Bv, ()) mlB =>
                    ∃ ls' : List Nat,
                      bor'Bv.toNat ≤ 1 ∧ ls'.length = st.cap ∧
                      (∀ k, k < st.len → ls'.getD k 0 = st.limbs.getD k 0) ∧
                      (∀ k, k < iBv.toNat + 1 → ls'.getD (st.len + k) 0 < vkAlgLimbBase) ∧
                      vkSsiSliceVal ls' st.len (iBv.toNat + 1) +
                        vkAlgLimbsVal
                          (((st.limbs.drop soBv.toNat).take slBv.toNat).take (iBv.toNat + 1)) =
                        vkAlgLimbsVal
                          (((st.limbs.drop boBv.toNat).take blBv.toNat).take (iBv.toNat + 1)) +
                        vkAlgLimbBase ^ (iBv.toNat + 1) * bor'Bv.toNat ∧
                      (array64 arenaPtr
                        [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
                       (VkSsiU64ArrayAt limbsPtr ls' ⋆ (VkSsiNumSlot outPtr ⋆ R))) mlB)
                  · rintro _Jb ⟨bor'Bv, ⟨⟩⟩ mlB ⟨ls', hbor', hlsLen', hpre', hnew', hSub', hmB⟩
                    simp only [Blocks.get]
                    dsimp only [wp_let, wp_jump, Op.wp, OpCode.wp, lift2, vals, Arg.val]
                    exact ihS (bor'Bv, iBv + 1#64, ()) mlB (by dsimp only; omega)
                      ⟨ls', by dsimp only; omega, by dsimp only; exact hbor', hlsLen',
                       hpre', by dsimp only; rwa [hi1], by dsimp only; rwa [hi1], hmB⟩
                  · intro Jb hJb
                    dsimp only [wp_let, wp_jnz, wp_store, wp_jump,
                      Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
                    constructor
                    · intro hGe
                      obtain ⟨hDiffLt, hSub'⟩ := vkSsi_bi_sub_step_ge_alg hlsLen hstL hstLen
                        (by omega) hboLe hsoLe hiLt hwaLt hwbLt hborLe
                        (by simp only [BitVec.ule, decide_eq_true_eq] at hGe; exact hGe)
                        hwaEq hwbEq hSubInv
                      obtain ⟨okSt, hmSt⟩ := vkSsiU64ArrayAt_store (i := st.len + iBv.toNat)
                        (v := (waBv - (wbBv + borBv)).toNat) (by omega)
                        (by unfold vkAlgLimbBase at hDiffLt; omega)
                        (fperm% hmL : (VkSsiU64ArrayAt limbsPtr ls ⋆ _) mlWb)
                      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hmSt; rw [hAddrSt]
                      obtain ⟨hL', hP', hN'⟩ :=
                        vkSsi_limbs_set_prefix hlsLen (by omega) hDiffLt hpre hnew
                      exact ⟨okSt, hJb _ _ ⟨_, by decide, hL', hP', hN', hSub', fperm% hmSt⟩⟩
                    · intro hLt
                      obtain ⟨hDiffLt, hSub'⟩ := vkSsi_bi_sub_step_lt_alg hlsLen hstL hstLen
                        (by omega) hboLe hsoLe hiLt hwaLt hwbLt hborLe
                        (by simp only [BitVec.ule, decide_eq_false_iff_not] at hLt; omega)
                        hwaEq hwbEq hSubInv
                      obtain ⟨okSt, hmSt⟩ := vkSsiU64ArrayAt_store (i := st.len + iBv.toNat)
                        (v := (waBv + (4294967296 : BitVec 64) - (wbBv + borBv)).toNat) (by omega)
                        (by unfold vkAlgLimbBase at hDiffLt; omega)
                        (fperm% hmL : (VkSsiU64ArrayAt limbsPtr ls ⋆ _) mlWb)
                      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hmSt; rw [hAddrSt]
                      obtain ⟨hL', hP', hN'⟩ :=
                        vkSsi_limbs_set_prefix hlsLen (by omega) hDiffLt hpre hnew
                      exact ⟨okSt, hJb _ _ ⟨_, by decide, hL', hP', hN', hSub', fperm% hmSt⟩⟩
                · intro Jwb hJwb
                  dsimp only [wp_let, wp_jnz, wp_jump, wp_load, Op.wp, OpCode.wp, lift2, liftCmp,
                    CmpOp.evalBits, vals, Arg.val]
                  refine ⟨fun hILtS => ?_, fun hIGeS => hJwb _ mlL
                    ⟨rfl, by unfold vkAlgLimbBase; decide, by
                      have := vkSsi_ult_false hIGeS
                      simp [show ¬ iBv.toNat < slBv.toNat by omega]⟩⟩
                  have hiLtS : iBv.toNat < slBv.toNat := vkSsi_ult_true hILtS
                  obtain ⟨wbBv, hldB, hwbEq, hwbLt⟩ :=
                    vkSsi_bi_load_pre (offBv := soBv) (iBv := iBv)
                    hlsLen hstLen hstCap (by omega) hpre (hsoB _ hiLtS)
                    (fperm% hmL : (VkSsiU64ArrayAt limbsPtr ls ⋆ _) mlL)
                  exact ⟨wbBv, hldB, hJwb _ mlL ⟨rfl, hwbLt, by simp [hiLtS, hwbEq]⟩⟩
              · intro hIGe
                have hiEq : iBv.toNat = blBv.toNat := by
                  dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hIGe
                  have := vkSsi_ult_false hIGe; omega
                rw [hiEq] at hSubInv
                have hMagDiff := vkSsi_bi_sub_finish_val hlsLen hstL hstLen hRoom hboLe hsoLe
                  hslLeBl hborLe (fun k hk => hnew k (by omega)) hSmlLtBig hSubInv
                exact vkSsi_bi_trim_commit_wp hwf hlsLen hRoom hrnLe1 hpre
                  (fun k hk => hnew k (by omega)) hMagDiff hSignTarget hmL
                  (fun st' res m' hwf' hext' hInRes hValRes hm' =>
                    hQ 1#64 st' m' (Or.inl rfl) hwf' hext'
                      (fun _ => ⟨res, hInRes, hValRes, hm'⟩) (fun hc => by cases hc))
            · intro Js hJs
              dsimp only [wp, Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits, vals, Arg.val]
              constructor
              · intro hLt
                have hAB : magA < magB := vkSsi_bi_cmp_sgn_lt hLt
                have hLenLe : a.len ≤ b.len := vkSsi_len_le_of_limbsVal_lt hInA hInB hAB
                refine hJs _ ml ⟨rfl, hnbLe1, by rw [haLEq, hbLEq]; exact hLenLe,
                  by rw [hbOEq, hbLEq]; exact hbOff, by rw [haOEq, haLEq]; exact haOff,
                  by rw [hbOEq, hbLEq]; exact hInB.2.2.2.2.2.1,
                  by rw [haOEq, haLEq]; exact hInA.2.2.2.2.2.1,
                  by rw [hbOEq, hbLEq, haOEq, haLEq]; exact hAB, ?_⟩
                rw [hbOEq, hbLEq, haOEq, haLEq]
                exact vkSsi_bi_diff_sign_lt haNeg hnbLe1 hNegNe hAB hnbVal
              · intro hGe
                have hBA : magB < magA := vkSsi_bi_cmp_sgn_gt hSgnNe0 hGe
                have hLenLe : b.len ≤ a.len := vkSsi_len_le_of_limbsVal_lt hInB hInA hBA
                refine hJs _ ml ⟨rfl, by rw [haNEq]; exact haNeg,
                  by rw [hbLEq, haLEq]; exact hLenLe,
                  by rw [haOEq, haLEq]; exact haOff, by rw [hbOEq, hbLEq]; exact hbOff,
                  by rw [haOEq, haLEq]; exact hInA.2.2.2.2.2.1,
                  by rw [hbOEq, hbLEq]; exact hInB.2.2.2.2.2.1,
                  by rw [haOEq, haLEq, hbOEq, hbLEq]; exact hBA, ?_⟩
                rw [haOEq, haLEq, hbOEq, hbLEq, haNEq]
                exact vkSsi_bi_diff_sign_gt haNeg hnbLe1 hNegNe hBA hnbVal
    · intro Jnb hJnb
      dsimp only [wp, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
      constructor
      · intro hFlNe
        have hFlNe0 : flipBv ≠ 0#64 := of_decide_eq_true hFlNe
        refine hJnb _ m ⟨rfl, vkSsi_xor1_le1 hbNeg, ?_⟩
        simp only [hFlNe0, ↓reduceIte]; dsimp only [vb]; unfold vkAlgNumVal
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbNeg with hb0 | hb1
        · rw [hb0]; simp
        · rw [hb1]; simp
      · intro hFl0
        have hFlEq0 : flipBv = 0#64 := vkSsi_ne_false hFl0
        refine hJnb _ m ⟨rfl, by rw [hbNEq]; exact hbNeg, ?_⟩
        rw [hFlEq0, hbNEq]; simp [vb, vkAlgNumVal]

/-! ## 3. `brep_vkssi_bi_mul` WP Proof (fn 4) -/

/-- 4. [Tier 1] `brep_vkssi_bi_mul` exact schoolbook base-`2^32` multiply WP (aliasing allowed). -/
public theorem brep_vkssi_bi_mul_wp (Γ : Env) :
    ∀ xs m Q X, brepVkSsiBiMulSpec xs m Q X →
      Func.wp Γ brep_vkssi_bi_mul.body xs m Q X := by
  dsimp [brep_vkssi_bi_mul]
  rintro ⟨arenaPtr, aPtr, bPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hRoA, hRoB, hm0, hQ⟩
  obtain ⟨hwf, hmOpen⟩ := vkSsiArenaLimbsAt_open (fperm% hm0)
  have hstLen := hwf.1; have hstCap := hwf.2.1; have hstL := hwf.2.2.1
  have haOff : a.off + a.len ≤ st.len := hInA.1; have hbOff : b.off + b.len ≤ st.len := hInB.1
  have haNeg : a.neg ≤ 1 := hInA.2.2.2.1; have hbNeg : b.neg ≤ 1 := hInB.2.2.2.1
  obtain ⟨hAL, hALen, hACap, _⟩ :=
    vkSsiArenaHdr_loads (fperm% hmOpen : (array64 arenaPtr _ ⋆ _) m)
  obtain ⟨haO64, haL64, haN64, _, hla0, hla1, hla2, _⟩ := hRoA
  obtain ⟨hbO64, hbL64, hbN64, _, hlb0, hlb1, hlb2, _⟩ := hRoB
  have hCapOk : Q (5#64, ()) m :=
    hQ 5#64 st m (Or.inr rfl) hwf (vkSsiArenaExtends_refl st) (fun hc => by cases hc)
      (fun _ => ⟨rfl, rfl⟩)
  have hStLenEq : (BitVec.ofNat 64 st.len).toNat = st.len :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)
  have haOEq := vkSsi_bv64_ofNat_toNat haO64; have haLEq := vkSsi_bv64_ofNat_toNat haL64
  have hbOEq := vkSsi_bv64_ofNat_toNat hbO64; have hbLEq := vkSsi_bv64_ofNat_toNat hbL64
  have hNeedEq : (BitVec.ofNat 64 a.len + BitVec.ofNat 64 b.len).toNat = a.len + b.len := by
    rw [vkSsi_bv64_add_toNat (by rw [haLEq, hbLEq]; unfold vkAlgMaxCount at *; omega), haLEq, hbLEq]
  unfold Func.wp brep_vkssi_bi_mul_body
  dsimp only [wp_let, wp_load, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  refine ⟨_, hla0, _, hla1, _, hla2, _, hlb0, _, hlb1, _, hlb2, ?_⟩
  apply wp_join_group (ts := []) (P := fun () ml =>
    ml = m ∧ vkAlgNumVal st.limbs a * vkAlgNumVal st.limbs b = 0)
  · rintro _Jz ⟨⟩ ml ⟨rfl, hProd0⟩
    simp only [Blocks.get]
    dsimp only [wp_let, wp_store, wp_ret, Op.wp, OpCode.wp, lift2, vals, Arg.val]
    apply vkSsi_store_num_zero_cont (fperm% hm0 : (VkSsiNumSlot outPtr ⋆ _) ml); intro m' hm'
    exact hQ 1#64 st m' (Or.inl rfl) hwf (vkSsiArenaExtends_refl st)
      (fun _ => ⟨⟨0, 0, 0, 0⟩, vkSsiNumInArena_zero st,
        by change (0 : Int) = _; exact hProd0.symm, fperm% hm'⟩)
      (fun hc => by cases hc)
  · intro Jz hJz
    dsimp only [wp_let, wp_jnz, wp_jump, wp_ret, wp_load,
      Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
    refine ⟨fun hLa0 => hJz () m ⟨rfl, by
        rw [(vkAlgNumVal_eq_zero_iff hInA.2).mpr (vkSsi_zero_of_ofNat_eq_zero haL64 hLa0),
          Int.zero_mul]⟩,
      fun _ => ⟨fun hLb0 => hJz () m ⟨rfl, by
          rw [(vkAlgNumVal_eq_zero_iff hInB.2).mpr (vkSsi_zero_of_ofNat_eq_zero hbL64 hLb0),
            Int.mul_zero]⟩, fun _ => ?_⟩⟩
    refine ⟨_, hALen, _, hACap, fun _ => hCapOk, fun _ =>
      ⟨_, hACap, fun _ => hCapOk, fun hRoomOk => ⟨_, hAL, ?_⟩⟩⟩
    have hRoom : st.len + (a.len + b.len) ≤ st.cap := by
      have h := vkSsi_bi_room_of_ugt_false hstLen hstCap hRoomOk; omega
    floop_inv
      (inv := fun (kBv, ()) mlZ =>
        ∃ ls : List Nat,
          kBv.toNat ≤ a.len + b.len ∧ ls.length = st.cap ∧
          (∀ t, t < st.len → ls.getD t 0 = st.limbs.getD t 0) ∧
          (∀ t, t < kBv.toNat → ls.getD (st.len + t) 0 = 0) ∧
          (array64 arenaPtr
            [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
           (VkSsiU64ArrayAt limbsPtr ls ⋆ (VkSsiNumSlot outPtr ⋆ R))) mlZ)
      (μ := fun (kBv, ()) => (a.len + b.len) - kBv.toNat)
    · fjump
      exact ⟨st.limbs, Nat.zero_le _, hstL, fun _ _ => rfl,
        fun _ ht => by simp at ht, fperm% hmOpen⟩
    rename_i mlZ ihZ lsZ hkLe hlsZLen hpreZ hzeroZ hmZ
    constructor
    · intro hKLt
      have hkLt : kBv.toNat < a.len + b.len := by simpa [hNeedEq] using vkSsi_ult_true hKLt
      obtain ⟨okSt, hmSt⟩ := vkSsiU64ArrayAt_store (i := st.len + kBv.toNat) (v := 0) (by omega)
        (by decide) (fperm% hmZ : (VkSsiU64ArrayAt limbsPtr lsZ ⋆ _) mlZ)
      have hAddr := vkSsi_u64_addr_add limbsPtr (BitVec.ofNat 64 st.len) kBv
        (by rw [hStLenEq]; unfold vkAlgMaxCount at *; omega)
      rw [hStLenEq] at hAddr
      have hk1 := vkSsi_bv64_add1_toNat (x := kBv) (by unfold vkAlgMaxCount at *; omega)
      dsimp only [wp_let, wp_store, wp_jump, Op.wp, OpCode.wp, lift2, vals, Arg.val]
      rw [hAddr]
      refine ⟨okSt, ihZ (kBv + 1#64, ()) _ (by dsimp only; omega)
        ⟨lsZ.set (st.len + kBv.toNat) 0, by dsimp only; omega, by simp [hlsZLen],
         fun t ht => by rw [vkSsi_list_getD_set_ne (by omega) (by omega)]; exact hpreZ t ht,
         fun t ht => by
           dsimp only at ht
           by_cases htk : t = kBv.toNat
           · subst htk; rw [vkSsi_list_getD_set_self (by omega)]
           · rw [vkSsi_list_getD_set_ne (by omega) (by omega)]; exact hzeroZ t (by omega),
         fperm% hmSt⟩⟩
    · intro hKGe
      have hkEq : kBv.toNat = a.len + b.len := by
        dsimp only [Arg.val] at hKGe; have := vkSsi_ult_false hKGe; rw [hNeedEq] at this; omega
      let magB := vkAlgLimbsVal (vkAlgNumSlice st.limbs b)
      floop_inv
        (inv := fun (iBv, ()) mlI =>
          ∃ ls : List Nat,
            iBv.toNat ≤ a.len ∧ ls.length = st.cap ∧
            (∀ t, t < st.len → ls.getD t 0 = st.limbs.getD t 0) ∧
            (∀ t, t < a.len + b.len → ls.getD (st.len + t) 0 < vkAlgLimbBase) ∧
            (∀ t, iBv.toNat + b.len ≤ t → t < a.len + b.len → ls.getD (st.len + t) 0 = 0) ∧
            vkSsiSliceVal ls st.len (a.len + b.len) =
              vkAlgLimbsVal ((vkAlgNumSlice st.limbs a).take iBv.toNat) * magB ∧
            (array64 arenaPtr
              [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
             (VkSsiU64ArrayAt limbsPtr ls ⋆ (VkSsiNumSlot outPtr ⋆ R))) mlI)
        (μ := fun (iBv, ()) => a.len - iBv.toNat)
      · fjump
        exact ⟨lsZ, Nat.zero_le _, hlsZLen, hpreZ,
          fun t ht => by rw [hzeroZ t (by omega)]; unfold vkAlgLimbBase; decide,
          fun t _ ht => hzeroZ t (by omega),
          by rw [vkSsiSliceVal_all_zero (by omega) (fun t ht => hzeroZ t (by omega))]
             simp [vkAlgLimbsVal],
          hmZ⟩
      rename_i mlI ihI lsI hiLe hlsILen hpreI hbndI htailI hValI hmI
      constructor
      · intro hILt
        have hiLt : iBv.toNat < a.len := by simpa [haLEq] using vkSsi_ult_true hILt
        obtain ⟨waBv, hldA, hwaEq, hwaLt⟩ := vkSsi_bi_load_pre
          (offBv := BitVec.ofNat 64 a.off) (iBv := iBv) hlsILen hstLen hstCap
          (by rw [haOEq]; omega) hpreI (by rw [haOEq]; exact hInA.2.2.2.2.2.1 _ hiLt)
          (fperm% hmI : (VkSsiU64ArrayAt limbsPtr lsI ⋆ _) mlI)
        rw [haOEq] at hwaEq
        have hBaseI : (BitVec.ofNat 64 st.len + iBv).toNat = st.len + iBv.toNat := by
          rw [vkSsi_bv64_add_toNat (by rw [hStLenEq]; unfold vkAlgMaxCount at *; omega), hStLenEq]
        let baseVal := vkAlgLimbsVal ((vkAlgNumSlice st.limbs a).take iBv.toNat) * magB
        dsimp only [wp_let, wp_load, Op.wp, OpCode.wp, lift2, vals, Arg.val]
        refine ⟨waBv, hldA, ?_⟩
        floop_inv
          (inv := fun (carryBv, jBv, ()) mlJ =>
            ∃ ls : List Nat,
              jBv.toNat ≤ b.len ∧ carryBv.toNat < vkAlgLimbBase ∧ ls.length = st.cap ∧
              (∀ t, t < st.len → ls.getD t 0 = st.limbs.getD t 0) ∧
              (∀ t, t < a.len + b.len → ls.getD (st.len + t) 0 < vkAlgLimbBase) ∧
              (∀ t, iBv.toNat + b.len ≤ t → t < a.len + b.len → ls.getD (st.len + t) 0 = 0) ∧
              vkSsiSliceVal ls st.len (a.len + b.len) +
                vkAlgLimbBase ^ (iBv.toNat + jBv.toNat) * carryBv.toNat =
                baseVal + vkAlgLimbBase ^ iBv.toNat * waBv.toNat *
                  vkAlgLimbsVal ((vkAlgNumSlice st.limbs b).take jBv.toNat) ∧
              (array64 arenaPtr
                [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
               (VkSsiU64ArrayAt limbsPtr ls ⋆ (VkSsiNumSlot outPtr ⋆ R))) mlJ)
          (μ := fun (_, jBv, ()) => b.len - jBv.toNat)
        · fjump
          exact ⟨lsI, Nat.zero_le _, by unfold vkAlgLimbBase; decide,
            hlsILen, hpreI, hbndI, htailI,
            by simp [vkAlgLimbsVal, hValI, baseVal], hmI⟩
        rename_i mlJ ihJ lsJ hjLe hcLt hlsJLen hpreJ hbndJ htailJ hValJ hmJ
        constructor
        · intro hJLt
          have hjLt : jBv.toNat < b.len := by simpa [hbLEq] using vkSsi_ult_true hJLt
          obtain ⟨wbBv, hldB, hwbEq, hwbLt⟩ := vkSsi_bi_load_pre
            (offBv := BitVec.ofNat 64 b.off) (iBv := jBv) hlsJLen hstLen hstCap
            (by rw [hbOEq]; omega) hpreJ (by rw [hbOEq]; exact hInB.2.2.2.2.2.1 _ hjLt)
            (fperm% hmJ : (VkSsiU64ArrayAt limbsPtr lsJ ⋆ _) mlJ)
          rw [hbOEq] at hwbEq
          have hldC := vkSsiU64ArrayAt_load (i := st.len + iBv.toNat + jBv.toNat) (by omega)
            (fperm% hmJ : (VkSsiU64ArrayAt limbsPtr lsJ ⋆ _) mlJ)
          have hAddrC := vkSsi_u64_addr_add limbsPtr (BitVec.ofNat 64 st.len + iBv) jBv
            (by rw [hBaseI]; unfold vkAlgMaxCount at *; omega)
          rw [hBaseI] at hAddrC; rw [← hAddrC] at hldC
          have holdLt : lsJ[st.len + iBv.toNat + jBv.toNat]'(by omega) < vkAlgLimbBase := by
            have h1 := hbndJ (iBv.toNat + jBv.toNat) (by omega)
            rwa [show st.len + (iBv.toNat + jBv.toNat) = st.len + iBv.toNat + jBv.toNat by omega,
              vkSsi_limb_getD_eq_getElem (by omega)] at h1
          let oldBv := BitVec.ofNat 64 (lsJ[st.len + iBv.toNat + jBv.toNat]'(by omega))
          have holdToNat : oldBv.toNat = lsJ[st.len + iBv.toNat + jBv.toNat]'(by omega) :=
            vkSsi_bv64_ofNat_toNat (by unfold vkAlgLimbBase at holdLt; omega)
          obtain ⟨hProd64, hAcc64, hCarryNext⟩ := vkSsi_bi_mul_carry_lt hwaLt hwbLt
            (by omega : oldBv.toNat < vkAlgLimbBase) hcLt
          let prodBv := waBv * wbBv
          have hProdEq : prodBv.toNat = waBv.toNat * wbBv.toNat := by
            rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hProd64]
          have hProdLo := vkSsi_bv64_mask32_toNat prodBv
          have hProdHi := vkSsi_bv64_shr32_toNat prodBv
          let accBv := oldBv + (prodBv &&& 0xFFFFFFFF#64) + carryBv
          have hAcc1 : (oldBv + (prodBv &&& 0xFFFFFFFF#64)).toNat =
              oldBv.toNat + (waBv.toNat * wbBv.toNat) % vkAlgLimbBase := by
            rw [vkSsi_bv64_add_toNat (by rw [hProdLo, hProdEq]; omega), hProdLo, hProdEq]
          have hAccEq : accBv.toNat =
              oldBv.toNat + (waBv.toNat * wbBv.toNat) % vkAlgLimbBase + carryBv.toNat := by
            rw [vkSsi_bv64_add_toNat (by rw [hAcc1]; omega), hAcc1]
          have hAccLo := vkSsi_bv64_mask32_toNat accBv
          have hAccHi := vkSsi_bv64_shr32_toNat accBv
          have hLoLt : (accBv &&& 0xFFFFFFFF#64).toNat < vkAlgLimbBase := by
            rw [hAccLo]; exact Nat.mod_lt _ (by unfold vkAlgLimbBase; decide)
          have hCNextVal : ((prodBv >>> 32#64) + (accBv >>> 32#64)).toNat =
              (waBv.toNat * wbBv.toNat) / vkAlgLimbBase + accBv.toNat / vkAlgLimbBase := by
            rw [vkSsi_bv64_add_toNat
              (by rw [hProdHi, hAccHi, hProdEq, hAccEq]; unfold vkAlgLimbBase at *; omega),
              hProdHi, hAccHi, hProdEq]
          have hCNextEq : ((prodBv >>> 32#64) + (accBv >>> 32#64)).toNat < vkAlgLimbBase := by
            rw [hCNextVal, hAccEq]; exact hCarryNext
          obtain ⟨okSt, hmSt⟩ := vkSsiU64ArrayAt_store (i := st.len + iBv.toNat + jBv.toNat)
            (v := (accBv &&& 0xFFFFFFFF#64).toNat) (by omega)
            (by unfold vkAlgLimbBase at hLoLt; omega)
            (fperm% hmJ : (VkSsiU64ArrayAt limbsPtr lsJ ⋆ _) mlJ)
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hmSt
          have hj1 := vkSsi_bv64_add1_toNat (x := jBv) (by unfold vkAlgMaxCount at *; omega)
          dsimp only [wp_let, wp_load, wp_store, wp_jump, Op.wp, OpCode.wp, lift2, vals, Arg.val]
          refine ⟨wbBv, hldB, _, hldC, ?_⟩; rw [hAddrC]
          refine ⟨okSt, ihJ ((prodBv >>> 32#64) + (accBv >>> 32#64), jBv + 1#64, ()) _
            (by dsimp only; omega)
            ⟨lsJ.set (st.len + iBv.toNat + jBv.toNat) (accBv &&& 0xFFFFFFFF#64).toNat,
             by dsimp only; omega, by dsimp only; exact hCNextEq, by simp [hlsJLen],
             fun t ht => by rw [vkSsi_list_getD_set_ne (by omega) (by omega)]; exact hpreJ t ht,
             fun t ht => by
               by_cases hte : st.len + t = st.len + iBv.toNat + jBv.toNat
               · rw [hte, vkSsi_list_getD_set_self (by omega)]; exact hLoLt
               · rw [vkSsi_list_getD_set_ne (by omega) hte]; exact hbndJ t ht,
             fun t ht1 ht2 => by
               rw [vkSsi_list_getD_set_ne (by omega) (by omega)]; exact htailJ t ht1 ht2,
             by
               dsimp only
               rw [hj1, hAccLo, hCNextVal, hAccEq,
                 show st.len + iBv.toNat + jBv.toNat = st.len + (iBv.toNat + jBv.toNat) by omega,
                 show iBv.toNat + (jBv.toNat + 1) = iBv.toNat + jBv.toNat + 1 by omega]
               have hstep := vkSsi_bi_mul_step_val (ls := lsJ) (off := st.len)
                 (len := a.len + b.len) (wa := waBv.toNat) (wb := wbBv.toNat)
                 (old := oldBv.toNat) (carry := carryBv.toNat) (i := iBv.toNat) (j := jBv.toNat)
                 (baseVal := baseVal + vkAlgLimbBase ^ iBv.toNat * waBv.toNat *
                   vkAlgLimbsVal ((vkAlgNumSlice st.limbs b).take jBv.toNat))
                 (by omega) (by omega)
                 (by rw [holdToNat, vkSsi_limb_getD_eq_getElem (by omega)]
                     congr 1; omega) hValJ
               dsimp only at hstep
               unfold vkAlgNumSlice at hstep ⊢
               rw [hstep, vkSsi_numTake_succ (by omega), ← hwbEq, Nat.mul_add, Nat.add_assoc]
               simp only [hjLt, ↓reduceIte],
             fperm% hmSt⟩⟩
        · intro hJGe
          have hjEq : jBv.toNat = b.len := by
            have h := vkSsi_ult_false hJGe; dsimp only [Arg.val] at h; rw [hbLEq] at h; omega
          have hldTop := vkSsiU64ArrayAt_load (i := st.len + iBv.toNat + b.len) (by omega)
            (fperm% hmJ : (VkSsiU64ArrayAt limbsPtr lsJ ⋆ _) mlJ)
          have hAddrTop := vkSsi_u64_addr_add limbsPtr (BitVec.ofNat 64 st.len + iBv)
            (BitVec.ofNat 64 b.len) (by rw [hBaseI, hbLEq]; unfold vkAlgMaxCount at *; omega)
          rw [hBaseI, hbLEq] at hAddrTop; rw [← hAddrTop] at hldTop
          have hTopZero : lsJ[st.len + iBv.toNat + b.len]'(by omega) = 0 := by
            have h1 := htailJ (iBv.toNat + b.len) (Nat.le_refl _) (by omega)
            rwa [show st.len + (iBv.toNat + b.len) = st.len + iBv.toNat + b.len by omega,
              vkSsi_limb_getD_eq_getElem (by omega)] at h1
          rw [hTopZero] at hldTop
          obtain ⟨okSt, hmSt⟩ := vkSsiU64ArrayAt_store (i := st.len + iBv.toNat + b.len)
            (v := carryBv.toNat) (by omega) (by unfold vkAlgLimbBase at hcLt; omega)
            (fperm% hmJ : (VkSsiU64ArrayAt limbsPtr lsJ ⋆ _) mlJ)
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hmSt
          have hi1 := vkSsi_bv64_add1_toNat (x := iBv) (by unfold vkAlgMaxCount at *; omega)
          dsimp only [wp_let, wp_load, wp_store, wp_jump, Op.wp, OpCode.wp, lift2, vals, Arg.val]
          refine ⟨_, hldTop, ?_⟩
          rw [hAddrTop, show (BitVec.ofNat 64 0) + carryBv = carryBv by simp]
          refine ⟨okSt, ihI (iBv + 1#64, ()) _ (by dsimp only; omega)
            ⟨lsJ.set (st.len + iBv.toNat + b.len) carryBv.toNat,
             by dsimp only; omega, by simp [hlsJLen],
             fun t ht => by rw [vkSsi_list_getD_set_ne (by omega) (by omega)]; exact hpreJ t ht,
             fun t ht => by
               by_cases hte : st.len + t = st.len + iBv.toNat + b.len
               · rw [hte, vkSsi_list_getD_set_self (by omega)]; exact hcLt
               · rw [vkSsi_list_getD_set_ne (by omega) hte]; exact hbndJ t ht,
             fun t ht1 ht2 => by
               dsimp only at ht1
               rw [vkSsi_list_getD_set_ne (by omega) (by omega)]; exact htailJ t (by omega) ht2,
             by
               dsimp only
               rw [hi1, show st.len + iBv.toNat + b.len = st.len + (iBv.toNat + b.len) by omega]
               have hSet := vkSsiSliceVal_set_at (ls := lsJ) (off := st.len) (len := a.len + b.len)
                 (k := iBv.toNat + b.len) (v := carryBv.toNat) (by omega) (by omega)
               have hZ0 := htailJ (iBv.toNat + b.len) (Nat.le_refl _) (by omega)
               rw [hZ0, Nat.mul_zero, Nat.add_zero] at hSet
               rw [hjEq, List.take_of_length_le
                 (by rw [vkAlgNumSlice_length hInB.2.1 hInB.2.2.1]; exact Nat.le_refl _)] at hValJ
               rw [hSet, hValJ]
               dsimp only [baseVal]; unfold vkAlgNumSlice
               rw [vkSsi_numTake_succ (by omega), ← hwaEq, Nat.add_mul]
               simp only [hiLt, ↓reduceIte]; rfl,
             fperm% hmSt⟩⟩
      · -- Exit outer i loop: trim & commit
        intro hIGe
        have hiEq : iBv.toNat = a.len := by
          have h := vkSsi_ult_false hIGe; dsimp only [Arg.val] at h; rw [haLEq] at h; omega
        rw [hiEq, List.take_of_length_le
          (by rw [vkAlgNumSlice_length hInA.2.1 hInA.2.2.1]; exact Nat.le_refl _)] at hValI
        let rnBv := BitVec.ofNat 64 a.neg ^^^ BitVec.ofNat 64 b.neg
        have hSignMul : (if rnBv.toNat = 1 then
            -((vkAlgLimbsVal (vkAlgNumSlice st.limbs a) * magB : Nat) : Int)
            else ((vkAlgLimbsVal (vkAlgNumSlice st.limbs a) * magB : Nat) : Int)) =
            vkAlgNumVal st.limbs a * vkAlgNumVal st.limbs b :=
          vkSsi_bi_mul_sign_val a.neg b.neg (vkAlgLimbsVal (vkAlgNumSlice st.limbs a)) magB
            haNeg hbNeg
        exact vkSsi_bi_trim_commit_wp (rnBv := rnBv)
          (initRlBv := BitVec.ofNat 64 a.len + BitVec.ofNat 64 b.len)
          hwf hlsILen (by rw [hNeedEq]; exact hRoom) (vkSsi_xor_le1 haNeg hbNeg) hpreI
          (fun k hk => hbndI k (by rw [hNeedEq] at hk; exact hk))
          (by rw [hNeedEq]; exact hValI) hSignMul hmI
          (fun st' res m' hwf' hext' hInRes hValRes hm' =>
            hQ 1#64 st' m' (Or.inl rfl) hwf' hext'
              (fun _ => ⟨res, hInRes, hValRes, hm'⟩) (fun hc => by cases hc))

#assert_std3 brep_vkssi_bi_add_sub_wp
#assert_std3 brep_vkssi_bi_mul_wp

end LeanQbe.T.Examples.BRep.Proofs
