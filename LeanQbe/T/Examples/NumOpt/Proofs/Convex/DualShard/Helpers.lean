/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.Helpers`: Framing, Validation & `WireShard` Composition (`<= std3`)

Shared zero-duplication pure & separation-logic helpers for all `Proofs/Convex/DualShard/*` leaves:
1. **1-Pass `ValidatedProb` Reconstruction**: `validatedProb_of_meta_and_cols` assembles a full
   `UnifiedProb` + `ValidatedProb ps pb P` from `ValidatedMeta ps pb` plus per-column
   `ValidatedColMeta` and `ValidatedColX` (certified for free by `iv_dot4_and_norm_f64`), plus
   `validatedProb_of_same_layout` for address-independent cross-shard composition.
2. **Cauchy-Schwarz Dot Enclosure Bridge**: `ds_cs_dot_enclose` connecting `DualCtxSound` +
   `iv_dot4_and_norm_f64` / `iv_dot_and_norm_f64` + `bwen_ds_enclose_col` to `dot a θ ∈ [v_lo,v_hi]`
   and `normSq a ≤ cn^2` via `Float64ModelBridge3.iv_dot_norm_fma_enclosure`.
3. **`BwenDsOutMem` & Fixed 400-Byte Work-Buffer Framing**: `bwenDsOutMem_split_tmp`,
   `bwenDsOutOfList_toWords`, `work_ds_fixed_split`, `work_ds_fixed_join`, and 4-column `X` slicing.
4. **Master Multi-Core `WireShard` Composition Theorem (`compose_workers_and_reduce`)**: composes
   `T` independent `BwenDsWorkerWitness`es and one `BwenDsReduceWitness` into `decodeProbWords` +
   `BwenProbOptCertified` (both column-shard `ng = 0` and group-shard modes) via
   `WireShard.unified_weak_duality_of_shards_tol`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers

open Std Std.ExtHashMap LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model

/-! ## Private Arithmetic, List, Framing & Partition Helpers -/

private theorem rat_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem rat_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact rat_add_le h1 (Rat.neg_le_neg h2)

private theorem rat_le_add_one (a : Rat) : a ≤ a + 1 := by
  have h : a + 0 ≤ a + 1 := Rat.add_le_add_left.mpr (by decide)
  rwa [Rat.add_zero] at h

private theorem rat_le_sq_add_one {a : Rat} (ha : 0 ≤ a) : a ≤ ratSq (a + 1) := by
  unfold ratSq; rw [Rat.add_mul, Rat.one_mul]
  have h2 : 0 + (a + 1) ≤ a * (a + 1) + (a + 1) :=
    Rat.add_le_add_right.mpr (Rat.mul_nonneg ha (Rat.le_trans ha (rat_le_add_one a)))
  rw [Rat.zero_add] at h2; exact Rat.le_trans (rat_le_add_one a) h2

private theorem bv64_add_const (p a b c : BitVec 64) (h : a + b = c) : p + a + b = p + c := by
  rw [BitVec.add_assoc, h]

private theorem bv64_mul8_comm (p j n : BitVec 64) :
    p + BitVec.ofNat 64 (8 * (j.toNat * n.toNat)) = p + j * n * 8#64 := by
  rw [BitVec.ofNat_mul, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.mul_comm]
  rfl

private theorem cons_getD_eq_drop {α : Type} (d : α) {ws : List α} {k : Nat}
    (hk : k < ws.length) {tl : List α} (htl : tl = ws.drop (k + 1)) :
    ws.getD k d :: tl = ws.drop k := by
  rw [htl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
      ← List.drop_eq_getElem_cons hk]

private theorem cons4_getD_eq_drop {α : Type} (d : α) {ws : List α} (k : Nat)
    (hk : k + 4 ≤ ws.length) {tl : List α} (htl : tl = ws.drop (k + 4)) :
    ws.getD k d :: ws.getD (k + 1) d :: ws.getD (k + 2) d :: ws.getD (k + 3) d :: tl =
      ws.drop k :=
  cons_getD_eq_drop d (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hk)
    (cons_getD_eq_drop d (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 4) k) hk)
      (cons_getD_eq_drop d (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 4) k) hk)
        (cons_getD_eq_drop d (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) k) hk)
          htl)))

private theorem list_le_drop_len {α : Type} {ws : List α} {a b m : Nat}
    (hm : m ≤ ws.length) (hab : a + b ≤ m) : b ≤ (ws.drop a).length := by
  rw [List.length_drop]; exact Nat.le_sub_of_add_le' (Nat.le_trans hab hm)

private theorem array64_split_drop (p : BitVec 64) (ws : List (BitVec 64))
    (a b m : Nat) (off1 off2 : BitVec 64) (hm : m ≤ ws.length) (hab : a + b ≤ m)
    (hoff : off1 + BitVec.ofNat 64 (8 * b) = off2) :
    array64 (p + off1) (ws.drop a) =
      (array64 (p + off1) ((ws.drop a).take b) ⋆ array64 (p + off2) (ws.drop (a + b))) := by
  rw [array64_split_at _ _ b (list_le_drop_len hm hab), List.drop_drop, BitVec.add_assoc, hoff]

private theorem probMem_col_slice_aux {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {j : BitVec 64} {k : Nat}
    (hm : (ProbMem probPtr ps pb ⋆ R) m) (hxL : pb.xWs.length = ps.n.toNat * ps.p.toNat)
    (hjk : j.toNat + k ≤ ps.p.toNat) :
    ∃ Rx, (array64 (ps.pX + j * ps.n * 8#64)
      ((pb.xWs.drop (j.toNat * ps.n.toNat)).take (k * ps.n.toNat)) ⋆ Rx) m := by
  have hfit : j.toNat * ps.n.toNat + k * ps.n.toNat ≤ pb.xWs.length := by
    rw [hxL, ← Nat.add_mul, Nat.mul_comm ps.n.toNat ps.p.toNat]
    exact Nat.mul_le_mul_right ps.n.toNat hjk
  have hle2 : k * ps.n.toNat ≤ (pb.xWs.drop (j.toNat * ps.n.toNat)).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le' hfit
  unfold ProbMem at hm; simp only [sep_assoc] at hm; rw [sep_comm_l] at hm
  rw [array64_split_at ps.pX pb.xWs (j.toNat * ps.n.toNat) (Nat.le_trans (Nat.le_add_right _ _)
        hfit), bv64_mul8_comm,
      array64_split_at _ (pb.xWs.drop (j.toNat * ps.n.toNat)) (k * ps.n.toNat) hle2,
      sep_assoc, sep_comm_l, sep_assoc] at hm
  exact ⟨_, hm⟩

private theorem bytes64_inj' {xs ys : List (BitVec 64)} (h : bytes64 xs = bytes64 ys) : xs = ys :=
  bytesOf64_inj ((bytesOf_i64_eq_bytes64 xs).trans (h.trans (bytesOf_i64_eq_bytes64 ys).symm))

private theorem bytes64_append' (xs ys : List (BitVec 64)) :
    bytes64 (xs ++ ys) = bytes64 xs ++ bytes64 ys := by
  induction xs with
  | nil => rfl
  | cons w t ih =>
    change Int.toBytes 8 w.toInt ++ bytes64 (t ++ ys) =
      (Int.toBytes 8 w.toInt ++ bytes64 t) ++ bytes64 ys
    rw [ih, List.append_assoc]

private theorem bytes64_drop_take (ws : List (BitVec 64)) (off len : Nat)
    (hfit : off + len ≤ ws.length) :
    ((bytes64 ws).drop (8 * off)).take (8 * len) = bytes64 ((ws.drop off).take len) := by
  have hlenD : (bytes64 (ws.take off)).length = 8 * off := by
    rw [bytes64_length, List.length_take_of_le (Nat.le_trans (Nat.le_add_right off len) hfit)]
  have h1 : ws = ws.take off ++ (ws.drop off).take len ++ ws.drop (off + len) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hb : bytes64 ws =
      bytes64 (ws.take off) ++ bytes64 ((ws.drop off).take len) ++
        bytes64 (ws.drop (off + len)) := by
    conv => lhs; rw [h1]
    rw [bytes64_append', bytes64_append']
  rw [hb, List.append_assoc, List.drop_left' hlenD, List.take_left' (by
    rw [bytes64_length, List.length_take_of_le (by
      rw [List.length_drop]; exact Nat.le_sub_of_add_le' hfit)])]

private theorem bytes64_drop (ws : List (BitVec 64)) (off : Nat) (hfit : off ≤ ws.length) :
    (bytes64 ws).drop (8 * off) = bytes64 (ws.drop off) := by
  have hlenD : (bytes64 (ws.take off)).length = 8 * off := by
    rw [bytes64_length, List.length_take_of_le hfit]
  conv => lhs; rw [(List.take_append_drop off ws).symm, bytes64_append']
  exact List.drop_left' hlenD

private theorem finSum_cast_eq' {a b : Nat} (h : a = b) (f : Fin b → Rat) :
    finSum (fun i : Fin a => f ⟨i.val, h ▸ i.isLt⟩) = finSum f := by
  subst h; rfl

private theorem rangeSum_cast_eq' {a b : Nat} (h : a = b) {l r : Nat}
    (f : Fin a → Rat) (g : Fin b → Rat)
    (hfg : ∀ j : Fin a, f j = g ⟨j.val, h ▸ j.isLt⟩) :
    rangeSum l r f = rangeSum l r g := by
  subst h; unfold rangeSum; exact finSum_congr fun j => by rw [hfg j]

private theorem shardPartition_glue_sum {m T : Nat} (sp : ShardPartition m T)
    (fT : Fin T → Fin m → Rat) (bT : Fin T → Rat)
    (hb : ∀ t : Fin T, rangeSum (sp.start t) (sp.stop t) (fT t) ≤ bT t) :
    finSum (fun i : Fin m => fT (sp.locate i) i) ≤ finSum bT := by
  rw [← sp.sum_eq (fun i => fT (sp.locate i) i)]
  refine finSum_le fun t => ?_
  rw [rangeSum_congr fun i h1 h2 => by rw [← sp.locate_unique i t h1 h2]]; exact hb t

private theorem ds_shard_fit {t T p n len : Nat} (ht : t < T)
    (hlen : len = 3 + 8 * T + p + n) : 3 + 8 * t + 8 ≤ len := by
  have h1 : 8 * (t + 1) ≤ 8 * T := Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt ht)
  rw [Nat.mul_add, Nat.mul_one] at h1
  rw [hlen, Nat.add_assoc 3]
  exact Nat.le_trans (Nat.add_le_add_left h1 3)
    (Nat.le_trans (Nat.le_add_right _ p) (Nat.le_add_right _ n))

private theorem ds_red_shard_off (k : Nat) :
    bwenDsRedHdrBytes + k * bwenDsShardHdrBytes = 8 * (3 + 8 * k) := by
  unfold bwenDsRedHdrBytes bwenDsShardHdrBytes
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm k 64]

private theorem decodeShardHdr_drop_take {ws : List (BitVec 64)} {off : Nat} {sh : ShardHdr}
    (hfit : off + 8 ≤ ws.length) (hdec : decodeShardHdr ((ws.drop off).take 8) = some sh) :
    sh.conjHi = ws.getD (off + 4) 0#64 ∧ sh.regHi = ws.getD (off + 5) 0#64 := by
  have hlen : ((ws.drop off).take 8).length = 8 :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hfit)
  unfold decodeShardHdr at hdec; rw [hlen] at hdec
  simp only [Nat.lt_irrefl 8, ↓reduceIte, Option.some.injEq] at hdec
  rw [← hdec]
  constructor <;> simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
    show (4 : Nat) < 8 by decide, show (5 : Nat) < 8 by decide, ↓reduceIte, List.getElem?_drop]

private theorem psGrp_locate_of_meta {ps : BwenProbStruct} {pb : ProbBufs}
    (hMeta : ValidatedMeta ps pb) {j : Nat} (hj : j < ps.p.toNat) :
    ∃ g : Nat, g < psEffNg ps ∧ psGrpStart ps pb g ≤ j ∧ j < psGrpEnd ps pb g := by
  by_cases h0 : ps.nGroups.toNat = 0
  · refine ⟨0, ?_, ?_, ?_⟩
    · unfold psEffNg; simp only [h0, beq_self_eq_true, ↓reduceIte]; exact Nat.zero_lt_one
    · unfold psGrpStart; simp only [h0, beq_self_eq_true, ↓reduceIte]; exact Nat.zero_le _
    · unfold psGrpEnd; simp only [h0, beq_self_eq_true, ↓reduceIte]; exact hj
  · have hG := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Nat.pos_of_ne_zero h0)
    let spG : ShardPartition ps.p.toNat ps.nGroups.toNat :=
      ⟨fun k => (pb.gPtrWs.getD k.val 0#32).toNat, hG.2.2.2.2.2.2.1,
       hG.2.2.2.2.2.2.2.1, fun g => (hG.2.2.2.2.2.2.2.2 g).1⟩
    have hF : (ps.nGroups.toNat == 0) = false := beq_false_of_ne h0
    refine ⟨(spG.locate ⟨j, hj⟩).val, ?_, ?_, ?_⟩
    · unfold psEffNg; simp only [hF, Bool.false_eq_true, ↓reduceIte]
      exact (spG.locate ⟨j, hj⟩).isLt
    · unfold psGrpStart; simp only [hF, Bool.false_eq_true, ↓reduceIte]
      exact (spG.locate_mem ⟨j, hj⟩).1
    · unfold psGrpEnd; simp only [hF, Bool.false_eq_true, ↓reduceIte]
      exact (spG.locate_mem ⟨j, hj⟩).2

private theorem bwenProb_col_partition_blockConj {P : UnifiedProb} {T : Nat}
    (sp : ShardPartition P.p T) {θ : RVec P.n} {shardC : Fin T → Rat}
    (hng0 : P.ng = 0) (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0)
    (hShards : ∀ t : Fin T,
      ∃ c : Fin P.p → Rat,
        (∀ j : Fin P.p, sp.start t ≤ j.val → j.val < sp.stop t →
          ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
            P.xtVec θ j * z ≤ P.penCoord j z + c j) ∧
        rangeSum (sp.start t) (sp.stop t) c ≤ shardC t) :
    ShardConjBound P θ 0 1 (finSum shardC) := by
  let cT : Fin T → Fin P.p → Rat := fun t => Classical.choose (hShards t)
  have hcSpec : ∀ t : Fin T,
      (∀ j : Fin P.p, sp.start t ≤ j.val → j.val < sp.stop t →
        ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
          P.xtVec θ j * z ≤ P.penCoord j z + cT t j) ∧
      rangeSum (sp.start t) (sp.stop t) (cT t) ≤ shardC t :=
    fun t => Classical.choose_spec (hShards t)
  let cAll : Fin P.p → Rat := fun j => cT (sp.locate j) j
  have hSum : finSum cAll ≤ finSum shardC :=
    shardPartition_glue_sum sp cT shardC fun t => (hcSpec t).2
  have heff : P.effNg = 1 := by
    unfold UnifiedProb.effNg; simp only [hng0, beq_self_eq_true, ↓reduceIte]
  refine ⟨fun _ => finSum shardC, fun g _ _ => ?_, ?_⟩
  · have hv : g.val = 0 := Nat.lt_one_iff.mp (heff ▸ g.isLt)
    have hg0 : P.g0 g = 0 := by
      unfold UnifiedProb.g0; rw [show g.castSucc = ⟨0, Nat.zero_lt_succ _⟩ from Fin.ext hv]
      exact P.hgPtr0
    have hg1 : P.g1 g = P.p := by
      unfold UnifiedProb.g1
      rw [show g.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ from
        Fin.ext (by change g.val + 1 = P.effNg; rw [hv, heff])]
      exact P.hgPtrLast
    have hbb := P.blockConj_bwen g (P.xtVec θ) cAll (hbwen g) fun j _ _ z hlo hhi =>
      (hcSpec (sp.locate j)).1 j (sp.locate_mem j).1 (sp.locate_mem j).2 z hlo hhi
    intro β sg hβ hsg0 hsgSq
    have h1 := hbb β sg hβ hsg0 hsgSq
    rw [show rangeSum (P.g0 g) (P.g1 g) cAll = finSum cAll by rw [hg0, hg1, rangeSum_full]] at h1
    exact Rat.le_trans h1 (Rat.add_le_add_left.mpr hSum)
  · unfold rangeSum
    have h0lt : 0 < P.effNg := heff.symm ▸ Nat.zero_lt_one
    rw [finSum_congr (g := fun g : Fin P.effNg => if g = ⟨0, h0lt⟩ then finSum shardC else 0)
      fun g => by
        have heq : g = ⟨0, h0lt⟩ := Fin.ext (Nat.lt_one_iff.mp (heff ▸ g.isLt))
        simp only [heq, Nat.le_refl, Nat.zero_lt_one, and_self, ↓reduceIte],
      finSum_ite_eq]
    exact Rat.le_refl

private theorem bwenProb_congr_optCertified {P P' : UnifiedProb}
    {hn : P'.n = P.n} {hp : P'.p = P.p} {hng : P'.ng = P.ng}
    (hX : ∀ i j, P'.X i j = P.X ⟨i.val, hn ▸ i.isLt⟩ ⟨j.val, hp ▸ j.isLt⟩)
    (hy : ∀ i, P'.y i = P.y ⟨i.val, hn ▸ i.isLt⟩)
    (hC : ∀ j, P'.lamPos j = P.lamPos ⟨j.val, hp ▸ j.isLt⟩ ∧
      P'.lamNeg j = P.lamNeg ⟨j.val, hp ▸ j.isLt⟩ ∧ P'.rho j = P.rho ⟨j.val, hp ▸ j.isLt⟩ ∧
      P'.lo j = P.lo ⟨j.val, hp ▸ j.isLt⟩ ∧ P'.hi j = P.hi ⟨j.val, hp ▸ j.isLt⟩)
    (hgp : ∀ k, P'.gPtr k = P.gPtr ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩)
    (hgk : ∀ g, P'.gKind g = P.gKind ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩ ∧
      P'.gWeight g = P.gWeight ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩)
    {betaWs thetaWs : List (BitVec 64)} {P_hi D_lo gap_hi : Rat} {sβ : Fin P.effNg → Rat}
    (hcert : BwenProbOptCertified P
      (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ
      (fun i => f64ValRat (thetaWs.getD i.val 0#64)) P_hi D_lo gap_hi) :
    ∃ sβ' : Fin P'.effNg → Rat,
      BwenProbOptCertified P'
        (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ'
        (fun i => f64ValRat (thetaWs.getD i.val 0#64)) P_hi D_lo gap_hi := by
  have heff : P'.effNg = P.effNg := by unfold UnifiedProb.effNg; rw [hng]
  let castG : Fin P'.effNg → Fin P.effNg := fun g => ⟨g.val, heff ▸ g.isLt⟩
  let castG' : Fin P.effNg → Fin P'.effNg := fun g => ⟨g.val, heff.symm ▸ g.isLt⟩
  let castP : Fin P.p → Fin P'.p := fun j => ⟨j.val, hp.symm ▸ j.isLt⟩
  have hg0Eq : ∀ g : Fin P'.effNg, P'.g0 g = P.g0 (castG g) := fun g => hgp g.castSucc
  have hg1Eq : ∀ g : Fin P'.effNg, P'.g1 g = P.g1 (castG g) := fun g => hgp g.succ
  have hbox_iff : ∀ γ : RVec P'.p, P'.BoxFeas γ ↔ P.BoxFeas (fun j => γ (castP j)) := fun γ => by
    constructor <;> intro hb j
    · have h1 := hb (castP j); have hc := hC (castP j); rwa [hc.2.2.2.1, hc.2.2.2.2] at h1
    · have h1 := hb ⟨j.val, hp ▸ j.isLt⟩; have hc := hC j; rwa [hc.2.2.2.1, hc.2.2.2.2]
  have hnb_iff : ∀ (γ : RVec P'.p) (s : Fin P'.effNg → Rat),
      P'.NormBounds γ s ↔
        P.NormBounds (fun j => γ (castP j)) (fun g => s (castG' g)) := fun γ s => by
    have hrs : ∀ g : Fin P'.effNg,
        rangeSum (P'.g0 g) (P'.g1 g) (fun j => ratSq (γ j)) =
          rangeSum (P.g0 (castG g)) (P.g1 (castG g)) (fun j => ratSq (γ (castP j))) := fun g => by
      rw [hg0Eq g, hg1Eq g]; exact rangeSum_cast_eq' hp _ _ fun _ => rfl
    constructor <;> intro hnb g
    · have h1 := hnb (castG' g); exact ⟨h1.1, by rw [← hrs (castG' g)]; exact h1.2⟩
    · have h1 := hnb (castG g); exact ⟨h1.1, by rw [hrs g]; exact h1.2⟩
  have hresEq : ∀ (γ : RVec P'.p) (i : Fin P'.n),
      P'.res γ i = P.res (fun j => γ (castP j)) ⟨i.val, hn ▸ i.isLt⟩ := fun γ i => by
    unfold UnifiedProb.res vecSub UnifiedProb.matVec
    rw [hy i]; congr 1
    rw [finSum_congr (fun j => by rw [hX i j])]
    exact finSum_cast_eq' hp (fun j => P.X ⟨i.val, hn ▸ i.isLt⟩ j * γ (castP j))
  have hobjEq : ∀ (γ : RVec P'.p) (s : Fin P'.effNg → Rat),
      P'.unifiedObj γ s =
        P.unifiedObj (fun j => γ (castP j)) (fun g => s (castG' g)) := fun γ s => by
    unfold UnifiedProb.unifiedObj; congr 1
    · congr 1; unfold normSq
      rw [finSum_congr (fun i => by rw [hresEq γ i])]
      exact finSum_cast_eq' hn (fun i => ratSq (P.res (fun j => γ (castP j)) i))
    · have hbEq : ∀ g : Fin P'.effNg,
          P'.blockPen g γ (s g) =
            P.blockPen (castG g) (fun j => γ (castP j)) (s g) := fun g => by
        unfold UnifiedProb.blockPen
        have hbase : rangeSum (P'.g0 g) (P'.g1 g) (fun j => P'.penCoord j (γ j)) =
            rangeSum (P.g0 (castG g)) (P.g1 (castG g))
              (fun j => P.penCoord j (γ (castP j))) := by
          rw [hg0Eq g, hg1Eq g]
          refine rangeSum_cast_eq' hp _ _ fun j => ?_
          unfold UnifiedProb.penCoord; have hc := hC j; rw [hc.1, hc.2.1, hc.2.2.1]
        have hl1 : rangeSum (P'.g0 g) (P'.g1 g) (fun j => (γ j).abs) =
            rangeSum (P.g0 (castG g)) (P.g1 (castG g)) (fun j => (γ (castP j)).abs) := by
          rw [hg0Eq g, hg1Eq g]; exact rangeSum_cast_eq' hp _ _ fun _ => rfl
        have hkg := hgk g
        dsimp only; rw [hbase, hkg.1, hkg.2]
        cases P.gKind (castG g) <;> first | rfl | (dsimp only; rw [hl1])
      rw [finSum_congr hbEq]
      exact finSum_cast_eq' heff (fun g : Fin P.effNg =>
        P.blockPen g (fun j => γ (castP j)) (s (castG' g)))
  have hnsSub : ∀ γ : RVec P'.p,
      normSq (vecSub (P'.res γ) (fun i => f64ValRat (thetaWs.getD i.val 0#64))) =
        normSq (vecSub (P.res (fun j => γ (castP j)))
          (fun i => f64ValRat (thetaWs.getD i.val 0#64))) := fun γ => by
    unfold normSq vecSub
    rw [finSum_congr (fun i => by rw [hresEq γ i])]
    exact finSum_cast_eq' hn (fun i =>
      ratSq (P.res (fun j => γ (castP j)) i - f64ValRat (thetaWs.getD i.val 0#64)))
  refine ⟨fun g => sβ (castG g), (hbox_iff _).mpr hcert.1, (hnb_iff _ _).mpr hcert.2.1,
    by rw [hobjEq]; exact hcert.2.2.1, hcert.2.2.2.1,
    fun β' s' hβ' hs' => by
      have h1 := hcert.2.2.2.2.1 (fun j => β' (castP j)) (fun g => s' (castG' g))
        ((hbox_iff β').mp hβ') ((hnb_iff β' s').mp hs')
      rw [hobjEq, hobjEq, hnsSub]; exact h1,
    fun βstar sStar hst hsst hmin => by
      rw [hobjEq, hobjEq] at hmin; rw [hnsSub]
      exact hcert.2.2.2.2.2 (fun j => βstar (castP j)) (fun g => sStar (castG' g))
        ((hbox_iff βstar).mp hst) ((hnb_iff βstar sStar).mp hsst) hmin⟩

public section

/-! ## 1. 1-Pass `ValidatedProb` Reconstruction & Layout Transfer -/

theorem psEffNg_eq_of_val {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) : psEffNg ps = P.effNg := by
  unfold psEffNg UnifiedProb.effNg; rw [hVal.2.2.1]

theorem psGrpStart_eq_of_val {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (g : Fin P.effNg) :
    psGrpStart ps pb g.val = P.g0 g := by
  unfold psGrpStart UnifiedProb.g0
  have hng := hVal.2.2.1
  by_cases h0 : P.ng = 0
  · have hps0 : (ps.nGroups.toNat == 0) = true := by rw [hng, h0]; rfl
    have heff : P.effNg = 1 := by
      unfold UnifiedProb.effNg; simp only [h0, beq_self_eq_true, ↓reduceIte]
    simp only [hps0, ↓reduceIte]
    rw [show g.castSucc = ⟨0, Nat.zero_lt_succ _⟩ from
      Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq g.isLt heff)), P.hgPtr0]
  · have hpsF : (ps.nGroups.toNat == 0) = false := beq_false_of_ne (fun h => h0 (hng.symm.trans h))
    simp only [hpsF, Bool.false_eq_true, ↓reduceIte]
    exact (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.pos_of_ne_zero h0)).1 g.castSucc

theorem psGrpEnd_eq_of_val {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (g : Fin P.effNg) :
    psGrpEnd ps pb g.val = P.g1 g := by
  unfold psGrpEnd UnifiedProb.g1
  have hng := hVal.2.2.1
  by_cases h0 : P.ng = 0
  · have hps0 : (ps.nGroups.toNat == 0) = true := by rw [hng, h0]; rfl
    have heff : P.effNg = 1 := by
      unfold UnifiedProb.effNg; simp only [h0, beq_self_eq_true, ↓reduceIte]
    have hg0 : g.val = 0 := Nat.lt_one_iff.mp (heff ▸ g.isLt)
    simp only [hps0, ↓reduceIte, hVal.2.1]
    rw [show g.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ from
      Fin.ext (by change g.val + 1 = P.effNg; rw [hg0, heff]), P.hgPtrLast]
  · have hpsF : (ps.nGroups.toNat == 0) = false := beq_false_of_ne (fun h => h0 (hng.symm.trans h))
    simp only [hpsF, Bool.false_eq_true, ↓reduceIte]
    exact (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.pos_of_ne_zero h0)).1 g.succ

theorem psGrp_bounds_of_meta {ps : BwenProbStruct} {pb : ProbBufs}
    (hMeta : ValidatedMeta ps pb) {g : Nat} (hg : g < psEffNg ps) :
    psGrpStart ps pb g < psGrpEnd ps pb g ∧ psGrpEnd ps pb g ≤ ps.p.toNat := by
  unfold psGrpStart psGrpEnd; unfold psEffNg at hg
  by_cases h0 : ps.nGroups.toNat = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    exact ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hMeta.2.2.1, Nat.le_refl _⟩
  · have hF : (ps.nGroups.toNat == 0) = false := beq_false_of_ne h0
    simp only [hF, Bool.false_eq_true, ↓reduceIte] at hg ⊢
    have h := (hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (Nat.pos_of_ne_zero h0)).2.2.2.2.2.2.2.2 ⟨g, hg⟩
    exact ⟨h.1, h.2.1⟩

/-- **1-Pass `ValidatedProb` Assembly (`<= std3`):**
Combines `O(n + ng)` `ValidatedMeta` with per-column `ValidatedColMeta` and `ValidatedColX`
(certified across `[0, p)` by 1-pass `iv_dot4_and_norm_f64` shards) into a complete
`UnifiedProb` and `ValidatedProb ps pb P`! -/
theorem validatedProb_of_meta_and_cols {ps : BwenProbStruct} {pb : ProbBufs}
    (hMeta : ValidatedMeta ps pb)
    (hCols : ∀ j : Nat, j < ps.p.toNat → ValidatedColMeta pb j ∧ ValidatedColX pb ps.n.toNat j) :
    ∃ P : UnifiedProb, ValidatedProb ps pb P := by
  let n := ps.n.toNat; let p := ps.p.toNat; let ng := ps.nGroups.toNat
  have hG := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let loFn : Fin p → Option Rat := fun j => Classical.choose (hCols j.val j.isLt).1.2.2.2.2.2.2
  let hiFn : Fin p → Option Rat := fun j =>
    Classical.choose (Classical.choose_spec (hCols j.val j.isLt).1.2.2.2.2.2.2)
  have hloHi : ∀ j : Fin p,
      decodeLoBound (pb.loWs.getD j.val 0#64) = some (loFn j) ∧
      decodeHiBound (pb.hiWs.getD j.val 0#64) = some (hiFn j) ∧
      optBoundLe (loFn j) (hiFn j) = true := fun j =>
    Classical.choose_spec (Classical.choose_spec (hCols j.val j.isLt).1.2.2.2.2.2.2)
  let eff := if ng == 0 then 1 else ng
  let gPtrFn : Fin (eff + 1) → Nat := fun k =>
    if ng == 0 then (if k.val == 0 then 0 else p) else (pb.gPtrWs.getD k.val 0#32).toNat
  let gKindFn : Fin eff → BlockKind := fun g =>
    if ng == 0 then .bwen else (decodeBlockKind (pb.gKindWs.getD g.val 0#32).toNat).getD .bwen
  let gWFn : Fin eff → Rat := fun g => if ng == 0 then 0 else f64ValRat (pb.gWws.getD g.val 0#64)
  have hEffOfNe : ng ≠ 0 → eff = ng := fun h0 => by
    dsimp only [eff]; simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
  have hgPtr0 : gPtrFn ⟨0, Nat.zero_lt_succ _⟩ = 0 := by
    dsimp only [gPtrFn]
    by_cases h0 : ng = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      exact (hG (Nat.pos_of_ne_zero h0)).2.2.2.2.2.2.1
  have hgPtrLast : gPtrFn ⟨eff, Nat.lt_succ_self _⟩ = p := by
    dsimp only [gPtrFn, eff]
    by_cases h0 : ng = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]; rfl
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      exact (hG (Nat.pos_of_ne_zero h0)).2.2.2.2.2.2.2.1
  have hgPtrMono : ∀ g : Fin eff, gPtrFn g.castSucc < gPtrFn g.succ := fun g => by
    dsimp only [gPtrFn]
    by_cases h0 : ng = 0
    · have heff : eff = 1 := by dsimp only [eff]; simp only [h0, beq_self_eq_true, ↓reduceIte]
      have hg0 : g.val = 0 := Nat.lt_one_iff.mp (heff ▸ g.isLt)
      simp only [h0, beq_self_eq_true, ↓reduceIte]
      change (if g.val == 0 then 0 else p) < (if g.val + 1 == 0 then 0 else p)
      rw [hg0]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one hMeta.2.2.1
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      exact ((hG (Nat.pos_of_ne_zero h0)).2.2.2.2.2.2.2.2
        ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (hEffOfNe h0)⟩).1
  have hgWeight : ∀ g : Fin eff, 0 ≤ gWFn g := fun g => by
    dsimp only [gWFn]
    by_cases h0 : ng = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]; exact Rat.le_refl
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      exact ((hG (Nat.pos_of_ne_zero h0)).2.2.2.2.2.2.2.2
        ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (hEffOfNe h0)⟩).2.2.2.2
  let P : UnifiedProb := {
    n := n, p := p, ng := ng
    hn := ⟨hMeta.1, hMeta.2.1⟩, hp := ⟨hMeta.2.2.1, hMeta.2.2.2.1⟩, hng := hMeta.2.2.2.2.1
    X := fun i j => f64ValRat (pb.xWs.getD (j.val * n + i.val) 0#64)
    y := fun i => f64ValRat (pb.yWs.getD i.val 0#64)
    lamPos := fun j => f64ValRat (pb.lpWs.getD j.val 0#64)
    lamNeg := fun j => f64ValRat (pb.lnWs.getD j.val 0#64)
    rho := fun j => f64ValRat (pb.rhoWs.getD j.val 0#64)
    lo := loFn, hi := hiFn
    hlamPos := fun j => (hCols j.val j.isLt).1.2.1
    hlamNeg := fun j => (hCols j.val j.isLt).1.2.2.2.1
    hrho := fun j => (hCols j.val j.isLt).1.2.2.2.2.2.1
    hbox := fun j => (hloHi j).2.2
    gPtr := gPtrFn, gKind := gKindFn, gWeight := gWFn
    hgPtr0 := hgPtr0, hgPtrLast := hgPtrLast, hgPtrMono := hgPtrMono, hgWeight := hgWeight
  }
  refine ⟨P, rfl, rfl, rfl,
    hMeta.2.2.2.2.2.1, hMeta.2.2.2.2.2.2.1, hMeta.2.2.2.2.2.2.2.1, hMeta.2.2.2.2.2.2.2.2.1,
    hMeta.2.2.2.2.2.2.2.2.2.1, hMeta.2.2.2.2.2.2.2.2.2.2.1, hMeta.2.2.2.2.2.2.2.2.2.2.2.1,
    fun hpos => ⟨(hG hpos).1, (hG hpos).2.1, (hG hpos).2.2.1⟩,
    hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1, hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun hpos => ⟨(hG hpos).2.2.2.1, (hG hpos).2.2.2.2.1, (hG hpos).2.2.2.2.2.1⟩,
    fun i j => ⟨(hCols j.val j.isLt).2 i, rfl⟩,
    fun i => ⟨hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i, rfl⟩,
    fun j => ⟨(hCols j.val j.isLt).1.1, rfl, (hCols j.val j.isLt).1.2.2.1, rfl,
      (hCols j.val j.isLt).1.2.2.2.2.1, rfl, (hloHi j).1, (hloHi j).2.1⟩,
    fun hpos => ?_, fun h0 => ?_⟩
  · change ng > 0 at hpos
    have hF : (ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
    refine ⟨fun k => by
        change _ = gPtrFn k; dsimp only [gPtrFn]; simp only [hF, Bool.false_eq_true, ↓reduceIte],
      fun g => ?_⟩
    have hall := (hG hpos).2.2.2.2.2.2.2.2
      ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (hEffOfNe (Nat.ne_of_gt hpos))⟩
    have hsome := hall.2.2.1
    cases hdk : decodeBlockKind (pb.gKindWs.getD g.val 0#32).toNat with
    | none => rw [hdk] at hsome; cases hsome
    | some bk =>
      refine ⟨?_, hall.2.2.2.1, by
        change _ = gWFn g; dsimp only [gWFn]; simp only [hF, Bool.false_eq_true, ↓reduceIte]⟩
      change some bk = some (gKindFn g)
      dsimp only [gKindFn]; simp only [hF, Bool.false_eq_true, ↓reduceIte, hdk]; rfl
  · change ng = 0 at h0
    refine ⟨hgPtr0, hgPtrLast, fun g =>
      ⟨by change gKindFn g = .bwen; dsimp only [gKindFn]; simp only [h0, beq_self_eq_true,
            ↓reduceIte],
       by change gWFn g = 0; dsimp only [gWFn]; simp only [h0, beq_self_eq_true, ↓reduceIte]⟩⟩

/-- Two `ParsedProbLayout`s for the same `BWN1` word list `pws` share identical dimensions and
backing word buffers regardless of virtual base address `ptr1` vs `ptr2`. -/
theorem parsedProbLayout_same_words {ptr1 ptr2 : BitVec 64} {pws : List (BitVec 64)}
    {ps1 ps2 : BwenProbStruct} {pb1 pb2 : ProbBufs}
    (h1 : ParsedProbLayout ptr1 pws ps1 pb1) (h2 : ParsedProbLayout ptr2 pws ps2 pb2) :
    ps1.n = ps2.n ∧ ps1.p = ps2.p ∧ ps1.nGroups = ps2.nGroups ∧
    pb1.xWs = pb2.xWs ∧ pb1.yWs = pb2.yWs ∧ pb1.lpWs = pb2.lpWs ∧
    pb1.lnWs = pb2.lnWs ∧ pb1.rhoWs = pb2.rhoWs ∧ pb1.loWs = pb2.loWs ∧
    pb1.hiWs = pb2.hiWs ∧
    (ps1.nGroups.toNat > 0 →
      pb1.gPtrWs = pb2.gPtrWs ∧ pb1.gKindWs = pb2.gKindWs ∧ pb1.gWws = pb2.gWws) := by
  have hnE : ps1.n = ps2.n := h1.2.2.2.2.1.trans h2.2.2.2.2.1.symm
  have hpE : ps1.p = ps2.p := h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1.symm
  have hngE : ps1.nGroups = ps2.nGroups := h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1.symm
  refine ⟨hnE, hpE, hngE,
    by rw [h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnE, hpE],
    by rw [h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnE, hpE],
    by rw [h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnE, hpE],
    by rw [h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnE, hpE],
    by rw [h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnE, hpE],
    by rw [h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnE, hpE],
    by rw [h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnE, hpE],
    fun hpos => ?_⟩
  have hg1 := h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpos
  have hg2 := h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hngE ▸ hpos)
  rw [hg1.2.2.2.1, hg2.2.2.2.1, hg1.2.2.2.2.1, hg2.2.2.2.2.1,
      hg1.2.2.2.2.2, hg2.2.2.2.2.2, hnE, hpE, hngE]
  exact ⟨rfl, rfl, rfl⟩

/-- Transfer `ValidatedProb` between two `ParsedProbLayout`s of the same `BWN1` word list `pws`
at possibly different virtual addresses (`ptr1` vs `ptr2`). -/
theorem validatedProb_of_same_layout {ptr1 ptr2 : BitVec 64} {pws : List (BitVec 64)}
    {ps1 ps2 : BwenProbStruct} {pb1 pb2 : ProbBufs} {P : UnifiedProb}
    (h1 : ParsedProbLayout ptr1 pws ps1 pb1) (hMeta1 : ValidatedMeta ps1 pb1)
    (h2 : ParsedProbLayout ptr2 pws ps2 pb2) (hVal2 : ValidatedProb ps2 pb2 P) :
    ValidatedProb ps1 pb1 P := by
  have hSW := parsedProbLayout_same_words h1 h2
  have hpos1Of : P.ng > 0 → ps1.nGroups.toNat > 0 := fun hpos => by
    rw [hSW.2.2.1, hVal2.2.2.1]; exact hpos
  refine ⟨hSW.1 ▸ hVal2.1, hSW.2.1 ▸ hVal2.2.1, hSW.2.2.1 ▸ hVal2.2.2.1,
    hMeta1.2.2.2.2.2.1, hMeta1.2.2.2.2.2.2.1, hMeta1.2.2.2.2.2.2.2.1, hMeta1.2.2.2.2.2.2.2.2.1,
    hMeta1.2.2.2.2.2.2.2.2.2.1, hMeta1.2.2.2.2.2.2.2.2.2.2.1, hMeta1.2.2.2.2.2.2.2.2.2.2.2.1,
    fun hpos =>
      let hg := hMeta1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hpos1Of hpos)
      ⟨hg.1, hg.2.1, hg.2.2.1⟩,
    hSW.2.2.2.1 ▸ hVal2.2.2.2.2.2.2.2.2.2.2.2.1,
    hSW.2.2.2.2.1 ▸ hVal2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hSW.2.2.2.2.2.1 ▸ hVal2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hSW.2.2.2.2.2.2.1 ▸ hVal2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hSW.2.2.2.2.2.2.2.1 ▸ hVal2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hSW.2.2.2.2.2.2.2.2.1 ▸ hVal2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hSW.2.2.2.2.2.2.2.2.2.1 ▸ hVal2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun hpos => by
      have hgE := hSW.2.2.2.2.2.2.2.2.2.2 (hpos1Of hpos)
      rw [hgE.1, hgE.2.1, hgE.2.2]; exact hVal2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpos,
    fun i j => hSW.2.2.2.1 ▸ hVal2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j,
    fun i => hSW.2.2.2.2.1 ▸ hVal2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i,
    fun j => by
      rw [hSW.2.2.2.2.2.1, hSW.2.2.2.2.2.2.1, hSW.2.2.2.2.2.2.2.1,
          hSW.2.2.2.2.2.2.2.2.1, hSW.2.2.2.2.2.2.2.2.2.1]
      exact hVal2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j,
    fun hpos => by
      have hgE := hSW.2.2.2.2.2.2.2.2.2.2 (hpos1Of hpos)
      rw [hgE.1, hgE.2.1, hgE.2.2]; exact hVal2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpos,
    hVal2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Transfer `ValidatedColX` between two `ParsedProbLayout`s of the same `BWN1` word list `pws`. -/
theorem validatedColX_of_same_layout {ptr1 ptr2 : BitVec 64} {pws : List (BitVec 64)}
    {ps1 ps2 : BwenProbStruct} {pb1 pb2 : ProbBufs} {j : Nat}
    (h1 : ParsedProbLayout ptr1 pws ps1 pb1) (h2 : ParsedProbLayout ptr2 pws ps2 pb2)
    (hx : ValidatedColX pb1 ps1.n.toNat j) : ValidatedColX pb2 ps2.n.toNat j := by
  have hSW := parsedProbLayout_same_words h1 h2
  intro i; have h1' := hx ⟨i.val, by rw [hSW.1]; exact i.isLt⟩
  simpa only [hSW.2.2.2.1, hSW.1] using h1'

theorem validatedColMeta_of_same_layout {ptr1 ptr2 : BitVec 64} {pws : List (BitVec 64)}
    {ps1 ps2 : BwenProbStruct} {pb1 pb2 : ProbBufs} {j : Nat}
    (h1 : ParsedProbLayout ptr1 pws ps1 pb1) (h2 : ParsedProbLayout ptr2 pws ps2 pb2)
    (hc : ValidatedColMeta pb1 j) : ValidatedColMeta pb2 j := by
  have hSW := parsedProbLayout_same_words h1 h2
  unfold ValidatedColMeta at hc ⊢
  rw [← hSW.2.2.2.2.2.1, ← hSW.2.2.2.2.2.2.1, ← hSW.2.2.2.2.2.2.2.1,
      ← hSW.2.2.2.2.2.2.2.2.1, ← hSW.2.2.2.2.2.2.2.2.2.1]
  exact hc

/-! ## 2. Cauchy-Schwarz Dot & Norm Enclosure Bridge -/

/-- Combines `DualCtxSound` + `iv_dot4_and_norm_f64`/`iv_dot_and_norm_f64` error bounds +
`bwen_ds_enclose_col` output to certify `dot a θ ∈ [vLo, vHi]` via
`CheckerHelpers.norm_dot_enclosure_of_ctx`! -/
theorem ds_cs_dot_enclose {n : Nat} {thetaWs : List (BitVec 64)} {out : BwenDsOutStruct}
    {a : RVec n} {s a2 cn vLo vHi errHi : BitVec 64}
    (hCtx : DualCtxSound n thetaWs out)
    (hcnF : f64IsFinite cn = true) (hcnNN : 0 ≤ f64ValRat cn)
    (hS : ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat s - dot a (fun i => f64ValRat (thetaWs.getD i.val 0#64))).abs ≤
        (ratPow (1 + u64) d - 1) *
          finSum (fun i => (a i * f64ValRat (thetaWs.getD i.val 0#64)).abs) + c_eta * eta64)
    (hX : ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat a2 - normSq a).abs ≤ (ratPow (1 + u64) d - 1) * normSq a + c_eta * eta64)
    (hcaSq : f64ValRat out.inv_1mc_hi * (f64ValRat a2 + f64ValRat out.eta_n) ≤
      ratSq (f64ValRat cn))
    (herrLe : f64ValRat out.ct_hi * f64ValRat cn + f64ValRat out.eta_n ≤ f64ValRat errHi)
    (hvLoLe : f64ValRat vLo ≤ f64ValRat s - f64ValRat errHi)
    (hvHiGe : f64ValRat s + f64ValRat errHi ≤ f64ValRat vHi) :
    let θ : RVec n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
    f64ValRat vLo ≤ dot a θ ∧ dot a θ ≤ f64ValRat vHi := by
  rcases hCtx.2.2.2.2.2.2.2.2 with ⟨tau_hi, nu_hi, denom_lo, coeff_hi, one_m_c_lo, hT⟩
  exact norm_dot_enclosure_of_ctx
    ⟨nu_hi, denom_lo, coeff_hi, one_m_c_lo, tau_hi,
     hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.1,
     hT.2.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.2.1,
     hCtx.2.2.2.1, hT.2.1, hT.2.2.1, hT.2.2.2.2.2.2.2.2.2.2.2, hCtx.2.2.2.2.2.1⟩
    hS hX ⟨cn, hcnF, hcnNN, hcaSq, herrLe⟩ hvLoLe hvHiGe

/-! ## 3. `BwenDsOutMem` & Fixed 400-Byte Work-Buffer Framing Helpers -/

theorem bwenDsOutMem_split_tmp (p : BitVec 64) (s : BwenDsOutStruct) :
    BwenDsOutMem p s =
      (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
        (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
         array64 (p + 48#64)
           [s.inv_1mc_hi, s.ct_hi, s.eta_n, s.partial_conj_hi, s.partial_reg_hi,
            s.pS4, s.pA2_4, s.pCacheVlo, s.pCacheVhi, s.pCacheCn,
            s.pScreenOut, s.screenBase, s.certified, s.screenedCount, s.errCode])) := by
  unfold BwenDsOutMem
  rw [array64_split_at p s.toWords 4 (by rw [bwenDsOutStruct_toWords_length]; decide),
      array64_split_add p (s.toWords.drop 4) 4 2
        (by rw [List.length_drop, bwenDsOutStruct_toWords_length]; decide)]
  change (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
      ((cell64 (p + 32#64) s.tmp_lo ⋆ (cell64 (p + 32#64 + 8#64) s.tmp_hi ⋆ emp)) ⋆
       array64 (p + 48#64) _)) = _
  rw [bv64_add_const p 32#64 8#64 40#64 rfl, sep_emp]; exact sep_comm_l _ _ _

def bwenProbOfListDs (ws : List (BitVec 64)) : BwenProbStruct :=
  ⟨ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
   ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64,
   ws.getD 8 0#64, ws.getD 9 0#64, ws.getD 10 0#64, ws.getD 11 0#64, ws.getD 12 0#64⟩

theorem bwenProbOfListDs_toWords {ws : List (BitVec 64)} (h : ws.length = 13) :
    (bwenProbOfListDs ws).toWords = ws :=
  cons4_getD_eq_drop 0#64 0 (h ▸ by decide) (cons4_getD_eq_drop 0#64 4 (h ▸ by decide)
    (cons4_getD_eq_drop 0#64 8 (h ▸ by decide)
      (cons_getD_eq_drop 0#64 (h ▸ by decide) (List.drop_of_length_le (h ▸ Nat.le_refl 13)).symm)))

def bwenDsOutOfList (ws : List (BitVec 64)) : BwenDsOutStruct :=
  ⟨ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
   ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64,
   ws.getD 8 0#64, ws.getD 9 0#64, ws.getD 10 0#64, ws.getD 11 0#64,
   ws.getD 12 0#64, ws.getD 13 0#64, ws.getD 14 0#64, ws.getD 15 0#64,
   ws.getD 16 0#64, ws.getD 17 0#64, ws.getD 18 0#64, ws.getD 19 0#64,
   ws.getD 20 0#64⟩

theorem bwenDsOutOfList_toWords {ws : List (BitVec 64)} (h : ws.length = 21) :
    (bwenDsOutOfList ws).toWords = ws :=
  cons4_getD_eq_drop 0#64 0 (h ▸ by decide) (cons4_getD_eq_drop 0#64 4 (h ▸ by decide)
    (cons4_getD_eq_drop 0#64 8 (h ▸ by decide) (cons4_getD_eq_drop 0#64 12 (h ▸ by decide)
      (cons4_getD_eq_drop 0#64 16 (h ▸ by decide)
        (cons_getD_eq_drop 0#64 (h ▸ by decide)
          (List.drop_of_length_le (h ▸ Nat.le_refl 21)).symm)))))

/-- Carves the fixed 400-byte `DualShard` work prefix (`hdr[8], prob[13], out[21], s4[4], a2_4[4]`)
plus remaining tail words from an 8-aligned `array64 workPtr ws` (`ws.length ≥ 50`). -/
theorem work_ds_fixed_split (workPtr : BitVec 64) (ws : List (BitVec 64)) (h50 : 50 ≤ ws.length) :
    array64 workPtr ws =
      (array64 workPtr (ws.take 8) ⋆
       BwenProbMem (workPtr + 64#64) (bwenProbOfListDs ((ws.drop 8).take 13)) ⋆
       BwenDsOutMem (workPtr + 168#64) (bwenDsOutOfList ((ws.drop 21).take 21)) ⋆
       array64 (workPtr + 336#64) ((ws.drop 42).take 4) ⋆
       array64 (workPtr + 368#64) ((ws.drop 46).take 4) ⋆
       array64 (workPtr + 400#64) (ws.drop 50)) := by
  unfold BwenProbMem BwenDsOutMem
  rw [bwenProbOfListDs_toWords (List.length_take_of_le (list_le_drop_len h50 (by decide))),
      bwenDsOutOfList_toWords (List.length_take_of_le (list_le_drop_len h50 (by decide))),
      array64_split_at workPtr ws 8 (Nat.le_trans (by decide) h50)]
  change _ ⋆ array64 (workPtr + 64#64) (ws.drop 8) = _
  rw [array64_split_drop workPtr ws 8 13 50 64#64 168#64 h50 (by decide) rfl,
      array64_split_drop workPtr ws 21 21 50 168#64 336#64 h50 (by decide) rfl,
      array64_split_drop workPtr ws 42 4 50 336#64 368#64 h50 (by decide) rfl,
      array64_split_drop workPtr ws 46 4 50 368#64 400#64 h50 (by decide) rfl]
  simp only [sep_assoc]

theorem work_ds_fixed_join (workPtr : BitVec 64)
    (hdrWs s4Ws a2Ws tailWs : List (BitVec 64))
    (ps : BwenProbStruct) (out : BwenDsOutStruct)
    (hh : hdrWs.length = 8) (hs4 : s4Ws.length = 4) (ha2 : a2Ws.length = 4) :
    (array64 workPtr hdrWs ⋆
     BwenProbMem (workPtr + 64#64) ps ⋆
     BwenDsOutMem (workPtr + 168#64) out ⋆
     array64 (workPtr + 336#64) s4Ws ⋆
     array64 (workPtr + 368#64) a2Ws ⋆
     array64 (workPtr + 400#64) tailWs) =
    array64 workPtr (hdrWs ++ ps.toWords ++ out.toWords ++ s4Ws ++ a2Ws ++ tailWs) := by
  unfold BwenProbMem BwenDsOutMem; simp only [List.append_assoc]
  rw [array64_append workPtr hdrWs _, hh,
      show workPtr + BitVec.ofNat 64 (8 * 8) = workPtr + 64#64 from rfl,
      array64_append (workPtr + 64#64) ps.toWords _, bwenProbStruct_toWords_length,
      bv64_add_const workPtr 64#64 _ 168#64 rfl,
      array64_append (workPtr + 168#64) out.toWords _, bwenDsOutStruct_toWords_length,
      bv64_add_const workPtr 168#64 _ 336#64 rfl,
      array64_append (workPtr + 336#64) s4Ws _, hs4, bv64_add_const workPtr 336#64 _ 368#64 rfl,
      array64_append (workPtr + 368#64) a2Ws _, ha2, bv64_add_const workPtr 368#64 _ 400#64 rfl]
  simp only [sep_assoc]

/-- Split a 4-column contiguous `X` block `[j*n .. (j+4)*n)` out of `ProbMem`. -/
theorem probMem_col4_slice {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {j : BitVec 64}
    (hm : (ProbMem probPtr ps pb ⋆ R) m) (hMeta : ValidatedMeta ps pb)
    (hj4 : j.toNat + 4 ≤ ps.p.toNat) :
    ∃ Rx, (array64 (ps.pX + j * ps.n * 8#64)
      ((pb.xWs.drop (j.toNat * ps.n.toNat)).take (4 * ps.n.toNat)) ⋆ Rx) m :=
  probMem_col_slice_aux hm hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1 hj4

/-- Split a 1-column slice `[j*n .. (j+1)*n)` out of `ProbMem` from `ValidatedMeta` alone. -/
theorem probMem_col1_slice_meta {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {j : BitVec 64}
    (hm : (ProbMem probPtr ps pb ⋆ R) m) (hMeta : ValidatedMeta ps pb)
    (hj : j.toNat < ps.p.toNat) :
    ∃ Rx, (array64 (ps.pX + j * ps.n * 8#64)
      ((pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat) ⋆ Rx) m := by
  have h := probMem_col_slice_aux (k := 1) hm
    hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.succ_le_of_lt hj)
  rwa [Nat.one_mul] at h

/-! ## 4. Master Multi-Core `WireShard` Composition (`compose_workers_and_reduce`, `<= std3`) -/

private theorem psGrp_eq_of_same_layout {ptr1 ptr2 : BitVec 64} {pws : List (BitVec 64)}
    {ps1 ps2 : BwenProbStruct} {pb1 pb2 : ProbBufs}
    (h1 : ParsedProbLayout ptr1 pws ps1 pb1) (h2 : ParsedProbLayout ptr2 pws ps2 pb2) (g : Nat) :
    psGrpStart ps1 pb1 g = psGrpStart ps2 pb2 g ∧ psGrpEnd ps1 pb1 g = psGrpEnd ps2 pb2 g := by
  have hSW := parsedProbLayout_same_words h1 h2
  unfold psGrpStart psGrpEnd; rw [hSW.2.2.1, hSW.2.1]
  by_cases h0 : ps2.nGroups.toNat = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, and_self]
  · have hgp := (hSW.2.2.2.2.2.2.2.2.2.2
      ((congrArg BitVec.toNat hSW.2.2.1).symm ▸ Nat.pos_of_ne_zero h0)).1
    simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, hgp, and_self]

/-- **Master Multi-Core `WireShard` Soundness Composition (`compose_workers_and_reduce`,
`<= std3`):**
Composes one `BwenDsReduceWitness` with `T` independent `BwenDsWorkerWitness`es (whose 64-byte
headers appear verbatim in `red_buf` and whose `(beta, theta)` slices match `red_buf`) to prove:
1. `decodeProbWords pws = some P` (1-pass distributed validation across all `T` shards — ZERO
   separate `bwen_validate_prob` scan of `X`!);
2. Full `BwenProbOptCertified P β sβ θ P_hi D_lo gap_hi` AND `gap_hi ≤ tol` via
   `WireShard.unified_weak_duality_of_shards_tol`! -/
theorem compose_workers_and_reduce {pb rbRed wbRed' : List UInt8} {T : Nat}
    {rbW wbW' : Fin T → List UInt8}
    (hRed : BwenDsReduceWitness pb rbRed wbRed')
    (hT : ∃ rwsRed : List (BitVec 64), bytes64 rwsRed = rbRed ∧ (rwsRed.getD 1 0#64).toNat = T)
    (hWorkers : ∀ t : Fin T, BwenDsWorkerWitness pb (rbW t) (wbW' t))
    (hHdrMatch : ∀ t : Fin T,
      (wbW' t).take bwenDsShardHdrBytes =
        (rbRed.drop (bwenDsRedHdrBytes + t.val * bwenDsShardHdrBytes)).take bwenDsShardHdrBytes)
    (hVecMatch : ∀ t : Fin T,
      (rbW t).drop bwenDsReqHdrBytes =
        rbRed.drop (bwenDsRedHdrBytes + T * bwenDsShardHdrBytes)) :
    ∃ (pws rwsRed ows : List (BitVec 64)) (P : UnifiedProb) (hdr : OutHdr),
      bytes64 pws = pb ∧
      decodeProbWords pws = some P ∧
      bytes64 rwsRed = rbRed ∧
      bytes64 ows = wbRed'.take bwenOutHdrBytes ∧
      decodeOutHdr ows = some hdr ∧
      hdr.status = 1#64 ∧ hdr.errCode = bwenErrOk ∧
      let betaOff := 3 + 8 * T
      let betaWs := (rwsRed.drop betaOff).take P.p
      let thetaWs := (rwsRed.drop (betaOff + P.p)).take P.n
      let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      ∃ sβ : Fin P.effNg → Rat,
        BwenProbOptCertified P β sβ θ
          (f64ValRat hdr.P_hi) (f64ValRat hdr.D_lo) (f64ValRat hdr.gap_hi) ∧
        f64ValRat hdr.gap_hi ≤ f64ValRat (rwsRed.getD 0 0#64) ∧
        UnifiedCertWitness P betaWs (rwsRed.getD 0 0#64) hdr.D_lo hdr.P_hi hdr.gap_hi := by
  rcases hRed with ⟨pws, rwsRed, ows, ptrR, psR, pbR, hdr, hR⟩
  rcases hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with
    ⟨sp, omHi, regHi, fitHi, dualFitLo, hSp⟩
  have hpB := hR.1; have hrB := hR.2.1
  have hLayR := hR.2.2.2.2.1; have hMetaR := hR.2.2.2.2.2.1
  have hModeOr := hR.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrLen := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGapSub := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hColsMetaR := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSumC := hSp.2.2.2.2.2.1; have hSumR := hSp.2.2.2.2.2.2.1
  have hDloLe := hSp.2.2.2.2.2.2.2.1; have hPhiGe := hSp.2.2.2.2.2.2.2.2.1
  rcases hT with ⟨rwsRed', hT'⟩
  have hTEq : (rwsRed.getD 1 0#64).toNat = T := bytes64_inj' (hT'.1.trans hrB.symm) ▸ hT'.2
  subst hTEq
  let modeFlag := rwsRed.getD 2 0#64
  let targetN := if modeFlag = 1#64 then psR.p.toNat else psEffNg psR
  let betaOff := 3 + 8 * (rwsRed.getD 1 0#64).toNat
  let betaWs := (rwsRed.drop betaOff).take psR.p.toNat
  let thetaWs := (rwsRed.drop (betaOff + psR.p.toNat)).take psR.n.toNat
  let conjW := fun t : Fin (rwsRed.getD 1 0#64).toNat => rwsRed.getD (3 + 8 * t.val + 4) 0#64
  let regW := fun t : Fin (rwsRed.getD 1 0#64).toNat => rwsRed.getD (3 + 8 * t.val + 5) 0#64
  have hWAlign : ∀ t : Fin (rwsRed.getD 1 0#64).toNat,
      (modeFlag = 1#64 ∧ psR.nGroups = 0#64 ∧
        (∀ j : Nat, sp.start t ≤ j → j < sp.stop t →
          ValidatedColMeta pbR j ∧ ValidatedColX pbR psR.n.toNat j) ∧
        (∀ P : UnifiedProb, ValidatedProb psR pbR P →
          BwenSliceCertified P betaWs thetaWs (sp.start t) (sp.stop t) (conjW t) (regW t))) ∨
      (modeFlag = 0#64 ∧
        (∀ g : Nat, sp.start t ≤ g → g < sp.stop t →
          ∀ j : Nat, psGrpStart psR pbR g ≤ j → j < psGrpEnd psR pbR g →
            ValidatedColMeta pbR j ∧ ValidatedColX pbR psR.n.toNat j) ∧
        (∀ P : UnifiedProb, ValidatedProb psR pbR P →
          GroupSliceCertified P betaWs thetaWs (sp.start t) (sp.stop t) (conjW t) (regW t))) := by
    intro t
    rcases hWorkers t with ⟨pwsW, rwsW, owsW, ptrW, psW, pbW, hdrW, hW⟩
    have hpEq : pwsW = pws := bytes64_inj' (hW.1.trans hpB.symm)
    subst hpEq
    have hLayW := hW.2.2.2.2.1; have hMetaW := hW.2.2.2.2.2.1
    have hSW := parsedProbLayout_same_words hLayW hLayR
    have hfit : 3 + 8 * t.val + 8 ≤ rwsRed.length := ds_shard_fit t.isLt hrLen
    have howsEq : owsW = (rwsRed.drop (3 + 8 * t.val)).take 8 := bytes64_inj' (by
      rw [hW.2.2.1, hHdrMatch t, ← hrB, ds_red_shard_off t.val,
          show bwenDsShardHdrBytes = 8 * 8 from rfl]
      exact bytes64_drop_take rwsRed (3 + 8 * t.val) 8 hfit)
    rcases hSp.2.2.2.2.1 t with ⟨shR, hSh⟩
    have hdecW := hW.2.2.2.1; rw [howsEq, hSh.1, Option.some.injEq] at hdecW; subst hdecW
    have hcr := decodeShardHdr_drop_take hfit hSh.1
    have hVecEq : rwsW.drop 4 = rwsRed.drop betaOff := bytes64_inj' (by
      rw [← bytes64_drop rwsW 4 (hW.2.2.2.2.2.2.1 ▸
            Nat.le_trans (Nat.le_add_right 4 _) (Nat.le_add_right _ _)),
          ← bytes64_drop rwsRed betaOff (hrLen ▸
            Nat.le_trans (Nat.le_add_right betaOff _) (Nat.le_add_right _ _)),
          hW.2.1, hrB, show 8 * 4 = bwenDsReqHdrBytes from rfl,
          show 8 * betaOff = bwenDsRedHdrBytes + (rwsRed.getD 1 0#64).toNat * bwenDsShardHdrBytes
            from (ds_red_shard_off _).symm]
      exact hVecMatch t)
    have hbetaWEq : (rwsW.drop 4).take psW.p.toNat = betaWs := by
      dsimp only [betaWs]; rw [hVecEq, hSW.2.1]
    have hthetaWEq : (rwsW.drop (4 + psW.p.toNat)).take psW.n.toNat = thetaWs := by
      dsimp only [thetaWs]; rw [← List.drop_drop, hVecEq, List.drop_drop, hSW.2.1, hSW.1]
    have hflR := hSh.2.2.1; have hs0R := hSh.2.2.2.1; have hs1R := hSh.2.2.2.2.1
    rcases hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with hC1 | hC0
    · left
      refine ⟨hflR.symm.trans hC1.1, hSW.2.2.1 ▸ hC1.2.1, fun j h1 h2 => ?_, fun P hValR => ?_⟩
      · have hw := hC1.2.2.2.1 j (hs0R ▸ h1) (hs1R ▸ h2)
        exact ⟨validatedColMeta_of_same_layout hLayW hLayR hw.1,
               validatedColX_of_same_layout hLayW hLayR hw.2.1⟩
      · have hS := hC1.2.2.2.2 P (validatedProb_of_same_layout hLayW hMetaW hLayR hValR)
        rwa [hbetaWEq, hthetaWEq, hs0R, hs1R, hcr.1, hcr.2] at hS
    · right
      refine ⟨hflR.symm.trans hC0.1, fun g h1 h2 j hj1 hj2 => ?_, fun P hValR => ?_⟩
      · have hge := psGrp_eq_of_same_layout hLayW hLayR g
        have hw := hC0.2.2.1 g (hs0R ▸ h1) (hs1R ▸ h2) j (hge.1 ▸ hj1) (hge.2 ▸ hj2)
        exact ⟨validatedColMeta_of_same_layout hLayW hLayR hw.1,
               validatedColX_of_same_layout hLayW hLayR hw.2.1⟩
      · have hS := hC0.2.2.2 P (validatedProb_of_same_layout hLayW hMetaW hLayR hValR)
        rwa [hbetaWEq, hthetaWEq, hs0R, hs1R, hcr.1, hcr.2] at hS
  -- Step 1: Assemble global `ValidatedColX` across ALL `j < psR.p.toNat` from the `T` shards!
  have hAllCols : ∀ j : Nat, j < psR.p.toNat →
      ValidatedColMeta pbR j ∧ ValidatedColX pbR psR.n.toNat j := by
    intro j hj
    rcases hModeOr with hM0 | hM1
    · rcases psGrp_locate_of_meta hMetaR hj with ⟨g, hg⟩
      have hgSp : g < (if rwsRed.getD 2 0#64 = 1#64 then psR.p.toNat else psEffNg psR) := by
        rw [ite_eq_right (by rw [hM0]; decide)]; exact hg.1
      have hmt := sp.locate_mem ⟨g, hgSp⟩
      rcases hWAlign (sp.locate ⟨g, hgSp⟩) with hC1 | hC0
      · have hbad : rwsRed.getD 2 0#64 = 1#64 := hC1.1; rw [hM0] at hbad; cases hbad
      · exact hC0.2.1 g hmt.1 hmt.2 j hg.2.1 hg.2.2
    · have hjSp : j < (if rwsRed.getD 2 0#64 = 1#64 then psR.p.toNat else psEffNg psR) := by
        rw [ite_eq_left hM1.1]; exact hj
      have hmt := sp.locate_mem ⟨j, hjSp⟩
      rcases hWAlign (sp.locate ⟨j, hjSp⟩) with hC1 | hC0
      · exact hC1.2.2.1 j hmt.1 hmt.2
      · have hbad : rwsRed.getD 2 0#64 = 0#64 := hC0.1; rw [hM1.1] at hbad; cases hbad
  -- Step 2: Reconstruct `P0` via `validatedProb_of_meta_and_cols` and lift to `decodeProbWords pws`
  rcases validatedProb_of_meta_and_cols hMetaR hAllCols with ⟨P0, hVal0⟩
  have hPn0 : psR.n.toNat = P0.n := hVal0.1
  have hPp0 : psR.p.toNat = P0.p := hVal0.2.1
  have hBox0 : P0.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)) := by
    intro j
    have hCj := hVal0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j
    rcases (hColsMetaR j.val (hPp0.symm ▸ j.isLt)).2.2 with ⟨loO, hiO, hlo⟩
    have hdl := hlo.1; rw [hCj.2.2.2.2.2.2.1, Option.some.injEq] at hdl
    have hdh := hlo.2.1; rw [hCj.2.2.2.2.2.2.2, Option.some.injEq] at hdh
    exact ⟨hdl ▸ hlo.2.2.1, hdh ▸ hlo.2.2.2⟩
  have hBetaFin0 : ∀ j : Fin P0.p, f64IsFinite (betaWs.getD j.val 0#64) = true :=
    fun j => (hColsMetaR j.val (hPp0.symm ▸ j.isLt)).2.1
  have hBetaLen0 : betaWs.length = P0.p := by
    dsimp only [betaWs]
    rw [List.length_take_of_le (by
      rw [List.length_drop, hrLen, Nat.add_assoc, Nat.add_sub_cancel_left]
      exact Nat.le_add_right _ _), hPp0]
  have hFitPair := hSp.2.2.2.2.2.2.2.2.2 P0 hVal0
  -- Step 3: Compose `WireShard.unified_weak_duality_of_shards_tol` in both col & group modes
  let β0 : RVec P0.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  let θ0 : RVec P0.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hDloConj : f64ValRat hdr.D_lo ≤ f64ValRat dualFitLo -
      finSum (fun t => f64ValRat (conjW t)) :=
    Rat.le_trans hDloLe (rat_sub_le Rat.le_refl hSumC)
  have hCert0 : ∃ sβ : Fin P0.effNg → Rat,
      BwenProbOptCertified P0 β0 sβ θ0
        (f64ValRat hdr.P_hi) (f64ValRat hdr.D_lo) (f64ValRat hdr.gap_hi) ∧
      ∃ C : Fin P0.effNg → Rat,
        f64ValRat hdr.D_lo ≤ dot P0.y θ0 - (1 / 2) * normSq θ0 - finSum C ∧
        (∀ g : Fin P0.effNg, P0.BlockConjBound g (P0.xtVec θ0) (C g)) := by
    rcases hModeOr with hM0 | hM1
    · have htN : targetN = P0.effNg := by
        dsimp only [targetN, modeFlag]
        rw [ite_eq_right (by rw [hM0]; decide), psEffNg_eq_of_val hVal0]
      let spG : ShardPartition P0.effNg (rwsRed.getD 1 0#64).toNat :=
        ⟨sp.sPtr, sp.hsPtr0, sp.hsPtrLast.trans htN, sp.hsPtrMono⟩
      have hGShards : ∀ t : Fin (rwsRed.getD 1 0#64).toNat,
          ShardConjBound P0 θ0 (spG.start t) (spG.stop t) (f64ValRat (conjW t)) ∧
          ∃ sT : Fin P0.effNg → Rat,
            (∀ g : Fin P0.effNg, spG.start t ≤ g.val → g.val < spG.stop t →
              0 ≤ sT g ∧ rangeSum (P0.g0 g) (P0.g1 g) (fun j => ratSq (β0 j)) ≤ ratSq (sT g)) ∧
            rangeSum (spG.start t) (spG.stop t) (fun g => P0.blockPen g β0 (sT g)) ≤
              f64ValRat (regW t) := fun t => by
        rcases hWAlign t with hC1 | hC0
        · have hbad : rwsRed.getD 2 0#64 = 1#64 := hC1.1; rw [hM0] at hbad; cases hbad
        · have hgs := hC0.2.2 P0 hVal0; exact ⟨hgs.2.2.1, hgs.2.2.2⟩
      let sT := fun t => Classical.choose (hGShards t).2
      have hsSpec := fun t => Classical.choose_spec (hGShards t).2
      let sβ : Fin P0.effNg → Rat := fun g => sT (spG.locate g) g
      have hsβ : P0.NormBounds β0 sβ := fun g =>
        (hsSpec (spG.locate g)).1 g (spG.locate_mem g).1 (spG.locate_mem g).2
      have hRegLe : finSum (fun g : Fin P0.effNg => P0.blockPen g β0 (sβ g)) ≤ f64ValRat regHi :=
        Rat.le_trans (shardPartition_glue_sum spG (fun t g => P0.blockPen g β0 (sT t g)) _
          fun t => (hsSpec t).2) hSumR
      have hPhiLe : P0.unifiedObj β0 sβ ≤ f64ValRat hdr.P_hi := by
        unfold UnifiedProb.unifiedObj; exact Rat.le_trans (rat_add_le hFitPair.2 hRegLe) hPhiGe
      have hcert := unified_weak_duality_of_shards P0 spG hBox0 hsβ hPhiLe hFitPair.1
        (fun t => (hGShards t).1) hDloConj hGapSub
      let C_sh := fun t => Classical.choose (hGShards t).1
      have hCSp := fun t => Classical.choose_spec (hGShards t).1
      let C_all : Fin P0.effNg → Rat := fun g => C_sh (spG.locate g) g
      have hCsum : finSum C_all ≤ f64ValRat omHi :=
        Rat.le_trans (shardPartition_glue_sum spG C_sh _ fun t => (hCSp t).2) hSumC
      exact ⟨sβ, hcert, C_all, Rat.le_trans hDloLe (rat_sub_le hFitPair.1 hCsum),
        fun g => (hCSp (spG.locate g)).1 g (spG.locate_mem g).1 (spG.locate_mem g).2⟩
    · have htN : targetN = P0.p := by dsimp only [targetN, modeFlag]; rw [ite_eq_left hM1.1, hPp0]
      have hPng0 : P0.ng = 0 := by have := hVal0.2.2.1; rw [hM1.2] at this; exact this.symm
      have heff1 : P0.effNg = 1 := by
        unfold UnifiedProb.effNg; simp only [hPng0, beq_self_eq_true, ↓reduceIte]
      let spC : ShardPartition P0.p (rwsRed.getD 1 0#64).toNat :=
        ⟨sp.sPtr, sp.hsPtr0, sp.hsPtrLast.trans htN, sp.hsPtrMono⟩
      have hCShards : ∀ t : Fin (rwsRed.getD 1 0#64).toNat,
          (∃ c : Fin P0.p → Rat,
            (∀ j : Fin P0.p, spC.start t ≤ j.val → j.val < spC.stop t →
              ∀ z : Rat, loSat (P0.lo j) z → hiSat (P0.hi j) z →
                P0.xtVec θ0 j * z ≤ P0.penCoord j z + c j) ∧
            rangeSum (spC.start t) (spC.stop t) c ≤ f64ValRat (conjW t)) ∧
          rangeSum (spC.start t) (spC.stop t) (fun j => P0.penCoord j (β0 j)) ≤
            f64ValRat (regW t) := fun t => by
        rcases hWAlign t with hC1 | hC0
        · have hs := hC1.2.2.2 P0 hVal0; exact ⟨hs.2.2.1, hs.2.2.2⟩
        · have hbad : rwsRed.getD 2 0#64 = 0#64 := hC0.1; rw [hM1.1] at hbad; cases hbad
      have hBwen := (hVal0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hPng0).2.2
      have hSh1 := bwenProb_col_partition_blockConj spC hPng0
        (fun g => Or.inl (hBwen g).1) (fun t => (hCShards t).1)
      let sp1 : ShardPartition P0.effNg 1 :=
        ShardPartition.single P0.effNg (heff1.symm ▸ Nat.zero_lt_one)
      let sβ : Fin P0.effNg → Rat := fun g =>
        rangeSum (P0.g0 g) (P0.g1 g) (fun j => ratSq (β0 j)) + 1
      have hsβ : P0.NormBounds β0 sβ := fun g => by
        have hnn := rangeSum_nonneg (p := P0.p) (g0 := P0.g0 g) (g1 := P0.g1 g)
          (f := fun j => ratSq (β0 j)) (fun j _ _ => ratSq_nonneg (β0 j))
        exact ⟨Rat.le_trans hnn (rat_le_add_one _), rat_le_sq_add_one hnn⟩
      have hRegLe : finSum (fun g : Fin P0.effNg => P0.blockPen g β0 (sβ g)) ≤ f64ValRat regHi := by
        have hpen0 : finSum (fun g : Fin P0.effNg => P0.blockPen g β0 (sβ g)) =
            finSum (fun j : Fin P0.p => P0.penCoord j (β0 j)) := by
          rw [finSum_congr fun g => by unfold UnifiedProb.blockPen; rw [(hBwen g).1]]
          exact finSum_rangeSum_partition P0.gPtr P0.hgPtr0 P0.hgPtrLast P0.hgPtrMono _
        rw [hpen0, ← spC.sum_eq (fun j => P0.penCoord j (β0 j))]
        exact Rat.le_trans (finSum_le fun t => (hCShards t).2) hSumR
      have hPhiLe : P0.unifiedObj β0 sβ ≤ f64ValRat hdr.P_hi := by
        unfold UnifiedProb.unifiedObj; exact Rat.le_trans (rat_add_le hFitPair.2 hRegLe) hPhiGe
      let shardC1 : Fin 1 → Rat := fun _ => finSum (fun t => f64ValRat (conjW t))
      have hfin1 : finSum shardC1 = shardC1 ⟨0, by decide⟩ := by
        rw [← finSum_ite_eq (⟨0, by decide⟩ : Fin 1) (shardC1 ⟨0, by decide⟩)]
        exact finSum_congr fun t => by
          have ht0 : t = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp t.isLt)
          simp only [ht0, ↓reduceIte]
      have hDloLe' : f64ValRat hdr.D_lo ≤ f64ValRat dualFitLo - finSum shardC1 := by
        rw [hfin1]; exact hDloConj
      have hcert := unified_weak_duality_of_shards P0 sp1 hBox0 hsβ hPhiLe hFitPair.1
        (fun t => by
          have ht0 : t = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp t.isLt)
          subst ht0
          have hsp : sp1.stop ⟨0, by decide⟩ = 1 := by
            change (if (1 : Nat) == 0 then 0 else P0.effNg) = 1
            simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, heff1]
          rw [show sp1.start ⟨0, by decide⟩ = 0 from rfl, hsp]; exact hSh1)
        hDloLe' hGapSub
      rcases hSh1 with ⟨C1, hC1⟩
      have hC1fin : finSum C1 ≤ f64ValRat omHi := by
        have hr1 : rangeSum 0 1 C1 = finSum C1 := by
          unfold rangeSum
          exact finSum_congr fun g => by
            have hglt : g.val < 1 := heff1 ▸ g.isLt
            simp only [Nat.zero_le, hglt, and_self, ↓reduceIte]
        rw [← hr1]; exact Rat.le_trans hC1.2 hSumC
      exact ⟨sβ, hcert, C1, Rat.le_trans hDloLe (rat_sub_le hFitPair.1 hC1fin),
        fun g => hC1.1 g (Nat.zero_le _) (heff1 ▸ g.isLt)⟩
  -- Step 4: Transport from `P0` to canonical `P'` from `decodeProbWords pws = some P'`
  rcases decodeProbWords_of_parsed_validated hLayR hVal0 with ⟨P', hP'⟩
  rcases hCert0 with ⟨sβ0, hcert0, C0, hDlo0, hC0⟩
  rcases bwenProb_congr_optCertified (hn := hP'.1) (hp := hP'.2.1) (hng := hP'.2.2.1)
    hP'.2.2.2.2.1 hP'.2.2.2.2.2.1 hP'.2.2.2.2.2.2.1 hP'.2.2.2.2.2.2.2.1 hP'.2.2.2.2.2.2.2.2
    hcert0 with ⟨sβ', hcert'⟩
  have hUc0 : UnifiedCertWitness P0 betaWs (rwsRed.getD 0 0#64) hdr.D_lo hdr.P_hi hdr.gap_hi :=
    ⟨hBetaLen0, hR.2.2.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.2.2.1,
     hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hGapSub, hBetaFin0,
     sβ0, θ0, C0, hcert0.1, hcert0.2.1, hcert0.2.2.1, hDlo0, hC0⟩
  have hUc' : UnifiedCertWitness P' betaWs (rwsRed.getD 0 0#64) hdr.D_lo hdr.P_hi hdr.gap_hi :=
    unifiedCertWitness_congr hP'.1 hP'.2.1 hP'.2.2.1 hP'.2.2.2.2.1 hP'.2.2.2.2.2.1
      hP'.2.2.2.2.2.2.1 hP'.2.2.2.2.2.2.2.1 hP'.2.2.2.2.2.2.2.2 hUc0
  have hEqP : P'.p = psR.p.toNat := hP'.2.1.trans hPp0.symm
  have hEqN : P'.n = psR.n.toNat := hP'.1.trans hPn0.symm
  refine ⟨pws, rwsRed, ows, P', hdr, hpB, hP'.2.2.2.1, hrB, hR.2.2.1, hR.2.2.2.1,
    hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.1, sβ', ?_,
    hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  · simpa only [betaWs, thetaWs, betaOff, hEqP, hEqN] using hcert'
  · simpa only [betaWs, betaOff, hEqP] using hUc'

end

#assert_std3 validatedProb_of_meta_and_cols
#assert_std3 ds_cs_dot_enclose
#assert_std3 compose_workers_and_reduce

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
