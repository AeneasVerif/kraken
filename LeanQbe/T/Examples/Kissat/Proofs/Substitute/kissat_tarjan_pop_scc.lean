/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Substitute
public import LeanQbe.T.Examples.Kissat.Src.Substitute
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_tarjan_pop_scc` (`Proofs.Substitute.kissat_tarjan_pop_scc`)

Verifies `kissat_tarjan_pop_scc_body` against `Spec.Substitute.tarjanPopSccSpec` using pure
`O(1)` `FC.Head` + `MemLemmas` combinators.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Src.Substitute LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure Separation & `FC.Head` Micro-Kit -/

private theorem tp_func_wp {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h
private theorem tp_sep6_eq {H A1 A2 A3 A4 A5 R : Mem 64 → Prop} :
    ((H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ emp)))))) ⋆ R) = (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ R) := by
  rw [sep_emp, ← sep_assoc H A1, ← sep_assoc (H ⋆ A1) A2, ← sep_assoc (H ⋆ A1 ⋆ A2) A3,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3) A4]

private def tpHeap (h h' : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (repr' units' trc' : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h'.At hp) ⋆ array (t := i32) h.repr repr' ⋆ array (t := i32) h.shrink_stk units' ⋆
    array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
    array (t := i32) h.tarjan_reach trc' ⋆ R) m

section SepOps
variable {h h' : FullHdr} {hp : BitVec 64} {vs : ArrVals}
  {repr' units' trc' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}

private theorem tp_open (hm : (SubstMem hp h tarjanPopArrs vs ⋆ R) m) :
    tpHeap h h hp vs vs.repr vs.shrink_stk vs.tarjan_reach R m := by
  dsimp only [SubstMem, tarjanPopArrs, ArrSet, ArrSet.sepL, List.map, arrAtom] at hm
  unfold tpHeap; exact tp_sep6_eq ▸ hm
private theorem tp_close (hcfg : h.CfgEq h') (hm : tpHeap h h' hp vs repr' units' trc' R m) :
    (SubstMem hp h' tarjanPopArrs
      { vs with repr := repr', shrink_stk := units', tarjan_reach := trc' } ⋆ R) m := by
  have h1 : h'.repr = h.repr := congrArg FullHdrCfg.repr hcfg
  have h2 : h'.shrink_stk = h.shrink_stk := congrArg FullHdrCfg.shrink_stk hcfg
  have h3 : h'.work_stk1 = h.work_stk1 := congrArg FullHdrCfg.work_stk1 hcfg
  have h4 : h'.tarjan_mark = h.tarjan_mark := congrArg FullHdrCfg.tarjan_mark hcfg
  have h5 : h'.tarjan_reach = h.tarjan_reach := congrArg FullHdrCfg.tarjan_reach hcfg
  dsimp only [SubstMem, tarjanPopArrs, ArrSet, ArrSet.sepL, List.map, arrAtom]
  rw [h1, h2, h3, h4, h5]; unfold tpHeap at hm; exact tp_sep6_eq.symm ▸ hm
private theorem tp_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m0 : Mem 64}
    (hm : (P ⋆ Q) m0) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m0 t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem tp_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m0 : Mem 64}
    (hm : (P ⋆ Q) m0) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m0 t a ∧ (P' ⋆ Q) (storeMem m0 t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem tp_ld_r {P : Mem 64 → Prop} {a : BitVec 64} {xs : List (BitVec 32)} {i : Nat}
    {m0 : Mem 64} (hi : i < xs.length) (hm : (P ⋆ array (t := i32) a xs) m0) :
    loadVal m0 i32 (a + BitVec.ofNat 64 (i32.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array (by decide) hi (sep_comm P _ ▸ hm)
private theorem tp_st_r {P : Mem 64 → Prop} {a : BitVec 64} {xs : List (BitVec 32)} {i : Nat}
    {m0 : Mem 64} (v : BitVec 32) (hi : i < xs.length) (hm : (P ⋆ array (t := i32) a xs) m0) :
    storeOk m0 i32 (a + BitVec.ofNat 64 (i32.bytes * i)) ∧
      (P ⋆ array (t := i32) a (xs.set i v))
        (storeMem m0 i32 (a + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array (t := i32) v (by decide) hi (sep_comm P _ ▸ hm)
  ⟨h1, sep_comm _ P ▸ h2⟩
private theorem tp_hdr_ld {val : BitVec 64} {off : Nat} {m0 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h'.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hh : h'.At hp = m0) :
    loadVal m0 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h'
  have hsp := FC.bytes_slice hp h'.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h'.toBytes m0 := hh
  rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem tp_hdr_st {h1 : FullHdr} {v0 v : BitVec 64} {off : Nat} {m0 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h'.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h'.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h'.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h'.At hp = m0) : storeOk m0 i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h1.At hp) (storeMem m0 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h'
  have hsp := FC.bytes_slice hp h'.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h'.toBytes m0 := hh; rw [hsp] at hm1
  have hr := store_cell64 v hm1; refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hu, FC.bytes_slice_replace hp h'.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2
private theorem tp_ld_scc {i : Nat} (hi : i < vs.work_stk1.length)
    (hm : tpHeap h h' hp vs repr' units' trc' R m) :
    loadVal m i32 (h.work_stk1 + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.work_stk1[i]'hi) :=
  tp_ld_l hm fun a => tp_ld_l a fun a => tp_ld_l a (tp_ld_r hi)
end SepOps

private theorem tp_addr4 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  subst hn; exact congrArg (base + ·) (Common.bv64_mul4_eq idx).symm

section HeadKit
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}

private theorem tp_wp_hdr {h h' : FullHdr} {hp val : BitVec 64} {vs : ArrVals}
    {repr' units' trc' : List (BitVec 32)} {R : Mem 64 → Prop} {off : Nat}
    {k : Val i64 → Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hs : (h'.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : tpHeap h h' hp vs repr' units' trc' R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl ⟨val, tp_ld_l hm fun a => tp_ld_l a fun a => tp_ld_l a fun a =>
    tp_ld_l a fun a => tp_ld_l a fun a => tp_ld_l a (tp_hdr_ld hoff hs), hk⟩
private theorem tp_wp_st_hdr {h h' h1 : FullHdr} {hp v0 : BitVec 64} {vs : ArrVals}
    {repr' units' trc' : List (BitVec 32)} {R : Mem 64 → Prop} {off : Nat}
    {v : Arg Val i64} {k : Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hs : (h'.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h'.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h'.toBytes.drop (off + 8) =
      h1.toBytes) (hm : tpHeap h h' hp vs repr' units' trc' R m)
    (hk : ∀ m', tpHeap h h1 hp vs repr' units' trc' R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .store v (.var p.fst) k) m :=
  head_wp_add rfl rfl <|
    let hr := tp_st_l hm fun a => tp_st_l a fun a => tp_st_l a fun a =>
      tp_st_l a fun a => tp_st_l a fun a => tp_st_l a (tp_hdr_st hoff hs hu)
    ⟨hr.1, hk _ hr.2⟩
private theorem tp_wp_ld32 {base idx : BitVec 64} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [.bool]} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .load i32 (.var p2.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨v, (tp_addr4 base idx hn).symm ▸ hl, hk⟩
private theorem tp_wp_ld32_z {base : BitVec 64} {idx : BitVec 32} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [.bool]}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.fst, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .load i32 (.var p2.fst) k) m :=
  head_wp_zext rfl (by decide) <| tp_wp_ld32 (Common.bv32_setWidth64_toNat idx) hl hk
private theorem tp_wp_st32_z {base : BitVec 64} {idx : BitVec 32} {v : Arg Val i32}
    {P : Mem 64 → Prop} {k : Expr Val Cont [.bool]}
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) v.val))
    (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.fst, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .store v (.var p2.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    let ha := tp_addr4 base (idx.setWidth 64) (Common.bv32_setWidth64_toNat idx)
    ⟨ha.symm ▸ hs.1, hk _ (ha.symm ▸ hs.2)⟩
private theorem tp_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem tp_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))
end HeadKit

/-! ## 2. Pure Invariants & Step Lemmas -/

private def tpLoop2Pure (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (k0 j : Nat) (mark_root : BitVec 32) (failed_b : Bool) (res_sz' : BitVec 64)
    (repr' trc' units' : List (BitVec 32)) : Prop :=
  PartialReprInv F_cur h.cur_vars.toNat repr' ∧
  UnitsSoundInv F_cur h.cur_vars.toNat units' res_sz'.toNat ∧
  (failed_b = false → mark_root ≠ 0xFFFFFFFF#32) ∧
  (∀ i, k0 ≤ i → i < j →
    let x := (vs.work_stk1[i]?.getD 0#32).toNat
    repr'[x]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧ trc'[x]?.getD 0#32 = 0xFFFFFFFF#32) ∧
  (∀ l < 2 * h.cur_vars.toNat,
    (∀ i, k0 ≤ i → i < j → (vs.work_stk1[i]?.getD 0#32).toNat ≠ l) →
    repr'[l]? = vs.repr[l]? ∧ trc'[l]? = vs.tarjan_reach[l]?)

private def tpUnitJoinPost (F_cur : List (List Nat)) (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (repr1 trc1 : List (BitVec 32)) (R : Mem 64 → Prop) (m1 : Mem 64) : Prop :=
  ∃ (rsz2 : BitVec 64) (units2 : List (BitVec 32)),
    units2.length = h.max_vars.toNat ∧ rsz2.toNat ≤ h.max_vars.toNat ∧
    UnitsSoundInv F_cur h.cur_vars.toNat units2 rsz2.toNat ∧
    tpHeap h ((h.set_res_sz rsz2).set_inconsistent 0#64) hp vs repr1 units2 trc1 R m1

private theorem pop_loop2_inv_step {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {k0 j : Nat} {min_l other : BitVec 32} {repr trc : List (BitVec 32)}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hrp_len : repr.length = 2 * h.max_vars.toNat) (htr_len : trc.length = 2 * h.max_vars.toNat)
    (hj_ge : k0 ≤ j) (hoth_get : other = vs.work_stk1[j]?.getD 0#32)
    (hoth_lt : other.toNat < 2 * h.cur_vars.toNat) (hmin_lt : min_l.toNat < 2 * h.cur_vars.toNat)
    (hmin_ne_ff : min_l ≠ 0xFFFFFFFF#32)
    (hoth_eq_min : LitEquiv (cnfOfClauses F_cur) other.toNat min_l.toNat)
    (hpr : PartialReprInv F_cur h.cur_vars.toNat repr)
    (hdone : ∀ i, k0 ≤ i → i < j →
      let x := (vs.work_stk1[i]?.getD 0#32).toNat
      repr[x]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧ trc[x]?.getD 0#32 = 0xFFFFFFFF#32)
    (hkeep : ∀ l < 2 * h.cur_vars.toNat,
      (∀ i, k0 ≤ i → i < j → (vs.work_stk1[i]?.getD 0#32).toNat ≠ l) →
      repr[l]? = vs.repr[l]? ∧ trc[l]? = vs.tarjan_reach[l]?) :
    let repr1 := repr.set other.toNat min_l
    let trc1 := trc.set other.toNat 0xFFFFFFFF#32
    PartialReprInv F_cur h.cur_vars.toNat repr1 ∧
    (∀ i, k0 ≤ i → i < j + 1 →
      let x := (vs.work_stk1[i]?.getD 0#32).toNat
      repr1[x]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧ trc1[x]?.getD 0#32 = 0xFFFFFFFF#32) ∧
    (∀ l < 2 * h.cur_vars.toNat,
      (∀ i, k0 ≤ i → i < j + 1 → (vs.work_stk1[i]?.getD 0#32).toNat ≠ l) →
      repr1[l]? = vs.repr[l]? ∧ trc1[l]? = vs.tarjan_reach[l]?) := by
  have ho_r : other.toNat < repr.length :=
    hrp_len.symm ▸ Nat.lt_of_lt_of_le hoth_lt (Nat.mul_le_mul_left 2 hcv_le)
  have ho_t : other.toNat < trc.length :=
    htr_len.symm ▸ Nat.lt_of_lt_of_le hoth_lt (Nat.mul_le_mul_left 2 hcv_le)
  refine ⟨?_, ?_, ?_⟩
  · intro l hl; dsimp only
    by_cases hlo : l = other.toNat
    · subst hlo; rw [List.getElem?_set_self ho_r, Option.getD_some]
      intro _; exact ⟨hmin_lt, hoth_eq_min⟩
    · rw [List.getElem?_set_ne (Ne.symm hlo)]; exact hpr l hl
  · intro i hi1 hi2; dsimp only
    by_cases hij : i = j
    · have hx : (vs.work_stk1[i]?.getD 0#32).toNat = other.toNat := by rw [hij, ← hoth_get]
      rw [hx, List.getElem?_set_self ho_r, List.getElem?_set_self ho_t,
        Option.getD_some, Option.getD_some]; exact ⟨hmin_ne_ff, rfl⟩
    · by_cases hxo : (vs.work_stk1[i]?.getD 0#32).toNat = other.toNat
      · rw [hxo, List.getElem?_set_self ho_r, List.getElem?_set_self ho_t,
          Option.getD_some, Option.getD_some]; exact ⟨hmin_ne_ff, rfl⟩
      · rw [List.getElem?_set_ne (Ne.symm hxo), List.getElem?_set_ne (Ne.symm hxo)]
        exact hdone i hi1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi2) hij)
  · intro l hl hall
    have hne_o : other.toNat ≠ l := by
      have := hall j hj_ge (Nat.lt_succ_self j); rwa [← hoth_get] at this
    rw [List.getElem?_set_ne hne_o, List.getElem?_set_ne hne_o]
    exact hkeep l hl fun i hi1 hi2 => hall i hi1 (Nat.lt_succ_of_lt hi2)

private theorem tp_push_unit_store_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {hp res_sz' : BitVec 64} {vs : ArrVals}
    {repr1 trc1 units' : List (BitVec 32)} {R : Mem 64 → Prop} {m2 : Mem 64}
    {J : Cont []} (u : BitVec 32)
    (hmx_u64 : h.max_vars.toNat + 1 < 2 ^ 64) (hun' : units'.length = h.max_vars.toNat)
    (hrsz_lt : res_sz'.toNat < h.max_vars.toNat) (hu_lt : u.toNat < 2 * h.cur_vars.toNat)
    (hu_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [u.toNat]))
    (hus : UnitsSoundInv F_cur h.cur_vars.toNat units' res_sz'.toNat)
    (hm2 : tpHeap h ((h.set_res_sz res_sz').set_inconsistent 0#64) hp vs repr1 units' trc1 R m2)
    (hJ : ∀ m', tpUnitJoinPost F_cur h hp vs repr1 trc1 R m' → J () m') :
    let hcur := (h.set_res_sz res_sz').set_inconsistent 0#64
    wp Γ Q X (.store (t := i32) (.var u) (.var (h.shrink_stk + hcur.res_sz * 4#64))
      (.let_ ⟨.add i64, (.var hp, .imm 1144, ())⟩ fun p3 =>
      .load i64 (.var p3.fst) fun r =>
      .let_ ⟨.add i64, (.var r, .imm 1, ())⟩ fun r1 =>
      .let_ ⟨.add i64, (.var hp, .imm 1144, ())⟩ fun p4 =>
      .store (t := i64) (.var r1.fst) (.var p4.fst) (.jump J ()))) m2 := by
  let hcur := (h.set_res_sz res_sz').set_inconsistent 0#64
  have hrs_eq : hcur.res_sz = res_sz' := by dsimp only [hcur]; cases h; rfl
  have hh2 : hcur.set_res_sz (res_sz' + 1#64) =
      (h.set_res_sz (res_sz' + 1#64)).set_inconsistent 0#64 := by dsimp only [hcur]; cases h; rfl
  have hrsz1 : (res_sz' + 1#64).toNat = res_sz'.toNat + 1 :=
    bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_lt hrsz_lt) 1) hmx_u64)
  have hstu : storeOk m2 i32 (h.shrink_stk + BitVec.ofNat 64 (i32.bytes * res_sz'.toNat)) ∧
      tpHeap h hcur hp vs repr1 (units'.set res_sz'.toNat u) trc1 R
        (storeMem m2 i32 (h.shrink_stk + BitVec.ofNat 64 (i32.bytes * res_sz'.toNat)) u) :=
    tp_st_l hm2 fun a => tp_st_l a fun a => tp_st_l a fun a =>
      tp_st_l a (tp_st_r u (hun'.symm ▸ hrsz_lt))
  have hs := hrs_eq ▸ hstu; have ha := tp_addr4 h.shrink_stk hcur.res_sz rfl
  refine ⟨ha.symm ▸ hs.1,
    tp_wp_hdr (by decide) hcur.slice_res_sz (hrs_eq ▸ ha.symm ▸ hs.2) <| head_wp_add rfl rfl <|
    tp_wp_st_hdr (by decide) hcur.slice_res_sz (hcur.set_res_sz_toBytes (hcur.res_sz + 1#64))
      (hrs_eq ▸ ha.symm ▸ hs.2) fun m4 hm4 => head_wp_jump rfl rfl <| hJ m4
      ⟨res_sz' + 1#64, units'.set res_sz'.toNat u, by simp [hun'],
       hrsz1 ▸ Nat.succ_le_of_lt hrsz_lt, fun i hi => ?_, (hrs_eq ▸ hh2) ▸ hm4⟩⟩
  rw [hrsz1] at hi
  by_cases hir : i = res_sz'.toNat
  · subst hir; rw [List.getElem?_set_self (hun'.symm ▸ hrsz_lt), Option.getD_some]
    exact ⟨hu_lt, hu_ent⟩
  · rw [List.getElem?_set_ne (Ne.symm hir)]
    exact hus i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hir)

/-! ## 3. Main WP Proof -/

/-- Canonical FrameCalc WP soundness proof for `kissat_tarjan_pop_scc`. -/
public theorem kissat_tarjan_pop_scc_wp (Γ : Env) :
    ∀ args m Q X, tarjanPopSccSpec args m Q X →
      Func.wp Γ kissat_tarjan_pop_scc_body args m Q X := by
  rintro ⟨hp, root_lit, lit, mark_root, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, k0, R, hmx, hcv_le, hlen, hinc0, hroot_lt, hlit_lt, htc_le, hrsz_le,
     hk0_lt, hk0_eq, hk0_last, hscc_lt, hscc_eq, hrepr_inv, hunits_inv, hreach, hm0, hQ⟩
  unfold dimacsBound at hmx
  have hmx_u64 : h.max_vars.toNat + 1 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right hmx 1) (by decide)
  have h2mv_u32 : 2 * h.max_vars.toNat < (0xFFFFFFFF#32).toNat :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx (by decide)) (by decide)
  have h2mv_u64 : 2 * h.max_vars.toNat + 1 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hmx (by decide)) 1) (by decide)
  have hrp_len : vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)
  have hun_len : vs.shrink_stk.length = h.max_vars.toNat := hlen .shrink_stk (by decide)
  have hscc_len : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  have htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat := hlen .tarjan_mark (by decide)
  have htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  have htc_mv : h.tmp_cnt.toNat ≤ 2 * h.max_vars.toNat :=
    Nat.le_trans htc_le (Nat.mul_le_mul_left 2 hcv_le)
  have hm := tp_open hm0; clear hm0 hlen
  refine tp_func_wp rfl <|
    tp_wp_hdr (by decide) h.slice_work_stk1 hm <| tp_wp_hdr (by decide) h.slice_repr hm <|
    tp_wp_hdr (by decide) h.slice_tarjan_reach hm <| tp_wp_hdr (by decide) h.slice_tarjan_mark hm <|
    tp_wp_hdr (by decide) h.slice_shrink_stk hm <| tp_wp_hdr (by decide) h.slice_tmp_cnt hm ?_
  refine wp_loop_break_group (brkTs := [i64, i32]) (lpTs := [i64, i32])
    (fun p mb => m = mb ∧ p.fst.toNat = k0 ∧ p.snd.fst.toNat < 2 * h.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) p.snd.fst.toNat lit.toNat)
    (fun rem p ml => rem = p.fst.toNat ∧ m = ml ∧ k0 < p.fst.toNat ∧
      p.fst.toNat ≤ h.tmp_cnt.toNat ∧ p.snd.fst.toNat < 2 * h.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) p.snd.fst.toNat lit.toNat)
    ?_ ?_ ?_
  · rintro _ ⟨k, min_l, ⟨⟩⟩ mb ⟨rfl, hk_eq, hmin_lt, hmin_eq⟩
    have hmin_ne_ff : min_l ≠ 0xFFFFFFFF#32 := fun heq => by
      have hlt : min_l.toNat < (0xFFFFFFFF#32).toNat :=
        Nat.lt_of_lt_of_le hmin_lt (Nat.le_trans (Nat.mul_le_mul_left 2 hcv_le)
          (Nat.le_of_lt h2mv_u32))
      rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
    have hk_ofNat : k = BitVec.ofNat 64 k0 :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hk_eq ▸ k.isLt), hk_eq])
    refine head_wp_cmp_eq rfl rfl ?_
    refine wp_loop_break_group (brkTs := [.bool, i64]) (lpTs := [.bool, i64])
      (fun pb mb =>
        ∃ (inc' res_sz' : BitVec 64) (repr' trc' units' : List (BitVec 32)),
          let h' := (h.set_res_sz res_sz').set_inconsistent inc'
          repr'.length = 2 * h.max_vars.toNat ∧ trc'.length = 2 * h.max_vars.toNat ∧
          units'.length = h.max_vars.toNat ∧ res_sz'.toNat ≤ h.max_vars.toNat ∧
          PartialReprInv F_cur h.cur_vars.toNat repr' ∧
          UnitsSoundInv F_cur h.cur_vars.toNat units' res_sz'.toNat ∧
          (inc' = 0#64 ∨ inc' = 1#64) ∧ (inc' ≠ 0#64 → (cnfOfClauses F_cur).Unsat) ∧
          (inc' = 0#64 →
            (∀ i, k0 ≤ i → i < h.tmp_cnt.toNat →
              let x := (vs.work_stk1[i]?.getD 0#32).toNat
              repr'[x]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
              trc'[x]?.getD 0#32 = 0xFFFFFFFF#32) ∧
            (∀ l < 2 * h.cur_vars.toNat,
              (∀ i, k0 ≤ i → i < h.tmp_cnt.toNat →
                (vs.work_stk1[i]?.getD 0#32).toNat ≠ l) →
              repr'[l]? = vs.repr[l]? ∧ trc'[l]? = vs.tarjan_reach[l]?)) ∧
          tpHeap h h' hp vs repr' units' trc' R mb)
      (fun rem pl ml =>
        ∃ (res_sz' : BitVec 64) (repr' trc' units' : List (BitVec 32)),
          let h' := (h.set_res_sz res_sz').set_inconsistent 0#64
          rem = h.tmp_cnt.toNat - pl.snd.fst.toNat ∧ k0 ≤ pl.snd.fst.toNat ∧
          pl.snd.fst.toNat ≤ h.tmp_cnt.toNat ∧
          repr'.length = 2 * h.max_vars.toNat ∧ trc'.length = 2 * h.max_vars.toNat ∧
          units'.length = h.max_vars.toNat ∧ res_sz'.toNat ≤ h.max_vars.toNat ∧
          tpLoop2Pure F_cur h vs k0 pl.snd.fst.toNat mark_root pl.fst res_sz' repr' trc' units' ∧
          tpHeap h h' hp vs repr' units' trc' R ml)
      ?_ ?_ ?_
    · rintro _ ⟨failed_b, _j, ⟨⟩⟩ mb
        ⟨inc', res_sz', repr', trc', units', hrp', htr', hun', hrsz',
         hpr', hus', hinc_d, hinc_u, hinc_eff, hmb⟩
      clear hm
      let h1 := (h.set_res_sz res_sz').set_inconsistent inc'
      let h2 := ((h.set_tmp_cnt (BitVec.ofNat 64 k0)).set_res_sz res_sz').set_inconsistent inc'
      have hh_eq : h1.set_tmp_cnt k = h2 := by dsimp only [h1, h2]; rw [hk_ofNat]; cases h; rfl
      refine tp_wp_st_hdr (by decide) h1.slice_tmp_cnt (h1.set_tmp_cnt_toBytes k) hmb
        fun m' hm' => head_wp_ret rfl <|
          hQ failed_b inc' res_sz' repr' trc' units' m' hrp' htr' hun' hrsz' hpr' hus' hinc_d
            hinc_u hinc_eff (tp_close (h := h) (h' := h2) (by dsimp only [h2]; cases h; rfl)
              (hh_eq ▸ hm'))
    · rintro B L _ ⟨failed_b, j, ⟨⟩⟩ ml hB hL
        ⟨res_sz', repr', trc', units', rfl, hj_ge, hj_le, hrp', htr', hun', hrsz', hlp2, hml⟩
      clear hm hQ
      let hcur := (h.set_res_sz res_sz').set_inconsistent 0#64
      have hmv_eq : hcur.max_vars = h.max_vars := by dsimp only [hcur]; cases h; rfl
      have hrs_eq : hcur.res_sz = res_sz' := by dsimp only [hcur]; cases h; rfl
      refine tp_jnz_ult ?_ fun hj_ge_tc => head_wp_jump rfl rfl <| hB (failed_b, j, ()) ml
        ⟨0#64, res_sz', repr', trc', units', hrp', htr', hun', hrsz', hlp2.1, hlp2.2.1, Or.inl rfl,
         fun h0 => absurd rfl h0, fun _ =>
         ⟨fun i hi1 hi2 => hlp2.2.2.2.1 i hi1 (Nat.le_antisymm hj_le hj_ge_tc ▸ hi2),
          fun l hl hall => hlp2.2.2.2.2 l hl fun i hi1 hi2 =>
            hall i hi1 ((Nat.le_antisymm hj_le hj_ge_tc).symm ▸ hi2)⟩, hml⟩
      intro hj_lt
      have hj_scc : j.toNat < vs.work_stk1.length :=
        hscc_len.symm ▸ Nat.lt_of_lt_of_le hj_lt htc_mv
      let other := vs.work_stk1[j.toNat]'hj_scc
      have hoth_get : other = vs.work_stk1[j.toNat]?.getD 0#32 := by
        simp [other, List.getElem?_eq_getElem hj_scc]
      have hoth_lt : other.toNat < 2 * h.cur_vars.toNat := hoth_get ▸ hscc_lt j.toNat hj_lt
      have hnoth_lt : (other ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := by
        rw [bv32_xor1_toNat]; exact litNeg_lt_two_mul hoth_lt
      have hoth_eq_min : LitEquiv (cnfOfClauses F_cur) other.toNat min_l.toNat :=
        (hoth_get ▸ hscc_eq j.toNat hj_ge hj_lt).trans hmin_eq.symm
      have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
        bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_right
          (Nat.le_trans (Nat.le_of_lt hj_lt) htc_mv) 1) h2mv_u64)
      have hoth_rp : other.toNat < repr'.length :=
        hrp'.symm ▸ Nat.lt_of_lt_of_le hoth_lt (Nat.mul_le_mul_left 2 hcv_le)
      have hoth_tr : other.toNat < trc'.length :=
        htr'.symm ▸ Nat.lt_of_lt_of_le hoth_lt (Nat.mul_le_mul_left 2 hcv_le)
      let repr1 := repr'.set other.toNat min_l; let trc1 := trc'.set other.toNat 0xFFFFFFFF#32
      have hrp1_len : repr1.length = 2 * h.max_vars.toNat := by simp [repr1, hrp']
      have htr1_len : trc1.length = 2 * h.max_vars.toNat := by simp [trc1, htr']
      have hnoth_rp1 : (other ^^^ 1#32).toNat < repr1.length :=
        hrp1_len.symm ▸ Nat.lt_of_lt_of_le hnoth_lt (Nat.mul_le_mul_left 2 hcv_le)
      obtain ⟨hpr1, hdone1, hkeep1⟩ := pop_loop2_inv_step hcv_le hrp' htr' hj_ge hoth_get
        hoth_lt hmin_lt hmin_ne_ff hoth_eq_min hlp2.1 hlp2.2.2.2.1 hlp2.2.2.2.2
      refine tp_wp_ld32 rfl (tp_ld_scc hj_scc hml) <|
        tp_wp_st32_z (P := tpHeap h hcur hp vs repr1 units' trc' R)
          (tp_st_l hml fun a => tp_st_l a fun a => tp_st_l a fun a => tp_st_l a fun a =>
            tp_st_l a (tp_st_r min_l hoth_rp)) fun m1 hm1 =>
        tp_wp_st32_z (P := tpHeap h hcur hp vs repr1 units' trc1 R)
          (tp_st_l hm1 (tp_st_r 0xFFFFFFFF#32 hoth_tr)) fun m2 hm2 =>
        head_wp_xor rfl rfl <| tp_wp_ld32_z
          (tp_ld_l hm2 fun a => tp_ld_l a fun a => tp_ld_l a fun a => tp_ld_l a fun a =>
            tp_ld_l a (tp_ld_r hnoth_rp1)) <| tp_jnz_eq ?_ ?_
      · intro hro_eq
        have hunsat : (cnfOfClauses F_cur).Unsat := by
          have hro_get : repr1[(other ^^^ 1#32).toNat]?.getD 0xFFFFFFFF#32 = min_l := by
            rw [List.getElem?_eq_getElem hnoth_rp1, Option.getD_some]; exact hro_eq
          have hno_eq := (hpr1 (other ^^^ 1#32).toNat hnoth_lt (hro_get.symm ▸ hmin_ne_ff)).2
          rw [hro_get, bv32_xor1_toNat] at hno_eq; exact litEquiv_contra_unsat hoth_eq_min hno_eq
        refine wp_join0 (tpUnitJoinPost F_cur h hp vs repr1 trc1 R) ?_ ?_
        · rintro _ m3 ⟨rsz2, units2, hun2, hrsz2, hus2, hm3⟩
          let h3 := (h.set_res_sz rsz2).set_inconsistent 0#64
          have hh2 : h3.set_inconsistent 1#64 = (h.set_res_sz rsz2).set_inconsistent 1#64 := by
            dsimp only [h3]; cases h; rfl
          refine tp_wp_st_hdr (by decide) h3.slice_inconsistent
            (h3.set_inconsistent_toBytes 1#64) hm3 fun m4 hm4 =>
            head_wp_jump rfl rfl <| hB (failed_b, j, ()) m4
              ⟨1#64, rsz2, repr1, trc1, units2, hrp1_len, htr1_len, hun2, hrsz2, hpr1, hus2,
               Or.inr rfl, fun _ => hunsat, (fun h0 => by cases h0), hh2 ▸ hm4⟩
        · intro _ hJ
          refine tp_wp_hdr (by decide) hcur.slice_res_sz hm2 <|
            tp_wp_hdr (by decide) hcur.slice_max_vars hm2 <| tp_jnz_ult ?_ fun _ =>
              head_wp_jump rfl rfl <| hJ m2 ⟨res_sz', units', hun', hrsz', hlp2.2.1, hm2⟩
          intro hrsz_lt_raw
          exact tp_wp_hdr (by decide) hcur.slice_res_sz hm2 <| head_wp_mul rfl rfl <|
            head_wp_add rfl rfl <| tp_push_unit_store_wp min_l hmx_u64 hun'
              (hmv_eq ▸ hrs_eq ▸ hrsz_lt_raw) hmin_lt
              (CNF.entails_clause_def.mpr fun α hα =>
                absurd hα (CNF.unsat_iff_not_sat.mp hunsat α)) hlp2.2.1 hm2 hJ
      · intro _
        refine wp_join_group (ts := [.bool])
          (fun p1 m3 => (p1.fst = false → mark_root ≠ 0xFFFFFFFF#32) ∧
            tpUnitJoinPost F_cur h hp vs repr1 trc1 R m3) ?_ ?_
        · rintro _ ⟨fb', ⟨⟩⟩ m3 ⟨hfb2, rsz2, units2, hun2, hrsz2, hus2, hm3⟩
          refine head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            hL (h.tmp_cnt.toNat - (j + 1#64).toNat) (fb', j + 1#64, ()) m3
              (by rw [hj1]; exact Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self _))
              ⟨rsz2, repr1, trc1, units2, rfl,
               hj1 ▸ Nat.le_succ_of_le hj_ge, hj1 ▸ Nat.succ_le_of_lt hj_lt,
               hrp1_len, htr1_len, hun2, hrsz2,
               ⟨hpr1, hus2, hfb2,
                fun i hi1 hi2 => hdone1 i hi1 (hj1 ▸ hi2),
                fun l hl hall => hkeep1 l hl fun i hi1 hi2 => hall i hi1 (hj1 ▸ hi2)⟩, hm3⟩
        · intro J hJ
          have hskip : wp Γ Q X (.jump J (Arg.var failed_b, ())) m2 :=
            head_wp_jump rfl rfl <| hJ (failed_b, ()) m2
              ⟨hlp2.2.2.1, res_sz', units', hun', hrsz', hlp2.2.1, hm2⟩
          refine head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
            (fun _ => head_wp_jnz rfl (fun _ => hskip) ?_) (fun _ => hskip)
          intro hfb_f
          have hmr_ne : mark_root ≠ 0xFFFFFFFF#32 := hlp2.2.2.1 hfb_f
          have hnoth_tmk : (other ^^^ 1#32).toNat < vs.tarjan_mark.length :=
            htmk_len.symm ▸ Nat.lt_of_lt_of_le hnoth_lt (Nat.mul_le_mul_left 2 hcv_le)
          refine head_wp_xor rfl rfl <|
            tp_wp_ld32_z (tp_ld_l hm2 fun a => tp_ld_l a (tp_ld_r hnoth_tmk)) <|
            head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl ?_ (fun _ => hskip)
          intro hle_b
          have hle_oth := of_decide_eq_true hle_b
          have hent_rf :
              (cnfOfClauses F_cur).EntailsClause (cnfClause [(root_lit ^^^ 1#32).toNat]) := by
            have hbr1 : BinReach (cnfOfClauses F_cur) root_lit.toNat other.toNat :=
              hoth_get.symm ▸ (hreach hmr_ne).1 j.toNat hj_ge hj_lt
            have hbr2 : BinReach (cnfOfClauses F_cur) root_lit.toNat (litNeg other.toNat) := by
              have hmr_le : mark_root.toNat ≤
                  (vs.tarjan_mark[(other ^^^ 1#32).toNat]?.getD 0#32).toNat := by
                rw [List.getElem?_eq_getElem hnoth_tmk, Option.getD_some]; exact hle_oth
              have h2 := (hreach hmr_ne).2 (other ^^^ 1#32).toNat hnoth_lt hmr_le
              rwa [bv32_xor1_toNat] at h2
            rw [bv32_xor1_toNat]; exact binReach_failed_of_pair hbr1 hbr2
          refine wp_join0 (tpUnitJoinPost F_cur h hp vs repr1 trc1 R)
            (fun _ m3 hp3 => head_wp_jump rfl rfl <|
              hJ (true, ()) m3 ⟨(fun hf => by cases hf), hp3⟩)
            fun _ hJ2 => tp_wp_hdr (by decide) hcur.slice_res_sz hm2 <|
              tp_wp_hdr (by decide) hcur.slice_max_vars hm2 <| tp_jnz_ult ?_ fun _ =>
                head_wp_jump rfl rfl <| hJ2 m2 ⟨res_sz', units', hun', hrsz', hlp2.2.1, hm2⟩
          intro hrsz_lt_raw
          exact tp_wp_hdr (by decide) hcur.slice_res_sz hm2 <| head_wp_mul rfl rfl <|
            head_wp_add rfl rfl <| head_wp_xor rfl rfl <|
            tp_push_unit_store_wp (root_lit ^^^ 1#32) hmx_u64 hun' (hmv_eq ▸ hrs_eq ▸ hrsz_lt_raw)
              (by rw [bv32_xor1_toNat]; exact litNeg_lt_two_mul hroot_lt) hent_rf hlp2.2.1 hm2 hJ2
    · intro _ L _ hL
      have hh0 : (h.set_res_sz h.res_sz).set_inconsistent 0#64 = h := by rw [← hinc0]; cases h; rfl
      refine head_wp_jump rfl rfl <|
        hL (h.tmp_cnt.toNat - k.toNat) (mark_root == 0xFFFFFFFF#32, k, ()) m
          ⟨h.res_sz, vs.repr, vs.tarjan_reach, vs.shrink_stk, rfl,
           hk_eq ▸ Nat.le_refl k0, hk_eq ▸ Nat.le_of_lt hk0_lt,
           hrp_len, htrc_len, hun_len, hrsz_le,
           ⟨hrepr_inv, hunits_inv, beq_eq_false_iff_ne.mp,
            fun _ hi1 hi2 => absurd (Nat.lt_of_le_of_lt hi1 hi2) (hk_eq ▸ Nat.lt_irrefl k0),
            fun _ _ _ => ⟨rfl, rfl⟩⟩, hh0.symm ▸ hm⟩
  · rintro B L _ ⟨k, min_l, ⟨⟩⟩ ml hB hL ⟨rfl, rfl, hk_gt, hk_le, hmin_lt, hmin_eq⟩
    have hk_pos : 0 < k.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hk_gt
    have hk_sub : (k - 1#64).toNat = k.toNat - 1 := Common.bv64_sub1_toNat hk_pos
    have hk_lt_tc : k.toNat - 1 < h.tmp_cnt.toNat :=
      Nat.lt_of_lt_of_le (Nat.sub_lt hk_pos (by decide)) hk_le
    have hk_scc : k.toNat - 1 < vs.work_stk1.length :=
      hscc_len.symm ▸ Nat.lt_of_lt_of_le hk_lt_tc htc_mv
    let x := vs.work_stk1[k.toNat - 1]'hk_scc
    have hx_get : x = vs.work_stk1[k.toNat - 1]?.getD 0#32 := by
      simp [x, List.getElem?_eq_getElem hk_scc]
    have hx_lt : x.toNat < 2 * h.cur_vars.toNat := hx_get ▸ hscc_lt (k.toNat - 1) hk_lt_tc
    have hx_eq : LitEquiv (cnfOfClauses F_cur) x.toNat lit.toNat :=
      hx_get ▸ hscc_eq (k.toNat - 1) (Nat.le_sub_one_of_lt hk_gt) hk_lt_tc
    have hk_eq_or_gt : (x = lit → (k - 1#64).toNat = k0) ∧ (x ≠ lit → k0 < (k - 1#64).toNat) := by
      rw [hk_sub]
      refine ⟨fun heq => Classical.byContradiction fun hne0 =>
          hk0_last (k.toNat - 1) (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hk_gt) (Ne.symm hne0))
            hk_lt_tc (hx_get ▸ heq),
        fun hne => Classical.byContradiction fun hle0 =>
          hne (by
            have heq0 : k.toNat - 1 = k0 :=
              Nat.le_antisymm (Nat.le_of_not_lt hle0) (Nat.le_sub_one_of_lt hk_gt)
            rw [hx_get, heq0]; exact hk0_eq)⟩
    refine head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun _ => ?_)
      (fun h => absurd hk_pos (Nat.not_lt.mpr (Nat.le_of_not_lt (of_decide_eq_false h))))
    refine head_wp_sub rfl rfl <| tp_wp_ld32 hk_sub (tp_ld_scc hk_scc hm) ?_
    refine wp_join_group (ts := [i32])
      (fun pm mj => m = mj ∧ pm.fst.toNat < 2 * h.cur_vars.toNat ∧
        LitEquiv (cnfOfClauses F_cur) pm.fst.toNat lit.toNat) ?_ ?_
    · rintro _ ⟨min_l', ⟨⟩⟩ mj ⟨rfl, hml_lt, hml_eq⟩
      refine tp_jnz_eq
        (fun heq => head_wp_jump rfl rfl <|
          hB (k - 1#64, min_l', ()) m ⟨rfl, hk_eq_or_gt.1 heq, hml_lt, hml_eq⟩)
        (fun hne => head_wp_jump rfl rfl <|
          hL (k - 1#64).toNat (k - 1#64, min_l', ()) m
            (hk_sub ▸ Nat.sub_lt hk_pos (by decide))
            ⟨rfl, rfl, hk_eq_or_gt.2 hne, hk_sub ▸ Nat.le_of_lt hk_lt_tc, hml_lt, hml_eq⟩)
    · intro _ hJ
      exact tp_jnz_ult
        (fun _ => head_wp_jump rfl rfl <| hJ (x, ()) m ⟨rfl, hx_lt, hx_eq⟩)
        (fun _ => head_wp_jump rfl rfl <| hJ (min_l, ()) m ⟨rfl, hmin_lt, hmin_eq⟩)
  · intro _ L _ hL
    exact head_wp_jump rfl rfl <| hL h.tmp_cnt.toNat (h.tmp_cnt, lit, ()) m
      ⟨rfl, rfl, hk0_lt, Nat.le_refl _, hlit_lt, LitEquiv.refl _ _⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
