/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractGatesHelpers
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Init & Pass-0 Step Proofs for `kissat_congruence_extract_gates`
(`Proofs.Congruence.ExtractGatesHelpers2`)

Small-footprint `O(1)` `FC.Head` proofs (`0` `FullMem`, `0` `Proof.*`) for:
1. `eg_init_wp`: zeroing `tarjan_reach[0 ..< 2 * cur_vars)` and initializing hash table.
2. `eg_pass0_ht_wp`: open-addressed hash-table insertion step.
3. `eg_pass0_cas9_ht_wp`: CAS-9 literal sorting, `tarjan_reach` counts, and HT insert.
4. `eg_pass0_c5_collect_wp` and `eg_pass0_wp`: full Pass-0 arena scan loop.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Congruence

/-! ## 1. Shared Compact IR Builders & `O(1)` `FC.Head` Micro-Kit -/

@[expose] public noncomputable def egL1 {V : Ty → Type} {L : List Ty → Type} {r s : Ty}
    (c : OpCode [r] [s]) (a : Arg V r) (k : V s → Expr V L [i64]) : Expr V L [i64] :=
  .let_ { sig := [r], code := c, args := (a, ()) } fun (x, ()) => k x

@[expose] public noncomputable def egL2 {V : Ty → Type} {L : List Ty → Type} {r1 r2 s : Ty}
    (c : OpCode [r1, r2] [s]) (a : Arg V r1) (b : Arg V r2)
    (k : V s → Expr V L [i64]) : Expr V L [i64] :=
  .let_ { sig := [r1, r2], code := c, args := (a, (b, ())) } fun (x, ()) => k x

@[expose] public noncomputable def egCmp32 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (a b : Arg V i32) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .let_ { sig := [i32, i32], code := .cmp op i32 .bool (by decide), args := (a, (b, ())) }
    fun (x, ()) => k x

@[expose] public noncomputable def egCmp64 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (a b : Arg V i64) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .let_ { sig := [i64, i64], code := .cmp op i64 .bool (by decide), args := (a, (b, ())) }
    fun (x, ()) => k x

@[expose] public noncomputable def egLd32Idx {V : Ty → Type} {L : List Ty → Type}
    (base idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
  egL2 (.mul i64) (.var idx) (.imm (4 : BitVec 64)) fun off =>
  egL2 (.add i64) (.var base) (.var off) fun ptr => .load i32 (.var ptr) k

@[expose] public noncomputable def egLd8 {V : Ty → Type} {L : List Ty → Type}
    (base : V i64) (idx : V i32) (k : V i8 → Expr V L [i64]) : Expr V L [i64] :=
  egL1 (.zext 32 64) (.var idx) fun i64v =>
  egL2 (.add i64) (.var base) (.var i64v) fun ptr => .load i8 (.var ptr) k

@[expose] public noncomputable def egSgn0 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x : V i8) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  egL1 (.trunc 32 8) (.imm (0 : BitVec 32)) fun a =>
  egL1 (.sext 8 32) (.var x) fun b =>
  egL1 (.sext 8 32) (.var a) fun c => egCmp32 op (.var b) (.var c) k

private def EgMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R

section Kit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem eg_arrset_rest_set_tr (h : FullHdr) (vs : ArrVals) (tr : List (BitVec 32)) :
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort]
      (vs.set .tarjan_reach tr) =
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs :=
  ArrSet.congr_vals fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem eg_arrset_rest_set_scr (h : FullHdr) (vs : ArrVals) (scr : List (BitVec 32)) :
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort]
      (vs.set .scratch_buf scr) =
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs :=
  ArrSet.congr_vals fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem eg_scan_set_tr (h : FullHdr) (vs : ArrVals) (tr : List (BitVec 32)) :
    eg_scan_mem h (vs.set .tarjan_reach tr) =
      array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆ array (t := i32) h.tarjan_reach tr ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs := by
  unfold eg_scan_mem; rw [eg_arrset_rest_set_tr]; rfl

private theorem eg_scan_set_scr (h : FullHdr) (vs : ArrVals) (scr : List (BitVec 32)) :
    eg_scan_mem h (vs.set .scratch_buf scr) =
      array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf scr ⋆
      ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs := by
  unfold eg_scan_mem; rw [eg_arrset_rest_set_scr]; rfl

private theorem eg_set_tr_self (vs : ArrVals) : vs.set .tarjan_reach vs.tarjan_reach = vs := by
  cases vs; rfl
private theorem eg_set_scr_self (vs : ArrVals) : vs.set .scratch_buf vs.scratch_buf = vs := by
  cases vs; rfl
private theorem eg_set_tr_tr (vs : ArrVals) (a b : List (BitVec 32)) :
    (vs.set .tarjan_reach a).set .tarjan_reach b = vs.set .tarjan_reach b := by cases vs; rfl
private theorem eg_set_scr_scr (vs : ArrVals) (a b : List (BitVec 32)) :
    (vs.set .scratch_buf a).set .scratch_buf b = vs.set .scratch_buf b := by cases vs; rfl
private theorem eg_hdr_set_res_sz_self (h : FullHdr) : h.set_res_sz h.res_sz = h := by
  cases h; rfl

private theorem eg_z32_64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem eg_tr64_32 {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
private theorem eg_add32_1 {a : BitVec 32} (h : a.toNat + 1 < 2 ^ 32) :
    (a + 1#32).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem eg_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem eg_add64_1 {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := eg_add64 (b := 1#64) h
private theorem eg_add64_2 {a : BitVec 64} (h : a.toNat + 2 < 2 ^ 64) :
    (a + 2#64).toNat = a.toNat + 2 := eg_add64 (b := 2#64) h
private theorem eg_shl1_64 {a : BitVec 64} (h : 2 * a.toNat < 2 ^ 64) :
    (a <<< (1 : Nat)).toNat = 2 * a.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem eg_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem eg_lit_lt_2mv {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) : l < 2 * mv :=
  Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)
private theorem eg_lt29_lt64 {a n : Nat} (ha : a ≤ n) (hn : n < 2 * 2 ^ 28) : a < 2 ^ 64 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt ha hn) (by decide)
private theorem eg_lt28_lt64 {a n : Nat} (ha : a ≤ n) (hn : n < 2 ^ 28) : a < 2 ^ 64 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt ha hn) (by decide)
private theorem eg_addr_u64 (base idx : BitVec 64) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]; rfl)
private theorem eg_addr_i8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [eg_z32_64, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))])

private theorem eg_ld_l {P R : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (P ⋆ R) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; loadVal_frame hm (hl hp)
private theorem eg_st_l {P P' R : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (P ⋆ R) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ R) (storeMem m t a v) :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; let ⟨hok, hp'⟩ := hs hp
  ⟨storeOk_frame hm hok, sep_eq_subst hp' (storeMem_frame hm hok v)⟩
private theorem eg_mid_ld {A B C : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (A ⋆ B ⋆ C) m) (hl : ∀ {m1}, B m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  eg_ld_l h fun h1 => eg_ld_l (sep_comm A B ▸ h1) hl
private theorem eg_mid_st {A B B' C : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (A ⋆ B ⋆ C) m) (hs : ∀ {m1}, B m1 → storeOk m1 t a ∧ B' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A ⋆ B' ⋆ C) (storeMem m t a v) :=
  eg_st_l h fun h1 =>
    let ⟨hok, h'⟩ := eg_st_l (sep_comm A B ▸ h1) hs; ⟨hok, sep_comm B' A ▸ h'⟩
private theorem eg_ld_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (h : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P _ ▸ h)
private theorem eg_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (h : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ h); ⟨h1, sep_comm _ P ▸ h2⟩

private theorem eg_ld_hdr_mem {hp val : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {off : Nat} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : EgMem hp h vs R m) :
    loadVal m i64 (hp + BitVec.ofNat 64 off) = some val :=
  eg_ld_l hm fun h1 => eg_ld_l h1 fun hh => by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : bytes hp h.toBytes _ := hh
    rw [hsp] at hm1; exact loadVal_cell64 hm1

private theorem eg_ld_arena {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {i : Nat} (hm : EgMem hp h vs R m) (hi : i < vs.arena.length) :
    loadVal m i32 (h.arena + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.arena[i]'hi) :=
  eg_mid_ld hm fun h1 => eg_ld_l (eg_mem_eq_scan h vs ▸ h1) fun h1 => eg_ld_l h1 fun h1 =>
    eg_ld_l h1 fun h1 => eg_ld_l h1 fun h1 => eg_ld_l h1 fun h1 =>
    eg_ld_l h1 fun h1 => loadVal_array (by decide) hi h1

private theorem eg_ld_vals {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {i : Nat} (hm : EgMem hp h vs R m) (hi : i < vs.values.length) :
    loadVal m i8 (h.values + BitVec.ofNat 64 (i8.bytes * i)) = some (vs.values[i]'hi) :=
  eg_mid_ld hm fun h1 => eg_ld_l (eg_mem_eq_scan h vs ▸ h1) fun h1 => eg_ld_l h1 fun h1 =>
    eg_ld_l h1 fun h1 => eg_ld_l h1 fun h1 => eg_ld_l h1 fun h1 =>
    eg_ld_l h1 fun h1 => eg_ld_r (by decide) hi h1

private theorem eg_ld_tr {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {i : Nat} (hm : EgMem hp h vs R m) (hi : i < vs.tarjan_reach.length) :
    loadVal m i32 (h.tarjan_reach + BitVec.ofNat 64 (i32.bytes * i)) =
      some (vs.tarjan_reach[i]'hi) :=
  eg_mid_ld hm fun h1 => eg_ld_l (eg_mem_eq_scan h vs ▸ h1) fun h1 => eg_ld_l h1 fun h1 =>
    eg_ld_r (by decide) hi h1

private theorem eg_st_tr {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {i : Nat} (v : BitVec 32) (hm : EgMem hp h vs R m) (hi : i < vs.tarjan_reach.length) :
    storeOk m i32 (h.tarjan_reach + BitVec.ofNat 64 (i32.bytes * i)) ∧
    EgMem hp h (vs.set .tarjan_reach (vs.tarjan_reach.set i v)) R
      (storeMem m i32 (h.tarjan_reach + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  eg_mid_st hm fun h1 => by
    rw [eg_mem_eq_scan] at h1; unfold eg_scan_mem at h1
    obtain ⟨hok, h'⟩ := eg_st_l h1 fun h2 => eg_st_l h2 fun h3 => eg_st_r v (by decide) hi h3
    exact ⟨hok, (eg_mem_eq_scan h _).symm ▸ (eg_scan_set_tr h vs _).symm ▸ h'⟩

private theorem eg_ld_scr {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {i : Nat} (hm : EgMem hp h vs R m) (hi : i < vs.scratch_buf.length) :
    loadVal m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) =
      some (vs.scratch_buf[i]'hi) :=
  eg_mid_ld hm fun h1 => eg_ld_l (eg_mem_eq_scan h vs ▸ h1) fun h1 => eg_ld_r (by decide) hi h1

private theorem eg_st_scr {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {i : Nat} (v : BitVec 32) (hm : EgMem hp h vs R m) (hi : i < vs.scratch_buf.length) :
    storeOk m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) ∧
    EgMem hp h (vs.set .scratch_buf (vs.scratch_buf.set i v)) R
      (storeMem m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  eg_mid_st hm fun h1 => by
    rw [eg_mem_eq_scan] at h1; unfold eg_scan_mem at h1
    obtain ⟨hok, h'⟩ := eg_st_l h1 fun h2 => eg_st_r v (by decide) hi h2
    exact ⟨hok, (eg_mem_eq_scan h _).symm ▸ (eg_scan_set_scr h vs _).symm ▸ h'⟩

private theorem eg_wp_ld_hdr {hp val : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {off : Nat} {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : EgMem hp h vs R m)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (egL2 (.add i64) (.var hp) (.imm (BitVec.ofNat 64 off)) fun p =>
      .load i64 (.var p) k) m :=
  head_wp_add rfl rfl <| head_wp_load (addr := hp + BitVec.ofNat 64 off) rfl
    (eg_ld_hdr_mem hoff hslice hm) hk

private theorem eg_wp_ld32Idx {arr idx : BitVec 64} {i : Nat} {v : BitVec 32}
    {k : BitVec 32 → Expr Val Cont [i64]} (hi : idx.toNat = i)
    (hl : loadVal m i32 (arr + BitVec.ofNat 64 (i32.bytes * i)) = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (egLd32Idx arr idx k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load (addr := arr + idx * 4#64) rfl (by rw [eg_addr_u64, hi]; exact hl) hk

private theorem eg_wp_st32Idx {arr idx : BitVec 64} {i : Nat} {v : Arg Val i32} {val : BitVec 32}
    {k : Expr Val Cont [i64]} {P : Mem 64 → Prop} (hv : v.val = val) (hi : idx.toNat = i)
    (hs : storeOk m i32 (arr + BitVec.ofNat 64 (i32.bytes * i)) ∧
      P (storeMem m i32 (arr + BitVec.ofNat 64 (i32.bytes * i)) val))
    (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (egL2 (.mul i64) (.var idx) (.imm (4 : BitVec 64)) fun off =>
      egL2 (.add i64) (.var arr) (.var off) fun ptr => .store (t := i32) v (.var ptr) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| by
    have ha : arr + idx * 4#64 = arr + BitVec.ofNat 64 (i32.bytes * i) := by rw [eg_addr_u64, hi]
    exact ⟨ha.symm ▸ hs.1, hk _ (hv ▸ ha.symm ▸ hs.2)⟩

private theorem eg_wp_ld8 {arr : BitVec 64} {idx : BitVec 32} {v : BitVec 8}
    {k : BitVec 8 → Expr Val Cont [i64]}
    (hl : loadVal m i8 (arr + BitVec.ofNat 64 (i8.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (egLd8 arr idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_load (addr := arr + idx.setWidth 64) rfl (eg_addr_i8 arr idx ▸ hl) hk

private theorem eg_wp_sgn0 {op : CmpOp} {v : BitVec 8} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (egSgn0 op v fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_trunc_lit (by decide) rfl <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_bits rfl rfl <|
    head_wp_jnz rfl (fun _ => hT) (fun _ => hF)

private theorem eg_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem eg_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ule (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

private theorem eg_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem eg_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .uge (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

private theorem eg_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem eg_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

end Kit

/-! ## 2. Initialization (`eg_init_wp`) -/

@[expose] public noncomputable def egInitExpr {V : Ty → Type} {L : List Ty → Type}
    (hp g_cap lcnt scr nlits : V i64)
    (k : Tup V [i64, i64] → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun (Jl, ()) => .cons (fun (li, ()) =>
    egCmp64 .ult (.var li) (.var nlits) fun cl => .jnz (.var cl) (
      egL2 (.mul i64) (.var li) (.imm (4 : BitVec 64)) fun off =>
      egL2 (.add i64) (.var lcnt) (.var off) fun ptr =>
      .store (t := i32) (.imm (0 : BitVec 32)) (.var ptr) (
      egL2 (.add i64) (.var li) (.imm (1 : BitVec 64)) fun li1 => .jump Jl (.var li1, ()))) (
    .group (sig := [[i64]]) (fun (_Jm, ()) => .cons (fun (ht_max, ()) =>
      .group (sig := [[i64, i64]]) (fun (_Jsz, ()) => .cons k .nil) fun (Js, ()) =>
      egCmp64 .uge (.var ht_max) (.imm (64 : BitVec 64)) fun c64 => .jnz (.var c64) (
        egL2 (.add i64) (.var hp) (.imm (488 : BitVec 64)) fun pnir =>
        .load i64 (.var pnir) fun nir =>
        egL2 (.add i64) (.var nir) (.imm (16 : BitVec 64)) fun n16 =>
        egL2 (.mul i64) (.var n16) (.imm (3 : BitVec 64)) fun tgt =>
        .group (sig := [[i64]]) (fun (Jd, ()) => .cons (fun (ht_sz, ()) =>
          .group (sig := [[]]) (fun (_Jh, ()) => .cons (fun () =>
            egL2 (.mul i64) (.var ht_sz) (.imm (3 : BitVec 64)) fun sz3 =>
            egL1 (.sext 32 64) (.imm (2 : BitVec 32)) fun s2 =>
            egL2 (.lshr i64) (.var sz3) (.var s2) fun ht_lim =>
            .group (sig := [[i64]]) (fun (Jhi, ()) => .cons (fun (hi, ()) =>
              egCmp64 .ult (.var hi) (.var ht_sz) fun chi => .jnz (.var chi) (
                egL2 (.add i64) (.var g_cap) (.var hi) fun hidx =>
                egL2 (.mul i64) (.var hidx) (.imm (4 : BitVec 64)) fun hoff =>
                egL2 (.add i64) (.var scr) (.var hoff) fun hptr =>
                .store (t := i32) (.imm (4294967295 : BitVec 32)) (.var hptr) (
                egL2 (.add i64) (.var hi) (.imm (1 : BitVec 64)) fun hi1 =>
                .jump Jhi (.var hi1, ()))) (
              .jump Js (.var ht_sz, (.var ht_lim, ())))) .nil) fun (Jhi, ()) =>
            .jump Jhi (.imm (0 : BitVec 64), ())) .nil) fun (Jh, ()) =>
          egL1 (.sext 32 64) (.imm (1 : BitVec 32)) fun s1 =>
          egL2 (.shl i64) (.var ht_sz) (.var s1) fun sz2 =>
          egCmp64 .ule (.var sz2) (.var ht_max) fun c1 => .jnz (.var c1) (
            egCmp64 .ult (.var ht_sz) (.var tgt) fun c2 => .jnz (.var c2) (
              egL1 (.sext 32 64) (.imm (1 : BitVec 32)) fun s1' =>
              egL2 (.shl i64) (.var ht_sz) (.var s1') fun sz2' =>
              .jump Jd (.var sz2', ())) (
            .jump Jh ())) (.jump Jh ())) .nil) fun (Jd, ()) =>
        .jump Jd (.imm (64 : BitVec 64), ())) (
      .jump Js (.imm (0 : BitVec 64), (.imm (0 : BitVec 64), ())))) .nil) fun (Jm, ()) =>
    egL2 (.add i64) (.var hp) (.imm (928 : BitVec 64)) fun psc =>
    .load i64 (.var psc) fun scap =>
    egCmp64 .ugt (.var scap) (.var g_cap) fun cgt => .jnz (.var cgt) (
      egL2 (.add i64) (.var hp) (.imm (928 : BitVec 64)) fun psc' =>
      .load i64 (.var psc') fun scap' =>
      egL2 (.sub i64) (.var scap') (.var g_cap) fun df =>
      .jump Jm (.var df, ())) (
    .jump Jm (.imm (0 : BitVec 64), ())))) .nil) fun (Jl, ()) =>
  .jump Jl (.imm (0 : BitVec 64), ())

public theorem eg_init_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs1 : ArrVals} {hp g_start g_cap nlits : BitVec 64}
    {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (inv1 : EgInv F0 F_cur h vs1)
    (hgs : g_start.toNat ≤ g_cap.toNat) (hgcap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hnl : nlits.toNat = 2 * h.cur_vars.toNat)
    (hseq0 : CongGateSeqOk 64 F_cur h.cur_vars.toNat vs1.scratch_buf g_start.toNat 0)
    (hm1 : (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs1 ⋆ R) m1)
    (hK : ∀ vs2 (p_sz : Tup Val [i64, i64]) m2,
      EgInv F0 F_cur h vs2 →
      vs2.arena = vs1.arena → vs2.values = vs1.values →
      vs2.watch_vec = vs1.watch_vec → vs2.watch_stk = vs1.watch_stk →
      vs2.work_stk1 = vs1.work_stk1 → vs2.work_stk2 = vs1.work_stk2 →
      vs2.red_refs = vs1.red_refs →
      CongClHtInv h vs2 g_cap.toNat p_sz.1.toNat →
      (64 ≤ p_sz.1.toNat →
        p_sz.2.1.toNat < p_sz.1.toNat ∧
        p_sz.1.toNat ≤ egHtEmptyCnt vs2.scratch_buf g_cap.toNat p_sz.1.toNat) →
      CongGateSeqOk 64 F_cur h.cur_vars.toNat vs2.scratch_buf g_start.toNat 0 →
      (∀ idx < g_start.toNat, vs2.scratch_buf[idx]? = vs1.scratch_buf[idx]?) →
      (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs2 ⋆ R) m2 →
      wp Γ Q X (k p_sz) m2) :
    wp Γ Q X (egInitExpr hp g_cap h.tarjan_reach h.scratch_buf nlits k) m1 := by
  have hmx : h.max_vars.toNat < 2 * 2 ^ 28 := inv1.bounds.max_vars_lt
  have hsc : h.scratch_cap.toNat < 2 ^ 28 := inv1.caps.scratch_cap_lt
  have hcv_le := inv1.bounds.cur_vars_le
  have h2mv_64 : 2 * h.max_vars.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx (by decide)) (by decide)
  have htrl : vs1.tarjan_reach.length = 2 * h.max_vars.toNat :=
    inv1.arr_lens .tarjan_reach (by decide)
  have hscrl : vs1.scratch_buf.length = h.scratch_cap.toNat :=
    inv1.arr_lens .scratch_buf (by decide)
  unfold egInitExpr
  refine wp_loop_inv (ts := [i64])
    (fun (li, ()) ml => li.toNat ≤ 2 * h.cur_vars.toNat ∧ ∃ tr' : List (BitVec 32),
      tr'.length = 2 * h.max_vars.toNat ∧ EgMem hp h (vs1.set .tarjan_reach tr') R ml)
    (fun (li, ()) _ => 2 * h.cur_vars.toNat - li.toNat)
    (fun Jl hJl => head_wp_jump rfl rfl <| hJl (0#64, ()) m1
      ⟨Nat.zero_le _, vs1.tarjan_reach, htrl, (eg_set_tr_self vs1).symm ▸ hm1⟩) ?_
  rintro Jl ⟨li, ⟨⟩⟩ ml ⟨_, tr', htrl', hml⟩ ihl
  dsimp only [Blocks.get]
  refine eg_jnz_ult rfl rfl (fun (hli_lt : li.toNat < nlits.toNat) => ?_) (fun _ => ?_)
  · rw [hnl] at hli_lt
    have hli_tr : li.toNat < (vs1.set .tarjan_reach tr').tarjan_reach.length :=
      htrl'.symm ▸ eg_lit_lt_2mv hli_lt hcv_le
    have hli1 : (li + 1#64).toNat = li.toNat + 1 :=
      eg_add64_1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hli_lt)
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv_le) h2mv_64))
    refine eg_wp_st32Idx rfl rfl (eg_st_tr 0#32 hml hli_tr) fun m2 hm2 =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        ihl (li + 1#64, ()) m2 (by dsimp only; rw [hli1]; exact eg_sub_succ hli_lt)
          ⟨hli1.symm ▸ Nat.succ_le_of_lt hli_lt, tr'.set li.toNat 0#32,
            List.length_set.trans htrl', eg_set_tr_tr vs1 tr' _ ▸ hm2⟩
  · let vs_tr := vs1.set .tarjan_reach tr'
    have inv_tr : EgInv F0 F_cur h vs_tr := egInv_with_tr inv1 htrl'
    refine wp_join_group (ts := [i64])
      (fun (ht_max, ()) mm => mm = ml ∧ ht_max.toNat = h.scratch_cap.toNat - g_cap.toNat) ?_
      fun Jm hJm => eg_wp_ld_hdr (by decide) (FullHdr.slice_scratch_cap h) hml <|
        eg_jnz_ugt rfl rfl
          (fun _ => eg_wp_ld_hdr (by decide) (FullHdr.slice_scratch_cap h) hml <|
            head_wp_sub rfl rfl <| head_wp_jump rfl rfl <| hJm (h.scratch_cap - g_cap, ()) ml
              ⟨rfl, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hgcap)⟩)
          (fun hle => head_wp_jump rfl rfl <| hJm (0#64, ()) ml
            ⟨rfl, (Nat.sub_eq_zero_of_le hle).symm⟩)
    rintro _ ⟨ht_max, ⟨⟩⟩ mm ⟨hmm, hmax_eq⟩; subst mm
    refine wp_join_group (ts := [i64, i64])
      (fun (ht_sz, ht_lim, ()) m2 => ∃ scr' : List (BitVec 32),
        scr'.length = h.scratch_cap.toNat ∧
        CongClHtInv h (vs_tr.set .scratch_buf scr') g_cap.toNat ht_sz.toNat ∧
        (64 ≤ ht_sz.toNat → ht_lim.toNat < ht_sz.toNat ∧
          ht_sz.toNat ≤ egHtEmptyCnt scr' g_cap.toNat ht_sz.toNat) ∧
        CongGateSeqOk 64 F_cur h.cur_vars.toNat scr' g_start.toNat 0 ∧
        (∀ idx < g_start.toNat, scr'[idx]? = vs_tr.scratch_buf[idx]?) ∧
        EgMem hp h (vs_tr.set .scratch_buf scr') R m2)
      (fun _ (ht_sz, ht_lim, ()) m2 ⟨scr', hscrl', hcl', hlim', hseq', hpref', hm2⟩ =>
        hK (vs_tr.set .scratch_buf scr') (ht_sz, ht_lim, ()) m2 (egInv_with_scr inv_tr hscrl')
          rfl rfl rfl rfl rfl rfl rfl hcl' hlim' hseq' hpref' hm2)
      fun Jsz hJsz => eg_jnz_uge rfl rfl (fun (hm64 : 64 ≤ ht_max.toNat) => ?_) (fun _ =>
        head_wp_jump rfl rfl <| hJsz (0#64, 0#64, ()) ml
          ⟨vs_tr.scratch_buf, hscrl, fun h => absurd h (by decide), fun h => absurd h (by decide),
            hseq0, fun _ _ => rfl, (eg_set_scr_self vs_tr).symm ▸ hml⟩)
    refine eg_wp_ld_hdr (by decide) (FullHdr.slice_num_irred h) hml <|
      head_wp_add rfl rfl <| head_wp_mul rfl rfl ?_
    refine wp_loop_inv (ts := [i64])
      (fun (ht_sz, ()) md => md = ml ∧ 64 ≤ ht_sz.toNat ∧ ht_sz.toNat ≤ ht_max.toNat ∧
        ∃ p : Nat, 6 ≤ p ∧ ht_sz.toNat = 2 ^ p)
      (fun (ht_sz, ()) _ => ht_max.toNat - ht_sz.toNat)
      (fun Jd hJd => head_wp_jump rfl rfl <| hJd (64#64, ()) ml
        ⟨rfl, by decide, hm64, 6, by decide, rfl⟩) ?_
    rintro Jd ⟨ht_sz, ⟨⟩⟩ md ⟨hmd, h64, hle, p, hp6, hp_eq⟩ ihd; subst md
    dsimp only [Blocks.get]
    have hht_sc : ht_sz.toNat < 2 ^ 28 :=
      Nat.lt_of_le_of_lt (Nat.le_trans hle (hmax_eq.symm ▸ Nat.sub_le _ _)) hsc
    have hsh1 : (ht_sz <<< (1 : Nat)).toNat = 2 * ht_sz.toNat :=
      eg_shl1_64 (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hht_sc (by decide)) (by decide))
    refine wp_join0 (fun mh => ml = mh) ?_ fun Jh hJh =>
      head_wp_sext_lit (by decide) rfl <| head_wp_shl_imm rfl rfl <|
      eg_jnz_ule rfl rfl (fun (h2le : (ht_sz <<< (1 : Nat)).toNat ≤ ht_max.toNat) =>
        eg_jnz_ult rfl rfl (fun _ =>
          head_wp_sext_lit (by decide) rfl <| head_wp_shl_imm rfl rfl <| head_wp_jump rfl rfl <|
            ihd (ht_sz <<< (1 : Nat), ()) ml
              (by dsimp only; rw [hsh1] at h2le ⊢
                  have hlt : ht_sz.toNat < 2 * ht_sz.toNat := by
                    rw [Nat.two_mul]
                    exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide) h64)
                  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hlt h2le) hlt)
              ⟨rfl, hsh1.symm ▸ Nat.le_trans h64 (Nat.le_mul_of_pos_left _ (by decide)),
                h2le, p + 1, Nat.le_succ_of_le hp6,
                by rw [hsh1, hp_eq, Nat.pow_succ, Nat.mul_comm]⟩)
          (fun _ => head_wp_jump rfl rfl (hJh ml rfl)))
        (fun _ => head_wp_jump rfl rfl (hJh ml rfl))
    rintro _ mh hmh; subst mh
    have hcap_le : g_cap.toNat + ht_sz.toNat ≤ h.scratch_cap.toNat :=
      Nat.add_comm ht_sz.toNat g_cap.toNat ▸ Nat.add_le_of_le_sub hgcap (hmax_eq ▸ hle)
    obtain ⟨_, hlim_lt⟩ := eg_ht_lim_lt h64 hht_sc
    refine head_wp_mul rfl rfl <| head_wp_sext_lit (by decide) rfl <| head_wp_lshr_imm rfl rfl ?_
    refine wp_loop_inv (ts := [i64])
      (fun (hi, ()) mh => hi.toNat ≤ ht_sz.toNat ∧ ∃ scr_h : List (BitVec 32),
        scr_h.length = h.scratch_cap.toNat ∧
        (∀ idx < g_start.toNat, scr_h[idx]? = vs_tr.scratch_buf[idx]?) ∧
        (∀ idx < hi.toNat, scr_h[g_cap.toNat + idx]? = some 0xFFFFFFFF#32) ∧
        EgMem hp h (vs_tr.set .scratch_buf scr_h) R mh)
      (fun (hi, ()) _ => ht_sz.toNat - hi.toNat)
      (fun Jhi hJhi => head_wp_jump rfl rfl <| hJhi (0#64, ()) ml
        ⟨Nat.zero_le _, vs_tr.scratch_buf, hscrl, fun _ _ => rfl,
          fun _ h => absurd h (Nat.not_lt_zero _), (eg_set_scr_self vs_tr).symm ▸ hml⟩) ?_
    rintro Jhi ⟨hi, ⟨⟩⟩ mh ⟨hhi_le, scr_h, hshl, hpref_h, hfill_h, hmh⟩ ihhi
    dsimp only [Blocks.get]
    refine eg_jnz_ult rfl rfl (fun (hhi_lt : hi.toNat < ht_sz.toNat) => ?_)
      (fun (hhi_ge : ht_sz.toNat ≤ hi.toNat) => ?_)
    · have hidx_sc : g_cap.toNat + hi.toNat < h.scratch_cap.toNat :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hhi_lt g_cap.toNat) hcap_le
      have hidx_eq : (g_cap + hi).toNat = g_cap.toNat + hi.toNat :=
        eg_add64 (eg_lt28_lt64 (Nat.le_of_lt hidx_sc) hsc)
      have hhi1 : (hi + 1#64).toNat = hi.toNat + 1 :=
        eg_add64_1 (eg_lt28_lt64 (Nat.succ_le_of_lt hhi_lt) hht_sc)
      have hidx_scr : g_cap.toNat + hi.toNat < (vs_tr.set .scratch_buf scr_h).scratch_buf.length :=
        hshl.symm ▸ hidx_sc
      refine head_wp_add rfl rfl <|
        eg_wp_st32Idx rfl hidx_eq (eg_st_scr 0xFFFFFFFF#32 hmh hidx_scr) fun m' hm' =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          ihhi (hi + 1#64, ()) m' (by dsimp only; rw [hhi1]; exact eg_sub_succ hhi_lt)
            ⟨hhi1.symm ▸ Nat.succ_le_of_lt hhi_lt, scr_h.set (g_cap.toNat + hi.toNat) 0xFFFFFFFF#32,
              List.length_set.trans hshl,
              fun idx hidx => by
                have hne : g_cap.toNat + hi.toNat ≠ idx := Nat.ne_of_gt
                  (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hidx hgs) (Nat.le_add_right _ _))
                rw [List.getElem?_set_ne hne]; exact hpref_h idx hidx,
              fun idx hidx => by
                rw [hhi1] at hidx
                by_cases hcur : idx = hi.toNat
                · subst hcur; exact List.getElem?_set_self (hshl.symm ▸ hidx_sc)
                · rw [List.getElem?_set_ne (fun e => hcur (Nat.add_left_cancel e).symm)]
                  exact hfill_h idx (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hidx) hcur),
              eg_set_scr_scr vs_tr scr_h _ ▸ hm'⟩
    · have hhi_eq : hi.toNat = ht_sz.toNat := Nat.le_antisymm hhi_le hhi_ge
      have hfill_all : ∀ idx < ht_sz.toNat, scr_h[g_cap.toNat + idx]? = some 0xFFFFFFFF#32 :=
        fun idx hidx => hfill_h idx (hhi_eq ▸ hidx)
      have hcnt_all : egHtEmptyCnt scr_h g_cap.toNat ht_sz.toNat = ht_sz.toNat :=
        eg_ht_empty_init hfill_all
      have h0_lt : 0 < ht_sz.toNat := Nat.lt_of_lt_of_le (by decide : 0 < 64) h64
      have hcl_ok : CongClHtInv h (vs_tr.set .scratch_buf scr_h) g_cap.toNat ht_sz.toNat :=
        fun _ => ⟨hcap_le, ⟨p, hp6, hp_eq⟩, ⟨0, h0_lt, hfill_all 0 h0_lt⟩, fun idx hidx => by
          change (let cr := scr_h[g_cap.toNat + idx]?.getD 0xFFFFFFFF#32;
            cr = 0xFFFFFFFF#32 ∨ cr.toNat ∈ arenaClauseRefs vs_tr.arena h.arena_len.toNat)
          rw [hfill_all idx hidx, Option.getD_some]; exact Or.inl rfl⟩
      have hseq' := congGateSeqOk_frame_slice (fun idx _ h => hpref_h idx h) hseq0
      exact head_wp_jump rfl rfl <| hJsz (ht_sz, (ht_sz * 3#64) >>> (2 : Nat), ()) mh
        ⟨scr_h, hshl, hcl_ok, fun _ => ⟨hlim_lt, hcnt_all.symm ▸ Nat.le_refl _⟩,
          hseq', hpref_h, hmh⟩

/-! ## 3. Hash-Table Insert, CAS-9 Sort & Pass-0 Step (`eg_pass0_ht_wp`, `eg_pass0_cas9_ht_wp`) -/

@[expose] public noncomputable def egPass0HtExpr {V : Ty → Type} {L : List Ty → Type}
    (ht_off ht_sz p slot0 ht_cnt scr : V i64) (J : L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun (Js, ()) => .cons (fun (slot, ()) =>
    egL2 (.add i64) (.var ht_off) (.var slot) fun v1 =>
    egLd32Idx scr v1 fun ld =>
    egCmp32 .ne (.var ld) (.imm (4294967295 : BitVec 32)) fun v4 =>
    .jnz (.var v4) (
      egL2 (.add i64) (.var slot) (.imm (1 : BitVec 64)) fun v5 =>
      egL2 (.sub i64) (.var ht_sz) (.imm (1 : BitVec 64)) fun v6 =>
      egL2 (.and i64) (.var v5) (.var v6) fun v7 =>
      .jump Js (.var v7, ())) (
      egL2 (.add i64) (.var ht_off) (.var slot) fun w1 =>
      egL2 (.mul i64) (.var w1) (.imm (4 : BitVec 64)) fun w2 =>
      egL2 (.add i64) (.var scr) (.var w2) fun w3 =>
      egL1 (.trunc 64 32) (.var p) fun p32 =>
      .store (t := i32) (.var p32) (.var w3) (
      egL2 (.add i64) (.var ht_cnt) (.imm (1 : BitVec 64)) fun hc1 =>
      .jump J (.var hc1, ())))) .nil) fun (Js, ()) => .jump Js (.var slot0, ())

private theorem eg_pass0_ht_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs0 : ArrVals} {hp g_start g_cap ht_sz p ht_cnt ht_lim slot0 : BitVec 64}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost} {J : Cont [i64]}
    (inv0 : EgInv F0 F_cur h vs0)
    (hgs : g_start.toNat ≤ g_cap.toNat) (_hgcap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (h64 : 64 ≤ ht_sz.toNat) (hcnt_lim : ht_cnt.toNat < ht_lim.toNat)
    (hlim_sz : ht_lim.toNat < ht_sz.toNat) (hslot0 : slot0.toNat < ht_sz.toNat)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs0.arena h.arena_len.toNat)
    (hht : CongClHtInv h vs0 g_cap.toNat ht_sz.toNat)
    (hemp : ht_sz.toNat ≤ ht_cnt.toNat + egHtEmptyCnt vs0.scratch_buf g_cap.toNat ht_sz.toNat)
    (hmp : EgMem hp h vs0 R mp)
    (hJ : ∀ scr' m', scr'.length = h.scratch_cap.toNat →
      (∀ idx < g_start.toNat, scr'[idx]? = vs0.scratch_buf[idx]?) →
      CongClHtInv h (vs0.set .scratch_buf scr') g_cap.toNat ht_sz.toNat →
      ht_sz.toNat ≤ (ht_cnt + 1#64).toNat + egHtEmptyCnt scr' g_cap.toNat ht_sz.toNat →
      EgMem hp h (vs0.set .scratch_buf scr') R m' → J (ht_cnt + 1#64, ()) m') :
    wp Γ Q X (egPass0HtExpr g_cap ht_sz p slot0 ht_cnt h.scratch_buf J) mp := by
  have hsc : h.scratch_cap.toNat < 2 ^ 28 := inv0.caps.scratch_cap_lt
  have hac : h.arena_cap.toNat < 2 * 2 ^ 28 := inv0.bounds.arena_cap_lt
  have hscrl : vs0.scratch_buf.length = h.scratch_cap.toNat :=
    inv0.arr_lens .scratch_buf (by decide)
  obtain ⟨hbd, ⟨p_ht, hp6, hp_eq⟩, ⟨e, he_lt, he_empty⟩, hrefs⟩ := hht h64
  have hsz_sc : ht_sz.toNat < 2 ^ 28 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hbd) hsc
  have hcnt1_lt : ht_cnt.toNat + 1 < ht_sz.toNat :=
    Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hcnt_lim) hlim_sz
  have hcnt1 : (ht_cnt + 1#64).toNat = ht_cnt.toNat + 1 :=
    eg_add64_1 (eg_lt28_lt64 (Nat.le_of_lt hcnt1_lt) hsz_sc)
  have hwf := (inv0.arena_inv.refs_wf p.toNat hp_ref).1
  have hp_tr : (p.setWidth 32).toNat = p.toNat :=
    eg_tr64_32 (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 3)
      (Nat.le_trans hwf inv0.bounds.arena_len_le)) hac) (by decide))
  unfold egPass0HtExpr
  refine wp_loop_inv (ts := [i64]) (fun (slot, ()) ms => ms = mp ∧ slot.toNat < ht_sz.toNat)
    (fun (slot, ()) _ => (e + ht_sz.toNat - slot.toNat) % ht_sz.toNat)
    (fun Js hJs => head_wp_jump rfl rfl <| hJs (slot0, ()) mp ⟨rfl, hslot0⟩) ?_
  rintro Js ⟨slot, ⟨⟩⟩ ms ⟨hms, hsl_lt⟩ ihs; subst ms
  dsimp only [Blocks.get]
  have hidx_sc : g_cap.toNat + slot.toNat < h.scratch_cap.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsl_lt g_cap.toNat) hbd
  have hidx_arr : g_cap.toNat + slot.toNat < vs0.scratch_buf.length := hscrl.symm ▸ hidx_sc
  have hidx_eq : (g_cap + slot).toNat = g_cap.toNat + slot.toNat :=
    eg_add64 (eg_lt28_lt64 (Nat.le_of_lt hidx_sc) hsc)
  refine head_wp_add rfl rfl <| eg_wp_ld32Idx hidx_eq (eg_ld_scr hmp hidx_arr) <|
    eg_jnz_ne rfl rfl (fun hne => ?_) (fun _ => ?_)
  · have hne_e : slot.toNat ≠ e := fun heq => by
      have hget := he_empty
      rw [← heq, List.getElem?_eq_getElem hidx_arr] at hget
      exact hne (Option.some.inj hget)
    obtain ⟨hst_lt, hst_dec⟩ :=
      eg_ht_probe_step_ok hp6 hp_eq (Nat.lt_trans hsz_sc (by decide)) he_lt hsl_lt hne_e
    exact head_wp_add rfl rfl <| head_wp_sub rfl rfl <| head_wp_and rfl rfl <|
      head_wp_jump rfl rfl <| ihs ((slot + 1#64) &&& (ht_sz - 1#64), ()) mp hst_dec ⟨rfl, hst_lt⟩
  · let scr' := vs0.scratch_buf.set (g_cap.toNat + slot.toNat) (p.setWidth 32)
    have hscrl' : scr'.length = h.scratch_cap.toNat := List.length_set.trans hscrl
    have hpref' : ∀ idx < g_start.toNat, scr'[idx]? = vs0.scratch_buf[idx]? := fun idx hidx =>
      List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hidx hgs)
        (Nat.le_add_right _ _)))
    have hemp' : ht_sz.toNat ≤
        (ht_cnt + 1#64).toNat + egHtEmptyCnt scr' g_cap.toNat ht_sz.toNat := by
      have hs := eg_ht_empty_set (scr := vs0.scratch_buf) (ht_off := g_cap.toNat)
        (v := p.setWidth 32) hsl_lt
      have h1 := Nat.le_trans hemp (Nat.add_le_add_left hs ht_cnt.toNat)
      rw [← Nat.add_assoc, Nat.add_right_comm, ← hcnt1] at h1; exact h1
    have hpos' : 0 < egHtEmptyCnt scr' g_cap.toNat ht_sz.toNat :=
      Nat.pos_of_ne_zero fun hz =>
        Nat.not_lt.mpr (by rw [hcnt1, hz, Nat.add_zero] at hemp'; exact hemp') hcnt1_lt
    have hht' : CongClHtInv h (vs0.set .scratch_buf scr') g_cap.toNat ht_sz.toNat := fun _ =>
      ⟨hbd, ⟨p_ht, hp6, hp_eq⟩, eg_ht_empty_pos hpos', fun idx hidx => by
        change (let cr := scr'[g_cap.toNat + idx]?.getD 0xFFFFFFFF#32;
          cr = 0xFFFFFFFF#32 ∨ cr.toNat ∈ arenaClauseRefs vs0.arena h.arena_len.toNat)
        dsimp only [scr']
        by_cases hi : idx = slot.toNat
        · subst hi
          rw [List.getElem?_set_self hidx_arr, Option.getD_some, hp_tr]; exact Or.inr hp_ref
        · rw [List.getElem?_set_ne (fun e => hi (Nat.add_left_cancel e).symm)]
          exact hrefs idx hidx⟩
    have haddr : h.scratch_buf + (g_cap + slot) * 4#64 =
        h.scratch_buf + BitVec.ofNat 64 (i32.bytes * (g_cap.toNat + slot.toNat)) := by
      rw [eg_addr_u64, hidx_eq]
    have hst := eg_st_scr (p.setWidth 32) hmp hidx_arr
    refine head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_trunc rfl (by decide) ⟨haddr.symm ▸ hst.1, ?_⟩
    exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      hJ scr' _ hscrl' hpref' hht' hemp' (haddr.symm ▸ hst.2)

/-! ## 4. CAS-2, `tarjan_reach` Increment & Pass-0 CAS-9 + HT (`eg_pass0_cas9_ht_wp`) -/

@[expose] public noncomputable def egCas2Expr {V : Ty → Type} {L : List Ty → Type}
    (sw : Arg V i32) (x y : V i32) (k : Tup V [i32, i32, i32] → Expr V L [i64]) :
    Expr V L [i64] :=
  .group (sig := [[i32, i32, i32]]) (fun (_J, ()) => .cons k .nil) fun (Jc, ()) =>
  egCmp32 .ugt (.var x) (.var y) fun cg => .jnz (.var cg)
    (.jump Jc (.var y, (.var x, (.var x, ()))))
    (.jump Jc (.var x, (.var y, (sw, ()))))

private theorem eg_cas2_wp {Γ : Env} {x y : BitVec 32} {sw : Arg Val i32} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i32, i32, i32] → Expr Val Cont [i64]}
    (hk : ∀ x' y' sw', (x', y') = egCas2 x y → (x' = x ∨ x' = y) → (y' = x ∨ y' = y) →
      wp Γ Q X (k (x', (y', (sw', ())))) m) :
    wp Γ Q X (egCas2Expr sw x y k) m := by
  unfold egCas2Expr
  refine wp_join_group (ts := [i32, i32, i32])
    (fun (x', y', _, ()) mc =>
      mc = m ∧ (x', y') = egCas2 x y ∧ (x' = x ∨ x' = y) ∧ (y' = x ∨ y' = y))
    (fun _ (x', y', sw', ()) mc ⟨hmc, hxy, hx', hy'⟩ => hmc.symm ▸ hk x' y' sw' hxy hx' hy')
    fun Jc hJc => eg_jnz_ugt rfl rfl
      (fun (hlt : y.toNat < x.toNat) => head_wp_jump rfl rfl <| hJc (y, x, x, ()) m
        ⟨rfl, by unfold egCas2; rw [ite_eq_left (BitVec.lt_def.mpr hlt)], Or.inr rfl, Or.inl rfl⟩)
      (fun (hle : x.toNat ≤ y.toNat) => head_wp_jump rfl rfl <| hJc (x, y, sw.val, ()) m
        ⟨rfl, by unfold egCas2
                 rw [ite_eq_right (fun h => Nat.not_lt.mpr hle (BitVec.lt_def.mp h))],
          Or.inl rfl, Or.inr rfl⟩)

@[expose] public noncomputable def egTrIncExpr {V : Ty → Type} {L : List Ty → Type}
    (lcnt : V i64) (x : V i32) (k : Expr V L [i64]) : Expr V L [i64] :=
  egL1 (.zext 32 64) (.var x) fun x64' =>
  egL2 (.mul i64) (.var x64') (.imm (4 : BitVec 64)) fun off =>
  egL2 (.add i64) (.var lcnt) (.var off) fun ptr =>
  egL1 (.zext 32 64) (.var x) fun x64 =>
  egLd32Idx lcnt x64 fun old =>
  egL2 (.add i32) (.var old) (.imm (1 : BitVec 32)) fun nxt =>
  .store (t := i32) (.var nxt) (.var ptr) k

private theorem eg_tr_inc_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {hp : BitVec 64} {x : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} {k : Expr Val Cont [i64]}
    (inv : EgInv F0 F_cur h vs) (hx_lt : x.toNat < vs.tarjan_reach.length)
    (hm : EgMem hp h vs R m)
    (hk : ∀ tr' m', tr'.length = 2 * h.max_vars.toNat →
      EgMem hp h (vs.set .tarjan_reach tr') R m' → wp Γ Q X k m') :
    wp Γ Q X (egTrIncExpr h.tarjan_reach x k) m := by
  have htrl : vs.tarjan_reach.length = 2 * h.max_vars.toNat :=
    inv.arr_lens .tarjan_reach (by decide)
  have haddr : h.tarjan_reach + x.setWidth 64 * 4#64 =
      h.tarjan_reach + BitVec.ofNat 64 (i32.bytes * x.toNat) := by rw [eg_addr_u64, eg_z32_64]
  unfold egTrIncExpr
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| eg_wp_ld32Idx (eg_z32_64 x) (eg_ld_tr hm hx_lt) <|
    head_wp_add rfl rfl ?_
  have hst := eg_st_tr ((vs.tarjan_reach[x.toNat]'hx_lt) + 1#32) hm hx_lt
  exact ⟨haddr.symm ▸ hst.1, hk _ _ (List.length_set.trans htrl) (haddr.symm ▸ hst.2)⟩

@[expose] public noncomputable def egPass0Cas9HtExpr {V : Ty → Type} {L : List Ty → Type}
    (g_cap ht_sz ht_cnt ht_lim lcnt scr p : V i64)
    (c0 c1 c2 c3 c4 usz : V i32)
    (J0c : L [i64, i32, i32, i32, i32, i32]) : Expr V L [i64] :=
  egCas2Expr (.imm (0 : BitVec 32)) c0 c1 fun (a0, (a1, (sw1, ()))) =>
  egCas2Expr (.var sw1) c3 c4 fun (b3, (b4, (sw2, ()))) =>
  egCas2Expr (.var sw2) c2 b4 fun (c2', (c4', (sw3, ()))) =>
  egCas2Expr (.var sw3) c2' b3 fun (d2, (d3, (sw4, ()))) =>
  egCas2Expr (.var sw4) a1 c4' fun (e1, (e4, (sw5, ()))) =>
  egCas2Expr (.var sw5) a0 d3 fun (f0, (f3, (sw6, ()))) =>
  egCas2Expr (.var sw6) f0 d2 fun (g0, (g2, (sw7, ()))) =>
  egCas2Expr (.var sw7) e1 f3 fun (h1, (h3, (sw8, ()))) =>
  egCas2Expr (.var sw8) h1 g2 fun (i1, (i2, (_sw9, ()))) =>
  egTrIncExpr lcnt g0 (egTrIncExpr lcnt i1 (egTrIncExpr lcnt i2 (
    .group (sig := [[]]) (fun (_J4, ()) => .cons (fun () =>
      .group (sig := [[]]) (fun (_J5, ()) => .cons (fun () =>
        .group (sig := [[i64]]) (fun (_Jht, ()) => .cons (fun (ht', ()) =>
          .jump J0c (.var ht', (.var g0, (.var i1, (.var i2,
            (.var h3, (.var e4, ()))))))) .nil) fun (Jht, ()) =>
        egCmp64 .uge (.var ht_sz) (.imm (64 : BitVec 64)) fun c_ht64 =>
        .jnz (.var c_ht64) (
          egCmp64 .ult (.var ht_cnt) (.var ht_lim) fun c_lim =>
          .jnz (.var c_lim) (
            egL1 (.zext 32 64) (.var usz) fun u64 =>
            egL2 (.mul i64) (.var u64) (.imm (2654435761 : BitVec 64)) fun hv0 =>
            egL1 (.zext 32 64) (.var g0) fun x0 =>
            egL2 (.xor i64) (.var hv0) (.var x0) fun hx0 =>
            egL2 (.mul i64) (.var hx0) (.imm (2246822519 : BitVec 64)) fun hv1 =>
            egL1 (.zext 32 64) (.var i1) fun x1 =>
            egL2 (.xor i64) (.var hv1) (.var x1) fun hx1 =>
            egL2 (.mul i64) (.var hx1) (.imm (2246822519 : BitVec 64)) fun hv2 =>
            egL1 (.zext 32 64) (.var i2) fun x2 =>
            egL2 (.xor i64) (.var hv2) (.var x2) fun hx2 =>
            egL2 (.mul i64) (.var hx2) (.imm (2246822519 : BitVec 64)) fun hv3 =>
            .group (sig := [[i64]]) (fun (_Jhv4, ()) => .cons (fun (hv4, ()) =>
              .group (sig := [[i64]]) (fun (_Jhv5, ()) => .cons (fun (hv5, ()) =>
                egL1 (.sext 32 64) (.imm (16 : BitVec 32)) fun s16 =>
                egL2 (.lshr i64) (.var hv5) (.var s16) fun shr =>
                egL2 (.xor i64) (.var hv5) (.var shr) fun hv6 =>
                egL2 (.sub i64) (.var ht_sz) (.imm (1 : BitVec 64)) fun mask =>
                egL2 (.and i64) (.var hv6) (.var mask) fun slot0 =>
                egPass0HtExpr g_cap ht_sz p slot0 ht_cnt scr Jht) .nil)
                fun (Jhv5, ()) =>
              egCmp32 .uge (.var usz) (.imm (5 : BitVec 32)) fun c5 => .jnz (.var c5) (
                egL1 (.zext 32 64) (.var e4) fun x4 =>
                egL2 (.xor i64) (.var hv4) (.var x4) fun hx4 =>
                egL2 (.mul i64) (.var hx4) (.imm (2246822519 : BitVec 64)) fun hv5' =>
                .jump Jhv5 (.var hv5', ())) (.jump Jhv5 (.var hv4, ()))) .nil)
              fun (Jhv4, ()) =>
            egCmp32 .uge (.var usz) (.imm (4 : BitVec 32)) fun c4 => .jnz (.var c4) (
              egL1 (.zext 32 64) (.var h3) fun x3 =>
              egL2 (.xor i64) (.var hv3) (.var x3) fun hx3 =>
              egL2 (.mul i64) (.var hx3) (.imm (2246822519 : BitVec 64)) fun hv4' =>
              .jump Jhv4 (.var hv4', ())) (.jump Jhv4 (.var hv3, ())))
          (.jump Jht (.var ht_cnt, ())))
        (.jump Jht (.var ht_cnt, ()))) .nil) fun (J5, ()) =>
      egCmp32 .uge (.var usz) (.imm (5 : BitVec 32)) fun c5' =>
      .jnz (.var c5') (egTrIncExpr lcnt e4 (.jump J5 ())) (.jump J5 ())) .nil)
      fun (J4, ()) =>
    egCmp32 .uge (.var usz) (.imm (4 : BitVec 32)) fun c4' =>
    .jnz (.var c4') (egTrIncExpr lcnt h3 (.jump J4 ())) (.jump J4 ()))))

private theorem eg_pass0_cas9_ht_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs0 : ArrVals}
    {hp g_start g_cap ht_sz ht_cnt ht_lim p : BitVec 64}
    {c0 c1 c2 c3 c4 usz : BitVec 32}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost}
    {J0c : Cont [i64, i32, i32, i32, i32, i32]}
    (inv0 : EgInv F0 F_cur h vs0)
    (hgs : g_start.toNat ≤ g_cap.toNat) (hgcap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hu3 : 3 ≤ usz.toNat) (hu5 : usz.toNat ≤ 5) (_hucv : usz.toNat ≤ h.cur_vars.toNat)
    (hc5 : egPass0C5Ok h.cur_vars.toNat usz c0 c1 c2 c3 c4)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs0.arena h.arena_len.toNat)
    (hht : CongClHtInv h vs0 g_cap.toNat ht_sz.toNat)
    (hlim : 64 ≤ ht_sz.toNat → ht_cnt.toNat ≤ ht_lim.toNat ∧
      ht_sz.toNat ≤ ht_cnt.toNat + egHtEmptyCnt vs0.scratch_buf g_cap.toNat ht_sz.toNat)
    (hlim_sz : 64 ≤ ht_sz.toNat → ht_lim.toNat < ht_sz.toNat)
    (hmp : EgMem hp h vs0 R mp)
    (hJ0c : ∀ ht_cnt' a0 a1 a2 a3 a4 vs' m',
      EgInv F0 F_cur h vs' →
      vs'.arena = vs0.arena → vs'.values = vs0.values →
      vs'.watch_vec = vs0.watch_vec → vs'.watch_stk = vs0.watch_stk →
      vs'.work_stk1 = vs0.work_stk1 → vs'.red_refs = vs0.red_refs →
      (∀ idx < g_start.toNat, vs'.scratch_buf[idx]? = vs0.scratch_buf[idx]?) →
      CongClHtInv h vs' g_cap.toNat ht_sz.toNat →
      (64 ≤ ht_sz.toNat → ht_cnt'.toNat ≤ ht_lim.toNat ∧
        ht_sz.toNat ≤ ht_cnt'.toNat + egHtEmptyCnt vs'.scratch_buf g_cap.toNat ht_sz.toNat) →
      EgMem hp h vs' R m' →
      J0c (ht_cnt', (a0, (a1, (a2, (a3, (a4, ())))))) m') :
    wp Γ Q X (egPass0Cas9HtExpr g_cap ht_sz ht_cnt ht_lim h.tarjan_reach h.scratch_buf p
      c0 c1 c2 c3 c4 usz J0c) mp := by
  have hmx : h.max_vars.toNat < 2 * 2 ^ 28 := inv0.bounds.max_vars_lt
  have hsc : h.scratch_cap.toNat < 2 ^ 28 := inv0.caps.scratch_cap_lt
  have hcv_le := inv0.bounds.cur_vars_le
  have htrl0 : vs0.tarjan_reach.length = 2 * h.max_vars.toNat :=
    inv0.arr_lens .tarjan_reach (by decide)
  obtain ⟨hlt5, hc3_ff, hc4_ff⟩ := hc5 hu5
  unfold egPass0Cas9HtExpr
  refine eg_cas2_wp fun a0 a1 _ ha _ _ => eg_cas2_wp fun b3 b4 _ hb _ _ =>
    eg_cas2_wp fun c2' c4' _ hc _ _ => eg_cas2_wp fun d2 d3 _ hd _ _ =>
    eg_cas2_wp fun e1 e4 _ he _ _ => eg_cas2_wp fun f0 f3 _ hf _ _ =>
    eg_cas2_wp fun g0 g2 _ hg _ _ => eg_cas2_wp fun h1 h3 _ hh _ _ =>
    eg_cas2_wp fun i1 i2 _ hi _ _ => ?_
  have hcas9 : (g0, i1, i2, h3, e4) = egCas9 c0 c1 c2 c3 c4 := by
    simp only [egCas9, ← ha, ← hb, ← hc, ← hd, ← he, ← hf, ← hg, ← hh, ← hi]
  obtain ⟨hg0, hi1, hi2, hh3, he4⟩ :=
    eg_cas9_u32_ok (Nat.lt_of_le_of_lt hcv_le hmx) hu3 hu5 hlt5 hc3_ff hc4_ff
  rw [← hcas9] at hg0 hi1 hi2 hh3 he4; dsimp only at hg0 hi1 hi2 hh3 he4
  refine eg_tr_inc_wp inv0 (htrl0.symm ▸ eg_lit_lt_2mv hg0 hcv_le) hmp fun tr1 m1 htr1 hm1 => ?_
  let vs1 := vs0.set .tarjan_reach tr1
  have inv1 : EgInv F0 F_cur h vs1 := egInv_with_tr inv0 htr1
  refine eg_tr_inc_wp inv1 (by change _ < tr1.length; rw [htr1]; exact eg_lit_lt_2mv hi1 hcv_le)
    hm1 fun tr2 m2 htr2 hm2 => ?_
  let vs2 := vs0.set .tarjan_reach tr2
  rw [show vs1.set .tarjan_reach tr2 = vs2 from eg_set_tr_tr vs0 tr1 tr2] at hm2
  have inv2 : EgInv F0 F_cur h vs2 := egInv_with_tr inv0 htr2
  refine eg_tr_inc_wp inv2 (by change _ < tr2.length; rw [htr2]; exact eg_lit_lt_2mv hi2 hcv_le)
    hm2 fun tr3 m3 htr3 hm3 => ?_
  let vs3 := vs0.set .tarjan_reach tr3
  rw [show vs2.set .tarjan_reach tr3 = vs3 from eg_set_tr_tr vs0 tr2 tr3] at hm3
  have inv3 : EgInv F0 F_cur h vs3 := egInv_with_tr inv0 htr3
  let TrInv (m_x : Mem 64) : Prop := ∃ vs_x : ArrVals, EgInv F0 F_cur h vs_x ∧
    vs_x.arena = vs0.arena ∧ vs_x.values = vs0.values ∧
    vs_x.watch_vec = vs0.watch_vec ∧ vs_x.watch_stk = vs0.watch_stk ∧
    vs_x.work_stk1 = vs0.work_stk1 ∧ vs_x.red_refs = vs0.red_refs ∧
    vs_x.scratch_buf = vs0.scratch_buf ∧ EgMem hp h vs_x R m_x
  refine wp_join0 TrInv ?_ fun J4 hJ4 => eg_jnz_uge rfl rfl
    (fun (hge4 : 4 ≤ usz.toNat) =>
      have htrl3 : vs3.tarjan_reach.length = 2 * h.max_vars.toNat :=
        inv3.arr_lens .tarjan_reach (by decide)
      eg_tr_inc_wp inv3 (htrl3.symm ▸ eg_lit_lt_2mv (hh3 hge4) hcv_le) hm3 fun tr4 m4 htr4 hm4 =>
        head_wp_jump rfl rfl <| hJ4 m4 ⟨vs0.set .tarjan_reach tr4, egInv_with_tr inv0 htr4,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, eg_set_tr_tr vs0 tr3 tr4 ▸ hm4⟩)
    (fun _ => head_wp_jump rfl rfl <| hJ4 m3 ⟨vs3, inv3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm3⟩)
  rintro _ m4 ⟨vs4, inv4, ha4, hv4, hwv4, hws4, hws14, hrr4, hscr4, hm4⟩
  refine wp_join0 TrInv ?_ fun J5 hJ5 => eg_jnz_uge rfl rfl
    (fun (hge5 : 5 ≤ usz.toNat) =>
      have htrl4 : vs4.tarjan_reach.length = 2 * h.max_vars.toNat :=
        inv4.arr_lens .tarjan_reach (by decide)
      eg_tr_inc_wp inv4 (htrl4.symm ▸ eg_lit_lt_2mv (he4 hge5) hcv_le) hm4 fun tr5 m5 htr5 hm5 =>
        head_wp_jump rfl rfl <| hJ5 m5 ⟨vs4.set .tarjan_reach tr5, egInv_with_tr inv4 htr5,
          ha4, hv4, hwv4, hws4, hws14, hrr4, hscr4, hm5⟩)
    (fun _ => head_wp_jump rfl rfl <|
      hJ5 m4 ⟨vs4, inv4, ha4, hv4, hwv4, hws4, hws14, hrr4, hscr4, hm4⟩)
  rintro _ m5 ⟨vs5, inv5, ha5, hv5, hwv5, hws5, hws15, hrr5, hscr5, hm5⟩
  have hht5 : CongClHtInv h vs5 g_cap.toNat ht_sz.toNat := fun h64 => by
    obtain ⟨b1, b2, hemp, href⟩ := hht h64
    exact ⟨b1, b2, hscr5.symm ▸ hemp, fun idx hidx => by
      dsimp only; rw [hscr5, ha5]; exact href idx hidx⟩
  have hlim5 : 64 ≤ ht_sz.toNat → ht_cnt.toNat ≤ ht_lim.toNat ∧
      ht_sz.toNat ≤ ht_cnt.toNat + egHtEmptyCnt vs5.scratch_buf g_cap.toNat ht_sz.toNat :=
    fun h64 => hscr5.symm ▸ hlim h64
  refine wp_join_group (ts := [i64])
    (fun (ht_cnt', ()) mht => ∃ vs6 : ArrVals, EgInv F0 F_cur h vs6 ∧
      vs6.arena = vs0.arena ∧ vs6.values = vs0.values ∧
      vs6.watch_vec = vs0.watch_vec ∧ vs6.watch_stk = vs0.watch_stk ∧
      vs6.work_stk1 = vs0.work_stk1 ∧ vs6.red_refs = vs0.red_refs ∧
      (∀ idx < g_start.toNat, vs6.scratch_buf[idx]? = vs0.scratch_buf[idx]?) ∧
      CongClHtInv h vs6 g_cap.toNat ht_sz.toNat ∧
      (64 ≤ ht_sz.toNat → ht_cnt'.toNat ≤ ht_lim.toNat ∧
        ht_sz.toNat ≤ ht_cnt'.toNat + egHtEmptyCnt vs6.scratch_buf g_cap.toNat ht_sz.toNat) ∧
      EgMem hp h vs6 R mht)
    (fun _ (ht_cnt', ()) mht ⟨vs6, inv6, ha6, hv6, hwv6, hws6, hws16, hrr6, hpref6, hht6, hlim6,
      hmht⟩ => head_wp_jump rfl rfl <| hJ0c ht_cnt' g0 i1 i2 h3 e4 vs6 mht inv6 ha6 hv6 hwv6 hws6
      hws16 hrr6 hpref6 hht6 hlim6 hmht)
    fun Jht hJht => ?_
  have hSame : wp Γ Q X (.jump Jht (.var ht_cnt, ())) m5 :=
    head_wp_jump rfl rfl <| hJht (ht_cnt, ()) m5
      ⟨vs5, inv5, ha5, hv5, hwv5, hws5, hws15, hrr5, fun _ _ => hscr5 ▸ rfl, hht5, hlim5, hm5⟩
  refine eg_jnz_uge rfl rfl (fun (h64 : 64 ≤ ht_sz.toNat) =>
    eg_jnz_ult rfl rfl (fun (hcnt_lim : ht_cnt.toNat < ht_lim.toNat) => ?_) (fun _ => hSame))
    (fun _ => hSame)
  obtain ⟨hbd, ⟨p_ht, hp6, hp_eq⟩, _, _⟩ := hht5 h64
  have hsz_sc : ht_sz.toNat < 2 ^ 28 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hbd) hsc
  have hcnt1 : (ht_cnt + 1#64).toNat = ht_cnt.toNat + 1 :=
    eg_add64_1 (eg_lt28_lt64 (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hcnt_lim)
      (hlim_sz h64))) hsz_sc)
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_xor rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_xor rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_xor rfl rfl <| head_wp_mul rfl rfl ?_
  refine wp_join_group (ts := [i64]) (fun _ mh => mh = m5) ?_ fun Jhv4 hJhv4 =>
    eg_jnz_uge rfl rfl
      (fun _ => head_wp_zext rfl (by decide) <| head_wp_xor rfl rfl <| head_wp_mul rfl rfl <|
        head_wp_jump rfl rfl (hJhv4 _ m5 rfl))
      (fun _ => head_wp_jump rfl rfl (hJhv4 _ m5 rfl))
  rintro _ ⟨_, ⟨⟩⟩ mh hmh; subst mh
  dsimp only [Blocks.get]
  refine wp_join_group (ts := [i64]) (fun _ mh' => mh' = m5) ?_ fun Jhv5 hJhv5 =>
    eg_jnz_uge rfl rfl
      (fun _ => head_wp_zext rfl (by decide) <| head_wp_xor rfl rfl <| head_wp_mul rfl rfl <|
        head_wp_jump rfl rfl (hJhv5 _ m5 rfl))
      (fun _ => head_wp_jump rfl rfl (hJhv5 _ m5 rfl))
  rintro _ ⟨hash5, ⟨⟩⟩ mh' hmh'; subst mh'
  refine head_wp_sext_lit (by decide) rfl <| head_wp_lshr_imm rfl rfl <|
    head_wp_xor rfl rfl <| head_wp_sub rfl rfl <| head_wp_and rfl rfl ?_
  exact eg_pass0_ht_wp inv5 hgs hgcap h64 hcnt_lim (hlim_sz h64) (eg_ht_slot_lt hp6 hp_eq)
    (ha5.symm ▸ hp_ref) hht5 (hlim5 h64).2 hm5 fun scr' m' hscrl' hpref' hht' hemp' hm' =>
      hJht (ht_cnt + 1#64, ()) m' ⟨vs5.set .scratch_buf scr', egInv_with_scr inv5 hscrl',
        ha5, hv5, hwv5, hws5, hws15, hrr5, fun idx hidx => (hpref' idx hidx).trans (by rw [hscr5]),
        hht', fun _ => ⟨hcnt1.symm ▸ Nat.succ_le_of_lt hcnt_lim, hemp'⟩, hm'⟩

/-! ## 5. Pass-0 Collect Loop & Full Pass-0 Proof (`eg_pass0_c5_collect_wp`, `eg_pass0_wp`) -/

@[expose] public noncomputable def egPass0C5CollectExpr {V : Ty → Type} {L : List Ty → Type}
    (ar vals p : V i64) (sz32 : V i32)
    (k : Tup V [i32, i32, i32, i32, i32, i32, .bool, i32] → Expr V L [i64]) :
    Expr V L [i64] :=
  .group (sig := [[i32, i32, i32, i32, i32, i32, .bool, i32]]) (fun (_B0, ()) =>
    .cons k .nil) fun (B0, ()) =>
  .group (sig := [[i32, i32, i32, i32, i32, i32, i32]]) (fun (L0, ()) =>
    .cons (fun (c0, (c1, (c2, (c3, (c4, (usz, (kk, ()))))))) =>
      egCmp32 .ult (.var kk) (.var sz32) fun ck => .jnz (.var ck) (
        egL2 (.add i64) (.var p) (.imm (3 : BitVec 64)) fun p3 =>
        egL1 (.zext 32 64) (.var kk) fun k64 =>
        egL2 (.add i64) (.var p3) (.var k64) fun pk =>
        egLd32Idx ar pk fun l => egLd8 vals l fun lv =>
        egSgn0 .sgt lv fun hp => .jnz (.var hp) (
          .jump B0 (.var c0, (.var c1, (.var c2, (.var c3, (.var c4,
            (.var usz, (.imm (true : Bool), (.var kk, ()))))))))) (
        .group (sig := [[i32, i32, i32, i32, i32, i32]]) (fun (_Jl, ()) =>
          .cons (fun (a0, (a1, (a2, (a3, (a4, (u', ())))))) =>
            egL2 (.add i32) (.var kk) (.imm (1 : BitVec 32)) fun kk1 =>
            .jump L0 (.var a0, (.var a1, (.var a2, (.var a3, (.var a4,
              (.var u', (.var kk1, ())))))))) .nil) fun (Jl, ()) =>
        egSgn0 .eq lv fun hz => .jnz (.var hz) (
          .group (sig := [[i32, i32, i32, i32, i32]]) (fun (_J5, ()) =>
            .cons (fun (a0, (a1, (a2, (a3, (a4, ()))))) =>
              egL2 (.add i32) (.var usz) (.imm (1 : BitVec 32)) fun u1 =>
              egCmp32 .ugt (.var u1) (.imm (5 : BitVec 32)) fun c5 => .jnz (.var c5)
                (.jump B0 (.var a0, (.var a1, (.var a2, (.var a3, (.var a4,
                  (.var u1, (.imm (false : Bool), (.var kk, ())))))))))
                (.jump Jl (.var a0, (.var a1, (.var a2, (.var a3, (.var a4,
                  (.var u1, ())))))))) .nil) fun (J5, ()) =>
          egCmp32 .eq (.var usz) (.imm (0 : BitVec 32)) fun c0e => .jnz (.var c0e)
            (.jump J5 (.var l, (.var c1, (.var c2, (.var c3, (.var c4, ())))))) (
          .group (sig := [[i32, i32, i32, i32]]) (fun (_J4, ()) =>
            .cons (fun (a1, (a2, (a3, (a4, ())))) =>
              .jump J5 (.var c0, (.var a1, (.var a2, (.var a3, (.var a4, ())))))) .nil)
            fun (J4, ()) =>
          egCmp32 .eq (.var usz) (.imm (1 : BitVec 32)) fun c1e => .jnz (.var c1e)
            (.jump J4 (.var l, (.var c2, (.var c3, (.var c4, ()))))) (
          .group (sig := [[i32, i32, i32]]) (fun (_J3, ()) =>
            .cons (fun (a2, (a3, (a4, ()))) =>
              .jump J4 (.var c1, (.var a2, (.var a3, (.var a4, ()))))) .nil) fun (J3, ()) =>
          egCmp32 .eq (.var usz) (.imm (2 : BitVec 32)) fun c2e => .jnz (.var c2e)
            (.jump J3 (.var l, (.var c3, (.var c4, ())))) (
          .group (sig := [[i32, i32]]) (fun (_J2, ()) =>
            .cons (fun (a3, (a4, ())) =>
              .jump J3 (.var c2, (.var a3, (.var a4, ())))) .nil) fun (J2, ()) =>
          egCmp32 .eq (.var usz) (.imm (3 : BitVec 32)) fun c3e => .jnz (.var c3e)
            (.jump J2 (.var l, (.var c4, ()))) (
          .group (sig := [[i32]]) (fun (_J1, ()) =>
            .cons (fun (a4, ()) => .jump J2 (.var c3, (.var a4, ()))) .nil) fun (J1, ()) =>
          egCmp32 .eq (.var usz) (.imm (4 : BitVec 32)) fun c4e => .jnz (.var c4e)
            (.jump J1 (.var l, ())) (.jump J1 (.var c4, ())))))))
        (.jump Jl (.var c0, (.var c1, (.var c2, (.var c3, (.var c4, (.var usz, ())))))))))
      (.jump B0 (.var c0, (.var c1, (.var c2, (.var c3, (.var c4,
        (.var usz, (.imm (false : Bool), (.var kk, ())))))))))) .nil)
    fun (L0, ()) =>
  .jump L0 (.imm (4294967295 : BitVec 32), (.imm (4294967295 : BitVec 32),
    (.imm (4294967295 : BitVec 32), (.imm (4294967295 : BitVec 32),
    (.imm (4294967295 : BitVec 32), (.imm (0 : BitVec 32), (.imm (0 : BitVec 32), ())))))))

private theorem eg_pass0_c5_collect_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs0 : ArrVals} {hp p : BitVec 64} {sz_bv : BitVec 32}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i32, i32, i32, i32, i32, i32, .bool, i32] → Expr Val Cont [i64]}
    (inv0 : EgInv F0 F_cur h vs0)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs0.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs0.arena p.toNat = false)
    (hsz_eq : arenaClauseSize vs0.arena p.toNat = sz_bv.toNat)
    (hbd_sz : p.toNat + 3 + sz_bv.toNat ≤ vs0.arena.length)
    (hmp : EgMem hp h vs0 R mp)
    (hk : ∀ c0 c1 c2 c3 c4 usz sat kk,
      (sat = false → egPass0C5Ok h.cur_vars.toNat usz c0 c1 c2 c3 c4) →
      wp Γ Q X (k (c0, (c1, (c2, (c3, (c4, (usz, (sat, (kk, ()))))))))) mp) :
    wp Γ Q X (egPass0C5CollectExpr h.arena h.values p sz_bv k) mp := by
  have hac : h.arena_cap.toNat < 2 * 2 ^ 28 := inv0.bounds.arena_cap_lt
  have harl : vs0.arena.length = h.arena_cap.toNat := inv0.arr_lens .arena (by decide)
  unfold egPass0C5CollectExpr
  refine wp_loop_break_group (brkTs := [i32, i32, i32, i32, i32, i32, .bool, i32])
    (lpTs := [i32, i32, i32, i32, i32, i32, i32])
    (fun (c0, c1, c2, c3, c4, usz, sat, _, ()) mb =>
      mb = mp ∧ (sat = false → egPass0C5Ok h.cur_vars.toNat usz c0 c1 c2 c3 c4))
    (fun rem (c0, c1, c2, c3, c4, usz, kk, ()) mk =>
      mk = mp ∧ rem = sz_bv.toNat - kk.toNat ∧ kk.toNat ≤ sz_bv.toNat ∧
      usz.toNat ≤ kk.toNat ∧ usz.toNat ≤ 5 ∧ egPass0C5Ok h.cur_vars.toNat usz c0 c1 c2 c3 c4)
    (fun _ (c0, c1, c2, c3, c4, usz, sat, kk, ()) mb ⟨hmb, hc5⟩ =>
      hmb.symm ▸ hk c0 c1 c2 c3 c4 usz sat kk hc5)
    ?_
    (fun _ L0 _ hL0 => head_wp_jump rfl rfl <| hL0 sz_bv.toNat _ mp
      ⟨rfl, rfl, Nat.zero_le _, Nat.zero_le _, by decide, eg_pass0_c5_init_ok _⟩)
  rintro B0 L0 rem0 ⟨c0, c1, c2, c3, c4, usz, kk, ⟨⟩⟩ mk hB0 hL0
    ⟨hmk, rfl, _, hu_k, hu_le5, hc5⟩
  subst mk; dsimp only [Blocks.get]
  refine eg_jnz_ult rfl rfl (fun (hkk_lt : kk.toNat < sz_bv.toNat) => ?_) (fun _ =>
    head_wp_jump rfl rfl <| hB0 _ mp ⟨rfl, fun _ => hc5⟩)
  have hkk1_n : (kk + 1#32).toNat = kk.toNat + 1 :=
    eg_add32_1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hkk_lt) sz_bv.isLt)
  have hp3k_lt_len : p.toNat + 3 + kk.toNat < vs0.arena.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkk_lt (p.toNat + 3)) hbd_sz
  have hp3k_n : (p + 3#64 + kk.setWidth 64).toNat = p.toNat + 3 + kk.toNat :=
    eg_bv64_add_zext32 (k := 3#32) (eg_lt29_lt64 (Nat.le_of_lt (harl ▸ hp3k_lt_len)) hac)
  have hp3k_arr : (p + 3#64 + kk.setWidth 64).toNat < vs0.arena.length := hp3k_n.symm ▸ hp3k_lt_len
  obtain ⟨_, hlk_lt, hlk_v, _⟩ :=
    eg_arena_lit_ok inv0 hp_ref hng hsz_eq hbd_sz hkk_lt hp3k_n hp3k_arr
  let lk := vs0.arena[(p + 3#64 + kk.setWidth 64).toNat]'hp3k_arr
  refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    eg_wp_ld32Idx rfl (eg_ld_arena hmp hp3k_arr) <|
    eg_wp_ld8 (eg_ld_vals hmp (eg_z32_64 lk ▸ hlk_v)) <|
    eg_wp_sgn0 (head_wp_jump rfl rfl <| hB0 _ mp ⟨rfl, fun hf => by cases hf⟩) ?_
  refine wp_join_group (ts := [i32, i32, i32, i32, i32, i32])
    (fun (a0, a1, a2, a3, a4, usz', ()) mj => mj = mp ∧ usz'.toNat ≤ kk.toNat + 1 ∧
      usz'.toNat ≤ 5 ∧ egPass0C5Ok h.cur_vars.toNat usz' a0 a1 a2 a3 a4)
    (fun _ (a0, a1, a2, a3, a4, usz', ()) mj ⟨hmj, hu', hu5', hc5'⟩ => by
      subst mj
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hL0 (sz_bv.toNat - (kk + 1#32).toNat) (a0, a1, a2, a3, a4, usz', kk + 1#32, ()) mp
          (hkk1_n.symm ▸ eg_sub_succ hkk_lt)
          ⟨rfl, rfl, hkk1_n.symm ▸ Nat.succ_le_of_lt hkk_lt, hkk1_n.symm ▸ hu', hu5', hc5'⟩)
    fun Jl hJl => eg_wp_sgn0 ?_ (head_wp_jump rfl rfl <| hJl _ mp
      ⟨rfl, Nat.le_succ_of_le hu_k, hu_le5, hc5⟩)
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := eg_pass0_c5_step_upd (cv := h.cur_vars.toNat)
    (usz := usz) (lk := lk) (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4)
    (Nat.le_trans hu_le5 (by decide))
  have hu1_n : (usz + 1#32).toNat = usz.toNat + 1 :=
    eg_add32_1 (Nat.lt_of_le_of_lt (Nat.succ_le_succ hu_le5) (by decide))
  let C5J := fun a0 a1 a2 a3 a4 mj =>
    mj = mp ∧ egPass0C5Ok h.cur_vars.toNat (usz + 1#32) a0 a1 a2 a3 a4
  refine wp_join_group (ts := [i32, i32, i32, i32, i32])
    (fun (a0, a1, a2, a3, a4, ()) mj => C5J a0 a1 a2 a3 a4 mj)
    (fun _ (a0, a1, a2, a3, a4, ()) mj ⟨hmj, hc5'⟩ => by
      subst mj
      exact head_wp_add rfl rfl <| eg_jnz_ugt rfl rfl
        (fun _ => head_wp_jump rfl rfl <| hB0 _ mp ⟨rfl, fun _ => hc5'⟩)
        (fun (h5 : (usz + 1#32).toNat ≤ 5) => head_wp_jump rfl rfl <| hJl _ mp
          ⟨rfl, hu1_n.symm ▸ Nat.succ_le_succ hu_k, h5, hc5'⟩))
    fun J5 hJ5 => eg_jnz_eq rfl rfl
      (fun (he0 : usz = 0#32) => head_wp_jump rfl rfl <| hJ5 _ mp ⟨rfl, hs0 he0 ⟨hlk_lt, hc5⟩⟩)
      fun (hne0 : usz ≠ 0#32) =>
    wp_join_group (ts := [i32, i32, i32, i32])
      (fun (a1, a2, a3, a4, ()) mj => C5J c0 a1 a2 a3 a4 mj)
      (fun _ (a1, a2, a3, a4, ()) mj h => head_wp_jump rfl rfl <| hJ5 (c0, a1, a2, a3, a4, ()) mj h)
      fun J4 hJ4 => eg_jnz_eq rfl rfl
        (fun (he1 : usz = 1#32) => head_wp_jump rfl rfl <| hJ4 _ mp ⟨rfl, hs1 he1 ⟨hlk_lt, hc5⟩⟩)
        fun (hne1 : usz ≠ 1#32) =>
    wp_join_group (ts := [i32, i32, i32])
      (fun (a2, a3, a4, ()) mj => C5J c0 c1 a2 a3 a4 mj)
      (fun _ (a2, a3, a4, ()) mj h => head_wp_jump rfl rfl <| hJ4 (c1, a2, a3, a4, ()) mj h)
      fun J3 hJ3 => eg_jnz_eq rfl rfl
        (fun (he2 : usz = 2#32) => head_wp_jump rfl rfl <| hJ3 _ mp ⟨rfl, hs2 he2 ⟨hlk_lt, hc5⟩⟩)
        fun (hne2 : usz ≠ 2#32) =>
    wp_join_group (ts := [i32, i32])
      (fun (a3, a4, ()) mj => C5J c0 c1 c2 a3 a4 mj)
      (fun _ (a3, a4, ()) mj h => head_wp_jump rfl rfl <| hJ3 (c2, a3, a4, ()) mj h)
      fun J2 hJ2 => eg_jnz_eq rfl rfl
        (fun (he3 : usz = 3#32) => head_wp_jump rfl rfl <| hJ2 _ mp ⟨rfl, hs3 he3 ⟨hlk_lt, hc5⟩⟩)
        fun (hne3 : usz ≠ 3#32) =>
    wp_join_group (ts := [i32])
      (fun (a4, ()) mj => C5J c0 c1 c2 c3 a4 mj)
      (fun _ (a4, ()) mj h => head_wp_jump rfl rfl <| hJ2 (c3, a4, ()) mj h)
      fun J1 hJ1 => eg_jnz_eq rfl rfl
        (fun (he4 : usz = 4#32) => head_wp_jump rfl rfl <| hJ1 _ mp ⟨rfl, hs4 he4 ⟨hlk_lt, hc5⟩⟩)
        fun (hne4 : usz ≠ 4#32) =>
          head_wp_jump rfl rfl <| hJ1 _ mp ⟨rfl, hs5 (eg_p0_gt4_of_ne hne0 hne1 hne2 hne3 hne4)
            ⟨hlk_lt, hc5⟩⟩

@[expose] public noncomputable def egPass0Expr {V : Ty → Type} {L : List Ty → Type}
    (hp tick_lim g_cap ht_sz ht_lim cv ar vals lcnt scr : V i64)
    (k : Tup V [i64, i64, i64] → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i64, i64]]) (fun (J0, ()) =>
    .cons (fun (ht_cnt, (p0, (tk0, ()))) =>
      .group (sig := [[]]) (fun (_J0ex, ()) =>
        .cons (fun () => k (ht_cnt, (p0, (tk0, ())))) .nil) fun (J0ex, ()) =>
      egL2 (.add i64) (.var hp) (.imm (48 : BitVec 64)) fun pal =>
      .load i64 (.var pal) fun alen =>
      egCmp64 .ult (.var p0) (.var alen) fun cp => .jnz (.var cp) (
        egCmp64 .ult (.var tk0) (.var tick_lim) fun ct => .jnz (.var ct) (
          egLd32Idx ar p0 fun hdr =>
          egL2 (.add i64) (.var p0) (.imm (2 : BitVec 64)) fun p2 =>
          egLd32Idx ar p2 fun sz =>
          egL1 (.trunc 64 32) (.var p0) fun p32 =>
          .call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
            (.var hp, (.var p32, ())) fun (np32, ()) =>
          egL1 (.zext 32 64) (.var np32) fun np =>
          egL2 (.add i64) (.var tk0) (.imm (1 : BitVec 64)) fun tk1 =>
          .group (sig := [[i64]]) (fun (_J0h, ()) => .cons (fun (ht_cnt', ()) =>
            .jump J0 (.var ht_cnt', (.var np, (.var tk1, ())))) .nil) fun (J0h, ()) =>
          egL2 (.or i32) (.imm (524288 : BitVec 32)) (.imm (4194304 : BitVec 32)) fun hm =>
          egL2 (.and i32) (.var hdr) (.var hm) fun hmv =>
          egCmp32 .eq (.var hmv) (.imm (0 : BitVec 32)) fun ch => .jnz (.var ch) (
            egCmp32 .uge (.var sz) (.imm (3 : BitVec 32)) fun cs => .jnz (.var cs) (
              egPass0C5CollectExpr ar vals p0 sz fun (c0, (c1, (c2, (c3, (c4, (usz, (sat,
                  (_kk, ())))))))) =>
              .group (sig := [[i64, i32, i32, i32, i32, i32]]) (fun (_J0c, ()) => .cons
                (fun (ht', _) => .jump J0h (.var ht', ())) .nil) fun (J0c, ()) =>
              .jnz (.var sat)
                (.jump J0c (.var ht_cnt, (.var c0, (.var c1, (.var c2,
                  (.var c3, (.var c4, ()))))))) (
                egCmp32 .uge (.var usz) (.imm (3 : BitVec 32)) fun cu3 => .jnz (.var cu3) (
                  egCmp32 .ule (.var usz) (.imm (5 : BitVec 32)) fun cu5 => .jnz (.var cu5) (
                    egL1 (.zext 32 64) (.var usz) fun u64 =>
                    egCmp64 .ule (.var u64) (.var cv) fun cucv => .jnz (.var cucv) (
                      egPass0Cas9HtExpr g_cap ht_sz ht_cnt ht_lim lcnt scr p0
                        c0 c1 c2 c3 c4 usz J0c)
                    (.jump J0c (.var ht_cnt, (.var c0, (.var c1, (.var c2,
                      (.var c3, (.var c4, ()))))))))
                  (.jump J0c (.var ht_cnt, (.var c0, (.var c1, (.var c2,
                    (.var c3, (.var c4, ()))))))))
                (.jump J0c (.var ht_cnt, (.var c0, (.var c1, (.var c2,
                  (.var c3, (.var c4, ())))))))))
            (.jump J0h (.var ht_cnt, ())))
          (.jump J0h (.var ht_cnt, ())))
        (.jump J0ex ()))
      (.jump J0ex ())) .nil) fun (J0, ()) =>
  .jump J0 (.imm (0 : BitVec 64), (.imm (0 : BitVec 64), (.imm (0 : BitVec 64), ())))

public theorem eg_pass0_wp {Γ : Env}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs1 : ArrVals}
    {hp tick_lim g_start g_cap ht_sz ht_lim cv : BitVec 64}
    {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64, i64, i64] → Expr Val Cont [i64]}
    (inv2 : EgInv F0 F_cur h vs1)
    (hgs : g_start.toNat ≤ g_cap.toNat) (hgcap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hcv_eq : cv = h.cur_vars)
    (hht2 : CongClHtInv h vs1 g_cap.toNat ht_sz.toNat)
    (hlim2 : 64 ≤ ht_sz.toNat → ht_lim.toNat < ht_sz.toNat ∧
      ht_sz.toNat ≤ egHtEmptyCnt vs1.scratch_buf g_cap.toNat ht_sz.toNat)
    (hseq2 : CongGateSeqOk 64 F_cur h.cur_vars.toNat vs1.scratch_buf g_start.toNat 0)
    (hm2 : (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs1 ⋆ R) m2)
    (hK : ∀ ht_cnt p0 tk0 vs0 m0,
      EgInv F0 F_cur h vs0 →
      vs0.arena = vs1.arena → vs0.values = vs1.values →
      vs0.watch_vec = vs1.watch_vec → vs0.watch_stk = vs1.watch_stk →
      vs0.work_stk1 = vs1.work_stk1 → vs0.red_refs = vs1.red_refs →
      (∀ idx < g_start.toNat, vs0.scratch_buf[idx]? = vs1.scratch_buf[idx]?) →
      CongClHtInv h vs0 g_cap.toNat ht_sz.toNat →
      CongGateSeqOk 64 F_cur h.cur_vars.toNat vs0.scratch_buf g_start.toNat 0 →
      (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs0 ⋆ R) m0 →
      wp Γ Q X (k (ht_cnt, (p0, (tk0, ())))) m0) :
    wp Γ Q X (egPass0Expr hp tick_lim g_cap ht_sz ht_lim cv
      h.arena h.values h.tarjan_reach h.scratch_buf k) m2 := by
  subst hcv_eq
  have hac : h.arena_cap.toNat < 2 * 2 ^ 28 := inv2.bounds.arena_cap_lt
  have hale := inv2.bounds.arena_len_le
  have h0_mem := eg_arena0_mem inv2.arena_inv
  let P0State (ht_cnt : Val i64) (mj : Mem 64) : Prop :=
    ∃ vs0' : ArrVals, EgInv F0 F_cur h vs0' ∧
      vs0'.arena = vs1.arena ∧ vs0'.values = vs1.values ∧
      vs0'.watch_vec = vs1.watch_vec ∧ vs0'.watch_stk = vs1.watch_stk ∧
      vs0'.work_stk1 = vs1.work_stk1 ∧ vs0'.red_refs = vs1.red_refs ∧
      (∀ idx < g_start.toNat, vs0'.scratch_buf[idx]? = vs1.scratch_buf[idx]?) ∧
      CongClHtInv h vs0' g_cap.toNat ht_sz.toNat ∧
      (64 ≤ ht_sz.toNat → ht_cnt.toNat ≤ ht_lim.toNat ∧
        ht_sz.toNat ≤ ht_cnt.toNat + egHtEmptyCnt vs0'.scratch_buf g_cap.toNat ht_sz.toNat) ∧
      CongGateSeqOk 64 F_cur h.cur_vars.toNat vs0'.scratch_buf g_start.toNat 0 ∧
      EgMem hp h vs0' R mj
  unfold egPass0Expr
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (ht_cnt, p0, _, ()) mp0 => p0.toNat ≤ h.arena_len.toNat ∧
      (p0.toNat = h.arena_len.toNat ∨ p0.toNat ∈ arenaClauseRefs vs1.arena h.arena_len.toNat) ∧
      P0State ht_cnt mp0)
    (fun (_, p0, _, ()) _ => h.arena_len.toNat - p0.toNat)
    (fun J0 hJ0 => head_wp_jump rfl rfl <| hJ0 (0#64, 0#64, 0#64, ()) m2
      ⟨Nat.zero_le _, h0_mem, vs1, inv2, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, hht2,
        fun h64 => ⟨Nat.zero_le _, by rw [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_add]
                                      exact (hlim2 h64).2⟩, hseq2, hm2⟩) ?_
  rintro J0 ⟨ht_cnt, p0, tk0, ⟨⟩⟩ mp0
    ⟨_, hp0_mem, vs0, inv0, ha0, hv0, hwv0, hws0, hws10, hrr0,
     hpref0, hht0, hlim0, hseq0', hmp0⟩ ih0
  dsimp only [Blocks.get]
  have har0_l : vs0.arena.length = h.arena_cap.toNat := inv0.arr_lens .arena (by decide)
  refine wp_join0 (fun m => m = mp0)
    (fun _ m hm => hm.symm ▸ hK ht_cnt p0 tk0 vs0 mp0 inv0 ha0 hv0 hwv0 hws0 hws10 hrr0 hpref0
      hht0 hseq0' hmp0)
    fun J0ex hJ0ex => eg_wp_ld_hdr (by decide) (FullHdr.slice_arena_len h) hmp0 <|
      eg_jnz_ult rfl rfl (fun (hp0_lt : p0.toNat < h.arena_len.toNat) =>
        eg_jnz_ult rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJ0ex mp0 rfl)))
      (fun _ => head_wp_jump rfl rfl (hJ0ex mp0 rfl))
  have hp0_ref : p0.toNat ∈ arenaClauseRefs vs0.arena h.arena_len.toNat :=
    ha0.symm ▸ hp0_mem.resolve_left (Nat.ne_of_lt hp0_lt)
  have hp0_wf := inv0.arena_inv.refs_wf p0.toNat hp0_ref
  have hp03_cap : p0.toNat + 3 ≤ h.arena_cap.toNat := Nat.le_trans hp0_wf.1 hale
  have hp0_arr : p0.toNat < vs0.arena.length :=
    har0_l.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hp03_cap
  have hp02_cap : p0.toNat + 2 < h.arena_cap.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) hp03_cap
  have hp02_n : (p0 + 2#64).toNat = p0.toNat + 2 :=
    eg_add64_2 (eg_lt29_lt64 (Nat.le_of_lt hp02_cap) hac)
  have hp02_arr : (p0 + 2#64).toNat < vs0.arena.length := hp02_n.symm ▸ har0_l.symm ▸ hp02_cap
  obtain ⟨_, hnp0_le, hnp0_mem, hnp0_gt⟩ := eg_arena_next_ok inv0 hp0_lt (ha0.symm ▸ hp0_mem)
  refine eg_wp_ld32Idx rfl (eg_ld_arena hmp0 hp0_arr) <| head_wp_add rfl rfl <|
    eg_wp_ld32Idx rfl (eg_ld_arena hmp0 hp02_arr) <| head_wp_trunc rfl (by decide) ?_
  have hmp0' : (Eq ((h.set_res_sz h.res_sz).At hp) ⋆ ArrSet h congExtractGatesArrs vs0 ⋆ R) mp0 :=
    eg_hdr_set_res_sz_self h ▸ hmp0
  refine eg_call_arenaNext (rsz := h.res_sz) hNext inv0 hmp0' <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl ?_
  refine wp_join_group (ts := [i64]) (fun (ht_cnt', ()) mj => P0State ht_cnt' mj)
    (fun _ (ht_cnt', ()) mj hst' => head_wp_jump rfl rfl <|
      ih0 (ht_cnt', _, tk0 + 1#64, ()) mj (Nat.sub_lt_sub_left hp0_lt hnp0_gt)
        ⟨hnp0_le, ha0 ▸ hnp0_mem, hst'⟩)
    fun J0h hJ0h => ?_
  have hj0h_same : wp Γ Q X (.jump J0h (.var ht_cnt, ())) mp0 :=
    head_wp_jump rfl rfl <| hJ0h (ht_cnt, ()) mp0
      ⟨vs0, inv0, ha0, hv0, hwv0, hws0, hws10, hrr0, hpref0, hht0, hlim0, hseq0', hmp0⟩
  refine head_wp_or rfl rfl <| head_wp_and rfl rfl <|
    eg_jnz_eq rfl rfl (fun (hng_raw : (vs0.arena[p0.toNat]'hp0_arr &&& 0x00480000#32) = 0#32) =>
      eg_jnz_uge rfl rfl (fun _ => ?_) (fun _ => hj0h_same))
    (fun _ => hj0h_same)
  obtain ⟨hng, hsz_eq, hbd_sz⟩ := eg_clause_hdr_ok inv0 hp0_ref hp0_arr hp02_n hp02_arr hng_raw
  refine eg_pass0_c5_collect_wp inv0 hp0_ref hng hsz_eq hbd_sz hmp0
    fun c0 c1 c2 c3 c4 usz sat _kk hc5 => ?_
  refine wp_join_group (ts := [i64, i32, i32, i32, i32, i32])
    (fun (ht_cnt', _) mj => P0State ht_cnt' mj)
    (fun _ (ht_cnt', _) mj hst' => head_wp_jump rfl rfl <| hJ0h (ht_cnt', ()) mj hst')
    fun J0c hJ0c => ?_
  have hj0c_same : wp Γ Q X (.jump J0c (.var ht_cnt, (.var c0, (.var c1, (.var c2,
      (.var c3, (.var c4, ()))))))) mp0 :=
    head_wp_jump rfl rfl <| hJ0c (ht_cnt, (c0, (c1, (c2, (c3, (c4, ())))))) mp0
      ⟨vs0, inv0, ha0, hv0, hwv0, hws0, hws10, hrr0, hpref0, hht0, hlim0, hseq0', hmp0⟩
  refine head_wp_jnz rfl (fun _ => hj0c_same) fun (hsat_f : sat = false) =>
    eg_jnz_uge rfl rfl (fun (hu3 : 3 ≤ usz.toNat) =>
      eg_jnz_ule rfl rfl (fun (hu5 : usz.toNat ≤ 5) =>
        head_wp_zext rfl (by decide) <|
        eg_jnz_ule rfl rfl (fun (hucv : (usz.setWidth 64).toNat ≤ h.cur_vars.toNat) => ?_)
          (fun _ => hj0c_same))
        (fun _ => hj0c_same))
      (fun _ => hj0c_same)
  exact eg_pass0_cas9_ht_wp inv0 hgs hgcap hu3 hu5 (eg_z32_64 usz ▸ hucv) (hc5 hsat_f) hp0_ref
    hht0 hlim0 (fun h64 => (hlim2 h64).1) hmp0
    fun ht_cnt' a0 a1 a2 a3 a4 vs' m' inv' ha' hv' hwv' hws' hws1' hrr' hpref' hht' hlim' hm' =>
      hJ0c (ht_cnt', (a0, (a1, (a2, (a3, (a4, ())))))) m'
        ⟨vs', inv', ha'.trans ha0, hv'.trans hv0, hwv'.trans hwv0, hws'.trans hws0,
          hws1'.trans hws10, hrr'.trans hrr0,
          fun idx hidx => (hpref' idx hidx).trans (hpref0 idx hidx), hht', hlim',
          congGateSeqOk_frame_slice (fun idx _ h => hpref' idx h) hseq0', hm'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
