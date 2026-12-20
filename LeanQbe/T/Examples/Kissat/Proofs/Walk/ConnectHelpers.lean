/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Basic
import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.SubExprSyntax
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Occurrence-Connection Helpers (`Proofs.Walk.ConnectHelpers`)

Shared memory predicates, BitVec/Nat arithmetic lemmas, and Loop 1 proof for
`kissat_walk_connect_occurrences`. Pure `FC.Head` + `MemLemmas` proofs, `0` `public section`,
`0` `Proof.*` imports.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head
open LeanQbe.T.Examples.Kissat.Src.Walk LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Walk LeanQbe.T.Examples.Kissat.Proofs.Common

/-- Unfolded separation predicate for `walkConnectArrs` (`7` arrays). -/
public abbrev ConnectMem (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (R : Mem 64 → Prop) (ws tmk trc scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
    array (t := i32) h.arena vs.arena ⋆
    array (t := i8) h.walk_vals vs.walk_vals ⋆
    array (t := i32) h.wsort ws ⋆
    array (t := i32) h.tarjan_mark tmk ⋆
    array (t := i32) h.tarjan_reach trc ⋆
    array (t := i32) h.scratch_buf scr ⋆ R) m

/-! ## Pure Arithmetic, Separation & `FC.Head` Micro-Kit -/

private theorem cn_lt_pow64 {n : Nat} (h : n < 2 ^ 28) : n < 2 ^ 64 := Nat.lt_trans h (by decide)
private theorem cn_le_5mul (n : Nat) : n ≤ 5 * n := by
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right n (by decide : 1 ≤ 5)
private theorem cn_kmul_add (k n : Nat) : 2200 + k * n + n = 2200 + (k + 1) * n := by
  rw [Nat.add_assoc, Nat.succ_mul]
private theorem cn_kmul_le {k : Nat} (hk : k ≤ 5) (n : Nat) : 2200 + k * n ≤ 2200 + 5 * n :=
  Nat.add_le_add_left (Nat.mul_le_mul_right n hk) 2200
private theorem cn_k_add_lt {k n x : Nat} (hk : k + 1 ≤ 5) (hx : x < n) :
    2200 + k * n + x < 2200 + 5 * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _) (cn_kmul_add k n ▸ cn_kmul_le hk n)
private theorem cn_add2200 {k : BitVec 64} {n : Nat} (hk : k.toNat = n) (hlt : 2200 + n < 2 ^ 64) :
    (2200#64 + k).toNat = 2200 + n := by
  have h2 : (2200#64 : BitVec 64).toNat = 2200 := rfl
  rw [bv64_add_toNat (by rw [h2, hk]; exact hlt), h2, hk]
private theorem cn_ge_2200 (a b : Nat) : 2200 ≤ 2200 + a + b :=
  Nat.le_trans (Nat.le_add_right 2200 a) (Nat.le_add_right _ b)

private theorem cn_base_toNat {scap : Nat} {ncl : BitVec 64}
    (hsc : scap < 2 ^ 28) (h5 : 2200 + 5 * ncl.toNat ≤ scap) :
    (2200#64 + (ncl <<< (1 : Nat))).toNat = 2200 + 2 * ncl.toNat ∧
    (2200#64 + (ncl <<< (1 : Nat)) + ncl).toNat = 2200 + 3 * ncl.toNat ∧
    (2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl).toNat = 2200 + 4 * ncl.toNat ∧
    (2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl + ncl).toNat = 2200 + 5 * ncl.toNat := by
  have h5lt : 2200 + 5 * ncl.toNat < 2 ^ 64 := cn_lt_pow64 (Nat.lt_of_le_of_lt h5 hsc)
  have hnlt : ncl.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt
    (Nat.le_trans (cn_le_5mul ncl.toNat) (Nat.le_add_left _ 2200))
    (Nat.lt_trans (Nat.lt_of_le_of_lt h5 hsc) (by decide))
  have hb2 := cn_add2200 (bv64_shl1_lt63_toNat hnlt)
    (Nat.lt_of_le_of_lt (cn_kmul_le (by decide) _) h5lt)
  have h3lt := Nat.lt_of_le_of_lt (cn_kmul_le (k := 3) (by decide) ncl.toNat) h5lt
  have h4lt := Nat.lt_of_le_of_lt (cn_kmul_le (k := 4) (by decide) ncl.toNat) h5lt
  have hb3 : (2200#64 + (ncl <<< (1 : Nat)) + ncl).toNat = 2200 + 3 * ncl.toNat := by
    rw [bv64_add_toNat (by rw [hb2, cn_kmul_add 2]; exact h3lt), hb2, cn_kmul_add 2]
  have hb4 : (2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl).toNat = 2200 + 4 * ncl.toNat := by
    rw [bv64_add_toNat (by rw [hb3, cn_kmul_add 3]; exact h4lt), hb3, cn_kmul_add 3]
  have hb5 : (2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl + ncl).toNat = 2200 + 5 * ncl.toNat := by
    rw [bv64_add_toNat (by rw [hb4, cn_kmul_add 4]; exact h5lt), hb4, cn_kmul_add 4]
  exact ⟨hb2, hb3, hb4, hb5⟩

public theorem connect_5ncl_lt {ncl scap : Nat} (hsc : scap < 2 ^ 28)
    (hc : ¬ scap < (2200 + 5 * ncl) % 2 ^ 64) (hn : ncl ≤ scap) :
    2200 + 5 * ncl ≤ scap := by
  have hlt : 2200 + 5 * ncl < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hn) 2200)
      (Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hsc (by decide)) 2200)
        (by decide))
  rw [Nat.mod_eq_of_lt hlt] at hc
  exact Nat.le_of_not_lt hc

public theorem connect_rem_eq {scap : Nat} {ncl : BitVec 64}
    (hsc : scap < 2 ^ 28) (h5 : 2200 + 5 * ncl.toNat ≤ scap) :
    (BitVec.ofNat 64 scap - (2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl + ncl)).toNat =
      scap - (2200 + 5 * ncl.toNat) := by
  have hb5 := (cn_base_toNat hsc h5).2.2.2
  have hof : (BitVec.ofNat 64 scap).toNat = scap := bv64_ofNat_toNat (cn_lt_pow64 hsc)
  rw [bv64_sub_toNat (by rw [hb5, hof]; exact h5), hof, hb5]

public theorem connect_lim_avail {scap : Nat} {ncl : BitVec 64} {off : BitVec 64}
    (hsc : scap < 2 ^ 28) (h5 : 2200 + 5 * ncl.toNat ≤ scap)
    (hoff : off.toNat ≤ scap - (2200 + 5 * ncl.toNat)) :
    off.toNat +
      ((BitVec.ofNat 64 scap - (2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl + ncl)) - off).toNat ≤
        scap - (2200 + 5 * ncl.toNat) := by
  have hrem := connect_rem_eq hsc h5
  rw [bv64_sub_toNat (hrem.symm ▸ hoff), hrem, Nat.add_sub_of_le hoff]
  exact Nat.le_refl _

c0_subexpr_slice! connectLoop1Sub from kissat_walk_connect_occurrences_body at
  [to_jnz 5, jnzF, to_group] cut [raw rest at [body 0, to_jnz, jnzF]]

/-- C0 AST of Loop 1 (`while (c < ncl)`) of `kissat_walk_connect_occurrences`. -/
public noncomputable abbrev connectLoop1Expr
    (ncl two_v alen sat_base upos_base unsat_base vals wvals arena scr trc : Val i64)
    (rest : Tup Val [i64, i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  connectLoop1Sub ncl alen two_v sat_base upos_base unsat_base vals wvals arena scr trc rest

private theorem cn_addr4 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  subst hn; exact congrArg (base + ·) (Common.bv64_mul4_eq idx).symm
private theorem cn_addr8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl,
      Nat.one_mul, Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]

section SepOps
variable {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
  {ws tmk trc scr : List (BitVec 32)} {m : Mem 64}

private theorem cn_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m0 : Mem 64}
    (hm : (P ⋆ Q) m0) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m0 t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem cn_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m0 : Mem 64}
    (hm : (P ⋆ Q) m0) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m0 t a ∧ (P' ⋆ Q) (storeMem m0 t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem cn_ld_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m0 : Mem 64} (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m0) :
    loadVal m0 t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P _ ▸ hm)
private theorem cn_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m0 : Mem 64} (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (hm : (P ⋆ array a xs) m0) :
    storeOk m0 t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
      (P ⋆ array a (xs.set i v)) (storeMem m0 t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ hm); ⟨h1, sep_comm _ P ▸ h2⟩

private theorem cm_ld_scr {i : Nat} (hi : i < scr.length)
    (hm : ConnectMem h hp vs R ws tmk trc scr m) :
    loadVal m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) = some (scr[i]'hi) :=
  cn_ld_l hm (cn_ld_r (by decide) hi)
private theorem cm_st_scr {i : Nat} (v : BitVec 32) (hi : i < scr.length)
    (hm : ConnectMem h hp vs R ws tmk trc scr m) :
    storeOk m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) ∧
      ConnectMem h hp vs R ws tmk trc (scr.set i v)
        (storeMem m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  cn_st_l hm (cn_st_r (t := i32) v (by decide) hi)
private theorem cm_ld_trc {i : Nat} (hi : i < trc.length)
    (hm : ConnectMem h hp vs R ws tmk trc scr m) :
    loadVal m i32 (h.tarjan_reach + BitVec.ofNat 64 (i32.bytes * i)) = some (trc[i]'hi) :=
  cn_ld_l hm fun a => cn_ld_l a (cn_ld_r (by decide) hi)
private theorem cm_st_trc {i : Nat} (v : BitVec 32) (hi : i < trc.length)
    (hm : ConnectMem h hp vs R ws tmk trc scr m) :
    storeOk m i32 (h.tarjan_reach + BitVec.ofNat 64 (i32.bytes * i)) ∧
      ConnectMem h hp vs R ws tmk (trc.set i v) scr
        (storeMem m i32 (h.tarjan_reach + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  cn_st_l hm fun a => cn_st_l a (cn_st_r (t := i32) v (by decide) hi)
private theorem cm_ld_wvals {i : Nat} (hi : i < vs.walk_vals.length)
    (hm : ConnectMem h hp vs R ws tmk trc scr m) :
    loadVal m i8 (h.walk_vals + BitVec.ofNat 64 (i8.bytes * i)) = some (vs.walk_vals[i]'hi) :=
  cn_ld_l hm fun a => cn_ld_l a fun a => cn_ld_l a fun a => cn_ld_l a fun a =>
    cn_ld_l a (cn_ld_r (by decide) hi)
private theorem cm_ld_arena {i : Nat} (hi : i < vs.arena.length)
    (hm : ConnectMem h hp vs R ws tmk trc scr m) :
    loadVal m i32 (h.arena + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.arena[i]'hi) :=
  cn_ld_l hm fun a => cn_ld_l a fun a => cn_ld_l a fun a => cn_ld_l a fun a =>
    cn_ld_l a fun a => cn_ld_l a (cn_ld_r (by decide) hi)
private theorem cm_ld_vals {i : Nat} (hi : i < vs.values.length)
    (hm : ConnectMem h hp vs R ws tmk trc scr m) :
    loadVal m i8 (h.values + BitVec.ofNat 64 (i8.bytes * i)) = some (vs.values[i]'hi) :=
  cn_ld_l hm fun a => cn_ld_l a fun a => cn_ld_l a fun a => cn_ld_l a fun a =>
    cn_ld_l a fun a => cn_ld_l a fun a => cn_ld_l a (cn_ld_r (by decide) hi)
end SepOps

section HeadOps
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem cn_wp_ld32 {base idx : BitVec 64} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .load i32 (.var p2.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨v, (cn_addr4 base idx hn).symm ▸ hl, hk⟩
private theorem cn_wp_st32 {base idx : BitVec 64} {n : Nat} {v : Arg Val i32}
    {P' : Mem 64 → Prop} {k : Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) ∧
      P' (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) v.val))
    (hk : ∀ m', P' m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .store v (.var p2.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl
    ⟨(cn_addr4 base idx hn).symm ▸ hs.1, hk _ ((cn_addr4 base idx hn).symm ▸ hs.2)⟩
private theorem cn_wp_st32_tr {base idx v64 : BitVec 64} {n : Nat}
    {P' : Mem 64 → Prop} {k : Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) ∧
      P' (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) (v64.setWidth 32)))
    (hk : ∀ m', P' m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 =>
      .let_ ⟨.trunc 64 32, (.var v64, ())⟩ fun p3 => .store (.var p3.fst) (.var p2.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide)
    ⟨(cn_addr4 base idx hn).symm ▸ hs.1, hk _ ((cn_addr4 base idx hn).symm ▸ hs.2)⟩
end HeadOps

private theorem cn_lit_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    {h : FullHdr} {hp two_v : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {ws tmk trc scr : List (BitVec 32)} {m : Mem 64}
    {lit : BitVec 32} {sc : Arg Val i32} {J : Cont [i32]}
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hvl : vs.values.length = 2 * h.max_vars.toNat)
    (hwl : vs.walk_vals.length = 2 * h.max_vars.toNat)
    (htl : trc.length = 2 * h.max_vars.toNat) (h2v : two_v.toNat = 2 * h.cur_vars.toNat)
    (hm : ConnectMem h hp vs R ws tmk trc scr m)
    (hJ : ∀ sc' trc' m', trc'.length = trc.length →
      ConnectMem h hp vs R ws tmk trc' scr m' → J (sc', ()) m') :
    wp Γ Q X
      (.let_ ⟨.zext 32 64, (.var lit, ())⟩ fun p0 =>
       .let_ ⟨.cmp .ult i64 .bool rfl, (.var p0.fst, .var two_v, ())⟩ fun p1 =>
       .jnz (.var p1.fst)
         (.let_ ⟨.zext 32 64, (.var lit, ())⟩ fun p2 =>
          .let_ ⟨.add i64, (.var h.values, .var p2.fst, ())⟩ fun p3 =>
          .load i8 (.var p3.fst) fun ld0 =>
          .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p4 =>
          .let_ ⟨.sext 8 32, (.var ld0, ())⟩ fun p5 =>
          .let_ ⟨.sext 8 32, (.var p4.fst, ())⟩ fun p6 =>
          .let_ ⟨.cmp .eq i32 .bool rfl, (.var p5.fst, .var p6.fst, ())⟩ fun p7 =>
          .jnz (.var p7.fst)
            (.let_ ⟨.zext 32 64, (.var lit, ())⟩ fun p8 =>
             .let_ ⟨.mul i64, (.var p8.fst, .imm 4, ())⟩ fun p9 =>
             .let_ ⟨.add i64, (.var h.tarjan_reach, .var p9.fst, ())⟩ fun p10 =>
             .let_ ⟨.zext 32 64, (.var lit, ())⟩ fun p11 =>
             .let_ ⟨.mul i64, (.var p11.fst, .imm 4, ())⟩ fun p12 =>
             .let_ ⟨.add i64, (.var h.tarjan_reach, .var p12.fst, ())⟩ fun p13 =>
             .load i32 (.var p13.fst) fun ld1 =>
             .let_ ⟨.add i32, (.var ld1, .imm 1, ())⟩ fun p14 =>
             .store (.var p14.fst) (.var p10.fst)
               (.group (sig := [[i32]]) (fun _ => .cons (fun p => .jump J (.var p.fst, ())) .nil)
                 fun Js =>
                 .let_ ⟨.zext 32 64, (.var lit, ())⟩ fun p15 =>
                 .let_ ⟨.add i64, (.var h.walk_vals, .var p15.fst, ())⟩ fun p16 =>
                 .load i8 (.var p16.fst) fun ld2 =>
                 .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p17 =>
                 .let_ ⟨.sext 8 32, (.var ld2, ())⟩ fun p18 =>
                 .let_ ⟨.sext 8 32, (.var p17.fst, ())⟩ fun p19 =>
                 .let_ ⟨.cmp .sgt i32 .bool rfl, (.var p18.fst, .var p19.fst, ())⟩ fun p20 =>
                 .jnz (.var p20.fst)
                   (.let_ ⟨.add i32, (sc, .imm 1, ())⟩ fun p21 => .jump Js.fst (.var p21.fst, ()))
                   (.jump Js.fst (sc, ()))))
            (.jump J (sc, ())))
         (.jump J (sc, ()))) m := by
  refine head_wp_zext rfl (by decide) <| head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl ?_
    (fun _ => hJ sc.val trc m rfl hm)
  intro hlt
  have hli : lit.toNat < 2 * h.max_vars.toNat :=
    Nat.lt_of_lt_of_le (by rw [← h2v, ← bv32_setWidth64_toNat lit]; exact of_decide_eq_true hlt)
      (Nat.mul_le_mul_left 2 hcv)
  have hlv : lit.toNat < vs.values.length := hvl.symm ▸ hli
  have hlti : lit.toNat < trc.length := htl.symm ▸ hli
  have hlw : lit.toNat < vs.walk_vals.length := hwl.symm ▸ hli
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl
    ⟨vs.values[lit.toNat]'hlv, (cn_addr8 h.values lit).symm ▸ cm_ld_vals hlv hm, ?_⟩
  refine head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl ?_
      (fun _ => hJ sc.val trc m rfl hm)
  intro _
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| cn_wp_ld32 (bv32_setWidth64_toNat lit) (cm_ld_trc hlti hm) <|
    head_wp_add rfl rfl ?_
  have hs := cm_st_trc (trc[lit.toNat]'hlti + 1#32) hlti hm
  have ha := cn_addr4 h.tarjan_reach (lit.setWidth 64) (bv32_setWidth64_toNat lit)
  refine ⟨ha.symm ▸ hs.1, ?_⟩
  have hm1 := ha.symm ▸ hs.2
  have htl1 : (trc.set lit.toNat (trc[lit.toNat]'hlti + 1#32)).length = trc.length :=
    List.length_set ..
  refine wp_join_group (fun p m' => J p m') (fun _ _ _ h => h) (fun Js hJs => ?_)
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl
    ⟨vs.walk_vals[lit.toNat]'hlw, (cn_addr8 h.walk_vals lit).symm ▸ cm_ld_wvals hlw hm1, ?_⟩
  refine head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_sgt rfl rfl <| head_wp_jnz rfl ?_ ?_
  · intro _; exact head_wp_add rfl rfl <| hJs _ _ (hJ _ _ _ htl1 hm1)
  · intro _; exact hJs _ _ (hJ _ _ _ htl1 hm1)

/-- Soundness of Loop 1 (`while (c < ncl)`) of `kissat_walk_connect_occurrences`. -/
public theorem connect_loop1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp ncl : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {rest : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hsc : h.scratch_cap.toNat < 2 ^ 28)
    (hal_lt : h.arena_len.toNat < 2 ^ 29)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hncl_le : ncl.toNat ≤ h.scratch_cap.toNat)
    (h5ncl : 2200 + 5 * ncl.toNat ≤ h.scratch_cap.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hwv_len : vs.walk_vals.length = 2 * h.max_vars.toNat)
    (htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hm : ConnectMem h hp vs R vs.wsort vs.tarjan_mark vs.tarjan_reach vs.scratch_buf m)
    (hrest : ∀ ulen cb trc1 scr1 m1,
      trc1.length = vs.tarjan_reach.length → scr1.length = vs.scratch_buf.length →
      WalkScrPrefixPres vs.scratch_buf scr1 → ulen.toNat ≤ ncl.toNat →
      ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scr1 m1 →
      wp Γ Q X (rest (ulen, cb, ())) m1) :
    wp Γ Q X (connectLoop1Expr ncl (h.cur_vars <<< 1) h.arena_len
      (2200#64 + (ncl <<< 1)) (2200#64 + (ncl <<< 1) + ncl)
      (2200#64 + (ncl <<< 1) + ncl + ncl)
      h.values h.walk_vals h.arena h.scratch_buf h.tarjan_reach rest) m := by
  have ⟨hbsat, hbupos, hbunsat, _⟩ := cn_base_toNat hsc h5ncl
  have h5lt : 2200 + 5 * ncl.toNat < 2 ^ 64 := cn_lt_pow64 (Nat.lt_of_le_of_lt h5ncl hsc)
  dsimp only [connectLoop1Expr, connectLoop1Sub]
  refine wp_loop_inv
    (Inv := fun p mL =>
      ∃ trcL scrL, trcL.length = vs.tarjan_reach.length ∧ scrL.length = vs.scratch_buf.length ∧
        WalkScrPrefixPres vs.scratch_buf scrL ∧
        p.fst.toNat ≤ ncl.toNat ∧ p.snd.fst.toNat ≤ ncl.toNat ∧
        ConnectMem h hp vs R vs.wsort vs.tarjan_mark trcL scrL mL)
    (μ := fun p _ => ncl.toNat - p.snd.fst.toNat)
    (fun _ hJ => hJ (0#64, 0#64, ()) m
      ⟨vs.tarjan_reach, vs.scratch_buf, rfl, rfl, walkScrPrefixPres_refl _,
        Nat.zero_le _, Nat.zero_le _, hm⟩)
    (fun _ p mL ⟨trcL, scrL, htrcL, hscrL, hpreL, hulen_le, hcb_le, hmL⟩ ihL => ?_)
  clear hm
  let ulen := p.fst; let cb := p.snd.fst
  refine head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl ?_
    (fun _ => hrest ulen cb trcL scrL mL htrcL hscrL hpreL hulen_le hmL)
  intro hcb_b
  have hcb_lt : cb.toNat < ncl.toNat := of_decide_eq_true hcb_b
  have hsh_cb : (cb <<< (1 : Nat)).toNat = 2 * cb.toNat := bv64_shl1_lt63_toNat
    (Nat.lt_trans (Nat.lt_of_lt_of_le hcb_lt hncl_le) (Nat.lt_trans hsc (by decide)))
  have h2cb1 : 2200 + 2 * cb.toNat + 1 < 2200 + 5 * ncl.toNat := by
    have h1 : 2 * cb.toNat + 1 < 2 * ncl.toNat :=
      Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; exact Nat.lt_succ_self _)
        (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hcb_lt))
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 2200) (cn_kmul_le (by decide) _)
  have hidx0_nat := cn_add2200 hsh_cb (Nat.lt_trans (Nat.lt_of_succ_lt h2cb1) h5lt)
  have hidx1_nat : (2200#64 + (cb <<< (1 : Nat)) + 1#64).toNat = 2200 + 2 * cb.toNat + 1 := by
    rw [bv64_add1_toNat (by rw [hidx0_nat]; exact Nat.lt_trans h2cb1 h5lt), hidx0_nat]
  have hi0 : 2200 + 2 * cb.toNat < scrL.length := by
    rw [hscrL, hscr_len]; exact Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt h2cb1) h5ncl
  have hi1 : 2200 + 2 * cb.toNat + 1 < scrL.length := by
    rw [hscrL, hscr_len]; exact Nat.lt_of_lt_of_le h2cb1 h5ncl
  refine head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl (by decide) <|
    head_wp_add rfl rfl <| cn_wp_ld32 hidx0_nat (cm_ld_scr hi0 hmL) ?_
  refine head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_add rfl rfl <| cn_wp_ld32 hidx1_nat (cm_ld_scr hi1 hmL) ?_
  let w0 := scrL[2200 + 2 * cb.toNat]'hi0
  have hcb1 : (cb + 1#64).toNat = cb.toNat + 1 := bv64_add1_toNat
    (cn_lt_pow64 (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hcb_lt) hncl_le) hsc))
  refine wp_join_group
    (fun _ m1 => ∃ trc1, trc1.length = vs.tarjan_reach.length ∧
      ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scrL m1)
    (fun _ p1 m1 ⟨trc1, htrc1, hm1⟩ => ?_)
    (fun Js hJs => ?_)
  · clear hmL
    have hsat_lt := cn_k_add_lt (k := 2) (by decide) hcb_lt
    have hsat_nat : (2200#64 + (ncl <<< (1 : Nat)) + cb).toNat =
        2200 + 2 * ncl.toNat + cb.toNat := by
      rw [bv64_add_toNat (by rw [hbsat]; exact Nat.lt_trans hsat_lt h5lt), hbsat]
    have hsat_i : 2200 + 2 * ncl.toNat + cb.toNat < scrL.length := by
      rw [hscrL, hscr_len]; exact Nat.lt_of_lt_of_le hsat_lt h5ncl
    refine head_wp_add rfl rfl <|
      cn_wp_st32 hsat_nat (cm_st_scr p1.fst hsat_i hm1) fun m_sat hm_sat => ?_
    let scrS := scrL.set (2200 + 2 * ncl.toNat + cb.toNat) p1.fst
    have hscrS_len : scrS.length = vs.scratch_buf.length := (List.length_set ..).trans hscrL
    have hpre_sat : WalkScrPrefixPres vs.scratch_buf scrS :=
      walkScrPrefixPres_trans hpreL (walkScrPrefixPres_set_ge (cn_ge_2200 _ _))
    have hupos_lt := cn_k_add_lt (k := 3) (by decide) hcb_lt
    have hupos_nat : (2200#64 + (ncl <<< (1 : Nat)) + ncl + cb).toNat =
        2200 + 3 * ncl.toNat + cb.toNat := by
      rw [bv64_add_toNat (by rw [hbupos]; exact Nat.lt_trans hupos_lt h5lt), hbupos]
    have hupos_i : 2200 + 3 * ncl.toNat + cb.toNat < scrS.length := by
      rw [hscrS_len, hscr_len]; exact Nat.lt_of_lt_of_le hupos_lt h5ncl
    refine wp_join_group
      (fun pu m2 => ∃ scr2, scr2.length = vs.scratch_buf.length ∧
        WalkScrPrefixPres vs.scratch_buf scr2 ∧ pu.fst.toNat ≤ ncl.toNat ∧
        ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scr2 m2)
      (fun _ pu m2 ⟨scr2, hscr2, hpre2, hu2, hm2⟩ => head_wp_add rfl rfl <|
        ihL (pu.fst, cb + 1#64, ()) m2 (by
          dsimp only; rw [hcb1]; exact Nat.sub_lt_sub_left hcb_lt (Nat.lt_succ_self _))
          ⟨trc1, scr2, htrc1, hscr2, hpre2, hu2, hcb1 ▸ Nat.succ_le_of_lt hcb_lt, hm2⟩)
      (fun Ju hJu => ?_)
    refine wp_join0 (fun m2 => m2 = m_sat)
      (fun _ m2 hm2 => by
        subst hm2
        exact head_wp_add rfl rfl <|
          cn_wp_st32 hupos_nat (cm_st_scr 4294967295#32 hupos_i hm_sat) fun m3 hm3 =>
            hJu (ulen, ()) m3 ⟨_, (List.length_set ..).trans hscrS_len,
              walkScrPrefixPres_trans hpre_sat (walkScrPrefixPres_set_ge (cn_ge_2200 _ _)),
              hulen_le, hm3⟩)
      (fun Je hJe => head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl ?_ (fun _ => hJe m_sat rfl))
    intro _
    refine head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl ?_ (fun _ => hJe m_sat rfl)
    intro hult_b
    have hult : ulen.toNat < ncl.toNat := of_decide_eq_true hult_b
    have hunsat_lt := cn_k_add_lt (k := 4) (by decide) hult
    have hunsat_nat : (2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl + ulen).toNat =
        2200 + 4 * ncl.toNat + ulen.toNat := by
      rw [bv64_add_toNat (by rw [hbunsat]; exact Nat.lt_trans hunsat_lt h5lt), hbunsat]
    refine head_wp_add rfl rfl <|
      cn_wp_st32_tr hupos_nat (cm_st_scr (ulen.setWidth 32) hupos_i hm_sat) fun m_u1 hm_u1 => ?_
    let scrU := scrS.set (2200 + 3 * ncl.toNat + cb.toNat) (ulen.setWidth 32)
    have hscrU_len : scrU.length = vs.scratch_buf.length := (List.length_set ..).trans hscrS_len
    have hunsat_i : 2200 + 4 * ncl.toNat + ulen.toNat < scrU.length := by
      rw [hscrU_len, hscr_len]; exact Nat.lt_of_lt_of_le hunsat_lt h5ncl
    have hu1_lt : ulen.toNat + 1 < 2 ^ 64 :=
      cn_lt_pow64 (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hult) hncl_le) hsc)
    refine head_wp_add rfl rfl <|
      cn_wp_st32_tr hunsat_nat (cm_st_scr (cb.setWidth 32) hunsat_i hm_u1) fun m_u2 hm_u2 =>
        head_wp_add rfl rfl <| hJu (ulen + 1#64, ()) m_u2
          ⟨_, (List.length_set ..).trans hscrU_len,
            walkScrPrefixPres_trans hpre_sat (walkScrPrefixPres_trans
              (walkScrPrefixPres_set_ge (cn_ge_2200 _ _))
              (walkScrPrefixPres_set_ge (cn_ge_2200 _ _))),
            (bv64_add1_toNat hu1_lt) ▸ Nat.succ_le_of_lt hult, hm_u2⟩
  · refine head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl ?_ ?_
    · intro _
      refine head_wp_and rfl rfl <| wp_join_group
        (fun _ m1 => ∃ trc1, trc1.length = vs.tarjan_reach.length ∧
          ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scrL m1)
        (fun _ _ m1 ⟨trc1, htrc1, hm1⟩ =>
          wp_join_group (fun ps m2 => Js ps m2) (fun _ _ _ h => h) fun J2 hJ2 =>
            cn_lit_step hcv_le hvals_len hwv_len (htrc1.trans htrc_len) h2cv hm1
              fun sc' trc' m' ht' hm' =>
                hJ2 (sc', ()) m' (hJs (sc', ()) m' ⟨trc', ht'.trans htrc1, hm'⟩))
        (fun J1 hJ1 => cn_lit_step hcv_le hvals_len hwv_len (htrcL.trans htrc_len) h2cv hmL
          fun sc' trc' m' ht' hm' => hJ1 (sc', ()) m' ⟨trc', ht'.trans htrcL, hm'⟩)
    · intro _
      refine wp_join_group (fun ps m1 => Js ps m1) (fun _ _ _ h => h) fun Jb hJb => ?_
      refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl ?_
          (fun _ => hJb (0#32, ()) mL (hJs (0#32, ()) mL ⟨trcL, htrcL, hmL⟩))
      intro hw3_b
      have hw0_lt : w0.toNat + 3 < 2 ^ 64 :=
        Nat.lt_trans (Nat.add_lt_add_right w0.isLt 3) (by decide)
      have hw03 : (w0.setWidth 64 + 3#64).toNat = w0.toNat + 3 := by
        rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat]; exact hw0_lt),
          bv32_setWidth64_toNat, show (3#64 : BitVec 64).toNat = 3 from rfl]
      have hw3_le : w0.toNat + 3 ≤ h.arena_len.toNat := hw03 ▸ of_decide_eq_true hw3_b
      have hw02 : (w0.setWidth 64 + 2#64).toNat = w0.toNat + 2 := by
        rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat]; exact Nat.lt_of_succ_lt hw0_lt),
          bv32_setWidth64_toNat, show (2#64 : BitVec 64).toNat = 2 from rfl]
      have har_csz : w0.toNat + 2 < vs.arena.length := by
        rw [har_len]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hw3_le hal_le)
      refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        cn_wp_ld32 hw02 (cm_ld_arena har_csz hmL) ?_
      let csz := vs.arena[w0.toNat + 2]'har_csz
      refine wp_join_group (fun ps m1 => Jb ps m1) (fun _ _ _ h => h) fun Jc hJc => ?_
      refine head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl ?_
        (fun _ => hJc (0#32, ()) mL (hJb (0#32, ()) mL (hJs (0#32, ()) mL ⟨trcL, htrcL, hmL⟩)))
      intro _
      refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl ?_
          (fun _ => hJc (0#32, ()) mL (hJb (0#32, ()) mL (hJs (0#32, ()) mL ⟨trcL, htrcL, hmL⟩)))
      intro hwend_b
      have hsum_lt64 : w0.toNat + 3 + csz.toNat < 2 ^ 64 :=
        Nat.lt_trans (Nat.add_lt_add (Nat.lt_of_le_of_lt hw3_le hal_lt) csz.isLt) (by decide)
      have hsum_nat : (w0.setWidth 64 + 3#64 + csz.setWidth 64).toNat =
          w0.toNat + 3 + csz.toNat := by
        rw [bv64_add_toNat (by rw [hw03, bv32_setWidth64_toNat]; exact hsum_lt64),
          hw03, bv32_setWidth64_toNat]
      have hsum_le : w0.toNat + 3 + csz.toNat ≤ h.arena_len.toNat :=
        hsum_nat ▸ of_decide_eq_true hwend_b
      refine wp_loop_inv
        (Inv := fun pj mJ =>
          ∃ trcJ, trcJ.length = vs.tarjan_reach.length ∧ pj.snd.fst.toNat ≤ csz.toNat ∧
            ConnectMem h hp vs R vs.wsort vs.tarjan_mark trcJ scrL mJ)
        (μ := fun pj _ => csz.toNat - pj.snd.fst.toNat)
        (fun _ hJj => hJj (0#32, 0#32, ()) mL ⟨trcL, htrcL, Nat.zero_le _, hmL⟩)
        (fun _ pj mJ ⟨trcJ, htrcJ, hj_le, hmJ⟩ ihJ => ?_)
      let j := pj.snd.fst
      refine head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl ?_
        (fun _ => hJc (pj.fst, ()) mJ (hJb (pj.fst, ()) mJ (hJs (pj.fst, ()) mJ
          ⟨trcJ, htrcJ, hmJ⟩)))
      intro hj_b
      have hj_lt : j.toNat < csz.toNat := of_decide_eq_true hj_b
      have hj_sum_lt : w0.toNat + 3 + j.toNat < w0.toNat + 3 + csz.toNat :=
        Nat.add_lt_add_left hj_lt _
      have hj_nat : (w0.setWidth 64 + 3#64 + j.setWidth 64).toNat = w0.toNat + 3 + j.toNat := by
        have hlt : (w0.setWidth 64 + 3#64).toNat + (j.setWidth 64).toNat < 2 ^ 64 := by
          rw [hw03, bv32_setWidth64_toNat]; exact Nat.lt_trans hj_sum_lt hsum_lt64
        rw [bv64_add_toNat hlt, hw03, bv32_setWidth64_toNat]
      have har_j : w0.toNat + 3 + j.toNat < vs.arena.length := by
        rw [har_len]; exact Nat.lt_of_lt_of_le hj_sum_lt (Nat.le_trans hsum_le hal_le)
      have hj1 : (j + 1#32).toNat = j.toNat + 1 :=
        Common.bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj_lt) csz.isLt)
      refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        cn_wp_ld32 hj_nat (cm_ld_arena har_j hmJ) ?_
      refine wp_join_group
        (fun _ m1 => ∃ trc1, trc1.length = vs.tarjan_reach.length ∧
          ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scrL m1)
        (fun _ p1 m1 ⟨trc1, htrc1, hm1⟩ => head_wp_add rfl rfl <|
          ihJ (p1.fst, j + 1#32, ()) m1 (by
            dsimp only; rw [hj1]; exact Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self _))
            ⟨trc1, htrc1, hj1 ▸ Nat.succ_le_of_lt hj_lt, hm1⟩)
        (fun Jk hJk => cn_lit_step hcv_le hvals_len hwv_len (htrcJ.trans htrc_len) h2cv hmJ
          fun sc' trc' m' ht' hm' => hJk (sc', ()) m' ⟨trc', ht'.trans htrcJ, hm'⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Walk
