/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers2
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExprSyntax
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Helpers and Sub-proofs for `kissat_vivify_commit` (`Proofs.Vivify.CommitHelpers`)

Provides:
1. `ArrSet` carve/merge helpers over `vivCommitArrs` and `VivCommitPostCond`.
2. Pure `BitVec`, `List.Perm`, entailment, and `Nodup` lemmas for `kissat_vivify_commit`.
3. `vivCommitArrs`-framed WP call wrappers for `kissat_backtrack`, `kissat_vivify_unreason`,
   `kissat_vivify_best_watch_slice`, and `kissat_unwatch_large` pair.
4. Complete pure `FC.Head` WP proofs for the `olen = 0` and `olen ≤ 2` branches of
   `kissat_vivify_commit`.

Zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure Arithmetic, Separation & `FC.Head` Micro-Kit -/

private theorem vc_arrLensOk_set {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {a : ArrayFieldTag} {xs : List (Val a.elemTy)}
    (hl : ArrLensOk h as vs) (hxs : xs.length = expectedArrLen h a) :
    ArrLensOk h as (vs.set a xs) := fun b hb => by
  by_cases hba : b = a
  · subst hba; rw [ArrVals.get_set_self]; exact hxs
  · rw [ArrVals.get_set_ne vs hba]; exact hl b hb

private theorem vc_arrSet_congr_set {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {a : ArrayFieldTag} {xs : List (Val a.elemTy)} (hna : a ∉ as) :
    ArrSet h as vs = ArrSet h as (vs.set a xs) :=
  ArrSet.congr_vals fun b hb =>
    (ArrVals.get_set_ne vs (fun hba => hna (by rw [← hba]; exact hb)) xs).symm

private theorem vc_unowned_set {as : List ArrayFieldTag} {vs : ArrVals}
    {a : ArrayFieldTag} {xs : List (Val a.elemTy)} (ha : a ∈ as) :
    ∀ b, b ∉ as → (vs.set a xs) b = vs b := fun b hb =>
  ArrVals.get_set_ne vs (fun hba => hb (by rw [hba]; exact ha)) xs

private theorem vc_ofNat64_sw32 (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, Common.bv32_setWidth64_toNat,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem vc_addr_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  congr 1
  change idx.setWidth 64 * 4#64 = BitVec.ofNat 64 (4 * idx.toNat)
  rw [BitVec.ofNat_mul, vc_ofNat64_sw32, BitVec.mul_comm]

private theorem vc_addr_ck (base : BitVec 64) (c : BitVec 32) (k : Nat) :
    base + (c.setWidth 64 + BitVec.ofNat 64 k) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (c.toNat + k)) := by
  congr 1
  change (c.setWidth 64 + BitVec.ofNat 64 k) * 4#64 = BitVec.ofNat 64 (4 * (c.toNat + k))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, vc_ofNat64_sw32, BitVec.mul_comm]

private theorem vc_addr_c3i (base : BitVec 64) (c i : BitVec 32) :
    base + (c.setWidth 64 + 3#64 + i.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (c.toNat + 3 + i.toNat)) := by
  congr 1
  change (c.setWidth 64 + 3#64 + i.setWidth 64) * 4#64 =
    BitVec.ofNat 64 (4 * (c.toNat + 3 + i.toNat))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_add, vc_ofNat64_sw32, vc_ofNat64_sw32,
    BitVec.mul_comm]

private theorem vc_addr_sext (base : BitVec 64) (c : BitVec 32) {n : Nat}
    (hc : (c.signExtend 64 * 4#64) = BitVec.ofNat 64 (i32.bytes * n)) :
    base + c.signExtend 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (base + ·) hc

private theorem vc_lshr1_toNat (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem vc_btHdr_pres (h : FullHdr) (ta ba hl un qsi qss te pr tl : BitVec 64) :
    let h' := Backtrack.backtrackHdrSet h ta ba hl un qsi qss te pr tl
    h'.dense_mode = h.dense_mode ∧ h'.cur_vars = h.cur_vars ∧ h'.arena_len = h.arena_len ∧
    h'.tmp_len = h.tmp_len ∧ h'.min_clr_len = h.min_clr_len ∧ h'.extend_len = h.extend_len ∧
    h'.oom = h.oom := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem vc_set_wusable_wusable (h : FullHdr) (a b : BitVec 64) :
    (h.set_wusable a).set_wusable b = h.set_wusable b := by cases h; rfl
private theorem vc_set_ni_self (h : FullHdr) : h.set_num_irred h.num_irred = h := by cases h; rfl
private theorem vc_set_nr_self (h : FullHdr) : h.set_num_redundant h.num_redundant = h := by
  cases h; rfl
private theorem vc_set_ni_nr (h : FullHdr) (ni : BitVec 64) :
    (h.set_num_irred ni).set_num_redundant h.num_redundant = h.set_num_irred ni := by cases h; rfl
private theorem vc_vs_flags_self (vs : ArrVals) : { vs with flags := vs.flags } = vs := by
  cases vs; rfl

private theorem vc_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)

private theorem vc_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩

private theorem vc_hdr_ld_base {h : FullHdr} {hp val : BitVec 64} {off : Nat} {m : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h.At hp = m) : loadVal m i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m := hh; rw [hsp] at hm1; exact loadVal_cell64 hm1

private theorem vc_hdr_st_base {h0 h1 : FullHdr} {hp v0 v : BitVec 64} {off : Nat} {m : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h0.At hp = m) : storeOk m i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h1.At hp) (storeMem m i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h0.toBytes m := hh; rw [hsp] at hm1
  have hr := store_cell64 v hm1; refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hu, bytes_slice_replace hp h0.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2

section HeadKit
variable {Γ : Env} {τs : List Ty} {Q : Post τs} {X : XPost} {m : Mem 64}

private theorem vc_wp_ld_hdr {h : FullHdr} {hp val : BitVec 64} {off : Nat} {A B : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont τs} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ A ⋆ B) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl ⟨val, vc_ld_l hm fun a => vc_ld_l a (vc_hdr_ld_base hoff hs), hk⟩

private theorem vc_wp_st_hdr {h0 h1 : FullHdr} {hp v0 : BitVec 64} {v : Arg Val i64} {off : Nat}
    {A B : Mem 64 → Prop} {k : Expr Val Cont τs} (hoff : off + 8 ≤ 1152)
    (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h0.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++
      h0.toBytes.drop (off + 8) = h1.toBytes)
    (hm : (Eq (h0.At hp) ⋆ A ⋆ B) m) (hk : ∀ m', (Eq (h1.At hp) ⋆ A ⋆ B) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .store (t := i64) v (.var p.fst) k) m :=
  head_wp_add rfl rfl <|
    let r := vc_st_l hm fun a => vc_st_l a (vc_hdr_st_base hoff hs hu); ⟨r.1, hk _ r.2⟩

private theorem vc_ext_in {H E A R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ E ⋆ A ⋆ R) m) : (H ⋆ A ⋆ (E ⋆ R)) m := by
  simp only [sep_assoc] at hm ⊢; rw [sep_comm_l E A] at hm; exact hm

private theorem vc_ext_out {H E A R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ A ⋆ (E ⋆ R)) m) : (H ⋆ E ⋆ A ⋆ R) m := by
  simp only [sep_assoc] at hm ⊢; rw [sep_comm_l A E] at hm; exact hm

private theorem vc_take1_map {xs : List (BitVec 32)} (h0 : 0 < xs.length) :
    (xs.take 1).map BitVec.toNat = [(xs[0]'h0).toNat] := by
  rw [List.take_succ_eq_append_getElem h0, List.take_zero, List.nil_append, List.map_cons,
    List.map_nil]

private theorem vc_take2_map {xs : List (BitVec 32)} (h0 : 0 < xs.length) (h1 : 1 < xs.length) :
    (xs.take 2).map BitVec.toNat = [(xs[0]'h0).toNat, (xs[1]'h1).toNat] := by
  rw [List.take_succ_eq_append_getElem h1, List.take_succ_eq_append_getElem h0, List.take_zero,
    List.nil_append, List.cons_append, List.nil_append, List.map_cons, List.map_cons, List.map_nil]

private theorem vc_garb_bit19 (x : BitVec 32) : ((x ||| 524288#32) &&& 0x00080000#32) ≠ 0#32 :=
  fun h0 => by
    have hg := congrArg (·.getLsbD 19) h0
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or,
      show (0x00080000#32 : BitVec 32).getLsbD 19 = true by decide,
      Bool.or_true, Bool.true_and, BitVec.getLsbD_zero] at hg
    cases hg

private theorem vc_wp_st_hdr4 {h0 h1 : FullHdr} {hp v0 : BitVec 64} {v : Arg Val i64} {off : Nat}
    {A B C : Mem 64 → Prop} {k : Expr Val Cont τs} (hoff : off + 8 ≤ 1152)
    (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h0.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++
      h0.toBytes.drop (off + 8) = h1.toBytes)
    (hm : (Eq (h0.At hp) ⋆ A ⋆ B ⋆ C) m)
    (hk : ∀ m', (Eq (h1.At hp) ⋆ A ⋆ B ⋆ C) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .store (t := i64) v (.var p.fst) k) m :=
  head_wp_add rfl rfl <|
    let r := vc_st_l hm fun a => vc_st_l a fun b => vc_st_l b (vc_hdr_st_base hoff hs hu)
    ⟨r.1, hk _ r.2⟩

private theorem vc_wp_ld32_ck4 {H B C : Mem 64 → Prop} {base : BitVec 64} {c : BitVec 32}
    {off : Nat} {ar : List (BitVec 32)} {k : Val i32 → Expr Val Cont τs}
    (hi : c.toNat + off < ar.length) (hm : (H ⋆ array (t := i32) base ar ⋆ B ⋆ C) m)
    (hk : wp Γ Q X (k (ar[c.toNat + off]'hi)) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var c, ())⟩ fun p0 =>
      .let_ ⟨.add i64, (.var p0.fst, .imm (BitVec.ofNat 64 off), ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.fst, .imm 4#64, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.fst, ())⟩ fun p3 => .load i32 (.var p3.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| head_wp_load rfl (vc_addr_ck base c off ▸
      vc_ld_l hm fun a => vc_ld_l a fun b =>
        loadVal_array (t := i32) (by decide) hi (sep_comm H _ ▸ b)) hk

private theorem vc_wp_ld32_sext4 {H B C : Mem 64 → Prop} {base : BitVec 64} {c : BitVec 32}
    {n : Nat} {ar : List (BitVec 32)} {k : Val i32 → Expr Val Cont τs}
    (hc : c.signExtend 64 * 4#64 = BitVec.ofNat 64 (i32.bytes * n)) (hi : n < ar.length)
    (hm : (H ⋆ array (t := i32) base ar ⋆ B ⋆ C) m) (hk : wp Γ Q X (k (ar[n]'hi)) m) :
    wp Γ Q X (.let_ ⟨.sext 32 64, (.imm c, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.fst, .imm 4#64, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .load i32 (.var p2.fst) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (vc_addr_sext base c hc ▸ vc_ld_l hm fun a => vc_ld_l a fun b =>
      loadVal_array (t := i32) (by decide) hi (sep_comm H _ ▸ b)) hk

private theorem vc_wp_decr_hdr_if {h : FullHdr} {hp v0 : BitVec 64} {off : Nat}
    {h1 : FullHdr} {A B : Mem 64 → Prop} {J : Cont []} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 (v0 - 1#64).toInt ++
      h.toBytes.drop (off + 8) = h1.toBytes)
    (hm : (Eq (h.At hp) ⋆ A ⋆ B) m)
    (hDec : ∀ m', (Eq (h1.At hp) ⋆ A ⋆ B) m' → J () m') (hKeep : J () m) :
    wp Γ Q X
      (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p0 =>
       .load i64 (.var p0.fst) fun ld0 =>
       .let_ ⟨.cmp .ugt i64 .bool rfl, (.var ld0, .imm 0#64, ())⟩ fun b =>
       .jnz (.var b.fst)
         (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p1 =>
          .load i64 (.var p1.fst) fun ld1 =>
          .let_ ⟨.sub i64, (.var ld1, .imm 1#64, ())⟩ fun d =>
          .let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p2 =>
          .store (.var d.fst) (.var p2.fst) (.jump J ()))
         (.jump J ())) m :=
  vc_wp_ld_hdr hoff hs hm <| head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun _ => vc_wp_ld_hdr hoff hs hm <| head_wp_sub (va := v0) (vb := 1#64) rfl rfl <|
      vc_wp_st_hdr hoff hs hu hm fun m' hm' => head_wp_jump rfl rfl (hDec m' hm'))
    (fun _ => head_wp_jump rfl rfl hKeep)

private theorem vc_wp_mark_garb_ag {hp : BitVec 64} {h : FullHdr} {ar : List (BitVec 32)}
    {B C : Mem 64 → Prop} {cref hdr0 old_sz : BitVec 32} {k : Expr Val Cont τs}
    (hi : cref.toNat < ar.length) (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ B ⋆ C) m)
    (hk : ∀ m',
      (Eq ((h.set_arena_garbage (h.arena_garbage + 3#64 + old_sz.setWidth 64)).At hp) ⋆
        array (t := i32) h.arena (ar.set cref.toNat (hdr0 ||| 0x00080000#32)) ⋆ B ⋆ C) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.let_ ⟨.zext 32 64, (.var cref, ())⟩ fun p0 =>
       .let_ ⟨.mul i64, (.var p0.fst, .imm 4#64, ())⟩ fun p1 =>
       .let_ ⟨.add i64, (.var h.arena, .var p1.fst, ())⟩ fun p2 =>
       .let_ ⟨.or i32, (.var hdr0, .imm 0x00080000#32, ())⟩ fun v =>
       .store (.var v.fst) (.var p2.fst)
         (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 472), ())⟩ fun p3 =>
          .load i64 (.var p3.fst) fun ld =>
          .let_ ⟨.add i64, (.var ld, .imm 3#64, ())⟩ fun p4 =>
          .let_ ⟨.zext 32 64, (.var old_sz, ())⟩ fun p5 =>
          .let_ ⟨.add i64, (.var p4.fst, .var p5.fst, ())⟩ fun p6 =>
          .let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 472), ())⟩ fun p7 =>
          .store (.var p6.fst) (.var p7.fst) k)) m :=
  let hs := vc_st_l hm fun x => vc_st_l x fun y =>
    let r := store_array (t := i32) (hdr0 ||| 0x00080000#32) (by decide) hi
      (sep_comm (Eq (h.At hp)) _ ▸ y)
    ⟨r.1, sep_comm _ (Eq (h.At hp)) ▸ r.2⟩
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_or (va := hdr0) (vb := 0x00080000#32) rfl rfl
      ⟨vc_addr_u32 h.arena cref ▸ hs.1,
        let hm1 := vc_addr_u32 h.arena cref ▸ hs.2
        head_wp_add rfl rfl
          ⟨h.arena_garbage, vc_ld_l hm1 fun a => vc_ld_l a fun b =>
              vc_ld_l b (vc_hdr_ld_base (by decide) h.slice_arena_garbage),
            head_wp_add (va := h.arena_garbage) (vb := 3#64) rfl rfl <|
            head_wp_zext (va := old_sz) rfl (by decide) <|
            head_wp_add (va := h.arena_garbage + 3#64) (vb := old_sz.setWidth 64) rfl rfl <|
            vc_wp_st_hdr4 (by decide) h.slice_arena_garbage
              (h.set_arena_garbage_toBytes (h.arena_garbage + 3#64 + old_sz.setWidth 64)) hm1 hk⟩⟩

end HeadKit

/-! ## 1. `ArrSet` Carve / Merge & Postcondition Package -/

public abbrev vivCommitArenaRem : List ArrayFieldTag :=
  vivCommitArrs.filter (· ∉ [.arena])

public abbrev vivCommitArenaWs2Rem : List ArrayFieldTag :=
  vivCommitArrs.filter (· ∉ [.arena, .work_stk2])

public abbrev vivCommitArenaFlagsRem : List ArrayFieldTag :=
  vivCommitArrs.filter (· ∉ [.arena, .flags])

private theorem vivSimplifyArrs_sub_commit : vivSimplifyArrs ⊆ vivCommitArrs := by decide

private theorem vivUnreasonArrs_sub_commit : vivUnreasonArrs ⊆ vivCommitArrs := by decide

private theorem vivPropSearchArrs_sub_commit :
    Proofs.Dense.propSearchArrs ⊆ vivCommitArrs := by decide

public theorem viv_commit_capBounds_of_cfgEq {h h' : FullHdr}
    (hcfg : h.CfgEq h') (hcb : VivCapBounds h) : VivCapBounds h' :=
  { red_cap_lt := by
      have heq : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
      rw [heq]; exact hcb.red_cap_lt
    scratch_cap_lt := by
      have heq : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
      rw [heq]; exact hcb.scratch_cap_lt
    delayed_cap_lt := by
      have heq : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
      rw [heq]; exact hcb.delayed_cap_lt }

public theorem viv_commit_carve_arena {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      ArrSet h vivCommitArenaRem vs ⋆ R) m := by
  rw [ArrSet.carve (h := h) (as := vivCommitArrs) (vs := vs) [.arena]
    (by decide) vivCommitArrs_nodup (by decide)] at hm
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm

public theorem viv_commit_merge_arena {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      ArrSet h vivCommitArenaRem vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m := by
  rw [ArrSet.carve (h := h) (as := vivCommitArrs) (vs := vs) [.arena]
    (by decide) vivCommitArrs_nodup (by decide)]
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm

public theorem viv_commit_carve_arena_ws2 {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      ArrSet h vivCommitArenaWs2Rem vs ⋆ R) m := by
  rw [ArrSet.carve (h := h) (as := vivCommitArrs) (vs := vs) [.arena, .work_stk2]
    (by decide) vivCommitArrs_nodup (by decide)] at hm
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm

public theorem viv_commit_merge_arena_ws2 {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      ArrSet h vivCommitArenaWs2Rem vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m := by
  rw [ArrSet.carve (h := h) (as := vivCommitArrs) (vs := vs) [.arena, .work_stk2]
    (by decide) vivCommitArrs_nodup (by decide)]
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm

public theorem viv_commit_carve_arena_flags {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.flags vs.flags ⋆
      ArrSet h vivCommitArenaFlagsRem vs ⋆ R) m := by
  rw [ArrSet.carve (h := h) (as := vivCommitArrs) (vs := vs) [.arena, .flags]
    (by decide) vivCommitArrs_nodup (by decide)] at hm
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm

public theorem viv_commit_merge_arena_flags {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.flags vs.flags ⋆
      ArrSet h vivCommitArenaFlagsRem vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m := by
  rw [ArrSet.carve (h := h) (as := vivCommitArrs) (vs := vs) [.arena, .flags]
    (by decide) vivCommitArrs_nodup (by decide)]
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm

public abbrev VivCommitPostCond (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [i64])
    (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64) : Prop :=
  h0.CfgEq h' → DenseHdrBounds h' → ArrLensOk h' vivCommitArrs vs' →
  CoreWitnessInv F0 F_cur h' vs' → (VivFrameDecOk h0 vs0 → VivFrameDecOk h' vs') →
  ArenaVarsNodup h'.arena_len.toNat vs'.arena → h'.dense_mode = 0#64 →
  h'.cur_vars = h0.cur_vars → h'.arena_len = h0.arena_len →
  h'.first_reducible = h0.first_reducible → h'.probing = h0.probing →
  h'.fuel.toNat ≤ h0.fuel.toNat → h'.cur_level.toNat ≤ h0.cur_level.toNat →
  h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len → h'.extend_len = h0.extend_len →
  (DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h' vs') →
  arenaClauseRefs vs'.arena h'.arena_len.toNat =
    arenaClauseRefs vs0.arena h0.arena_len.toNat →
  (∀ a, a ∉ vivCommitArrs → vs' a = vs0 a) → vs'.glue_used[23]? = vs0.glue_used[23]? →
  (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
  (Eq (h'.At hp) ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m' → Q (r, PUnit.unit) m'

public abbrev VivCommitExtPostCond (F0 : CNF Nat) (F_cur : List (List Nat))
    (ext0 : List (BitVec 64)) (h0 : FullHdr) (vs0 : ArrVals) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [i64])
    (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
    (m' : Mem 64) : Prop :=
  h0.CfgEq h' → M6Geom hp ext' →
  (M6ExtInitOk ext0 → M6ExtInitOk ext' ∧ Tiers.M6ExtW2bPres ext0 ext') →
  DenseHdrBounds h' → ArrLensOk h' vivCommitArrs vs' →
  CoreWitnessInv F0 F_cur h' vs' → (VivFrameDecOk h0 vs0 → VivFrameDecOk h' vs') →
  ArenaVarsNodup h'.arena_len.toNat vs'.arena → h'.dense_mode = 0#64 →
  h'.cur_vars = h0.cur_vars → h'.arena_len = h0.arena_len →
  h'.first_reducible = h0.first_reducible → h'.probing = h0.probing →
  h'.fuel.toNat ≤ h0.fuel.toNat → h'.cur_level.toNat ≤ h0.cur_level.toNat →
  h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len → h'.extend_len = h0.extend_len →
  (DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h' vs') →
  arenaClauseRefs vs'.arena h'.arena_len.toNat =
    arenaClauseRefs vs0.arena h0.arena_len.toNat →
  (∀ a, a ∉ vivCommitArrs → vs' a = vs0 a) → vs'.glue_used[23]? = vs0.glue_used[23]? →
  (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
  (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m' →
  Q (r, PUnit.unit) m'

/-! ## 2. Pure BitVec, Permutation & Entailment Helpers -/

public theorem viv_commit_word_off (x : BitVec 32) (k : Nat)
    (hx : x.toNat + k < 2 * dimacsBound) :
    ((BitVec.setWidth 64 x + BitVec.ofNat 64 k) * 4#64).toNat / 4 = x.toNat + k := by
  unfold dimacsBound at hx
  have hx64 : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
  have hk64 : k < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left k x.toNat) hx)
    (by decide)
  have hxk64 : x.toNat + k < 2 ^ 64 := Nat.lt_trans hx (by decide)
  have hm64 : (x.toNat + k) * 4 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hx (by decide : 0 < 4)) (by decide)
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hx64, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hxk64,
    show (4 % 2 ^ 64 : Nat) = 4 from rfl, Nat.mod_eq_of_lt hm64]
  exact Nat.mul_div_cancel _ (by decide)

public theorem viv_commit_word_off2 (x y : BitVec 32) (k : Nat)
    (hxy : x.toNat + k + y.toNat < 2 * dimacsBound) :
    ((BitVec.setWidth 64 x + BitVec.ofNat 64 k + BitVec.setWidth 64 y) * 4#64).toNat / 4 =
      x.toNat + k + y.toNat := by
  unfold dimacsBound at hxy
  have hx64 : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
  have hy64 : y.toNat < 2 ^ 64 := Nat.lt_trans y.isLt (by decide)
  have hxk : x.toNat + k < 2 * 2 ^ 28 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hxy
  have hk64 : k < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left k x.toNat) hxk)
    (by decide)
  have hxk64 : x.toNat + k < 2 ^ 64 := Nat.lt_trans hxk (by decide)
  have hxy64 : x.toNat + k + y.toNat < 2 ^ 64 := Nat.lt_trans hxy (by decide)
  have hm64 : (x.toNat + k + y.toNat) * 4 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hxy (by decide : 0 < 4)) (by decide)
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hx64, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hy64,
    Nat.mod_eq_of_lt hxk64, Nat.mod_eq_of_lt hxy64,
    show (4 % 2 ^ 64 : Nat) = 4 from rfl, Nat.mod_eq_of_lt hm64]
  exact Nat.mul_div_cancel _ (by decide)

public theorem viv_commit_succ_toNat (x : BitVec 32) (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1).toNat = x.toNat + 1 := by
  change (x + 1#32).toNat = x.toNat + 1
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem viv_commit_sub2_toNat (x : BitVec 32) (hx : 3 ≤ x.toNat) :
    (BitVec.setWidth 64 (x - 2#32)).toNat = x.toNat - 2 := by
  rw [Common.bv32_setWidth64_toNat,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_trans (by decide : 2 ≤ 3) hx))]
  rfl

public theorem viv_commit_perm_props {F_cur : List (List Nat)} {cv mv n : Nat}
    {ws ws' : List (BitVec 32)}
    (hperm : (ws'.take n).Perm (ws.take n))
    (hlen : ws'.length = 2 * mv) (hn : n ≤ mv)
    (hlits : ∀ i < n, (ws[i]?.getD 0#32).toNat < 2 * cv)
    (hnd : ((ws.take n).map fun x => x.toNat / 2).Nodup)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause ((ws.take n).map BitVec.toNat))) :
    (∀ i < n, (ws'[i]?.getD 0#32).toNat < 2 * cv) ∧
      ((ws'.take n).map fun x => x.toNat / 2).Nodup ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause ((ws'.take n).map BitVec.toNat)) := by
  have hn_le_ws' : n ≤ ws'.length :=
    hlen.symm ▸ Nat.le_trans hn (Nat.le_mul_of_pos_left mv (by decide))
  have htake_len : (ws'.take n).length = n := List.length_take_of_le hn_le_ws'
  have htake_len0 : (ws.take n).length = n := hperm.length_eq.symm.trans htake_len
  have hlits' : ∀ i < n, (ws'[i]?.getD 0#32).toNat < 2 * cv := fun i hi => by
    have hi_ws' : i < ws'.length := Nat.lt_of_lt_of_le hi hn_le_ws'
    have hi_t : i < (ws'.take n).length := htake_len.symm ▸ hi
    have hmem : ws'[i]'hi_ws' ∈ ws'.take n :=
      (List.getElem_take (i := i) (h := hi_t)) ▸ List.getElem_mem hi_t
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (hperm.mem_iff.mp hmem)
    have hj_n : j < n := htake_len0 ▸ hj
    have hj_ws : j < ws.length := Nat.lt_of_lt_of_le hj (List.length_take_le' _ _)
    have hget0 : (ws.take n)[j]'hj = ws[j]'hj_ws := List.getElem_take
    rw [List.getElem?_eq_getElem hi_ws', Option.getD_some, ← hj_eq, hget0]
    have hlj := hlits j hj_n
    rwa [List.getElem?_eq_getElem hj_ws, Option.getD_some] at hlj
  have hnd' : ((ws'.take n).map fun x => x.toNat / 2).Nodup :=
    (hperm.map (fun x => x.toNat / 2)).nodup_iff.mpr hnd
  have hent' : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((ws'.take n).map BitVec.toNat)) := by
    rw [Std.Internal.Sat.CNF.entails_clause_def] at hent ⊢
    intro τ hτ
    exact (sat_cnfClause_congr (fun x => (hperm.map BitVec.toNat).mem_iff)).mpr (hent τ hτ)
  exact ⟨hlits', hnd', hent'⟩

/-! ## 3. Callee Wrappers Over `vivCommitArrs` -/

private theorem viv_commit_backtrack_call_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {hp target_lvl : BitVec 64} {τs : List Ty}
    {K : Tup Val [] → Expr Val Cont τs}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post τs} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (hcw : CoreWitnessInv F0 F_cur h vs)
    (htgt : target_lvl.toNat < h.cur_level.toNat → target_lvl.toNat < h.max_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hK : ∀ (h' : FullHdr) (vs' : ArrVals) m',
      h.CfgEq h' → DenseHdrBounds h' → ArrLensOk h' vivCommitArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → (VivFrameDecOk h vs → VivFrameDecOk h' vs') →
      h'.cur_level.toNat ≤ target_lvl.toNat → h'.dense_mode = h.dense_mode →
      h'.cur_vars = h.cur_vars → h'.arena_len = h.arena_len →
      h'.first_reducible = h.first_reducible → h'.probing = h.probing →
      h'.fuel = h.fuel → h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
      h'.extend_len = h.extend_len → h'.oom = h.oom →
      (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
      h'.inconsistent = h.inconsistent → vs'.arena = vs.arena →
      vs'.work_stk2 = vs.work_stk2 → vs'.glue_used = vs.glue_used →
      (∀ a, a ∉ vivCommitArrs → vs' a = vs a) →
      (Eq (h'.At hp) ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m' →
      wp Γ Q X (K PUnit.unit) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
      (Arg.var hp, Arg.var target_lvl, PUnit.unit) K) m := by
  have hbt' := backtrackArrSetSpec_of_spec vivCommitArrs_nodup vivUnreasonArrs_sub_commit hBt
  refine wp_call_of_spec _ _ (hbt' (hp, target_lvl, PUnit.unit) m _ X ?_)
  have hmv31 : h.max_vars.toNat < 2 ^ 31 :=
    Nat.lt_trans hb.max_vars_lt (by unfold dimacsBound; decide)
  let ofLen {α : Type} {xs : List α} (hx : xs.length = h.max_vars.toNat) :
      h.cur_vars.toNat ≤ xs.length :=
    Nat.le_trans hb.cur_vars_le (Nat.le_of_eq hx.symm)
  have hbt_ok : Backtrack.BacktrackOk h vs.values vs.phases_target vs.phases_best vs.flags
      vs.level vs.reason vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score
      target_lvl :=
    { cur_vars_le := hb.cur_vars_le, max_vars_lt := hmv31, trail_end_le := hb.trail_end_le,
      target_lvl_lt := htgt,
      vals_len := (hlen .values (by decide)).symm ▸ Nat.mul_le_mul_left 2 hb.cur_vars_le,
      ptgt_len := ofLen (hlen .phases_target (by decide)),
      pbst_len := ofLen (hlen .phases_best (by decide)),
      fl_len := ofLen (hlen .flags (by decide)),
      lvl_len := ofLen (hlen .level (by decide)),
      rsns_len := ofLen (hlen .reason (by decide)),
      trl_len := ofLen (hlen .trail (by decide)),
      tpos_len := ofLen (hlen .trail_pos (by decide)),
      qs_len := ofLen (hlen .q_stamp (by decide)),
      ftrl_len := (hlen .frame_trail (by decide)).symm ▸ Nat.le_refl _,
      hp_len := ofLen (hlen .heap (by decide)),
      ps_len := ofLen (hlen .pos (by decide)),
      sc_len := ofLen (hlen .score (by decide)) }
  refine ⟨h, vs, R, hbt_ok, hm, ?_⟩
  dsimp only
  by_cases hle : h.cur_level.toNat ≤ target_lvl.toNat
  · rw [ite_eq_left hle]
    exact hK h vs m rfl hb hlen hcw id hle rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl id rfl rfl rfl
      rfl (fun _ _ => rfl) hm
  · rw [ite_eq_right hle]
    intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps'
      m' hpost hm'
    have hptgt := hpost.1; have hpbst := hpost.2.1; have hvals := hpost.2.2.1
    have hlvl := hpost.2.2.2.1; have hrsns := hpost.2.2.2.2.1; have htrl := hpost.2.2.2.2.2.1
    have htpos := hpost.2.2.2.2.2.2.1; have hhp := hpost.2.2.2.2.2.2.2.1
    have hps := hpost.2.2.2.2.2.2.2.2.1; have hte_le := hpost.2.2.2.2.2.2.2.2.2.1
    have hprop_le := hpost.2.2.2.2.2.2.2.2.2.2.1
    let h' := Backtrack.backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl
    let vs' : ArrVals :=
      { vs with
        values := vals', phases_target := ptgt', phases_best := pbst', level := lvl',
        reason := rsns', trail := trl', trail_pos := tpos', heap := hp', pos := ps' }
    have hvs'_eq : vs' =
        ((((((((vs.set .values vals').set .phases_target ptgt').set .phases_best pbst').set
          .level lvl').set .reason rsns').set .trail trl').set .trail_pos tpos').set
            .heap hp').set .pos ps' := rfl
    have hcfg : h.CfgEq h' := rfl
    have hb' : DenseHdrBounds h' :=
      { max_vars_lt := hb.max_vars_lt, arena_cap_lt := hb.arena_cap_lt, wcap_lt := hb.wcap_lt,
        cur_vars_le := hb.cur_vars_le, arena_len_le := hb.arena_len_le, wlen_le := hb.wlen_le,
        trail_end_le := Nat.le_trans hte_le hb.trail_end_le, propagated_le := hprop_le }
    have hlen' : ArrLensOk h' vivCommitArrs vs' := by
      rw [hvs'_eq]
      exact viv_arrLensOk_set_meta
        (vc_arrLensOk_set (vc_arrLensOk_set (vc_arrLensOk_set (vc_arrLensOk_set
          (vc_arrLensOk_set (vc_arrLensOk_set (vc_arrLensOk_set (vc_arrLensOk_set
            (vc_arrLensOk_set hlen (hvals.trans (hlen .values (by decide))))
            (hptgt.trans (hlen .phases_target (by decide))))
            (hpbst.trans (hlen .phases_best (by decide))))
            (hlvl.trans (hlen .level (by decide))))
            (hrsns.trans (hlen .reason (by decide))))
            (htrl.trans (hlen .trail (by decide))))
            (htpos.trans (hlen .trail_pos (by decide))))
            (hhp.trans (hlen .heap (by decide))))
            (hps.trans (hlen .pos (by decide)))) hcfg
    have htrl_le : h.trail_end.toNat ≤ vs.trail.length :=
      (hlen .trail (by decide)).symm ▸ Nat.le_trans hb.trail_end_le hb.cur_vars_le
    have hlt_cl : target_lvl.toNat < h.cur_level.toNat := Nat.lt_of_not_le hle
    have hcw' : CoreWitnessInv F0 F_cur h' vs' :=
      coreWitnessInv_of_backtrack hcw htrl_le hlt_cl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpost
    have hfd' : VivFrameDecOk h vs → VivFrameDecOk h' vs' := fun hfd =>
      viv_frameDecOk_of_backtrack hfd rfl rfl hlt_cl rfl
        (coreWitnessInv_toBacktrackTrailInv hcw htrl_le) hpost
    rcases vc_btHdr_pres h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl with
      ⟨hdm', hcv', hal', htl', hmcl', hext', hoom'⟩
    have hdw' : DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs' := fun hdw0 =>
      viv_denseWatchLargeOk_of_arenaKeep hdw0 hdm' hcv' hal'
        (fun ho => hoom' ▸ ho) rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩)
    have hun' : ∀ a, a ∉ vivCommitArrs → vs' a = vs a := fun a ha => by
      rw [hvs'_eq]
      exact (vc_unowned_set (by decide) a ha).trans <| (vc_unowned_set (by decide) a ha).trans <|
        (vc_unowned_set (by decide) a ha).trans <| (vc_unowned_set (by decide) a ha).trans <|
        (vc_unowned_set (by decide) a ha).trans <| (vc_unowned_set (by decide) a ha).trans <|
        (vc_unowned_set (by decide) a ha).trans <| (vc_unowned_set (by decide) a ha).trans <|
        vc_unowned_set (by decide) a ha
    exact hK h' vs' m' hcfg hb' hlen' hcw' hfd' (Nat.le_refl _) rfl rfl rfl rfl rfl rfl
      htl' hmcl' hext' hoom' hdw' rfl rfl rfl rfl hun' hm'

public theorem viv_commit_backtrack_zero_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {hp : BitVec 64} {op : CmpOp} (hop : op = CmpOp.ne ∨ op = CmpOp.ugt)
    {τs : List Ty} {J : Cont []}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post τs} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (hcw : CoreWitnessInv F0 F_cur h vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hJ : ∀ (h' : FullHdr) (vs' : ArrVals) m',
      h.CfgEq h' → DenseHdrBounds h' → ArrLensOk h' vivCommitArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → h'.cur_level = 0#64 → h'.dense_mode = h.dense_mode →
      h'.cur_vars = h.cur_vars → h'.arena_len = h.arena_len →
      h'.first_reducible = h.first_reducible → h'.probing = h.probing →
      h'.fuel = h.fuel → h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
      h'.extend_len = h.extend_len → h'.oom = h.oom →
      (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
      h'.inconsistent = h.inconsistent → vs'.arena = vs.arena →
      vs'.work_stk2 = vs.work_stk2 → vs'.glue_used = vs.glue_used →
      (∀ a, a ∉ vivCommitArrs → vs' a = vs a) →
      (Eq (h'.At hp) ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m' →
      J PUnit.unit m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var hp, Arg.imm 160, PUnit.unit) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.cmp op i64 Ty.bool (by decide),
           args := (Arg.var ld, Arg.imm 0, PUnit.unit) } fun p =>
       Expr.jnz (Arg.var p.fst)
         (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
           (Arg.var hp, Arg.imm 0, PUnit.unit) fun _ => Expr.jump J PUnit.unit)
         (Expr.jump J PUnit.unit)) m := by
  have htgt0 : (0#64 : BitVec 64).toNat < h.cur_level.toNat →
      (0#64 : BitVec 64).toNat < h.max_vars.toNat := fun hpos =>
    Nat.lt_of_lt_of_le hpos (Nat.le_trans hcw.cur_level_le
      (Nat.le_trans hb.trail_end_le hb.cur_vars_le))
  have hbt_step : wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
        (Arg.var hp, Arg.imm 0, PUnit.unit) fun _ => Expr.jump J PUnit.unit) m := by
    refine viv_commit_backtrack_call_wp hBt (target_lvl := 0#64) hb hlen hcw htgt0 hm ?_
    intro h' vs' m' hcfg hb' hlen' hcw' _ hcl_le hdm hcv hal hfr hpr hfl htl hmcl hext hoom
      hdw hinc har hws2 hgu hun hm'
    exact head_wp_jump rfl rfl <| hJ h' vs' m' hcfg hb' hlen' hcw'
      (BitVec.eq_of_toNat_eq (Nat.le_zero.mp hcl_le)) hdm hcv hal hfr hpr hfl htl hmcl hext hoom
      hdw hinc har hws2 hgu hun hm'
  refine vc_wp_ld_hdr (by decide) h.slice_cur_level hm ?_
  rcases hop with rfl | rfl
  · refine head_wp_cmp_ne (va := h.cur_level) (vb := 0#64) rfl rfl <|
      head_wp_jnz rfl (fun _ => hbt_step) fun hne => head_wp_jump rfl rfl <|
        hJ h vs m rfl hb hlen hcw (bne_eq_false_iff_eq.mp hne) rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl id rfl rfl rfl rfl (fun _ _ => rfl) hm
  · refine head_wp_cmp_ugt (va := h.cur_level) (vb := 0#64) rfl rfl <|
      head_wp_jnz rfl (fun _ => hbt_step) fun hf => head_wp_jump rfl rfl <|
        hJ h vs m rfl hb hlen hcw
          (BitVec.eq_of_toNat_eq (Nat.le_zero.mp (Nat.le_of_not_lt
            (by rw [BitVec.ult] at hf; exact of_decide_eq_false hf))))
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl id rfl rfl rfl rfl (fun _ _ => rfl) hm

private def VcOptBtState (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (m' : Mem 64) : Prop :=
  ∃ (h' : FullHdr) (vs' : ArrVals),
    h.CfgEq h' ∧ DenseHdrBounds h' ∧ ArrLensOk h' vivCommitArrs vs' ∧
    CoreWitnessInv F0 F_cur h' vs' ∧ (VivFrameDecOk h vs → VivFrameDecOk h' vs') ∧
    h'.cur_level.toNat ≤ h.cur_level.toNat ∧ h'.dense_mode = h.dense_mode ∧
    h'.cur_vars = h.cur_vars ∧ h'.arena_len = h.arena_len ∧
    h'.first_reducible = h.first_reducible ∧ h'.probing = h.probing ∧ h'.fuel = h.fuel ∧
    h'.tmp_len = h.tmp_len ∧ h'.min_clr_len = h.min_clr_len ∧ h'.extend_len = h.extend_len ∧
    h'.oom = h.oom ∧ (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') ∧
    h'.inconsistent = h.inconsistent ∧ vs'.arena = vs.arena ∧ vs'.work_stk2 = vs.work_stk2 ∧
    vs'.glue_used = vs.glue_used ∧ (∀ a, a ∉ vivCommitArrs → vs' a = vs a) ∧
    (Eq (h'.At hp) ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m'

public theorem viv_commit_opt_backtrack_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {hp : BitVec 64} {implied olen : BitVec 32} {τs : List Ty} {J : Cont []}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post τs} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (hcw : CoreWitnessInv F0 F_cur h vs)
    (holen3 : 3 ≤ olen.toNat) (holen_max : olen.toNat ≤ h.max_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hJ : ∀ (h' : FullHdr) (vs' : ArrVals) m',
      h.CfgEq h' → DenseHdrBounds h' → ArrLensOk h' vivCommitArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → (VivFrameDecOk h vs → VivFrameDecOk h' vs') →
      h'.cur_level.toNat ≤ h.cur_level.toNat → h'.dense_mode = h.dense_mode →
      h'.cur_vars = h.cur_vars → h'.arena_len = h.arena_len →
      h'.first_reducible = h.first_reducible → h'.probing = h.probing →
      h'.fuel = h.fuel → h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
      h'.extend_len = h.extend_len → h'.oom = h.oom →
      (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
      h'.inconsistent = h.inconsistent → vs'.arena = vs.arena →
      vs'.work_stk2 = vs.work_stk2 → vs'.glue_used = vs.glue_used →
      (∀ a, a ∉ vivCommitArrs → vs' a = vs a) →
      (Eq (h'.At hp) ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m' →
      J PUnit.unit m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
          args := (Arg.var implied, Arg.imm 4294967295, PUnit.unit) } fun p =>
       Expr.jnz (Arg.var p.fst)
          (Expr.let_
            { sig := [i32, i32], code := OpCode.sub i32,
              args := (Arg.var olen, Arg.imm 2, PUnit.unit) } fun p =>
           Expr.let_
             { sig := [i32], code := OpCode.zext 32 64,
               args := (Arg.var p.fst, PUnit.unit) } fun p =>
          Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ => Expr.jump J PUnit.unit) Blocks.nil) fun Js =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var hp, Arg.imm 160, PUnit.unit) } fun p_1 =>
          Expr.load i64 (Arg.var p_1.fst) fun ld =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
              args := (Arg.var ld, Arg.var p.fst, PUnit.unit) } fun p_2 =>
          Expr.jnz (Arg.var p_2.fst)
            (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
              (Arg.var hp, Arg.var p.fst, PUnit.unit) fun _ => Expr.jump Js.fst PUnit.unit)
            (Expr.jump Js.fst PUnit.unit))
         (Expr.jump J PUnit.unit)) m := by
  have htgt : (BitVec.setWidth 64 (olen - 2#32)).toNat < h.cur_level.toNat →
      (BitVec.setWidth 64 (olen - 2#32)).toNat < h.max_vars.toNat := fun _ => by
    rw [viv_commit_sub2_toNat olen holen3]
    exact Nat.lt_of_lt_of_le
      (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 3) holen3) (by decide)) holen_max
  refine head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl ?_ fun _ => head_wp_jump rfl rfl <|
    hJ h vs m rfl hb hlen hcw id (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl id
      rfl rfl rfl rfl (fun _ _ => rfl) hm
  intro _
  refine head_wp_sub (va := olen) (vb := 2#32) rfl rfl <|
    head_wp_zext (va := olen - 2#32) rfl (by decide) <|
    wp_join0 (VcOptBtState F0 F_cur hp h vs R) ?_ ?_
  · intro _ m' hst
    rcases hst with ⟨h', vs', hcfg, hb', hlen', hcw', hfd', hcl_le, hdm, hcv, hal, hfr, hpr, hfl,
      htl, hmcl, hext, hoom, hdw, hinc, har, hws2, hgu, hun, hm'⟩
    rw [Blocks.get_here]
    exact head_wp_jump rfl rfl <| hJ h' vs' m' hcfg hb' hlen' hcw' hfd' hcl_le hdm hcv hal hfr hpr
      hfl htl hmcl hext hoom hdw hinc har hws2 hgu hun hm'
  · intro Js hJs
    refine vc_wp_ld_hdr (by decide) h.slice_cur_level hm <|
      head_wp_cmp_ugt (va := h.cur_level) (vb := (olen - 2#32).setWidth 64) rfl rfl <|
      head_wp_jnz rfl ?_ fun _ => head_wp_jump rfl rfl <|
        hJs m ⟨h, vs, rfl, hb, hlen, hcw, id, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, id, rfl, rfl, rfl, rfl, fun _ _ => rfl, hm⟩
    intro hgt_b
    have hgt_n : (BitVec.setWidth 64 (olen - 2#32)).toNat < h.cur_level.toNat := by
      rw [BitVec.ult] at hgt_b; exact of_decide_eq_true hgt_b
    refine viv_commit_backtrack_call_wp hBt hb hlen hcw htgt hm ?_
    intro h' vs' m' hcfg hb' hlen' hcw' hfd' hcl_t hdm hcv hal hfr hpr hfl htl hmcl hext hoom hdw
      hinc har hws2 hgu hun hm'
    exact head_wp_jump rfl rfl <| hJs m' ⟨h', vs', hcfg, hb', hlen', hcw', hfd',
      Nat.le_trans hcl_t (Nat.le_of_lt hgt_n), hdm, hcv, hal, hfr, hpr, hfl, htl, hmcl, hext, hoom,
      hdw, hinc, har, hws2, hgu, hun, hm'⟩

public theorem viv_commit_unreason_call_wp {Γ : Env}
    (hUnreason : Γ.Has "kissat_vivify_unreason" vivUnreasonSpec)
    {hp : BitVec 64} {cref : BitVec 32} {τs : List Ty}
    {K : Tup Val [] → Expr Val Cont τs}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post τs} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (hcw : CoreWitnessInv F0 F_cur h vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hK : ∀ (h' : FullHdr) (vs' : ArrVals) m',
      h.CfgEq h' → DenseHdrBounds h' → ArrLensOk h' vivCommitArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → (VivFrameDecOk h vs → VivFrameDecOk h' vs') →
      NonActiveReason h' vs' cref.toNat → h'.cur_level.toNat ≤ h.cur_level.toNat →
      h'.dense_mode = h.dense_mode → h'.cur_vars = h.cur_vars → h'.arena_len = h.arena_len →
      h'.first_reducible = h.first_reducible → h'.probing = h.probing → h'.fuel = h.fuel →
      h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len → h'.extend_len = h.extend_len →
      h'.oom = h.oom → (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
      h'.inconsistent = h.inconsistent → vs'.arena = vs.arena → vs'.work_stk2 = vs.work_stk2 →
      vs'.glue_used = vs.glue_used → (∀ a, a ∉ vivCommitArrs → vs' a = vs a) →
      (Eq (h'.At hp) ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m' →
      wp Γ Q X (K PUnit.unit) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := []) "kissat_vivify_unreason"
      (Arg.var hp, Arg.var cref, PUnit.unit) K) m := by
  have hur := vivUnreasonArrSetSpec_of_spec vivCommitArrs_nodup vivUnreasonArrs_sub_commit hUnreason
  refine wp_call_of_spec _ _ (hur (hp, cref, PUnit.unit) m _ X ?_)
  have hlen_u := viv_arrLensOk_subset vivUnreasonArrs_sub_commit hlen
  have htrl_le : h.trail_end.toNat ≤ vs.trail.length :=
    (hlen .trail (by decide)).symm ▸ Nat.le_trans hb.trail_end_le hb.cur_vars_le
  refine ⟨h, vs, R, hb.max_vars_lt, hb.cur_vars_le, hb.trail_end_le, hcw.cur_level_le,
    hlen_u, coreWitnessInv_toBacktrackTrailInv hcw htrl_le,
    coreWitnessInv_toLevel0RsnNone hcw, hm, ?_⟩
  intro h' vs' m' hmp hlen'_u hna hcl_le _ hft_eq hun_u hdisj hm'
  have har_eq : vs'.arena = vs.arena := hun_u .arena (by decide)
  have hwv_eq : vs'.watch_vec = vs.watch_vec := hun_u .watch_vec (by decide)
  have hws_eq : vs'.watch_stk = vs.watch_stk := hun_u .watch_stk (by decide)
  have hws2_eq : vs'.work_stk2 = vs.work_stk2 := hun_u .work_stk2 (by decide)
  have hgu_eq : vs'.glue_used = vs.glue_used := hun_u .glue_used (by decide)
  have hun_c : ∀ a, a ∉ vivCommitArrs → vs' a = vs a :=
    viv_unowned_mono vivUnreasonArrs_sub_commit hun_u
  rcases hdisj with ⟨hh_eq, hvs_eq⟩ | ⟨hcl0, hcl_pos, hbp, hhdr⟩
  · subst hh_eq hvs_eq
    exact hK h' vs' m' hmp.cfg hb hlen hcw id hna hcl_le hmp.dense_mode hmp.cur_vars
      hmp.arena_len hmp.first_reducible hmp.probing hmp.fuel hmp.tmp_len hmp.min_clr_len
      hmp.extend_len hmp.oom id hmp.inconsistent har_eq hws2_eq hgu_eq hun_c hm'
  · have hte_le := hbp.2.2.2.2.2.2.2.2.2.1; have hprop_le := hbp.2.2.2.2.2.2.2.2.2.2.1
    have hb' : DenseHdrBounds h' :=
      { max_vars_lt := by have := hb.max_vars_lt; rw [hhdr]; exact this
        arena_cap_lt := by have := hb.arena_cap_lt; rw [hhdr]; exact this
        wcap_lt := by have := hb.wcap_lt; rw [hhdr]; exact this
        cur_vars_le := by rw [hmp.cur_vars]; have := hb.cur_vars_le; rw [hhdr]; exact this
        arena_len_le := by rw [hmp.arena_len]; have := hb.arena_len_le; rw [hhdr]; exact this
        wlen_le := by rw [hmp.wlen]; have := hb.wlen_le; rw [hhdr]; exact this
        trail_end_le := by rw [hmp.cur_vars]; exact Nat.le_trans hte_le hb.trail_end_le
        propagated_le := hprop_le }
    have hlen' : ArrLensOk h' vivCommitArrs vs' := viv_arrLensOk_merge hmp.cfg hlen hlen'_u hun_u
    have hlt0 : (0#64 : BitVec 64).toNat < h.cur_level.toNat := hcl_pos
    have hcw' : CoreWitnessInv F0 F_cur h' vs' :=
      coreWitnessInv_of_backtrack hcw htrl_le hlt0 hmp.cur_vars hmp.arena_len hmp.wlen
        hmp.dense_mode hmp.inconsistent hcl0 har_eq hwv_eq hws_eq hft_eq hbp
    have hdw' : DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs' := fun hdw0 =>
      viv_denseWatchLargeOk_of_arenaKeep hdw0 hmp.dense_mode hmp.cur_vars hmp.arena_len
        (fun ho => by rw [hmp.oom] at ho; exact ho) hwv_eq hws_eq
        (by rw [har_eq, hmp.arena_len]) (fun _ _ => by rw [har_eq]; exact ⟨rfl, rfl, rfl⟩)
    exact hK h' vs' m' hmp.cfg hb' hlen' hcw' (fun _ => viv_frameDecOk_of_curLevel_zero hcl0)
      hna hcl_le hmp.dense_mode hmp.cur_vars hmp.arena_len hmp.first_reducible hmp.probing hmp.fuel
      hmp.tmp_len hmp.min_clr_len hmp.extend_len hmp.oom hdw' hmp.inconsistent har_eq hws2_eq
      hgu_eq hun_c hm'

public theorem viv_commit_best_watch_slice_call_wp {Γ : Env}
    (hBestWatchSlice : Γ.Has "kissat_vivify_best_watch_slice" vivBestWatchSliceSpec)
    {hp ws2_ptr : BitVec 64} {start olen : BitVec 32} {τs : List Ty}
    {K : Tup Val [] → Expr Val Cont τs}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post τs} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (hws2_ptr : h.work_stk2 = ws2_ptr)
    (hstart_lt : start.toNat < olen.toNat)
    (holen_max : olen.toNat ≤ h.max_vars.toNat)
    (hlits : ∀ i < olen.toNat, (vs.work_stk2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hK : ∀ ws2' m',
      ws2'.length = 2 * h.max_vars.toNat →
      (ws2'.take olen.toNat).Perm (vs.work_stk2.take olen.toNat) →
      ArrLensOk h vivCommitArrs { vs with work_stk2 := ws2' } →
      (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs { vs with work_stk2 := ws2' } ⋆ R) m' →
      wp Γ Q X (K PUnit.unit) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i32, i32]) (bs := []) "kissat_vivify_best_watch_slice"
      (Arg.var hp, Arg.var ws2_ptr, Arg.imm start, Arg.var olen, PUnit.unit) K) m := by
  rw [← hws2_ptr]
  have hsub3 : ([.values, .level, .work_stk2] : List ArrayFieldTag) ⊆ vivCommitArrs := by decide
  have hm_c : (Eq (h.At hp) ⋆ ArrSet h vivBestWatchSliceArrs vs ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      (ArrSet h (vivCommitArrs.filter (· ∉ [.values, .level, .work_stk2])) vs ⋆ R)) m := by
    rw [ArrSet.carve (h := h) (as := vivCommitArrs) (vs := vs) [.values, .level, .work_stk2]
      hsub3 vivCommitArrs_nodup (by decide)] at hm
    simpa only [vivBestWatchSliceArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
      using hm
  have hlen_bw := viv_arrLensOk_subset vivBestWatchSliceArrs_sub_commit hlen
  have hws2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have holen_le_ws : olen.toNat ≤ vs.work_stk2.length :=
    hws2_len.symm ▸ Nat.le_trans holen_max (Nat.le_mul_of_pos_left _ (by decide))
  have htake_len : (vs.work_stk2.take olen.toNat).length = olen.toNat :=
    List.length_take_of_le holen_le_ws
  have hsp := array_append (t := i32) h.work_stk2 (vs.work_stk2.take olen.toNat)
    (vs.work_stk2.drop olen.toNat)
  rw [List.take_append_drop] at hsp; rw [hsp] at hm_c
  refine wp_call_of_spec _ _ (hBestWatchSlice (hp, h.work_stk2, start, olen, PUnit.unit) m _ X ?_)
  refine ⟨h, vs, vs.work_stk2.take olen.toNat, _, hb.max_vars_lt, hb.cur_vars_le, hstart_lt,
    Nat.le_of_eq htake_len.symm, Nat.lt_of_le_of_lt (htake_len.symm ▸ holen_max) hb.max_vars_lt,
    hlen_bw, fun k _ hk => by rw [List.getElem?_take_of_lt hk]; exact hlits k hk,
    by simpa only [sep_assoc] using hm_c, ?_⟩
  intro lits' m' hlen_lits hperm _ _ hm'
  have hlits'_len : lits'.length = olen.toNat := hlen_lits.trans htake_len
  let ws2' := lits' ++ vs.work_stk2.drop olen.toNat
  have hws2'_len : ws2'.length = 2 * h.max_vars.toNat := by
    rw [List.length_append, List.length_drop, hlits'_len, hws2_len,
      Nat.add_sub_of_le (hws2_len ▸ holen_le_ws)]
  have hperm' : (ws2'.take olen.toNat).Perm (vs.work_stk2.take olen.toNat) := by
    have htk : ws2'.take olen.toNat = lits' := by
      dsimp only [ws2']
      rw [List.take_append_of_le_length (Nat.le_of_eq hlits'_len.symm),
        List.take_of_length_le (Nat.le_of_eq hlits'_len)]
    have htk2 : lits'.take olen.toNat = lits' := List.take_of_length_le (Nat.le_of_eq hlits'_len)
    have htk3 : (vs.work_stk2.take olen.toNat).take olen.toNat = vs.work_stk2.take olen.toNat :=
      List.take_of_length_le (Nat.le_of_eq htake_len)
    rw [htk, ← htk2, ← htk3]; exact hperm
  have hsp' := array_append (t := i32) h.work_stk2 lits' (vs.work_stk2.drop olen.toNat)
  rw [hlen_lits] at hsp'
  let vs' := vs.set .work_stk2 ws2'
  have hbw_eq : ArrSet h vivBestWatchSliceArrs vs = ArrSet h vivBestWatchSliceArrs vs' :=
    vc_arrSet_congr_set (by decide)
  have hrem_eq :
      ArrSet h (vivCommitArrs.filter (· ∉ [.values, .level, .work_stk2])) vs =
      ArrSet h (vivCommitArrs.filter (· ∉ [.values, .level, .work_stk2])) vs' :=
    vc_arrSet_congr_set (by decide)
  have hm_m : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs' ⋆ R) m' := by
    have hm1 : (Eq (h.At hp) ⋆ ArrSet h vivBestWatchSliceArrs vs' ⋆
        array (t := i32) h.work_stk2 ws2' ⋆
        ArrSet h (vivCommitArrs.filter (· ∉ [.values, .level, .work_stk2])) vs' ⋆ R) m' := by
      rw [hsp', ← hbw_eq, ← hrem_eq]; simpa only [sep_assoc] using hm'
    rw [ArrSet.carve (h := h) (as := vivCommitArrs) (vs := vs') [.values, .level, .work_stk2]
      hsub3 vivCommitArrs_nodup (by decide)]
    simp only [vivBestWatchSliceArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
      at hm1 ⊢
    exact hm1
  exact hK ws2' m' hws2'_len hperm' (vc_arrLensOk_set (a := .work_stk2) hlen hws2'_len) hm_m

private theorem viv_commit_prop_ign_call_wp {Γ : Env}
    (hPropIgn : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    {hp ignore_ref : BitVec 64} {τs : List Ty}
    {K : Tup Val [i64] → Expr Val Cont τs}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post τs} {X : XPost}
    (hm6 : M6Geom hp ext) (hb : DenseHdrBounds h) (hcap : VivCapBounds h)
    (hlen : ArrLensOk h vivCommitArrs vs) (hcw : CoreWitnessInv F0 F_cur h vs)
    (hdw : DenseWatchLargeOk h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hdm : h.dense_mode = 0#64)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hK : ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals) m',
      VivPropPost F0 F_cur hp h h' ext ext' vs vs' r →
      ArrLensOk h' vivCommitArrs vs' →
      (∀ a, a ∉ vivCommitArrs → vs' a = vs a) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m' →
      wp Γ Q X (K (r, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "kissat_propagate_ignore"
      (Arg.var hp, Arg.imm ignore_ref, PUnit.unit) K) m := by
  have hm_c := viv_carve_xin vivPropSearchArrs_sub_commit vivCommitArrs_nodup (by decide) hm
  refine wp_call_of_spec _ _ (hPropIgn (hp, ignore_ref, PUnit.unit) m _ X ?_)
  refine ⟨F0, F_cur, ext, h, vs, _, hm6, hb, hcap,
    viv_arrLensOk_subset vivPropSearchArrs_sub_commit hlen, hcw, hdw, hnd, hdm, hm_c, ?_⟩
  intro r ext' h' vs' m' hpost _ hm'
  exact hK r ext' h' vs' m' hpost
    (viv_arrLensOk_merge hpost.hdr.cfg hlen hpost.lens hpost.unowned)
    (viv_unowned_mono vivPropSearchArrs_sub_commit hpost.unowned)
    (viv_merge_xin vivPropSearchArrs_sub_commit vivCommitArrs_nodup (by decide)
      hpost.hdr.cfg hpost.unowned hm')

c0_subexpr! vivCommitNsz12Sub from kissat_vivify_commit_body at [to_jnz 3, jnzT]
private c0_subexpr! vivCommitDecrElimSub from vivCommitNsz12Sub at [body 0, body 0, to_group, entry]
c0_subexpr! vivCommitElimCLoopSub from vivCommitDecrElimSub at
  [to_jnz, jnzF, body 0, to_group]

public noncomputable abbrev vivCommitElimCLoopExpr
    (fl_ptr ar_ptr : Val i64) (cref old_sz : Val i32)
    (Js_out : Cont []) : Expr Val Cont [i64] :=
  vivCommitElimCLoopSub cref ar_ptr old_sz (Js_out, ()) fl_ptr

public theorem viv_commit_elim_c_loop_wp {Γ : Env}
    {fl_ptr ar_ptr : BitVec 64} {cref old_sz : BitVec 32} {Js_out : Cont []}
    {ar fl : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {mv : Nat}
    (hfl_len : fl.length = mv) (_hmv_lt : mv < 2 * dimacsBound)
    (hbd_ar : cref.toNat + 3 + old_sz.toNat ≤ ar.length)
    (hbd_sz : cref.toNat + 3 + old_sz.toNat < 2 * dimacsBound)
    (hlits : ∀ k < old_sz.toNat, ∀ hk : cref.toNat + 3 + k < ar.length,
      (ar[cref.toNat + 3 + k]'hk).toNat < 2 * mv)
    (hm : (array (t := i32) ar_ptr ar ⋆ array (t := i32) fl_ptr fl ⋆ R) m)
    (hJ : ∀ fl' m',
      fl'.length = fl.length →
      (array (t := i32) ar_ptr ar ⋆ array (t := i32) fl_ptr fl' ⋆ R) m' →
      Js_out PUnit.unit m') :
    wp Γ Q X (vivCommitElimCLoopExpr fl_ptr ar_ptr cref old_sz Js_out) m := by
  let _ := hbd_sz
  unfold vivCommitElimCLoopExpr vivCommitElimCLoopSub
  refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32)) (fun s => s.1)
    (fun s => old_sz.toNat - s.1.toNat)
    (fun s mc => s.1.toNat ≤ old_sz.toNat ∧ s.2.length = fl.length ∧
      (array (t := i32) ar_ptr ar ⋆ array (t := i32) fl_ptr s.2 ⋆ R) mc) ?_ ?_
  · intro Js hJs; exact head_wp_jump rfl rfl <| hJs (0#32, fl) m ⟨Nat.zero_le _, rfl, hm⟩
  · intro Js st mc hst ih
    rcases hst with ⟨hk_le, hfl_c, hmc⟩
    rw [Blocks.get_here]; dsimp only
    let k := st.1; let fl_c := st.2
    refine head_wp_cmp_ult (va := k) (vb := old_sz) rfl rfl <| head_wp_jnz rfl ?_ fun _ =>
      head_wp_jump rfl rfl (hJ fl_c mc hfl_c hmc)
    intro hlt_b
    have hlt_n : k.toNat < old_sz.toNat := by
      rw [BitVec.ult] at hlt_b; exact of_decide_eq_true hlt_b
    have hidx_lt : cref.toNat + 3 + k.toNat < ar.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt_n _) hbd_ar
    let lc := ar[cref.toNat + 3 + k.toNat]'hidx_lt
    have hvar_lt : (lc >>> (1 : Nat)).toNat < fl_c.length := by
      rw [hfl_c, hfl_len, vc_lshr1_toNat]
      exact Nat.div_lt_of_lt_mul (Nat.mul_comm 2 mv ▸ hlits k.toNat hlt_n hidx_lt)
    have hsucc : (k + 1#32).toNat = k.toNat + 1 :=
      viv_commit_succ_toNat k (Nat.lt_of_le_of_lt hlt_n old_sz.isLt)
    have hld_ar : loadVal mc i32 (ar_ptr + BitVec.ofNat 64 (i32.bytes * (cref.toNat + 3 + k.toNat)))
        = some lc :=
      vc_ld_l hmc (loadVal_array (t := i32) (by decide) hidx_lt)
    have hld_fl : loadVal mc i32 (fl_ptr + BitVec.ofNat 64 (i32.bytes * (lc >>> (1 : Nat)).toNat))
        = some (fl_c[(lc >>> (1 : Nat)).toNat]'hvar_lt) :=
      vc_ld_l hmc fun a =>
        loadVal_array (t := i32) (by decide) hvar_lt (sep_comm (array (t := i32) ar_ptr ar) _ ▸ a)
    let nv := (fl_c[(lc >>> (1 : Nat)).toNat]'hvar_lt) ||| 16#32
    have hst_fl := vc_st_l hmc fun a =>
      let r := store_array (t := i32) nv (by decide) hvar_lt
        (sep_comm (array (t := i32) ar_ptr ar) _ ▸ a)
      ⟨r.1, sep_comm _ (array (t := i32) ar_ptr ar) ▸ r.2⟩
    refine head_wp_zext (va := cref) rfl (by decide) <|
      head_wp_add (va := cref.setWidth 64) (vb := 3#64) rfl rfl <|
      head_wp_zext (va := k) rfl (by decide) <|
      head_wp_add (va := cref.setWidth 64 + 3#64) (vb := k.setWidth 64) rfl rfl <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_load rfl (vc_addr_c3i ar_ptr cref k ▸ hld_ar) <|
      head_wp_lshr_imm (c := 1) (va := lc) rfl (by decide) <|
      head_wp_zext (va := lc >>> (1 : Nat)) rfl (by decide) <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_lshr_imm (c := 1) (va := lc) rfl (by decide) <|
      head_wp_zext (va := lc >>> (1 : Nat)) rfl (by decide) <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_load rfl (vc_addr_u32 fl_ptr (lc >>> (1 : Nat)) ▸ hld_fl) <|
      head_wp_or (va := fl_c[(lc >>> (1 : Nat)).toNat]'hvar_lt) (vb := 16#32) rfl rfl
      ⟨vc_addr_u32 fl_ptr (lc >>> (1 : Nat)) ▸ hst_fl.1, ?_⟩
    refine head_wp_add (va := k) (vb := 1#32) rfl rfl <| head_wp_jump rfl rfl <|
      ih (k + 1#32, fl_c.set (lc >>> (1 : Nat)).toNat nv) _
        (hsucc ▸ Nat.sub_lt_sub_left hlt_n (Nat.lt_succ_self k.toNat))
        ⟨hsucc ▸ hlt_n, by rw [List.length_set]; exact hfl_c,
          vc_addr_u32 fl_ptr (lc >>> (1 : Nat)) ▸ hst_fl.2⟩

public theorem viv_commit_unwatch_two_wp {Γ : Env}
    (hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec)
    {hp ar_ptr : BitVec 64} {cref : BitVec 32} {τs : List Ty}
    {K : Expr Val Cont τs}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post τs} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hmw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk)
    (hdm : h.dense_mode = 0#64) (hoom : h.oom = 0#64)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hgarb : arenaClauseGarb vs.arena cref.toNat = false)
    (har_ptr : h.arena = ar_ptr)
    (hcref3_lt : cref.toNat + 3 < vs.arena.length)
    (hcref4_lt : cref.toNat + 4 < vs.arena.length)
    (hcref_bd : cref.toNat + 4 < 2 * dimacsBound)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hK : ∀ wus' wv' ws' m',
      h.CfgEq (h.set_wusable wus') →
      DenseHdrBounds (h.set_wusable wus') →
      ArrLensOk (h.set_wusable wus') vivCommitArrs
        { vs with watch_vec := wv', watch_stk := ws' } →
      ModeWatchesInv F_cur (h.set_wusable wus').cur_vars.toNat
        (h.set_wusable wus').arena_len.toNat (h.set_wusable wus').wlen.toNat
        (h.set_wusable wus').dense_mode vs.arena wv' ws' →
      (DenseWatchLargeOk h vs →
        DenseWatchLargeOk (h.set_wusable wus') { vs with watch_vec := wv', watch_stk := ws' } ∧
        ∀ l < 2 * (h.set_wusable wus').cur_vars.toNat,
          ∀ pr ∈ arenaWatchLargePairs ws' (watchOff wv' l) (watchSize wv' l), pr.2 ≠ cref) →
      (Eq ((h.set_wusable wus').At hp) ⋆
        ArrSet (h.set_wusable wus') vivCommitArrs
          { vs with watch_vec := wv', watch_stk := ws' } ⋆ R) m' →
      wp Γ Q X K m') :
    wp Γ Q X
      (Expr.let_
         { sig := [i32], code := OpCode.zext 32 64,
           args := (Arg.var cref, PUnit.unit) } fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64,
           args := (Arg.var p.fst, Arg.imm 3, PUnit.unit) } fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.mul i64,
           args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64,
           args := (Arg.var ar_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
       Expr.load i32 (Arg.var p.fst) fun ld =>
       Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
         (Arg.var hp, Arg.var ld, Arg.var cref, PUnit.unit) fun _ =>
       Expr.let_
         { sig := [i32], code := OpCode.zext 32 64,
           args := (Arg.var cref, PUnit.unit) } fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64,
           args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.mul i64,
           args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64,
           args := (Arg.var ar_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
       Expr.load i32 (Arg.var p.fst) fun ld =>
       Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
         (Arg.var hp, Arg.var ld, Arg.var cref, PUnit.unit) fun _ => K) m := by
  rw [← har_ptr]
  have hwf0 := ha.refs_wf cref.toNat href
  have hbd_ar : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length :=
    Nat.le_trans hwf0.2.2.1 (Nat.le_trans hwf0.2.2.2.1
      ((hlen .arena (by decide)).symm ▸ hb.arena_len_le))
  have hsz2 : 2 ≤ arenaClauseSize vs.arena cref.toNat := Nat.le_trans (by decide : 2 ≤ 3) hwf0.2.1
  have hl0_lt : (vs.arena[cref.toNat + 3]'hcref3_lt).toNat < 2 * h.cur_vars.toNat := by
    refine ha.lits_lt cref.toNat href hgarb _
      ((arenaClauseLits_mem_iff hbd_ar).mpr ⟨0, Nat.lt_of_lt_of_le (by decide) hsz2, ?_⟩)
    rw [List.getElem?_eq_getElem hcref3_lt]; rfl
  have hl1_lt : (vs.arena[cref.toNat + 4]'hcref4_lt).toNat < 2 * h.cur_vars.toNat := by
    refine ha.lits_lt cref.toNat href hgarb _
      ((arenaClauseLits_mem_iff hbd_ar).mpr ⟨1, Nat.lt_of_lt_of_le (by decide) hsz2, ?_⟩)
    rw [List.getElem?_eq_getElem hcref4_lt]; rfl
  have hal30 : h.arena_len.toNat < 2 ^ 30 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hb.arena_len_le hb.arena_cap_lt)
      (by unfold dimacsBound; decide)
  have hcr30 : (cref &&& 0xC0000000#32) = 0#32 :=
    viv_bv32_bit30_31_zero_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ 4) hcref_bd)
      (by unfold dimacsBound; decide))
  have hwat0 : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    simpa only [ModeWatchesInv, hdm, ↓reduceIte] using hmw
  refine vc_wp_ld32_ck4 hcref3_lt (viv_commit_carve_arena hm) ?_
  refine viv_unwatch_one_wp hUnw vivCommitArrs_nodup (by decide) hb hlen hmw hm ?_
  intro wus1 wv1 ws1 m1 _ hb1 hlen1 hmw1 hsub1_fn habs1_fn hm1
  have hm1_a : (Eq ((h.set_wusable wus1).At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      ArrSet (h.set_wusable wus1) vivCommitArenaRem { vs with watch_vec := wv1, watch_stk := ws1 } ⋆
      R) m1 := viv_commit_carve_arena hm1
  refine vc_wp_ld32_ck4 (off := 4) hcref4_lt hm1_a ?_
  refine viv_unwatch_one_wp hUnw vivCommitArrs_nodup (by decide) hb1 hlen1 hmw1 hm1 ?_
  intro wus2 wv2 ws2 m2 _ hb2 hlen2 hmw2 hsub2_fn habs2_fn hm2
  let h2 := h.set_wusable wus2
  have h2_eq : ((h.set_wusable wus1).set_wusable wus2) = h2 := vc_set_wusable_wusable h wus1 wus2
  rw [h2_eq] at hb2 hlen2 hmw2 hm2
  have hdw_abs : DenseWatchLargeOk h vs →
      DenseWatchLargeOk h2 { vs with watch_vec := wv2, watch_stk := ws2 } ∧
      ∀ l < 2 * h2.cur_vars.toNat,
        ∀ pr ∈ arenaWatchLargePairs ws2 (watchOff wv2 l) (watchSize wv2 l), pr.2 ≠ cref := by
    intro hdw0
    have hsub1 := hsub1_fn hdm F_cur h.arena_len.toNat vs.arena hal30 hwat0
    have habs1 := habs1_fn hl0_lt hcr30 hdm F_cur h.arena_len.toNat vs.arena hal30 hwat0
      (hdw0 hdm _ hl0_lt).1
    have hwat1 : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        vs.arena wv1 ws1 := by
      change ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        h.dense_mode vs.arena wv1 ws1 at hmw1
      simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw1; exact hmw1
    have hsub2 := hsub2_fn hdm F_cur h.arena_len.toNat vs.arena hal30 hwat1
    have habs2 := habs2_fn hl1_lt hcr30 hdm F_cur h.arena_len.toNat vs.arena hal30 hwat1
      ((hsub1 _ hl1_lt).map _ |>.nodup (hdw0 hdm _ hl1_lt).1)
    exact viv_denseWatchLargeOk_unwatch_two (h2 := h2)
      (vs2 := { vs with watch_vec := wv2, watch_stk := ws2 })
      hdw0 hdm hoom hgarb hl0_lt hl1_lt
      (by rw [List.getElem?_eq_getElem hcref3_lt, Option.getD_some])
      (by rw [List.getElem?_eq_getElem hcref4_lt, Option.getD_some])
      hsub1 habs1 hsub2 habs2 rfl rfl rfl hdm
  exact hK wus2 wv2 ws2 m2 rfl hb2 hlen2 hmw2 hdw_abs hm2

/-! ## 4. Small Branches (`olen = 0`, `olen ≤ 2`) -/

private def VcBt0State (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h1 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) (m2 : Mem 64) : Prop :=
  ∃ (h2 : FullHdr) (vs2 : ArrVals),
    h1.CfgEq h2 ∧ DenseHdrBounds h2 ∧ ArrLensOk h2 vivCommitArrs vs2 ∧
    CoreWitnessInv F0 F_cur h2 vs2 ∧ h2.cur_level = 0#64 ∧
    h2.dense_mode = h1.dense_mode ∧ h2.cur_vars = h1.cur_vars ∧ h2.arena_len = h1.arena_len ∧
    h2.first_reducible = h1.first_reducible ∧ h2.probing = h1.probing ∧ h2.fuel = h1.fuel ∧
    h2.tmp_len = h1.tmp_len ∧ h2.min_clr_len = h1.min_clr_len ∧ h2.extend_len = h1.extend_len ∧
    h2.oom = h1.oom ∧ (DenseWatchLargeOk h1 vs0 → DenseWatchLargeOk h2 vs2) ∧
    vs2.arena = vs0.arena ∧ vs2.work_stk2 = vs0.work_stk2 ∧ vs2.glue_used = vs0.glue_used ∧
    (∀ a, a ∉ vivCommitArrs → vs2 a = vs0 a) ∧
    (Eq (h2.At hp) ⋆ ArrSet h2 vivCommitArrs vs2 ⋆ R) m2

public theorem viv_commit_nsz0_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h1 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hb1 : DenseHdrBounds h1) (hlen1 : ArrLensOk h1 vivCommitArrs vs0)
    (hcw1 : CoreWitnessInv F0 F_cur h1 vs0) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hcfg01 : h0.CfgEq h1) (hdm1 : h1.dense_mode = 0#64)
    (hcv1 : h1.cur_vars = h0.cur_vars) (hal1 : h1.arena_len = h0.arena_len)
    (hfr1 : h1.first_reducible = h0.first_reducible)
    (hpr1 : h1.probing = h0.probing) (hfl1 : h1.fuel = h0.fuel)
    (htl1 : h1.tmp_len = h0.tmp_len) (hmcl1 : h1.min_clr_len = h0.min_clr_len)
    (hext1 : h1.extend_len = h0.extend_len)
    (hdw1 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h1 vs0)
    (hunsat : (cnfOfClauses F_cur).Unsat ∧ F0.Unsat)
    (hQ : ∀ r h' vs' m', VivCommitPostCond F0 F_cur h0 vs0 hp R Q r h' vs' m')
    (hm1 : (Eq (h1.At hp) ⋆ ArrSet h1 vivCommitArrs vs0 ⋆ R) m1) :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var hp, Arg.imm 1024, PUnit.unit) } fun p =>
          Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 20, PUnit.unit)))
          Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var hp, Arg.imm 160, PUnit.unit) } fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
            args := (Arg.var ld, Arg.imm 0, PUnit.unit) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
            (Arg.var hp, Arg.imm 0, PUnit.unit) fun _ => Expr.jump Js.fst PUnit.unit)
          (Expr.jump Js.fst PUnit.unit)) m1 := by
  refine wp_join0 (VcBt0State F0 F_cur hp h1 vs0 R) ?_ ?_
  · intro _ m2 hst
    rcases hst with ⟨h2, vs2, hcfg12, hb2, hlen2, hcw2, hl2, hdm2, hcv2, hal2, hfr2, hpr2, hfl2,
      htl2, hmcl2, hext2, _, hdw2, har2, _, hgu2, hun2, hm2⟩
    rw [Blocks.get_here]
    let h3 := h2.set_inconsistent 1#64
    refine vc_wp_st_hdr (by decide) h2.slice_inconsistent (h2.set_inconsistent_toBytes 1#64) hm2
      fun m' hm' => head_wp_ret rfl ?_
    have hcfg3 : h0.CfgEq h3 := hcfg01.trans hcfg12
    have hb3 : DenseHdrBounds h3 :=
      viv_denseHdrBounds_of_same hb2 rfl rfl rfl rfl rfl rfl rfl rfl
    have hlen3 : ArrLensOk h3 vivCommitArrs vs2 := viv_arrLensOk_set_meta hlen2 rfl
    have hcw3 : CoreWitnessInv F0 F_cur h3 vs2 :=
      Forward.coreWitnessInv_congr hcw2 rfl rfl rfl rfl rfl rfl
        (fun _ => hunsat.1) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hnd3 : ArenaVarsNodup h3.arena_len.toNat vs2.arena := by
      change ArenaVarsNodup h2.arena_len.toNat vs2.arena; rw [har2, hal2, hal1]; exact hnd0
    have hdw3 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h3 vs2 := fun hdw0 =>
      viv_denseWatchLargeOk_of_arenaKeep (hdw2 (hdw1 hdw0)) rfl rfl rfl (fun ho => ho)
        rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩)
    rw [ArrSet.congr_hdr (h := h2) (h' := h3) rfl] at hm'
    exact hQ 20#64 h3 vs2 m' hcfg3 hb3 hlen3 hcw3
      (fun _ => viv_frameDecOk_of_curLevel_zero hl2) hnd3 (hdm2.trans hdm1)
      (hcv2.trans hcv1) (hal2.trans hal1) (hfr2.trans hfr1) (hpr2.trans hpr1)
      (by change h2.fuel.toNat ≤ h0.fuel.toNat; rw [hfl2, hfl1]; exact Nat.le_refl _)
      (by change h2.cur_level.toNat ≤ h0.cur_level.toNat; rw [hl2]; exact Nat.zero_le _)
      (htl2.trans htl1) (hmcl2.trans hmcl1) (hext2.trans hext1) hdw3
      (by change arenaClauseRefs vs2.arena h2.arena_len.toNat = _; rw [har2, hal2, hal1])
      hun2 (by rw [hgu2]) (Or.inr (Or.inr rfl)) (fun _ => hunsat.2) hm'
  · intro Js hJs
    refine viv_commit_backtrack_zero_wp hBt (Or.inl rfl) hb1 hlen1 hcw1 hm1 ?_
    intro h2 vs2 m2 hcfg12 hb2 hlen2 hcw2 hcl2 hdm2 hcv2 hal2 hfr2 hpr2 hfl2 htl2 hmcl2 hext2 hoom2
      hdw2 _ har2 hws2 hgu2 hun2 hm2
    exact hJs m2 ⟨h2, vs2, hcfg12, hb2, hlen2, hcw2, hcl2, hdm2, hcv2, hal2, hfr2, hpr2, hfl2,
      htl2, hmcl2, hext2, hoom2, hdw2, har2, hws2, hgu2, hun2, hm2⟩

private noncomputable abbrev vivCommitDecrElimExpr (hp ar_ptr : Val i64)
    (cref hdr0 old_sz_bv : Val i32) (Js_out : Cont []) : Expr Val Cont [i64] :=
  vivCommitDecrElimSub hp cref ar_ptr hdr0 old_sz_bv (Js_out, ())

private theorem viv_commit_decr_elim_wp {Γ : Env}
    {hp ar_ptr : BitVec 64} {cref hdr0 old_sz_bv : BitVec 32} {Js_out : Cont []}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (har_ptr : h.arena = ar_ptr)
    (hbd_ar : cref.toNat + 3 + old_sz_bv.toNat ≤ vs.arena.length)
    (hbd_sz : cref.toNat + 3 + old_sz_bv.toNat < 2 * dimacsBound)
    (hlits : ∀ k < old_sz_bv.toNat, ∀ hk : cref.toNat + 3 + k < vs.arena.length,
      (vs.arena[cref.toNat + 3 + k]'hk).toNat < 2 * h.max_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hJ : ∀ (ni nr : BitVec 64) (fl' : List (BitVec 32)) m',
      fl'.length = h.max_vars.toNat →
      (Eq (((h.set_num_irred ni).set_num_redundant nr).At hp) ⋆
        ArrSet ((h.set_num_irred ni).set_num_redundant nr) vivCommitArrs
          { vs with flags := fl' } ⋆ R) m' →
      Js_out PUnit.unit m') :
    wp Γ Q X (vivCommitDecrElimExpr hp ar_ptr cref hdr0 old_sz_bv Js_out) m := by
  unfold vivCommitDecrElimExpr vivCommitDecrElimSub
  rw [← har_ptr]
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  refine head_wp_and (va := hdr0) (vb := 0x00400000#32) rfl rfl <|
    head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl ?_ ?_
  · intro _
    refine wp_join0 (fun mr => ∃ nr : BitVec 64,
      (Eq ((h.set_num_redundant nr).At hp) ⋆
        ArrSet (h.set_num_redundant nr) vivCommitArrs vs ⋆ R) mr) ?_ ?_
    · intro _ mr hmr_ex
      rcases hmr_ex with ⟨nr, hmr⟩
      rw [Blocks.get_here]
      have hnr_eq : (h.set_num_irred h.num_irred).set_num_redundant nr =
          h.set_num_redundant nr := by rw [vc_set_ni_self]
      rw [← hnr_eq, ← vc_vs_flags_self vs] at hmr
      exact head_wp_jump rfl rfl (hJ h.num_irred nr vs.flags mr hfl_len hmr)
    · intro Jr hJr
      exact vc_wp_decr_hdr_if (by decide) h.slice_num_redundant
        (h.set_num_redundant_toBytes _) hm
        (fun mr hmr => by
          rw [ArrSet.congr_hdr (h := h) (h' := h.set_num_redundant (h.num_redundant - 1#64)) rfl]
            at hmr
          exact hJr mr ⟨h.num_redundant - 1#64, hmr⟩)
        (hJr m ⟨h.num_redundant, by rw [vc_set_nr_self]; exact hm⟩)
  · intro _
    refine wp_join0 (fun mj => ∃ ni : BitVec 64,
      (Eq ((h.set_num_irred ni).At hp) ⋆
        ArrSet (h.set_num_irred ni) vivCommitArrs vs ⋆ R) mj) ?_ ?_
    · intro _ mj hmj_ex
      rcases hmj_ex with ⟨ni, hmj⟩
      rw [Blocks.get_here]
      let h_ni := h.set_num_irred ni
      refine vc_wp_ld_hdr (by decide) h_ni.slice_flags hmj ?_
      have hmj_c : (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h_ni.flags vs.flags ⋆
          (Eq (h_ni.At hp) ⋆ ArrSet h_ni vivCommitArenaFlagsRem vs ⋆ R)) mj := by
        have h1 := viv_commit_carve_arena_flags hmj
        simp only [sep_assoc] at h1 ⊢
        rw [sep_comm_l (Eq (h_ni.At hp)), sep_comm_l (Eq (h_ni.At hp))] at h1
        exact h1
      refine viv_commit_elim_c_loop_wp hfl_len hb.max_vars_lt hbd_ar hbd_sz hlits hmj_c ?_
      intro fl' m' hfl' hm'
      let vs' := vs.set .flags fl'
      have hrem : ArrSet h_ni vivCommitArenaFlagsRem vs =
          ArrSet h_ni vivCommitArenaFlagsRem vs' := vc_arrSet_congr_set (by decide)
      rw [hrem] at hm'
      have hm_m : (Eq (h_ni.At hp) ⋆ ArrSet h_ni vivCommitArrs vs' ⋆ R) m' := by
        refine viv_commit_merge_arena_flags (h := h_ni) (vs := vs') ?_
        change (Eq (h_ni.At hp) ⋆ array (t := i32) h_ni.arena vs.arena ⋆
          array (t := i32) h_ni.flags fl' ⋆ ArrSet h_ni vivCommitArenaFlagsRem vs' ⋆ R) m'
        simp only [sep_assoc] at hm' ⊢
        rw [sep_comm_l (array (t := i32) h_ni.flags fl'),
          sep_comm_l (array (t := i32) h.arena vs.arena)] at hm'
        exact hm'
      dsimp only [h_ni] at hm_m; rw [← vc_set_ni_nr h ni] at hm_m
      exact hJ ni h.num_redundant fl' m' (hfl'.trans hfl_len) hm_m
    · intro Jni hJni
      exact vc_wp_decr_hdr_if (by decide) h.slice_num_irred
        (h.set_num_irred_toBytes _) hm
        (fun mj hmj => by
          rw [ArrSet.congr_hdr (h := h) (h' := h.set_num_irred (h.num_irred - 1#64)) rfl] at hmj
          exact hJni mj ⟨h.num_irred - 1#64, hmj⟩)
        (hJni m ⟨h.num_irred, by rw [vc_set_ni_self]; exact hm⟩)

private theorem viv_commit_nsz12_tail_wp {Γ : Env}
    (hPropIgn : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    {hp br : BitVec 64} {olen : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {ext0 : List (BitVec 64)}
    {h0 h5 : FullHdr} {vs0 vs5 : ArrVals}
    {R : Mem 64 → Prop} {m5 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm6 : M6Geom hp ext0) (hb5 : DenseHdrBounds h5) (hcap5 : VivCapBounds h5)
    (hlen5 : ArrLensOk h5 vivCommitArrs vs5)
    (hcw5 : CoreWitnessInv F0 F_cur h5 vs5) (hnd5 : ArenaVarsNodup h5.arena_len.toNat vs5.arena)
    (hcfg05 : h0.CfgEq h5) (hl5 : h5.cur_level = 0#64) (hdm5 : h5.dense_mode = 0#64)
    (hcv5 : h5.cur_vars = h0.cur_vars) (hal5 : h5.arena_len = h0.arena_len)
    (hfr5 : h5.first_reducible = h0.first_reducible)
    (hpr5 : h5.probing = h0.probing) (hfl5 : h5.fuel = h0.fuel)
    (htl5 : h5.tmp_len = h0.tmp_len) (hmcl5 : h5.min_clr_len = h0.min_clr_len)
    (hext5 : h5.extend_len = h0.extend_len)
    (hdw0 : DenseWatchLargeOk h0 vs0)
    (hdw5 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h5 vs5)
    (hrefs5 : arenaClauseRefs vs5.arena h5.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hun5 : ∀ a, a ∉ vivCommitArrs → vs5 a = vs0 a)
    (hgu5 : vs5.glue_used[23]? = vs0.glue_used[23]?)
    (hbr20 : olen ≠ 1#32 → br = 20#64 → F0.Unsat)
    (hQ : ∀ r ext' h' vs' m', VivCommitExtPostCond F0 F_cur ext0 h0 vs0 hp R Q r ext' h' vs' m')
    (hm5 : (Eq (h5.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h5 vivCommitArrs vs5 ⋆ R) m5) :
    wp Γ Q X
      (Expr.let_
         { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
           args := (Arg.var olen, Arg.imm 1, PUnit.unit) } fun p =>
       Expr.jnz (Arg.var p.fst)
         (Expr.call (as := [i64, i64]) (bs := [i64]) "kissat_propagate_ignore"
            (Arg.var hp, Arg.imm 4294967295, PUnit.unit) fun p_up =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
              args := (Arg.var p_up.fst, Arg.imm 1, PUnit.unit) } fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var hp, Arg.imm 1024, PUnit.unit) } fun p =>
             Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 20, PUnit.unit)))
            (Expr.let_
               { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                 args := (Arg.var p_up.fst, Arg.imm 2, PUnit.unit) } fun p_2 =>
             Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 2, PUnit.unit))
               (Expr.ret (Arg.imm 1, PUnit.unit))))
         (Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
              args := (Arg.var br, Arg.imm 20, PUnit.unit) } fun p_1 =>
          Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 20, PUnit.unit))
            (Expr.let_
               { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                 args := (Arg.var br, Arg.imm 2, PUnit.unit) } fun p_2 =>
             Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 2, PUnit.unit))
               (Expr.ret (Arg.imm 1, PUnit.unit))))) m5 := by
  have hfl5_le : h5.fuel.toNat ≤ h0.fuel.toNat := by rw [hfl5]; exact Nat.le_refl _
  have hcl5_le : h5.cur_level.toNat ≤ h0.cur_level.toNat := by rw [hl5]; exact Nat.zero_le _
  have hex_id : M6ExtInitOk ext0 → M6ExtInitOk ext0 ∧ Tiers.M6ExtW2bPres ext0 ext0 :=
    fun h => ⟨h, fun _ _ _ => rfl⟩
  refine head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl ?_ ?_
  · intro _
    refine viv_commit_prop_ign_call_wp hPropIgn hm6 hb5 hcap5 hlen5 hcw5 (hdw5 hdw0) hnd5 hdm5
      hm5 ?_
    intro up ext' h6 vs6 m6 hpost hlen6 hun6 hm6'
    have hcfg06 : h0.CfgEq h6 := FullHdr.CfgEq.trans hcfg05 hpost.hdr.cfg
    have hnd6 : ArenaVarsNodup h6.arena_len.toNat vs6.arena := hpost.nodup_pres hnd5
    have hdm6 : h6.dense_mode = 0#64 := hpost.dense_mode.trans hdm5
    have hcv6 : h6.cur_vars = h0.cur_vars := hpost.hdr.cur_vars.trans hcv5
    have hal6 : h6.arena_len = h0.arena_len := hpost.arena_len.trans hal5
    have hfr6 : h6.first_reducible = h0.first_reducible := hpost.first_reducible.trans hfr5
    have hpr6 : h6.probing = h0.probing := hpost.probing.trans hpr5
    have hfl6 : h6.fuel.toNat ≤ h0.fuel.toNat := by rw [← hfl5]; exact hpost.fuel_le
    have hl6 : h6.cur_level = 0#64 := hpost.cur_level.trans hl5
    have hcl6 : h6.cur_level.toNat ≤ h0.cur_level.toNat := by rw [hl6]; exact Nat.zero_le _
    have htl6 : h6.tmp_len = h0.tmp_len := hpost.hdr.tmp_len.trans htl5
    have hmcl6 : h6.min_clr_len = h0.min_clr_len := hpost.hdr.min_clr_len.trans hmcl5
    have hext6 : h6.extend_len = h0.extend_len := hpost.hdr.extend_len.trans hext5
    have hdw6 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h6 vs6 :=
      fun hdw => hpost.watch_ok (hdw5 hdw)
    have hrefs6 : arenaClauseRefs vs6.arena h6.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat := by
      rw [hpost.arena_len]; exact hpost.arena_perm.1.trans hrefs5
    have hun06 : ∀ a, a ∉ vivCommitArrs → vs6 a = vs0 a := viv_unowned_trans hun5 hun6
    refine head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl ?_ fun _ =>
      head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
        (fun _ => head_wp_ret rfl <| hQ 2#64 ext' h6 vs6 m6 hcfg06 hpost.m6 hpost.ext_rel
          hpost.bounds hlen6 hpost.core (fun _ => viv_frameDecOk_of_curLevel_zero hl6) hnd6 hdm6
          hcv6 hal6 hfr6 hpr6 hfl6 hcl6 htl6 hmcl6 hext6 hdw6 hrefs6 hun06
          (hpost.glue_used_23_eq.trans hgu5) (Or.inr (Or.inl rfl))
          (fun h20 => absurd h20 (by decide)) hm6')
        fun _ => head_wp_ret rfl <| hQ 1#64 ext' h6 vs6 m6 hcfg06 hpost.m6 hpost.ext_rel
          hpost.bounds hlen6 hpost.core (fun _ => viv_frameDecOk_of_curLevel_zero hl6) hnd6 hdm6
          hcv6 hal6 hfr6 hpr6 hfl6 hcl6 htl6 hmcl6 hext6 hdw6 hrefs6 hun06
          (hpost.glue_used_23_eq.trans hgu5) (Or.inl rfl)
          (fun h20 => absurd h20 (by decide)) hm6'
    intro hup_b
    have hup1 : up = 1#64 := beq_iff_eq.mp hup_b
    let h7 := h6.set_inconsistent 1#64
    refine vc_wp_st_hdr4 (by decide) h6.slice_inconsistent (h6.set_inconsistent_toBytes 1#64) hm6'
      fun m7 hm7 => head_wp_ret rfl ?_
    have hcfg67 : h6.CfgEq h7 := rfl
    have hb7 : DenseHdrBounds h7 :=
      viv_denseHdrBounds_of_same hpost.bounds rfl rfl rfl rfl rfl rfl rfl rfl
    have hlen7 : ArrLensOk h7 vivCommitArrs vs6 := viv_arrLensOk_set_meta hlen6 hcfg67
    have hunsat_cur : (cnfOfClauses F_cur).Unsat :=
      (viv_unsat_of_conflict_lvl0 hpost.core hl6 (hpost.on_1 hup1).2).1
    have hcw7 : CoreWitnessInv F0 F_cur h7 vs6 :=
      Forward.coreWitnessInv_congr hpost.core rfl rfl rfl rfl rfl rfl
        (fun _ => hunsat_cur) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hdw7 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h7 vs6 := fun hdw =>
      viv_denseWatchLargeOk_of_arenaKeep (hdw6 hdw) rfl rfl rfl (fun ho => ho)
        rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩)
    rw [ArrSet.congr_hdr (h := h6) (h' := h7) rfl] at hm7
    exact hQ 20#64 ext' h7 vs6 m7 (FullHdr.CfgEq.trans hcfg06 hcfg67) hpost.m6 hpost.ext_rel
      hb7 hlen7 hcw7 (fun _ => viv_frameDecOk_of_curLevel_zero hl6) hnd6 hdm6 hcv6 hal6
      hfr6 hpr6 hfl6 hcl6 htl6 hmcl6 hext6 hdw7 hrefs6 hun06 (hpost.glue_used_23_eq.trans hgu5)
      (Or.inr (Or.inr rfl)) (fun _ => hpost.on_1_root hup1 hl5) hm7
  · intro hne1_b
    have hne1 : olen ≠ 1#32 := beq_eq_false_iff_ne.mp hne1_b
    refine head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
      (fun hbr_b => head_wp_ret rfl <| hQ 20#64 ext0 h5 vs5 m5 hcfg05 hm6 hex_id hb5 hlen5 hcw5
        (fun _ => viv_frameDecOk_of_curLevel_zero hl5) hnd5 hdm5 hcv5 hal5 hfr5 hpr5 hfl5_le
        hcl5_le htl5 hmcl5 hext5 hdw5 hrefs5 hun5 hgu5 (Or.inr (Or.inr rfl))
        (fun _ => hbr20 hne1 (beq_iff_eq.mp hbr_b)) hm5)
      fun _ => head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
        (fun _ => head_wp_ret rfl <| hQ 2#64 ext0 h5 vs5 m5 hcfg05 hm6 hex_id hb5 hlen5 hcw5
          (fun _ => viv_frameDecOk_of_curLevel_zero hl5) hnd5 hdm5 hcv5 hal5 hfr5 hpr5 hfl5_le
          hcl5_le htl5 hmcl5 hext5 hdw5 hrefs5 hun5 hgu5 (Or.inr (Or.inl rfl))
          (fun h20 => absurd h20 (by decide)) hm5)
        fun _ => head_wp_ret rfl <| hQ 1#64 ext0 h5 vs5 m5 hcfg05 hm6 hex_id hb5 hlen5 hcw5
          (fun _ => viv_frameDecOk_of_curLevel_zero hl5) hnd5 hdm5 hcv5 hal5 hfr5 hpr5 hfl5_le
          hcl5_le htl5 hmcl5 hext5 hdw5 hrefs5 hun5 hgu5 (Or.inl rfl)
          (fun h20 => absurd h20 (by decide)) hm5

private def VcBrState (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h2 : FullHdr) (vs0 vs2 : ArrVals) (olen : BitVec 32) (R_ext : Mem 64 → Prop)
    (br : BitVec 64) (m3 : Mem 64) : Prop :=
  ∃ (h3 : FullHdr) (vs3 : ArrVals),
    h2.CfgEq h3 ∧ DenseHdrBounds h3 ∧ ArrLensOk h3 vivCommitArrs vs3 ∧
    CoreWitnessInv F0 F_cur h3 vs3 ∧ h3.cur_level = 0#64 ∧ h3.dense_mode = 0#64 ∧
    h3.cur_vars = h2.cur_vars ∧ h3.arena_len = h2.arena_len ∧
    h3.first_reducible = h2.first_reducible ∧ h3.probing = h2.probing ∧ h3.fuel = h2.fuel ∧
    h3.tmp_len = h2.tmp_len ∧ h3.min_clr_len = h2.min_clr_len ∧ h3.extend_len = h2.extend_len ∧
    (DenseWatchLargeOk h2 vs2 → DenseWatchLargeOk h3 vs3) ∧
    vs3.arena = vs0.arena ∧ vs3.glue_used[23]? = vs0.glue_used[23]? ∧
    (∀ a, a ∉ vivCommitArrs → vs3 a = vs2 a) ∧ (olen ≠ 1#32 → br = 20#64 → F0.Unsat) ∧
    (Eq (h3.At hp) ⋆ ArrSet h3 vivCommitArrs vs3 ⋆ R_ext) m3

public noncomputable abbrev vivCommitNsz12Expr (hp ar_ptr ws2_ptr : Val i64)
    (cref olen hdr0 old_sz_bv : Val i32) : Expr Val Cont [i64] :=
  vivCommitNsz12Sub hp cref olen ar_ptr ws2_ptr hdr0 old_sz_bv

public theorem viv_commit_nsz12_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec)
    (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec)
    (hPropIgn : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    {hp ar_ptr ws2_ptr : BitVec 64} {cref olen hdr0 old_sz_bv : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {ext0 : List (BitVec 64)}
    {h0 h1 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm6 : M6Geom hp ext0) (hb1 : DenseHdrBounds h1) (hcap1 : VivCapBounds h1)
    (hlen1 : ArrLensOk h1 vivCommitArrs vs0)
    (hcw1 : CoreWitnessInv F0 F_cur h1 vs0) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hcfg01 : h0.CfgEq h1) (hdm1 : h1.dense_mode = 0#64)
    (hcv1 : h1.cur_vars = h0.cur_vars) (hal1 : h1.arena_len = h0.arena_len)
    (hfr1 : h1.first_reducible = h0.first_reducible)
    (hpr1 : h1.probing = h0.probing) (hfl1 : h1.fuel = h0.fuel)
    (htl1 : h1.tmp_len = h0.tmp_len) (hmcl1 : h1.min_clr_len = h0.min_clr_len)
    (hext1 : h1.extend_len = h0.extend_len) (_hoom1 : h1.oom = 0#64)
    (hdw0 : DenseWatchLargeOk h0 vs0)
    (hdw1 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h1 vs0)
    (hgarb0 : arenaClauseGarb vs0.arena cref.toNat = false)
    (har_ptr : h1.arena = ar_ptr) (hws2_ptr : h1.work_stk2 = ws2_ptr)
    (href0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hcref_lt : cref.toNat < vs0.arena.length) (hhdr0 : hdr0 = vs0.arena[cref.toNat]'hcref_lt)
    (hszo : old_sz_bv.toNat = arenaClauseSize vs0.arena cref.toNat)
    (hbd_ar : cref.toNat + 3 + old_sz_bv.toNat ≤ vs0.arena.length)
    (hbd_sz : cref.toNat + 3 + old_sz_bv.toNat < 2 * dimacsBound)
    (holen_pos : 0 < olen.toNat) (holen_le2 : olen.toNat ≤ 2)
    (hlits_lt : ∀ i < olen.toNat, (vs0.work_stk2[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs0.work_stk2.take olen.toNat).map BitVec.toNat)))
    (hQ : ∀ r ext' h' vs' m', VivCommitExtPostCond F0 F_cur ext0 h0 vs0 hp R Q r ext' h' vs' m')
    (hm1 : (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h1 vivCommitArrs vs0 ⋆ R) m1) :
    wp Γ Q X (vivCommitNsz12Expr hp ar_ptr ws2_ptr cref olen hdr0 old_sz_bv) m1 := by
  unfold vivCommitNsz12Expr vivCommitNsz12Sub
  rw [← har_ptr, ← hws2_ptr]
  let R_ext := array64 (hp - 2304#64) ext0 ⋆ R
  have hm1_e : (Eq (h1.At hp) ⋆ ArrSet h1 vivCommitArrs vs0 ⋆ R_ext) m1 := vc_ext_in hm1
  clear hm1
  refine wp_join0 (VcBt0State F0 F_cur hp h1 vs0 R_ext) ?_ ?_
  · intro _ m2 hst2
    rcases hst2 with ⟨h2, vs2, hcfg12, hb2, hlen2, hcw2, hl2, hdm2, hcv2, hal2, hfr2, hpr2, hfl2,
      htl2, hmcl2, hext2, _, hdw2, har2, hws2, hgu2, hun2, hm2⟩
    rw [Blocks.get_here]
    refine wp_join_state1 (t := i64) (α := BitVec 64) id
      (VcBrState F0 F_cur hp h2 vs0 vs2 olen R_ext) ?_ ?_
    · intro _ br m3 hst3
      rcases hst3 with ⟨h3, vs3, hcfg23, hb3, hlen3, hcw3, hl3, hdm3, hcv3, hal3, hfr3, hpr3, hfl3,
        htl3, hmcl3, hext3, hdw3, har3, hgu3, hun3, hbr20, hm3⟩
      rw [Blocks.get_here]
      have hcfg13 : h1.CfgEq h3 := FullHdr.CfgEq.trans hcfg12 hcfg23
      have har13 : h3.arena = h1.arena := congrArg (·.arena) hcfg13
      rw [← har13]
      have hcref3_lt : cref.toNat < vs3.arena.length := har3.symm ▸ hcref_lt
      let ag' := h3.arena_garbage + 3#64 + BitVec.setWidth 64 old_sz_bv
      let ar_g := vs3.arena.set cref.toNat (arenaHdr vs3.arena cref.toNat ||| 524288#32)
      have hhdr_eq : hdr0 = arenaHdr vs3.arena cref.toNat := by
        rw [hhdr0]; unfold arenaHdr
        rw [har3, List.getElem?_eq_getElem hcref_lt, Option.getD_some]
      refine vc_wp_mark_garb_ag hcref3_lt (viv_commit_carve_arena hm3) fun m4 hm4 => ?_
      rw [hhdr_eq] at hm4
      let h4 := h3.set_arena_garbage ag'
      let vs4 := vs3.set .arena ar_g
      have hm4' : (Eq (h4.At hp) ⋆ ArrSet h4 vivCommitArrs vs4 ⋆ R_ext) m4 := by
        have hrem : ArrSet h3 vivCommitArenaRem vs3 = ArrSet h4 vivCommitArenaRem vs4 := by
          rw [ArrSet.congr_hdr (h := h3) (h' := h4) rfl]; exact vc_arrSet_congr_set (by decide)
        rw [hrem] at hm4; exact viv_commit_merge_arena (h := h4) (vs := vs4) hm4
      have href3 : cref.toNat ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat := by
        rw [har3, hal3, hal2, hal1]; exact href0
      have hnd3 : ArenaVarsNodup h3.arena_len.toNat vs3.arena := by
        rw [har3, hal3, hal2, hal1]; exact hnd0
      have hmg_ar := viv_simplify_nsz1_or_2_arena hb3
        (viv_arrLensOk_subset vivSimplifyArrs_sub_commit hlen3) hcw3.arena hnd3 href3 rfl
        (fun _ _ => rfl)
      have hlen4 : ArrLensOk h4 vivCommitArrs vs4 :=
        viv_arrLensOk_set_meta (vc_arrLensOk_set hlen3
          ((List.length_set (as := vs3.arena) ..).trans (hlen3 .arena (by decide)))) rfl
      have hb4 : DenseHdrBounds h4 :=
        viv_denseHdrBounds_of_same hb3 rfl rfl rfl rfl rfl rfl rfl rfl
      have hbd_ar4 : cref.toNat + 3 + old_sz_bv.toNat ≤ vs4.arena.length := by
        change cref.toNat + 3 + old_sz_bv.toNat ≤ ar_g.length
        rw [List.length_set, har3]; exact hbd_ar
      have hlits4 : ∀ k < old_sz_bv.toNat, ∀ hk : cref.toNat + 3 + k < vs4.arena.length,
          (vs4.arena[cref.toNat + 3 + k]'hk).toNat < 2 * h4.max_vars.toNat := fun k hk_l hk_ar => by
        have hne : cref.toNat ≠ cref.toNat + 3 + k :=
          Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 0 < 3) _)
            (Nat.le_add_right _ _))
        have hk3 : cref.toNat + 3 + k < vs3.arena.length := by
          change cref.toNat + 3 + k < ar_g.length at hk_ar; rwa [List.length_set] at hk_ar
        have hget_eq : vs4.arena[cref.toNat + 3 + k]'hk_ar = vs3.arena[cref.toNat + 3 + k]'hk3 :=
          List.getElem_set_ne hne _
        rw [hget_eq]
        have hwf3 := hcw3.arena.refs_wf cref.toNat href3
        have hbd3 : cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤ vs3.arena.length :=
          Nat.le_trans hwf3.2.2.1 (Nat.le_trans hwf3.2.2.2.1
            ((hlen3 .arena (by decide)).symm ▸ hb3.arena_len_le))
        have hlt_cv : (vs3.arena[cref.toNat + 3 + k]'hk3).toNat < 2 * h3.cur_vars.toNat := by
          refine hcw3.arena.lits_lt cref.toNat href3 (by rw [har3]; exact hgarb0) _
            ((arenaClauseLits_mem_iff hbd3).mpr ⟨k, (har3 ▸ hszo) ▸ hk_l, ?_⟩)
          rw [List.getElem?_eq_getElem hk3]; rfl
        exact Nat.lt_of_lt_of_le hlt_cv (Nat.mul_le_mul_left 2 hb3.cur_vars_le)
      refine wp_join0 (fun m5 =>
        ∃ (ni nr : BitVec 64) (fl' : List (BitVec 32)), fl'.length = h4.max_vars.toNat ∧
          let h5 := (h4.set_num_irred ni).set_num_redundant nr
          let vs5 := vs4.set .flags fl'
          (Eq (h5.At hp) ⋆ ArrSet h5 vivCommitArrs vs5 ⋆ R_ext) m5) ?_ ?_
      · intro _ m5 hst5
        rcases hst5 with ⟨ni, nr, fl', hfl', hm5'⟩
        rw [Blocks.get_here]
        let h5 := (h4.set_num_irred ni).set_num_redundant nr
        let vs5 := vs4.set .flags fl'
        have hsrch_g := viv_simplify_nsz1_or_2_srch hb3
          (viv_arrLensOk_subset vivSimplifyArrs_sub_commit hlen3) hcw3.arena hnd3 hcw3.srch_ok
          href3 rfl (fun _ _ => rfl)
        have hcw5_s := viv_simplify_nsz1_cw_garb (ag' := ag') (ni := ni) (nr := nr) hb3
          (viv_arrLensOk_subset vivSimplifyArrs_sub_commit hlen3) hcw3 hl3 hdm3 hmg_ar hsrch_g
        have hcfg35 : h3.CfgEq h5 := rfl
        have hcfg05 : h0.CfgEq h5 := FullHdr.CfgEq.trans (FullHdr.CfgEq.trans hcfg01 hcfg13) hcfg35
        have hcap5 : VivCapBounds h5 :=
          viv_commit_capBounds_of_cfgEq (FullHdr.CfgEq.trans hcfg13 hcfg35) hcap1
        have hlen5 : ArrLensOk h5 vivCommitArrs vs5 :=
          viv_arrLensOk_set_meta (vc_arrLensOk_set hlen4 hfl') rfl
        have hcw5 : CoreWitnessInv F0 F_cur h5 vs5 :=
          Forward.coreWitnessInv_congr hcw5_s.2.2.1 rfl rfl rfl rfl rfl rfl
            (fun hinc => hcw5_s.2.2.1.inconsistent_sound hinc) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        have hrefs5 : arenaClauseRefs vs5.arena h5.arena_len.toNat =
            arenaClauseRefs vs0.arena h0.arena_len.toNat := by
          change arenaClauseRefs ar_g h3.arena_len.toNat = _; rw [hmg_ar.1, har3, hal3, hal2, hal1]
        have hun5 : ∀ a, a ∉ vivCommitArrs → vs5 a = vs0 a := fun a ha =>
          ((vc_unowned_set (by decide) a ha).trans
            ((vc_unowned_set (by decide) a ha).trans (hun3 a ha))).trans (hun2 a ha)
        have hdw5 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h5 vs5 := fun hdw0' => by
          have hdw3' := hdw3 (hdw2 (hdw1 hdw0'))
          have hgarb_c : arenaClauseGarb ar_g cref.toNat = true := by
            unfold arenaClauseGarb arenaHdr; dsimp only [ar_g]
            rw [List.getElem?_set_self hcref3_lt, Option.getD_some]
            exact bne_iff_ne.mpr (vc_garb_bit19 _)
          refine viv_denseWatchLargeOk_markGarb_gen hdw3' rfl rfl rfl (fun ho => ho)
            hmg_ar.1 (fun _ _ => List.Sublist.refl _) hgarb_c fun r hr hne => ?_
          have hwf_r := hcw3.arena.refs_wf r hr; have hwf_c := hcw3.arena.refs_wf cref.toNat href3
          have hdisj := Forward.arenaRefs_disjoint hr href3 hne
          have h5_r : r + 5 ≤ arenaNextOff vs3.arena h3.arena_len.toNat r :=
            Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (by decide : 2 ≤ 3) hwf_r.2.1) (r + 3))
              hwf_r.2.2.1
          have h5_c : cref.toNat + 5 ≤ arenaNextOff vs3.arena h3.arena_len.toNat cref.toNat :=
            Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (by decide : 2 ≤ 3) hwf_c.2.1)
              (cref.toNat + 3)) hwf_c.2.2.1
          have har_r : ∀ k, r ≤ k → k < r + 5 → ar_g[k]? = vs3.arena[k]? := fun k hk1 hk2 =>
            List.getElem?_set_ne (hdisj.elim
              (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le hk2 (Nat.le_trans h5_r h1)))
              (fun h2 => Nat.ne_of_lt (Nat.lt_of_lt_of_le
                (Nat.lt_add_of_pos_right (by decide : 0 < 5))
                (Nat.le_trans h5_c (Nat.le_trans h2 hk1)))))
          exact ⟨by unfold arenaClauseGarb arenaHdr
                    change ((ar_g[r]?.getD 0#32) &&& 0x00080000#32 != 0#32) = _
                    exact congrArg (fun x => (x.getD 0#32 &&& 0x00080000#32) != 0#32)
                      (har_r r (Nat.le_refl _) (Nat.lt_add_of_pos_right (by decide))),
            by change (ar_g[r + 3]?.getD 0#32).toNat = _
               rw [har_r (r + 3) (Nat.le_add_right r 3) (Nat.add_lt_add_left (by decide) r)],
            by change (ar_g[r + 4]?.getD 0#32).toNat = _
               rw [har_r (r + 4) (Nat.le_add_right r 4) (Nat.add_lt_add_left (by decide) r)]⟩
        exact viv_commit_nsz12_tail_wp hPropIgn hm6 hcw5_s.1 hcap5 hlen5 hcw5 hcw5_s.2.2.2 hcfg05
          hl3 hdm3 (hcv3.trans (hcv2.trans hcv1)) (hal3.trans (hal2.trans hal1))
          (hfr3.trans (hfr2.trans hfr1)) (hpr3.trans (hpr2.trans hpr1))
          (hfl3.trans (hfl2.trans hfl1)) (htl3.trans (htl2.trans htl1))
          (hmcl3.trans (hmcl2.trans hmcl1)) (hext3.trans (hext2.trans hext1)) hdw0 hdw5 hrefs5
          hun5 hgu3 hbr20 hQ (vc_ext_out hm5')
      · intro Js_d hJs_d
        refine viv_commit_decr_elim_wp hb4 hlen4 rfl hbd_ar4 hbd_sz hlits4 hm4' ?_
        intro ni nr fl' m5 hfl' hm5; exact hJs_d m5 ⟨ni, nr, fl', hfl', hm5⟩
    · intro Js_br hJs_br
      have hws2_len : vs2.work_stk2.length = 2 * h2.max_vars.toNat := hlen2 .work_stk2 (by decide)
      have hws2_0lt : 0 < vs2.work_stk2.length := by
        have hlt0 := hlits_lt 0 holen_pos
        rw [← hcv1, ← hcv2] at hlt0
        exact hws2_len.symm ▸ Nat.lt_of_le_of_lt (Nat.zero_le _)
          (Nat.lt_of_lt_of_le hlt0 (Nat.mul_le_mul_left 2 hb2.cur_vars_le))
      have h2ws2 : h2.work_stk2 = h1.work_stk2 := congrArg (·.work_stk2) hcfg12
      rw [← h2ws2]
      have hcarve_w := ArrSet.carve (h := h2) (as := vivCommitArrs) (vs := vs2) [.work_stk2]
        (by decide) vivCommitArrs_nodup (by decide)
      have hm2_w : (Eq (h2.At hp) ⋆ array (t := i32) h2.work_stk2 vs2.work_stk2 ⋆
          ArrSet h2 (vivCommitArrs.filter (· ∉ [.work_stk2])) vs2 ⋆ R_ext) m2 := by
        rw [hcarve_w] at hm2
        simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm2
      refine head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl ?_ ?_
      · intro hc1_b
        have hc1 : olen = 1#32 := beq_iff_eq.mp hc1_b
        have hc1_n : olen.toNat = 1 := by rw [hc1]; rfl
        refine vc_wp_ld32_sext4 (n := 0) (by decide) hws2_0lt hm2_w ?_
        let u0 := vs2.work_stk2[0]'hws2_0lt
        have hu0_lt : u0.toNat < 2 * h2.cur_vars.toNat := by
          have := hlits_lt 0 holen_pos
          rw [← hws2, List.getElem?_eq_getElem hws2_0lt, Option.getD_some] at this
          rw [hcv2, hcv1]; exact this
        have hent1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [u0.toNat]) := by
          rwa [hc1_n, ← hws2, vc_take1_map hws2_0lt] at hent
        refine viv_assign_unit_call_wp hUnit vivCommitArrs_nodup (by decide)
          hb2 hlen2 hcw2 hl2 hu0_lt hent1 hm2 ?_
        intro ok h3 vs3 m3 hcfg23 hb3 hlen3 hcw3 hl3 hdm3 hcv3 hal3 hfr3 hpr3 hfl3
          htl3 hmcl3 hext3 _ hdw3 _ har3 hgu3 hun3 hfalse3 hm3
        refine head_wp_jnz rfl ?_ fun hokf => head_wp_ret rfl ?_
        · intro _
          let h3' := h3.set_iterating 1#64
          refine vc_wp_st_hdr (by decide) h3.slice_iterating (h3.set_iterating_toBytes 1#64) hm3
            fun m3' hm3' => head_wp_jump rfl rfl ?_
          have hcfg3' : h3.CfgEq h3' := rfl
          have hb3' : DenseHdrBounds h3' :=
            viv_denseHdrBounds_of_same hb3 rfl rfl rfl rfl rfl rfl rfl rfl
          have hlen3' := viv_arrLensOk_set_meta hlen3 hcfg3'
          have hcw3' : CoreWitnessInv F0 F_cur h3' vs3 :=
            Forward.coreWitnessInv_congr hcw3 rfl rfl rfl rfl rfl rfl
              (fun hinc => hcw3.inconsistent_sound hinc) rfl rfl rfl rfl rfl rfl rfl rfl rfl
          have hdw3' : DenseWatchLargeOk h2 vs2 → DenseWatchLargeOk h3' vs3 := fun hd =>
            viv_denseWatchLargeOk_of_arenaKeep (hdw3 hd) rfl rfl rfl (fun ho => ho) rfl rfl rfl
              (fun _ _ => ⟨rfl, rfl, rfl⟩)
          rw [ArrSet.congr_hdr (h := h3) (h' := h3') rfl] at hm3'
          exact hJs_br 0#64 m3' ⟨h3', vs3, FullHdr.CfgEq.trans hcfg23 hcfg3', hb3', hlen3', hcw3',
            hl3, hdm3.trans (hdm2.trans hdm1), hcv3, hal3, hfr3, hpr3, hfl3, htl3, hmcl3, hext3,
            hdw3', har3.trans har2, by rw [hgu3, hgu2], hun3, fun hne => False.elim (hne hc1), hm3'⟩
        · have hnd3 : ArenaVarsNodup h3.arena_len.toNat vs3.arena := by
            rw [har3, har2, hal3, hal2, hal1]; exact hnd0
          exact hQ 20#64 ext0 h3 vs3 m3
            (FullHdr.CfgEq.trans (FullHdr.CfgEq.trans hcfg01 hcfg12) hcfg23)
            hm6 (fun h => ⟨h, fun _ _ _ => rfl⟩) hb3 hlen3 hcw3
            (fun _ => viv_frameDecOk_of_curLevel_zero hl3) hnd3
            (hdm3.trans (hdm2.trans hdm1)) (hcv3.trans (hcv2.trans hcv1))
            (hal3.trans (hal2.trans hal1)) (hfr3.trans (hfr2.trans hfr1))
            (hpr3.trans (hpr2.trans hpr1)) (by rw [hfl3, hfl2, hfl1]; exact Nat.le_refl _)
            (by rw [hl3]; exact Nat.zero_le _) (htl3.trans (htl2.trans htl1))
            (hmcl3.trans (hmcl2.trans hmcl1)) (hext3.trans (hext2.trans hext1))
            (fun hd => hdw3 (hdw2 (hdw1 hd))) (by rw [har3, har2, hal3, hal2, hal1])
            (viv_unowned_trans hun2 hun3) (by rw [hgu3, hgu2])
            (Or.inr (Or.inr rfl)) (fun _ => (hfalse3 hokf).1) (vc_ext_out hm3)
      · intro hc1_f
        have hc1 : olen ≠ 1#32 := beq_eq_false_iff_ne.mp hc1_f
        have hc1_n : olen.toNat ≠ 1 := fun h => hc1 (BitVec.eq_of_toNat_eq h)
        have hc2_n : olen.toNat = 2 :=
          Nat.le_antisymm holen_le2 (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne holen_pos hc1_n.symm))
        have hws2_1lt : 1 < vs2.work_stk2.length := by
          have hlt0 := hlits_lt 0 holen_pos; rw [← hcv1, ← hcv2] at hlt0
          have hmv1 : 1 ≤ h2.max_vars.toNat :=
            Nat.pos_of_ne_zero fun h0 => by
              have hcv0 := Nat.le_zero.mp (h0 ▸ hb2.cur_vars_le)
              rw [hcv0] at hlt0; exact Nat.not_lt_zero _ hlt0
          exact hws2_len.symm ▸ Nat.lt_of_lt_of_le (by decide : 1 < 2 * 1)
            (Nat.mul_le_mul_left 2 hmv1)
        refine vc_wp_ld32_sext4 (n := 0) (by decide) hws2_0lt hm2_w <|
          vc_wp_ld32_sext4 (n := 1) (by decide) hws2_1lt hm2_w ?_
        let l0 := vs2.work_stk2[0]'hws2_0lt; let l1 := vs2.work_stk2[1]'hws2_1lt
        have hl0_lt : l0.toNat < 2 * h2.cur_vars.toNat := by
          have := hlits_lt 0 holen_pos
          rw [← hws2, List.getElem?_eq_getElem hws2_0lt, Option.getD_some] at this
          rw [hcv2, hcv1]; exact this
        have hl1_lt : l1.toNat < 2 * h2.cur_vars.toNat := by
          have := hlits_lt 1 (hc2_n.symm ▸ (by decide : 1 < 2))
          rw [← hws2, List.getElem?_eq_getElem hws2_1lt, Option.getD_some] at this
          rw [hcv2, hcv1]; exact this
        have hent2 : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]) := by
          rwa [hc2_n, ← hws2, vc_take2_map hws2_0lt hws2_1lt] at hent
        refine viv_add_bin_call_wp hBin vivCommitArrs_nodup (by decide) hb2 hlen2
          (Clause.coreWitnessInv_toClauseTrailOk hcw2) hl2 (hdm2.trans hdm1)
          hcw2.watches hl0_lt hl1_lt hent2 hm2 ?_
        intro br h3 vs3 m3 hcfg23 hb3 hlen3 hct3 hl3 hdm3 hcv3 hal3 hfr3 hpr3 hfl3
          htl3 hmcl3 hext3 hdw3 _ _ har3 hmw3 hun3 hgu3 _ h20_3 _ hm3
        have hcw3 : CoreWitnessInv F0 F_cur h3 vs3 :=
          Forward.coreWitnessInv_of_clauseTrailOk_lvl0 hct3 hl3
            (by rw [har3, hcv3, hal3]; exact hcw2.arena) (by rw [har3]; exact hmw3)
            (by rw [har3, hal3]; exact hcw2.srch_ok)
        exact head_wp_jump rfl rfl <| hJs_br br m3 ⟨h3, vs3, hcfg23, hb3, hlen3, hcw3, hl3, hdm3,
          hcv3, hal3, hfr3, hpr3, hfl3, htl3, hmcl3, hext3, hdw3, har3.trans har2,
          by rw [hgu3, hgu2], hun3, fun _ h20 => (h20_3 h20).1, hm3⟩
  · intro Js hJs
    refine viv_commit_backtrack_zero_wp hBt (Or.inl rfl) hb1 hlen1 hcw1 hm1_e ?_
    intro h2 vs2 m2 hcfg12 hb2 hlen2 hcw2 hl2 hdm2 hcv2 hal2 hfr2 hpr2 hfl2
      htl2 hmcl2 hext2 hoom2 hdw2 _ har2 hws2 hgu2 hun2 hm2
    exact hJs m2 ⟨h2, vs2, hcfg12, hb2, hlen2, hcw2, hl2, hdm2, hcv2, hal2, hfr2, hpr2, hfl2,
      htl2, hmcl2, hext2, hoom2, hdw2, har2, hws2, hgu2, hun2, hm2⟩

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
