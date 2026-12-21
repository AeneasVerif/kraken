/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Forward
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.C0Ast

/-!
# WP Soundness Proof for `kissat_forward_collect_and_sort`
(`Proofs.Forward.kissat_forward_collect_and_sort`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Src.Forward LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Lib.C0Ast.Tup

/-! ## 1. Pure Separation Views & `FC.Head` Micro-Kit -/

private noncomputable def CsHdr (h : FullHdr) (ag ni nr : BitVec 64) : FullHdr :=
  ((h.set_arena_garbage ag).set_num_irred ni).set_num_redundant nr

private def CsHeap (hp : BitVec 64) (h : FullHdr) (vals : List (BitVec 8))
    (R : Mem 64 → Prop) (ag ni nr : BitVec 64) (fl ar rr scr : List (BitVec 32))
    (m : Mem 64) : Prop :=
  (Eq ((CsHdr h ag ni nr).At hp) ⋆ array (t := i8) h.values vals ⋆
    array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆
    array (t := i32) h.red_refs rr ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m

private theorem csHdr_dec (h : FullHdr) (ag ni nr : BitVec 64) (chdr : BitVec 32) :
    let hc := decClauseCountHdr (CsHdr h ag ni nr) chdr
    hc = CsHdr h ag hc.num_irred hc.num_redundant := by
  dsimp only; unfold decClauseCountHdr
  by_cases h1 : (chdr &&& 0x00080000#32) ≠ 0#32
  · simp only [eq_true h1, ↓reduceIte]; rfl
  · simp only [eq_false h1, ↓reduceIte]
    by_cases h2 : (chdr &&& 0x00400000#32) ≠ 0#32
    · simp only [eq_true h2, ↓reduceIte]
      by_cases h3 : 0#64 < (CsHdr h ag ni nr).num_redundant
      · simp only [eq_true h3, ↓reduceIte]; rfl
      · simp only [eq_false h3, ↓reduceIte]; rfl
    · simp only [eq_false h2, ↓reduceIte]
      by_cases h3 : 0#64 < (CsHdr h ag ni nr).num_irred
      · simp only [eq_true h3, ↓reduceIte]; rfl
      · simp only [eq_false h3, ↓reduceIte]; rfl

private theorem sep_1of3 {A B C : Mem 64 → Prop} : (A ⋆ B ⋆ C) = (A ⋆ (B ⋆ C)) := sep_assoc A B C
private theorem sep_2of3 {A B C : Mem 64 → Prop} : (A ⋆ B ⋆ C) = (B ⋆ (A ⋆ C)) := by
  rw [sep_comm A B, sep_assoc B A C]
private theorem sep_1of4 {A B C D : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D) = (A ⋆ (B ⋆ C ⋆ D)) := by rw [sep_assoc A B C, sep_assoc A (B ⋆ C) D]
private theorem sep_2of4 {A B C D : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D) = (B ⋆ (A ⋆ C ⋆ D)) := by
  rw [sep_comm A B, sep_assoc B A C, sep_assoc B (A ⋆ C) D]
private theorem sep_3of4 {A B C D : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D) = (C ⋆ (A ⋆ B ⋆ D)) := by rw [sep_comm (A ⋆ B) C, sep_assoc C (A ⋆ B) D]
private theorem sep_23of4 {A B C D : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D) = (B ⋆ C ⋆ (A ⋆ D)) := by
  rw [sep_assoc A B C, sep_comm A (B ⋆ C), sep_assoc (B ⋆ C) A D]

private theorem cs_view_dec {H V Fl Ar Rr Sc R : Mem 64 → Prop} :
    (H ⋆ V ⋆ Fl ⋆ Ar ⋆ Rr ⋆ Sc ⋆ R) = (H ⋆ (V ⋆ Fl ⋆ Ar ⋆ Rr ⋆ Sc ⋆ R)) := by
  rw [sep_assoc H V Fl, sep_assoc H (V ⋆ Fl) Ar, sep_assoc H (V ⋆ Fl ⋆ Ar) Rr,
    sep_assoc H (V ⋆ Fl ⋆ Ar ⋆ Rr) Sc, sep_assoc H (V ⋆ Fl ⋆ Ar ⋆ Rr ⋆ Sc) R]

private theorem cs_view_next {H V Fl Ar Rr Sc R : Mem 64 → Prop} :
    (H ⋆ V ⋆ Fl ⋆ Ar ⋆ Rr ⋆ Sc ⋆ R) = (H ⋆ Ar ⋆ (V ⋆ Fl ⋆ Rr ⋆ Sc ⋆ R)) := by
  calc (H ⋆ V ⋆ Fl ⋆ Ar ⋆ Rr ⋆ Sc ⋆ R)
    _ = ((H ⋆ ((V ⋆ Fl) ⋆ Ar)) ⋆ Rr ⋆ Sc ⋆ R) := by rw [sep_assoc H V Fl, sep_assoc H (V ⋆ Fl) Ar]
    _ = ((H ⋆ Ar ⋆ (V ⋆ Fl)) ⋆ Rr ⋆ Sc ⋆ R) := by
      rw [sep_comm (V ⋆ Fl) Ar, ← sep_assoc H Ar (V ⋆ Fl)]
    _ = (H ⋆ Ar ⋆ (V ⋆ Fl ⋆ Rr ⋆ Sc ⋆ R)) := by
      rw [sep_assoc (H ⋆ Ar) (V ⋆ Fl) Rr, sep_assoc (H ⋆ Ar) (V ⋆ Fl ⋆ Rr) Sc,
        sep_assoc (H ⋆ Ar) (V ⋆ Fl ⋆ Rr ⋆ Sc) R]

private theorem cs_view_mark {H V Fl Ar Rr Sc R : Mem 64 → Prop} :
    (H ⋆ V ⋆ Fl ⋆ Ar ⋆ Rr ⋆ Sc ⋆ R) = (H ⋆ Ar ⋆ V ⋆ Fl ⋆ (Rr ⋆ Sc ⋆ R)) := by
  calc (H ⋆ V ⋆ Fl ⋆ Ar ⋆ Rr ⋆ Sc ⋆ R)
    _ = ((H ⋆ ((V ⋆ Fl) ⋆ Ar)) ⋆ Rr ⋆ Sc ⋆ R) := by rw [sep_assoc H V Fl, sep_assoc H (V ⋆ Fl) Ar]
    _ = ((H ⋆ Ar ⋆ V ⋆ Fl) ⋆ Rr ⋆ Sc ⋆ R) := by
      rw [sep_comm (V ⋆ Fl) Ar, ← sep_assoc H Ar (V ⋆ Fl), ← sep_assoc (H ⋆ Ar) V Fl]
    _ = (H ⋆ Ar ⋆ V ⋆ Fl ⋆ (Rr ⋆ Sc ⋆ R)) := by
      rw [sep_assoc (H ⋆ Ar ⋆ V ⋆ Fl) Rr Sc, sep_assoc (H ⋆ Ar ⋆ V ⋆ Fl) (Rr ⋆ Sc) R]

private theorem cs_view_ar {H V Fl Ar Rr Sc R : Mem 64 → Prop} :
    (H ⋆ V ⋆ Fl ⋆ Ar ⋆ Rr ⋆ Sc ⋆ R) = (Ar ⋆ (H ⋆ V ⋆ Fl ⋆ Rr ⋆ Sc ⋆ R)) := by
  rw [sep_comm (H ⋆ V ⋆ Fl) Ar, sep_assoc Ar (H ⋆ V ⋆ Fl) Rr,
    sep_assoc Ar (H ⋆ V ⋆ Fl ⋆ Rr) Sc, sep_assoc Ar (H ⋆ V ⋆ Fl ⋆ Rr ⋆ Sc) R]

private theorem cs_view_rr {H V Fl Ar Rr Sc R : Mem 64 → Prop} :
    (H ⋆ V ⋆ Fl ⋆ Ar ⋆ Rr ⋆ Sc ⋆ R) = (Rr ⋆ (H ⋆ V ⋆ Fl ⋆ Ar ⋆ Sc ⋆ R)) := by
  rw [sep_comm (H ⋆ V ⋆ Fl ⋆ Ar) Rr, sep_assoc Rr (H ⋆ V ⋆ Fl ⋆ Ar) Sc,
    sep_assoc Rr (H ⋆ V ⋆ Fl ⋆ Ar ⋆ Sc) R]

private theorem cs_view_scan {H V Fl Ar Rr Sc R : Mem 64 → Prop} :
    (H ⋆ V ⋆ Fl ⋆ Ar ⋆ Rr ⋆ Sc ⋆ R) = (Ar ⋆ V ⋆ Fl ⋆ (H ⋆ Rr ⋆ Sc ⋆ R)) := by
  calc (H ⋆ V ⋆ Fl ⋆ Ar ⋆ Rr ⋆ Sc ⋆ R)
    _ = (H ⋆ Ar ⋆ V ⋆ Fl ⋆ (Rr ⋆ Sc ⋆ R)) := cs_view_mark
    _ = (Ar ⋆ V ⋆ Fl ⋆ (H ⋆ (Rr ⋆ Sc ⋆ R))) := by
      rw [sep_assoc H Ar V, sep_assoc H (Ar ⋆ V) Fl, sep_comm H (Ar ⋆ V ⋆ Fl),
        sep_assoc (Ar ⋆ V ⋆ Fl) H]
    _ = (Ar ⋆ V ⋆ Fl ⋆ (H ⋆ Rr ⋆ Sc ⋆ R)) := by
      rw [← sep_assoc H (Rr ⋆ Sc) R, ← sep_assoc H Rr Sc]

private theorem cs_view_p2 {H V Fl Ar Rr Sc R : Mem 64 → Prop} :
    (H ⋆ V ⋆ Fl ⋆ Ar ⋆ Rr ⋆ Sc ⋆ R) = (Ar ⋆ Rr ⋆ Sc ⋆ (H ⋆ V ⋆ Fl ⋆ R)) := by
  rw [sep_assoc (H ⋆ V ⋆ Fl) Ar Rr, sep_assoc (H ⋆ V ⋆ Fl) (Ar ⋆ Rr) Sc,
    sep_comm (H ⋆ V ⋆ Fl) (Ar ⋆ Rr ⋆ Sc), sep_assoc (Ar ⋆ Rr ⋆ Sc) (H ⋆ V ⋆ Fl) R]

private theorem cs_view_ret {H V Fl Ar Rr Sc R : Mem 64 → Prop} :
    (H ⋆ (V ⋆ Fl ⋆ Ar ⋆ Rr ⋆ Sc ⋆ R)) = (Ar ⋆ (H ⋆ (V ⋆ Fl ⋆ Rr ⋆ Sc ⋆ R))) := by
  rw [← cs_view_dec, cs_view_next, sep_comm H Ar, sep_assoc Ar H]

private theorem cs_addr4 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  subst hn; exact congrArg (base + ·) (Common.bv64_mul4_eq idx).symm

private theorem cs_addr1 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx = base + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    change idx.toNat = (BitVec.ofNat 64 (1 * n)).toNat
    rw [Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt]

private theorem cs_hdr_ld {h : FullHdr} {hp val : BitVec 64} {off : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : (Eq (h.At hp) ⋆ R) m) :
    loadVal m i64 (hp + BitVec.ofNat 64 off) = some val := by
  obtain ⟨_, hh, h1⟩ := sep_extract_eq2 hm
  have hbl := FullHdr.toBytes_length h
  have hsp := FC.bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes _ := hh; rw [hsp] at hm1
  exact loadVal_frame h1 (loadVal_cell64 hm1)

private theorem cs_hdr_st {h h1 : FullHdr} {hp v0 v : BitVec 64} {off : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h1.toBytes)
    (hm : (Eq (h.At hp) ⋆ R) m) : storeOk m i64 (hp + BitVec.ofNat 64 off) ∧
      (Eq (h1.At hp) ⋆ R) (storeMem m i64 (hp + BitVec.ofNat 64 off) v) := by
  obtain ⟨w, hh, hf⟩ := sep_extract_eq2 hm
  have hbl := FullHdr.toBytes_length h
  have hsp := FC.bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes w := hh; rw [hsp] at hm1
  have hr := store_cell64 v hm1
  have hst : Eq (h1.At hp) (storeMem w i64 (hp + BitVec.ofNat 64 off) v) := by
    show bytes hp h1.toBytes _
    rw [← hu, FC.bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) off 8
      (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2
  exact ⟨storeOk_frame hf hr.1, sep_eq_subst hst (storeMem_frame hf hr.1 v)⟩

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem cs_wp_hdr {hp val : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop} {off : Nat}
    {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (qA64 (Arg.var hp) (Arg.imm (BitVec.ofNat 64 off)) fun p =>
      Expr.load i64 (Arg.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl (cs_hdr_ld hoff hs hm) hk

private theorem cs_wp_ld32 {ptr idx : BitVec 64} {n : Nat} {xs : List (BitVec 32)}
    {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hi : n < xs.length) (hm : (array (t := i32) ptr xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hi)) m) :
    wp Γ Q X (qM64 (Arg.var idx) (Arg.imm 4) fun p =>
      qA64 (Arg.var ptr) (Arg.var p.1) fun a => Expr.load i32 (Arg.var a.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (cs_addr4 ptr idx hn ▸ loadVal_array (by decide) hi hm) hk

private theorem cs_wp_st32_raw {ptr idx : BitVec 64} {n : Nat} {xs : List (BitVec 32)}
    {R : Mem 64 → Prop} {v : Arg Val i32} {vv : BitVec 32} {cont : Expr Val Cont [i64]}
    (hv : v.val = vv) (hn : idx.toNat = n) (hi : n < xs.length)
    (hm : (array (t := i32) ptr xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) ptr (xs.set n vv) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (Expr.store (t := i32) v (Arg.var (ptr + idx * 4#64)) cont) m := by
  subst hv
  have hs := store_array (t := i32) v.val (by decide) hi hm
  have ha := cs_addr4 ptr idx hn
  exact ⟨ha.symm ▸ hs.1, hk _ (ha.symm ▸ hs.2)⟩

private theorem cs_wp_st32 {ptr idx : BitVec 64} {n : Nat} {xs : List (BitVec 32)}
    {R : Mem 64 → Prop} {v : Arg Val i32} {vv : BitVec 32} {cont : Expr Val Cont [i64]}
    (hv : v.val = vv) (hn : idx.toNat = n) (hi : n < xs.length)
    (hm : (array (t := i32) ptr xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) ptr (xs.set n vv) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (qM64 (Arg.var idx) (Arg.imm 4) fun p =>
      qA64 (Arg.var ptr) (Arg.var p.1) fun a => Expr.store (t := i32) v (Arg.var a.1) cont) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| cs_wp_st32_raw hv hn hi hm hk

private theorem cs_wp_ld8 {ptr idx : BitVec 64} {n : Nat} {xs : List (BitVec 8)}
    {R : Mem 64 → Prop} {k : Val i8 → Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hi : n < xs.length) (hm : (array (t := i8) ptr xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hi)) m) :
    wp Γ Q X (qA64 (Arg.var ptr) (Arg.var idx) fun a => Expr.load i8 (Arg.var a.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl (cs_addr1 ptr idx hn ▸ loadVal_array (by decide) hi hm) hk

private theorem cs_wp_ag_bump {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop} (sz : BitVec 32)
    {cont : Expr Val Cont [i64]} (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq ((h.set_arena_garbage
        (h.arena_garbage + 3#64 + sz.setWidth 64)).At hp) ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (qA64 (Arg.var hp) (Arg.imm 472) fun p4 =>
      Expr.load i64 (Arg.var p4.1) fun ag0 =>
      qA64 (Arg.var ag0) (Arg.imm 3) fun p5 =>
      qZ32 (Arg.var sz) fun p6 =>
      qA64 (Arg.var p5.1) (Arg.var p6.1) fun p7 =>
      qA64 (Arg.var hp) (Arg.imm 472) fun p8 =>
      Expr.store (t := i64) (Arg.var p7.1) (Arg.var p8.1) cont) m := by
  refine cs_wp_hdr (by decide) h.slice_arena_garbage hm <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
  have hs := cs_hdr_st (by decide) h.slice_arena_garbage
    (h.set_arena_garbage_toBytes (h.arena_garbage + 3#64 + sz.setWidth 64)) hm
  exact ⟨hs.1, hk _ hs.2⟩

private theorem cs_wp_ult64 {a b : Arg Val i64} {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (qC64 .ult a b fun p => Expr.jnz (Arg.var p.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))

private theorem cs_wp_ule64 {a b : Arg Val i64} {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (qC64 .ule a b fun p => Expr.jnz (Arg.var p.1) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.lt_of_not_le (of_decide_eq_false h)))

private theorem cs_wp_ugt64 {a b : Arg Val i64} {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (qC64 .ugt a b fun p => Expr.jnz (Arg.var p.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))

private theorem cs_wp_uge64 {a b : Arg Val i64} {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (qC64 .uge a b fun p => Expr.jnz (Arg.var p.1) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.lt_of_not_le (of_decide_eq_false h)))

private theorem cs_wp_ult32 {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (qC32 .ult a b fun p => Expr.jnz (Arg.var p.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))

private theorem cs_wp_ule32 {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (qC32 .ule a b fun p => Expr.jnz (Arg.var p.1) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.lt_of_not_le (of_decide_eq_false h)))

private theorem cs_wp_uge32 {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (qC32 .uge a b fun p => Expr.jnz (Arg.var p.1) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.lt_of_not_le (of_decide_eq_false h)))

private theorem cs_wp_eq32 {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (qC32 .eq a b fun p => Expr.jnz (Arg.var p.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))

private theorem cs_wp_ne32 {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (qC32 .ne a b fun p => Expr.jnz (Arg.var p.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun h => hT (bne_iff_ne.mp h)) (fun h => hF (bne_eq_false_iff_eq.mp h))
end HeadKit

/-! ## 2. Pure Arithmetic, Arena & Bucket-Sort Step Lemmas -/

private theorem bv64_add1_lt32 {i : BitVec 64} (h : i.toNat < 2 ^ 32) :
    (i + 1#64).toNat = i.toNat + 1 :=
  Common.bv64_add1_toNat (Nat.lt_trans (Nat.add_lt_add_right h 1) (by decide))

private theorem bv32_add1_lt {k sz : BitVec 32} (h : k.toNat < sz.toNat) :
    (k + 1#32).toNat = k.toNat + 1 :=
  Common.bv32_add1_toNat (Nat.lt_of_le_of_lt h sz.isLt)

private theorem half_add_lt {len i : Nat} (h : i < len / 2) : len / 2 + i < len := by
  have h2 : len / 2 + len / 2 ≤ len := by rw [← Nat.two_mul]; exact Nat.mul_div_le len 2
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h _) h2

private theorem bv64_add_no_ovf {a b : BitVec 64} (ha : a.toNat < 2 ^ 32)
    (hb : b.toNat < 2 ^ 32) : (a + b).toNat = a.toNat + b.toNat :=
  Common.bv64_add_toNat (Nat.lt_trans (Nat.add_lt_add ha hb) (by decide))

private theorem cs_half_toNat (rc : BitVec 64) : (rc >>> (1 : Nat)).toNat = rc.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem cs_lit_lt {F_cur : List (List Nat)} {cv al : Nat} {ar : List (BitVec 32)}
    {p : BitVec 64} {k sz : BitVec 32}
    (ha : ArenaClausesInv F_cur cv al ar) (hal : al ≤ ar.length)
    (hp : p.toNat ∈ arenaClauseRefs ar al) (hng : arenaClauseGarb ar p.toNat = false)
    (hsz : arenaClauseSize ar p.toNat = sz.toNat) (hk : k.toNat < sz.toNat)
    (hidx : p.toNat + 3 + k.toNat < ar.length) :
    (ar[p.toNat + 3 + k.toNat]'hidx).toNat < 2 * cv := by
  have hwf := ha.refs_wf p.toNat hp
  have hbd : p.toNat + 3 + arenaClauseSize ar p.toNat ≤ ar.length :=
    Nat.le_trans hwf.2.2.1 (Nat.le_trans hwf.2.2.2.1 hal)
  have hmem : (ar[p.toNat + 3 + k.toNat]'hidx).toNat ∈ arenaClauseLits ar p.toNat := by
    rw [arenaClauseLits_mem_iff hbd]
    exact ⟨k.toNat, hsz.symm ▸ hk, by rw [List.getElem?_eq_getElem hidx, Option.getD_some]⟩
  exact ha.lits_lt p.toNat hp hng _ hmem

private theorem cs_clear_sub_pres {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {p : Nat} {hdr : BitVec 32}
    (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar) (hnd : ArenaVarsNodup al ar)
    (hsrch : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar al) ar)
    (hp : p ∈ arenaClauseRefs ar al) (hp_lt : p < ar.length) (hhdr : hdr = arenaHdr ar p) :
    let v' := hdr &&& ~~~0x01000000#32
    let ar' := ar.set p v'
    ArenaClausesInv F_cur cv al ar' ∧ ArenaVarsNodup al ar' ∧
    arenaClauseRefs ar' al = arenaClauseRefs ar al ∧
    Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' al) ar' ∧
    arenaClauseGarb ar' p = arenaClauseGarb ar p ∧
    arenaClauseSize ar' p = arenaClauseSize ar p ∧
    v' = arenaHdr ar' p := by
  intro v' ar'
  have hcb := fwd_bit24_clear_pres hdr
  have hgb : (v' &&& 0x00080000#32) = (arenaHdr ar p &&& 0x00080000#32) := hhdr ▸ hcb.1
  have hsh : (v' &&& 0x00800000#32) = (arenaHdr ar p &&& 0x00800000#32) := hhdr ▸ hcb.2
  have hu := arenaClausesInv_update_hdr_pres hal ha hp hgb hsh
  have hnd' := arenaVarsNodup_update_hdr_pres hal ha hnd hp hgb hsh
  have hgb_eq : ((ar'[p]?.getD 0#32 &&& 0x00080000#32) != 0#32) =
      ((ar[p]?.getD 0#32 &&& 0x00080000#32) != 0#32) := by
    dsimp only [ar']; rw [List.getElem?_set_self hp_lt, Option.getD_some, hgb]; unfold arenaHdr; rfl
  have hsrch' := arenaLargeSrchOk_set_hdr_pres ha hp hsrch hu.2.1
    (fun _ hne => List.getElem?_set_ne hne.symm) hgb_eq
  have hper := hu.2.2 p hp
  have hh' : v' = arenaHdr ar' p := by
    unfold arenaHdr; dsimp only [ar']; rw [List.getElem?_set_self hp_lt, Option.getD_some]
  exact ⟨hu.1, hnd', hu.2.1, hsrch', hper.1, hper.2.1, hh'⟩

private theorem cs_mark_garb_pres {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {p : Nat} {hdr : BitVec 32}
    (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar) (hnd : ArenaVarsNodup al ar)
    (hsrch : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar al) ar)
    (hp : p ∈ arenaClauseRefs ar al) (hhdr : hdr = arenaHdr ar p) :
    let ar' := ar.set p (hdr ||| 0x00080000#32)
    ArenaClausesInv F_cur cv al ar' ∧ ArenaVarsNodup al ar' ∧
    arenaClauseRefs ar' al = arenaClauseRefs ar al ∧
    Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' al) ar' := by
  subst hhdr; have hm := arenaClausesInv_markGarb hal ha hp
  exact ⟨hm.2.1, hm.2.2.1 hnd, hm.1, arenaLargeSrchOk_markGarb hal ha hp hsrch⟩

private theorem cs_push_rr_refs {refs : List Nat} {rr : List (BitVec 32)} {ncand p : BitVec 64}
    (hrr : ∀ i < ncand.toNat, (rr[i]?.getD 0#32).toNat ∈ refs)
    (hnc_lt : ncand.toNat < rr.length) (hnc1 : (ncand + 1#64).toNat = ncand.toNat + 1)
    (hp32 : (p.setWidth 32).toNat = p.toNat) (hp_mem : p.toNat ∈ refs) :
    ∀ i < (ncand + 1#64).toNat,
      ((rr.set ncand.toNat (p.setWidth 32))[i]?.getD 0#32).toNat ∈ refs := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (hnc1 ▸ hi)) with h | h
  · rw [List.getElem?_set_ne (Nat.ne_of_gt h)]; exact hrr i h
  · subst h; rw [List.getElem?_set_self hnc_lt, Option.getD_some, hp32]; exact hp_mem

private theorem cs_hist_step_refs {refs : List Nat} {rr0 rr : List (BitVec 32)}
    {half ncand i : Nat} (hi_lt : i < ncand) (hnc_le : ncand ≤ half)
    (hi_rr : i < rr.length) (hhi_rr : half + i < rr.length)
    (hrr0 : ∀ k < ncand, (rr0[k]?.getD 0#32).toNat ∈ refs)
    (hlo : ∀ k < ncand, rr[k]? = rr0[k]?)
    (hhi : ∀ k < i, (rr[half + k]?.getD 0#32).toNat ∈ refs) :
    let cr := rr[i]'hi_rr; let rr' := rr.set (half + i) cr
    cr.toNat ∈ refs ∧ (∀ k < ncand, rr'[k]? = rr0[k]?) ∧
    (∀ k < i + 1, (rr'[half + k]?.getD 0#32).toNat ∈ refs) := by
  intro cr rr'
  have hcr : cr.toNat ∈ refs := by
    have h0 := hrr0 i hi_lt
    rwa [← hlo i hi_lt, List.getElem?_eq_getElem hi_rr, Option.getD_some] at h0
  refine ⟨hcr, fun k hk => by
    dsimp only [rr']
    have hne : half + i ≠ k :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le hk (Nat.le_trans hnc_le (Nat.le_add_right _ _)))
    rw [List.getElem?_set_ne hne]; exact hlo k hk, fun k hk => by
    dsimp only [rr']
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with h | h
    · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left h half))]; exact hhi k h
    · subst h; rw [List.getElem?_set_self hhi_rr, Option.getD_some]; exact hcr⟩

private theorem cs_scatter_step_refs {refs : List Nat} {rr0 rr : List (BitVec 32)}
    {half ncand pos : Nat} {cr : BitVec 32}
    (hnc_le : ncand ≤ half) (hhi_rr : half + pos < rr.length)
    (hcr : cr.toNat ∈ refs) (hlo : ∀ k < ncand, rr[k]? = rr0[k]?)
    (hhi : ∀ k < ncand, (rr[half + k]?.getD 0#32).toNat ∈ refs) :
    let rr' := rr.set (half + pos) cr
    (∀ k < ncand, rr'[k]? = rr0[k]?) ∧
    (∀ k < ncand, (rr'[half + k]?.getD 0#32).toNat ∈ refs) := by
  intro rr'
  refine ⟨fun k hk => by
    dsimp only [rr']
    have hne : half + pos ≠ k :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le hk (Nat.le_trans hnc_le (Nat.le_add_right _ _)))
    rw [List.getElem?_set_ne hne]; exact hlo k hk, fun k hk => by
    dsimp only [rr']
    by_cases hke : k = pos
    · subst hke; rw [List.getElem?_set_self hhi_rr, Option.getD_some]; exact hcr
    · rw [List.getElem?_set_ne fun he => hke (Nat.add_left_cancel he).symm]; exact hhi k hk⟩

private theorem cs_copy_step_eq {rr4 rr5 : List (BitVec 32)}
    {half ncand i : Nat} (hi_lt : i < ncand) (hnc_le : ncand ≤ half)
    (hi_rr : i < rr5.length) (hhi_rr : half + i < rr5.length)
    (hlo : ∀ k < i, rr5[k]? = rr4[half + k]?)
    (hhi : ∀ k < ncand, rr5[half + k]? = rr4[half + k]?) :
    let rr' := rr5.set i (rr5[half + i]'hhi_rr)
    (∀ k < i + 1, rr'[k]? = rr4[half + k]?) ∧
    (∀ k < ncand, rr'[half + k]? = rr4[half + k]?) := by
  intro rr'
  refine ⟨fun k hk => by
    dsimp only [rr']
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with h | h
    · rw [List.getElem?_set_ne (Nat.ne_of_gt h)]; exact hlo k h
    · subst h
      rw [List.getElem?_set_self hi_rr, ← List.getElem?_eq_getElem hhi_rr]; exact hhi k hi_lt,
    fun k hk => by
      dsimp only [rr']
      have hne : i ≠ half + k :=
        Nat.ne_of_lt (Nat.lt_of_lt_of_le hi_lt (Nat.le_trans hnc_le (Nat.le_add_right _ _)))
      rw [List.getElem?_set_ne hne]; exact hhi k hk⟩

private def CsP1Inv (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr)
    (vals : List (BitVec 8)) (refs0 : List Nat) (R : Mem 64 → Prop)
    (ncand ag ni nr : BitVec 64) (fl ar rr scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  fl.length = h.max_vars.toNat ∧ ar.length = h.arena_cap.toNat ∧
  rr.length = h.red_cap.toNat ∧ scr.length = h.scratch_cap.toNat ∧
  ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
  ArenaVarsNodup h.arena_len.toNat ar ∧
  arenaClauseRefs ar h.arena_len.toNat = refs0 ∧
  Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
  ncand.toNat ≤ h.red_cap.toNat / 2 ∧
  (∀ i < ncand.toNat, (rr[i]?.getD 0#32).toNat ∈ refs0) ∧
  CsHeap hp h vals R ag ni nr fl ar rr scr m

/-! ## 3. Decomposed Function ASTs (`cs_body_rfl`) -/

private noncomputable def csP2Loop1Ast (scrPtr : BitVec 64)
    (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js1 => Blocks.cons (fun p =>
    qC64 .ule (Arg.var p.1) (Arg.imm 1000) fun p1 => Expr.jnz (Arg.var p1.1)
      (qM64 (Arg.var p.1) (Arg.imm 4) fun p2 =>
      qA64 (Arg.var scrPtr) (Arg.var p2.1) fun p3 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p3.1)
        (qA64 (Arg.var p.1) (Arg.imm 1) fun p => Expr.jump Js1.1 (Arg.var p.1, ())))
      cont) Blocks.nil)
    fun Js1 => Expr.jump Js1.1 (Arg.imm 0, ())

private noncomputable def csP2HistBucketAst (scrPtr : BitVec 64) (ld2 : BitVec 32)
    (Jj : Cont []) : Expr Val Cont [i64] :=
  qC32 .ule (Arg.var ld2) (Arg.imm 1000) fun p => Expr.jnz (Arg.var p.1)
    (qZ32 (Arg.var ld2) fun p => qM64 (Arg.var p.1) (Arg.imm 4) fun p =>
    qA64 (Arg.var scrPtr) (Arg.var p.1) fun p =>
    qZ32 (Arg.var ld2) fun p12 => qM64 (Arg.var p12.1) (Arg.imm 4) fun p13 =>
    qA64 (Arg.var scrPtr) (Arg.var p13.1) fun p14 =>
    Expr.load i32 (Arg.var p14.1) fun ld3 => qA32 (Arg.var ld3) (Arg.imm 1) fun p15 =>
    Expr.store (Arg.var p15.1) (Arg.var p.1) (Expr.jump Jj ()))
    (Expr.jump Jj ())

private noncomputable def csP2Loop2Ast (arPtr rrPtr scrPtr half ncand : BitVec 64)
    (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js2 => Blocks.cons (fun p =>
    qC64 .ult (Arg.var p.1) (Arg.var ncand) fun p2 => Expr.jnz (Arg.var p2.1)
      (qM64 (Arg.var p.1) (Arg.imm 4) fun p3 =>
      qA64 (Arg.var rrPtr) (Arg.var p3.1) fun p4 => Expr.load i32 (Arg.var p4.1) fun ld1 =>
      qA64 (Arg.var half) (Arg.var p.1) fun p5 => qM64 (Arg.var p5.1) (Arg.imm 4) fun p6 =>
      qA64 (Arg.var rrPtr) (Arg.var p6.1) fun p7 => Expr.store (Arg.var ld1) (Arg.var p7.1)
        (qZ32 (Arg.var ld1) fun p8 => qA64 (Arg.var p8.1) (Arg.imm 2) fun p9 =>
        qM64 (Arg.var p9.1) (Arg.imm 4) fun p10 =>
        qA64 (Arg.var arPtr) (Arg.var p10.1) fun p11 =>
        Expr.load i32 (Arg.var p11.1) fun ld2 =>
        Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
          qA64 (Arg.var p.1) (Arg.imm 1) fun p => Expr.jump Js2.1 (Arg.var p.1, ()))
          Blocks.nil) fun Jj =>
        csP2HistBucketAst scrPtr ld2 Jj.1))
      cont) Blocks.nil)
    fun Js2 => Expr.jump Js2.1 (Arg.imm 0, ())

private noncomputable def csP2Loop3Ast (scrPtr : BitVec 64)
    (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i32]]) (fun Js3 => Blocks.cons (fun p =>
    qC64 .ule (Arg.var p.1) (Arg.imm 1000) fun p3 => Expr.jnz (Arg.var p3.1)
      (qM64 (Arg.var p.1) (Arg.imm 4) fun p4 =>
      qA64 (Arg.var scrPtr) (Arg.var p4.1) fun p5 =>
      Expr.load i32 (Arg.var p5.1) fun ld1 =>
      qM64 (Arg.var p.1) (Arg.imm 4) fun p6 =>
      qA64 (Arg.var scrPtr) (Arg.var p6.1) fun p7 =>
      Expr.store (Arg.var p.2.1) (Arg.var p7.1)
        (qA32 (Arg.var p.2.1) (Arg.var ld1) fun p8 =>
        qA64 (Arg.var p.1) (Arg.imm 1) fun p =>
        Expr.jump Js3.1 (Arg.var p.1, Arg.var p8.1, ())))
      cont) Blocks.nil)
    fun Js3 => Expr.jump Js3.1 (Arg.imm 0, Arg.imm 0, ())

private noncomputable def csP2ScatBucketAst (rrPtr scrPtr half ncand : BitVec 64)
    (ld1 ld2 : BitVec 32) (Jj : Cont []) : Expr Val Cont [i64] :=
  qC32 .ule (Arg.var ld2) (Arg.imm 1000) fun p => Expr.jnz (Arg.var p.1)
    (qZ32 (Arg.var ld2) fun p => qM64 (Arg.var p.1) (Arg.imm 4) fun p =>
    qA64 (Arg.var scrPtr) (Arg.var p.1) fun p =>
    Expr.load i32 (Arg.var p.1) fun ld3 => qZ32 (Arg.var ld3) fun p =>
    Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => Expr.jump Jj ()) Blocks.nil) fun Jk =>
    qC64 .ult (Arg.var p.1) (Arg.var ncand) fun p11 => Expr.jnz (Arg.var p11.1)
      (qA64 (Arg.var half) (Arg.var p.1) fun p12 =>
      qM64 (Arg.var p12.1) (Arg.imm 4) fun p13 =>
      qA64 (Arg.var rrPtr) (Arg.var p13.1) fun p14 =>
      Expr.store (t := i32) (Arg.var ld1) (Arg.var p14.1)
        (qZ32 (Arg.var ld2) fun p15 =>
        qM64 (Arg.var p15.1) (Arg.imm 4) fun p16 =>
        qA64 (Arg.var scrPtr) (Arg.var p16.1) fun p17 =>
        qA64 (Arg.var p.1) (Arg.imm 1) fun p =>
        qT32 (Arg.var p.1) fun p =>
        Expr.store (Arg.var p.1) (Arg.var p17.1) (Expr.jump Jk.1 ())))
      (Expr.jump Jk.1 ()))
    (Expr.jump Jj ())

private noncomputable def csP2Loop4Ast (arPtr rrPtr scrPtr half ncand : BitVec 64)
    (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js4 => Blocks.cons (fun p =>
    qC64 .ult (Arg.var p.1) (Arg.var ncand) fun p4 => Expr.jnz (Arg.var p4.1)
      (qM64 (Arg.var p.1) (Arg.imm 4) fun p5 =>
      qA64 (Arg.var rrPtr) (Arg.var p5.1) fun p6 =>
      Expr.load i32 (Arg.var p6.1) fun ld1 =>
      qZ32 (Arg.var ld1) fun p7 => qA64 (Arg.var p7.1) (Arg.imm 2) fun p8 =>
      qM64 (Arg.var p8.1) (Arg.imm 4) fun p9 =>
      qA64 (Arg.var arPtr) (Arg.var p9.1) fun p10 =>
      Expr.load i32 (Arg.var p10.1) fun ld2 =>
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        qA64 (Arg.var p.1) (Arg.imm 1) fun p => Expr.jump Js4.1 (Arg.var p.1, ()))
        Blocks.nil) fun Jj =>
      csP2ScatBucketAst rrPtr scrPtr half ncand ld1 ld2 Jj.1)
      cont) Blocks.nil)
    fun Js4 => Expr.jump Js4.1 (Arg.imm 0, ())

private noncomputable def csP2Loop5Ast (rrPtr half ncand : BitVec 64)
    (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js5 => Blocks.cons (fun p =>
    qC64 .ult (Arg.var p.1) (Arg.var ncand) fun p5 => Expr.jnz (Arg.var p5.1)
      (qM64 (Arg.var p.1) (Arg.imm 4) fun p6 =>
      qA64 (Arg.var rrPtr) (Arg.var p6.1) fun p7 =>
      qA64 (Arg.var half) (Arg.var p.1) fun p8 =>
      qM64 (Arg.var p8.1) (Arg.imm 4) fun p9 =>
      qA64 (Arg.var rrPtr) (Arg.var p9.1) fun p10 =>
      Expr.load i32 (Arg.var p10.1) fun ld =>
      Expr.store (Arg.var ld) (Arg.var p7.1)
        (qA64 (Arg.var p.1) (Arg.imm 1) fun p =>
        Expr.jump Js5.1 (Arg.var p.1, ())))
      cont) Blocks.nil)
    fun Js5 => Expr.jump Js5.1 (Arg.imm 0, ())

private noncomputable def csPhase2Ast (hp arPtr rrPtr half ncand : BitVec 64) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.var ncand, ())) Blocks.nil) fun Js =>
  qC64 .ugt (Arg.var ncand) (Arg.imm 1) fun p => Expr.jnz (Arg.var p.1)
    (qA64 (Arg.var hp) (Arg.imm 928) fun p => Expr.load i64 (Arg.var p.1) fun ld =>
    qC64 .uge (Arg.var ld) (Arg.imm 1008) fun p => Expr.jnz (Arg.var p.1)
      (qA64 (Arg.var hp) (Arg.imm 920) fun p => Expr.load i64 (Arg.var p.1) fun scrPtr =>
      csP2Loop1Ast scrPtr
        (csP2Loop2Ast arPtr rrPtr scrPtr half ncand
          (csP2Loop3Ast scrPtr
            (csP2Loop4Ast arPtr rrPtr scrPtr half ncand
              (csP2Loop5Ast rrPtr half ncand (Expr.jump Js.1 ()))))))
      (Expr.jump Js.1 ()))
    (Expr.jump Js.1 ())

private noncomputable def csCandClearSubAst (arPtr p : BitVec 64) (hdr_p : BitVec 32)
    (Jc : Tup Cont [[i32]]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var hdr_p, Arg.imm 16777216, ())) fun p1 =>
  qC32 .ne (Arg.var p1.1) (Arg.imm 0) fun p2 =>
  Expr.jnz (Arg.var p2.1)
    (Expr.let_ (Op.mk (OpCode.not i32) (Arg.imm 16777216, ())) fun p3 =>
    Expr.let_ (Op.mk (OpCode.and i32) (Arg.var hdr_p, Arg.var p3.1, ())) fun p4 =>
    qM64 (Arg.var p) (Arg.imm 4) fun p5 =>
    qA64 (Arg.var arPtr) (Arg.var p5.1) fun p6 =>
    Expr.store (t := i32) (Arg.var p4.1) (Arg.var p6.1)
      (Expr.jump Jc.1 (Arg.var p4.1, ())))
    (Expr.jump Jc.1 (Arg.var hdr_p, ()))

private noncomputable def csCandScanAst (arPtr valsPtr flPtr p : BitVec 64)
    (sz_p : BitVec 32) (Jbrk : Tup Cont [[.bool, i32, i32]]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32, i32]]) (fun Lk => Blocks.cons (fun st =>
    qC32 .ult (Arg.var st.2.1) (Arg.var sz_p) fun p1 =>
    Expr.jnz (Arg.var p1.1)
      (qA64 (Arg.var p) (Arg.imm 3) fun p2 =>
      qZ32 (Arg.var st.2.1) fun p3 =>
      qA64 (Arg.var p2.1) (Arg.var p3.1) fun p4 =>
      qM64 (Arg.var p4.1) (Arg.imm 4) fun p5 =>
      qA64 (Arg.var arPtr) (Arg.var p5.1) fun p6 =>
      Expr.load i32 (Arg.var p6.1) fun lit =>
      Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun sc =>
        qZ32 (Arg.var lit) fun q1 =>
        qA64 (Arg.var valsPtr) (Arg.var q1.1) fun q2 =>
        Expr.load i8 (Arg.var q2.1) fun v8 =>
        Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) fun q3 =>
        Expr.let_ (Op.mk (.sext 8 32) (Arg.var v8, ())) fun q4 =>
        Expr.let_ (Op.mk (.sext 8 32) (Arg.var q3.1, ())) fun q5 =>
        qC32 .sgt (Arg.var q4.1) (Arg.var q5.1) fun q6 =>
        Expr.jnz (Arg.var q6.1)
          (Expr.jump Jbrk.1 (Arg.imm true, Arg.var sc.1, Arg.var st.2.1, ()))
          (qA32 (Arg.var st.2.1) (Arg.imm 1) fun q7 =>
          Expr.jump Lk.1 (Arg.var sc.1, Arg.var q7.1, ()))) Blocks.nil) fun Js =>
      Expr.let_ (Op.mk (.lshr i32) (Arg.var lit, Arg.imm 1, ())) fun r1 =>
      qZ32 (Arg.var r1.1) fun r2 =>
      qM64 (Arg.var r2.1) (Arg.imm 4) fun r3 =>
      qA64 (Arg.var flPtr) (Arg.var r3.1) fun r4 =>
      Expr.load i32 (Arg.var r4.1) fun fv =>
      Expr.let_ (Op.mk (OpCode.and i32) (Arg.var fv, Arg.imm 8, ())) fun r5 =>
      qC32 .ne (Arg.var r5.1) (Arg.imm 0) fun r6 =>
      Expr.jnz (Arg.var r6.1)
        (qA32 (Arg.var st.1) (Arg.imm 1) fun r7 => Expr.jump Js.1 (Arg.var r7.1, ()))
        (Expr.jump Js.1 (Arg.var st.1, ())))
      (Expr.jump Jbrk.1 (Arg.imm false, Arg.var st.1, Arg.var st.2.1, ()))) Blocks.nil)
    fun Lk => Expr.jump Lk.1 (Arg.imm 0, Arg.imm 0, ())

private noncomputable def csCandRetireAst (hp arPtr ncand p : BitVec 64)
    (sz_p hdr_c : BitVec 32) (J40 : Tup Cont [[i64]]) (p32 : BitVec 32) :
    Expr Val Cont [i64] :=
  Expr.call (as := [i64, i32]) (bs := []) "kissat_forward_mark_removed_clause"
    (Arg.var hp, Arg.var p32, ()) fun _ =>
  Expr.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
    (Arg.var hp, Arg.var hdr_c, ()) fun _ =>
  qM64 (Arg.var p) (Arg.imm 4) fun p1 =>
  qA64 (Arg.var arPtr) (Arg.var p1.1) fun p2 =>
  Expr.let_ (Op.mk (OpCode.or i32) (Arg.var hdr_c, Arg.imm 524288, ())) fun p3 =>
  Expr.store (t := i32) (Arg.var p3.1) (Arg.var p2.1)
    (qA64 (Arg.var hp) (Arg.imm 472) fun p4 =>
    Expr.load i64 (Arg.var p4.1) fun ag0 =>
    qA64 (Arg.var ag0) (Arg.imm 3) fun p5 =>
    qZ32 (Arg.var sz_p) fun p6 =>
    qA64 (Arg.var p5.1) (Arg.var p6.1) fun p7 =>
    qA64 (Arg.var hp) (Arg.imm 472) fun p8 =>
    Expr.store (t := i64) (Arg.var p7.1) (Arg.var p8.1)
      (Expr.jump J40.1 (Arg.var ncand, ())))

private noncomputable def csCandPushRrAst (rrPtr half ncand p : BitVec 64)
    (sz_p sc : BitVec 32) (J41 : Tup Cont [[i64]]) : Expr Val Cont [i64] :=
  qC32 .ule (Arg.var sz_p) (Arg.imm 1000) fun p1 =>
  Expr.jnz (Arg.var p1.1)
    (qC32 .uge (Arg.var sc) (Arg.imm 2) fun p2 =>
    Expr.jnz (Arg.var p2.1)
      (qC64 .ult (Arg.var ncand) (Arg.var half) fun p3 =>
      Expr.jnz (Arg.var p3.1)
        (qM64 (Arg.var ncand) (Arg.imm 4) fun p4 =>
        qA64 (Arg.var rrPtr) (Arg.var p4.1) fun p5 =>
        qT32 (Arg.var p) fun p6 =>
        Expr.store (t := i32) (Arg.var p6.1) (Arg.var p5.1)
          (qA64 (Arg.var ncand) (Arg.imm 1) fun p7 =>
          Expr.jump J41.1 (Arg.var p7.1, ())))
        (Expr.jump J41.1 (Arg.var ncand, ())))
      (Expr.jump J41.1 (Arg.var ncand, ())))
    (Expr.jump J41.1 (Arg.var ncand, ()))

private noncomputable def csPhase1CandAst
    (Js : Tup Cont [[i64, i64]]) (ncand p : BitVec 64) (hdr_p sz_p np32 : BitVec 32)
    (clearSub : Tup Cont [[i32]] → Expr Val Cont [i64])
    (scanSub : Tup Cont [[.bool, i32, i32]] → Expr Val Cont [i64])
    (retireSub : BitVec 32 → Tup Cont [[i64]] → BitVec 32 → Expr Val Cont [i64])
    (pushRrSub : BitVec 32 → Tup Cont [[i64]] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  qZ32 (Arg.var np32) fun pnp =>
  Expr.group (sig := [[i64, i32]]) (fun _ => Blocks.cons (fun p1 =>
    Expr.jump Js.1 (Arg.var p1.1, Arg.var pnp.1, ())) Blocks.nil) fun Jp =>
  Expr.let_ (Op.mk (OpCode.or i32) (Arg.imm 524288, Arg.imm 4194304, ())) fun gm =>
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var hdr_p, Arg.var gm.1, ())) fun ga =>
  qC32 .eq (Arg.var ga.1) (Arg.imm 0) fun ge =>
  Expr.jnz (Arg.var ge.1)
    (qC32 .uge (Arg.var sz_p) (Arg.imm 3) fun sg =>
    Expr.jnz (Arg.var sg.1)
      (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun ph =>
        Expr.group (sig := [[.bool, i32, i32]]) (fun _ => Blocks.cons (fun pb =>
          Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pr =>
            Expr.jump Jp.1 (Arg.var pr.1, Arg.var ph.1, ())) Blocks.nil) fun J40 =>
          Expr.jnz (Arg.var pb.1)
            (qT32 (Arg.var p) fun pp32 => retireSub ph.1 J40 pp32.1)
            (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pr2 =>
              Expr.jump J40.1 (Arg.var pr2.1, ())) Blocks.nil) fun J41 =>
            pushRrSub pb.2.1 J41)) Blocks.nil) fun Jbrk =>
        scanSub Jbrk) Blocks.nil) fun Jc =>
      clearSub Jc)
      (Expr.jump Jp.1 (Arg.var ncand, Arg.var hdr_p, ())))
    (Expr.jump Jp.1 (Arg.var ncand, Arg.var hdr_p, ()))

private noncomputable def csPhase1LoopAst (hp arPtr : BitVec 64)
    (candSub : Tup Cont [[i64, i64]] → BitVec 64 → BitVec 64 →
      BitVec 32 → BitVec 32 → BitVec 32 → Expr Val Cont [i64])
    (p2Sub : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun p1 =>
    qA64 (Arg.var hp) (Arg.imm 48) fun p2 => Expr.load i64 (Arg.var p2.1) fun alen =>
    qC64 .ult (Arg.var p1.2.1) (Arg.var alen) fun p3 =>
    Expr.jnz (Arg.var p3.1)
      (qM64 (Arg.var p1.2.1) (Arg.imm 4) fun p4 =>
      qA64 (Arg.var arPtr) (Arg.var p4.1) fun p5 =>
      Expr.load i32 (Arg.var p5.1) fun hdr_p =>
      qA64 (Arg.var p1.2.1) (Arg.imm 2) fun p6 =>
      qM64 (Arg.var p6.1) (Arg.imm 4) fun p7 =>
      qA64 (Arg.var arPtr) (Arg.var p7.1) fun p8 =>
      Expr.load i32 (Arg.var p8.1) fun sz_p =>
      qT32 (Arg.var p1.2.1) fun p9 =>
      Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
        (Arg.var hp, Arg.var p9.1, ()) fun np =>
      candSub Js p1.1 p1.2.1 hdr_p sz_p np.1)
      (p2Sub p1.1)) Blocks.nil)
    fun Js => Expr.jump Js.1 (Arg.imm 0, Arg.imm 0, ())

private noncomputable def csBodyHdrAst (hp : BitVec 64)
    (loopSub : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  qA64 (Arg.var hp) (Arg.imm 112) fun p1 => Expr.load i64 (Arg.var p1.1) fun arPtr =>
  qA64 (Arg.var hp) (Arg.imm 64) fun p2 => Expr.load i64 (Arg.var p2.1) fun valsPtr =>
  qA64 (Arg.var hp) (Arg.imm 800) fun p3 => Expr.load i64 (Arg.var p3.1) fun flPtr =>
  qA64 (Arg.var hp) (Arg.imm 424) fun p4 => Expr.load i64 (Arg.var p4.1) fun rrPtr =>
  qA64 (Arg.var hp) (Arg.imm 440) fun p5 => Expr.load i64 (Arg.var p5.1) fun rc =>
  Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun p6 =>
  Expr.let_ (Op.mk (.lshr i64) (Arg.var rc, Arg.var p6.1, ())) fun p7 =>
  loopSub arPtr valsPtr flPtr rrPtr p7.1

private theorem cs_body_rfl (hp : BitVec 64) :
    kissat_forward_collect_and_sort_body Val Cont (hp, ()) =
      csBodyHdrAst hp (fun arPtr valsPtr flPtr rrPtr half =>
        csPhase1LoopAst hp arPtr
          (fun Js ncand p hdr_p sz_p np32 =>
            csPhase1CandAst Js ncand p hdr_p sz_p np32
              (fun Jc => csCandClearSubAst arPtr p hdr_p Jc)
              (fun Jbrk => csCandScanAst arPtr valsPtr flPtr p sz_p Jbrk)
              (fun hdr_c J40 p32 => csCandRetireAst hp arPtr ncand p sz_p hdr_c J40 p32)
              (fun sc J41 => csCandPushRrAst rrPtr half ncand p sz_p sc J41))
          (fun ncand => csPhase2Ast hp arPtr rrPtr half ncand)) := rfl

/-! ## 4. Small-Context Phase 2 Bucket-Sort Sub-Proofs -/

private theorem cs_p2_loop1_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {scrPtr : BitVec 64}
    {scr0 : List (BitVec 32)} {R_p2 : Mem 64 → Prop} {cont : Expr Val Cont [i64]} {m0 : Mem 64}
    (hsc_ge : 1008 ≤ scr0.length) (hm0 : (array (t := i32) scrPtr scr0 ⋆ R_p2) m0)
    (hCont : ∀ scr1 m1, scr1.length = scr0.length →
      (array (t := i32) scrPtr scr1 ⋆ R_p2) m1 → wp Γ Q X cont m1) :
    wp Γ Q X (csP2Loop1Ast scrPtr cont) m0 := by
  unfold csP2Loop1Ast
  refine wp_while_state1 (α := BitVec 64 × List (BitVec 32)) (fun s => s.1)
    (fun s => 1001 - s.1.toNat)
    (fun s m1 => s.2.length = scr0.length ∧ s.1.toNat ≤ 1001 ∧
      (array (t := i32) scrPtr s.2 ⋆ R_p2) m1) ?_ ?_
  · intro _ hL1; exact head_wp_jump rfl rfl <| hL1 (0#64, scr0) m0 ⟨rfl, Nat.zero_le _, hm0⟩
  · rintro _ ⟨b, scr1⟩ m1 ⟨hsc1, hb_le, hm1⟩ hL1
    rw [Blocks.get_here]; dsimp only
    refine cs_wp_ule64 (va := b) (vb := 1000#64) rfl rfl ?_ fun _ => hCont scr1 m1 hsc1 hm1
    intro hb_lt
    have hb_scr : b.toNat < scr1.length :=
      hsc1.symm ▸ Nat.lt_of_le_of_lt (Nat.le_trans hb_lt (by decide : 1000 ≤ 1007)) hsc_ge
    have hb1 : (b + 1#64).toNat = b.toNat + 1 :=
      bv64_add1_lt32 (Nat.lt_of_le_of_lt hb_lt (by decide))
    refine cs_wp_st32 (vv := 0#32) rfl rfl hb_scr hm1 fun m1' hm1' =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hL1 (b + 1#64, scr1.set b.toNat 0#32) m1'
          (hb1.symm ▸ Nat.sub_lt_sub_left (Nat.lt_succ_of_le hb_lt) (Nat.lt_succ_self _))
          ⟨by simp [hsc1], hb1.symm ▸ Nat.succ_le_succ hb_lt, hm1'⟩

private theorem cs_p2_hist_bucket_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {scrPtr : BitVec 64}
    {ld2 : BitVec 32} {Jj : Cont []} {scr2 : List (BitVec 32)} {R_b : Mem 64 → Prop} {m : Mem 64}
    (hsc_ge : 1008 ≤ scr2.length) (hm : (array (t := i32) scrPtr scr2 ⋆ R_b) m)
    (hJj : ∀ scr2' m', scr2'.length = scr2.length →
      (array (t := i32) scrPtr scr2' ⋆ R_b) m' → Jj () m') :
    wp Γ Q X (csP2HistBucketAst scrPtr ld2 Jj) m := by
  unfold csP2HistBucketAst
  refine cs_wp_ule32 (va := ld2) (vb := 1000#32) rfl rfl ?_ fun _ =>
    head_wp_jump rfl rfl (hJj scr2 m rfl hm)
  intro hsz_le
  have hsz_lt : ld2.toNat < scr2.length :=
    Nat.lt_of_le_of_lt (Nat.le_trans hsz_le (by decide : 1000 ≤ 1007)) hsc_ge
  have hsz64 : (ld2.setWidth 64).toNat = ld2.toNat := Common.bv32_setWidth64_toNat ld2
  exact head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| cs_wp_ld32 hsz64 hsz_lt hm <| head_wp_add rfl rfl <|
    cs_wp_st32_raw (vv := scr2[ld2.toNat]'hsz_lt + 1#32) rfl hsz64 hsz_lt hm fun m' hm' =>
    head_wp_jump rfl rfl <| hJj _ m' (by simp) hm'

private theorem cs_p2_loop2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arPtr rrPtr scrPtr half ncand : BitVec 64} {refs0 : List Nat}
    {ar rr scr1 : List (BitVec 32)} {R_p2 : Mem 64 → Prop}
    {cont : Expr Val Cont [i64]} {m1 : Mem 64}
    (hsc_ge : 1008 ≤ scr1.length) (hrr_lt : rr.length < 2 ^ 32)
    (hhalf_eq : half.toNat = rr.length / 2) (hnc_le : ncand.toNat ≤ rr.length / 2)
    (href_ar : ∀ r ∈ refs0, r + 2 < ar.length)
    (hrr_ok : ∀ i < ncand.toNat, (rr[i]?.getD 0#32).toNat ∈ refs0)
    (hm1 : (array (t := i32) arPtr ar ⋆ array (t := i32) rrPtr rr ⋆
      array (t := i32) scrPtr scr1 ⋆ R_p2) m1)
    (hCont : ∀ scr2 rr2 m2, scr2.length = scr1.length → rr2.length = rr.length →
      (∀ k < ncand.toNat, rr2[k]? = rr[k]?) →
      (∀ k < ncand.toNat, (rr2[rr.length / 2 + k]?.getD 0#32).toNat ∈ refs0) →
      (array (t := i32) arPtr ar ⋆ array (t := i32) rrPtr rr2 ⋆
        array (t := i32) scrPtr scr2 ⋆ R_p2) m2 → wp Γ Q X cont m2) :
    wp Γ Q X (csP2Loop2Ast arPtr rrPtr scrPtr half ncand cont) m1 := by
  unfold csP2Loop2Ast
  refine wp_while_state1 (α := BitVec 64 × List (BitVec 32) × List (BitVec 32))
    (fun s => s.1) (fun s => ncand.toNat - s.1.toNat)
    (fun s m2 => s.2.1.length = scr1.length ∧ s.2.2.length = rr.length ∧
      s.1.toNat ≤ ncand.toNat ∧ (∀ k < ncand.toNat, s.2.2[k]? = rr[k]?) ∧
      (∀ k < s.1.toNat, (s.2.2[rr.length / 2 + k]?.getD 0#32).toNat ∈ refs0) ∧
      (array (t := i32) arPtr ar ⋆ array (t := i32) rrPtr s.2.2 ⋆
        array (t := i32) scrPtr s.2.1 ⋆ R_p2) m2) ?_ ?_
  · intro _ hL2
    exact head_wp_jump rfl rfl <| hL2 (0#64, scr1, rr) m1
      ⟨rfl, rfl, Nat.zero_le _, fun _ _ => rfl, fun _ hk => absurd hk (Nat.not_lt_zero _), hm1⟩
  · rintro _ ⟨i, scr2, rr2⟩ m2 ⟨hsc2, hrr2, hi_le, hlo2, hhi2, hm2⟩ hL2
    rw [Blocks.get_here]; dsimp only
    refine cs_wp_ult64 (va := i) (vb := ncand) rfl rfl ?_ fun hi_ge =>
      hCont scr2 rr2 m2 hsc2 hrr2 hlo2 (fun k hk => hhi2 k (Nat.lt_of_lt_of_le hk hi_ge)) hm2
    intro hi_lt
    have hi_half : i.toNat < rr.length / 2 := Nat.lt_of_lt_of_le hi_lt hnc_le
    have hi_rr0 : i.toNat < rr.length := Nat.lt_of_lt_of_le hi_half (Nat.div_le_self _ _)
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt32 (Nat.lt_trans hi_rr0 hrr_lt)
    have hi_rr : i.toNat < rr2.length := hrr2.symm ▸ hi_rr0
    have hhi_rr : rr.length / 2 + i.toNat < rr2.length := hrr2.symm ▸ half_add_lt hi_half
    obtain ⟨hcr_ref, hlo3, hhi3⟩ := cs_hist_step_refs hi_lt hnc_le hi_rr hhi_rr hrr_ok hlo2 hhi2
    have hhi_eq : (half + i).toNat = rr.length / 2 + i.toNat := by
      rw [bv64_add_no_ovf (hhalf_eq ▸ Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hrr_lt)
        (Nat.lt_trans hi_rr0 hrr_lt), hhalf_eq]
    let cr := rr2[i.toNat]'hi_rr; let rr3 := rr2.set (rr.length / 2 + i.toNat) cr
    have hcr2_n : (cr.setWidth 64 + 2#64).toNat = cr.toNat + 2 := by
      rw [bv64_add_no_ovf (Common.bv32_setWidth64_toNat cr ▸ cr.isLt) (by decide),
        Common.bv32_setWidth64_toNat]; rfl
    have hcr2_ar : cr.toNat + 2 < ar.length := href_ar _ hcr_ref
    refine cs_wp_ld32 rfl hi_rr (sep_2of4 ▸ hm2) <| head_wp_add rfl rfl <|
      cs_wp_st32 (vv := cr) rfl hhi_eq hhi_rr (sep_2of4 ▸ hm2) fun m2a hm2a =>
      head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      cs_wp_ld32 hcr2_n hcr2_ar (sep_1of4 ▸ sep_2of4.symm ▸ hm2a) <|
      wp_join_state0 (α := List (BitVec 32))
        (fun scr2' m2' => scr2'.length = scr1.length ∧
          (array (t := i32) arPtr ar ⋆ array (t := i32) rrPtr rr3 ⋆
            array (t := i32) scrPtr scr2' ⋆ R_p2) m2')
        (fun _ scr2' m2' ⟨hsc2', hm2'⟩ => by
          rw [Blocks.get_here]
          exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hL2 (i + 1#64, scr2', rr3) m2'
            (hi1.symm ▸ Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _))
            ⟨hsc2', by simp [rr3, hrr2], hi1.symm ▸ hi_lt, hlo3, hi1.symm ▸ hhi3, hm2'⟩)
        fun _ hJ2 => cs_p2_hist_bucket_wp (hsc2 ▸ hsc_ge) (sep_3of4 ▸ sep_2of4.symm ▸ hm2a)
          fun scr2' m2' hsc2' hm2' => hJ2 scr2' m2' ⟨hsc2'.trans hsc2, sep_3of4.symm ▸ hm2'⟩

private theorem cs_p2_loop3_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {scrPtr : BitVec 64}
    {scr2 : List (BitVec 32)} {R_p2 : Mem 64 → Prop} {cont : Expr Val Cont [i64]} {m2 : Mem 64}
    (hsc_ge : 1008 ≤ scr2.length) (hm2 : (array (t := i32) scrPtr scr2 ⋆ R_p2) m2)
    (hCont : ∀ scr3 m3, scr3.length = scr2.length →
      (array (t := i32) scrPtr scr3 ⋆ R_p2) m3 → wp Γ Q X cont m3) :
    wp Γ Q X (csP2Loop3Ast scrPtr cont) m2 := by
  unfold csP2Loop3Ast
  refine wp_while_state (α := BitVec 64 × BitVec 32 × List (BitVec 32))
    (fun s => (s.1, s.2.1, ())) (fun s => 1001 - s.1.toNat)
    (fun s m3 => s.2.2.length = scr2.length ∧ s.1.toNat ≤ 1001 ∧
      (array (t := i32) scrPtr s.2.2 ⋆ R_p2) m3) ?_ ?_
  · intro _ hL3; exact head_wp_jump rfl rfl <| hL3 (0#64, 0#32, scr2) m2 ⟨rfl, Nat.zero_le _, hm2⟩
  · rintro _ ⟨b, sum_b, scr3⟩ m3 ⟨hsc3, hb_le, hm3⟩ hL3
    rw [Blocks.get_here]; dsimp only
    refine cs_wp_ule64 (va := b) (vb := 1000#64) rfl rfl ?_ fun _ => hCont scr3 m3 hsc3 hm3
    intro hb_lt
    have hb_scr : b.toNat < scr3.length :=
      hsc3.symm ▸ Nat.lt_of_le_of_lt (Nat.le_trans hb_lt (by decide : 1000 ≤ 1007)) hsc_ge
    have hb1 : (b + 1#64).toNat = b.toNat + 1 :=
      bv64_add1_lt32 (Nat.lt_of_le_of_lt hb_lt (by decide))
    refine cs_wp_ld32 rfl hb_scr hm3 <|
      cs_wp_st32 (vv := sum_b) rfl rfl hb_scr hm3 fun m3' hm3' =>
      head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hL3 (b + 1#64, _, scr3.set b.toNat sum_b) m3'
          (hb1.symm ▸ Nat.sub_lt_sub_left (Nat.lt_succ_of_le hb_lt) (Nat.lt_succ_self _))
          ⟨by simp [hsc3], hb1.symm ▸ Nat.succ_le_succ hb_lt, hm3'⟩

private theorem cs_p2_scat_bucket_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {rrPtr scrPtr half ncand : BitVec 64} {cr ld2 : BitVec 32} {Jj : Cont []}
    {rr4 scr4 : List (BitVec 32)} {R_b : Mem 64 → Prop} {m4 : Mem 64}
    (hsc_ge : 1008 ≤ scr4.length) (hrr_lt : rr4.length < 2 ^ 32)
    (hhalf_nc : half.toNat + ncand.toNat ≤ rr4.length)
    (hm4 : (array (t := i32) rrPtr rr4 ⋆ array (t := i32) scrPtr scr4 ⋆ R_b) m4)
    (hJj : ∀ scr4' rr4' m4', ((scr4' = scr4 ∧ rr4' = rr4) ∨
        ∃ pos < ncand.toNat, scr4'.length = scr4.length ∧ rr4' = rr4.set (half.toNat + pos) cr) →
      (array (t := i32) rrPtr rr4' ⋆ array (t := i32) scrPtr scr4' ⋆ R_b) m4' → Jj () m4') :
    wp Γ Q X (csP2ScatBucketAst rrPtr scrPtr half ncand cr ld2 Jj) m4 := by
  let BInv : (List (BitVec 32) × List (BitVec 32)) → Mem 64 → Prop := fun s m' =>
    ((s.1 = scr4 ∧ s.2 = rr4) ∨
      ∃ pos < ncand.toNat, s.1.length = scr4.length ∧ s.2 = rr4.set (half.toNat + pos) cr) ∧
    (array (t := i32) rrPtr s.2 ⋆ array (t := i32) scrPtr s.1 ⋆ R_b) m'
  unfold csP2ScatBucketAst
  refine cs_wp_ule32 (va := ld2) (vb := 1000#32) rfl rfl ?_ fun _ =>
    head_wp_jump rfl rfl <| hJj scr4 rr4 m4 (Or.inl ⟨rfl, rfl⟩) hm4
  intro hsz_le
  have hsz_lt : ld2.toNat < scr4.length :=
    Nat.lt_of_le_of_lt (Nat.le_trans hsz_le (by decide : 1000 ≤ 1007)) hsc_ge
  have hsz64 : (ld2.setWidth 64).toNat = ld2.toNat := Common.bv32_setWidth64_toNat ld2
  let pos32 := scr4[ld2.toNat]'hsz_lt
  refine head_wp_zext rfl (by decide) <| cs_wp_ld32 hsz64 hsz_lt (sep_2of3 ▸ hm4) <|
    head_wp_zext rfl (by decide) <|
    wp_join_state0 (α := List (BitVec 32) × List (BitVec 32)) BInv
      (fun _ ⟨scr', rr'⟩ m' ⟨hpost, hm'⟩ => by
        rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJj scr' rr' m' hpost hm'))
      fun _ hJ5 => cs_wp_ult64 (va := pos32.setWidth 64) (vb := ncand) rfl rfl ?_ fun _ =>
        head_wp_jump rfl rfl <| hJ5 (scr4, rr4) m4 ⟨Or.inl ⟨rfl, rfl⟩, hm4⟩
  intro hpos_raw
  have hpos_lt : pos32.toNat < ncand.toNat := Common.bv32_setWidth64_toNat pos32 ▸ hpos_raw
  have hhp_rr : half.toNat + pos32.toNat < rr4.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpos_lt _) hhalf_nc
  have hhp_n : (half + pos32.setWidth 64).toNat = half.toNat + pos32.toNat :=
    Common.bv64_add_toNat (Common.bv32_setWidth64_toNat pos32 ▸
      Nat.lt_trans (Nat.lt_trans hhp_rr hrr_lt) (by decide)) |>.trans
      (congrArg (half.toNat + ·) (Common.bv32_setWidth64_toNat pos32))
  refine head_wp_add rfl rfl <|
    cs_wp_st32 (vv := cr) rfl hhp_n hhp_rr (sep_1of3 ▸ hm4) fun m4a hm4a =>
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    cs_wp_st32_raw (vv := (pos32.setWidth 64 + 1#64).setWidth 32) rfl hsz64 hsz_lt
      (sep_2of3 ▸ sep_1of3.symm ▸ hm4a) fun m4b hm4b =>
    head_wp_jump rfl rfl <| hJ5 (_, _) m4b
      ⟨Or.inr ⟨pos32.toNat, hpos_lt, by simp, rfl⟩, sep_2of3.symm ▸ hm4b⟩

private theorem cs_p2_loop4_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arPtr rrPtr scrPtr half ncand : BitVec 64} {refs0 : List Nat}
    {ar rr0 rr2 scr3 : List (BitVec 32)} {R_p2 : Mem 64 → Prop}
    {cont : Expr Val Cont [i64]} {m3 : Mem 64}
    (hsc_ge : 1008 ≤ scr3.length) (hrr_lt : rr0.length < 2 ^ 32)
    (hrr2_len : rr2.length = rr0.length)
    (hhalf_eq : half.toNat = rr0.length / 2) (hnc_le : ncand.toNat ≤ rr0.length / 2)
    (href_ar : ∀ r ∈ refs0, r + 2 < ar.length)
    (hrr_ok : ∀ i < ncand.toNat, (rr0[i]?.getD 0#32).toNat ∈ refs0)
    (hlo2 : ∀ k < ncand.toNat, rr2[k]? = rr0[k]?)
    (hhi2 : ∀ k < ncand.toNat, (rr2[rr0.length / 2 + k]?.getD 0#32).toNat ∈ refs0)
    (hm3 : (array (t := i32) arPtr ar ⋆ array (t := i32) rrPtr rr2 ⋆
      array (t := i32) scrPtr scr3 ⋆ R_p2) m3)
    (hCont : ∀ scr4 rr4 m4, scr4.length = scr3.length → rr4.length = rr0.length →
      (∀ k < ncand.toNat, (rr4[rr0.length / 2 + k]?.getD 0#32).toNat ∈ refs0) →
      (array (t := i32) arPtr ar ⋆ array (t := i32) rrPtr rr4 ⋆
        array (t := i32) scrPtr scr4 ⋆ R_p2) m4 → wp Γ Q X cont m4) :
    wp Γ Q X (csP2Loop4Ast arPtr rrPtr scrPtr half ncand cont) m3 := by
  let ScatInv : (List (BitVec 32) × List (BitVec 32)) → Mem 64 → Prop := fun s m4 =>
    s.1.length = scr3.length ∧ s.2.length = rr0.length ∧
    (∀ k < ncand.toNat, s.2[k]? = rr0[k]?) ∧
    (∀ k < ncand.toNat, (s.2[rr0.length / 2 + k]?.getD 0#32).toNat ∈ refs0) ∧
    (array (t := i32) arPtr ar ⋆ array (t := i32) rrPtr s.2 ⋆
      array (t := i32) scrPtr s.1 ⋆ R_p2) m4
  unfold csP2Loop4Ast
  refine wp_while_state1 (α := BitVec 64 × List (BitVec 32) × List (BitVec 32))
    (fun s => s.1) (fun s => ncand.toNat - s.1.toNat)
    (fun s m4 => s.1.toNat ≤ ncand.toNat ∧ ScatInv s.2 m4) ?_ ?_
  · intro _ hL4
    exact head_wp_jump rfl rfl <| hL4 (0#64, scr3, rr2) m3
      ⟨Nat.zero_le _, rfl, hrr2_len, hlo2, hhi2, hm3⟩
  · rintro _ ⟨i, scr4, rr4⟩ m4 ⟨hi_le, hsc4, hrr4, hlo4, hhi4, hm4⟩ hL4
    rw [Blocks.get_here]; dsimp only
    refine cs_wp_ult64 (va := i) (vb := ncand) rfl rfl ?_ fun _ =>
      hCont scr4 rr4 m4 hsc4 hrr4 hhi4 hm4
    intro hi_lt
    have hi_half : i.toNat < rr0.length / 2 := Nat.lt_of_lt_of_le hi_lt hnc_le
    have hi_rr0 : i.toNat < rr0.length := Nat.lt_of_lt_of_le hi_half (Nat.div_le_self _ _)
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt32 (Nat.lt_trans hi_rr0 hrr_lt)
    have hi_rr : i.toNat < rr4.length := hrr4.symm ▸ hi_rr0
    let cr := rr4[i.toNat]'hi_rr
    have hcr_ref : cr.toNat ∈ refs0 := by
      have h0 := hrr_ok i.toNat hi_lt
      rwa [← hlo4 i.toNat hi_lt, List.getElem?_eq_getElem hi_rr, Option.getD_some] at h0
    have hcr2_n : (cr.setWidth 64 + 2#64).toNat = cr.toNat + 2 := by
      rw [bv64_add_no_ovf (Common.bv32_setWidth64_toNat cr ▸ cr.isLt) (by decide),
        Common.bv32_setWidth64_toNat]; rfl
    have hcr2_ar : cr.toNat + 2 < ar.length := href_ar _ hcr_ref
    have hhalf_nc : half.toNat + ncand.toNat ≤ rr4.length := by
      rw [hrr4, hhalf_eq]
      exact Nat.le_trans (Nat.add_le_add_left hnc_le _)
        (by rw [← Nat.two_mul]; exact Nat.mul_div_le rr0.length 2)
    refine cs_wp_ld32 rfl hi_rr (sep_2of4 ▸ hm4) <| head_wp_zext rfl (by decide) <|
      head_wp_add rfl rfl <| cs_wp_ld32 hcr2_n hcr2_ar (sep_1of4 ▸ hm4) <|
      wp_join_state0 (α := List (BitVec 32) × List (BitVec 32)) ScatInv
        (fun _ ⟨scr4', rr4'⟩ m4' hSc => by
          rw [Blocks.get_here]
          exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hL4 (i + 1#64, scr4', rr4') m4'
            (hi1.symm ▸ Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _)) ⟨hi1.symm ▸ hi_lt, hSc⟩)
        fun _ hJ4 => cs_p2_scat_bucket_wp (hsc4 ▸ hsc_ge) (hrr4 ▸ hrr_lt) hhalf_nc
          (sep_23of4 ▸ hm4) fun scr4' rr4' m4' hpost hm4' => by
            have hm4'' := sep_23of4.symm ▸ hm4'
            rcases hpost with ⟨rfl, rfl⟩ | ⟨pos, hpos, hsc', rfl⟩
            · exact hJ4 (scr4', rr4') m4' ⟨hsc4, hrr4, hlo4, hhi4, hm4''⟩
            · rw [hhalf_eq] at hm4''
              have hhp_rr : rr0.length / 2 + pos < rr4.length :=
                hrr4.symm ▸ half_add_lt (Nat.lt_of_lt_of_le hpos hnc_le)
              obtain ⟨hlo5, hhi5⟩ := cs_scatter_step_refs hnc_le hhp_rr hcr_ref hlo4 hhi4
              exact hJ4 (scr4', _) m4' ⟨hsc'.trans hsc4, by simp [hrr4], hlo5, hhi5, hm4''⟩

private theorem cs_p2_loop5_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {rrPtr half ncand : BitVec 64} {rr4 : List (BitVec 32)} {R_p2 : Mem 64 → Prop}
    {cont : Expr Val Cont [i64]} {m4 : Mem 64} (hrr_lt : rr4.length < 2 ^ 32)
    (hhalf_eq : half.toNat = rr4.length / 2) (hnc_le : ncand.toNat ≤ rr4.length / 2)
    (hm4 : (array (t := i32) rrPtr rr4 ⋆ R_p2) m4)
    (hCont : ∀ rr5 m5, rr5.length = rr4.length →
      (∀ k < ncand.toNat, rr5[k]? = rr4[rr4.length / 2 + k]?) →
      (array (t := i32) rrPtr rr5 ⋆ R_p2) m5 → wp Γ Q X cont m5) :
    wp Γ Q X (csP2Loop5Ast rrPtr half ncand cont) m4 := by
  unfold csP2Loop5Ast
  refine wp_while_state1 (α := BitVec 64 × List (BitVec 32))
    (fun s => s.1) (fun s => ncand.toNat - s.1.toNat)
    (fun s m5 => s.2.length = rr4.length ∧ s.1.toNat ≤ ncand.toNat ∧
      (∀ k < s.1.toNat, s.2[k]? = rr4[rr4.length / 2 + k]?) ∧
      (∀ k < ncand.toNat, s.2[rr4.length / 2 + k]? = rr4[rr4.length / 2 + k]?) ∧
      (array (t := i32) rrPtr s.2 ⋆ R_p2) m5) ?_ ?_
  · intro _ hL5
    exact head_wp_jump rfl rfl <| hL5 (0#64, rr4) m4
      ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ _ => rfl, hm4⟩
  · rintro _ ⟨i, rr5⟩ m5 ⟨hrr5, hi_le, hlo5, hhi5, hm5⟩ hL5
    rw [Blocks.get_here]; dsimp only
    refine cs_wp_ult64 (va := i) (vb := ncand) rfl rfl ?_ fun hi_ge =>
      hCont rr5 m5 hrr5 (fun k hk => hlo5 k (Nat.lt_of_lt_of_le hk hi_ge)) hm5
    intro hi_lt
    have hi_half : i.toNat < rr4.length / 2 := Nat.lt_of_lt_of_le hi_lt hnc_le
    have hi_rr4 : i.toNat < rr4.length := Nat.lt_of_lt_of_le hi_half (Nat.div_le_self _ _)
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt32 (Nat.lt_trans hi_rr4 hrr_lt)
    have hhi_rr : rr4.length / 2 + i.toNat < rr5.length := hrr5.symm ▸ half_add_lt hi_half
    have hhi_eq : (half + i).toNat = rr4.length / 2 + i.toNat := by
      rw [bv64_add_no_ovf (hhalf_eq ▸ Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hrr_lt)
        (Nat.lt_trans hi_rr4 hrr_lt), hhalf_eq]
    have hi_rr : i.toNat < rr5.length := hrr5.symm ▸ hi_rr4
    obtain ⟨hlo5', hhi5'⟩ := cs_copy_step_eq hi_lt hnc_le hi_rr hhi_rr hlo5 hhi5
    refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
      cs_wp_ld32 hhi_eq hhi_rr hm5 <|
      cs_wp_st32_raw (vv := rr5[rr4.length / 2 + i.toNat]'hhi_rr) rfl rfl hi_rr hm5 fun m5' hm5' =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hL5 (i + 1#64, _) m5'
        (hi1.symm ▸ Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _))
        ⟨by simp [hrr5], hi1.symm ▸ hi_lt, hi1.symm ▸ hlo5', hhi5', hm5'⟩

private theorem cs_p2_all_loops_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arPtr rrPtr scrPtr half ncand : BitVec 64} {refs0 : List Nat}
    {ar rr scr0 : List (BitVec 32)} {R_p2 : Mem 64 → Prop}
    {cont : Expr Val Cont [i64]} {m0 : Mem 64}
    (hsc_ge : 1008 ≤ scr0.length) (hrr_lt : rr.length < 2 ^ 32)
    (hhalf_eq : half.toNat = rr.length / 2) (hnc_le : ncand.toNat ≤ rr.length / 2)
    (href_ar : ∀ r ∈ refs0, r + 2 < ar.length)
    (hrr_ok : ∀ i < ncand.toNat, (rr[i]?.getD 0#32).toNat ∈ refs0)
    (hm0 : (array (t := i32) arPtr ar ⋆ array (t := i32) rrPtr rr ⋆
      array (t := i32) scrPtr scr0 ⋆ R_p2) m0)
    (hCont : ∀ rr5 scr4 m5, rr5.length = rr.length → scr4.length = scr0.length →
      (∀ k < ncand.toNat, (rr5[k]?.getD 0#32).toNat ∈ refs0) →
      (array (t := i32) arPtr ar ⋆ array (t := i32) rrPtr rr5 ⋆
        array (t := i32) scrPtr scr4 ⋆ R_p2) m5 → wp Γ Q X cont m5) :
    wp Γ Q X (csP2Loop1Ast scrPtr (csP2Loop2Ast arPtr rrPtr scrPtr half ncand
      (csP2Loop3Ast scrPtr (csP2Loop4Ast arPtr rrPtr scrPtr half ncand
        (csP2Loop5Ast rrPtr half ncand cont))))) m0 :=
  cs_p2_loop1_wp hsc_ge (sep_3of4 ▸ hm0) fun scr1 m1 hsc1 hm1 =>
  cs_p2_loop2_wp (hsc1 ▸ hsc_ge) hrr_lt hhalf_eq hnc_le href_ar hrr_ok (sep_3of4.symm ▸ hm1)
    fun scr2 rr2 m2 hsc2 hrr2 hlo2 hhi2 hm2 =>
  cs_p2_loop3_wp ((hsc2.trans hsc1) ▸ hsc_ge) (sep_3of4 ▸ hm2) fun scr3 m3 hsc3 hm3 =>
  cs_p2_loop4_wp (((hsc3.trans hsc2).trans hsc1) ▸ hsc_ge) hrr_lt hrr2 hhalf_eq
    hnc_le href_ar hrr_ok
    hlo2 hhi2 (sep_3of4.symm ▸ hm3) fun scr4 rr4 m4 hsc4 hrr4 hhi4 hm4 =>
  cs_p2_loop5_wp (hrr4 ▸ hrr_lt) (hrr4.symm ▸ hhalf_eq) (hrr4.symm ▸ hnc_le) (sep_2of4 ▸ hm4)
    fun rr5 m5 hrr5 hlo5 hm5 => hCont rr5 scr4 m5 (hrr5.trans hrr4)
      (((hsc4.trans hsc3).trans hsc2).trans hsc1)
      (fun k hk => by rw [hlo5 k hk, hrr4]; exact hhi4 k hk) (sep_2of4.symm ▸ hm5)

private theorem cs_phase2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vals : List (BitVec 8)}
    {fl0 ar0 rr0 scr0 fl ar rr scr : List (BitVec 32)} {R : Mem 64 → Prop}
    {ncand ag ni nr : BitVec 64} {mp : Mem 64}
    (hok0 : CollectSortOk h vals fl0 ar0 rr0 scr0)
    (hinv : CsP1Inv F_cur hp h vals (arenaClauseRefs ar0 h.arena_len.toNat) R ncand ag ni nr
      fl ar rr scr mp)
    (hQ : ∀ (ncand ag' ni' nr' : BitVec 64) (fl' ar' rr' scr' : List (BitVec 32)) (m' : Mem 64),
      let h' := CsHdr h ag' ni' nr'
      CollectSortOk h' vals fl' ar' rr' scr' →
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
      ArenaVarsNodup h.arena_len.toNat ar' →
      arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs ar0 h.arena_len.toNat →
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
      ncand.toNat ≤ h.red_cap.toNat / 2 →
      (∀ i < ncand.toNat, (rr'[i]?.getD 0#32).toNat ∈ arenaClauseRefs ar' h.arena_len.toNat) →
      CsHeap hp h vals R ag' ni' nr' fl' ar' rr' scr' m' → Q (ncand, ()) m') :
    wp Γ Q X (csPhase2Ast hp h.arena h.red_refs (h.red_cap >>> (1 : Nat)) ncand) mp := by
  obtain ⟨hfl_len, har_len, hrr_len, hscr_len, ha, hnd, hrefs, hsrch, hnc_le, hrr_ok, hmp⟩ := hinv
  have hrc_lt := hok0.red_cap_lt; unfold dimacsBound at hrc_lt
  have hrr_lt : rr.length < 2 ^ 32 := hrr_len.symm ▸ Nat.lt_trans hrc_lt (by decide)
  have hhalf_eq : (h.red_cap >>> (1 : Nat)).toNat = rr.length / 2 :=
    (cs_half_toNat h.red_cap).trans (congrArg (· / 2) hrr_len.symm)
  let refs0 := arenaClauseRefs ar0 h.arena_len.toNat
  have href_ar : ∀ r ∈ refs0, r + 2 < ar.length := fun r hr =>
    har_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _)
      (Nat.le_trans (ha.refs_wf r (hrefs.symm ▸ hr)).1 hok0.arena_len_le)
  unfold csPhase2Ast
  refine wp_join_state0 (α := List (BitVec 32) × List (BitVec 32))
    (fun s mf => s.1.length = h.red_cap.toNat ∧ s.2.length = h.scratch_cap.toNat ∧
      (∀ k < ncand.toNat, (s.1[k]?.getD 0#32).toNat ∈ refs0) ∧
      CsHeap hp h vals R ag ni nr fl ar s.1 s.2 mf)
    (fun _ ⟨rrf, scrf⟩ mf ⟨hrrf, hscrf, hrrf_ok, hmf⟩ => by
      rw [Blocks.get_here]
      exact head_wp_ret rfl <| hQ ncand ag ni nr fl ar rrf scrf mf
        ⟨hok0.max_vars_lt, hok0.arena_cap_lt, hok0.red_cap_lt, hok0.scratch_cap_lt,
         hok0.cur_vars_le, hok0.arena_len_le, hok0.vals_len, hfl_len, har_len, hrrf, hscrf⟩
        ha hnd hrefs hsrch hnc_le (fun i hi => hrefs.symm ▸ hrrf_ok i hi) hmf)
    fun _ hJf => by
      have hskip := hJf (rr, scr) mp ⟨hrr_len, hscr_len, hrr_ok, hmp⟩
      have hmp_h := cs_view_dec ▸ (show (_ ⋆ _) mp from hmp)
      refine cs_wp_ugt64 (va := ncand) (vb := 1#64) rfl rfl (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl hskip)
      refine cs_wp_hdr (by decide) (CsHdr h ag ni nr).slice_scratch_cap hmp_h <|
        cs_wp_uge64 (va := h.scratch_cap) (vb := 1008#64) rfl rfl (fun hsc_ge => ?_)
          (fun _ => head_wp_jump rfl rfl hskip)
      refine cs_wp_hdr (by decide) (CsHdr h ag ni nr).slice_scratch_buf hmp_h <|
        cs_p2_all_loops_wp (hscr_len.symm ▸ hsc_ge) hrr_lt hhalf_eq (hrr_len.symm ▸ hnc_le)
          href_ar hrr_ok (by unfold CsHeap at hmp; exact cs_view_p2 ▸ hmp)
          fun rr5 scr4 m5 hrr5 hsc4 hrr5_ok hm5 => head_wp_jump rfl rfl <| hJf (rr5, scr4) m5
            ⟨hrr5.trans hrr_len, hsc4.trans hscr_len, hrr5_ok,
             by unfold CsHeap; exact cs_view_p2.symm ▸ hm5⟩

/-! ## 5. Small-Context Phase 1 Sub-Proofs & Main WP Soundness Proof -/

private theorem cs_body_hdr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R_hdr : Mem 64 → Prop} {m0 : Mem 64}
    {loopSub : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hm0 : (Eq (h.At hp) ⋆ R_hdr) m0)
    (hLoop : wp Γ Q X (loopSub h.arena h.values h.flags h.red_refs (h.red_cap >>> (1 : Nat))) m0) :
    wp Γ Q X (csBodyHdrAst hp loopSub) m0 :=
  cs_wp_hdr (by decide) h.slice_arena hm0 <| cs_wp_hdr (by decide) h.slice_values hm0 <|
  cs_wp_hdr (by decide) h.slice_flags hm0 <| cs_wp_hdr (by decide) h.slice_red_refs hm0 <|
  cs_wp_hdr (by decide) h.slice_red_cap hm0 <| head_wp_sext rfl (by decide) <|
  head_wp_lshr_imm (c := 1) rfl (by decide) hLoop

private theorem cs_cand_clear_sub_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arPtr p : BitVec 64} {hdr_p : BitVec 32} {Jc : Cont [i32]}
    {ar : List (BitVec 32)} {R_sub : Mem 64 → Prop} {mp : Mem 64}
    (hp_ar : p.toNat < ar.length) (hmp : (array (t := i32) arPtr ar ⋆ R_sub) mp)
    (hSet : ∀ m', (array (t := i32) arPtr
        (ar.set p.toNat (hdr_p &&& ~~~0x01000000#32)) ⋆ R_sub) m' →
      Jc (hdr_p &&& ~~~0x01000000#32, ()) m')
    (hKeep : Jc (hdr_p, ()) mp) :
    wp Γ Q X (csCandClearSubAst arPtr p hdr_p (Jc, ())) mp := by
  unfold csCandClearSubAst
  exact head_wp_and rfl rfl <| cs_wp_ne32 rfl rfl (fun _ =>
    head_wp_not_bits rfl <| head_wp_and rfl rfl <|
    cs_wp_st32 (vv := hdr_p &&& ~~~0x01000000#32) rfl rfl hp_ar hmp fun m' hm' =>
    head_wp_jump rfl rfl (hSet m' hm')) fun _ => head_wp_jump rfl rfl hKeep

private theorem cs_cand_scan_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arPtr valsPtr flPtr p : BitVec 64} {sz_p : BitVec 32} {Jbrk : Cont [.bool, i32, i32]}
    {arc : List (BitVec 32)} {vals : List (BitVec 8)} {flc : List (BitVec 32)}
    {R_scan : Mem 64 → Prop} {mc : Mem 64} (har_lt : arc.length < 2 ^ 32)
    (hlits_ok : ∀ k : BitVec 32, k.toNat < sz_p.toNat →
      ∃ hpi : p.toNat + 3 + k.toNat < arc.length,
        (arc[p.toNat + 3 + k.toNat]'hpi).toNat < vals.length ∧
        ((arc[p.toNat + 3 + k.toNat]'hpi) >>> (1 : Nat)).toNat < flc.length)
    (hmc : (array (t := i32) arPtr arc ⋆ array (t := i8) valsPtr vals ⋆
      array (t := i32) flPtr flc ⋆ R_scan) mc)
    (hBrk : ∀ (sat_b : Bool) (sc kk : BitVec 32), Jbrk (sat_b, sc, kk, ()) mc) :
    wp Γ Q X (csCandScanAst arPtr valsPtr flPtr p sz_p (Jbrk, ())) mc := by
  unfold csCandScanAst
  refine wp_while_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
    (fun s => (s.1, s.2, ())) (fun s => sz_p.toNat - s.2.toNat)
    (fun s => s.2.toNat ≤ sz_p.toNat) ?_ ?_
  · intro _ hLk; exact head_wp_jump rfl rfl <| hLk (0#32, 0#32) (Nat.zero_le _)
  · rintro _ ⟨scnt_k, k⟩ hk_le hLk
    rw [Blocks.get_here]; dsimp only
    refine cs_wp_ult32 (va := k) (vb := sz_p) rfl rfl ?_ fun _ =>
      head_wp_jump rfl rfl (hBrk false scnt_k k)
    intro hk_lt
    obtain ⟨hpi_ar, hl_vlt, hfl_lt_k⟩ := hlits_ok k hk_lt
    have hk1 : (k + 1#32).toNat = k.toNat + 1 := bv32_add1_lt hk_lt
    have hp_lt32 : p.toNat < 2 ^ 32 :=
      Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_add_right _ _))
        hpi_ar) har_lt
    have hp3_n : (p + 3#64).toNat = p.toNat + 3 := bv64_add_no_ovf hp_lt32 (by decide)
    have hidx_n : (p + 3#64 + k.setWidth 64).toNat = p.toNat + 3 + k.toNat := by
      rw [Common.bv64_add_toNat, hp3_n, Common.bv32_setWidth64_toNat]
      rw [hp3_n, Common.bv32_setWidth64_toNat]
      exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right hp_lt32 3) k.isLt) (by decide)
    let lit := arc[p.toNat + 3 + k.toNat]'hpi_ar
    refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      cs_wp_ld32 hidx_n hpi_ar (sep_1of4 ▸ hmc) <|
      wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun x => (x, ())) (fun _ => True)
        (fun _ sc' _ => by
          rw [Blocks.get_here]
          exact head_wp_zext rfl (by decide) <|
            cs_wp_ld8 (Common.bv32_setWidth64_toNat lit) hl_vlt (sep_2of4 ▸ hmc) <|
            head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
            head_wp_sext rfl (by decide) <| head_wp_cmp_sgt rfl rfl <| head_wp_jnz rfl
              (fun _ => head_wp_jump rfl rfl (hBrk true sc' k))
              (fun _ => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
                hLk (sc', k + 1#32) (hk1.symm ▸ Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self _))
                  (hk1.symm ▸ hk_lt)))
        fun _ hJs =>
          have hlsh : ((lit >>> ((1#32).toNat % 32)).setWidth 64).toNat =
              (lit >>> (1 : Nat)).toNat := Common.bv32_setWidth64_toNat _
          head_wp_lshr rfl rfl <| head_wp_zext rfl (by decide) <|
          cs_wp_ld32 hlsh hfl_lt_k (sep_3of4 ▸ hmc) <| head_wp_and rfl rfl <|
          cs_wp_ne32 rfl rfl
            (fun _ => head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJs (scnt_k + 1#32) trivial))
            (fun _ => head_wp_jump rfl rfl (hJs scnt_k trivial))

private theorem cs_cand_push_rr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {rrPtr half ncand p : BitVec 64} {sz_p sc : BitVec 32} {J41 : Cont [i64]}
    {rr : List (BitVec 32)} {R_sub : Mem 64 → Prop} {mc : Mem 64}
    (hrr_lt : rr.length < 2 ^ 32) (hhalf_le : half.toNat ≤ rr.length)
    (hmc : (array (t := i32) rrPtr rr ⋆ R_sub) mc)
    (hPush : ncand.toNat < half.toNat → (ncand + 1#64).toNat = ncand.toNat + 1 →
      ∀ m', (array (t := i32) rrPtr (rr.set ncand.toNat (p.setWidth 32)) ⋆ R_sub) m' →
        J41 (ncand + 1#64, ()) m')
    (hKeep : J41 (ncand, ()) mc) :
    wp Γ Q X (csCandPushRrAst rrPtr half ncand p sz_p sc (J41, ())) mc := by
  unfold csCandPushRrAst
  refine cs_wp_ule32 (va := sz_p) (vb := 1000#32) rfl rfl (fun _ => ?_)
    (fun _ => head_wp_jump rfl rfl hKeep)
  refine cs_wp_uge32 (va := sc) (vb := 2#32) rfl rfl (fun _ => ?_)
    (fun _ => head_wp_jump rfl rfl hKeep)
  refine cs_wp_ult64 (va := ncand) (vb := half) rfl rfl (fun hnc_lt => ?_)
    (fun _ => head_wp_jump rfl rfl hKeep)
  have hnc_rr : ncand.toNat < rr.length := Nat.lt_of_lt_of_le hnc_lt hhalf_le
  have hnc1 : (ncand + 1#64).toNat = ncand.toNat + 1 := bv64_add1_lt32 (Nat.lt_trans hnc_rr hrr_lt)
  exact head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    cs_wp_st32_raw (vv := p.setWidth 32) rfl rfl hnc_rr hmc fun m' hm' =>
    head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hPush hnc_lt hnc1 m' hm'

private theorem cs_cand_retire_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    {F_cur : List (List Nat)} {hp p : BitVec 64} {h : FullHdr} {vals : List (BitVec 8)}
    {R : Mem 64 → Prop} {refs0 : List Nat} {ncand ag ni nr : BitVec 64}
    {flc arc rr scr : List (BitVec 32)} {sz_p hdr_c : BitVec 32} {J40 : Cont [i64]} {mc : Mem 64}
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound) (hac_lt : h.arena_cap.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat) (hflc_len : flc.length = h.max_vars.toNat)
    (harc : arc.length = h.arena_cap.toNat)
    (hp_lt : p.toNat < h.arena_len.toNat) (hp32 : (p.setWidth 32).toNat = p.toNat)
    (hac : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arc)
    (hndc : ArenaVarsNodup h.arena_len.toNat arc)
    (hrefsc : arenaClauseRefs arc h.arena_len.toNat = refs0)
    (hsrchc : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs arc h.arena_len.toNat) arc)
    (hp_refc : p.toNat ∈ arenaClauseRefs arc h.arena_len.toNat)
    (hszc : arenaClauseSize arc p.toNat = sz_p.toNat) (hhc : hdr_c = arenaHdr arc p.toNat)
    (hmc : CsHeap hp h vals R ag ni nr flc arc rr scr mc)
    (hJ40 : ∀ ag' ni' nr' fl' ar' mr,
      fl'.length = h.max_vars.toNat → ar'.length = h.arena_cap.toNat →
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
      ArenaVarsNodup h.arena_len.toNat ar' →
      arenaClauseRefs ar' h.arena_len.toNat = refs0 →
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
      CsHeap hp h vals R ag' ni' nr' fl' ar' rr scr mr → J40 (ncand, ()) mr) :
    wp Γ Q X (csCandRetireAst hp h.arena ncand p sz_p hdr_c (J40, ()) (p.setWidth 32)) mc := by
  have hwf_c := hac.refs_wf p.toNat hp_refc
  have hp2_lt : p.toNat + 2 < arc.length :=
    harc.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _)
      (Nat.le_trans hwf_c.1 hal_le)
  let h_s := CsHdr h ag ni nr
  unfold csCandRetireAst
  refine head_wp_call rfl <| hMarkRem (hp, p.setWidth 32, ()) mc _ X
    ⟨h_s, arc, vals, flc, array (t := i32) h.red_refs rr ⋆ array (t := i32) h.scratch_buf scr ⋆ R,
     hmv_lt, hac_lt, hcv_le, hal_le, harc, hvals_len, hflc_len, hp32.symm ▸ hp2_lt, fun _ => ?_,
     by unfold CsHeap at hmc; exact cs_view_mark ▸ hmc, fun fl' m1 hfl'_len _ hm1 => ?_⟩
  · have har2 : (arc[p.toNat + 2]'hp2_lt).toNat = sz_p.toNat := by
      rw [← hszc]; unfold arenaClauseSize
      rw [List.getElem?_eq_getElem hp2_lt, Option.getD_some]
    change (p.setWidth 32).toNat + 3 + (arc[(p.setWidth 32).toNat + 2]?.getD 0#32).toNat ≤
      h.arena_len.toNat
    rw [hp32, List.getElem?_eq_getElem hp2_lt, Option.getD_some, har2, ← hszc]
    exact Nat.le_trans hwf_c.2.2.1 hwf_c.2.2.2.1
  · have hfl' : fl'.length = h.max_vars.toNat := hfl'_len.trans hflc_len
    have hm1' : (Eq (h_s.At hp) ⋆ (array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl' ⋆
        array (t := i32) h.arena arc ⋆ array (t := i32) h.red_refs rr ⋆
        array (t := i32) h.scratch_buf scr ⋆ R)) m1 := cs_view_dec ▸ cs_view_mark.symm ▸ hm1
    refine head_wp_call rfl <| hDec (hp, hdr_c, ()) m1 _ X ⟨h_s, _, hm1', fun m2 hm2 => ?_⟩
    let hc := decClauseCountHdr h_s hdr_c
    have hhc_eq := csHdr_dec h ag ni nr hdr_c
    have hm2_ar := cs_view_ret ▸ (hhc_eq ▸ hm2)
    have hmg := cs_mark_garb_pres (harc ▸ hal_le) hac hndc hsrchc hp_refc hhc
    have hp_arc : p.toNat < arc.length := harc.symm ▸ Nat.lt_of_lt_of_le hp_lt hal_le
    refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_or rfl rfl <|
      cs_wp_st32_raw (vv := hdr_c ||| 0x00080000#32) rfl rfl hp_arc hm2_ar fun m3 hm3 =>
      cs_wp_ag_bump sz_p (sep_2of3.symm.trans sep_1of3 ▸ hm3) fun m4 hm4 =>
      head_wp_jump rfl rfl <| hJ40 (ag + 3#64 + sz_p.setWidth 64) hc.num_irred hc.num_redundant fl'
        (arc.set p.toNat (hdr_c ||| 0x00080000#32)) m4 hfl' (by simp [harc])
        hmg.1 hmg.2.1 (hmg.2.2.1.trans hrefsc) hmg.2.2.2
        (by unfold CsHeap; exact cs_view_dec.symm ▸ cs_view_ret.symm ▸
              (sep_2of3.symm.trans sep_1of3).symm ▸ hm4)

private theorem cs_phase1_cand_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Js : Cont [i64, i64]} {ncand p : BitVec 64} {hdr_p sz_p np32 : BitVec 32} {mp : Mem 64}
    {α_cand α_hdr : Type} (CandInv : BitVec 64 → α_cand → Mem 64 → Prop)
    (HdrInv : BitVec 32 → α_hdr → Mem 64 → Prop) (st0 : α_cand)
    {clearSub : Tup Cont [[i32]] → Expr Val Cont [i64]}
    {scanSub : Tup Cont [[.bool, i32, i32]] → Expr Val Cont [i64]}
    {retireSub : BitVec 32 → Tup Cont [[i64]] → BitVec 32 → Expr Val Cont [i64]}
    {pushRrSub : BitVec 32 → Tup Cont [[i64]] → Expr Val Cont [i64]}
    (h0 : CandInv ncand st0 mp)
    (hClear : (hdr_p &&& (0x00080000#32 ||| 0x00400000#32)) = 0#32 → 3 ≤ sz_p.toNat →
      ∀ Jc : Cont [i32], (∀ hdr_c st_h mc, HdrInv hdr_c st_h mc → Jc (hdr_c, ()) mc) →
        wp Γ Q X (clearSub (Jc, ())) mp)
    (hScan : ∀ hdr_c st_h mc, HdrInv hdr_c st_h mc →
      ∀ Jbrk : Cont [.bool, i32, i32], (∀ sat_b sc kk, Jbrk (sat_b, sc, kk, ()) mc) →
        wp Γ Q X (scanSub (Jbrk, ())) mc)
    (hRetire : ∀ hdr_c st_h mc, HdrInv hdr_c st_h mc →
      ∀ J40 : Cont [i64], (∀ st' mr, CandInv ncand st' mr → J40 (ncand, ()) mr) →
        wp Γ Q X (retireSub hdr_c (J40, ()) (p.setWidth 32)) mc)
    (hPushRr : ∀ hdr_c st_h mc, HdrInv hdr_c st_h mc →
      ∀ (sc : BitVec 32) (J41 : Cont [i64]),
        (∀ nc' st' mr, CandInv nc' st' mr → J41 (nc', ()) mr) →
        wp Γ Q X (pushRrSub sc (J41, ())) mc)
    (hNextIter : ∀ ncj stj mj, CandInv ncj stj mj → Js (ncj, np32.setWidth 64, ()) mj) :
    wp Γ Q X
      (csPhase1CandAst (Js, ()) ncand p hdr_p sz_p np32 clearSub scanSub retireSub
        pushRrSub) mp := by
  unfold csPhase1CandAst
  refine head_wp_zext rfl (by decide) <|
    wp_join_state (ts := [i64, i32]) (α := BitVec 64 × BitVec 32 × α_cand)
      (fun s => (s.1, s.2.1, ())) (fun s mj => CandInv s.1 s.2.2 mj)
      (fun _ ⟨ncj, _, stj⟩ mj hmj => by
        rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hNextIter ncj stj mj hmj))
      fun _ hJp => head_wp_or rfl rfl <| head_wp_and rfl rfl <|
        cs_wp_eq32 (va := hdr_p &&& (0x00080000#32 ||| 0x00400000#32)) (vb := 0#32) rfl rfl ?_
          (fun _ => head_wp_jump rfl rfl (hJp (ncand, hdr_p, st0) mp h0))
  intro hgr0
  refine cs_wp_uge32 (va := sz_p) (vb := 3#32) rfl rfl ?_
    (fun _ => head_wp_jump rfl rfl (hJp (ncand, hdr_p, st0) mp h0))
  intro hsz3
  refine wp_join_state (ts := [i32]) (α := BitVec 32 × α_hdr)
    (fun s => (s.1, ())) (fun s mc => HdrInv s.1 s.2 mc) ?_
    fun Jc hJc => hClear hgr0 hsz3 Jc fun hdr_c st_h mc hmc => hJc (hdr_c, st_h) mc hmc
  rintro _ ⟨hdr_c, st_h⟩ mc hmc; rw [Blocks.get_here]; dsimp only
  refine wp_join_state (ts := [.bool, i32, i32]) (α := Bool × BitVec 32 × BitVec 32)
    (fun b => (b.1, b.2.1, b.2.2, ())) (fun _ ms => mc = ms) ?_
    fun Jbrk hBrk => hScan hdr_c st_h mc hmc Jbrk fun sat_b sc kk => hBrk (sat_b, sc, kk) mc rfl
  rintro _ ⟨sat_b, sc, _kk⟩ _ rfl; rw [Blocks.get_here]; dsimp only
  refine wp_join_state (ts := [i64]) (α := BitVec 64 × α_cand)
    (fun s => (s.1, ())) (fun s mr => CandInv s.1 s.2 mr)
    (fun _ ⟨nc', st'⟩ mr hC => by
      rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJp (nc', hdr_c, st') mr hC))
    fun J40 hJ40 => by
      cases sat_b
      · exact head_wp_jnz rfl (fun hf => by cases hf) fun _ =>
          wp_join_state (ts := [i64]) (α := BitVec 64 × α_cand)
            (fun s => (s.1, ())) (fun s mr => CandInv s.1 s.2 mr)
            (fun _ ⟨nc', st'⟩ mr hC => by
              rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ40 (nc', st') mr hC))
            fun J41 hJ41 => hPushRr hdr_c st_h mc hmc sc J41 fun nc' st' mr hC =>
              hJ41 (nc', st') mr hC
      · exact head_wp_jnz rfl (fun _ => head_wp_trunc rfl (by decide) <|
          hRetire hdr_c st_h mc hmc J40 fun st' mr hC => hJ40 (ncand, st') mr hC)
          (fun hf => by cases hf)

private theorem cs_phase1_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vals : List (BitVec 8)}
    {fl0 ar0 rr0 scr0 : List (BitVec 32)} {R : Mem 64 → Prop} {m0 : Mem 64}
    {candSub : Tup Cont [[i64, i64]] → BitVec 64 → BitVec 64 →
      BitVec 32 → BitVec 32 → BitVec 32 → Expr Val Cont [i64]}
    {p2Sub : BitVec 64 → Expr Val Cont [i64]}
    (hok0 : CollectSortOk h vals fl0 ar0 rr0 scr0)
    (ha0 : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar0)
    (hnd0 : ArenaVarsNodup h.arena_len.toNat ar0)
    (hsrch0 : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar0 h.arena_len.toNat) ar0)
    (hm0 : CsHeap hp h vals R h.arena_garbage h.num_irred h.num_redundant fl0 ar0 rr0 scr0 m0)
    (hCand : ∀ (Js : Cont [i64, i64]) (ncand p ag ni nr : BitVec 64)
        (flc ar rr : List (BitVec 32)) (hdr_p sz_p np32 : BitVec 32) (mp : Mem 64),
      p.toNat < h.arena_len.toNat → p.toNat < ar.length → (p.setWidth 32).toNat = p.toNat →
      p.toNat ∈ arenaClauseRefs ar h.arena_len.toNat →
      hdr_p = arenaHdr ar p.toNat → sz_p.toNat = arenaClauseSize ar p.toNat →
      CsP1Inv F_cur hp h vals (arenaClauseRefs ar0 h.arena_len.toNat) R ncand ag ni nr
        flc ar rr scr0 mp →
      (∀ ncj agj nij nrj flj arj rrj mj,
        CsP1Inv F_cur hp h vals (arenaClauseRefs ar0 h.arena_len.toNat) R ncj agj nij nrj
          flj arj rrj scr0 mj → Js (ncj, np32.setWidth 64, ()) mj) →
      wp Γ Q X (candSub (Js, ()) ncand p hdr_p sz_p np32) mp)
    (hP2 : ∀ ncand ag ni nr flc ar rr mp,
      CsP1Inv F_cur hp h vals (arenaClauseRefs ar0 h.arena_len.toNat) R ncand ag ni nr
        flc ar rr scr0 mp → wp Γ Q X (p2Sub ncand) mp) :
    wp Γ Q X (csPhase1LoopAst hp h.arena candSub p2Sub) m0 := by
  have hac_lt := hok0.arena_cap_lt; have hal_le := hok0.arena_len_le
  unfold dimacsBound at hac_lt
  let refs0 := arenaClauseRefs ar0 h.arena_len.toNat
  let P1St := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
  unfold csPhase1LoopAst
  refine wp_while_state (α := P1St) (fun s => (s.1, s.2.1, ()))
    (fun s => h.arena_len.toNat - s.2.1.toNat)
    (fun s mp => s.2.1.toNat ≤ h.arena_len.toNat ∧
      (s.2.1.toNat = h.arena_len.toNat ∨ s.2.1.toNat ∈ refs0) ∧
      CsP1Inv F_cur hp h vals refs0 R s.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1
        s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2 scr0 mp) ?_ ?_
  · intro _ hLoop
    refine head_wp_jump rfl rfl <| hLoop
      (0#64, 0#64, h.arena_garbage, h.num_irred, h.num_redundant, fl0, ar0, rr0) m0
      ⟨Nat.zero_le _, ?_, hok0.fl_len, hok0.ar_len, hok0.rr_len, hok0.scr_len,
       ha0, hnd0, rfl, hsrch0, Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _), hm0⟩
    by_cases hz : h.arena_len.toNat = 0
    · exact Or.inl hz.symm
    · exact Or.inr (arenaClauseRefs_zero_mem ha0 (Nat.pos_of_ne_zero hz))
  · rintro Js ⟨ncand, p, ag, ni, nr, flc, ar, rr⟩ mp ⟨hp_le, hp_mem, hinv⟩ hLoop
    rw [Blocks.get_here]; dsimp only
    obtain ⟨hflc_len, har_len, hrr_len, hscr_len, ha, hnd, hrefs, hsrch, hnc_le, hrr_ok, hmp⟩ :=
      hinv
    have hmp_h := cs_view_dec ▸ (show (_ ⋆ _) mp from hmp)
    refine cs_wp_hdr (by decide) (CsHdr h ag ni nr).slice_arena_len hmp_h <|
      cs_wp_ult64 (va := p) (vb := h.arena_len) rfl rfl ?_ fun _ =>
        hP2 ncand ag ni nr flc ar rr mp
          ⟨hflc_len, har_len, hrr_len, hscr_len, ha, hnd, hrefs, hsrch, hnc_le, hrr_ok, hmp⟩
    intro hp_lt
    have hp_ref : p.toNat ∈ arenaClauseRefs ar h.arena_len.toNat :=
      hrefs.symm ▸ hp_mem.resolve_left (Nat.ne_of_lt hp_lt)
    have hwf_p := ha.refs_wf p.toNat hp_ref
    have har_lt32 : ar.length < 2 ^ 32 := har_len.symm ▸ Nat.lt_trans hac_lt (by decide)
    have hp_ar : p.toNat < ar.length := har_len.symm ▸ Nat.lt_of_lt_of_le hp_lt hal_le
    have hp2_ar : p.toNat + 2 < ar.length :=
      har_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _)
        (Nat.le_trans hwf_p.1 hal_le)
    have hp2_eq : (p + 2#64).toNat = p.toNat + 2 :=
      bv64_add_no_ovf (Nat.lt_trans hp_ar har_lt32) (by decide)
    have hp32 : (p.setWidth 32).toNat = p.toNat :=
      bv64_setWidth32_toNat (Nat.lt_trans hp_ar har_lt32)
    have hnb := arenaNextOff_bounds (ar := ar) (alen := h.arena_len.toNat) (cref := p.toNat) hwf_p.1
    have hnp_mem : arenaNextOff ar h.arena_len.toNat p.toNat = h.arena_len.toNat ∨
        arenaNextOff ar h.arena_len.toNat p.toNat ∈ refs0 :=
      hrefs ▸ arenaClauseRefs_next_mem ha hp_ref
    have hnp_lt32 : arenaNextOff ar h.arena_len.toNat p.toNat < 2 ^ 32 :=
      Nat.lt_of_le_of_lt hnb.2 (Nat.lt_of_le_of_lt hal_le (har_len ▸ har_lt32))
    let h_s := CsHdr h ag ni nr
    have hmp_ar := cs_view_ar ▸ (show (_ ⋆ _) mp from hmp)
    refine cs_wp_ld32 rfl hp_ar hmp_ar <| head_wp_add rfl rfl <|
      cs_wp_ld32 hp2_eq hp2_ar hmp_ar <| head_wp_trunc rfl (by decide) <|
      head_wp_call rfl <| hNext (hp, p.setWidth 32, ()) mp _ X
        ⟨h_s, ar, _, ⟨hal_le, har_len, Nat.lt_trans hac_lt (by decide)⟩,
         by unfold CsHeap at hmp; exact cs_view_next ▸ hmp, ?_⟩
    let np32 := BitVec.ofNat 32 (arenaNextOff ar h_s.arena_len.toNat (p.setWidth 32).toNat)
    have hnp_toNat : (np32.setWidth 64).toNat = arenaNextOff ar h.arena_len.toNat p.toNat := by
      dsimp only [np32]
      rw [show h_s.arena_len = h.arena_len from rfl, hp32,
        Common.bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnp_lt32]
    have hhdr_eq : ar[p.toNat]'hp_ar = arenaHdr ar p.toNat := by
      unfold arenaHdr; rw [List.getElem?_eq_getElem hp_ar, Option.getD_some]
    have hsz_eq : (ar[p.toNat + 2]'hp2_ar).toNat = arenaClauseSize ar p.toNat := by
      unfold arenaClauseSize; rw [List.getElem?_eq_getElem hp2_ar, Option.getD_some]
    exact hCand Js ncand p ag ni nr flc ar rr _ _ np32 mp hp_lt hp_ar hp32 hp_ref hhdr_eq hsz_eq
      ⟨hflc_len, har_len, hrr_len, hscr_len, ha, hnd, hrefs, hsrch, hnc_le, hrr_ok, hmp⟩
      fun ncj agj nij nrj flj arj rrj mj hinvj =>
        hLoop (ncj, np32.setWidth 64, agj, nij, nrj, flj, arj, rrj) mj
          (hnp_toNat.symm ▸ Nat.sub_lt_sub_left
            (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
              hnb.1) hnb.2)
            (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hnb.1))
          ⟨hnp_toNat.symm ▸ hnb.2, hnp_toNat.symm ▸ hnp_mem, hinvj⟩

/-- Unframed small-footprint WP soundness proof for `kissat_forward_collect_and_sort`. -/
public theorem kissat_forward_collect_and_sort_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec) :
    ∀ a m Q X, forwardCollectAndSortSpec a m Q X →
      Func.wp Γ kissat_forward_collect_and_sort_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, F_cur, vals, fl0, ar0, rr0, scr0, R, hok0, ha0, hnd0, hsrch0, hm0, hQ⟩
  have hmv_lt := hok0.max_vars_lt; have hac_lt := hok0.arena_cap_lt; have hrc_lt := hok0.red_cap_lt
  have hcv_le := hok0.cur_vars_le; have hal_le := hok0.arena_len_le
  have hac' := hac_lt; have hrc' := hrc_lt; unfold dimacsBound at hac' hrc'
  let refs0 := arenaClauseRefs ar0 h.arena_len.toNat
  unfold Func.wp; rw [cs_body_rfl hp]
  refine cs_body_hdr_wp (cs_view_dec ▸ hm0) <|
    cs_phase1_loop_wp hNext hok0 ha0 hnd0 hsrch0 hm0 ?_
      fun ncand ag ni nr flc ar rr mp hinv => cs_phase2_wp hok0 hinv hQ
  intro Js ncand p ag ni nr flc ar rr hdr_p sz_p np32 mp hp_lt hp_ar hp32 hp_ref hhdr_eq hsz_eq
    hinv hNextIter
  obtain ⟨hflc_len, har_len, hrr_len, hscr_len, ha, hnd, hrefs, hsrch, hnc_le, hrr_ok, hmp⟩ := hinv
  have hp_refs0 : p.toNat ∈ refs0 := by dsimp only [refs0]; rwa [← hrefs]
  let CSt := BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
  let CInv : BitVec 64 → CSt → Mem 64 → Prop := fun ncj s mj =>
    CsP1Inv F_cur hp h vals refs0 R ncj s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 scr0 mj
  let HInv : BitVec 32 → List (BitVec 32) → Mem 64 → Prop := fun hdr_c arc mc =>
    arc.length = h.arena_cap.toNat ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arc ∧
    ArenaVarsNodup h.arena_len.toNat arc ∧ arenaClauseRefs arc h.arena_len.toNat = refs0 ∧
    Spec.Arena.arenaLargeSrchOk (arenaClauseRefs arc h.arena_len.toNat) arc ∧
    arenaClauseGarb arc p.toNat = false ∧ arenaClauseSize arc p.toNat = sz_p.toNat ∧
    hdr_c = arenaHdr arc p.toNat ∧ CsHeap hp h vals R ag ni nr flc arc rr scr0 mc
  refine cs_phase1_cand_wp CInv HInv (ag, ni, nr, flc, ar, rr)
    ⟨hflc_len, har_len, hrr_len, hscr_len, ha, hnd, hrefs, hsrch, hnc_le, hrr_ok, hmp⟩
    (fun hgr0 _ Jc hJc => by
      have hng : arenaClauseGarb ar p.toNat = false := by
        unfold arenaClauseGarb; rw [← hhdr_eq]
        simp only [bv32_and_garb_red_eq_zero hgr0, bne_self_eq_false]
      exact cs_cand_clear_sub_wp hp_ar (by unfold CsHeap at hmp; exact cs_view_ar ▸ hmp)
        (fun m' hm' => by
          have hcl := cs_clear_sub_pres (har_len ▸ hal_le) ha hnd hsrch hp_ref hp_ar hhdr_eq
          exact hJc _ _ m' ⟨by simp [har_len], hcl.1, hcl.2.1, hcl.2.2.1.trans hrefs, hcl.2.2.2.1,
            hcl.2.2.2.2.1.trans hng, hcl.2.2.2.2.2.1.trans hsz_eq.symm, hcl.2.2.2.2.2.2,
            by unfold CsHeap; exact cs_view_ar.symm ▸ hm'⟩)
        (hJc hdr_p ar mp ⟨har_len, ha, hnd, hrefs, hsrch, hng, hsz_eq.symm, hhdr_eq, hmp⟩))
    (fun _ arc mc ⟨harc, hac, _, hrefsc, _, hngc, hszc, _, hmc⟩ _ hBrk => by
      have hp_refc : p.toNat ∈ arenaClauseRefs arc h.arena_len.toNat := hrefsc.symm ▸ hp_refs0
      exact cs_cand_scan_wp (harc.symm ▸ Nat.lt_trans hac' (by decide)) (fun k hk => by
        have hwf_c := hac.refs_wf p.toNat hp_refc
        have hpi : p.toNat + 3 + k.toNat < arc.length :=
          harc.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hszc.symm ▸ hk) _)
            (Nat.le_trans hwf_c.2.2.1 (Nat.le_trans hwf_c.2.2.2.1 hal_le))
        have hl_lt := cs_lit_lt hac (harc ▸ hal_le) hp_refc hngc hszc hk hpi
        have hl_mv := Nat.lt_of_lt_of_le hl_lt (Nat.mul_le_mul_left 2 hcv_le)
        exact ⟨hpi, hok0.vals_len.symm ▸ hl_mv, by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
          exact hflc_len.symm ▸ Nat.div_lt_of_lt_mul hl_mv⟩)
        (by unfold CsHeap at hmc; exact cs_view_scan ▸ hmc) hBrk)
    (fun hdr_c arc mc ⟨harc, hac, hndc, hrefsc, hsrchc, _, hszc, hhc, hmc⟩ _ hJ40 =>
      cs_cand_retire_wp hMarkRem hDec hmv_lt hac_lt hcv_le hal_le hok0.vals_len hflc_len harc
        hp_lt hp32 hac hndc hrefsc hsrchc (hrefsc.symm ▸ hp_refs0) hszc hhc hmc
        fun ag' ni' nr' fl' ar' mr hfl' har' ha' hnd' hrefs' hsrch' hmr =>
          hJ40 (ag', ni', nr', fl', ar', rr) mr
            ⟨hfl', har', hrr_len, hscr_len, ha', hnd', hrefs', hsrch', hnc_le, hrr_ok, hmr⟩)
    (fun _ arc mc ⟨harc, hac, hndc, hrefsc, hsrchc, _, _, _, hmc⟩ _ _ hJ41 =>
      cs_cand_push_rr_wp (hrr_len.symm ▸ Nat.lt_trans hrc' (by decide))
        (cs_half_toNat h.red_cap ▸ hrr_len.symm ▸ Nat.div_le_self _ _)
        (by unfold CsHeap at hmc; exact cs_view_rr ▸ hmc)
        (fun hnc_lt hnc1 m' hm' => by
          rw [cs_half_toNat] at hnc_lt
          have hrr' := cs_push_rr_refs hrr_ok
            (hrr_len.symm ▸ Nat.lt_of_lt_of_le hnc_lt (Nat.div_le_self _ _)) hnc1 hp32 hp_refs0
          exact hJ41 (ncand + 1#64) (ag, ni, nr, flc, arc, rr.set ncand.toNat (p.setWidth 32)) m'
            ⟨hflc_len, harc, by simp [hrr_len], hscr_len, hac, hndc, hrefsc, hsrchc,
             hnc1.symm ▸ hnc_lt, hrr', by unfold CsHeap; exact cs_view_rr.symm ▸ hm'⟩)
        (hJ41 ncand (ag, ni, nr, flc, arc, rr) mc
          ⟨hflc_len, harc, hrr_len, hscr_len, hac, hndc, hrefsc, hsrchc, hnc_le, hrr_ok, hmc⟩))
    fun ncj ⟨agj, nij, nrj, flj, arj, rrj⟩ mj hinvj =>
      hNextIter ncj agj nij nrj flj arj rrj mj hinvj

end LeanQbe.T.Examples.Kissat.Proofs.Forward
