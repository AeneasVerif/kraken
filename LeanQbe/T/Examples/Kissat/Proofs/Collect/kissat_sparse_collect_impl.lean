/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectPostCopy
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_sparse_collect_impl`
(`Proofs.Collect.kissat_sparse_collect_impl`)

Verifies `Src.Collect.kissat_sparse_collect_impl_body` against
`Spec.Collect.sparseCollectImplSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 0. Pure `Nat`, `BitVec`, Separation, `ArrSet`, & `FC.Head` Micro-Kit -/

private theorem sci_lt_2p32 {n : Nat} (h : n < 2 ^ 29) : n < 2 ^ 32 := Nat.lt_trans h (by decide)
private theorem sci_lt_2p62 {n : Nat} (h : n < 2 ^ 29) : n < 2 ^ 62 := Nat.lt_trans h (by decide)
private theorem sci_lt_2p64 {n : Nat} (h : n < 2 ^ 29) : n < 2 ^ 64 := Nat.lt_trans h (by decide)
private theorem sci_al_lt29 {h : FullHdr} (hb : DenseHdrBounds h) : h.arena_len.toNat < 2 ^ 29 :=
  Nat.lt_of_le_of_lt hb.arena_len_le hb.arena_cap_lt
private theorem sci_ofNat64_toNat {n : Nat} (h : n < 2 ^ 29) : (BitVec.ofNat 64 n).toNat = n :=
  Nat.mod_eq_of_lt (sci_lt_2p64 h)
private theorem sci_add2_lt64 {n : Nat} (h : n < 2 ^ 29) : n + 2 < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add_right h 2) (by decide)
private theorem sci_add3_lt64 {n : Nat} (h : n < 2 ^ 29) : n + 3 < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add_right h 3) (by decide)
private theorem sci_le_add3 {a b : Nat} : a ≤ a + 3 + b :=
  Nat.le_trans (Nat.le_add_right a 3) (Nat.le_add_right _ _)
private theorem sci_lt_add3 {a : Nat} : a < a + 3 := Nat.lt_add_of_pos_right (by decide : 0 < 3)
private theorem sci_add2_lt_add3 {a : Nat} : a + 2 < a + 3 :=
  Nat.add_lt_add_left (by decide : 2 < 3) a
private theorem sci_sub_lt_sub {n a b : Nat} (hab : a < b) (hbn : b ≤ n) : n - b < n - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hab hbn) hab
private theorem sci_eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm h1 (Nat.le_of_not_lt h2)
private theorem sci_beq_eq_decide {a b : BitVec 64} : (a == b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
private theorem sci_ofNat64_self (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt x.isLt)
private theorem sci_bv32_zext64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem sci_bv64_add2_toNat {a : BitVec 64} (h : a.toNat + 2 < 2 ^ 64) :
    (a + 2#64).toNat = a.toNat + 2 := by
  rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h]
private theorem sci_bv64_add3_toNat' {a : BitVec 64} (h : a.toNat < 2 ^ 29) :
    (a + 3#64).toNat = a.toNat + 3 := by
  rw [BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl,
    Nat.mod_eq_of_lt (sci_add3_lt64 h)]
private theorem sci_bv64_add3_zext_toNat' {a : BitVec 64} {sz : BitVec 32} (ha : a.toNat < 2 ^ 29) :
    (a + 3#64 + sz.setWidth 64).toNat = a.toNat + 3 + sz.toNat := by
  have hs : a.toNat + 3 + sz.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right ha 3) sz.isLt) (by decide)
  rw [BitVec.toNat_add, sci_bv64_add3_toNat' ha, sci_bv32_zext64_toNat, Nat.mod_eq_of_lt hs]
private theorem sci_addr4 {p x : BitVec 64} {n : Nat} (hx : x.toNat = n) :
    p + x * 4#64 = p + BitVec.ofNat 64 (4 * n) :=
  congrArg (p + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hx, Nat.mul_comm])
private theorem sci_bv64_add3_toNat {n : Nat} (hn : n < 2 ^ 29) :
    (BitVec.ofNat 64 n + 3#64).toNat = n + 3 := by
  rw [BitVec.toNat_add, sci_ofNat64_toNat hn, show (3#64 : BitVec 64).toNat = 3 from rfl,
    Nat.mod_eq_of_lt (sci_add3_lt64 hn)]
private theorem sci_bv64_add3_zext_eq (gw : Nat) (sz : BitVec 32) :
    BitVec.ofNat 64 gw + 3#64 + sz.setWidth 64 = BitVec.ofNat 64 (gw + (3 + sz.toNat)) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, BitVec.toNat_add, sci_bv32_zext64_toNat,
      show (3#64 : BitVec 64).toNat = 3 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod])
private theorem sci_bv64_add1_eq (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := (BitVec.ofNat_add n 1).symm
private theorem sci_set_oom_self (h : FullHdr) : h.set_oom h.oom = h :=
  FullHdr.toBytes_inj (by
    rw [← FullHdr.set_oom_toBytes, ← FullHdr.slice_oom h, List.append_assoc,
      show (768 : Nat) = 760 + 8 from rfl, ← List.drop_drop, List.take_append_drop,
      List.take_append_drop])
private theorem sci_arenaNextOff_congr_tail {ar1 ar2 : List (BitVec 32)} {alen r : Nat}
    (hr3 : r + 3 ≤ alen) (htail : ∀ i, r ≤ i → i < alen → ar2[i]? = ar1[i]?) :
    arenaNextOff ar2 alen r = arenaNextOff ar1 alen r :=
  have hnb := arenaNextOff_bounds (ar := ar1) (alen := alen) (cref := r) hr3
  arenaNextOff_congr_block
    (htail r (Nat.le_refl _) (Nat.lt_of_lt_of_le sci_lt_add3 hr3))
    (htail (r + 2) (Nat.le_add_right _ 2) (Nat.lt_of_lt_of_le sci_add2_lt_add3 hr3))
    (fun k hk1 hk2 => htail k (Nat.le_trans sci_le_add3 hk1) (Nat.lt_of_lt_of_le hk2 hnb.2))
private theorem sci_vs_set_arena_self (vs : ArrVals) : vs.set .arena vs.arena = vs := by
  apply ArrVals.ext; intro a; by_cases ha : a = .arena
  · subst ha; rfl
  · exact ArrVals.get_set_ne vs ha vs.arena

section Sep
variable {A B C D E : Mem 64 → Prop} {m : Mem 64}
private theorem sc_sep_assoc_r (hm : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := sep_assoc A B C ▸ hm
private theorem sc_sep_reassoc4 (hm : (E ⋆ A ⋆ (B ⋆ C)) m) : (E ⋆ (A ⋆ B) ⋆ C) m := by
  rw [sep_assoc E A, ← sep_assoc A B C, ← sep_assoc E (A ⋆ B) C] at hm; exact hm
private theorem sc_sep_unreassoc4 (hm : (E ⋆ (A ⋆ B) ⋆ C) m) : (E ⋆ A ⋆ (B ⋆ C)) m := by
  rw [sep_assoc E (A ⋆ B) C, sep_assoc A B C, ← sep_assoc E A] at hm; exact hm
end Sep

private def sciArenaRest : List ArrayFieldTag := sparseCollectArrs.filter (· ≠ .arena)

private theorem sci_carve_arena {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m) :
    (array (t := i32) h.arena vs.arena ⋆ (Eq (h.At hp) ⋆ (ArrSet h sciArenaRest vs ⋆ R))) m := by
  dsimp only [sciArenaRest]
  rw [ArrSet.extract_filter (a := .arena) (by decide) sparseCollectArrs_nodup,
    arrAtom_arena, ← sep_assoc (Eq (h.At hp)), sep_comm (Eq (h.At hp)),
    sep_assoc (array (t := i32) h.arena vs.arena),
    sep_assoc (array (t := i32) h.arena vs.arena),
    sep_assoc (Eq (h.At hp))] at hm
  exact hm

private theorem sci_carve_arena_set {hp : BitVec 64} {h : FullHdr} {ar : List (BitVec 32)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs (vs.set .arena ar) ⋆ R) m) :
    (array (t := i32) h.arena ar ⋆ (Eq (h.At hp) ⋆ (ArrSet h sciArenaRest vs ⋆ R))) m := by
  have hre : ArrSet h sciArenaRest (vs.set .arena ar) = ArrSet h sciArenaRest vs :=
    ArrSet.congr_vals fun _ ha =>
      ArrVals.get_set_ne vs (of_decide_eq_true (List.mem_filter.mp ha).2) ar
  have hm1 := sci_carve_arena hm
  rwa [hre] at hm1

private theorem sci_pack_arena {hp : BitVec 64} {h : FullHdr} {ar : List (BitVec 32)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.arena ar ⋆ (Eq (h.At hp) ⋆ (ArrSet h sciArenaRest vs ⋆ R))) m) :
    (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs (vs.set .arena ar) ⋆ R) m := by
  have hre : ArrSet h sciArenaRest vs = ArrSet h sciArenaRest (vs.set .arena ar) :=
    ArrSet.congr_vals fun _ ha =>
      (ArrVals.get_set_ne vs (of_decide_eq_true (List.mem_filter.mp ha).2) ar).symm
  dsimp only [sciArenaRest] at hre hm
  rw [ArrSet.extract_filter (a := .arena) (by decide) sparseCollectArrs_nodup,
    arrAtom_arena, ← hre, ← sep_assoc (Eq (h.At hp)),
    sep_comm (Eq (h.At hp)), sep_assoc, sep_assoc]
  exact hm

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem sci_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (qAdd (Arg.var hp) (Arg.imm (BitVec.ofNat 64 off)) fun p =>
      Expr.load i64 (Arg.var p.fst) k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)

private theorem sci_ld32 {R : Mem 64 → Prop} {p idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {k : Val i32 → Expr Val Cont [i64]} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (qIdx (Arg.var p) (Arg.var idx) fun pa => Expr.load i32 (Arg.var pa.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (sci_addr4 hn) hlt hm hk

private theorem sci_ld32_add2 {R : Mem 64 → Prop} {p idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {k : Val i32 → Expr Val Cont [i64]} (hn : idx.toNat = n) (h64 : n + 2 < 2 ^ 64)
    (hlt : n + 2 < xs.length) (hm : (array (t := i32) p xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[n + 2]'hlt)) m) :
    wp Γ Q X (qAdd (Arg.var idx) (Arg.imm 2) fun p1 =>
      qIdx (Arg.var p) (Arg.var p1.fst) fun pa => Expr.load i32 (Arg.var pa.fst) k) m :=
  head_wp_add rfl rfl <|
    sci_ld32 ((sci_bv64_add2_toNat (hn.symm ▸ h64)).trans (congrArg (· + 2) hn)) hlt hm hk

private theorem sci_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem sci_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem sci_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))

private theorem sci_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem sci_jnz_and_ne0 {w mask : BitVec 32} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : (w &&& mask) ≠ 0#32 → wp Γ Q X e₁ m) (hF : (w &&& mask) = 0#32 → wp Γ Q X e₂ m) :
    wp Γ Q X (qAnd32 (Arg.var w) (Arg.imm mask) fun p =>
      qCmp32 .ne (Arg.var p.fst) (Arg.imm 0) fun c => Expr.jnz (Arg.var c.fst) e₁ e₂) m :=
  head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem sci_call_arena_next (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {hp idx : BitVec 64} {n : Nat} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]} (hb : DenseHdrBounds h)
    (hlen : ArrLensOk h sparseCollectArrs vs) (hn : idx.toNat = n) (hn32 : n < 2 ^ 32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m)
    (hk : wp Γ Q X
      (k (((BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat n)).setWidth 64), ())) m) :
    wp Γ Q X (qTrunc idx fun p_tr =>
      Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
        (Arg.var hp, Arg.var p_tr.fst, ()) fun p_nx =>
      qZext p_nx.fst k) m := by
  have htr : (idx.setWidth 32).toNat = n := by
    rw [BitVec.toNat_setWidth, hn, Nat.mod_eq_of_lt hn32]
  exact head_wp_trunc rfl (by decide) <|
    head_wp_call rfl (arenaNextSparseSpec_of_spec hNext (hp, idx.setWidth 32, ()) m _ X
      ⟨h, vs, R, ⟨hb.arena_len_le, hlen .arena (by decide), sci_lt_2p62 hb.arena_cap_lt⟩,
        hlen, hm, head_wp_zext rfl (by decide) (htr.symm ▸ hk)⟩)

/-- Fused 2-word arena header load + `kissat_arena_next` call combinator. -/
private theorem sci_ld2_next (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {hp arPtr idx : BitVec 64} {n : Nat} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {k : Val i32 → Val i32 → Tup Val [i64] → Expr Val Cont [i64]}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h sparseCollectArrs vs)
    (har : h.arena = arPtr) (hn : idx.toNat = n) (hn29 : n < 2 ^ 29)
    (h0 : n < vs.arena.length) (h2 : n + 2 < vs.arena.length)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m)
    (hk : wp Γ Q X (k (vs.arena[n]'h0) (vs.arena[n + 2]'h2)
      (((BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat n)).setWidth 64), ())) m) :
    wp Γ Q X (
      qIdx (Arg.var arPtr) (Arg.var idx) fun p1 => Expr.load i32 (Arg.var p1.fst) fun ld0 =>
      qAdd (Arg.var idx) (Arg.imm 2) fun p2 =>
      qIdx (Arg.var arPtr) (Arg.var p2.fst) fun p3 => Expr.load i32 (Arg.var p3.fst) fun ld2 =>
      qTrunc idx fun p4 =>
      Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
        (Arg.var hp, Arg.var p4.fst, ()) fun p5 =>
      qZext p5.fst (k ld0 ld2)) m :=
  sci_ld32 hn h0 (har ▸ sci_carve_arena hm) <|
  sci_ld32_add2 hn (sci_add2_lt64 hn29) h2 (har ▸ sci_carve_arena hm) <|
  sci_call_arena_next hNext hb hlen hn (sci_lt_2p32 hn29) hm hk

/-- Fused 4-branch pre-sweep validity guard combinator. -/
private theorem sci_prescan_guard {hdr sz : BitVec 32} {p np fp : BitVec 64}
    {eFail eOk : Expr Val Cont [i64]} (hFail : wp Γ Q X eFail m)
    (hOk : (hdr &&& 0x00400000#32) = 0#32 → 3 ≤ sz.toNat → p.toNat < np.toNat →
      np.toNat ≤ fp.toNat → wp Γ Q X eOk m) :
    wp Γ Q X
      (qAnd32 (Arg.var hdr) (Arg.imm 4194304) fun p_24 =>
       qCmp32 .ne (Arg.var p_24.fst) (Arg.imm 0) fun p_25 =>
       Expr.jnz (Arg.var p_25.fst) eFail
         (qCmp32 .ult (Arg.var sz) (Arg.imm 3) fun p_26 =>
          Expr.jnz (Arg.var p_26.fst) eFail
            (qCmp .ule (Arg.var np) (Arg.var p) fun p_27 =>
             Expr.jnz (Arg.var p_27.fst) eFail
               (qCmp .ugt (Arg.var np) (Arg.var fp) fun p_28 =>
                Expr.jnz (Arg.var p_28.fst) eFail eOk)))) m :=
  sci_jnz_and_ne0 (fun _ => hFail) fun h1 =>
  sci_jnz_ult (va := sz) (vb := 3#32) rfl rfl (fun _ => hFail) fun h2 =>
  sci_jnz_ule (va := np) (vb := p) rfl rfl (fun _ => hFail) fun h3 =>
  sci_jnz_ugt (va := np) (vb := fp) rfl rfl (fun _ => hFail) fun h4 => hOk h1 h2 h3 h4

/-- Fused 13-step entry combinator so the downstream `kissat_sparse_collect_impl` AST appears
once in the proof term instead of 13x. -/
private theorem sci_entry_step {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Tup Val [.bool] →
      Expr Val Cont [i64]} (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : wp Γ Q X (k h.arena h.values h.reason h.cur_vars h.arena_len h.cur_level
      ((h.cur_level == 0#64), ())) m) :
    wp Γ Q X (
      qAdd (Arg.var hp) (Arg.imm 112) fun p1 => Expr.load i64 (Arg.var p1.fst) fun ar =>
      qAdd (Arg.var hp) (Arg.imm 64) fun p2 => Expr.load i64 (Arg.var p2.fst) fun vals =>
      qAdd (Arg.var hp) (Arg.imm 88) fun p3 => Expr.load i64 (Arg.var p3.fst) fun rsns =>
      qAdd (Arg.var hp) (Arg.imm 776) fun p4 => Expr.load i64 (Arg.var p4.fst) fun cv =>
      qAdd (Arg.var hp) (Arg.imm 48) fun p5 => Expr.load i64 (Arg.var p5.fst) fun alen =>
      qAdd (Arg.var hp) (Arg.imm 160) fun p6 => Expr.load i64 (Arg.var p6.fst) fun cl =>
      qCmp .eq (Arg.var cl) (Arg.imm 0) fun at_r =>
      k ar vals rsns cv alen cl at_r) m :=
  sci_ld_hdr (by decide) (FullHdr.slice_arena h) hm <|
  sci_ld_hdr (by decide) (FullHdr.slice_values h) hm <|
  sci_ld_hdr (by decide) (FullHdr.slice_reason h) hm <|
  sci_ld_hdr (by decide) (FullHdr.slice_cur_vars h) hm <|
  sci_ld_hdr (by decide) (FullHdr.slice_arena_len h) hm <|
  sci_ld_hdr (by decide) (FullHdr.slice_cur_level h) hm <|
  head_wp_cmp_eq rfl rfl hk

end HeadKit

/-! ## 1. Pre-Sweep `PH_RSN` Clearing (`preSweep_wp`) -/

private noncomputable def preSweepClrBody (hp arPtr : Val i64)
    (Js_clr : Cont [i64]) (p_16 : Val i64) :
    Expr Val Cont [i64] :=
  qIdx (Arg.var arPtr) (Arg.var p_16) fun p_19 => Expr.load i32 (Arg.var p_19.fst) fun ld_9 =>
  qTrunc p_16 fun p_20 =>
  Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
    (Arg.var hp, Arg.var p_20.fst, ()) fun p =>
  qZext p.fst fun p =>
  Expr.group
    (fun (_ : Tup Cont [[]]) =>
      Blocks.cons (fun _ => Expr.jump Js_clr (Arg.var p.fst, ())) Blocks.nil)
    fun Js =>
  qAnd32 (Arg.var ld_9) (Arg.imm 2097152) fun p =>
  qCmp32 .ne (Arg.var p.fst) (Arg.imm 0) fun p =>
  Expr.jnz (Arg.var p.fst)
    (qIdx (Arg.var arPtr) (Arg.var p_16) fun p =>
     qNot32 (Arg.imm 2097152) fun p_21 =>
     qAnd32 (Arg.var ld_9) (Arg.var p_21.fst) fun p_22 =>
     Expr.store (Arg.var p_22.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))
    (Expr.jump Js.fst ())

private noncomputable def preSweepScanAst (hp arPtr fpVal : Val i64)
    (Js_outer : Cont [i64, i64, i64, Ty.bool]) (Js_loop : Cont [i64, i64, i64])
    (p_14 : Tup Val [i64, i64, i64]) : Expr Val Cont [i64] :=
  qCmp .ult (Arg.var p_14.fst) (Arg.var fpVal) fun p_15 =>
  Expr.jnz (Arg.var p_15.fst)
    (qAdd (Arg.var p_14.fst) (Arg.imm 3) fun p_16 =>
     qCmp .ugt (Arg.var p_16.fst) (Arg.var fpVal) fun p_17 =>
     Expr.jnz (Arg.var p_17.fst)
       (Expr.jump Js_outer (Arg.var p_14.fst, Arg.var p_14.snd.fst,
         Arg.var p_14.snd.snd.fst, Arg.imm false, ()))
       (qIdx (Arg.var arPtr) (Arg.var p_14.fst) fun p_19 =>
        Expr.load i32 (Arg.var p_19.fst) fun ld_9 =>
        qAdd (Arg.var p_14.fst) (Arg.imm 2) fun p_20 =>
        qIdx (Arg.var arPtr) (Arg.var p_20.fst) fun p_22 =>
        Expr.load i32 (Arg.var p_22.fst) fun ld =>
        qTrunc p_14.fst fun p_23 =>
        Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
          (Arg.var hp, Arg.var p_23.fst, ()) fun p =>
        qZext p.fst fun p =>
        qAnd32 (Arg.var ld_9) (Arg.imm 4194304) fun p_24 =>
        qCmp32 .ne (Arg.var p_24.fst) (Arg.imm 0) fun p_25 =>
        Expr.jnz (Arg.var p_25.fst)
          (Expr.jump Js_outer (Arg.var p_14.fst, Arg.var p_14.snd.fst,
            Arg.var p_14.snd.snd.fst, Arg.imm false, ()))
          (qCmp32 .ult (Arg.var ld) (Arg.imm 3) fun p_26 =>
           Expr.jnz (Arg.var p_26.fst)
             (Expr.jump Js_outer (Arg.var p_14.fst, Arg.var p_14.snd.fst,
               Arg.var p_14.snd.snd.fst, Arg.imm false, ()))
             (qCmp .ule (Arg.var p.fst) (Arg.var p_14.fst) fun p_27 =>
              Expr.jnz (Arg.var p_27.fst)
                (Expr.jump Js_outer (Arg.var p_14.fst, Arg.var p_14.snd.fst,
                  Arg.var p_14.snd.snd.fst, Arg.imm false, ()))
                (qCmp .ugt (Arg.var p.fst) (Arg.var fpVal) fun p_28 =>
                 Expr.jnz (Arg.var p_28.fst)
                   (Expr.jump Js_outer (Arg.var p_14.fst, Arg.var p_14.snd.fst,
                     Arg.var p_14.snd.snd.fst, Arg.imm false, ()))
                   (Expr.group
                     (fun (_ : Tup Cont [[i64, i64]]) =>
                       Blocks.cons
                         (fun p_29 =>
                           Expr.jump Js_loop (Arg.var p.fst, Arg.var p_29.fst,
                             Arg.var p_29.snd.fst, ()))
                         Blocks.nil)
                     fun Js =>
                     qAnd32 (Arg.var ld_9) (Arg.imm 524288) fun p =>
                     qCmp32 .ne (Arg.var p.fst) (Arg.imm 0) fun p =>
                     Expr.jnz (Arg.var p.fst)
                       (qAdd (Arg.var p_14.snd.snd.fst) (Arg.imm 3) fun p =>
                        qZext ld fun p_29 =>
                        qAdd (Arg.var p.fst) (Arg.var p_29.fst) fun p =>
                        Expr.jump Js.fst (Arg.var p_14.snd.fst, Arg.var p.fst, ()))
                       (qAdd (Arg.var p_14.snd.fst) (Arg.imm 1) fun p =>
                        Expr.jump Js.fst (Arg.var p.fst, Arg.var p_14.snd.snd.fst, ()))))))))
    (Expr.jump Js_outer (Arg.var p_14.fst, Arg.var p_14.snd.fst,
      Arg.var p_14.snd.snd.fst, Arg.imm true, ()))

private noncomputable def preSweepAst (hp arPtr fpVal : Val i64)
    (Js_post : Cont [i64, i64, i64]) :
    Expr Val Cont [i64] :=
  Expr.group
    (fun (_Js_2 : Tup Cont [[i64, i64, i64, Ty.bool]]) =>
      Blocks.cons
        (fun p_14 =>
          Expr.group
            (fun (_ : Tup Cont [[i64, i64, i64]]) =>
              Blocks.cons
                (fun p => Expr.jump Js_post (Arg.var p.fst, Arg.var p.snd.fst,
                  Arg.var p.snd.snd.fst, ())) Blocks.nil)
            fun Js =>
            Expr.jnz (Arg.var p_14.snd.snd.snd.fst)
              (qCmp .eq (Arg.var p_14.fst) (Arg.var fpVal) fun p_15 =>
               Expr.jnz (Arg.var p_15.fst)
                 (Expr.group
                   (fun (Js_3 : Tup Cont [[i64]]) =>
                     Blocks.cons
                       (fun p_16 => qCmp .ult (Arg.var p_16.fst) (Arg.var fpVal) fun p_17 =>
                         Expr.jnz (Arg.var p_17.fst)
                           (preSweepClrBody hp arPtr Js_3.fst p_16.fst)
                           (Expr.jump Js.fst (Arg.var fpVal, Arg.var p_14.snd.fst,
                             Arg.var p_14.snd.snd.fst, ())))
                       Blocks.nil)
                   fun Js => Expr.jump Js.fst (Arg.imm 0, ()))
                 (Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, Arg.imm 0, ())))
              (Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, Arg.imm 0, ())))
        Blocks.nil)
    fun Js =>
    Expr.group
      (fun (Js_2 : Tup Cont [[i64, i64, i64]]) =>
        Blocks.cons (fun p_14 => preSweepScanAst hp arPtr fpVal Js.fst Js_2.fst p_14) Blocks.nil)
      fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, Arg.imm 0, ())

private theorem preSweep_clr_step_wp (Γ : Env) (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hp : BitVec 64) (Q : Post [i64]) (X : XPost) (h : FullHdr) (F_cur : List (List Nat))
    (vs : ArrVals) (R : Mem 64 → Prop) (fp cp0 : Nat) (arL : List (BitVec 32)) (mC : Mem 64)
    (Js_clr : Cont [i64])
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h sparseCollectArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hfp_lt : fp < h.arena_len.toNat) (hcp_lt : cp0 < fp)
    {gw1 gw2 : Nat}
    (hc_done : PreIrredChain vs.arena h.arena_len.toNat 0 cp0 gw1)
    (hc_rem : PreIrredChain vs.arena h.arena_len.toNat cp0 fp gw2)
    (hcp_in : cp0 ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (harL_l : arL.length = h.arena_cap.toNat)
    (htailL : ∀ i, cp0 ≤ i → i < h.arena_len.toNat → arL[i]? = vs.arena[i]?)
    (hmatchL : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r < cp0 →
      arL[r]? = some (vs.arena[r]?.getD 0#32 &&& ~~~0x00200000#32) ∧
      ∀ j, r < j → j < arenaNextOff vs.arena h.arena_len.toNat r → arL[j]? = vs.arena[j]?)
    (hsentL : ∀ t < h.arena_len.toNat, vs.arena[t]? = some 0xFFFFFFFF#32 →
      arL[t]? = some 0xFFFFFFFF#32)
    (hmL : (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs (vs.set .arena arL) ⋆ R) mC)
    (hLoop : ∀ cp0' mC', fp - cp0' < fp - cp0 →
      cp0' ≤ fp ∧ PreSweepClrInv hp h vs R fp (BitVec.ofNat 64 cp0') mC' →
      Js_clr (BitVec.ofNat 64 cp0', ()) mC') :
    wp Γ Q X (preSweepClrBody hp h.arena Js_clr (BitVec.ofNat 64 cp0)) mC := by
  have hcp_lt_al : cp0 < h.arena_len.toNat := Nat.lt_trans hcp_lt hfp_lt
  have hcp_lt29 : cp0 < 2 ^ 29 := Nat.lt_trans hcp_lt_al (sci_al_lt29 hb)
  have hcp_tn : (BitVec.ofNat 64 cp0).toNat = cp0 := sci_ofNat64_toNat hcp_lt29
  have hcp0_lt : cp0 < arL.length := harL_l.symm ▸ Nat.lt_of_lt_of_le hcp_lt_al hb.arena_len_le
  have hlenL : ArrLensOk h sparseCollectArrs (vs.set .arena arL) :=
    col_arrLensOk_set hlen (a := .arena) harL_l
  have hcp3 : cp0 + 3 ≤ h.arena_len.toNat := (ha.refs_wf cp0 hcp_in).1
  let hdr := arL[cp0]'hcp0_lt
  dsimp only [preSweepClrBody]
  refine sci_ld32 hcp_tn hcp0_lt (sci_carve_arena_set hmL) <|
    sci_call_arena_next hNext hb hlenL hcp_tn (sci_lt_2p32 hcp_lt29) hmL ?_
  dsimp only
  let np64 := (BitVec.ofNat 32 (arenaNextOff arL h.arena_len.toNat cp0)).setWidth 64
  have hnb := arenaNextOff_bounds (ar := arL) (alen := h.arena_len.toNat) (cref := cp0) hcp3
  have hnp_lt32 : arenaNextOff arL h.arena_len.toNat cp0 < 2 ^ 32 :=
    sci_lt_2p32 (Nat.lt_of_le_of_lt hnb.2 (sci_al_lt29 hb))
  have hnp64_tn : np64.toNat = arenaNextOff arL h.arena_len.toNat cp0 := by
    dsimp only [np64]
    rw [sci_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnp_lt32]
  have hnp_rng : cp0 < np64.toNat ∧ np64.toNat ≤ fp := by
    cases hc_rem with
    | empty => exact absurd hcp_lt (Nat.lt_irrefl _)
    | @step _ _ _ _ _ _ hp_np hfit _ =>
      rw [hnp64_tn, sci_arenaNextOff_congr_tail hcp3 htailL]; exact ⟨hp_np, hfit⟩
  refine wp_join_state (fun _ : List (BitVec 32) => PUnit.unit)
    (fun ar' m' =>
      ar' = (if (hdr &&& 0x00200000#32) ≠ 0#32 then
        arL.set cp0 (hdr &&& ~~~0x00200000#32) else arL) ∧
      (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs (vs.set .arena ar') ⋆ R) m') ?_ ?_
  · intro _ ar' m' hm_ar'
    refine head_wp_jump rfl rfl ?_
    have hstep := preSweep_clr_step hb ha hfp_lt (cp := BitVec.ofNat 64 cp0) (np0 := np64)
      (hcp_tn.symm ▸ hcp_lt) (hcp_tn.symm ▸ hc_done) (hcp_tn.symm ▸ hc_rem)
      (hcp_tn.symm ▸ hcp_in) harL_l (fun i hi1 hi2 => htailL i (hcp_tn ▸ hi1) hi2)
      (fun r hr hrc => hmatchL r hr (hcp_tn ▸ hrc)) hsentL
      (hdr := hdr) (by simp only [hcp_tn]; rfl) (hcp_tn.symm ▸ hnp64_tn)
      ar' (hcp_tn.symm ▸ hm_ar'.1) hm_ar'.2
    have hnp_bv : BitVec.ofNat 64 np64.toNat = np64 := sci_ofNat64_self np64
    dsimp only [vals, Arg.val]; change Js_clr (np64, ()) m'; rw [← hnp_bv]
    exact hLoop np64.toNat m' (sci_sub_lt_sub hnp_rng.1 hnp_rng.2)
      ⟨hnp_rng.2, hnp_bv.symm ▸ hstep⟩
  · intro Jc hJc
    refine sci_jnz_and_ne0 (w := hdr) (mask := 0x00200000#32) (fun hrsn_ne => ?_) (fun hrsn_0 => ?_)
    · refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_not_bits rfl <|
        head_wp_and rfl rfl <| wp_store_array (t := i32) (by decide) (sci_addr4 hcp_tn)
          hcp0_lt (sci_carve_arena_set hmL) fun m' hm' =>
        head_wp_jump rfl rfl (hJc (arL.set cp0 (hdr &&& ~~~0x00200000#32)) m'
          ⟨(ite_eq_left hrsn_ne).symm, sci_pack_arena hm'⟩)
    · exact head_wp_jump rfl rfl (hJc arL mC ⟨(ite_eq_right (fun hc => hc hrsn_0)).symm, hmL⟩)

private theorem preSweep_scan_step_wp (Γ : Env) (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hp : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost) (h : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop) (p cnt gw : Nat)
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h sparseCollectArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hfp_lt : h.first_reducible.toNat < h.arena_len.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m)
    (B : Cont [i64, i64, i64, Ty.bool]) (L : Cont [i64, i64, i64])
    (hB : ∀ (bst : Nat × Nat × Nat × Bool) (m'' : Mem 64),
      m'' = m ∧ bst.1 ≤ h.first_reducible.toNat ∧
        (bst.2.2.2 = true → PreIrredChain vs.arena h.arena_len.toNat 0 bst.1 bst.2.2.1) →
      B (BitVec.ofNat 64 bst.1, BitVec.ofNat 64 bst.2.1, BitVec.ofNat 64 bst.2.2.1,
        bst.2.2.2, ()) m'')
    (hL : ∀ (st' : Nat × Nat × Nat) (m'' : Mem 64),
      h.first_reducible.toNat - st'.1 < h.first_reducible.toNat - p →
      m'' = m ∧ st'.1 ≤ h.first_reducible.toNat ∧ st'.2.1 ≤ st'.1 ∧
        PreIrredChain vs.arena h.arena_len.toNat 0 st'.1 st'.2.2 ∧
        (st'.1 < h.first_reducible.toNat → st'.1 ∈ arenaClauseRefs vs.arena h.arena_len.toNat) →
      L (BitVec.ofNat 64 st'.1, BitVec.ofNat 64 st'.2.1, BitVec.ofNat 64 st'.2.2, ()) m'')
    (hp_le : p ≤ h.first_reducible.toNat) (hcnt_le : cnt ≤ p)
    (hc_done : PreIrredChain vs.arena h.arena_len.toNat 0 p gw)
    (hp_mem : p < h.first_reducible.toNat → p ∈ arenaClauseRefs vs.arena h.arena_len.toNat) :
    wp Γ Q X (preSweepScanAst hp h.arena h.first_reducible B L
      (BitVec.ofNat 64 p, BitVec.ofNat 64 cnt, BitVec.ofNat 64 gw, ())) m := by
  unfold preSweepScanAst
  let fp := h.first_reducible.toNat
  have hfp_lt29 : fp < 2 ^ 29 := Nat.lt_trans hfp_lt (sci_al_lt29 hb)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hp_lt29 : p < 2 ^ 29 := Nat.lt_of_le_of_lt hp_le hfp_lt29
  have hp_tn : (BitVec.ofNat 64 p).toNat = p := sci_ofNat64_toNat hp_lt29
  have hfail : wp Γ Q X (Expr.jump B (Arg.var (BitVec.ofNat 64 p),
      Arg.var (BitVec.ofNat 64 cnt), Arg.var (BitVec.ofNat 64 gw), Arg.imm false, ())) m :=
    head_wp_jump rfl rfl (hB (p, cnt, gw, false) m
      ⟨rfl, hp_le, fun h => absurd h Bool.false_ne_true⟩)
  refine sci_jnz_ult (va := BitVec.ofNat 64 p) (vb := h.first_reducible) rfl rfl
    (fun hp_lt_bv => ?_)
    (fun _ => head_wp_jump rfl rfl (hB (p, cnt, gw, true) m ⟨rfl, hp_le, fun _ => hc_done⟩))
  have hp_lt : p < fp := hp_tn ▸ hp_lt_bv
  refine head_wp_add rfl rfl <|
    sci_jnz_ugt (va := BitVec.ofNat 64 p + 3#64) (vb := h.first_reducible) rfl rfl
      (fun _ => hfail) (fun hp3_bv => ?_)
  have hp3 : p + 3 ≤ fp := sci_bv64_add3_toNat hp_lt29 ▸ hp3_bv
  have hp0_lt : p < vs.arena.length :=
    har_len.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_trans hp_lt hfp_lt) hb.arena_len_le
  have hp2_lt : p + 2 < vs.arena.length :=
    har_len.symm ▸ Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le sci_add2_lt_add3 (Nat.le_trans hp3 (Nat.le_of_lt hfp_lt)))
      hb.arena_len_le
  let hdr := vs.arena[p]'hp0_lt
  let sz := vs.arena[p + 2]'hp2_lt
  refine sci_ld2_next hNext hb hlen rfl hp_tn hp_lt29 hp0_lt hp2_lt hm ?_
  dsimp only
  let np64 := (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat p)).setWidth 64
  have hnb := arenaNextOff_bounds (ar := vs.arena) (alen := h.arena_len.toNat) (cref := p)
    (Nat.le_trans hp3 (Nat.le_of_lt hfp_lt))
  have hnp_lt32 : arenaNextOff vs.arena h.arena_len.toNat p < 2 ^ 32 :=
    sci_lt_2p32 (Nat.lt_of_le_of_lt hnb.2 (sci_al_lt29 hb))
  have hnp64_tn : np64.toNat = arenaNextOff vs.arena h.arena_len.toNat p := by
    dsimp only [np64]
    rw [sci_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnp_lt32]
  refine sci_prescan_guard hfail fun hred hsz3 hnp_gt_bv hnp_le => ?_
  have hnp_gt : p < np64.toNat := hp_tn ▸ hnp_gt_bv
  have hnp_mem : np64.toNat < fp → np64.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
    fun hlt => by
      rw [hnp64_tn] at hlt ⊢
      exact (arenaClauseRefs_next_mem hw.arena (hp_mem hp_lt)).resolve_left
        (Nat.ne_of_lt (Nat.lt_trans hlt hfp_lt))
  have hnp_bv : BitVec.ofNat 64 np64.toNat = np64 := sci_ofNat64_self np64
  have hp3np : p + 3 ≤ np64.toNat := by
    have h1 := (pre_arenaNextOff_lt_props (ar := vs.arena) (p := p)
      (hi := h.arena_len.toNat) (alen := h.arena_len.toNat)
      (Nat.le_trans hp3 (Nat.le_of_lt hfp_lt)) (Nat.le_refl _)
      (hnp64_tn ▸ Nat.lt_of_le_of_lt hnp_le hfp_lt)).1
    exact Nat.le_trans (Nat.le_add_right (p + 3) _) (hnp64_tn.symm ▸ h1)
  refine wp_join_state
    (fun u : Nat × Nat => (BitVec.ofNat 64 u.1, BitVec.ofNat 64 u.2, ()))
    (fun u m' => m' = m ∧ u.1 ≤ np64.toNat ∧
      PreIrredChain vs.arena h.arena_len.toNat 0 np64.toNat u.2) ?_ ?_
  · intro _ u m' hu
    refine head_wp_jump rfl rfl ?_
    dsimp only [vals, Arg.val]
    change L (np64, BitVec.ofNat 64 u.1, BitVec.ofNat 64 u.2, ()) m'
    rw [← hnp_bv]
    exact hL (np64.toNat, u.1, u.2) m' (sci_sub_lt_sub hnp_gt hnp_le)
      ⟨hu.1, hnp_le, hu.2.1, hu.2.2, hnp_mem⟩
  · intro Jt hJt
    have hhdr_e : vs.arena[p]?.getD 0#32 = hdr := by
      rw [List.getElem?_eq_getElem hp0_lt, Option.getD_some]
    have hsz_e : (vs.arena[p + 2]?.getD 0#32).toNat = sz.toNat := by
      rw [List.getElem?_eq_getElem hp2_lt, Option.getD_some]
    refine sci_jnz_and_ne0 (w := hdr) (mask := 0x00080000#32) (fun hgb => ?_) (fun hngb => ?_)
    · refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_jump rfl rfl ?_
      dsimp only [vals, Arg.val]
      change Jt (BitVec.ofNat 64 cnt, BitVec.ofNat 64 gw + 3#64 + sz.setWidth 64, ()) m
      rw [sci_bv64_add3_zext_eq]
      refine hJt (cnt, gw + (3 + sz.toNat)) m
        ⟨rfl, Nat.le_trans hcnt_le (Nat.le_of_lt hnp_gt), ?_⟩
      refine hc_done.snoc_gw hp3np (hhdr_e.symm ▸ hred) (hsz_e.symm ▸ hsz3) hnp_gt
        hnp64_tn.symm ?_
      rw [hhdr_e, ite_eq_left hgb, hsz_e]
    · refine head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
      dsimp only [vals, Arg.val]
      change Jt (BitVec.ofNat 64 cnt + 1#64, BitVec.ofNat 64 gw, ()) m
      rw [sci_bv64_add1_eq]
      refine hJt (cnt + 1, gw) m
        ⟨rfl, Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hcnt_le hnp_gt), ?_⟩
      refine hc_done.snoc_gw hp3np (hhdr_e.symm ▸ hred) (hsz_e.symm ▸ hsz3) hnp_gt
        hnp64_tn.symm ?_
      rw [hhdr_e, ite_eq_right (fun hc => hc hngb), Nat.add_zero]

private theorem preSweep_wp (Γ : Env) (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hp : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop)
    (use_first_red : Bool)
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h sparseCollectArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hcond : use_first_red = true ∨ 0 < h.cur_level.toNat)
    (hdwl0 : DenseWatchLargeOk h vs) (hrmk0 : 0 < h.cur_level.toNat → CollectReasonsMarked h vs)
    (hfp_pos : 0 < h.first_reducible.toNat) (hfp_lt : h.first_reducible.toNat < h.arena_len.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m)
    (Js_post : Cont [i64, i64, i64])
    (hJp : ∀ p mP, PreSweepJoinInv hp F0 F_cur h vs R use_first_red p mP →
      Js_post (BitVec.ofNat 64 p.1, BitVec.ofNat 64 p.2.1, BitVec.ofNat 64 p.2.2, ()) mP) :
    wp Γ Q X (preSweepAst hp h.arena h.first_reducible Js_post) m := by
  unfold preSweepAst
  let fp := h.first_reducible.toNat
  have hfp_lt29 : fp < 2 ^ 29 := Nat.lt_trans hfp_lt (sci_al_lt29 hb)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hvs_id : vs.set .arena vs.arena = vs := sci_vs_set_arena_self vs
  have hfp64 : BitVec.ofNat 64 fp = h.first_reducible :=
    BitVec.eq_of_toNat_eq (sci_ofNat64_toNat hfp_lt29)
  have hzero_ok := preSweep_zero_ok (use_first_red := use_first_red) hb hlen hw hnd hrmk0 hm
  refine wp_while_break_state
    (fun s : Nat × Nat × Nat × Bool =>
      (BitVec.ofNat 64 s.1, BitVec.ofNat 64 s.2.1, BitVec.ofNat 64 s.2.2.1, s.2.2.2, PUnit.unit))
    (fun s mB =>
      mB = m ∧ s.1 ≤ fp ∧
      (s.2.2.2 = true → PreIrredChain vs.arena h.arena_len.toNat 0 s.1 s.2.2.1))
    (fun s : Nat × Nat × Nat =>
      (BitVec.ofNat 64 s.1, BitVec.ofNat 64 s.2.1, BitVec.ofNat 64 s.2.2, PUnit.unit))
    (fun s => fp - s.1)
    (fun s mL =>
      mL = m ∧ s.1 ≤ fp ∧ s.2.1 ≤ s.1 ∧ PreIrredChain vs.arena h.arena_len.toNat 0 s.1 s.2.2 ∧
      (s.1 < fp → s.1 ∈ arenaClauseRefs vs.arena h.arena_len.toNat))
    ?_ ?_ ?_
  · intro B s mB hBinv
    have hmB : mB = m := hBinv.1; subst mB
    let p := s.1; let cnt := s.2.1; let gw := s.2.2.1; let ok := s.2.2.2
    refine wp_join_state
      (fun u : Nat × Nat × Nat =>
        (BitVec.ofNat 64 u.1, BitVec.ofNat 64 u.2.1, BitVec.ofNat 64 u.2.2, PUnit.unit))
      (PreSweepJoinInv hp F0 F_cur h vs R use_first_red)
      (fun _ st mP hP => head_wp_jump rfl rfl (hJp st mP hP)) ?_
    intro Js hJs
    refine head_wp_jnz (vc := ok) rfl
      (fun hok_t => sci_jnz_eq (va := BitVec.ofNat 64 p) (vb := h.first_reducible) rfl rfl
        (fun hp_eq_bv => ?_) (fun _ => head_wp_jump rfl rfl (hJs (0, 0, 0) m hzero_ok)))
      (fun _ => head_wp_jump rfl rfl (hJs (0, 0, 0) m hzero_ok))
    have hp_eq : p = fp :=
      (sci_ofNat64_toNat (Nat.lt_of_le_of_lt hBinv.2.1 hfp_lt29)).symm.trans
        (congrArg BitVec.toNat hp_eq_bv)
    have hcl_fp : PreIrredChain vs.arena h.arena_len.toNat 0 fp gw := hp_eq ▸ hBinv.2.2 hok_t
    have hgw_fp : gw ≤ fp := Nat.sub_zero fp ▸ hcl_fp.gw_le hfp_lt
    refine wp_while_state (fun cp0 : Nat => (BitVec.ofNat 64 cp0, PUnit.unit))
      (fun cp0 => fp - cp0)
      (fun cp0 mC => cp0 ≤ fp ∧ PreSweepClrInv hp h vs R fp (BitVec.ofNat 64 cp0) mC) ?_ ?_
    · intro JL hLoop
      have hcl0_in : 0 ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
        arenaClauseRefs_zero_mem hw.arena (Nat.lt_trans hfp_pos hfp_lt)
      exact head_wp_jump rfl rfl (hLoop 0 m ⟨Nat.zero_le _, Nat.zero_le _, ⟨0, .empty⟩,
        ⟨gw, hcl_fp⟩, fun _ => hcl0_in, vs.arena, har_len, fun _ _ _ => rfl,
        fun _ _ hr0 => absurd hr0 (Nat.not_lt_zero _), fun _ _ ht => ht, hvs_id.symm ▸ hm⟩)
    · intro JL cp0 mC hC hLoop
      have hcp_le0 := hC.1
      have hcp_toNat : (BitVec.ofNat 64 cp0).toNat = cp0 :=
        sci_ofNat64_toNat (Nat.lt_of_le_of_lt hcp_le0 hfp_lt29)
      rcases hC.2.2.1 with ⟨_, hc_done⟩
      rcases hC.2.2.2.1 with ⟨_, hc_rem⟩
      rcases hC.2.2.2.2.2 with ⟨arL, hA⟩
      have hcp_in := hC.2.2.2.2.1
      have htailL := hA.2.1; have hmatchL := hA.2.2.1
      rw [hcp_toNat] at hc_done hc_rem hcp_in htailL hmatchL
      refine sci_jnz_ult (va := BitVec.ofNat 64 cp0) (vb := h.first_reducible) rfl rfl
        (fun hlt => ?_) (fun hge => ?_)
      · have hcp_lt : cp0 < fp := hcp_toNat ▸ hlt
        exact preSweep_clr_step_wp Γ hNext hp Q X h F_cur vs R fp cp0 arL mC JL
          hb hlen hw.arena hfp_lt hcp_lt hc_done hc_rem (hcp_in hcp_lt) hA.1
          htailL hmatchL hA.2.2.2.1 hA.2.2.2.2 hLoop
      · have hcp_eq : cp0 = fp := sci_eq_of_le_not_lt hcp_le0 (Nat.not_lt.mpr (hcp_toNat ▸ hge))
        subst hcp_eq
        have hpx := pre_irred_prefix_ok hb hlen hw hnd hfp_pos hfp_lt hcl_fp hA.1
          htailL hmatchL hA.2.2.2.1
        have hpx1 := hpx.2.2
        refine head_wp_jump rfl rfl ?_
        dsimp only [vals, Arg.val]; rw [← hfp64]
        exact hJs (fp, cnt, gw) mC ⟨Nat.le_of_lt hfp_lt, hgw_fp,
          fun _ => ⟨hcond, hfp_lt⟩, arL, hA.1, fun _ => hpx.1, hpx1.1, hpx1.2.1,
          hpx1.2.2.1, hpx1.2.2.2.1, fun _ => hpx1.2.2.2.2.2 hdwl0, hpx1.2.2.2.2.1, hA.2.2.2.2⟩
  · intro B L s mL hB hL hLinv
    have hmL : mL = m := hLinv.1; subst mL
    exact preSweep_scan_step_wp Γ hNext hp m Q X h F0 F_cur vs R s.1 s.2.1 s.2.2 hb hlen hw hfp_lt
      hm B L hB hL hLinv.2.1 hLinv.2.2.1 hLinv.2.2.2.1 hLinv.2.2.2.2
  · intro B L _ hL
    exact head_wp_jump rfl rfl (hL (0, 0, 0) m ⟨rfl, Nat.zero_le _, Nat.le_refl _, .empty,
      fun _ => arenaClauseRefs_zero_mem hw.arena (Nat.lt_trans hfp_pos hfp_lt)⟩)

/-! ## 2. Modular Balanced Invariant Bundles, Pure Helpers & AST (`sweepLoopAst`) -/

private theorem fullHdr_eq_of_sep {hp : BitVec 64} {h1 h2 : FullHdr}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm1 : (Eq (h1.At hp) ⋆ R1) m) (hm2 : (Eq (h2.At hp) ⋆ R2) m) :
    h1 = h2 := by
  have hb1 := loadBytes_sep_At (by rw [FullHdr.toBytes_length]; decide) hm1
  have hb2 := loadBytes_sep_At (by rw [FullHdr.toBytes_length]; decide) hm2
  rw [FullHdr.toBytes_length] at hb1 hb2
  exact FullHdr.toBytes_inj (Option.some.inj (hb1.symm.trans hb2))

private def SciPreHdr (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 hPre : FullHdr)
    (vsPre : ArrVals) (start pre_garb : Nat) (use_first_red : Bool) : Prop :=
  ((DenseHdrBounds h0 ∧ pre_garb ≤ start) ∧
   ((use_first_red = false → h0.cur_level = 0#64 → pre_garb = 0) ∧ h0.dense_mode = 0#64)) ∧
  ((CoreWitnessInv F0 F_cur hPre vsPre ∧ hPre.cur_vars = h0.cur_vars) ∧
   (hPre.arena_len = h0.arena_len ∧ hPre.cur_level = h0.cur_level))

private def SciPreArr (h0 hPre : FullHdr) (vs0 vsPre : ArrVals) (start : Nat) : Prop :=
  ((hPre.inconsistent = h0.inconsistent ∧ vsPre.frame_trail = vs0.frame_trail) ∧
   ((0 < h0.cur_level.toNat → vsPre.values = vs0.values ∧ vsPre.level = vs0.level ∧
       vsPre.trail = vs0.trail ∧ vsPre.trail_pos = vs0.trail_pos ∧
       hPre.trail_end = h0.trail_end) ∧
    hPre.trail_end.toNat ≤ vsPre.trail.length)) ∧
  ((vsPre.arena.length = h0.arena_cap.toNat ∧ ArenaVarsNodup h0.arena_len.toNat vsPre.arena) ∧
   ((∀ a, a ≠ .arena → vsPre a = vs0 a) ∧
    (0 < hPre.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      let v := (vsPre.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vsPre.reason[v]?.getD 0xFFFFFFFF#32
      0 < (vsPre.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
      start ≤ rsn.toNat → (arenaHdr vsPre.arena rsn.toNat &&& 0x00200000#32) ≠ 0#32)))

private def SciPreCtx (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 hPre : FullHdr)
    (vs0 vsPre : ArrVals) (start pre_garb : Nat) (use_first_red : Bool) : Prop :=
  SciPreHdr F0 F_cur h0 hPre vsPre start pre_garb use_first_red ∧ SciPreArr h0 hPre vs0 vsPre start

private def SciLoopCore (F_cur : List (List Nat)) (h0 hL : FullHdr) (vs0 vsL : ArrVals)
    (start : Nat) (src dst first_red : BitVec 64) (at_root has_iar : Bool) : Prop :=
  ((start ≤ dst.toNat ∧ dst.toNat ≤ src.toNat) ∧
   ((has_iar = true → first_red ≠ 0xFFFFFFFF#64) ∧ DenseHdrBounds hL)) ∧
  ((ArrLensOk hL sparseCollectArrs vsL ∧ SweepHdrRel h0 hL vs0 vsL) ∧
   (at_root = decide (hL.cur_level = 0#64) ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsL.arena))

private def SciLoopWatch (F_cur : List (List Nat)) (h0 hL : FullHdr) (vsPre vsL : ArrVals)
    (start : Nat) (src dst : BitVec 64) : Prop :=
  (CompactRangeOk F_cur h0.cur_vars.toNat start start vsL.arena ∧
   WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk) ∧
  ((∀ l < 2 * hL.cur_vars.toNat, WatchSliceLtOk start F_cur hL.cur_vars.toNat
      hL.arena_len.toNat vsL.arena vsL.watch_stk l (watchOff vsL.watch_vec l)
      (watchSize vsL.watch_vec l)) ∧
   (∀ l < 2 * h0.cur_vars.toNat,
     Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
       h0.cur_vars.toNat l
       (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
         (watchSize vsL.watch_vec l)))) ∧
  ((start < dst.toNat → start ∈ arenaClauseRefs vsL.arena dst.toNat) ∧
   (∀ i, src.toNat ≤ i → i < h0.arena_len.toNat → vsL.arena[i]? = vsPre.arena[i]?))

private def SciLoopWitness (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 hPre hL : FullHdr)
    (vs0 vsPre vsL : ArrVals) (start rwL : Nat) (src dst first_red : BitVec 64)
    (new_unit : Bool) : Prop :=
  (SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
     vsPre.trail vsL.reason vsL.arena vsL.values hL.cur_level.toNat first_red ∧
   (hL.cur_level = 0#64 →
     CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsL ∧
     (new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hL.trail_end.toNat) ∧
       ∃ l < 2 * hL.cur_vars.toNat, vsL.values[l]?.getD 0#8 = 1#8 ∧
         (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)))) ∧
  ((new_unit = true → hL.cur_level = 0#64) ∧
   (0 < hL.cur_level.toNat → new_unit = false ∧ hL.cur_level = h0.cur_level ∧
     vsL.values = vs0.values ∧ vsL.level = vs0.level ∧ vsL.trail = vs0.trail ∧
     vsL.trail_pos = vs0.trail_pos ∧ hL.trail_end = h0.trail_end ∧
     hL.unflushed = h0.unflushed ∧
     SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat src.toNat dst.toNat
       vsPre.trail vsPre.reason vsPre.arena vsL.reason vsL.arena vsPre.level vsPre.values))

private def SciLoopState (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 hPre hL : FullHdr)
    (vs0 vsPre vsL : ArrVals) (start rwL : Nat) (src dst first_red : BitVec 64)
    (at_root has_iar new_unit : Bool) : Prop :=
  SciLoopCore F_cur h0 hL vs0 vsL start src dst first_red at_root has_iar ∧
  SciLoopWatch F_cur h0 hL vsPre vsL start src dst ∧
  SciLoopWitness F0 F_cur h0 hPre hL vs0 vsPre vsL start rwL src dst first_red new_unit

private def SciSweepPos (F_cur : List (List Nat)) (src dst : BitVec 64) (old_sz : BitVec 32)
    (r : BitVec 64) (h h' : FullHdr) (vs vs' : ArrVals) : Prop :=
  0 < h'.cur_level.toNat →
  h'.cur_level = h.cur_level ∧ vs'.values = vs.values ∧ vs'.level = vs.level ∧
  vs'.trail = vs.trail ∧ vs'.trail_pos = vs.trail_pos ∧
  vs'.frame_trail = vs.frame_trail ∧ h'.trail_end = h.trail_end ∧
  h'.unflushed = h.unflushed ∧ r ≠ 1#64 ∧ r ≠ 0xFFFFFFFE#64 ∧ r ≠ 0xFFFFFFFD#64 ∧
  (r = 0xFFFFFFFF#64 →
    (vs'.reason = vs.reason ∧
      ((vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∨
        ∃ j < old_sz.toNat,
          let lit := vs.arena[src.toNat + 3 + j]?.getD 0#32
          lit.toNat / 2 < h.cur_vars.toNat ∧
          (vs.level[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
          vs.values[lit.toNat]?.getD 0#8 = 1#8)) ∨
    (let l0 := vs'.arena[dst.toNat + 3]?.getD 0#32
     let l1 := vs'.arena[dst.toNat + 4]?.getD 0#32
     let lits0 := ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat
     l0.toNat < 2 * h.cur_vars.toNat ∧ l1.toNat < 2 * h.cur_vars.toNat ∧
     List.Sublist [l0.toNat, l1.toNat] lits0 ∧ l0.toNat ∈ lits0 ∧ l1.toNat ∈ lits0 ∧
     (∀ l ∈ lits0, l = l0.toNat ∨ l = l1.toNat ∨
       (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
         vs.values[l]?.getD 0#8 = 0xFF#8)) ∧
     (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]) ∧
     vs'.reason =
       (if (vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 then vs.reason
        else if l0.toNat / 2 < h.cur_vars.toNat ∧
            (vs.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
          vs.reason.set (l0.toNat / 2) ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
        else if l1.toNat / 2 < h.cur_vars.toNat ∧
            (vs.reason[l1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
          vs.reason.set (l1.toNat / 2) ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
        else vs.reason)))

private def SciSweepCore (F0 : CNF Nat) (F_cur : List (List Nat)) (src dst : BitVec 64)
    (old_sz : BitVec 32) (r : BitVec 64) (h h' : FullHdr) (vs vs' : ArrVals) : Prop :=
  ((CollectSweepHdrFrame h h' ∧ DenseHdrBounds h') ∧
   (ArrLensOk h' sparseCollectArrs vs' ∧ (∀ a, a ∉ collectSweepClauseArrs → vs' a = vs a))) ∧
  (((∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i → vs'.arena[i]? = vs.arena[i]?) ∧
    SweepClauseCoreInv F0 F_cur dst.toNat h' vs') ∧
   (h'.cur_level.toNat ≤ h.cur_level.toNat ∧ SciSweepPos F_cur src dst old_sz r h h' vs vs'))

private def SciSweepExit (F0 : CNF Nat) (old_sz : BitVec 32) (r : BitVec 64) (h h' : FullHdr)
    (vs vs' : ArrVals) : Prop :=
  (((h.cur_level = 0#64 → h.trail_end.toNat ≤ h'.trail_end.toNat) ∧
    (r = 0xFFFFFFFE#64 ∨ r = 0xFFFFFFFD#64 ∨ r = 1#64 ∨ r = 0xFFFFFFFF#64 ∨
      (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat))) ∧
   ((r = 0xFFFFFFFE#64 → h'.cur_level = 0#64 ∧ F0.Unsat) ∧
    (r = 0xFFFFFFFD#64 → h'.cur_level = 0#64 ∧ h'.oom = 1#64))) ∧
  (((r ≠ 0xFFFFFFFD#64 → h'.oom = h.oom) ∧
    (r = 1#64 → h'.cur_level = 0#64 ∧
      (h.cur_level = 0#64 → h.trail_end.toNat < h'.trail_end.toNat))) ∧
   ((h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
       vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) ∧
    (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
      vs'.values[l]?.getD 0#8 = 1#8 ∧
      (h.cur_level = 0#64 → vs.values[l]?.getD 0#8 = 0#8))))

private def SciSweepCopy (F_cur : List (List Nat)) (src dst : BitVec 64) (old_sz : BitVec 32)
    (r : BitVec 64) (h h' : FullHdr) (vs vs' : ArrVals) : Prop :=
  (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat →
    h' = h ∧ (∀ a, a ≠ .arena → vs' a = vs a) ∧
    (∀ j < r.toNat, (vs'.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
    List.Sublist (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat)
      (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
    (∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
      l ∈ ((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat ∨
      (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
        vs.values[l]?.getD 0#8 = 0xFF#8)) ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat))) ∧
  (∀ l < 2 * h'.cur_vars.toNat,
    Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
      (watchSize vs'.watch_vec l) =
    Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
      (watchSize vs.watch_vec l))

private def SciSweepPost (F0 : CNF Nat) (F_cur : List (List Nat)) (src dst : BitVec 64)
    (old_sz : BitVec 32) (r : BitVec 64) (h h' : FullHdr) (vs vs' : ArrVals) : Prop :=
  SciSweepCore F0 F_cur src dst old_sz r h h' vs vs' ∧
  SciSweepExit F0 old_sz r h h' vs vs' ∧
  SciSweepCopy F_cur src dst old_sz r h h' vs vs'

private noncomputable def sweepLoopClauseRestAst (hp arPtr valsPtr rsnsPtr cv : Val i64)
    (at_root : Val Ty.bool) (src dst first_red irred redd nsrc : Val i64) (hdr0 : Val i32)
    (has_iar new_unit : Val Ty.bool)
    (Js_1 : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool])
    (st : Val i64) : Expr Val Cont [i64] :=
  qCmp .eq (Arg.var st) (Arg.imm 1) fun p_32 =>
  Expr.jnz (Arg.var p_32.fst)
    (qAdd (Arg.var hp) (Arg.imm 160) fun p => Expr.load i64 (Arg.var p.fst) fun ld =>
     qCmp .eq (Arg.var ld) (Arg.imm 0) fun p =>
     Expr.jump Js_1 (Arg.var p.fst, Arg.var nsrc, Arg.var dst, Arg.var first_red,
       Arg.var irred, Arg.var redd, Arg.var has_iar, Arg.imm true, ()))
    (qCmp .eq (Arg.var st) (Arg.imm 4294967295) fun p_33 =>
     Expr.jnz (Arg.var p_33.fst)
       (qAdd (Arg.var hp) (Arg.imm 160) fun p => Expr.load i64 (Arg.var p.fst) fun ld =>
        qCmp .eq (Arg.var ld) (Arg.imm 0) fun p =>
        Expr.jump Js_1 (Arg.var p.fst, Arg.var nsrc, Arg.var dst, Arg.var first_red,
          Arg.var irred, Arg.var redd, Arg.var has_iar, Arg.var new_unit, ()))
       (postCopyAst arPtr valsPtr rsnsPtr cv src dst first_red irred redd st nsrc hdr0
         has_iar at_root new_unit Js_1))

private noncomputable def sweepLoopClauseAst (hp arPtr valsPtr rsnsPtr cv : Val i64)
    (at_root : Val Ty.bool) (src dst first_red irred redd nsrc : Val i64) (hdr0 : Val i32)
    (has_iar new_unit : Val Ty.bool)
    (Js : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (Js_1 : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool])
    (st : Val i64) : Expr Val Cont [i64] :=
  qCmp .eq (Arg.var st) (Arg.imm 4294967294) fun p_30 =>
  Expr.jnz (Arg.var p_30.fst)
    (Expr.jump Js (Arg.var at_root, Arg.var src, Arg.var dst, Arg.var first_red, Arg.var irred,
      Arg.var redd, Arg.var has_iar, Arg.imm true, Arg.var new_unit, ()))
    (qCmp .eq (Arg.var st) (Arg.imm 4294967293) fun p_31 =>
     Expr.jnz (Arg.var p_31.fst)
       (Expr.jump Js (Arg.var at_root, Arg.var src, Arg.var dst, Arg.var first_red, Arg.var irred,
         Arg.var redd, Arg.var has_iar, Arg.imm false, Arg.var new_unit, ()))
       (sweepLoopClauseRestAst hp arPtr valsPtr rsnsPtr cv at_root src dst first_red irred redd
         nsrc hdr0 has_iar new_unit Js_1 st))

private noncomputable def sweepLoopPostNextAst (hp arPtr valsPtr rsnsPtr cv alen : Val i64)
    (at_root : Val Ty.bool) (src dst first_red irred redd nsrc : Val i64)
    (hdr0 old_sz : Val i32) (has_iar new_unit : Val Ty.bool)
    (Js : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (Js_1 : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool]) : Expr Val Cont [i64] :=
  qAnd32 (Arg.var hdr0) (Arg.imm 524288) fun p_22 =>
  qCmp32 .ne (Arg.var p_22.fst) (Arg.imm 0) fun p_23 =>
  Expr.jnz (Arg.var p_23.fst)
    (Expr.jump Js_1 (Arg.var at_root, Arg.var nsrc, Arg.var dst, Arg.var first_red, Arg.var irred,
      Arg.var redd, Arg.var has_iar, Arg.var new_unit, ()))
    (qCmp32 .ult (Arg.var old_sz) (Arg.imm 3) fun p_24 =>
     Expr.jnz (Arg.var p_24.fst)
       (Expr.jump Js_1 (Arg.var at_root, Arg.var nsrc, Arg.var dst, Arg.var first_red,
         Arg.var irred, Arg.var redd, Arg.var has_iar, Arg.var new_unit, ()))
       (qAdd (Arg.var src) (Arg.imm 3) fun p_25 =>
        qZext old_sz fun p_26 =>
        qAdd (Arg.var p_25.fst) (Arg.var p_26.fst) fun p_27 =>
        qCmp .ugt (Arg.var p_27.fst) (Arg.var alen) fun p_28 =>
        Expr.jnz (Arg.var p_28.fst)
          (Expr.jump Js_1 (Arg.var at_root, Arg.var nsrc, Arg.var dst, Arg.var first_red,
            Arg.var irred, Arg.var redd, Arg.var has_iar, Arg.var new_unit, ()))
          (Expr.call (as := [i64, i64, i64, i32, .bool]) (bs := [i64])
            "kissat_sparse_sweep_clause"
            (Arg.var hp, Arg.var src, Arg.var dst, Arg.var old_sz, Arg.var at_root, ()) fun p_29 =>
            sweepLoopClauseAst hp arPtr valsPtr rsnsPtr cv at_root src dst first_red irred redd
              nsrc hdr0 has_iar new_unit Js Js_1 p_29.fst)))

private noncomputable def sweepLoopAst (hp arPtr valsPtr rsnsPtr cv alen : Val i64)
    (Js : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (arInit : Arg Val Ty.bool) (srcInit dstInit frInit irredInit reddInit : Arg Val i64)
    (iarInit nuInit : Arg Val Ty.bool) : Expr Val Cont [i64] :=
  Expr.group
    (fun (Js_1 : Tup Cont [[Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool]]) =>
      Blocks.cons
        (fun p_10 =>
          qCmp .ult (Arg.var p_10.snd.fst) (Arg.var alen) fun p_11 =>
          Expr.jnz (Arg.var p_11.fst)
            (qAdd (Arg.var p_10.snd.fst) (Arg.imm 3) fun p_12 =>
             qCmp .ugt (Arg.var p_12.fst) (Arg.var alen) fun p_13 =>
             Expr.jnz (Arg.var p_13.fst)
               (Expr.jump Js (Arg.var p_10.fst, Arg.var p_10.snd.fst, Arg.var p_10.snd.snd.fst,
                 Arg.var p_10.snd.snd.snd.fst, Arg.var p_10.snd.snd.snd.snd.fst,
                 Arg.var p_10.snd.snd.snd.snd.snd.fst, Arg.var p_10.snd.snd.snd.snd.snd.snd.fst,
                 Arg.imm false, Arg.var p_10.snd.snd.snd.snd.snd.snd.snd.fst, ()))
               (qIdx (Arg.var arPtr) (Arg.var p_10.snd.fst) fun p_15 =>
                Expr.load i32 (Arg.var p_15.fst) fun ld_6 =>
                qAdd (Arg.var p_10.snd.fst) (Arg.imm 2) fun p_16 =>
                qIdx (Arg.var arPtr) (Arg.var p_16.fst) fun p_18 =>
                Expr.load i32 (Arg.var p_18.fst) fun ld_7 =>
                qTrunc p_10.snd.fst fun p_19 =>
                Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
                  (Arg.var hp, Arg.var p_19.fst, ()) fun p_20 =>
                qZext p_20.fst fun p_21 =>
                sweepLoopPostNextAst hp arPtr valsPtr rsnsPtr cv alen p_10.fst p_10.snd.fst
                  p_10.snd.snd.fst p_10.snd.snd.snd.fst p_10.snd.snd.snd.snd.fst
                  p_10.snd.snd.snd.snd.snd.fst p_21.fst ld_6 ld_7
                  p_10.snd.snd.snd.snd.snd.snd.fst p_10.snd.snd.snd.snd.snd.snd.snd.fst Js
                  Js_1.fst))
            (Expr.jump Js (Arg.var p_10.fst, Arg.var p_10.snd.fst, Arg.var p_10.snd.snd.fst,
              Arg.var p_10.snd.snd.snd.fst, Arg.var p_10.snd.snd.snd.snd.fst,
              Arg.var p_10.snd.snd.snd.snd.snd.fst, Arg.var p_10.snd.snd.snd.snd.snd.snd.fst,
              Arg.imm false, Arg.var p_10.snd.snd.snd.snd.snd.snd.snd.fst, ())))
        Blocks.nil)
    fun Js_1 =>
    Expr.jump Js_1.fst (arInit, srcInit, dstInit, frInit, irredInit, reddInit, iarInit, nuInit, ())

/-! ## 3. Sweep Loop Post-Clause WP (`sweepLoop_clause_wp`) -/

private theorem call_sweepClause_sparse (Γ : Env)
    (hSweep : Γ.Has "kissat_sparse_sweep_clause" sparseSweepClauseSpec)
    (hp src dst : BitVec 64) (old_sz : BitVec 32) (at_root : Bool) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (K : Val i64 → Expr Val Cont [i64])
    (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat))
    (vs : ArrVals) (R : Mem 64 → Prop)
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h sparseCollectArrs vs)
    (hds : dst.toNat ≤ src.toNat) (hsz : 3 ≤ old_sz.toNat)
    (hfit : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat) (hdm : h.dense_mode = 0#64)
    (hlits : ∀ j < old_sz.toNat,
      (vs.arena[src.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hinv : SweepClauseCoreInv F0 F_cur dst.toNat h vs)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat)))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SciSweepPost F0 F_cur src dst old_sz r h h' vs vs' →
      (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' → wp Γ Q X (K r) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i32, .bool]) (bs := [i64])
      "kissat_sparse_sweep_clause" (Arg.var hp, Arg.var src, Arg.var dst, Arg.var old_sz,
        Arg.var at_root, ()) (fun p => K p.fst)) m := by
  have hm_carve : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs vs ⋆
      (ArrSet h (sparseCollectArrs.filter (· ∉ collectSweepClauseArrs)) vs ⋆ R)) m := by
    rw [ArrSet.carve collectSweepClauseArrs collectSweepClauseArrs_sub_sparse
      sparseCollectArrs_nodup collectSweepClauseArrs_nodup] at hm
    exact sc_sep_unreassoc4 hm
  refine wp_call_of_spec _ _ (hSweep (hp, src, dst, old_sz, at_root, ()) m _ X
    ⟨h, F0, F_cur, vs, ArrSet h (sparseCollectArrs.filter (· ∉ collectSweepClauseArrs)) vs ⋆ R,
      hb, col_arrLensOk_mono collectSweepClauseArrs_sub_sparse hlen, hds, hsz, hfit, hdm, hlits,
      hinv, hent, hm_carve,
      fun r h' vs' m' hfr hb' hlen' hunw hout hc' hclle hpos hte0 hrc h2 hd hnd h1 hvm h1v hsub
        hwlp hm' => ?_⟩)
  have hlen_full : ArrLensOk h' sparseCollectArrs vs' := fun a ha => by
    by_cases hm : a ∈ collectSweepClauseArrs
    · exact hlen' a hm
    · rw [hunw a hm, expectedArrLen_congr_hdr hfr.cfg]; exact hlen a ha
  refine hQ r h' vs' m'
    ⟨⟨⟨⟨hfr, hb'⟩, ⟨hlen_full, hunw⟩⟩, ⟨⟨hout, hc'⟩, ⟨hclle, hpos⟩⟩⟩,
     ⟨⟨⟨hte0, hrc⟩, ⟨h2, hd⟩⟩, ⟨⟨hnd, h1⟩, ⟨hvm, h1v⟩⟩⟩, ⟨hsub, hwlp⟩⟩ ?_
  have hR_set : ArrSet h (sparseCollectArrs.filter (· ∉ collectSweepClauseArrs)) vs =
      ArrSet h' (sparseCollectArrs.filter (· ∉ collectSweepClauseArrs)) vs' := by
    rw [ArrSet.congr_hdr hfr.cfg]
    exact ArrSet.congr_vals fun a ha =>
      (hunw a (of_decide_eq_true (List.mem_filter.mp ha).2)).symm
  rw [ArrSet.carve collectSweepClauseArrs collectSweepClauseArrs_sub_sparse
    sparseCollectArrs_nodup collectSweepClauseArrs_nodup, ← hR_set]
  exact sc_sep_reassoc4 hm'

private theorem sweep_clause_early_exit {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre hL hC : FullHdr} {vs0 vsPre vsL vsC : ArrVals} {R : Mem 64 → Prop}
    {start rwL pre_garb : Nat} {src dst first_red irred redd r : BitVec 64} {old_sz : BitVec 32}
    {use_first_red at_root has_iar unsat' new_unit : Bool} {mC : Mem 64}
    (hpre : SciPreCtx F0 F_cur h0 hPre vs0 vsPre start pre_garb use_first_red)
    (hlp : SciLoopState F0 F_cur h0 hPre hL vs0 vsPre vsL start rwL src dst first_red
      at_root has_iar new_unit)
    (hsp : SciSweepPost F0 F_cur src dst old_sz r hL hC vsL vsC)
    (hdst_al : dst.toNat ≤ h0.arena_len.toNat) (hcl0 : hC.cur_level = 0#64)
    (hunsat_out : unsat' = true → F0.Unsat)
    (hoom_out : hC.oom = h0.oom ∨ (hC.cur_level = 0#64 ∧ hC.oom = 1#64))
    (hmC : (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs vsC ⋆ R) mC) :
    SweepExitInv hp F0 F_cur h0 hPre vs0 vsPre R start dst first_red irred redd pre_garb
      use_first_red at_root has_iar unsat' new_unit mC := by
  let hpH := hpre.1; let hC0 := hlp.1; let hW0 := hlp.2.1; let hWi := hlp.2.2
  let hSC := hsp.1; let hSE := hsp.2.1
  let hrelL := hC0.2.1.2; let hfrC_cf := hSC.1.1.1; let hlenC := hSC.1.2.1
  let hunwC := hSC.1.2.2; let hcC := hSC.2.1.2
  have harL_l : vsL.arena.length = h0.arena_cap.toNat :=
    (hC0.2.1.1 .arena (by decide)).trans
      (congrArg (fun c : FullHdrCfg => c.arena_cap.toNat) hrelL.cf.cfg)
  have harC_l : vsC.arena.length = h0.arena_cap.toNat :=
    (hlenC .arena (by decide)).trans
      (congrArg (fun c : FullHdrCfg => c.arena_cap.toNat)
        (collectSweepHdrFrame_trans hrelL.cf hfrC_cf).cfg)
  have hllC : vsC.last_learned = vsL.last_learned := hunwC .last_learned (by decide)
  have hunwC' : ∀ a, a ∉ sparseCollectArrs → vsC a = vsL a := fun a ha =>
    hunwC a (fun hc => ha (collectSweepClauseArrs_sub_sparse hc))
  have hf := sweep_early_unsat_oom_facts hC0.1.1.1 hdst_al hpH.1.2.2 hSC.1.1.2 hlenC hrelL
    hfrC_cf hunwC' hllC hSC.2.2.1 hSE.1.1.1 hSE.2.2.1 hcC hC0.2.2.2 hW0.1.1
    hW0.2.1.1 hW0.2.1.2 hW0.2.2.1 hWi.1.1 harL_l harC_l hSC.2.1.1 hsp.2.2.2 hcl0
  let hf4 := hf.2.2.2.2
  exact ⟨hC0.1.1.1, hdst_al, hpH.1.1.2, hpH.1.2.1, hC0.1.2.1, hunsat_out, hC, vsC, rwL,
    hSC.1.1.2, hlenC, hf.1, hoom_out, hf.2.1, hf.2.2.1, hcC.watch_layout, hf.2.2.2.1, hf4.1,
    hf4.2.1, hf4.2.2.1, fun _ => hcl0, fun _ => hcl0,
    fun _ => ⟨hf4.2.2.2, fun hnu => by
      have hLc := hWi.2.1 hnu
      have hu := (hWi.1.2 hLc).2 hnu
      rcases hu.2 with ⟨l, hl_lt, hv1, hv0⟩
      refine ⟨fun h0c => Nat.lt_of_lt_of_le (hu.1 h0c) (hSE.1.1.1 hLc), l,
        by rw [hfrC_cf.cur_vars]; exact hl_lt, ?_, hv0⟩
      rw [hSE.2.2.1 hLc l hl_lt (by rw [hv1]; decide)]; exact hv1⟩,
    fun _ => hcl0, fun hp0 => absurd (hcl0 ▸ hp0) (Nat.lt_irrefl _), hmC⟩

private theorem sweep_clause_unit_sat_wp {Γ : Env} {hp : BitVec 64} {mC : Mem 64}
    {Q : Post [i64]} {X : XPost} {h0 hPre hL hC : FullHdr} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {vs0 vsPre vsL vsC : ArrVals} {R : Mem 64 → Prop}
    {start rwL pre_garb : Nat} {src dst first_red irred redd nsrc st : BitVec 64}
    {old_sz : BitVec 32} {use_first_red at_root has_iar new_unit nuOut : Bool}
    {Js_1 : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool]}
    {nuArg : Arg Val Ty.bool}
    (hpre : SciPreCtx F0 F_cur h0 hPre vs0 vsPre start pre_garb use_first_red)
    (hlp : SciLoopState F0 F_cur h0 hPre hL vs0 vsPre vsL start rwL src dst first_red
      at_root has_iar new_unit)
    (hsp : SciSweepPost F0 F_cur src dst old_sz st hL hC vsL vsC)
    (hsrc_fit : src.toNat + 3 + old_sz.toNat ≤ h0.arena_len.toNat)
    (hsrc_mem : src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat)
    (hng_src : arenaClauseGarb vsPre.arena src.toNat = false)
    (hsz_eq : old_sz.toNat = arenaClauseSize vsPre.arena src.toNat)
    (hnsrc_eq : nsrc.toNat = arenaNextOff vsPre.arena h0.arena_len.toNat src.toNat)
    (hst_or : st = 1#64 ∨ st = 0xFFFFFFFF#64)
    (hnu_eq : nuArg.val = nuOut) (hnu_ite : (if st = 1#64 then true else new_unit) = nuOut)
    (hmC : (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs vsC ⋆ R) mC)
    (hLoop : ∀ (at_root' : Bool) (dst' first_red' irred' redd' : BitVec 64)
        (has_iar' new_unit' : Bool) m',
      (∃ (hR : FullHdr) (QR : Mem 64 → Prop), (Eq (hR.At hp) ⋆ QR) m' ∧
        at_root' = decide (hR.cur_level = 0#64)) →
      SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start nsrc dst' first_red' has_iar' false
        new_unit' m' →
      Js_1 (at_root', nsrc, dst', first_red', irred', redd', has_iar', new_unit', ()) m') :
    wp Γ Q X (qAdd (Arg.var hp) (Arg.imm 160) fun p => Expr.load i64 (Arg.var p.fst) fun ld =>
      qCmp .eq (Arg.var ld) (Arg.imm 0) fun p =>
      Expr.jump Js_1 (Arg.var p.fst, Arg.var nsrc, Arg.var dst, Arg.var first_red,
        Arg.var irred, Arg.var redd, Arg.var has_iar, nuArg, ())) mC := by
  let hpH := hpre.1; let hpA := hpre.2
  let hC0 := hlp.1; let hW0 := hlp.2.1; let hWi := hlp.2.2
  let hSC := hsp.1; let hSE := hsp.2.1
  let hrelL := hC0.2.1.2; let hfrC_cf := hSC.1.1.1
  let hlenC := hSC.1.2.1; let hunwC := hSC.1.2.2
  have harL_l : vsL.arena.length = h0.arena_cap.toNat :=
    (hC0.2.1.1 .arena (by decide)).trans
      (congrArg (fun c : FullHdrCfg => c.arena_cap.toNat) hrelL.cf.cfg)
  have harC_l : vsC.arena.length = h0.arena_cap.toNat :=
    (hlenC .arena (by decide)).trans
      (congrArg (fun c : FullHdrCfg => c.arena_cap.toNat)
        (collectSweepHdrFrame_trans hrelL.cf hfrC_cf).cfg)
  have hrsL_l : vsL.reason.length = h0.max_vars.toNat :=
    (hC0.2.1.1 .reason (by decide)).trans
      (congrArg (fun c : FullHdrCfg => c.max_vars.toNat) hrelL.cf.cfg)
  have hllC : vsC.last_learned = vsL.last_learned := hunwC .last_learned (by decide)
  have hunwC' : ∀ a, a ∉ sparseCollectArrs → vsC a = vsL a := fun a ha =>
    hunwC a (fun hc => ha (collectSweepClauseArrs_sub_sparse hc))
  have ho : hC.oom = hL.oom := hSE.2.1.1 (hst_or.elim (fun h => by rw [h]; decide)
    (fun h => by rw [h]; decide))
  have hstep := sweep_unit_or_sat_step (start := start) (rwL := rwL) (old_sz := old_sz)
    hpH.2.1.1 hpH.2.1.2 hpH.2.2.1 hpH.2.2.2 hpA.2.1.1 hC0.1.1.1 hC0.1.1.2
    hsrc_fit hsrc_mem hng_src hsz_eq.symm hnsrc_eq hC0.1.2.1 hpH.1.2.2 hpA.2.1.2
    (Nat.le_trans hC0.1.1.1 hC0.1.1.2) hpA.2.2.2 hSC.1.1.2 hlenC hrelL hfrC_cf hunwC'
    hllC hSC.2.2.1 hSE.1.1.1 ho hSC.2.1.2 hC0.2.2.2 hW0.1.1 hW0.2.1.1 hW0.2.1.2
    hW0.2.2.1 hW0.2.2.2 hWi.1.1 hWi.2.1 (fun hc0 => (hWi.1.2 hc0).2)
    hWi.2.2 hpA.1.2.1 harL_l hrsL_l harC_l hSC.2.1.1 hsp.2.2.2 hst_or hSE.2.1.2
    hSE.2.2.1 hSE.2.2.2 (fun hp => let p := hSC.2.2.2 hp; let p4 := p.2.2.2.2
      ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p4.1, p4.2.1, p4.2.2.1, p4.2.2.2.1,
        p4.2.2.2.2.1, p4.2.2.2.2.2.2.2⟩) hmC
  rw [hnu_ite] at hstep
  refine sci_ld_hdr (by decide) (FullHdr.slice_cur_level hC) (sc_sep_assoc_r hmC) <|
    head_wp_cmp_eq rfl rfl <| head_wp_jump rfl rfl ?_
  dsimp only [vals]; rw [hnu_eq]
  exact hLoop (hC.cur_level == 0#64) dst first_red irred redd has_iar nuOut mC
    ⟨hC, _, sc_sep_assoc_r hmC, sci_beq_eq_decide⟩ hstep

private theorem sweepLoop_clause_wp (Γ : Env) (hp arPtr valsPtr rsnsPtr cv : BitVec 64)
    (mC : Mem 64) (Q : Post [i64]) (X : XPost) (h0 hPre hL hC : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs0 vsPre vsL vsC : ArrVals) (R : Mem 64 → Prop)
    (start rwL pre_garb : Nat) (src dst first_red irred redd nsrc st : BitVec 64)
    (hdr0 old_sz : BitVec 32) (use_first_red at_root has_iar new_unit : Bool)
    (Js : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (Js_1 : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool])
    (hpre : SciPreCtx F0 F_cur h0 hPre vs0 vsPre start pre_garb use_first_red)
    (harPtr : arPtr = h0.arena) (hvalsPtr : valsPtr = h0.values)
    (hrsnsPtr : rsnsPtr = h0.reason) (hcvPtr : cv = h0.cur_vars)
    (hlp : SciLoopState F0 F_cur h0 hPre hL vs0 vsPre vsL start rwL src dst first_red
      at_root has_iar new_unit)
    (hsrc_fit : src.toNat + 3 + old_sz.toNat ≤ h0.arena_len.toNat)
    (hsrc_mem : src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat)
    (hng_src : arenaClauseGarb vsPre.arena src.toNat = false)
    (hhdr_orig : hdr0 = arenaHdr vsPre.arena src.toNat)
    (hnsrc_eq : nsrc.toNat = arenaNextOff vsPre.arena h0.arena_len.toNat src.toNat)
    (hsz3 : 3 ≤ old_sz.toNat) (hsz_eq : old_sz.toNat = arenaClauseSize vsPre.arena src.toNat)
    (hsrc_lits : ((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat =
      arenaClauseLits vsPre.arena src.toNat)
    (hsp : SciSweepPost F0 F_cur src dst old_sz st hL hC vsL vsC)
    (hmC : (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs vsC ⋆ R) mC)
    (hJs : ∀ (at_root' : Bool) (dst' first_red' irred' redd' : BitVec 64)
        (has_iar' unsat' new_unit' : Bool) mE,
      SweepExitInv hp F0 F_cur h0 hPre vs0 vsPre R start dst' first_red' irred' redd' pre_garb
        use_first_red at_root' has_iar' unsat' new_unit' mE →
      Js (at_root', src, dst', first_red', irred', redd', has_iar', unsat', new_unit', ()) mE)
    (hLoop : ∀ (at_root' : Bool) (dst' first_red' irred' redd' : BitVec 64)
        (has_iar' new_unit' : Bool) m',
      (∃ (hR : FullHdr) (QR : Mem 64 → Prop), (Eq (hR.At hp) ⋆ QR) m' ∧
        at_root' = decide (hR.cur_level = 0#64)) →
      SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start nsrc dst' first_red' has_iar' false
        new_unit' m' →
      Js_1 (at_root', nsrc, dst', first_red', irred', redd', has_iar', new_unit', ()) m') :
    wp Γ Q X
      (sweepLoopClauseAst hp arPtr valsPtr rsnsPtr cv at_root src dst first_red irred redd nsrc
        hdr0 has_iar new_unit Js Js_1 st) mC := by
  let hC0 := hlp.1; let hSE := hsp.2.1
  have hdst_al : dst.toNat ≤ h0.arena_len.toNat :=
    Nat.le_trans hC0.1.1.2 (Nat.le_trans sci_le_add3 hsrc_fit)
  dsimp only [sweepLoopClauseAst]
  refine sci_jnz_eq (va := st) (vb := 0xFFFFFFFE#64) rfl rfl (fun hst_e => ?_) fun hne_e => ?_
  · have hu := hSE.1.2.1 hst_e
    have ho := hSE.2.1.1 (by rw [hst_e]; decide)
    exact head_wp_jump rfl rfl (hJs at_root dst first_red irred redd has_iar true new_unit mC
      (sweep_clause_early_exit hpre hlp hsp hdst_al hu.1 (fun _ => hu.2)
        (Or.inl (ho.trans hC0.2.1.2.oom_eq)) hmC))
  · refine sci_jnz_eq (va := st) (vb := 0xFFFFFFFD#64) rfl rfl (fun hst_d => ?_) fun hne_d => ?_
    · have hd := hSE.1.2.2 hst_d
      exact head_wp_jump rfl rfl (hJs at_root dst first_red irred redd has_iar false new_unit mC
        (sweep_clause_early_exit hpre hlp hsp hdst_al hd.1 (fun hf => absurd hf (by decide))
          (Or.inr ⟨hd.1, hd.2⟩) hmC))
    · dsimp only [sweepLoopClauseRestAst]
      refine sci_jnz_eq (va := st) (vb := 1#64) rfl rfl (fun hst_1 => ?_) fun hne_1 => ?_
      · exact sweep_clause_unit_sat_wp hpre hlp hsp hsrc_fit hsrc_mem hng_src hsz_eq hnsrc_eq
          (Or.inl hst_1) rfl (ite_eq_left hst_1) hmC hLoop
      · refine sci_jnz_eq (va := st) (vb := 0xFFFFFFFF#64) rfl rfl (fun hst_f => ?_) fun hne_f => ?_
        · exact sweep_clause_unit_sat_wp hpre hlp hsp hsrc_fit hsrc_mem hng_src hsz_eq hnsrc_eq
            (Or.inr hst_f) rfl (ite_eq_right hne_1) hmC hLoop
        · let hpH := hpre.1; let hpA := hpre.2
          let hW0 := hlp.2.1; let hWi := hlp.2.2; let hSC := hsp.1
          have hst_rng : 3 ≤ st.toNat ∧ st.toNat ≤ old_sz.toNat :=
            hSE.1.1.2.elim (fun h => absurd h hne_e) fun h =>
              h.elim (fun h => absurd h hne_d) fun h =>
                h.elim (fun h => absurd h hne_1) fun h =>
                  h.elim (fun h => absurd h hne_f) id
          have hc := hsp.2.2.1 hst_rng
          have hCL : hC = hL := hc.1
          have hpre_rsn_impl : 0 < hC.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
              let rsn := vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
              (rsn &&& 0x80000000#32) = 0#32 → rsn ≠ 0xFFFFFFFF#32 → start ≤ rsn.toNat →
              (vsPre.arena[rsn.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 :=
            fun hpC idx hidx hlg hne hge =>
              hpA.2.2.2 (hpH.2.2.2.symm ▸
                Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpC hSC.2.2.1) hC0.2.1.2.cl_le) idx hidx
                (Nat.pos_of_ne_zero fun hz => hne (hpH.2.1.1.level0_rsn_none idx hidx hz))
                hlg hge
          have hat_eq := hC0.2.2.1; subst at_root; subst hcvPtr
          have key := postCopy_wp Γ hp arPtr valsPtr rsnsPtr mC Q X h0 hPre hL hC F0 F_cur vs0 vsPre
            vsL vsC R start rwL src dst first_red irred redd st nsrc hdr0 old_sz has_iar new_unit
            Js_1 hpH.1.1.1 hpH.1.2.2 harPtr hvalsPtr hrsnsPtr hpH.2.1.1 hpH.2.1.2
            hpH.2.2.1 hpA.2.1.2 hpA.2.2.1 hpre_rsn_impl hC0.1.1.1 hC0.1.1.2 hsrc_fit
            hsrc_mem hng_src hhdr_orig hnsrc_eq hsz3 hsrc_lits hC0.1.2.1 hC0.1.2.2 hC0.2.1.1
            hC0.2.1.2 hC0.2.2.2 hW0.1.1 hW0.1.2 hW0.2.1.1 hW0.2.1.2 hW0.2.2.1
            hW0.2.2.2 hWi.1.1 hWi.1.2 hWi.2.1
            (fun hp0 => let p := hWi.2.2 hp0; let p4 := p.2.2.2.2
              let pp := hpA.1.2.1 (Nat.lt_of_lt_of_le hp0 hC0.2.1.2.cl_le)
              ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p4.1, p4.2.1, p4.2.2.1, p4.2.2.2.1,
                pp.1, pp.2.1, p4.2.2.2.2⟩)
            hSC.2.1.1 hCL hc.2.1 (hSC.1.2.1 .arena (by decide)) hst_rng.1 hst_rng.2
            hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 hmC
            (fun dst' fr' ir' rd' iar' nu' m' hres =>
              hLoop (decide (hC.cur_level = 0#64)) dst' fr' ir' rd' iar' nu' m'
                (let ⟨QR, hmQ⟩ := hres.2; ⟨hC, QR, hmQ, rfl⟩) hres.1)
          rw [hCL] at key; exact key

/-! ## 4. Sweep Loop Continuation (`sweepLoop_wp`) -/

private theorem sweepLoop_postNext_wp (Γ : Env) (hp arPtr valsPtr rsnsPtr cv alen : BitVec 64)
    (mL : Mem 64) (Q : Post [i64]) (X : XPost) (h0 hPre hL : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs0 vsPre vsL : ArrVals) (R : Mem 64 → Prop)
    (start rwL pre_garb : Nat) (src dst first_red irred redd nsrc : BitVec 64)
    (hdr0 old_sz : BitVec 32) (use_first_red at_root has_iar new_unit : Bool)
    (Js : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (Js_1 : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool])
    (hSweep : Γ.Has "kissat_sparse_sweep_clause" sparseSweepClauseSpec)
    (hpre : SciPreCtx F0 F_cur h0 hPre vs0 vsPre start pre_garb use_first_red)
    (harPtr : arPtr = h0.arena) (hvalsPtr : valsPtr = h0.values)
    (hrsnsPtr : rsnsPtr = h0.reason) (hcvPtr : cv = h0.cur_vars) (halenPtr : alen = h0.arena_len)
    (hlp : SciLoopState F0 F_cur h0 hPre hL vs0 vsPre vsL start rwL src dst first_red
      at_root has_iar new_unit)
    (hsrc_lt : src.toNat < h0.arena_len.toNat) (hsrc3 : src.toNat + 3 ≤ h0.arena_len.toNat)
    (hsrc_mem : src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat)
    (hhdr_orig : hdr0 = arenaHdr vsPre.arena src.toNat)
    (hsz_orig : old_sz.toNat = arenaClauseSize vsPre.arena src.toNat)
    (hnsrc_pre : nsrc.toNat = arenaNextOff vsPre.arena h0.arena_len.toNat src.toNat)
    (hmL : (Eq (hL.At hp) ⋆ ArrSet hL sparseCollectArrs vsL ⋆ R) mL)
    (hJs : ∀ (at_root' : Bool) (dst' first_red' irred' redd' : BitVec 64)
        (has_iar' unsat' new_unit' : Bool) mE,
      SweepExitInv hp F0 F_cur h0 hPre vs0 vsPre R start dst' first_red' irred' redd' pre_garb
        use_first_red at_root' has_iar' unsat' new_unit' mE →
      Js (at_root', src, dst', first_red', irred', redd', has_iar', unsat', new_unit', ()) mE)
    (hLoop : ∀ (at_root' : Bool) (dst' first_red' irred' redd' : BitVec 64)
        (has_iar' new_unit' : Bool) m',
      (∃ (hR : FullHdr) (QR : Mem 64 → Prop), (Eq (hR.At hp) ⋆ QR) m' ∧
        at_root' = decide (hR.cur_level = 0#64)) →
      SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start nsrc dst' first_red' has_iar' false
        new_unit' m' →
      Js_1 (at_root', nsrc, dst', first_red', irred', redd', has_iar', new_unit', ()) m') :
    wp Γ Q X
      (sweepLoopPostNextAst hp arPtr valsPtr rsnsPtr cv alen at_root src dst
        first_red irred redd nsrc hdr0 old_sz has_iar new_unit Js Js_1) mL := by
  let hpH := hpre.1; let hpA := hpre.2
  let hC0 := hlp.1; let hW0 := hlp.2.1; let hWi := hlp.2.2
  let hb0 := hpH.1.1.1; let hwPre := hpH.2.1.1; let hpre_cv := hpH.2.1.2
  let hpre_al := hpH.2.2.1; let hpre_ar := hpA.2.1.1
  let hbL := hC0.1.2.2; let hlenL := hC0.2.1.1; let hrelL := hC0.2.1.2
  let hat_eq := hC0.2.2.1; let htailL := hW0.2.2.2
  have hsrc_lt29 : src.toNat < 2 ^ 29 := Nat.lt_trans hsrc_lt (sci_al_lt29 hb0)
  have harL_0 : vsL.arena.length = h0.arena_cap.toNat :=
    (hlenL .arena (by decide)).trans
      (congrArg (fun c : FullHdrCfg => c.arena_cap.toNat) hrelL.cf.cfg)
  have hpre_ar_le : h0.arena_len.toNat ≤ vsPre.arena.length := hpre_ar.symm ▸ hb0.arena_len_le
  have hnsrc_L : nsrc.toNat = arenaNextOff vsL.arena hL.arena_len.toNat src.toNat := by
    rw [hnsrc_pre, hrelL.cf.arena_len]
    exact sci_arenaNextOff_congr_tail hsrc3 (fun i hi1 hi2 => (htailL i hi1 hi2).symm)
  have skip_ok : ∀ hsk : arenaClauseGarb vsPre.arena src.toNat = true ∨
      arenaClauseSize vsPre.arena src.toNat < 3 ∨
      h0.arena_len.toNat < src.toNat + 3 + arenaClauseSize vsPre.arena src.toNat,
      SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start nsrc dst first_red has_iar
        false new_unit mL := fun hsk =>
    sweep_skip_step (src := src) hwPre hpre_cv hpre_al hC0.1.1.1 hC0.1.1.2 hsrc_lt hsrc3
      hC0.1.2.1 hsrc_mem hbL hlenL hrelL hC0.2.2.2 hW0.1.1 hW0.1.2 hW0.2.1.1 hW0.2.1.2 hW0.2.2.1
      htailL hWi.1.1 hWi.1.2 hWi.2.1 hWi.2.2 hmL hnsrc_L hsk
  have hsum_tn : (src + 3#64 + old_sz.setWidth 64).toNat = src.toNat + 3 + old_sz.toNat :=
    sci_bv64_add3_zext_toNat' hsrc_lt29
  rw [halenPtr]
  dsimp only [sweepLoopPostNextAst]
  refine sci_jnz_and_ne0 (w := hdr0) (mask := 0x00080000#32) (fun hgarb_t => ?_) fun hgarb_0 => ?_
  · exact head_wp_jump rfl rfl (hLoop _ _ _ _ _ _ _ mL ⟨hL, _, sc_sep_assoc_r hmL, hat_eq⟩
      (skip_ok (Or.inl (by
        unfold arenaClauseGarb; rw [← hhdr_orig]; exact bne_iff_ne.mpr hgarb_t))))
  · refine sci_jnz_ult (va := old_sz) (vb := 3#32) rfl rfl (fun hsz_lt3 => ?_) fun hsz3 => ?_
    · exact head_wp_jump rfl rfl (hLoop _ _ _ _ _ _ _ mL ⟨hL, _, sc_sep_assoc_r hmL, hat_eq⟩
        (skip_ok (Or.inr (Or.inl (hsz_orig ▸ hsz_lt3)))))
    · refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        sci_jnz_ugt (va := src + 3#64 + old_sz.setWidth 64)
          (vb := h0.arena_len) rfl rfl (fun hgt => ?_) fun hle => ?_
      · exact head_wp_jump rfl rfl (hLoop _ _ _ _ _ _ _ mL ⟨hL, _, sc_sep_assoc_r hmL, hat_eq⟩
          (skip_ok (Or.inr (Or.inr (hsz_orig ▸ hsum_tn ▸ hgt)))))
      · have hng : arenaClauseGarb vsPre.arena src.toNat = false := by
          unfold arenaClauseGarb; rw [← hhdr_orig]; exact bne_eq_false_iff_eq.mpr hgarb_0
        have hfit : src.toNat + 3 + old_sz.toNat ≤ h0.arena_len.toNat := hsum_tn ▸ hle
        have hlits_lt : ∀ j < old_sz.toNat,
            (vsL.arena[src.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat :=
          fun j hj => by
            have hsj_al : src.toNat + 3 + j < h0.arena_len.toNat :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hfit
            have hsj_pre : src.toNat + 3 + j < vsPre.arena.length :=
              Nat.lt_of_lt_of_le hsj_al hpre_ar_le
            have hmem_l : (vsPre.arena[src.toNat + 3 + j]?.getD 0#32).toNat ∈
                arenaClauseLits vsPre.arena src.toNat := by
              unfold arenaClauseLits; rw [← hsz_orig, List.mem_map]
              refine ⟨vsPre.arena[src.toNat + 3 + j]'hsj_pre, ?_,
                by rw [List.getElem?_eq_getElem hsj_pre, Option.getD_some]⟩
              rw [List.mem_take_iff_getElem]
              refine ⟨j, ?_, by simp only [List.getElem_drop]⟩
              rw [List.length_drop]
              exact Nat.lt_min.mpr
                ⟨hj, Nat.lt_sub_of_add_lt (Nat.add_comm (src.toNat + 3) j ▸ hsj_pre)⟩
            have h1 := hwPre.arena.lits_lt src.toNat (hpre_al ▸ hsrc_mem) hng _ hmem_l
            rw [hpre_cv] at h1; rw [htailL (src.toNat + 3 + j) sci_le_add3 hsj_al]; exact h1
        have hsrc_lits : ((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat =
            arenaClauseLits vsPre.arena src.toNat := by
          unfold arenaClauseLits; rw [← hsz_orig]; congr 1
          refine List.ext_getElem (by
            simp only [List.length_take, List.length_drop, harL_0, hpre_ar]) fun j hj1 _ => by
            have hj : j < old_sz.toNat := Nat.lt_of_lt_of_le
              (by simpa only [List.length_take, List.length_drop] using hj1) (Nat.min_le_left _ _)
            have hsj_al : src.toNat + 3 + j < h0.arena_len.toNat :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hfit
            simp only [List.getElem_take, List.getElem_drop]
            have heq := htailL (src.toNat + 3 + j) sci_le_add3 hsj_al
            rw [List.getElem?_eq_getElem
                  (harL_0.symm ▸ Nat.lt_of_lt_of_le hsj_al hb0.arena_len_le),
                List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hsj_al hpre_ar_le)] at heq
            exact Option.some.inj heq
        have hcCore : SweepClauseCoreInv F0 F_cur dst.toNat hL vsL :=
          sweepLoop_to_sweepClauseCoreInv (src := src) hwPre hpre_cv hpH.2.2.2
            hpA.1.1.2 hpA.1.1.1 hpA.1.2.1 hpA.1.2.2 hrelL
            (fun _ => (hlenL .trail (by decide)).symm ▸
              Nat.le_trans hbL.trail_end_le hbL.cur_vars_le)
            hC0.1.1.1 (Nat.le_trans hC0.1.1.1 (Nat.le_trans hC0.1.1.2 (Nat.le_of_lt hsrc_lt)))
            hC0.2.2.2 hW0.1.1 hW0.1.2 hW0.2.1.1 (fun hc0 => (hWi.1.2 hc0).1)
            (fun hpL => let p := hWi.2.2 hpL; let p4 := p.2.2.2.2
              ⟨p.2.1, p.2.2.1, p.2.2.2.1, p4.1, p4.2.1, p4.2.2.1, p4.2.2.2.2⟩)
        have hdmL : hL.dense_mode = 0#64 := hrelL.cf.dense_mode.trans hpH.1.2.2
        have hent : (cnfOfClauses F_cur).EntailsClause (cnfClause
            (((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat)) :=
          hsrc_lits ▸ hwPre.arena.entails src.toNat (hpre_al ▸ hsrc_mem) hng
        exact call_sweepClause_sparse Γ hSweep hp src dst old_sz at_root mL Q X _
          hL F0 F_cur vsL R hbL hlenL hC0.1.1.2 hsz3
          (by rw [hrelL.cf.arena_len]; exact hfit) hdmL
          (fun j hj => by rw [hrelL.cf.cur_vars]; exact hlits_lt j hj)
          hcCore hent hmL fun r hC vsC mC hsp hmC =>
            sweepLoop_clause_wp Γ hp arPtr valsPtr rsnsPtr cv mC Q X h0 hPre hL hC F0 F_cur
              vs0 vsPre vsL vsC R start rwL pre_garb src dst first_red irred redd nsrc r hdr0
              old_sz use_first_red at_root has_iar new_unit Js Js_1 hpre harPtr hvalsPtr hrsnsPtr
              hcvPtr hlp hfit hsrc_mem hng hhdr_orig hnsrc_pre hsz3 hsz_orig hsrc_lits hsp hmC
              hJs hLoop

private theorem sweep_exit_inv {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre hL : FullHdr} {vs0 vsPre vsL : ArrVals} {R : Mem 64 → Prop}
    {start rwL pre_garb : Nat} {src dst first_red irred redd : BitVec 64}
    {use_first_red at_root has_iar new_unit : Bool} {mE : Mem 64}
    (hpre : SciPreCtx F0 F_cur h0 hPre vs0 vsPre start pre_garb use_first_red)
    (hlp : SciLoopState F0 F_cur h0 hPre hL vs0 vsPre vsL start rwL src dst first_red
      at_root has_iar new_unit)
    (hsrc_le : src.toNat ≤ h0.arena_len.toNat)
    (hsrc_ref : src.toNat = h0.arena_len.toNat ∨
      src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat)
    (hmE : (Eq (hL.At hp) ⋆ ArrSet hL sparseCollectArrs vsL ⋆ R) mE)
    (hsrc_end : h0.arena_len.toNat < src.toNat + 3) :
    SweepExitInv hp F0 F_cur h0 hPre vs0 vsPre R start dst first_red irred redd pre_garb
      use_first_red at_root has_iar false new_unit mE := by
  let hpH := hpre.1; let hC0 := hlp.1; let hW0 := hlp.2.1; let hWi := hlp.2.2
  let hrelL := hC0.2.1.2
  have hL_oom : hL.set_oom h0.oom = hL := hrelL.oom_eq ▸ sci_set_oom_self hL
  exact ⟨hC0.1.1.1, Nat.le_trans hC0.1.1.2 hsrc_le, hpH.1.1.2, hpH.1.2.1, hC0.1.2.1,
    fun hf => absurd hf (by decide), hL, vsL, rwL, hC0.1.2.2, hC0.2.1.1, hL_oom ▸ hrelL,
    Or.inl hrelL.oom_eq, hC0.2.2.2, hW0.1.1, hW0.1.2, hW0.2.1.1, hW0.2.1.2,
    hW0.2.2.1, hWi.1.1, fun hf => absurd hf (by decide),
    fun hat => decide_eq_true_eq.mp (hC0.2.2.1.symm.trans hat),
    hWi.1.2, hWi.2.1, fun hp0 => by
      let p := hWi.2.2 hp0; let p4 := p.2.2.2.2
      refine ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p4.1, p4.2.1, p4.2.2.1, p4.2.2.2.1, ?_⟩
      have hrm := p4.2.2.2.2
      rcases hsrc_ref with heq | hmem
      · rw [heq] at hrm; rwa [hpH.2.2.1]
      · have hb := (hpH.2.1.1.arena.refs_wf src.toNat (hpH.2.2.1 ▸ hmem)).1
        rw [hpH.2.2.1] at hb; exact absurd hb (Nat.not_le.mpr hsrc_end), hmE⟩

private theorem sci_sweepLoopInv_unpack {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre : FullHdr} {vs0 vsPre : ArrVals} {R : Mem 64 → Prop} {start : Nat}
    {src dst first_red : BitVec 64} {at_root has_iar new_unit : Bool} {mL : Mem 64}
    (hat : ∃ (hR : FullHdr) (QR : Mem 64 → Prop), (Eq (hR.At hp) ⋆ QR) mL ∧
      at_root = decide (hR.cur_level = 0#64))
    (hinv : SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start src
      dst first_red has_iar false new_unit mL) :
    ∃ (hL : FullHdr) (vsL : ArrVals) (rwL : Nat),
      SciLoopState F0 F_cur h0 hPre hL vs0 vsPre vsL start rwL src dst first_red
        at_root has_iar new_unit ∧
      (src.toNat = h0.arena_len.toNat ∨
        src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat) ∧
      (Eq (hL.At hp) ⋆ ArrSet hL sparseCollectArrs vsL ⋆ R) mL := by
  rcases hat with ⟨hR, QR, hmR, hatR⟩
  let hi4 := hinv.2.2.2.2
  rcases hi4.2.2 with ⟨hL, vsL, rwL, h⟩
  let h4 := h.2.2.2.2; let h8 := h4.2.2.2.2; let h12 := h8.2.2.2.2
  have hmL := h12.2.2.2
  have hLR : hL = hR := fullHdr_eq_of_sep (sc_sep_assoc_r hmL) hmR
  have hat_eq : at_root = decide (hL.cur_level = 0#64) := hatR.trans (hLR ▸ rfl)
  exact ⟨hL, vsL, rwL,
    ⟨⟨⟨⟨hinv.1, hinv.2.1⟩, ⟨hinv.2.2.2.1, h.1⟩⟩, ⟨⟨h.2.1, h.2.2.1⟩, ⟨hat_eq, h.2.2.2.1⟩⟩⟩,
     ⟨⟨h4.1, h4.2.1⟩, ⟨h4.2.2.1, h4.2.2.2.1⟩, ⟨h8.1, h8.2.1⟩⟩,
     ⟨⟨h8.2.2.1, h12.1⟩, ⟨h12.2.1, h12.2.2.1⟩⟩⟩,
    hi4.2.1 rfl, hmL⟩

private theorem sweepLoop_step_wp (Γ : Env) (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hSweep : Γ.Has "kissat_sparse_sweep_clause" sparseSweepClauseSpec)
    (hp arPtr valsPtr rsnsPtr cv alen : BitVec 64) (mL : Mem 64) (Q : Post [i64]) (X : XPost)
    (h0 hPre : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs0 vsPre : ArrVals)
    (R : Mem 64 → Prop) (start pre_garb : Nat) (at_root : Bool) (srcN : Nat)
    (dst first_red irred redd : BitVec 64) (has_iar new_unit use_first_red : Bool)
    (hpre : SciPreCtx F0 F_cur h0 hPre vs0 vsPre start pre_garb use_first_red)
    (harPtr : arPtr = h0.arena) (hvalsPtr : valsPtr = h0.values) (hrsnsPtr : rsnsPtr = h0.reason)
    (hcvPtr : cv = h0.cur_vars) (halenPtr : alen = h0.arena_len)
    (hsrcN_le : srcN ≤ h0.arena_len.toNat)
    (hat : ∃ (hR : FullHdr) (QR : Mem 64 → Prop), (Eq (hR.At hp) ⋆ QR) mL ∧
      at_root = decide (hR.cur_level = 0#64))
    (hinv : SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start (BitVec.ofNat 64 srcN)
      dst first_red has_iar false new_unit mL)
    (Js : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (J_loop : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool])
    (hJs : ∀ (at_root' : Bool) (src' dst' first_red' irred' redd' : BitVec 64)
        (has_iar' unsat' new_unit' : Bool) mE,
      SweepExitInv hp F0 F_cur h0 hPre vs0 vsPre R start dst' first_red' irred' redd' pre_garb
        use_first_red at_root' has_iar' unsat' new_unit' mE →
      Js (at_root', src', dst', first_red', irred', redd', has_iar', unsat', new_unit', ()) mE)
    (hLoop : ∀ (st' : Bool × Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Bool × Bool)
        (m'' : Mem 64), h0.arena_len.toNat - st'.2.1 < h0.arena_len.toNat - srcN →
      st'.2.1 ≤ h0.arena_len.toNat ∧
        (∃ (hR : FullHdr) (QR : Mem 64 → Prop), (Eq (hR.At hp) ⋆ QR) m'' ∧
          st'.1 = decide (hR.cur_level = 0#64)) ∧
        SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start (BitVec.ofNat 64 st'.2.1)
          st'.2.2.1 st'.2.2.2.1 st'.2.2.2.2.2.2.1 false st'.2.2.2.2.2.2.2 m'' →
      J_loop (st'.1, BitVec.ofNat 64 st'.2.1, st'.2.2.1, st'.2.2.2.1, st'.2.2.2.2.1,
        st'.2.2.2.2.2.1, st'.2.2.2.2.2.2.1, st'.2.2.2.2.2.2.2, ()) m'') :
    wp Γ Q X
      (qCmp .ult (Arg.var (BitVec.ofNat 64 srcN)) (Arg.var alen) fun p_11 =>
       Expr.jnz (Arg.var p_11.fst)
         (qAdd (Arg.var (BitVec.ofNat 64 srcN)) (Arg.imm 3) fun p_12 =>
          qCmp .ugt (Arg.var p_12.fst) (Arg.var alen) fun p_13 =>
          Expr.jnz (Arg.var p_13.fst)
            (Expr.jump Js (Arg.var at_root, Arg.var (BitVec.ofNat 64 srcN), Arg.var dst,
              Arg.var first_red, Arg.var irred, Arg.var redd, Arg.var has_iar,
              Arg.imm false, Arg.var new_unit, ()))
            (qIdx (Arg.var arPtr) (Arg.var (BitVec.ofNat 64 srcN)) fun p_15 =>
             Expr.load i32 (Arg.var p_15.fst) fun ld_6 =>
             qAdd (Arg.var (BitVec.ofNat 64 srcN)) (Arg.imm 2) fun p_16 =>
             qIdx (Arg.var arPtr) (Arg.var p_16.fst) fun p_18 =>
             Expr.load i32 (Arg.var p_18.fst) fun ld_7 =>
             qTrunc (BitVec.ofNat 64 srcN) fun p_19 =>
             Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
               (Arg.var hp, Arg.var p_19.fst, ()) fun p_20 =>
             qZext p_20.fst fun p_21 =>
             sweepLoopPostNextAst hp arPtr valsPtr rsnsPtr cv alen at_root (BitVec.ofNat 64 srcN)
               dst first_red irred redd p_21.fst ld_6 ld_7 has_iar new_unit Js J_loop))
         (Expr.jump Js (Arg.var at_root, Arg.var (BitVec.ofNat 64 srcN), Arg.var dst,
           Arg.var first_red, Arg.var irred, Arg.var redd, Arg.var has_iar,
           Arg.imm false, Arg.var new_unit, ()))) mL := by
  let hb0 := hpre.1.1.1.1
  let src := BitVec.ofNat 64 srcN
  have hal_lt0 : h0.arena_len.toNat < 2 ^ 29 := sci_al_lt29 hb0
  have hsrc_lt29 : srcN < 2 ^ 29 := Nat.lt_of_le_of_lt hsrcN_le hal_lt0
  have hsrc_tn : src.toNat = srcN := sci_ofNat64_toNat hsrc_lt29
  rcases sci_sweepLoopInv_unpack hat hinv with ⟨hL, vsL, rwL, hlp, hsrc_ref, hmL⟩
  let hC0 := hlp.1; let hbL := hC0.1.2.2; let hlenL := hC0.2.1.1; let hrelL := hC0.2.1.2
  let htailL := hlp.2.1.2.2.2
  have hL_ar : hL.arena = arPtr :=
    (cfgEq_fields hrelL.cf.cfg).2.1.symm.trans harPtr.symm
  have harL_0 : vsL.arena.length = h0.arena_cap.toNat :=
    (hlenL .arena (by decide)).trans (congrArg BitVec.toNat (cfgEq_fields hrelL.cf.cfg).1.symm)
  rw [halenPtr]
  refine sci_jnz_ult (va := src) (vb := h0.arena_len) rfl rfl
    (fun hsrc_lt => ?_) fun hsrc_ge => ?_
  · refine head_wp_add rfl rfl <|
      sci_jnz_ugt (va := src + 3#64) (vb := h0.arena_len) rfl rfl
        (fun hsrc3_not_bv => ?_) fun hsrc3_bv => ?_
    · have hsrc3_not : h0.arena_len.toNat < src.toNat + 3 :=
        sci_bv64_add3_toNat' (hsrc_tn.symm ▸ hsrc_lt29) ▸ hsrc3_not_bv
      exact head_wp_jump rfl rfl (hJs _ _ _ _ _ _ _ _ _ _
        (sweep_exit_inv hpre hlp (hsrc_tn.symm ▸ hsrcN_le) hsrc_ref hmL hsrc3_not))
    · have hsrc3 : src.toNat + 3 ≤ h0.arena_len.toNat :=
        sci_bv64_add3_toNat' (hsrc_tn.symm ▸ hsrc_lt29) ▸ hsrc3_bv
      have hsrc_mem : src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat :=
        hsrc_ref.resolve_left (Nat.ne_of_lt hsrc_lt)
      have hs0_lt : src.toNat < vsL.arena.length :=
        harL_0.symm ▸ Nat.lt_of_lt_of_le hsrc_lt hb0.arena_len_le
      have hs2_lt : src.toNat + 2 < vsL.arena.length :=
        harL_0.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le sci_add2_lt_add3 hsrc3)
          hb0.arena_len_le
      refine sci_ld2_next hNext hbL hlenL hL_ar rfl (hsrc_tn.symm ▸ hsrc_lt29) hs0_lt hs2_lt hmL ?_
      dsimp only
      let hdr0 := vsL.arena[src.toNat]'hs0_lt
      let old_sz := vsL.arena[src.toNat + 2]'hs2_lt
      let nsrc :=
        (BitVec.ofNat 32 (arenaNextOff vsL.arena hL.arena_len.toNat src.toNat)).setWidth 64
      have hnx_b := arenaNextOff_bounds (ar := vsL.arena) (alen := hL.arena_len.toNat)
        (cref := src.toNat) (by rw [hrelL.cf.arena_len]; exact hsrc3)
      have hnx_lt : arenaNextOff vsL.arena hL.arena_len.toNat src.toNat < 2 ^ 32 := sci_lt_2p32 (by
        rw [hrelL.cf.arena_len] at hnx_b ⊢; exact Nat.lt_of_le_of_lt hnx_b.2 hal_lt0)
      have hnsrc_eq : nsrc.toNat = arenaNextOff vsL.arena hL.arena_len.toNat src.toNat := by
        dsimp only [nsrc]
        rw [sci_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnx_lt]
      have hhdr_orig : hdr0 = arenaHdr vsPre.arena src.toNat := by
        unfold arenaHdr; rw [← htailL src.toNat (Nat.le_refl _) hsrc_lt,
          List.getElem?_eq_getElem hs0_lt, Option.getD_some]
      have hsz_orig : old_sz.toNat = arenaClauseSize vsPre.arena src.toNat := by
        unfold arenaClauseSize
        rw [← htailL (src.toNat + 2) (Nat.le_add_right _ 2)
            (Nat.lt_of_lt_of_le sci_add2_lt_add3 hsrc3),
          List.getElem?_eq_getElem hs2_lt, Option.getD_some]
      have hnx_pre : nsrc.toNat = arenaNextOff vsPre.arena h0.arena_len.toNat src.toNat := by
        rw [hnsrc_eq, hrelL.cf.arena_len]; exact sci_arenaNextOff_congr_tail hsrc3 htailL
      have hnx_b0 := arenaNextOff_bounds (ar := vsPre.arena) (alen := h0.arena_len.toNat)
        (cref := src.toNat) hsrc3
      have hnx_lt0 : nsrc.toNat ≤ h0.arena_len.toNat := hnx_pre.symm ▸ hnx_b0.2
      have hnx_step : h0.arena_len.toNat - nsrc.toNat < h0.arena_len.toNat - srcN :=
        hsrc_tn ▸ hnx_pre.symm ▸ sci_sub_lt_sub (Nat.lt_of_lt_of_le sci_lt_add3 hnx_b0.1) hnx_b0.2
      have hnsrc_64 : BitVec.ofNat 64 nsrc.toNat = nsrc := sci_ofNat64_self nsrc
      rw [← halenPtr]
      exact sweepLoop_postNext_wp Γ hp arPtr valsPtr rsnsPtr cv alen mL Q X h0 hPre hL
        F0 F_cur vs0 vsPre vsL R start rwL pre_garb src dst first_red irred redd nsrc hdr0
        old_sz use_first_red at_root has_iar new_unit Js J_loop hSweep hpre harPtr hvalsPtr
        hrsnsPtr hcvPtr halenPtr hlp hsrc_lt hsrc3 hsrc_mem hhdr_orig hsz_orig hnx_pre hmL
        (fun at' dst' fr' ir' rd' iar' uns' nu' mE he =>
          hJs at' src dst' fr' ir' rd' iar' uns' nu' mE he)
        (fun at' dst' fr' ir' rd' iar' nu' m' hat' hinv' =>
          hnsrc_64 ▸ hLoop (at', nsrc.toNat, dst', fr', ir', rd', iar', nu') m'
            hnx_step ⟨hnx_lt0, hat', hnsrc_64.symm ▸ hinv'⟩)
  · exact head_wp_jump rfl rfl (hJs _ _ _ _ _ _ _ _ _ _
      (sweep_exit_inv hpre hlp (hsrc_tn.symm ▸ hsrcN_le) hsrc_ref hmL
        (Nat.lt_of_le_of_lt hsrc_ge sci_lt_add3)))

private theorem sweepLoop_wp (Γ : Env) (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hSweep : Γ.Has "kissat_sparse_sweep_clause" sparseSweepClauseSpec)
    (hp arPtr valsPtr rsnsPtr cv alen : BitVec 64) (m0 : Mem 64) (Q : Post [i64]) (X : XPost)
    (h0 hPre : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs0 vsPre : ArrVals)
    (R : Mem 64 → Prop) (start pre_garb : Nat) (arInit : Bool)
    (srcInit dstInit frInit irInit rdInit : BitVec 64) (iarInit nuInit : Bool)
    (use_first_red : Bool)
    (hpre : SciPreCtx F0 F_cur h0 hPre vs0 vsPre start pre_garb use_first_red)
    (harPtr : arPtr = h0.arena) (hvalsPtr : valsPtr = h0.values) (hrsnsPtr : rsnsPtr = h0.reason)
    (hcvPtr : cv = h0.cur_vars) (halenPtr : alen = h0.arena_len)
    (hat_init : ∃ (hR : FullHdr) (QR : Mem 64 → Prop), (Eq (hR.At hp) ⋆ QR) m0 ∧
      arInit = decide (hR.cur_level = 0#64))
    (hinit : SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start srcInit dstInit frInit
      iarInit false nuInit m0)
    (Js : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (hJs : ∀ (at_root' : Bool) (src' dst' first_red' irred' redd' : BitVec 64)
        (has_iar' unsat' new_unit' : Bool) mE,
      SweepExitInv hp F0 F_cur h0 hPre vs0 vsPre R start dst' first_red' irred' redd' pre_garb
        use_first_red at_root' has_iar' unsat' new_unit' mE →
      Js (at_root', src', dst', first_red', irred', redd', has_iar', unsat', new_unit', ()) mE) :
    wp Γ Q X
      (sweepLoopAst hp arPtr valsPtr rsnsPtr cv alen Js (Arg.var arInit) (Arg.var srcInit)
        (Arg.var dstInit) (Arg.var frInit) (Arg.var irInit) (Arg.var rdInit)
        (Arg.var iarInit) (Arg.var nuInit)) m0 := by
  unfold sweepLoopAst
  refine wp_while_state
    (fun s : Bool × Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Bool × Bool =>
      (s.1, BitVec.ofNat 64 s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1,
        s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2, PUnit.unit))
    (fun s => h0.arena_len.toNat - s.2.1)
    (fun s mL => s.2.1 ≤ h0.arena_len.toNat ∧
      (∃ (hR : FullHdr) (QR : Mem 64 → Prop), (Eq (hR.At hp) ⋆ QR) mL ∧
        s.1 = decide (hR.cur_level = 0#64)) ∧
      SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start (BitVec.ofNat 64 s.2.1)
        s.2.2.1 s.2.2.2.1 s.2.2.2.2.2.2.1 false s.2.2.2.2.2.2.2 mL) ?_ ?_
  · intro J_loop hL_entry
    have hsrc0 : BitVec.ofNat 64 srcInit.toNat = srcInit := sci_ofNat64_self srcInit
    refine head_wp_jump rfl rfl ?_
    dsimp only [vals, Arg.val]; rw [← hsrc0]
    exact hL_entry (arInit, srcInit.toNat, dstInit, frInit, irInit, rdInit, iarInit, nuInit) m0
      ⟨hinit.2.2.1, hat_init, hsrc0.symm ▸ hinit⟩
  · intro J_loop s mL hst hLoop
    exact sweepLoop_step_wp Γ hNext hSweep hp arPtr valsPtr rsnsPtr cv alen mL Q X
      h0 hPre F0 F_cur vs0 vsPre R start pre_garb s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1
      s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2 use_first_red hpre harPtr hvalsPtr hrsnsPtr
      hcvPtr halenPtr hst.1 hst.2.1 hst.2.2 Js J_loop hJs hLoop

/-! ## 5. Top-Level Entry Proof (`kissat_sparse_collect_impl_wp`) -/

private theorem sci_pre_enter_wp (Γ : Env) (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hp : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop)
    (use_first_red : Bool)
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h sparseCollectArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hdwl0 : (if use_first_red = true then True else 0 < h.cur_level.toNat) →
      DenseWatchLargeOk h vs)
    (hrmk0 : 0 < h.cur_level.toNat → CollectReasonsMarked h vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m)
    (Jp : Cont [i64, i64, i64])
    (hJp : ∀ p mP, PreSweepJoinInv hp F0 F_cur h vs R use_first_red p mP →
      Jp (BitVec.ofNat 64 p.1, BitVec.ofNat 64 p.2.1, BitVec.ofNat 64 p.2.2, ()) mP) :
    wp Γ Q X
      (Expr.jnz (Arg.var use_first_red)
        (qAdd (Arg.var hp) (Arg.imm 480) fun p_9 => Expr.load i64 (Arg.var p_9.fst) fun ld_6 =>
         qCmp .ugt (Arg.var ld_6) (Arg.imm 0) fun p_10 =>
         Expr.jnz (Arg.var p_10.fst)
           (qAdd (Arg.var hp) (Arg.imm 480) fun p_11 => Expr.load i64 (Arg.var p_11.fst) fun ld_7 =>
            qCmp .ult (Arg.var ld_7) (Arg.var h.arena_len) fun p_12 =>
            Expr.jnz (Arg.var p_12.fst)
              (qAdd (Arg.var hp) (Arg.imm 480) fun p_13 =>
               Expr.load i64 (Arg.var p_13.fst) fun ld_8 => preSweepAst hp h.arena ld_8 Jp)
              (Expr.jump Jp (Arg.imm 0, Arg.imm 0, Arg.imm 0, ())))
           (Expr.jump Jp (Arg.imm 0, Arg.imm 0, Arg.imm 0, ())))
        (Expr.jump Jp (Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))) m := by
  have hzero : wp Γ Q X (Expr.jump Jp (Arg.imm 0, Arg.imm 0, Arg.imm 0, ())) m :=
    head_wp_jump rfl rfl (hJp (0, 0, 0) m
      (preSweep_zero_ok (use_first_red := use_first_red) hb hlen hw hnd hrmk0 hm))
  refine head_wp_jnz (vc := use_first_red) rfl (fun hufr => ?_) (fun _ => hzero)
  refine sci_ld_hdr (by decide) (FullHdr.slice_first_reducible h) (sc_sep_assoc_r hm) <|
    sci_jnz_ugt (va := h.first_reducible) (vb := 0#64) rfl rfl (fun hfp_pos => ?_) (fun _ => hzero)
  refine sci_ld_hdr (by decide) (FullHdr.slice_first_reducible h) (sc_sep_assoc_r hm) <|
    sci_jnz_ult (va := h.first_reducible) (vb := h.arena_len) rfl rfl (fun hfp_lt => ?_)
      (fun _ => hzero)
  refine sci_ld_hdr (by decide) (FullHdr.slice_first_reducible h) (sc_sep_assoc_r hm) <|
    preSweep_wp Γ hNext hp m Q X h F0 F_cur vs R use_first_red hb hlen hw hnd (Or.inl hufr)
      (hdwl0 (by rw [hufr]; trivial)) hrmk0 hfp_pos hfp_lt hm Jp hJp

private theorem sci_post_presweep_wp (Γ : Env)
    (hFlush : Γ.Has "kissat_flush_binary_watches_range" flushBinaryWatchesRangeSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hSweep : Γ.Has "kissat_sparse_sweep_clause" sparseSweepClauseSpec)
    (hMoveRed : Γ.Has "kissat_move_redundant_clauses_to_end" moveEndSpec)
    (hRewatch : Γ.Has "kissat_rewatch_clauses_range" rewatchClausesRangeSpec)
    (hp : BitVec 64) (mP : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop)
    (use_first_red : Bool) (st pi pg : Nat)
    (hb : DenseHdrBounds h) (hcap_b : h.scratch_cap.toNat < dimacsBound)
    (hlen : ArrLensOk h sparseCollectArrs vs) (hdm0 : h.dense_mode = 0#64)
    (hpre_trl : h.trail_end.toNat ≤ vs.trail.length)
    (hrmk0 : 0 < h.cur_level.toNat → CollectReasonsMarked h vs)
    (hP : PreSweepJoinInv hp F0 F_cur h vs R use_first_red (st, pi, pg) mP)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SparseCollectHdrFrame h h' → DenseHdrBounds h' → ArrLensOk h' sparseCollectArrs vs' →
      (∀ a, a ∉ sparseCollectArrs → vs' a = vs a) →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.arena_garbage.toNat ≤ h'.arena_len.toNat →
      (use_first_red = false → h.cur_level = 0#64 → h'.arena_garbage = 0#64) →
      h'.cur_level.toNat ≤ h.cur_level.toNat →
      (r = 0#64 ∨ r = 1#64 → h'.oom = 0#64) →
      (0 < h'.cur_level.toNat → r ≠ 1#64 ∧ r ≠ 2#64 ∧ h'.cur_level = h.cur_level ∧
        vs'.values = vs.values ∧ vs'.level = vs.level ∧ vs'.trail = vs.trail ∧
        vs'.trail_pos = vs.trail_pos ∧ h'.trail_end = h.trail_end ∧
        h'.unflushed = h.unflushed) →
      (h.cur_level = 0#64 → h.trail_end.toNat ≤ h'.trail_end.toNat) →
      (r = 1#64 → h'.cur_level = 0#64 ∧
        (h.cur_level = 0#64 → h.trail_end.toNat < h'.trail_end.toNat)) →
      (h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
        vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) →
      (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat, vs'.values[l]?.getD 0#8 = 1#8 ∧
        (h.cur_level = 0#64 → vs.values[l]?.getD 0#8 = 0#8)) →
      (r = 2#64 → F0.Unsat) → (r = 3#64 → h'.oom ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := []) "kissat_flush_binary_watches_range"
        (Arg.var hp, Arg.var (BitVec.ofNat 64 st), ()) fun _ =>
        Expr.group
          (fun (_ : Tup Cont [[Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool]]) =>
            Blocks.cons (fun p =>
              postSweepAst hp h.arena (BitVec.ofNat 64 st) p.snd.snd.fst p.snd.snd.snd.fst
                (BitVec.ofNat 64 pg) p.snd.snd.snd.snd.fst p.snd.snd.snd.snd.snd.fst p.fst
                p.snd.snd.snd.snd.snd.snd.fst p.snd.snd.snd.snd.snd.snd.snd.fst
                p.snd.snd.snd.snd.snd.snd.snd.snd.fst) Blocks.nil)
          fun Js =>
            sweepLoopAst hp h.arena h.values h.reason h.cur_vars h.arena_len Js.fst
              (Arg.var (h.cur_level == 0#64)) (Arg.var (BitVec.ofNat 64 st))
              (Arg.var (BitVec.ofNat 64 st)) (Arg.imm 4294967295) (Arg.var (BitVec.ofNat 64 pi))
              (Arg.imm 0) (Arg.imm false) (Arg.imm false)) mP := by
  have hst_le : st ≤ h.arena_len.toNat := hP.1
  have hpg_le : pg ≤ st := hP.2.1
  have hst_pos : 0 < st → (use_first_red = true ∨ 0 < h.cur_level.toNat) ∧ st < h.arena_len.toNat :=
    hP.2.2.1
  rcases hP.2.2.2 with ⟨arPre, hA⟩
  let hA1 := hA.2.2.2; let hA2 := hA1.2.2.2
  let vsPre := vs.set .arena arPre
  have hdm_imp : 0 < (BitVec.ofNat 64 st).toNat → h.dense_mode = 0#64 := fun _ => hdm0
  have hst_tn : (BitVec.ofNat 64 st).toNat = st :=
    sci_ofNat64_toNat (Nat.lt_of_le_of_lt hst_le (sci_al_lt29 hb))
  have hdwlF : 0 < (BitVec.ofNat 64 st).toNat → ∀ l < 2 * h.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsPre.arena h.arena_len.toNat)
        vsPre.arena h.oom h.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsPre.watch_stk
          (watchOff vsPre.watch_vec l) (watchSize vsPre.watch_vec l)) := fun hpos =>
    hA2.1 (hst_tn ▸ hpos) hdm0
  have hpg_0 : use_first_red = false → h.cur_level = 0#64 → pg = 0 := fun hf h0c => by
    by_cases hst0 : st = 0
    · exact Nat.eq_zero_of_le_zero (hst0 ▸ hpg_le)
    · exact (hst_pos (Nat.pos_of_ne_zero hst0)).1.elim
        (fun htr => absurd (hf.symm.trans htr) (by decide))
        (fun hp0 => absurd (h0c ▸ hp0) (Nat.lt_irrefl _))
  refine head_wp_call rfl (flushBinRangeSparseSpec_of_spec hFlush _ mP _ X
    ⟨h, F_cur, vsPre, R, denseHdrBounds_to_watch hb,
      col_arrLensOk_set hlen (a := .arena) hA.1, hdm_imp, hA1.2.1.watches, hdwlF, hA2.2.2,
      fun fl' wvec' wstk' wsort' wlen' wu' nb' mF hbF hlenF hlayF _ hltF hwokF hmF => ?_⟩)
  have hst_init := flush_post_ok hb hlen hdm0 hst_le hA.2.1 hA.2.2.1 hA1.1 hA1.2.1 hbF hlenF
    hlayF hltF (fun _ => hwokF hdm0) hmF
  have hpre_ctx : SciPreCtx F0 F_cur h h vs vsPre st pg use_first_red :=
    ⟨⟨⟨⟨hb, hpg_le⟩, ⟨hpg_0, hdm0⟩⟩, ⟨⟨hA1.2.1, rfl⟩, ⟨rfl, rfl⟩⟩⟩,
     ⟨⟨⟨rfl, rfl⟩, ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, hpre_trl⟩⟩,
      ⟨⟨hA.1, hA1.2.2.1⟩, ⟨fun a ha => ArrVals.get_set_ne vs ha arPre,
        fun hp0 idx hidx hlv hlg hge => hA2.2.1 hp0 (hrmk0 hp0) idx hidx hlv hlg hge⟩⟩⟩⟩
  refine wp_join_state
    (fun s : Bool × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
        Bool × Bool × Bool =>
      (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
        s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2, ()))
    (fun s mE => SweepExitInv hp F0 F_cur h h vs vsPre R st s.2.2.1 s.2.2.2.1
      s.2.2.2.2.1 s.2.2.2.2.2.1 pg use_first_red s.1 s.2.2.2.2.2.2.1
      s.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2 mE)
    (fun _ s mE hexit => postSweep_wp Γ hMoveRed hRewatch hp h.arena mE Q X h h F0 F_cur vs vsPre
      R st s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 pg use_first_red s.1 s.2.2.2.2.2.2.1
      s.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2 rfl hb hcap_b hA1.2.1 rfl rfl rfl rfl rfl hdm0
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) hexit hQ)
    fun Js hJs => sweepLoop_wp Γ hNext hSweep hp h.arena h.values h.reason h.cur_vars
      h.arena_len mF Q X h h F0 F_cur vs vsPre R st pg (h.cur_level == 0#64)
      (BitVec.ofNat 64 st) (BitVec.ofNat 64 st) 0xFFFFFFFF#64 (BitVec.ofNat 64 pi) 0#64
      false false use_first_red hpre_ctx rfl rfl rfl rfl rfl
      ⟨_, _, sc_sep_assoc_r hmF, sci_beq_eq_decide⟩ hst_init Js
      (fun at' src' dst' fr' ir' rd' iar' uns' nu' mE he =>
        hJs (at', src', dst', fr', ir', rd', iar', uns', nu') mE he)

public theorem kissat_sparse_collect_impl_wp (Γ : Env)
    (hFlush : Γ.Has "kissat_flush_binary_watches_range" flushBinaryWatchesRangeSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hSweep : Γ.Has "kissat_sparse_sweep_clause" sparseSweepClauseSpec)
    (hMoveRed : Γ.Has "kissat_move_redundant_clauses_to_end" moveEndSpec)
    (hRewatch : Γ.Has "kissat_rewatch_clauses_range" rewatchClausesRangeSpec) :
    ∀ xs m Q X, sparseCollectImplSpec xs m Q X →
      Func.wp Γ kissat_sparse_collect_impl_body xs m Q X := by
  rintro ⟨hp, use_first_red, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hs⟩
  let hb := hs.1; let hlen := hs.2.2.1
  let hs1 := hs.2.2.2; let hs2 := hs1.2.2.2
  rcases hs1.1 with ⟨dm0, oom0, _, hw_dm⟩
  have hw : CoreWitnessInv F0 F_cur h vs := sc_coreWitnessInv_of_dm_oom hs2.1 hw_dm
  have hpre_trl : h.trail_end.toNat ≤ vs.trail.length :=
    (hlen .trail (by decide)).symm ▸ Nat.le_trans hb.trail_end_le hb.cur_vars_le
  dsimp only [Func.wp, kissat_sparse_collect_impl_body]
  exact sci_entry_step (sc_sep_assoc_r hs2.2.2.1) <| wp_join_state
    (fun s : Nat × Nat × Nat =>
      (BitVec.ofNat 64 s.1, BitVec.ofNat 64 s.2.1, BitVec.ofNat 64 s.2.2, ()))
    (PreSweepJoinInv hp F0 F_cur h vs R use_first_red)
    (fun _ s mP hP =>
      sci_post_presweep_wp Γ hFlush hNext hSweep hMoveRed hRewatch hp mP Q X h F0 F_cur vs R
        use_first_red s.1 s.2.1 s.2.2 hb hs.2.1 hlen hs2.1 hpre_trl hs2.2.1 hP hs2.2.2.2)
    (fun Jp hJp => sci_pre_enter_wp Γ hNext hp m Q X h F0 F_cur vs R use_first_red hb hlen hw
      hs1.2.2.1 hs1.2.1 hs2.2.1 hs2.2.2.1 Jp hJp)

end LeanQbe.T.Examples.Kissat.Proofs.Collect
