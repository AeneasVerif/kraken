/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
public import LeanQbe.T.Examples.Kissat.Src.Watch
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.RefLemmas

/-!
# WP Soundness Proof for `kissat_has_ternary` (`Proofs.Watch.kissat_has_ternary`)

Verifies `Src.Watch.kissat_has_ternary_body` against `Spec.Watch.hasTernarySpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch LeanQbe.T.Examples.Kissat.Src.Watch
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat`, `BitVec` & `O(1)` Head-Step Micro-Kit -/

private theorem ht_cr_lt {cr n : Nat} (h : cr + 3 ≤ n) : cr < n :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) h

private theorem ht_cr2_lt {cr n : Nat} (h : cr + 3 ≤ n) : cr + 2 < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) cr) h

private theorem ht_wvec_lt {x cv mv : Nat} (hx : x < 2 * cv) (hcv : cv ≤ mv) :
    2 * x + 1 < 4 * mv := by
  have h1 : 2 * (x + 1) ≤ 2 * (2 * mv) :=
    Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_left 2 hcv)))
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) (2 * x)) h1

private theorem ht_ofNat_succ (w k : Nat) :
    BitVec.ofNat w k + 1 = BitVec.ofNat w (k + 1) := (BitVec.ofNat_add k 1).symm

private theorem ht_mul4_ofNat (k : Nat) :
    BitVec.ofNat 64 k * 4#64 = BitVec.ofNat 64 (4 * k) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm, Nat.mul_mod_mod])

private theorem ht_zext64_eq (x : BitVec 32) : x.setWidth 64 = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by
    rw [Common.bv32_setWidth64_toNat, bv64_ofNat_toNat (Nat.lt_trans x.isLt (by decide))])

private theorem ht_zext64_add (x : BitVec 32) (k : Nat) :
    x.setWidth 64 + BitVec.ofNat 64 k = BitVec.ofNat 64 (x.toNat + k) := by
  rw [ht_zext64_eq, ← BitVec.ofNat_add]

private theorem ht_shl1_lit (x : BitVec 32) :
    x.setWidth 64 <<< (1 : Nat) = BitVec.ofNat 64 (2 * x.toNat) :=
  BitVec.eq_of_toNat_eq (by
    have hx2 : 2 * x.toNat < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left x.isLt (by decide : 0 < 2)) (by decide)
    rw [Common.bv64_shl1_nat_toNat (by rw [Common.bv32_setWidth64_toNat]; exact hx2),
      Common.bv32_setWidth64_toNat, bv64_ofNat_toNat hx2])

private theorem ht_or_and_zero {x m k : BitVec 32} (hm : m &&& k = 0#32) :
    (x ||| m) &&& k = x &&& k := by
  rw [BitVec.and_or_distrib_right, hm, BitVec.or_zero]

private theorem ht_or_and_ne_zero (x y k : BitVec 32) (h : (x ||| y) &&& k ≠ 0#32) :
    x &&& k ≠ 0#32 ∨ y &&& k ≠ 0#32 :=
  Classical.or_iff_not_imp_left.mpr fun hx hy => h (by
    rw [BitVec.and_or_distrib_right, Classical.not_not.mp hx, hy, BitVec.or_zero])

private theorem ht_proj_mem {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h hasTernaryArrs vs ⋆ R) m) :
    (∃ R1, (Eq (h.At hp) ⋆ R1) m) ∧ (∃ R2, (array (t := i8) h.values vs.values ⋆ R2) m) ∧
    (∃ R3, (array (t := i32) h.watch_vec vs.watch_vec ⋆ R3) m) ∧
    (∃ R4, (array (t := i32) h.arena vs.arena ⋆ R4) m) ∧
    (∃ R5, (array (t := i32) h.watch_stk vs.watch_stk ⋆ R5) m) := by
  change (Eq (h.At hp) ⋆ (array (t := i8) h.values vs.values ⋆ (array (t := i32) h.watch_vec
    vs.watch_vec ⋆ (array (t := i32) h.arena vs.arena ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
    emp)))) ⋆ R) m at hm
  rw [sep_emp, sep_assoc] at hm; have h1 : ∃ R1, (Eq (h.At hp) ⋆ R1) m := ⟨_, hm⟩
  rw [sep_comm, sep_assoc, sep_assoc] at hm
  have h2 : ∃ R2, (array (t := i8) h.values vs.values ⋆ R2) m := ⟨_, hm⟩
  rw [sep_comm, sep_assoc, sep_assoc] at hm
  have h3 : ∃ R3, (array (t := i32) h.watch_vec vs.watch_vec ⋆ R3) m := ⟨_, hm⟩
  rw [sep_comm, sep_assoc, sep_assoc] at hm
  have h4 : ∃ R4, (array (t := i32) h.arena vs.arena ⋆ R4) m := ⟨_, hm⟩
  rw [sep_comm, sep_assoc] at hm; exact ⟨h1, h2, h3, h4, _, hm⟩

section StepKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem ht_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add (va := hp) (vb := BitVec.ofNat 64 off) rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)

private theorem ht_ld_u32 {R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {k : BitVec 32 → Expr Val Cont rs} (hn : idx = BitVec.ofNat 64 n)
    (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p =>
      .load i32 (.var p.fst) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx * 4#64) rfl rfl <|
    wp_load_array (t := i32) (by decide)
      (show base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) by rw [hn, ht_mul4_ofNat])
      hlt hm hk

private theorem ht_ld_val {R : Mem 64 → Prop} {base : BitVec 64} {vals : List (BitVec 8)}
    {x : BitVec 32} {k : BitVec 8 → Expr Val Cont rs} (hlt : x.toNat < vals.length)
    (hm : (array (t := i8) base vals ⋆ R) m) (hk : wp Γ Q X (k (vals[x.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.fst, ())) fun p2 =>
      .load i8 (.var p2.fst) k) m :=
  head_wp_zext (va := x) rfl (by decide) <|
    head_wp_add (va := base) (vb := x.setWidth 64) rfl rfl <|
    wp_load_array (t := i8) (by decide)
      (congrArg (base + ·) (by rw [ht_zext64_eq, show i8.bytes = 1 from rfl, Nat.one_mul]))
      hlt hm hk

private theorem ht_ld_wvec_sz {R : Mem 64 → Prop} {base : BitVec 64} {wvec : List (BitVec 32)}
    {x : BitVec 32} {k : BitVec 32 → Expr Val Cont rs} (hlt : 2 * x.toNat + 1 < wvec.length)
    (hm : (array (t := i32) base wvec ⋆ R) m)
    (hk : wp Γ Q X (k (wvec[2 * x.toNat + 1]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p1 =>
      .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun p2 =>
      .let_ (Op.mk (.shl i64) (.var p1.fst, .var p2.fst, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (.var p3.fst, .imm 1#64, ())) fun p4 =>
      .let_ (Op.mk (.mul i64) (.var p4.fst, .imm 4#64, ())) fun p5 =>
      .let_ (Op.mk (.add i64) (.var base, .var p5.fst, ())) fun p6 =>
      .load i32 (.var p6.fst) k) m :=
  head_wp_zext (va := x) rfl (by decide) <| head_wp_sext (va := 1#32) rfl (by decide) <|
    head_wp_shl_imm (va := x.setWidth 64) (c := 1) rfl (by decide) <|
    head_wp_add (va := x.setWidth 64 <<< (1 : Nat)) (vb := 1#64) rfl rfl <|
    ht_ld_u32 (by rw [ht_shl1_lit]; exact ht_ofNat_succ 64 (2 * x.toNat)) hlt hm hk

private theorem ht_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem ht_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem ht_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat < b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))

private theorem ht_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem ht_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem ht_i8_cmp0 {o : CmpOp} {lv : BitVec 8} {e₁ e₂ : Expr Val Cont rs}
    (hT : o.evalBits (lv.signExtend 32) 0#32 = true → wp Γ Q X e₁ m)
    (hF : o.evalBits (lv.signExtend 32) 0#32 = false → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p0 =>
      .let_ (Op.mk (.sext 8 32) (.var lv, ())) fun p1 =>
      .let_ (Op.mk (.sext 8 32) (.var p0.fst, ())) fun p2 =>
      .let_ (Op.mk (.cmp o i32 .bool rfl) (.var p1.fst, .var p2.fst, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_trunc (va := 0#32) rfl (by decide) <| head_wp_sext (va := lv) rfl (by decide) <|
    head_wp_sext (va := 0#8) rfl (by decide) <|
    head_wp_cmp_bits (va := lv.signExtend 32) (vb := 0#32) rfl rfl <| head_wp_jnz rfl hT hF

private theorem ht_guard_val_ne0 {R : Mem 64 → Prop} {base : BitVec 64} {vals : List (BitVec 8)}
    {x : BitVec 32} {eF eC : Expr Val Cont rs} (hlt : x.toNat < vals.length)
    (hm : (array (t := i8) base vals ⋆ R) m) (hF : wp Γ Q X eF m) (hC : wp Γ Q X eC m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.fst, ())) fun p2 =>
      .load i8 (.var p2.fst) fun lv =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p3 =>
      .let_ (Op.mk (.sext 8 32) (.var lv, ())) fun p4 =>
      .let_ (Op.mk (.sext 8 32) (.var p3.fst, ())) fun p5 =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p4.fst, .var p5.fst, ())) fun p6 =>
      .jnz (.var p6.fst) eF eC) m :=
  ht_ld_val hlt hm <| ht_i8_cmp0 (fun _ => hF) fun _ => hC

private theorem ht_guard_clause {hdr sz : BitVec 32} {eSkip eC : Expr Val Cont rs}
    (hSkip : wp Γ Q X eSkip m) (hC : (hdr &&& 4718592#32) = 0#32 → wp Γ Q X eC m) :
    wp Γ Q X (.let_ (Op.mk (.or i32) (.imm 524288#32, .imm 4194304#32, ())) fun p1 =>
      .let_ (Op.mk (.and i32) (.var hdr, .var p1.fst, ())) fun p2 =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p2.fst, .imm 0#32, ())) fun p3 =>
      .jnz (.var p3.fst) eSkip
        (.let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var sz, .imm 3#32, ())) fun p4 =>
         .jnz (.var p4.fst) eSkip eC)) m :=
  head_wp_or (va := 524288#32) (vb := 4194304#32) rfl rfl <|
    head_wp_and (va := hdr) (vb := 4718592#32) rfl rfl <|
    ht_jnz_ne (fun _ => hSkip) fun h0 => ht_jnz_ult (fun _ => hSkip) fun _ => hC h0

end StepKit

/-! ## 1. Pure Clause-Scan Invariant & Lemmas -/

private theorem modeWatchesInv_to_watches {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (h : ModeWatchesInv F_cur cv al wl dm ar wvec wstk) :
    WatchesInv F_cur cv al wl ar wvec wstk := by
  by_cases hdm : dm = 0#64 <;> simp only [ModeWatchesInv, hdm, ↓reduceIte] at h
  · exact h
  · exact ⟨h.layout, fun l hl => denseWatchSliceOk_to_watchSliceOk (h.slices l hl)⟩

private def HtClauseInv (vals : List (BitVec 8)) (ar : List (BitVec 32))
    (a b cl : BitVec 32) (cr sz nf : Nat) (mask : BitVec 32) (i : Nat) : Prop :=
  nf ≤ 3 ∧ i ≤ sz ∧
  (∀ k < i, vals[(ar[cr + 3 + k]?.getD 0#32).toNat]?.getD 0#8 ≠ 1#8) ∧
  nf = (((arenaClauseLits ar cr).take i).filter (fun l => vals[l]?.getD 0#8 == 0#8)).length ∧
  ((mask &&& 1#32) ≠ 0#32 → a.toNat ∈ ((arenaClauseLits ar cr).take i).filter
    (fun l => vals[l]?.getD 0#8 == 0#8)) ∧
  ((mask &&& 2#32) ≠ 0#32 → b.toNat ∈ ((arenaClauseLits ar cr).take i).filter
    (fun l => vals[l]?.getD 0#8 == 0#8)) ∧
  ((mask &&& 4#32) ≠ 0#32 → cl.toNat ∈ ((arenaClauseLits ar cr).take i).filter
    (fun l => vals[l]?.getD 0#8 == 0#8))

private theorem ht_lits_take_succ {ar : List (BitVec 32)} {cr i : Nat}
    (hbd : cr + 3 + arenaClauseSize ar cr ≤ ar.length) (hi : i < arenaClauseSize ar cr) :
    (arenaClauseLits ar cr).take (i + 1) =
      (arenaClauseLits ar cr).take i ++
        [(ar[cr + 3 + i]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (cr + 3)) hbd)).toNat] := by
  have hlen : (arenaClauseLits ar cr).length = arenaClauseSize ar cr := by
    unfold arenaClauseLits; rw [List.length_map, List.length_take, List.length_drop]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le' hbd)
  rw [List.take_add_one, List.getElem?_eq_getElem (hlen.symm ▸ hi), Option.toList_some]
  unfold arenaClauseLits; rw [List.getElem_map, List.getElem_take, List.getElem_drop]

private theorem ht_clause_step_skip {vals : List (BitVec 8)} {ar : List (BitVec 32)}
    {a b cl : BitVec 32} {cr sz i nf : Nat} {mask : BitVec 32}
    (hsz : sz = arenaClauseSize ar cr) (hbd : cr + 3 + sz ≤ ar.length) (hi : i < sz)
    (hinv : HtClauseInv vals ar a b cl cr sz nf mask i) {v : BitVec 8}
    (hv_eq : v = vals[(ar[cr + 3 + i]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (cr + 3))
      hbd)).toNat]?.getD 0#8) (hne1 : v ≠ 1#8) (hne0 : v ≠ 0#8) :
    HtClauseInv vals ar a b cl cr sz nf mask (i + 1) := by
  obtain ⟨hnf3, _, hnosat, hnf, ha, hb, hc⟩ := hinv
  have htk := ht_lits_take_succ (ar := ar) (cr := cr) (i := i) (hsz ▸ hbd) (hsz ▸ hi)
  have hfilt : ((arenaClauseLits ar cr).take (i + 1)).filter (fun l => vals[l]?.getD 0#8 == 0#8) =
      ((arenaClauseLits ar cr).take i).filter (fun l => vals[l]?.getD 0#8 == 0#8) := by
    rw [htk, List.filter_append, List.filter_cons, ← hv_eq, beq_false_of_ne hne0,
      ite_eq_right Bool.false_ne_true, List.filter_nil, List.append_nil]
  refine ⟨hnf3, Nat.succ_le_of_lt hi, fun k hk => ?_, hfilt ▸ hnf, hfilt ▸ ha, hfilt ▸ hb,
    hfilt ▸ hc⟩
  by_cases hki : k = i
  · subst hki; have hlt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (cr + 3)) hbd
    rw [List.getElem?_eq_getElem hlt, Option.getD_some, ← hv_eq]; exact hne1
  · exact hnosat k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hki)

private theorem ht_clause_step_unassigned {vals : List (BitVec 8)} {ar : List (BitVec 32)}
    {a b cl : BitVec 32} {cr sz i nf : Nat} {mask hit : BitVec 32}
    (hsz : sz = arenaClauseSize ar cr) (hbd : cr + 3 + sz ≤ ar.length) (hi : i < sz)
    (hnf3 : nf + 1 ≤ 3) (hinv : HtClauseInv vals ar a b cl cr sz nf mask i)
    (hcri : cr + 3 + i < ar.length)
    (hv0 : vals[(ar[cr + 3 + i]'hcri).toNat]?.getD 0#8 = 0#8)
    (hh1 : (hit &&& 1#32) ≠ 0#32 → ar[cr + 3 + i]'hcri = a)
    (hh2 : (hit &&& 2#32) ≠ 0#32 → ar[cr + 3 + i]'hcri = b)
    (hh4 : (hit &&& 4#32) ≠ 0#32 → ar[cr + 3 + i]'hcri = cl) :
    HtClauseInv vals ar a b cl cr sz (nf + 1) (mask ||| hit) (i + 1) := by
  obtain ⟨_, _, hnosat, hnf, ha, hb, hc⟩ := hinv
  have htk := ht_lits_take_succ (ar := ar) (cr := cr) (i := i) (hsz ▸ hbd) (hsz ▸ hi)
  let lit := (ar[cr + 3 + i]'hcri).toNat
  have hfilt : ((arenaClauseLits ar cr).take (i + 1)).filter (fun l => vals[l]?.getD 0#8 == 0#8) =
      ((arenaClauseLits ar cr).take i).filter (fun l => vals[l]?.getD 0#8 == 0#8) ++ [lit] := by
    rw [htk, List.filter_append, List.filter_cons, hv0, beq_self_eq_true, ite_eq_left rfl,
      List.filter_nil]
  have step : ∀ {k t : BitVec 32},
      ((mask &&& k) ≠ 0#32 → t.toNat ∈ ((arenaClauseLits ar cr).take i).filter
        (fun l => vals[l]?.getD 0#8 == 0#8)) →
      ((hit &&& k) ≠ 0#32 → ar[cr + 3 + i]'hcri = t) →
      (((mask ||| hit) &&& k) ≠ 0#32 → t.toNat ∈ ((arenaClauseLits ar cr).take (i + 1)).filter
        (fun l => vals[l]?.getD 0#8 == 0#8)) := fun hm hh h => by
    rw [hfilt, List.mem_append, List.mem_singleton]
    exact (ht_or_and_ne_zero mask hit _ h).elim (fun h1 => .inl (hm h1))
      (fun h2 => .inr (congrArg BitVec.toNat (hh h2)).symm)
  refine ⟨hnf3, Nat.succ_le_of_lt hi, fun k hk => ?_, ?_, step ha hh1, step hb hh2, step hc hh4⟩
  · by_cases hki : k = i
    · subst hki; rw [List.getElem?_eq_getElem hcri, Option.getD_some, hv0]; decide
    · exact hnosat k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hki)
  · rw [hfilt, List.length_append, List.length_singleton, hnf]

private theorem ht_one_of_three {u v w x y z : Nat} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x = u ∨ x = v ∨ x = w) (hy : y = u ∨ y = v ∨ y = w) (hz : z = u ∨ z = v ∨ z = w) :
    u = x ∨ u = y ∨ u = z := by
  rcases hx with rfl | hx; · exact .inl rfl
  rcases hy with rfl | hy; · exact .inr (.inl rfl)
  rcases hz with rfl | hz; · exact .inr (.inr rfl)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  all_goals first | exact absurd rfl hxy | exact absurd rfl hxz | exact absurd rfl hyz

private theorem ht_three_elem {u v w x y z : Nat} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∈ [u, v, w]) (hy : y ∈ [u, v, w]) (hz : z ∈ [u, v, w]) :
    ∀ l ∈ [u, v, w], l = x ∨ l = y ∨ l = z := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hz ⊢
  have r1 : ∀ {a}, a = u ∨ a = v ∨ a = w → a = v ∨ a = u ∨ a = w := fun h =>
    h.elim (fun e => .inr (.inl e)) (fun h => h.elim .inl (fun e => .inr (.inr e)))
  have r2 : ∀ {a}, a = u ∨ a = v ∨ a = w → a = w ∨ a = u ∨ a = v := fun h =>
    h.elim (fun e => .inr (.inl e)) (fun h => h.elim (fun e => .inr (.inr e)) .inl)
  rintro l (rfl | rfl | rfl)
  · exact ht_one_of_three hxy hxz hyz hx hy hz
  · exact ht_one_of_three hxy hxz hyz (r1 hx) (r1 hy) (r1 hz)
  · exact ht_one_of_three hxy hxz hyz (r2 hx) (r2 hy) (r2 hz)

private theorem ht_len3_eq {xs : List Nat} (h : xs.length = 3) : ∃ u v w, xs = [u, v, w] := by
  cases xs with
  | nil => exact absurd (show 0 = 3 from h) (by decide)
  | cons u t1 => cases t1 with
    | nil => exact absurd (show 1 = 3 from h) (by decide)
    | cons v t2 => cases t2 with
      | nil => exact absurd (show 2 = 3 from h) (by decide)
      | cons w t3 => cases t3 with
        | nil => exact ⟨u, v, w, rfl⟩
        | cons _ _ => exact absurd h (Nat.ne_of_gt (Nat.succ_lt_succ (Nat.succ_lt_succ
            (Nat.succ_lt_succ (Nat.zero_lt_succ _)))))

private theorem ht_garb_false {ar : List (BitVec 32)} {cr : Nat}
    (hcr : cr < ar.length) (h : ar[cr] &&& 4718592#32 = 0#32) :
    arenaClauseGarb ar cr = false := by
  unfold arenaClauseGarb arenaHdr; rw [List.getElem?_eq_getElem hcr, Option.getD_some]
  have h5 : ar[cr] &&& 524288#32 = 0#32 := by
    rw [show (524288#32 : BitVec 32) = 4718592#32 &&& 524288#32 by decide,
      ← BitVec.and_assoc, h, BitVec.zero_and]
  rw [h5]; rfl

private theorem ht_clauseLits_mem_iff {ar : List (BitVec 32)} {cr l : Nat}
    (hbd : cr + 3 + arenaClauseSize ar cr ≤ ar.length) :
    l ∈ arenaClauseLits ar cr ↔
      ∃ k < arenaClauseSize ar cr, (ar[cr + 3 + k]?.getD 0#32).toNat = l := by
  unfold arenaClauseLits; rw [List.mem_map]; constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take, List.length_drop] at hk
    have hkl : k < arenaClauseSize ar cr := Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
    refine ⟨k, hkl, ?_⟩; rw [List.getElem_take, List.getElem_drop] at hkx
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkl (cr + 3)) hbd),
      Option.getD_some, hkx]
  · rintro ⟨k, hk, hkl⟩
    have hlt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (cr + 3)) hbd
    have hk_d : k < (List.take (arenaClauseSize ar cr) (List.drop (cr + 3) ar)).length := by
      rw [List.length_take, List.length_drop]
      exact Nat.lt_min.mpr ⟨hk, Nat.lt_sub_of_add_lt (Nat.add_comm _ _ ▸ hlt)⟩
    refine ⟨ar[cr + 3 + k]'hlt, List.mem_iff_getElem.mpr ⟨k, hk_d, ?_⟩, ?_⟩
    · rw [List.getElem_take, List.getElem_drop]
    · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hkl; exact hkl

private theorem ht_clause_post {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {ar : List (BitVec 32)} {a b cl : BitVec 32} {cr sz : Nat}
    (hac : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hvs : WatchLevel0ValsSound F_cur h.cur_vars.toNat vals)
    (hcr : cr ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hng : arenaClauseGarb ar cr = false) (hsz : sz = arenaClauseSize ar cr)
    (hbd : cr + 3 + sz ≤ ar.length) (hab : a ≠ b) (hac_ne : a ≠ cl) (hbc : b ≠ cl)
    (hinv : HtClauseInv vals ar a b cl cr sz 3 7#32 sz) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat, cl.toNat]) := by
  obtain ⟨_, _, hnosat, hnf, ha, hb, hc⟩ := hinv
  have hlen : (arenaClauseLits ar cr).length = sz := by
    rw [hsz] at hbd ⊢; unfold arenaClauseLits
    rw [List.length_map, List.length_take, List.length_drop]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le' hbd)
  rw [List.take_of_length_le (Nat.le_of_eq hlen)] at hnf ha hb hc
  obtain ⟨u, v, w, hfilt⟩ := ht_len3_eq hnf.symm
  refine entails_of_mem_or_false (hac.entails cr hcr hng) fun l hl => ?_
  have hl_lt : l < 2 * h.cur_vars.toNat := hac.lits_lt cr hcr hng l hl
  rcases (ht_clauseLits_mem_iff (hsz ▸ hbd)).mp hl with ⟨k, hk, hlk⟩
  have hns : vals[l]?.getD 0#8 ≠ 1#8 := by rw [← hlk]; exact hnosat k (hsz ▸ hk)
  rcases hvs.domain l hl_lt with h0 | h1 | hff
  · have hmem : l ∈ [u, v, w] := hfilt ▸ List.mem_filter.mpr ⟨hl, by rw [h0]; rfl⟩
    rcases ht_three_elem (fun e => hab (BitVec.eq_of_toNat_eq e))
        (fun e => hac_ne (BitVec.eq_of_toNat_eq e)) (fun e => hbc (BitVec.eq_of_toNat_eq e))
        (hfilt ▸ ha (by decide)) (hfilt ▸ hb (by decide)) (hfilt ▸ hc (by decide)) l hmem with
      rfl | rfl | rfl
    · exact .inl List.mem_cons_self
    · exact .inl (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact absurd h1 hns
  · exact .inr (hvs.false_sound l hl_lt hff)

/-! ## 2. Factored Min-Watch Selector (`ht_min_watch_step`) -/

private theorem ht_min_watch_step {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {Rv Rw : Mem 64 → Prop} {valsPtr wvecPtr nlits : BitVec 64}
    {vals : List (BitVec 8)} {wvec : List (BitVec 32)} {cv mv : Nat}
    {x curScan curMin : BitVec 32} {J : Cont [i32, i32]}
    (hnlits : nlits.toNat = 2 * cv) (hcv : cv ≤ mv)
    (hv : vals.length = 2 * mv) (hwv : wvec.length = 4 * mv)
    (hm_vals : (array (t := i8) valsPtr vals ⋆ Rv) m)
    (hm_wvec : (array (t := i32) wvecPtr wvec ⋆ Rw) m)
    (hretF : wp Γ Q X (.ret (.imm false, ())) m) (hcur : J (curScan, curMin, ()) m)
    (hx_ok : x.toNat < 2 * cv → ∀ hlt : 2 * x.toNat + 1 < wvec.length,
      J (x, wvec[2 * x.toNat + 1]'hlt, ()) m) :
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p1 =>
       .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p1.fst, .var nlits, ())) fun p2 =>
       .jnz (.var p2.fst)
         (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p3 =>
          .let_ (Op.mk (.add i64) (.var valsPtr, .var p3.fst, ())) fun p4 =>
          .load i8 (.var p4.fst) fun lv =>
          .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p5 =>
          .let_ (Op.mk (.sext 8 32) (.var lv, ())) fun p6 =>
          .let_ (Op.mk (.sext 8 32) (.var p5.fst, ())) fun p7 =>
          .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p6.fst, .var p7.fst, ())) fun p8 =>
          .jnz (.var p8.fst) (.ret (.imm false, ()))
            (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p9 =>
             .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun p10 =>
             .let_ (Op.mk (.shl i64) (.var p9.fst, .var p10.fst, ())) fun p11 =>
             .let_ (Op.mk (.add i64) (.var p11.fst, .imm 1#64, ())) fun p12 =>
             .let_ (Op.mk (.mul i64) (.var p12.fst, .imm 4#64, ())) fun p13 =>
             .let_ (Op.mk (.add i64) (.var wvecPtr, .var p13.fst, ())) fun p14 =>
             .load i32 (.var p14.fst) fun xsz =>
             .group (sig := [[i32, i32]])
               (fun _ => .cons (fun p => .jump J (.var p.fst, .var p.snd.fst, ())) .nil)
               (fun Js =>
                 .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var xsz, .var curMin, ())) fun p15 =>
                 .jnz (.var p15.fst) (.jump Js.fst (.var x, .var xsz, ()))
                   (.jump Js.fst (.var curScan, .var curMin, ())))))
         (.jump J (.var curScan, .var curMin, ()))) m := by
  refine head_wp_zext (va := x) rfl (by decide) <| ht_jnz_ult (fun hlt => ?_) (fun _ => hcur)
  dsimp only [Arg.val] at hlt; rw [Common.bv32_setWidth64_toNat, hnlits] at hlt
  have hx_v : x.toNat < vals.length :=
    hv.symm ▸ Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left 2 hcv)
  have hx_w1 : 2 * x.toNat + 1 < wvec.length := hwv.symm ▸ ht_wvec_lt hlt hcv
  refine ht_guard_val_ne0 hx_v hm_vals hretF <| ht_ld_wvec_sz hx_w1 hm_wvec ?_
  refine wp_join_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
    (fun st => (st.1, st.2, ())) (fun st => J (st.1, st.2, ()) m)
    (fun _ st hst => by rw [Blocks.get_here]; exact hst) fun _ hJs =>
      ht_jnz_ult (fun _ => hJs (x, wvec[2 * x.toNat + 1]'hx_w1) (hx_ok hlt hx_w1))
        (fun _ => hJs (curScan, curMin) hcur)

/-! ## 3. Main WP Proof (`kissat_has_ternary_wp`) -/

/-- FrameCalc WP soundness proof for `kissat_has_ternary` against
`Spec.Watch.hasTernarySpec`. -/
public theorem kissat_has_ternary_wp (Γ : Env) :
    ∀ a m Q X, hasTernarySpec a m Q X →
      Func.wp Γ kissat_has_ternary_body a m Q X := by
  rintro ⟨hp, a, b, cl, ⟨⟩⟩ m0 Q X ⟨h, F_cur, vs, R, hb, hlen, hac, _hnd, hmw, hvs, ha_lt, hm0, hQ⟩
  obtain ⟨⟨_, hm_hdr⟩, ⟨_, hm_vals⟩, ⟨_, hm_wvec⟩, ⟨_, hm_ar⟩, ⟨_, hm_wstk⟩⟩ := ht_proj_mem hm0
  have hmx_lt : h.max_vars.toNat < 2 ^ 30 := Nat.lt_trans hb.hdr.max_vars_lt (by decide)
  have hwc_lt : h.wcap.toNat < 2 ^ 30 := Nat.lt_trans hb.hdr.wcap_lt (by decide)
  have hac_lt : h.arena_cap.toNat < 2 ^ 30 := Nat.lt_trans hb.arena_cap_lt (by decide)
  have hcv_le := hb.hdr.cur_vars_le; have hwl_le := hb.hdr.wlen_le; have hal_le := hb.arena_len_le
  have hv : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hwv : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have har : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hwl : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hwat := modeWatchesInv_to_watches hmw
  have hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    Common.bv64_shl1_nat_toNat (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_of_le_of_lt hcv_le hmx_lt) (by decide : 0 < 2)) (by decide))
  have ha_v : a.toNat < vs.values.length :=
    hv.symm ▸ Nat.lt_of_lt_of_le ha_lt (Nat.mul_le_mul_left 2 hcv_le)
  have ha_w1 : 2 * a.toNat + 1 < vs.watch_vec.length := hwv.symm ▸ ht_wvec_lt ha_lt hcv_le
  have hretF : wp Γ Q X (.ret (.imm false, ())) m0 :=
    head_wp_ret rfl (hQ false fun h => Bool.noConfusion h)
  let ScanOk (st : BitVec 32 × BitVec 32) : Prop :=
    st.1.toNat < 2 * h.cur_vars.toNat ∧ st.2 = vs.watch_vec[2 * st.1.toNat + 1]?.getD 0#32
  dsimp only [Func.wp, kissat_has_ternary_body]
  refine ht_ld_hdr (by decide) (FullHdr.slice_cur_vars h) hm_hdr <|
    head_wp_sext (va := 1#32) rfl (by decide) <|
    head_wp_shl_imm (va := h.cur_vars) (c := 1) rfl (by decide) <|
    head_wp_zext (va := a) rfl (by decide) <| ht_jnz_uge (fun _ => hretF) fun _ =>
    ht_ld_hdr (by decide) (FullHdr.slice_values h) hm_hdr <|
    ht_guard_val_ne0 ha_v hm_vals hretF <|
    ht_ld_hdr (by decide) (FullHdr.slice_watch_vec h) hm_hdr <| ht_ld_wvec_sz ha_w1 hm_wvec ?_
  refine wp_join_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
    (fun st => (st.1, st.2, ())) ScanOk ?_ fun _ hJb =>
      ht_min_watch_step hnlits hcv_le hv hwv hm_vals hm_wvec hretF
        (hJb (a, vs.watch_vec[2 * a.toNat + 1]'ha_w1)
          ⟨ha_lt, by rw [List.getElem?_eq_getElem ha_w1, Option.getD_some]⟩)
        fun hb_lt hb_w1 => hJb (b, vs.watch_vec[2 * b.toNat + 1]'hb_w1)
          ⟨hb_lt, by rw [List.getElem?_eq_getElem hb_w1, Option.getD_some]⟩
  rintro _ ⟨scan1, min1⟩ ⟨hsc1_lt, hmin1⟩; dsimp only at hsc1_lt hmin1; rw [Blocks.get_here]
  refine wp_join_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
    (fun st => (st.1, st.2, ())) ScanOk ?_ fun _ hJc =>
      ht_min_watch_step hnlits hcv_le hv hwv hm_vals hm_wvec hretF
        (hJc (scan1, min1) ⟨hsc1_lt, hmin1⟩)
        fun hcl_lt hcl_w1 => hJc (cl, vs.watch_vec[2 * cl.toNat + 1]'hcl_w1)
          ⟨hcl_lt, by rw [List.getElem?_eq_getElem hcl_w1, Option.getD_some]⟩
  rintro _ ⟨scan, mn⟩ ⟨hsc_lt, hmin⟩; dsimp only at hsc_lt hmin; rw [Blocks.get_here]
  have hsc_w1 : 2 * scan.toNat + 1 < vs.watch_vec.length := hwv.symm ▸ ht_wvec_lt hsc_lt hcv_le
  have hsc_w0 : 2 * scan.toNat < vs.watch_vec.length := Nat.lt_trans (Nat.lt_succ_self _) hsc_w1
  have hbd_cap : watchOff vs.watch_vec scan.toNat + watchSize vs.watch_vec scan.toNat ≤
      h.wcap.toNat := Nat.le_trans (hwat.layout.bounds scan.toNat hsc_lt) hwl_le
  have hbd_64 : watchOff vs.watch_vec scan.toNat + watchSize vs.watch_vec scan.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hbd_cap hwc_lt) (by decide)
  let off : Nat := watchOff vs.watch_vec scan.toNat
  let mnN : Nat := watchSize vs.watch_vec scan.toNat
  have hoff_eq : off = (vs.watch_vec[2 * scan.toNat]'hsc_w0).toNat := by
    unfold off watchOff; rw [List.getElem?_eq_getElem hsc_w0, Option.getD_some]
  have hmn_eq : mnN = mn.toNat := by
    unfold mnN watchSize; rw [hmin, List.getElem?_eq_getElem hsc_w1, Option.getD_some]
  refine ht_jnz_eq (fun _ => hretF) fun _ =>
    ht_ld_hdr (by decide) (FullHdr.slice_watch_stk h) hm_hdr <|
    ht_ld_hdr (by decide) (FullHdr.slice_arena h) hm_hdr <|
    head_wp_zext (va := scan) rfl (by decide) <| head_wp_sext (va := 1#32) rfl (by decide) <|
    head_wp_shl_imm (va := scan.setWidth 64) (c := 1) rfl (by decide) <|
    ht_ld_u32 (ht_shl1_lit scan) hsc_w0 hm_wvec <|
    head_wp_zext (va := vs.watch_vec[2 * scan.toNat]'hsc_w0) rfl (by decide) <|
    head_wp_zext (va := mn) rfl (by decide) <|
    head_wp_add (va := (vs.watch_vec[2 * scan.toNat]'hsc_w0).setWidth 64)
      (vb := mn.setWidth 64) rfl rfl ?_
  have hend_eq : (vs.watch_vec[2 * scan.toNat]'hsc_w0).setWidth 64 + mn.setWidth 64 =
      BitVec.ofNat 64 (off + mnN) := by
    rw [ht_zext64_eq, ht_zext64_eq, ← hoff_eq, ← hmn_eq, ← BitVec.ofNat_add]
  have hend_toNat : (BitVec.ofNat 64 (off + mnN)).toNat = off + mnN := bv64_ofNat_toNat hbd_64
  refine wp_join_state_pure (ts := [i64]) (α := BitVec 64) (fun x => (x, ())) (fun _ => True)
    (fun _ _ _ => by rw [Blocks.get_here]; exact hretF) fun _ hJbr => ?_
  refine wp_while_state_pure (ts := [i64]) (α := Nat)
    (fun p => (BitVec.ofNat 64 p, ())) (fun p => off + mnN - p)
    (fun p => off ≤ p ∧ p ≤ off + mnN ∧
      WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
        vs.watch_stk scan.toNat p (off + mnN - p)) ?_ ?_
  · intro _ hJs1
    exact head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [ht_zext64_eq, ← hoff_eq])
      (hJs1 off ⟨Nat.le_refl _, Nat.le_add_right _ _,
        (Nat.add_sub_cancel_left off mnN).symm ▸ hwat.slices scan.toNat hsc_lt⟩)
  · intro J p ⟨hp_ge, hp_le, hsl⟩ ih; rw [Blocks.get_here]
    have hp_toNat : (BitVec.ofNat 64 p).toNat = p :=
      bv64_ofNat_toNat (Nat.lt_of_le_of_lt hp_le hbd_64)
    refine ht_jnz_ult (fun hlt_raw => ?_) (fun _ => hJbr _ trivial)
    have hp_lt : p < off + mnN := by
      dsimp only [Arg.val] at hlt_raw; rwa [hp_toNat, hend_eq, hend_toNat] at hlt_raw
    have hp_ws : p < vs.watch_stk.length := hwl.symm ▸ Nat.lt_of_lt_of_le hp_lt hbd_cap
    have hrem_pos : 0 < off + mnN - p := Nat.sub_pos_of_lt hp_lt
    refine ht_ld_u32 rfl hp_ws hm_wstk <| head_wp_add (va := BitVec.ofNat 64 p) (vb := 1) rfl rfl <|
      head_wp_and (va := vs.watch_stk[p]'hp_ws) (vb := 0x80000000#32) rfl rfl <|
      ht_jnz_ne (fun hbin => ?_) (fun hnb => ?_)
    · have hrest := (watchSliceOk_step_bin hsl hrem_pos
        (List.getElem?_eq_getElem hp_ws) hbin).2.2.2
      exact head_wp_jump rfl (by
          dsimp only [vals, Arg.val]; exact congrArg (fun x => (x, ())) (ht_ofNat_succ 64 p)) <|
        ih (p + 1) (Nat.sub_lt_sub_left hp_lt (Nat.lt_succ_self p))
          ⟨Nat.le_trans hp_ge (Nat.le_succ p), Nat.succ_le_of_lt hp_lt,
            by rw [← Nat.sub_sub]; exact hrest⟩
    · obtain ⟨h2le, cr, hcr_get, _, hcr_mem, hrest⟩ :=
        watchSliceOk_step_large hsl hrem_pos (List.getElem?_eq_getElem hp_ws) hnb
      have hp2_le : p + 2 ≤ off + mnN := Nat.add_comm 2 p ▸ Nat.add_le_of_le_sub hp_le h2le
      have hp1_lt : p + 1 < off + mnN := Nat.lt_of_succ_le hp2_le
      have hp1_ws : p + 1 < vs.watch_stk.length := hwl.symm ▸ Nat.lt_of_lt_of_le hp1_lt hbd_cap
      have hp1_toNat : (BitVec.ofNat 64 p + 1).toNat = p + 1 := by
        rw [ht_ofNat_succ, bv64_ofNat_toNat (Nat.lt_trans hp1_lt hbd_64)]
      refine ht_jnz_uge (fun hge => absurd hp1_lt (Nat.not_lt.mpr (by
        dsimp only [Arg.val] at hge; rwa [hp1_toNat, hend_eq, hend_toNat] at hge))) fun _ => ?_
      have hcr_eq : vs.watch_stk[p + 1]'hp1_ws = cr :=
        Option.some.inj ((List.getElem?_eq_getElem hp1_ws).symm.trans hcr_get)
      have hcr_wf := hac.refs_wf cr.toNat hcr_mem
      have hcr_ar : cr.toNat < vs.arena.length :=
        har.symm ▸ Nat.lt_of_lt_of_le (ht_cr_lt hcr_wf.1) hal_le
      have hcr2_ar : cr.toNat + 2 < vs.arena.length :=
        har.symm ▸ Nat.lt_of_lt_of_le (ht_cr2_lt hcr_wf.1) hal_le
      have hp2_jump : J (BitVec.ofNat 64 p + 1 + 1, ()) m0 := by
        rw [ht_ofNat_succ, ht_ofNat_succ]
        exact ih (p + 2) (Nat.sub_lt_sub_left hp_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2)))
          ⟨Nat.le_trans hp_ge (Nat.le_add_right p 2), hp2_le, by rw [← Nat.sub_sub]; exact hrest⟩
      refine ht_ld_u32 (ht_ofNat_succ 64 p) hp1_ws hm_wstk ?_
      rw [hcr_eq]
      refine head_wp_add (va := BitVec.ofNat 64 p + 1) (vb := 1) rfl rfl <|
        head_wp_zext (va := cr) rfl (by decide) <| ht_ld_u32 (ht_zext64_eq cr) hcr_ar hm_ar <|
        head_wp_zext (va := cr) rfl (by decide) <|
        head_wp_add (va := cr.setWidth 64) (vb := 2#64) rfl rfl <|
        ht_ld_u32 (ht_zext64_add cr 2) hcr2_ar hm_ar <|
        ht_guard_clause hp2_jump fun hhdr0 =>
        head_wp_zext (va := cr) rfl (by decide) <|
        head_wp_add (va := cr.setWidth 64) (vb := 3) rfl rfl <|
        head_wp_zext (va := vs.arena[cr.toNat + 2]'hcr2_ar) rfl (by decide) <|
        head_wp_add (va := cr.setWidth 64 + 3) (vb := (vs.arena[cr.toNat + 2]'hcr2_ar).setWidth 64)
          rfl rfl ?_
      let sz : Nat := (vs.arena[cr.toNat + 2]'hcr2_ar).toNat
      have hsz_eq : sz = arenaClauseSize vs.arena cr.toNat := by
        unfold arenaClauseSize; rw [List.getElem?_eq_getElem hcr2_ar, Option.getD_some]
      have hbd_al : cr.toNat + 3 + sz ≤ h.arena_len.toNat :=
        hsz_eq.symm ▸ Nat.le_trans hcr_wf.2.2.1 hcr_wf.2.2.2.1
      have hbd_ar : cr.toNat + 3 + sz ≤ vs.arena.length := har.symm ▸ Nat.le_trans hbd_al hal_le
      have hbd_ar64 : cr.toNat + 3 + sz < 2 ^ 64 :=
        Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hbd_al hal_le) hac_lt) (by decide)
      have hng : arenaClauseGarb vs.arena cr.toNat = false := ht_garb_false hcr_ar hhdr0
      have hci0_eq : cr.setWidth 64 + 3 = BitVec.ofNat 64 (cr.toNat + 3 + 0) := by
        rw [Nat.add_zero]; exact ht_zext64_add cr 3
      have hcend_eq : cr.setWidth 64 + 3 + (vs.arena[cr.toNat + 2]'hcr2_ar).setWidth 64 =
          BitVec.ofNat 64 (cr.toNat + 3 + sz) := by
        rw [show cr.setWidth 64 + 3 = BitVec.ofNat 64 (cr.toNat + 3) from ht_zext64_add cr 3,
          ht_zext64_eq, ← BitVec.ofNat_add]
      have hcend_toNat : (BitVec.ofNat 64 (cr.toNat + 3 + sz)).toNat = cr.toNat + 3 + sz :=
        bv64_ofNat_toNat hbd_ar64
      refine wp_join_state_pure (ts := [i32, i32, i64]) (α := BitVec 32 × BitVec 32 × BitVec 64)
        (fun s => (s.1, s.2.1, s.2.2, ()))
        (fun s => s.1 = 3#32 → s.2.1 = 7#32 → a ≠ b → a ≠ cl → b ≠ cl →
          (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat, cl.toNat])) ?_ ?_
      · rintro _ ⟨nf, mask, q⟩ hpost; rw [Blocks.get_here]
        exact ht_jnz_eq
          (fun hnf3 => ht_jnz_eq
            (fun hmk7 => head_wp_ret rfl (hQ true fun _ hab hac_ne hbc =>
              hpost hnf3 hmk7 hab hac_ne hbc))
            (fun _ => hp2_jump))
          (fun _ => hp2_jump)
      · intro Jc2 hJc2
        have hJc2_brk : ∀ nf32 qn, Jc2 (nf32, 8#32, qn, ()) m0 := fun nf32 qn =>
          hJc2 (nf32, 8#32, qn) fun _ hmk =>
            absurd (show (8#32 : BitVec 32) = 7#32 from hmk) (by decide)
        refine wp_while_state_pure (ts := [i32, i32, i64]) (α := Nat × BitVec 32 × Nat)
          (fun s => (BitVec.ofNat 32 s.1, s.2.1, BitVec.ofNat 64 (cr.toNat + 3 + s.2.2), ()))
          (fun s => sz - s.2.2)
          (fun s => HtClauseInv vs.values vs.arena a b cl cr.toNat sz s.1 s.2.1 s.2.2) ?_ ?_
        · intro _ hJs2
          exact head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [hci0_eq]; rfl)
            (hJs2 (0, 0#32, 0) (show HtClauseInv vs.values vs.arena a b cl cr.toNat sz 0 0#32 0
              from ⟨Nat.zero_le _, Nat.zero_le _, (fun _ hk => absurd hk (Nat.not_lt_zero _)), rfl,
                fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h⟩))
        · rintro _ ⟨nf, mask, i⟩ hinv ih2; rw [Blocks.get_here]
          have hi_le : i ≤ sz := hinv.2.1
          have hci_toNat : (BitVec.ofNat 64 (cr.toNat + 3 + i)).toNat = cr.toNat + 3 + i :=
            bv64_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hi_le _) hbd_ar64)
          refine ht_jnz_ult (fun hlt_ci => ?_) (fun hge_ci => ?_)
          · dsimp only [Arg.val] at hlt_ci; rw [hci_toNat, hcend_eq, hcend_toNat] at hlt_ci
            have hi_lt : i < sz := Nat.lt_of_add_lt_add_left hlt_ci
            have hcri_ar : cr.toNat + 3 + i < vs.arena.length :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) hbd_ar
            let lit := vs.arena[cr.toNat + 3 + i]'hcri_ar
            have hlit_mem : lit.toNat ∈ arenaClauseLits vs.arena cr.toNat :=
              (ht_clauseLits_mem_iff (hsz_eq ▸ hbd_ar)).mpr ⟨i, hsz_eq ▸ hi_lt, by
                rw [List.getElem?_eq_getElem hcri_ar, Option.getD_some]⟩
            have hlit_v : lit.toNat < vs.values.length :=
              hv.symm ▸ Nat.lt_of_lt_of_le (hac.lits_lt cr.toNat hcr_mem hng _ hlit_mem)
                (Nat.mul_le_mul_left 2 hcv_le)
            have hi1_eq : BitVec.ofNat 64 (cr.toNat + 3 + i) + 1 =
                BitVec.ofNat 64 (cr.toNat + 3 + (i + 1)) := by rw [ht_ofNat_succ, Nat.add_assoc]
            refine ht_ld_u32 rfl hcri_ar hm_ar <|
              head_wp_add (va := BitVec.ofNat 64 (cr.toNat + 3 + i)) (vb := 1) rfl rfl <|
              ht_ld_val hlit_v hm_vals <| ht_i8_cmp0 (fun _ => hJc2_brk _ _) fun hsgtF => ?_
            have hne1 : vs.values[lit.toNat]'hlit_v ≠ 1#8 := fun h1 => by
              rw [h1] at hsgtF; exact Bool.noConfusion ((by decide :
                CmpOp.sgt.evalBits ((1#8).signExtend 32) 0#32 = true).symm.trans hsgtF)
            refine wp_join_state_pure (ts := [i32, i32]) (α := Nat × BitVec 32)
              (fun s => (BitVec.ofNat 32 s.1, s.2, ()))
              (fun s => HtClauseInv vs.values vs.arena a b cl cr.toNat sz s.1 s.2 (i + 1)) ?_ ?_
            · rintro _ ⟨nf', msk'⟩ hinv'; rw [Blocks.get_here]
              exact head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [hi1_eq]) <|
                ih2 (nf', msk', i + 1) (Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self i)) hinv'
            · intro Jst hJst
              refine ht_i8_cmp0 (fun heqT => ?_) (fun heqF => ?_)
              · have hv0 : vs.values[lit.toNat]'hlit_v = 0#8 :=
                  Common.bv8_sext32_eq0_of_eq0 (beq_iff_eq.mp (evalBits_eq_beq _ _ ▸ heqT))
                have hv_get : vs.values[(vs.arena[cr.toNat + 3 + i]'hcri_ar).toNat]?.getD 0#8 =
                    0#8 := by rw [List.getElem?_eq_getElem hlit_v, Option.getD_some]; exact hv0
                have hnf1_toNat : (BitVec.ofNat 32 nf + 1).toNat = nf + 1 := by
                  rw [ht_ofNat_succ, bv32_ofNat_toNat
                    (Nat.lt_of_le_of_lt (Nat.succ_le_succ hinv.1) (by decide))]
                refine head_wp_add (va := BitVec.ofNat 32 nf) (vb := 1) rfl rfl <|
                  ht_jnz_ugt (fun _ => hJc2_brk _ _) fun hnf3 => ?_
                have hnf3' : nf + 1 ≤ 3 := hnf1_toNat ▸ hnf3
                let HitOk (h : BitVec 32) : Prop :=
                  ((h &&& 1#32) ≠ 0#32 → lit = a) ∧ ((h &&& 2#32) ≠ 0#32 → lit = b) ∧
                  ((h &&& 4#32) ≠ 0#32 → lit = cl)
                refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
                  HitOk ?_ fun _ hJ1 => ht_jnz_eq
                    (fun hla => hJ1 1#32 ⟨fun _ => hla, fun h => absurd rfl h,
                      fun h => absurd rfl h⟩)
                    (fun _ => hJ1 0#32 ⟨fun h => absurd rfl h, fun h => absurd rfl h,
                      fun h => absurd rfl h⟩)
                intro _ h1 ⟨ha1, hb1, hc1⟩; rw [Blocks.get_here]
                refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
                  HitOk ?_ fun _ hJ2 => ht_jnz_eq
                    (fun hlb => head_wp_or (va := h1) (vb := 2#32) rfl rfl <| hJ2 (h1 ||| 2#32)
                      ⟨fun h => ha1 (ht_or_and_zero (m := 2#32) (k := 1#32) rfl ▸ h), fun _ => hlb,
                       fun h => hc1 (ht_or_and_zero (m := 2#32) (k := 4#32) rfl ▸ h)⟩)
                    (fun _ => hJ2 h1 ⟨ha1, hb1, hc1⟩)
                intro _ h2 ⟨ha2, hb2, hc2⟩; rw [Blocks.get_here]
                refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
                  HitOk ?_ fun _ hJ3 => ht_jnz_eq
                    (fun hlc => head_wp_or (va := h2) (vb := 4#32) rfl rfl <| hJ3 (h2 ||| 4#32)
                      ⟨fun h => ha2 (ht_or_and_zero (m := 4#32) (k := 1#32) rfl ▸ h),
                       fun h => hb2 (ht_or_and_zero (m := 4#32) (k := 2#32) rfl ▸ h), fun _ => hlc⟩)
                    (fun _ => hJ3 h2 ⟨ha2, hb2, hc2⟩)
                intro _ h3 ⟨ha3, hb3, hc3⟩; rw [Blocks.get_here]
                refine ht_jnz_eq (fun _ => hJc2_brk _ _) fun _ =>
                  head_wp_or (va := mask) (vb := h3) rfl rfl ?_
                exact head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [ht_ofNat_succ]) <|
                  hJst (nf + 1, mask ||| h3)
                    (ht_clause_step_unassigned hsz_eq hbd_ar hi_lt hnf3' hinv hcri_ar hv_get
                      ha3 hb3 hc3)
              · have hne0 : vs.values[lit.toNat]'hlit_v ≠ 0#8 := fun h0 => by
                  rw [h0] at heqF; exact Bool.noConfusion ((by decide :
                    CmpOp.eq.evalBits ((0#8).signExtend 32) 0#32 = true).symm.trans heqF)
                exact hJst (nf, mask) (ht_clause_step_skip hsz_eq hbd_ar hi_lt hinv
                  (by rw [List.getElem?_eq_getElem hlit_v, Option.getD_some]) hne1 hne0)
          · dsimp only [Arg.val] at hge_ci; rw [hci_toNat, hcend_eq, hcend_toNat] at hge_ci
            have hi_eq : i = sz := Nat.le_antisymm hi_le (Nat.le_of_add_le_add_left hge_ci)
            subst hi_eq
            refine hJc2 (BitVec.ofNat 32 nf, mask, _) fun hnf hmk hab hac_ne hbc => ?_
            have hnf3 : nf = 3 := by
              have hn := congrArg BitVec.toNat hnf
              rwa [bv32_ofNat_toNat (Nat.lt_of_le_of_lt hinv.1 (by decide))] at hn
            subst hnf3 hmk
            exact ht_clause_post hac hvs hcr_mem hng hsz_eq hbd_ar hab hac_ne hbc hinv

end LeanQbe.T.Examples.Kissat.Proofs.Watch
