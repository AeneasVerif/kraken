/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.AC.Program
import LeanQbe.T.Examples.GrindCheckers.Common.GrindMergeSortKit
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.AC.Proofs1`: Direct WP proofs for AC normalization & sorting primitives

Proves `Func.wp` (`<= std3`) for the 9 core C0 functions:
`ac_copy_u32`, `ac_flatten_rpn`, `ac_erase0`, `ac_merge_run`, `ac_merge_pass`, `ac_sort_u32`,
`ac_erase_dup`, `ac_norm_seq`, and `ac_seq_eq`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.AC

open LeanQbe.T LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Pure List, BitVec & Head-Only WP Helpers -/

private theorem addr_mul4_imm (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 i * 4#64 = p + BitVec.ofNat 64 (i32.bytes * i) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]; rfl

private theorem drop_succ_of_drop_eq {α : Type} {xs ys : List α} {i : Nat}
    (h : xs.drop i = ys.drop i) : xs.drop (i + 1) = ys.drop (i + 1) := by
  have h1 := congrArg (List.drop 1) h
  rwa [List.drop_drop, List.drop_drop] at h1

private theorem getElem_eq_of_drop_eq {α : Type} {xs ys : List α} {i : Nat}
    (hd : xs.drop i = ys.drop i) (hx : i < xs.length) (hy : i < ys.length) : xs[i] = ys[i] := by
  rw [List.drop_eq_getElem_cons hx, List.drop_eq_getElem_cons hy, List.cons.injEq] at hd
  exact hd.1

private theorem wp_jump_of {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {J : Cont ts} {args : Tup (Arg Val) ts} {m : Mem 64} (h : J (vals args) m) :
    wp Γ Q X (.jump J args) m := by rw [wp_jump]; exact h

private theorem wp_step_and_i32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i32) (a, b, ())) k) m := by
  rw [wp_let_and_eq]; dsimp only [lift2, i32]; exact hk

private theorem wp_jnz_ule {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val.toNat ≤ b.val.toNat → wp Γ Q X t m)
    (he : b.val.toNat < a.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ule_eq]; unfold BitVec.ule
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_le.mp (of_decide_eq_false h))⟩

private theorem wp_jnz_ne32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {t e : Expr Val Cont rs}
    (ht : a.val ≠ b.val → wp Γ Q X t m) (he : a.val = b.val → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i32 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i32, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ne_bne]
  exact ⟨fun h => ht (bne_iff_ne.mp h), fun h => he (bne_eq_false_iff_eq.mp h)⟩

private theorem wp_jnz_ult32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {t e : Expr Val Cont rs}
    (ht : a.val.toNat < b.val.toNat → wp Γ Q X t m)
    (he : b.val.toNat ≤ a.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i32 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i32, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ult_eq]; unfold BitVec.ult
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_lt.mp (of_decide_eq_false h))⟩

private theorem wp_jnz_ule32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {t e : Expr Val Cont rs}
    (ht : a.val.toNat ≤ b.val.toNat → wp Γ Q X t m)
    (he : b.val.toNat < a.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule i32 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i32, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ule_eq]; unfold BitVec.ule
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_le.mp (of_decide_eq_false h))⟩

private theorem wp_load32_var {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base idx : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : idx.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    {k : BitVec 32 → Expr Val Cont rs} (hk : wp Γ Q X (k (xs[idx.toNat]'hi)) m) :
    wp Γ Q X (.let_ (op2 (.mul i64) (.var idx) (.imm 4#64)) fun p1 =>
      .let_ (op2 (.add i64) (.var base) (.var p1.1)) fun p2 => .load i32 (.var p2.1) k) m :=
  wp_mul_add (wp_load_array i32_bytes_le_pow64 (Common.addr_mul4 base idx) hi hm hk)

private theorem wp_store32_var {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base idx : BitVec 64} {v : Arg Val i32} {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64} (hi : idx.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m', (array (t := i32) base (xs.set idx.toNat v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (op2 (.mul i64) (.var idx) (.imm 4#64)) fun p1 =>
      .let_ (op2 (.add i64) (.var base) (.var p1.1)) fun p2 => .store v (.var p2.1) k) m :=
  wp_mul_add (wp_store_array i32_bytes_le_pow64 (Common.addr_mul4 base idx) hi hm hk)

private theorem wp_load32_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    {k : BitVec 32 → Expr Val Cont rs} (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X (.let_ (op2 (.mul i64) (.imm (BitVec.ofNat 64 i)) (.imm 4#64)) fun p1 =>
      .let_ (op2 (.add i64) (.var base) (.var p1.1)) fun p2 => .load i32 (.var p2.1) k) m :=
  wp_mul_add (wp_load_array i32_bytes_le_pow64 (addr_mul4_imm base i) hi hm hk)

private theorem wp_store32_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} (i : Nat) {v : Arg Val i32} {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64} (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m', (array (t := i32) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (op2 (.mul i64) (.imm (BitVec.ofNat 64 i)) (.imm 4#64)) fun p1 =>
      .let_ (op2 (.add i64) (.var base) (.var p1.1)) fun p2 => .store v (.var p2.1) k) m :=
  wp_mul_add (wp_store_array i32_bytes_le_pow64 (addr_mul4_imm base i) hi hm hk)

private theorem bv64_add_lt60 (a b : BitVec 64) (ha : a.toNat < 2 ^ 60) (hb : b.toNat < 2 ^ 60) :
    (a + b).toNat = a.toNat + b.toNat :=
  bv64_add_toNat a b (Nat.lt_trans (Nat.add_lt_add ha hb) (by decide))

private theorem bv64_add2_lt60 (a b : BitVec 64) (ha : a.toNat < 2 ^ 60) (hb : b.toNat < 2 ^ 60) :
    (a + (b + b)).toNat = a.toNat + 2 * b.toNat := by
  have hb2 : (b + b).toNat = 2 * b.toNat := by rw [bv64_add_lt60 b b hb hb, Nat.two_mul]
  rw [bv64_add_toNat a (b + b) (by
    rw [hb2]; exact Nat.lt_trans (Nat.add_lt_add ha (Nat.mul_lt_mul_of_pos_left hb (by decide)))
      (by decide)), hb2]

/-! ## 2. WP Proofs for Copy, Equality, Flatten, Erase0, EraseDup -/

/-- `ac_copy_u32` satisfies `copySpec`. -/
public theorem ac_copy_u32_wp (Γ : Env) :
    ∀ xs m Q X, copySpec xs m Q X → Func.wp Γ ac_copy_u32_body xs m Q X := by
  rintro ⟨(dst : BitVec 64), (src : BitVec 64), (n : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨ds, ss, R, hm, hnd, hns, hfd, hfs, hQ⟩
  dsimp only [Func.wp, ac_copy_u32_body, op1, op2]
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml => ∃ ds' : List (BitVec 32),
      ds'.length = ds.length ∧ i.toNat ≤ n.toNat ∧ ds'.take i.toNat = ss.take i.toNat ∧
      (array (t := i32) dst ds' ⋆ array (t := i32) src ss ⋆ R) ml)
    (fun (i, ()) _ => n.toNat - i.toNat)
    (fun _ hJ => wp_jump_of (hJ (0#64, ()) mem ⟨ds, rfl, Nat.zero_le _, rfl, hm⟩))
    (fun _ (i, ()) ml hi ih => ?_)
  rcases hi with ⟨ds', hdl, hle, htk, hml⟩; clear hm
  refine wp_jnz_ult (fun hiLt => ?_)
    (fun hiGe => hQ ds' ml hdl (Nat.le_antisymm hle hiGe ▸ htk) hml)
  have hiSs : i.toNat < ss.length := Nat.lt_of_lt_of_le hiLt hns
  have hiDs : i.toNat < ds'.length := hdl.symm ▸ Nat.lt_of_lt_of_le hiLt hnd
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hiSs hfs)
  refine wp_mul_add (wp_mul_add (wp_load_array i32_bytes_le_pow64 (Common.addr_mul4 src i) hiSs
    (sep2_2 hml) (wp_store_array i32_bytes_le_pow64 (Common.addr_mul4 dst i) hiDs (sep2_1 hml)
      fun m1 hm1 => wp_step_add_i64 (wp_jump_of (ih (i + 1#64, ()) m1
        (by dsimp only; rw [hi1]; exact Nat.sub_succ_lt_self _ _ hiLt)
        ⟨ds'.set i.toNat ss[i.toNat], by rw [List.length_set, hdl], hi1 ▸ hiLt, ?_,
          sep2_1_back hm1⟩)))))
  rw [hi1, take_set_succ _ _ _ hiDs, htk, List.take_add_one,
    List.getElem?_eq_getElem hiSs, Option.toList_some]

/-- `ac_seq_eq` satisfies `seqEqSpec`. -/
public theorem ac_seq_eq_wp (Γ : Env) :
    ∀ xs m Q X, seqEqSpec xs m Q X → Func.wp Γ ac_seq_eq_body xs m Q X := by
  rintro ⟨(a : BitVec 64), (na : BitVec 64), (b : BitVec 64), (nb : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨as0, bs0, R, hm, hna, hnb, hfa, hfb, hQ⟩
  dsimp only [Func.wp, ac_seq_eq_body, op1, op2]
  have hfail : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  refine wp_jnz_ne (fun _ => hfail) fun heq => ?_
  have hlenNat : na.toNat = nb.toNat := congrArg BitVec.toNat heq
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml => ml = mem ∧ i.toNat ≤ na.toNat ∧ as0.take i.toNat = bs0.take i.toNat)
    (fun (i, ()) _ => na.toNat - i.toNat)
    (fun _ hJ => wp_jump_of (hJ (0#64, ()) mem ⟨rfl, Nat.zero_le _, rfl⟩))
    (fun _ (i, ()) ml hi ih => ?_)
  rcases hi with ⟨rfl, hle, htk⟩
  refine wp_jnz_ult (fun hiLt => ?_) fun hiGe =>
    hQ 1#64 (Or.inr rfl) fun _ => by
      have hiEq : i.toNat = na.toNat := Nat.le_antisymm hle hiGe
      rw [← hiEq, ← hlenNat, ← hiEq]; exact htk
  have hiA : i.toNat < as0.length := Nat.lt_of_lt_of_le hiLt hna
  have hiB : i.toNat < bs0.length := Nat.lt_of_lt_of_le (hlenNat ▸ hiLt) hnb
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hiA hfa)
  refine wp_load32_var hiA (sep2_1 hm) (wp_load32_var hiB (sep2_2 hm)
    (wp_jnz_ne32 (fun _ => hfail) fun heq_i => wp_step_add_i64 (wp_jump_of
      (ih (i + 1#64, ()) ml (by dsimp only; rw [hi1]; exact Nat.sub_succ_lt_self _ _ hiLt)
        ⟨rfl, hi1 ▸ hiLt, ?_⟩))))
  have heq' : as0[i.toNat] = bs0[i.toNat] := heq_i
  rw [hi1, List.take_add_one, List.take_add_one, htk, List.getElem?_eq_getElem hiA,
    List.getElem?_eq_getElem hiB, Option.toList_some, Option.toList_some, heq']

/-- `ac_flatten_rpn` satisfies `flattenRpnSpec`. -/
public theorem ac_flatten_rpn_wp (Γ : Env) :
    ∀ xs m Q X, flattenRpnSpec xs m Q X → Func.wp Γ ac_flatten_rpn_body xs m Q X := by
  rintro ⟨(prob : BitVec 64), (tokOff : BitVec 64), (nToks : BitVec 64), (out : BitVec 64),
      (outOff : BitVec 64), (outCap : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨ps, os, R, hm, htoks, hoffCap, hcapLen, hfp, hfo, hQ⟩
  dsimp only [Func.wp, ac_flatten_rpn_body, op1, op2]
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (i, depth, w, ()) ml => ∃ (os' vars : List (BitVec 32)),
      os'.length = os.length ∧ i.toNat ≤ nToks.toNat ∧
      depth.toNat ≤ vars.length ∧ depth.toNat ≤ i.toNat ∧
      w.toNat = outOff.toNat + vars.length ∧ w.toNat ≤ outCap.toNat ∧
      (slice32 ps tokOff.toNat i.toNat).foldl rpnFlatStep (some (0, [])) =
        some (depth.toNat, vars) ∧
      os'.take w.toNat = os.take outOff.toNat ++ vars ∧
      (array (t := i32) prob ps ⋆ array (t := i32) out os' ⋆ R) ml)
    (fun (i, _, _, ()) _ => nToks.toNat - i.toNat)
    (fun _ hJ => wp_jump_of (hJ (0#64, 0#64, outOff, ()) mem
      ⟨os, [], rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, rfl, hoffCap, rfl,
        (List.append_nil _).symm, hm⟩))
    (fun _ (i, depth, w, ()) ml hi ih => ?_)
  rcases hi with ⟨os', vars, hol, hile, hdvl, hdil, hwEq, hwCap, hfold, htk, hml⟩; clear hm
  have hfail : Q (0xFFFFFFFFFFFFFFFF#64, ()) ml := hQ _ os' ml hol hml (fun h => absurd rfl h)
  refine wp_jnz_ult (fun hiLt => ?_) fun hiGe =>
    wp_jnz_ne (fun _ => hfail) fun hdEqRaw =>
      have hiEq : i.toNat = nToks.toNat := Nat.le_antisymm hile hiGe
      have hdEq : depth.toNat = 1 := congrArg BitVec.toNat hdEqRaw
      hQ w os' ml hol hml fun _ =>
        ⟨vars, hwEq ▸ Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by rw [hdEq]; decide) hdvl),
          hwCap, by unfold rpnFlatRun; rw [← hiEq, hfold, hdEq], htk⟩
  have hidxLt : tokOff.toNat + i.toNat < ps.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiLt tokOff.toNat) htoks
  have hidx60 : tokOff.toNat + i.toNat < 2 ^ 60 := Nat.lt_trans hidxLt hfp
  have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
    bv64_add1_lt60 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hidx60)
  let tok := ps[tokOff.toNat + i.toNat]
  refine wp_add_mul_add (wp_load_array i32_bytes_le_pow64
    (Common.addr_add_mul4 prob tokOff i hidx60) hidxLt (sep2_1 hml) ?_)
  fjoin_tup (fun (depth', w', ()) m' => ∃ os'' vars' : List (BitVec 32),
    os''.length = os.length ∧ depth'.toNat ≤ vars'.length ∧ depth'.toNat ≤ i.toNat + 1 ∧
    w'.toNat = outOff.toNat + vars'.length ∧ w'.toNat ≤ outCap.toNat ∧
    (slice32 ps tokOff.toNat (i.toNat + 1)).foldl rpnFlatStep (some (0, [])) =
      some (depth'.toNat, vars') ∧
    os''.take w'.toNat = os.take outOff.toNat ++ vars' ∧
    (array (t := i32) prob ps ⋆ array (t := i32) out os'' ⋆ R) m')
  · rintro ⟨depth', w', ⟨⟩⟩ m' ⟨os'', vars', hol', hdvl', hdil', hwEq', hwCap', hfold', htk', hml'⟩
    exact wp_step_add_i64 (wp_jump_of (ih (i + 1#64, depth', w', ()) m'
      (by dsimp only; rw [hi1]; exact Nat.sub_succ_lt_self _ _ hiLt)
      ⟨os'', vars', hol', hi1 ▸ hiLt, hdvl', hi1 ▸ hdil', hwEq', hwCap',
        hi1 ▸ hfold', htk', hml'⟩))
  · intro ⟨_, ⟨⟩⟩ hJnx
    refine wp_jnz_ult32 (fun hltTok => ?_) (fun hgeTokRaw => ?_)
    · refine wp_jnz_uge (fun _ => hfail) fun hwLt => ?_
      have hwOs : w.toNat < os'.length := hol.symm ▸ Nat.lt_of_lt_of_le hwLt hcapLen
      have hw1 : (w + 1#64).toNat = w.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hwOs (hol ▸ hfo))
      have hd1 : (depth + 1#64).toNat = depth.toNat + 1 :=
        bv64_add1_lt60 (Nat.lt_of_le_of_lt hdil (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hidx60))
      refine wp_store32_var hwOs (sep2_2 hml) fun m1 hm1 =>
        wp_step_add_i64 (wp_step_add_i64 (wp_jump_of (hJnx (depth + 1#64, w + 1#64, ()) m1
          ⟨os'.set w.toNat tok, vars ++ [tok], by rw [List.length_set, hol],
            by rw [hd1, List.length_append, List.length_singleton]; exact Nat.succ_le_succ hdvl,
            by rw [hd1]; exact Nat.succ_le_succ hdil,
            by rw [hw1, hwEq, List.length_append, List.length_singleton, Nat.add_assoc],
            hw1 ▸ hwLt, ?_, ?_, sep2_2_back hm1⟩)))
      · rw [slice32_snoc _ _ _ hidxLt, List.foldl_append, hfold]
        dsimp only [List.foldl, rpnFlatStep]
        have hlt : tok.toNat < 2147483648 := hltTok
        rw [ite_eq_left hlt, hd1]
      · rw [hw1, take_set_succ _ _ _ hwOs, htk, List.append_assoc]
    · refine wp_jnz_ne32 (fun _ => hfail) fun htokEq =>
        wp_jnz_ult (fun _ => hfail) fun hdGe2 => ?_
      have hgeTok : ¬ tok.toNat < 2147483648 := Nat.not_lt_of_ge hgeTokRaw
      have hdSub : (depth - 1#64).toNat = depth.toNat - 1 :=
        bv64_sub1_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hdGe2)
      refine wp_step_sub_i64 (wp_jump_of (hJnx (depth - 1#64, w, ()) ml
        ⟨os', vars, hol, hdSub ▸ Nat.le_trans (Nat.sub_le _ _) hdvl,
          hdSub ▸ Nat.le_trans (Nat.sub_le _ _) (Nat.le_succ_of_le hdil),
          hwEq, hwCap, ?_, htk, hml⟩))
      rw [slice32_snoc _ _ _ hidxLt, List.foldl_append, hfold]
      dsimp only [List.foldl, rpnFlatStep]
      have htokB : (tok == 2147483648#32) = true := beq_iff_eq.mpr htokEq
      have hdB : (decide (2 ≤ depth.toNat)) = true := decide_eq_true hdGe2
      rw [ite_eq_right hgeTok, htokB, hdB, Bool.true_and, ite_eq_left rfl, hdSub]

/-- `ac_erase0` satisfies `erase0Spec`. -/
public theorem ac_erase0_wp (Γ : Env) :
    ∀ xs m Q X, erase0Spec xs m Q X → Func.wp Γ ac_erase0_body xs m Q X := by
  rintro ⟨(arr : BitVec 64), (n : BitVec 64), ⟨⟩⟩ mem Q X ⟨as0, R, hm, hn1, hna, hfa, hQ⟩
  dsimp only [Func.wp, ac_erase0_body, op1, op2]
  refine wp_loop_inv (ts := [i64, i64])
    (fun (w, i, ()) ml => ∃ as' : List (BitVec 32),
      as'.length = as0.length ∧ w.toNat ≤ i.toNat ∧ i.toNat ≤ n.toNat ∧
      as'.take w.toNat = (as0.take i.toNat).filter (· != 0#32) ∧
      as'.drop i.toNat = as0.drop i.toNat ∧ (array (t := i32) arr as' ⋆ R) ml)
    (fun (_, i, ()) _ => n.toNat - i.toNat)
    (fun _ hJ => wp_jump_of (hJ (0#64, 0#64, ()) mem
      ⟨as0, rfl, Nat.le_refl _, Nat.zero_le _, rfl, rfl, hm⟩))
    (fun _ (w, i, ()) ml hi ih => ?_)
  rcases hi with ⟨as', hal, hwi, hin, htk, hdr, hml⟩; clear hm
  refine wp_jnz_ult (fun hiLt => ?_) fun hiGe => ?_
  · have hiAs0 : i.toNat < as0.length := Nat.lt_of_lt_of_le hiLt hna
    have hiAs' : i.toNat < as'.length := hal.symm ▸ hiAs0
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hiAs0 hfa)
    have hwAs' : w.toNat < as'.length := Nat.lt_of_le_of_lt hwi hiAs'
    have hw1 : (w + 1#64).toNat = w.toNat + 1 :=
      bv64_add1_lt60 (Nat.lt_trans (Nat.lt_of_le_of_lt hwi hiAs0) hfa)
    have helem : as'[i.toNat] = as0[i.toNat] := getElem_eq_of_drop_eq hdr hiAs' hiAs0
    refine wp_load32_var hiAs' hml ?_
    fjoin_tup (fun (w', ()) m' => ∃ as'' : List (BitVec 32),
      as''.length = as0.length ∧ w'.toNat ≤ i.toNat + 1 ∧
      as''.take w'.toNat = (as0.take (i.toNat + 1)).filter (· != 0#32) ∧
      as''.drop (i.toNat + 1) = as0.drop (i.toNat + 1) ∧ (array (t := i32) arr as'' ⋆ R) m')
    · rintro ⟨w', ⟨⟩⟩ m' ⟨as'', hal', hwi', htk', hdr', hml'⟩
      exact wp_step_add_i64 (wp_jump_of (ih (w', i + 1#64, ()) m'
        (by dsimp only; rw [hi1]; exact Nat.sub_succ_lt_self _ _ hiLt)
        ⟨as'', hal', hi1 ▸ hwi', hi1 ▸ hiLt, hi1 ▸ htk', hi1 ▸ hdr', hml'⟩))
    · intro ⟨_, ⟨⟩⟩ hJnx
      refine wp_jnz_ne32 (fun hvNz => ?_) fun hvZ => ?_
      · refine wp_store32_var hwAs' hml fun m1 hm1 => wp_step_add_i64 (wp_jump_of
          (hJnx (w + 1#64, ()) m1 ⟨as'.set w.toNat as'[i.toNat], by rw [List.length_set, hal],
            hw1 ▸ Nat.succ_le_succ hwi, ?_, ?_, hm1⟩))
        · rw [hw1, take_set_succ _ _ _ hwAs', helem, htk, List.take_add_one,
            List.getElem?_eq_getElem hiAs0, Option.toList_some, List.filter_append,
            List.filter_cons, bne_iff_ne.mpr (helem ▸ hvNz)]; rfl
        · rw [drop_set_of_lt _ _ _ _ (Nat.lt_of_le_of_lt hwi (Nat.lt_succ_self _))]
          exact drop_succ_of_drop_eq hdr
      · refine wp_jump_of (hJnx (w, ()) ml ⟨as', hal, Nat.le_trans hwi (Nat.le_succ _), ?_,
          drop_succ_of_drop_eq hdr, hml⟩)
        have hvZ' : as'[i.toNat] = 0#32 := hvZ
        rw [List.take_add_one, List.getElem?_eq_getElem hiAs0, Option.toList_some,
          List.filter_append, List.filter_cons, helem.symm.trans hvZ', bne_self_eq_false]
        exact htk.trans (List.append_nil _).symm
  · have hiEq : i.toNat = n.toNat := Nat.le_antisymm hin hiGe
    refine wp_jnz_eq (fun hwZ => ?_) fun hwNz => ?_
    · have h0len : 0 < as'.length := hal.symm ▸ Nat.lt_of_lt_of_le hn1 hna
      refine wp_store32_imm 0 h0len hml fun m1 hm1 =>
        hQ 1#64 (as'.set 0 0#32) m1 (by rw [List.length_set, hal]) (by decide) hn1 ?_ hm1
      have hwZ' : w = 0#64 := hwZ
      have hfEmpty : (as0.take n.toNat).filter (· != 0#32) = [] := by
        rw [← hiEq, ← htk, congrArg BitVec.toNat hwZ']; exact List.take_zero
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl, erase0Bv32, hfEmpty, List.isEmpty_nil,
        ite_eq_left rfl]
      exact take_set_succ as' 0 0#32 h0len
    · have hwPos : 1 ≤ w.toNat := Nat.pos_of_ne_zero fun h0 => hwNz (BitVec.eq_of_toNat_eq h0)
      have hfNe : ((as0.take n.toNat).filter (· != 0#32)).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, ← hiEq, ← htk,
          List.length_take_of_le (Nat.le_trans (hiEq ▸ hwi) (hal.symm ▸ hna))]
        exact hwPos
      refine hQ w as' ml hal hwPos (hiEq ▸ hwi) ?_ hml
      rw [← hiEq] at hfNe ⊢; unfold erase0Bv32; rw [hfNe]; exact htk

private theorem dedupBv32_take_succ {as0 : List (BitVec 32)} {i : Nat} {prev : BitVec 32}
    (hi0 : 1 ≤ i) (hiLen : i < as0.length)
    (hprev : prev = (dedupBv32 (as0.take i)).getLastD 0#32) :
    dedupBv32 (as0.take (i + 1)) =
      if as0[i] == prev then dedupBv32 (as0.take i) else dedupBv32 (as0.take i) ++ [as0[i]] := by
  rcases htake0 : as0.take i with _ | ⟨x0, rest0⟩
  · have h0 := congrArg List.length htake0
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hiLen), List.length_nil] at h0
    exact absurd h0 (Nat.ne_of_gt hi0)
  · have hsnoc : as0.take (i + 1) = (x0 :: rest0) ++ [as0[i]] := by
      rw [← htake0, List.take_add_one, List.getElem?_eq_getElem hiLen, Option.toList_some]
    have hlastEq : (x0 :: dedupAux x0 rest0).getLastD 0#32 = (dedupAux x0 rest0).getLastD x0 := by
      cases dedupAux x0 rest0 <;> rfl
    rw [htake0] at hprev; dsimp only [dedupBv32] at hprev; rw [hlastEq] at hprev
    rw [hsnoc, List.cons_append]; dsimp only [dedupBv32]
    rw [dedupAux_snoc, ← hprev]
    cases h : (as0[i] == prev) <;> rfl

/-- `ac_erase_dup` satisfies `eraseDupSpec`. -/
public theorem ac_erase_dup_wp (Γ : Env) :
    ∀ xs m Q X, eraseDupSpec xs m Q X → Func.wp Γ ac_erase_dup_body xs m Q X := by
  rintro ⟨(arr : BitVec 64), (n : BitVec 64), ⟨⟩⟩ mem Q X ⟨as0, R, hm, hn1, hna, hfa, hQ⟩
  dsimp only [Func.wp, ac_erase_dup_body, op1, op2]
  refine wp_jnz_ule (fun hnLe1 => hQ n as0 mem rfl hn1 (Nat.le_refl _) ?_ hm) fun hnGt1 => ?_
  · have hnLe1' : n.toNat ≤ 1 := hnLe1
    rw [Nat.le_antisymm hnLe1' hn1]
    rcases as0 with _ | ⟨_, _⟩
    · exact absurd hna (Nat.not_le_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1))
    · rfl
  have h0len : 0 < as0.length := Nat.lt_of_lt_of_le (by decide) (Nat.le_trans hnGt1 hna)
  refine wp_load32_imm 0 h0len hm ?_
  refine wp_loop_inv (ts := [i64, i64, i32])
    (fun (w, i, prev, ()) ml => ∃ as' : List (BitVec 32),
      as'.length = as0.length ∧ 1 ≤ w.toNat ∧ w.toNat ≤ i.toNat ∧
      1 ≤ i.toNat ∧ i.toNat ≤ n.toNat ∧
      prev = (dedupBv32 (as0.take i.toNat)).getLastD 0#32 ∧
      as'.take w.toNat = dedupBv32 (as0.take i.toNat) ∧
      as'.drop i.toNat = as0.drop i.toNat ∧ (array (t := i32) arr as' ⋆ R) ml)
    (fun (_, i, _, ()) _ => n.toNat - i.toNat)
    (fun _ hJ => wp_jump_of (hJ (1#64, 1#64, as0[0]'h0len, ()) mem
      ⟨as0, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_trans (by decide) hnGt1,
        by rcases as0 with _ | ⟨_, _⟩; exact absurd h0len (Nat.lt_irrefl _); rfl,
        by rcases as0 with _ | ⟨_, _⟩; exact absurd h0len (Nat.lt_irrefl _); rfl, rfl, hm⟩))
    (fun _ (w, i, prev, ()) ml hi ih => ?_)
  rcases hi with ⟨as', hal, hw1, hwi, hi1_ge, hin, hprev, htk, hdr, hml⟩; clear hm
  refine wp_jnz_ult (fun hiLt => ?_) fun hiGe =>
    have hiEq : i.toNat = n.toNat := Nat.le_antisymm hin hiGe
    hQ w as' ml hal hw1 (hiEq ▸ hwi) (hiEq ▸ htk) hml
  have hiAs0 : i.toNat < as0.length := Nat.lt_of_lt_of_le hiLt hna
  have hiAs' : i.toNat < as'.length := hal.symm ▸ hiAs0
  have hwAs' : w.toNat < as'.length := Nat.lt_of_le_of_lt hwi hiAs'
  have hiNext : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hiAs0 hfa)
  have hwNext : (w + 1#64).toNat = w.toNat + 1 :=
    bv64_add1_lt60 (Nat.lt_trans (Nat.lt_of_le_of_lt hwi hiAs0) hfa)
  have helem : as'[i.toNat] = as0[i.toNat] := getElem_eq_of_drop_eq hdr hiAs' hiAs0
  refine wp_load32_var hiAs' hml ?_
  fjoin_tup (fun (w', prev', ()) m' => ∃ as'' : List (BitVec 32),
    as''.length = as0.length ∧ 1 ≤ w'.toNat ∧ w'.toNat ≤ i.toNat + 1 ∧
    prev' = (dedupBv32 (as0.take (i.toNat + 1))).getLastD 0#32 ∧
    as''.take w'.toNat = dedupBv32 (as0.take (i.toNat + 1)) ∧
    as''.drop (i.toNat + 1) = as0.drop (i.toNat + 1) ∧ (array (t := i32) arr as'' ⋆ R) m')
  · rintro ⟨w', prev', ⟨⟩⟩ m' ⟨as'', hal', hw1', hwi', hprev', htk', hdr', hml'⟩
    exact wp_step_add_i64 (wp_jump_of (ih (w', i + 1#64, prev', ()) m'
      (by dsimp only; rw [hiNext]; exact Nat.sub_succ_lt_self _ _ hiLt)
      ⟨as'', hal', hw1', hiNext ▸ hwi', hiNext ▸ Nat.le_succ_of_le hi1_ge,
        hiNext ▸ hiLt, hiNext ▸ hprev', hiNext ▸ htk', hiNext ▸ hdr', hml'⟩))
  · intro ⟨_, ⟨⟩⟩ hJnx
    refine wp_jnz_ne32 (fun hcurNe => ?_) fun hcurEq => ?_
    · refine wp_store32_var hwAs' hml fun m1 hm1 => wp_step_add_i64 (wp_jump_of
        (hJnx (w + 1#64, as'[i.toNat], ()) m1 ⟨as'.set w.toNat as'[i.toNat],
          by rw [List.length_set, hal], hwNext ▸ Nat.le_succ_of_le hw1,
          hwNext ▸ Nat.succ_le_succ hwi, ?_, ?_, ?_, hm1⟩))
      · have hstep : dedupBv32 (as0.take (i.toNat + 1)) =
            dedupBv32 (as0.take i.toNat) ++ [as0[i.toNat]] := by
          rw [dedupBv32_take_succ hi1_ge hiAs0 hprev, beq_false_of_ne (helem ▸ hcurNe)]; rfl
        rw [helem, hstep, List.getLastD_concat]
      · have hstep : dedupBv32 (as0.take (i.toNat + 1)) =
            dedupBv32 (as0.take i.toNat) ++ [as0[i.toNat]] := by
          rw [dedupBv32_take_succ hi1_ge hiAs0 hprev, beq_false_of_ne (helem ▸ hcurNe)]; rfl
        rw [hwNext, take_set_succ _ _ _ hwAs', helem, htk, hstep]
      · rw [drop_set_of_lt _ _ _ _ (Nat.lt_of_le_of_lt hwi (Nat.lt_succ_self _))]
        exact drop_succ_of_drop_eq hdr
    · have hcurEq' : as'[i.toNat] = prev := hcurEq
      have hstep : dedupBv32 (as0.take (i.toNat + 1)) = dedupBv32 (as0.take i.toNat) := by
        rw [dedupBv32_take_succ hi1_ge hiAs0 hprev, ← helem, hcurEq', beq_self_eq_true]; rfl
      exact wp_jump_of (hJnx (w, prev, ()) ml ⟨as', hal, hw1, Nat.le_trans hwi (Nat.le_succ _),
        hstep ▸ hprev, hstep ▸ htk, drop_succ_of_drop_eq hdr, hml⟩)

/-! ## 3. WP Proofs for `O(n log n)` Merge Sort & `ac_norm_seq` -/

private theorem ac_merge_run_tails (Γ : Env)
    (src dst lo mid hi pInit qInit oInit : BitVec 64)
    (ss ds dsInit : List (BitVec 32)) (R : Mem 64 → Prop) (mlInit : Mem 64)
    (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (hmidhi : mid.toNat ≤ hi.toNat) (hlop : lo.toNat ≤ pInit.toNat)
    (hpmid : pInit.toNat ≤ mid.toNat) (hmidq : mid.toNat ≤ qInit.toNat)
    (hqhi : qInit.toNat ≤ hi.toNat) (hhiss : hi.toNat ≤ ss.length) (hhids : hi.toNat ≤ ds.length)
    (hfss : ss.length < 2 ^ 60) (hfds : ds.length < 2 ^ 60) (hdl : dsInit.length = ds.length)
    (hoEq : oInit.toNat = lo.toNat + (pInit.toNat - lo.toNat) + (qInit.toNat - mid.toNat))
    (htkLo : dsInit.take lo.toNat = ds.take lo.toNat)
    (hperm : List.Perm
      (slice32 dsInit lo.toNat (oInit.toNat - lo.toNat) ++
        slice32 ss pInit.toNat (mid.toNat - pInit.toNat) ++
        slice32 ss qInit.toNat (hi.toNat - qInit.toNat))
      (slice32 ss lo.toNat (hi.toNat - lo.toNat)))
    (hml : (array (t := i32) src ss ⋆ array (t := i32) dst dsInit ⋆ R) mlInit)
    (hQ : ∀ (ds3 : List (BitVec 32)) (ml3 : Mem 64), ds3.length = ds.length →
      ds3.take lo.toNat = ds.take lo.toNat →
      List.Perm (slice32 ds3 lo.toNat (hi.toNat - lo.toNat))
        (slice32 ss lo.toNat (hi.toNat - lo.toNat)) →
      (array (t := i32) src ss ⋆ array (t := i32) dst ds3 ⋆ R) ml3 → Q (hi, PUnit.unit) ml3) :
    wp Γ Q X (drainSliceU32Expr src dst mid pInit oInit fun oMid =>
      drainSliceU32Expr src dst hi qInit oMid fun _ =>
        Expr.ret (Arg.var hi, PUnit.unit)) mlInit := by
  have ho' : oInit.toNat = pInit.toNat + (qInit.toNat - mid.toNat) := by
    rw [Nat.add_sub_of_le hlop] at hoEq; exact hoEq
  have ho1 : oInit.toNat + (mid.toNat - pInit.toNat) = qInit.toNat := by
    rw [ho', Nat.add_right_comm, Nat.add_sub_of_le hpmid, Nat.add_sub_of_le hmidq]
  refine wp_drain_slice_u32 Γ src dst mid pInit oInit lo.toNat ss dsInit R mlInit Q X _
    hpmid (Nat.le_trans hmidhi hhiss) (Nat.le_trans hlop (ho' ▸ Nat.le_add_right _ _))
    (ho1 ▸ Nat.le_trans hqhi (hdl.symm ▸ hhids)) hfss (hdl ▸ hfds) hml
    fun oMid ds2 ml2 hdl2 hoMid htk2 hsl2 hml2 => ?_
  have hoMidQ : oMid.toNat = qInit.toNat := hoMid.trans ho1
  refine wp_drain_slice_u32 Γ src dst hi qInit oMid lo.toNat ss ds2 R ml2 Q X _
    hqhi hhiss (hoMidQ ▸ Nat.le_trans (Nat.le_trans hlop hpmid) hmidq)
    (by rw [hoMidQ, Nat.add_sub_of_le hqhi, hdl2, hdl]; exact hhids)
    hfss ((hdl2.trans hdl) ▸ hfds) hml2 fun oEnd ds3 ml3 hdl3 hoEnd htk3 hsl3 hml3 => ?_
  have hoHi : oEnd.toNat = hi.toNat := by rw [hoEnd, hoMidQ, Nat.add_sub_of_le hqhi]
  rw [hoHi] at hsl3
  exact hQ ds3 ml3 (hdl3.trans (hdl2.trans hdl)) (htk3.trans (htk2.trans htkLo))
    (by rw [hsl3, hsl2]; exact hperm) hml3

/-- `ac_merge_run` satisfies `mergeRunSpec`. -/
public theorem ac_merge_run_wp (Γ : Env) :
    ∀ xs m Q X, mergeRunSpec xs m Q X → Func.wp Γ ac_merge_run_body xs m Q X := by
  rintro ⟨(src : BitVec 64), (dst : BitVec 64), (lo : BitVec 64), (mid : BitVec 64),
      (hi : BitVec 64), ⟨⟩⟩ mem Q X ⟨ss, ds, R, hm, hlomid, hmidhi, hhiss, hhids, hfss, hfds, hQ⟩
  dsimp only [Func.wp, ac_merge_run_body, op1, op2]
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (p, q, o, ()) ml => ∃ ds' : List (BitVec 32),
      ds'.length = ds.length ∧ lo.toNat ≤ p.toNat ∧ p.toNat ≤ mid.toNat ∧
      mid.toNat ≤ q.toNat ∧ q.toNat ≤ hi.toNat ∧
      o.toNat = lo.toNat + (p.toNat - lo.toNat) + (q.toNat - mid.toNat) ∧
      ds'.take lo.toNat = ds.take lo.toNat ∧
      List.Perm (slice32 ds' lo.toNat (o.toNat - lo.toNat) ++
          slice32 ss p.toNat (mid.toNat - p.toNat) ++ slice32 ss q.toNat (hi.toNat - q.toNat))
        (slice32 ss lo.toNat (hi.toNat - lo.toNat)) ∧
      (array (t := i32) src ss ⋆ array (t := i32) dst ds' ⋆ R) ml)
    (fun (p, q, _, ()) _ => (mid.toNat - p.toNat) + (hi.toNat - q.toNat))
    (fun _ hJ => wp_jump_of (hJ (lo, mid, lo, ()) mem
      ⟨ds, rfl, Nat.le_refl _, hlomid, Nat.le_refl _, hmidhi,
        by rw [Nat.sub_self, Nat.sub_self, Nat.add_zero], rfl,
        listMerge_init_perm ss ds hlomid hmidhi hhiss, hm⟩))
    (fun _ (p, q, o, ()) ml hi1 ih1 => ?_)
  rcases hi1 with ⟨ds', hdl, hlop, hpmid, hmidq, hqhi, hoEq, htkLo, hperm, hml⟩; clear hm
  fjoin_tup (fun (_ : Tup Val []) ml' => ml' = ml)
  · rintro _ ml' hmlEq; subst ml'
    exact ac_merge_run_tails Γ src dst lo mid hi p q o ss ds ds' R ml Q X
      hmidhi hlop hpmid hmidq hqhi hhiss hhids hfss hfds hdl hoEq htkLo hperm hml hQ
  · intro ⟨_, ⟨⟩⟩ hJt
    refine wp_jnz_ult (fun hpLt => wp_jnz_ult (fun hqLt => ?_)
      (fun _ => wp_jump_of (hJt () ml rfl))) (fun _ => wp_jump_of (hJt () ml rfl))
    have hpSs : p.toNat < ss.length := Nat.lt_of_lt_of_le hpLt (Nat.le_trans hmidhi hhiss)
    have hqSs : q.toNat < ss.length := Nat.lt_of_lt_of_le hqLt hhiss
    have hoLtHi : o.toNat < hi.toNat := by
      have ho' : o.toNat = p.toNat + (q.toNat - mid.toNat) := by
        rw [Nat.add_sub_of_le hlop] at hoEq; exact hoEq
      rw [ho', ← Nat.add_sub_of_le hmidhi]
      exact Nat.add_lt_add_of_lt_of_le hpLt (Nat.sub_le_sub_right (Nat.le_of_lt hqLt) _)
    have hoDs : o.toNat < ds'.length := hdl.symm ▸ Nat.lt_of_lt_of_le hoLtHi hhids
    have ho1 : (o + 1#64).toNat = o.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hoDs (hdl ▸ hfds))
    have hp1 : (p + 1#64).toNat = p.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hpSs hfss)
    have hq1 : (q + 1#64).toNat = q.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hqSs hfss)
    refine wp_load32_var hpSs (sep2_1 hml) (wp_load32_var hqSs (sep2_1 hml) ?_)
    fjoin_tup (fun ((p', q', ()) : Tup Val [i64, i64]) m' => ∃ ds'' : List (BitVec 32),
      ds''.length = ds.length ∧ lo.toNat ≤ p'.toNat ∧ p'.toNat ≤ mid.toNat ∧
      mid.toNat ≤ q'.toNat ∧ q'.toNat ≤ hi.toNat ∧
      (o + 1#64).toNat = lo.toNat + (p'.toNat - lo.toNat) + (q'.toNat - mid.toNat) ∧
      ds''.take lo.toNat = ds.take lo.toNat ∧
      List.Perm (slice32 ds'' lo.toNat ((o + 1#64).toNat - lo.toNat) ++
          slice32 ss p'.toNat (mid.toNat - p'.toNat) ++ slice32 ss q'.toNat (hi.toNat - q'.toNat))
        (slice32 ss lo.toNat (hi.toNat - lo.toNat)) ∧
      (mid.toNat - p'.toNat) + (hi.toNat - q'.toNat) <
        (mid.toNat - p.toNat) + (hi.toNat - q.toNat) ∧
      (array (t := i32) src ss ⋆ array (t := i32) dst ds'' ⋆ R) m')
    · rintro ⟨p', q', ⟨⟩⟩ m'
        ⟨ds'', hdl', hlop', hpmid', hmidq', hqhi', hoEq', htk', hperm', hdec, hml'⟩
      exact wp_step_add_i64 (wp_jump_of (ih1 (p', q', o + 1#64, ()) m' hdec
        ⟨ds'', hdl', hlop', hpmid', hmidq', hqhi', hoEq', htk', hperm', hml'⟩))
    · intro ⟨_, ⟨⟩⟩ hJnx
      refine wp_jnz_ule32 (fun _ => ?_) fun _ => ?_
      · refine wp_store32_var hoDs (sep2_2 hml) fun m1 hm1 => wp_step_add_i64 (wp_jump_of
          (hJnx (p + 1#64, q, ()) m1 ?_))
        obtain ⟨htk', hperm'⟩ := listMerge_step_p hlop hpLt hmidq hqhi hhiss (hdl ▸ hhids)
          hoEq htkLo rfl hperm
        exact ⟨ds'.set o.toNat ss[p.toNat], by rw [List.length_set, hdl],
          hp1 ▸ Nat.le_succ_of_le hlop, hp1 ▸ hpLt, hmidq, hqhi,
          by rw [ho1, hp1, hoEq, @Nat.sub_add_comm p.toNat 1 lo.toNat hlop,
            ← Nat.add_assoc lo.toNat, Nat.add_right_comm], htk', ho1 ▸ hp1 ▸ hperm',
          by rw [hp1]; exact Nat.add_lt_add_right (Nat.sub_succ_lt_self _ _ hpLt) _,
          sep2_2_back hm1⟩
      · refine wp_store32_var hoDs (sep2_2 hml) fun m1 hm1 => wp_step_add_i64 (wp_jump_of
          (hJnx (p, q + 1#64, ()) m1 ?_))
        obtain ⟨htk', hperm'⟩ := listMerge_step_q hlop hpmid hmidq hqLt hhiss (hdl ▸ hhids)
          hoEq htkLo rfl hperm
        exact ⟨ds'.set o.toNat ss[q.toNat], by rw [List.length_set, hdl], hlop, hpmid,
          hq1 ▸ Nat.le_succ_of_le hmidq, hq1 ▸ hqLt,
          by rw [ho1, hq1, hoEq, @Nat.sub_add_comm q.toNat 1 mid.toNat hmidq, Nat.add_assoc],
          htk', ho1 ▸ hq1 ▸ hperm',
          by rw [hq1]; exact Nat.add_lt_add_left (Nat.sub_succ_lt_self _ _ hqLt) _,
          sep2_2_back hm1⟩

/-- `ac_merge_pass` satisfies `mergePassSpec`. -/
public theorem ac_merge_pass_wp (Γ : Env) (hRun : Γ.Has "ac_merge_run" mergeRunSpec) :
    ∀ xs m Q X, mergePassSpec xs m Q X → Func.wp Γ ac_merge_pass_body xs m Q X := by
  rintro ⟨(src : BitVec 64), (dst : BitVec 64), (n : BitVec 64), (width : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨ss, ds, R, hm, hw1, hwn, hnss, hnds, hfss, hfds, hQ⟩
  dsimp only [Func.wp, ac_merge_pass_body, op1, op2]
  refine wp_loop_inv (ts := [i64])
    (fun (lo, ()) ml => ∃ ds' : List (BitVec 32),
      ds'.length = ds.length ∧ lo.toNat ≤ n.toNat ∧
      List.Perm (ds'.take lo.toNat) (ss.take lo.toNat) ∧
      (array (t := i32) src ss ⋆ array (t := i32) dst ds' ⋆ R) ml)
    (fun (lo, ()) _ => n.toNat - lo.toNat)
    (fun _ hJ => wp_jump_of (hJ (0#64, ()) mem ⟨ds, rfl, Nat.zero_le _, List.Perm.refl _, hm⟩))
    (fun _ (lo, ()) ml hi ih => ?_)
  rcases hi with ⟨ds', hdl, hlon, hperm, hml⟩
  refine wp_jnz_ult (fun hloLt => ?_)
    fun hge => hQ ds' ml hdl (Nat.le_antisymm hlon hge ▸ hperm) hml
  have hn60 : n.toNat < 2 ^ 60 := Nat.lt_of_le_of_lt hnss hfss
  have hw60 : width.toNat < 2 ^ 60 := Nat.lt_trans hwn hn60
  have hlo60 : lo.toNat < 2 ^ 60 := Nat.lt_trans hloLt hn60
  have hrem : (n - lo).toNat = n.toNat - lo.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr hlon)
  refine wp_step_sub_i64 ?_
  fjoin_tup (fun (mid, ()) m1 => m1 = ml ∧
    mid.toNat = min (lo.toNat + width.toNat) n.toNat ∧ lo.toNat ≤ mid.toNat ∧ mid.toNat ≤ n.toNat)
  · rintro ⟨(mid : BitVec 64), ⟨⟩⟩ m1 ⟨hm1, hmidMin, hlomid, hmidn⟩; subst m1
    refine wp_step_add_i64 ?_
    fjoin_tup (fun (hi', ()) m2 => m2 = ml ∧
      hi'.toNat = min (lo.toNat + 2 * width.toNat) n.toNat ∧
      mid.toNat ≤ hi'.toNat ∧ hi'.toNat ≤ n.toNat)
    · rintro ⟨(hi' : BitVec 64), ⟨⟩⟩ m2 ⟨hm2, hhiMin, hmidhi, hhin⟩; subst m2
      refine call_step hRun ⟨ss, ds', R, hml, hlomid, hmidhi, Nat.le_trans hhin hnss,
        Nat.le_trans hhin (hdl.symm ▸ hnds), hfss, hdl ▸ hfds,
        fun ds2 m3 hdl2 htk2 hperm2 hm3 => ?_⟩
      have hltHi : lo.toNat < hi'.toNat :=
        hhiMin.symm ▸ Nat.lt_min.mpr ⟨Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) hw1), hloLt⟩
      exact wp_jump_of (ih (hi', ()) m3 (Nat.sub_lt_sub_left hloLt hltHi)
        ⟨ds2, hdl2.trans hdl, hhin,
          listMerge_pass_combine (Nat.le_of_lt hltHi) hperm htk2 hperm2, hm3⟩)
    · intro ⟨_, ⟨⟩⟩ hJhi
      have hw2 : (width + width).toNat = 2 * width.toNat := by
        rw [bv64_add_lt60 width width hw60 hw60, Nat.two_mul]
      refine wp_jnz_ult (fun hlt => ?_) fun hge => ?_
      · dsimp only [Arg.val] at hlt; rw [hrem, hw2] at hlt
        have hle : n.toNat ≤ lo.toNat + 2 * width.toNat := by
          have := Nat.add_lt_add_left hlt lo.toNat
          rw [Nat.add_sub_of_le hlon] at this; exact Nat.le_of_lt this
        exact wp_jump_of (hJhi (n, ()) ml ⟨rfl, (Nat.min_eq_right hle).symm, hmidn, Nat.le_refl _⟩)
      · dsimp only [Arg.val] at hge; rw [hrem, hw2] at hge
        have hle : lo.toNat + 2 * width.toNat ≤ n.toNat :=
          Nat.add_sub_of_le hlon ▸ Nat.add_le_add_left hge lo.toNat
        have hlo_w2 := bv64_add2_lt60 lo width hlo60 hw60
        exact wp_step_add_i64 (wp_jump_of (hJhi (lo + (width + width), ()) ml
          ⟨rfl, hlo_w2.trans (Nat.min_eq_left hle).symm,
            hlo_w2.symm ▸ hmidMin.symm ▸ Nat.le_trans (Nat.min_le_left _ _)
              (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide)) _), hlo_w2 ▸ hle⟩))
  · intro ⟨_, ⟨⟩⟩ hJm
    refine wp_jnz_ult (fun hlt => ?_) fun hge => ?_
    · dsimp only [Arg.val] at hlt; rw [hrem] at hlt
      have hle : n.toNat ≤ lo.toNat + width.toNat := by
        have := Nat.add_lt_add_left hlt lo.toNat
        rw [Nat.add_sub_of_le hlon] at this; exact Nat.le_of_lt this
      exact wp_jump_of (hJm (n, ()) ml ⟨rfl, (Nat.min_eq_right hle).symm, hlon, Nat.le_refl _⟩)
    · dsimp only [Arg.val] at hge; rw [hrem] at hge
      have hle : lo.toNat + width.toNat ≤ n.toNat :=
        Nat.add_sub_of_le hlon ▸ Nat.add_le_add_left hge lo.toNat
      have hlo_w := bv64_add_lt60 lo width hlo60 hw60
      exact wp_step_add_i64 (wp_jump_of (hJm (lo + width, ()) ml
        ⟨rfl, hlo_w.trans (Nat.min_eq_left hle).symm, hlo_w ▸ Nat.le_add_right _ _, hlo_w ▸ hle⟩))

/-- `ac_sort_u32` satisfies `sortSpec`. -/
public theorem ac_sort_u32_wp (Γ : Env)
    (hPass : Γ.Has "ac_merge_pass" mergePassSpec)
    (hCopy : Γ.Has "ac_copy_u32" copySpec) :
    ∀ xs m Q X, sortSpec xs m Q X → Func.wp Γ ac_sort_u32_body xs m Q X := by
  rintro ⟨(arr : BitVec 64), (tmp : BitVec 64), (n : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨as0, ts0, R, hm, hna, hnt, hfa, hft, hQ⟩
  dsimp only [Func.wp, ac_sort_u32_body, op1, op2]
  refine wp_loop_inv (ts := [i64])
    (fun (width, ()) ml => ∃ as' ts' : List (BitVec 32),
      as'.length = as0.length ∧ ts'.length = ts0.length ∧ 1 ≤ width.toNat ∧
      List.Perm (as'.take n.toNat) (as0.take n.toNat) ∧
      (array (t := i32) arr as' ⋆ array (t := i32) tmp ts' ⋆ R) ml)
    (fun (width, ()) _ => n.toNat - width.toNat)
    (fun _ hJ => wp_jump_of (hJ (1#64, ()) mem
      ⟨as0, ts0, rfl, rfl, by decide, List.Perm.refl _, hm⟩))
    (fun _ (width, ()) ml hi ih => ?_)
  rcases hi with ⟨as', ts', hal, htl, hw1, hperm, hml⟩
  refine wp_jnz_ult (fun hwLtN => ?_) fun _ => hQ as' ts' ml hal htl hperm hml
  have hn60 : n.toNat < 2 ^ 60 := Nat.lt_of_le_of_lt hna hfa
  have hw60 : width.toNat < 2 ^ 60 := Nat.lt_trans hwLtN hn60
  refine call_step hPass ⟨as', ts', R, hml, hw1, hwLtN, hal.symm ▸ hna, htl.symm ▸ hnt,
    hal ▸ hfa, htl ▸ hft, fun ts1 m1 htl1 hp1 hm1 => ?_⟩
  refine wp_step_add_i64 (wp_jnz_ult (fun hw2LtN => ?_) fun _ => ?_)
  · have hw2 : (width + width).toNat = width.toNat + width.toNat := bv64_add_lt60 _ _ hw60 hw60
    have hw2_60 : (width + width).toNat < 2 ^ 60 := Nat.lt_trans hw2LtN hn60
    have hw4 : ((width + width) + (width + width)).toNat =
        (width + width).toNat + (width + width).toNat := bv64_add_lt60 _ _ hw2_60 hw2_60
    have hlt4 : width.toNat < ((width + width) + (width + width)).toNat := by
      rw [hw4, hw2]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hw1) (Nat.le_add_right _ _)
    refine call_step hPass ⟨ts1, as', R, sep2_1_back (sep2_2 hm1),
      hw2 ▸ Nat.le_trans hw1 (Nat.le_add_right _ _), hw2LtN,
      (htl1.trans htl).symm ▸ hnt, hal.symm ▸ hna, (htl1.trans htl) ▸ hft, hal ▸ hfa,
      fun as2 m2 hal2 hp2 hm2 => wp_step_add_i64 (wp_jump_of (ih
        ((width + width) + (width + width), ()) m2 (Nat.sub_lt_sub_left hwLtN hlt4)
        ⟨as2, ts1, hal2.trans hal, htl1.trans htl, Nat.le_of_lt (Nat.lt_of_le_of_lt hw1 hlt4),
          hp2.trans (hp1.trans hperm), sep2_1_back (sep2_2 hm2)⟩))⟩
  · exact call_step hCopy ⟨as', ts1, R, hm1, hal.symm ▸ hna, (htl1.trans htl).symm ▸ hnt,
      hal ▸ hfa, (htl1.trans htl) ▸ hft, fun as2 m2 hal2 htk2 hm2 =>
        hQ as2 ts1 m2 (hal2.trans hal) (htl1.trans htl) (htk2 ▸ hp1.trans hperm) hm2⟩

/-- `ac_norm_seq` satisfies `normSeqSpec`. -/
public theorem ac_norm_seq_wp (Γ : Env)
    (hErase0 : Γ.Has "ac_erase0" erase0Spec)
    (hSort : Γ.Has "ac_sort_u32" sortSpec)
    (hDedup : Γ.Has "ac_erase_dup" eraseDupSpec) :
    ∀ xs m Q X, normSeqSpec xs m Q X → Func.wp Γ ac_norm_seq_body xs m Q X := by
  rintro ⟨(arr : BitVec 64), (tmp : BitVec 64), (n : BitVec 64), (flags : BitVec 32), ⟨⟩⟩ mem Q X
    ⟨as0, ts0, R, hm, hn1, hna, hnt, hfa, hft, hQ⟩
  dsimp only [Func.wp, ac_norm_seq_body, op1, op2]
  fjoin_tup (fun (n1, ()) m1 => ∃ as1 : List (BitVec 32),
    as1.length = as0.length ∧ 1 ≤ n1.toNat ∧ n1.toNat ≤ n.toNat ∧
    as1.take n1.toNat =
      (if (flags &&& 4#32 != 0#32) then erase0Bv32 (as0.take n.toNat) else as0.take n.toNat) ∧
    (array (t := i32) arr as1 ⋆ array (t := i32) tmp ts0 ⋆ R) m1)
  · rintro ⟨n1, ⟨⟩⟩ m1 ⟨as1, hal1, hn1_ge, hn1_le, htk1, hm1⟩
    fjoin_tup (fun (n2, ()) m2 => ∃ as2 ts2 : List (BitVec 32),
      n2 = n1 ∧ as2.length = as0.length ∧ ts2.length = ts0.length ∧
      (if (flags &&& 1#32 != 0#32) then List.Perm (as2.take n1.toNat) (as1.take n1.toNat)
        else as2.take n1.toNat = as1.take n1.toNat) ∧
      (array (t := i32) arr as2 ⋆ array (t := i32) tmp ts2 ⋆ R) m2)
    · rintro ⟨n2, ⟨⟩⟩ m2 ⟨as2, ts2, hn2, hal2, htl2, hp2, hm2⟩; subst n2
      fjoin_tup (fun (n3, ()) m3 => ∃ as3 : List (BitVec 32),
        as3.length = as2.length ∧ 1 ≤ n3.toNat ∧ n3.toNat ≤ n1.toNat ∧
        as3.take n3.toNat = (if (flags &&& 2#32 != 0#32)
          then dedupBv32 (as2.take n1.toNat) else as2.take n1.toNat) ∧
        (array (t := i32) arr as3 ⋆ array (t := i32) tmp ts2 ⋆ R) m3)
      · rintro ⟨n3, ⟨⟩⟩ m3 ⟨as3, hal3, hn3_ge, hn3_le, htk3, hm3⟩
        exact hQ n3 as3 ts2 m3 (hal3.trans hal2) htl2 hn3_ge (Nat.le_trans hn3_le hn1_le)
          ⟨as1.take n1.toNat, as2.take n1.toNat, htk1, hp2, htk3⟩ hm3
      · intro ⟨_, ⟨⟩⟩ hJ3
        refine wp_step_and_i32 (wp_jnz_ne32 (fun hfl2 => ?_) fun hfl20 => ?_)
        · have hfl : flags &&& 2#32 ≠ 0#32 := hfl2
          exact call_step hDedup ⟨as2, array (t := i32) tmp ts2 ⋆ R, sep2_1 hm2, hn1_ge,
            Nat.le_trans hn1_le (hal2.symm ▸ hna), hal2 ▸ hfa,
            fun n3 as3 m3 hal3 hn3_ge hn3_le htk3 hm3 => wp_jump_of (hJ3 (n3, ()) m3
              ⟨as3, hal3, hn3_ge, hn3_le, by rw [bne_iff_ne.mpr hfl, ite_eq_left rfl]; exact htk3,
                sep2_1_back hm3⟩)⟩
        · have hfl0 : flags &&& 2#32 = 0#32 := hfl20
          exact wp_jump_of (hJ3 (n1, ()) m2 ⟨as2, rfl, hn1_ge, Nat.le_refl _,
            by rw [hfl0, bne_self_eq_false]; rfl, hm2⟩)
    · intro ⟨_, ⟨⟩⟩ hJ2
      refine wp_step_and_i32 (wp_jnz_ne32 (fun hfl1 => ?_) fun hfl10 => ?_)
      · have hfl : flags &&& 1#32 ≠ 0#32 := hfl1
        exact call_step hSort ⟨as1, ts0, R, hm1, Nat.le_trans hn1_le (hal1.symm ▸ hna),
          Nat.le_trans hn1_le hnt, hal1 ▸ hfa, hft,
          fun as2 ts2 m2 hal2 htl2 hp2 hm2 => wp_jump_of (hJ2 (n1, ()) m2
            ⟨as2, ts2, rfl, hal2.trans hal1, htl2,
              by rw [bne_iff_ne.mpr hfl, ite_eq_left rfl]; exact hp2, hm2⟩)⟩
      · have hfl0 : flags &&& 1#32 = 0#32 := hfl10
        exact wp_jump_of (hJ2 (n1, ()) m1 ⟨as1, ts0, rfl, hal1, rfl,
          by rw [hfl0, bne_self_eq_false]; rfl, hm1⟩)
  · intro ⟨_, ⟨⟩⟩ hJ1
    refine wp_step_and_i32 (wp_jnz_ne32 (fun hfl4 => ?_) fun hfl40 => ?_)
    · have hfl : flags &&& 4#32 ≠ 0#32 := hfl4
      exact call_step hErase0 ⟨as0, array (t := i32) tmp ts0 ⋆ R, sep2_1 hm, hn1, hna, hfa,
        fun n1 as1 m1 hal1 hn1_ge hn1_le htk1 hm1 => wp_jump_of (hJ1 (n1, ()) m1
          ⟨as1, hal1, hn1_ge, hn1_le, by rw [bne_iff_ne.mpr hfl, ite_eq_left rfl]; exact htk1,
            sep2_1_back hm1⟩)⟩
    · have hfl0 : flags &&& 4#32 = 0#32 := hfl40
      exact wp_jump_of (hJ1 (n, ()) mem ⟨as0, rfl, hn1, Nat.le_refl _,
        by rw [hfl0, bne_self_eq_false]; rfl, hm⟩)

end LeanQbe.T.Examples.GrindCheckers.AC
