/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SortHelpers
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

/-!
# Two-Key Shell-Sort Helper for `kissat_vivify_sort_sift` (`Proofs.Vivify.SiftTwoKey`)

Covers the `mode ≠ 10#64` (`mode = 1, 2`) branch of `kissat_vivify_sort_sift`, keeping every
file and declaration cleanly bounded (`<= 1,500`L/file, `<= 450`L/decl, `<= 100` cols).
`set_option framecalc.check true`, `set_option framecalc.canonAddr true`,
`set_option framecalc.foldPk true`, zero `public section`, zero `Proof.*` imports, zero `FullMem`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

/-- Opaque wrapper around `red_refs` membership so `grind` does not E-match over `∀ k < bn`. -/
public def SiftRrInv (ar : List (BitVec 32)) (al bn : Nat) (rr : List (BitVec 32)) : Prop :=
  ∀ k < bn, (rr[k]?.getD 0#32).toNat ∈ arenaClauseRefs ar al

public theorem sift_rr_get {ar : List (BitVec 32)} {al bn k : Nat} {rr : List (BitVec 32)}
    (hk : k < bn) (hkl : k < rr.length) (h : SiftRrInv ar al bn rr) :
    (rr[k]'hkl).toNat ∈ arenaClauseRefs ar al :=
  viv_rr_get_mem hk hkl h

public theorem sift_rr_set {ar : List (BitVec 32)} {al bn idx : Nat} {rr : List (BitVec 32)}
    {v : BitVec 32} (h : SiftRrInv ar al bn rr) (hidx : idx < rr.length)
    (hv : v.toNat ∈ arenaClauseRefs ar al) :
    SiftRrInv ar al bn (rr.set idx v) :=
  viv_rr_set_mem h hidx hv

public theorem sift_rr_take {ar : List (BitVec 32)} {al bn : Nat} {rr : List (BitVec 32)}
    (h : SiftRrInv ar al bn rr) : SiftRrInv ar al bn (rr.take bn) :=
  viv_rr_take_mem h

public theorem sift_rr_append {ar : List (BitVec 32)} {al bn : Nat}
    {rrLo rrHi : List (BitVec 32)} (hlo : rrLo.length = bn) (h : SiftRrInv ar al bn rrLo) :
    SiftRrInv ar al bn (rrLo ++ rrHi) :=
  viv_rr_append_mem hlo h

public theorem sift_tarjan_wp {Γ : Env} {Q : Post []} {X : XPost}
    {cntPtr nlits : BitVec 64} {cnt : List (BitVec 32)}
    {R : Mem 64 → Prop} {mi : Mem 64} (x : BitVec 32)
    (hcnt : nlits.toNat ≤ cnt.length)
    (J : Cont [i32]) (hJ : ∀ v : BitVec 32, J (v, ()) mi)
    (hm : (array (t := i32) cntPtr cnt ⋆ R) mi) :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (.var x, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool (by decide),
            args := (.var p.1, .var nlits, ()) } fun p =>
        Expr.jnz (.var p.1)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (.var x, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (.var p.1, .imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (.var cntPtr, .var p.1, ()) } fun p =>
            Expr.load i32 (.var p.1) fun ld => Expr.jump J (.var ld, ()))
          (Expr.jump J (.imm 0, ()))) mi := by
  rw [wp_let_zext_eq]
  refine bv_jnz_ult (fun hlt => ?_) (fun _ => by rw [wp_jump]; exact hJ 0#32)
  rw [wp_let_zext_eq]
  exact bv_load_u32 hm (Nat.lt_of_lt_of_le hlt hcnt) (by rw [wp_jump]; exact hJ _)

public theorem sift_j0_blk {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {entry : Tup Cont [[]] → Expr Val Cont []} {J0 : Cont []}
    (hb : J0 () m)
    (he : ∀ J : Cont [], (∀ u m', m' = m → J u m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => Expr.jump J0 ()) Blocks.nil) entry) m :=
  wp_join_state0 (α := Unit) (fun _ m' => m' = m)
    (fun _ _ m' hm => by subst hm; rw [Blocks.get_here, wp_jump]; exact hb) he

/-! ## 1. Subexpression Extractors, Memory Framing, and Two-Key Helpers -/

private c0_subexpr! tkKeySelSub from kissat_vivify_sort_sift_body at
  [to_jnz, jnzF, to_jnz, jnzF]
private c0_subexpr! tkFillSub from tkKeySelSub at [to_group, body 0]
private c0_subexpr! tkFillJUpdSub from tkFillSub at
  [to_group, body 0, to_jnz, jnzT, to_group, body 0, to_jnz, jnzT, to_group, body 0]
private c0_subexpr! tkKnuthSub from tkFillSub at [to_group, body 0, to_jnz, jnzF]
private c0_subexpr! tkSiSub from tkKnuthSub at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzT]
private c0_subexpr! tkSjStepSub from tkSiSub at
  [to_group, body 0, to_jnz, jnzT, to_group, body 0, to_group, body 0,
    to_group, entry, to_group, body 0, to_jnz, jnzT, letSkip 1]
private c0_subexpr! tkSjCmpSub from tkSjStepSub at [to_group, body 0, to_group, body 0]

private abbrev TkMem (h : FullHdr) (hp kPtr : BitVec 64)
    (ar cnt rrLo ks : List (BitVec 32)) (Rrest : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.tarjan_reach cnt ⋆
    array (t := i32) h.red_refs rrLo ⋆ array (t := i32) kPtr ks ⋆ Rrest) m

private abbrev TkSt := BitVec 64 × List (BitVec 32) × List (BitVec 32)

private abbrev TkOk (F_cur : List (List Nat)) (h : FullHdr) (bn : BitVec 64) (vs : ArrVals)
    (rrLoLen keysLen : Nat) : Prop :=
  h.arena_len.toNat ≤ vs.arena.length ∧ h.arena_len.toNat < 2 * dimacsBound ∧
  bn.toNat < 2 * 2 ^ 28 ∧ (h.cur_vars <<< 1#64).toNat ≤ vs.tarjan_reach.length ∧
  ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
  2 * bn.toNat ≤ keysLen ∧ bn.toNat ≤ rrLoLen

section TkFrame
variable {h : FullHdr} {hp kPtr : BitVec 64} {ar cnt rr ks : List (BitVec 32)}
  {R : Mem 64 → Prop} {m : Mem 64}

private theorem tk_mem_ar (hm : TkMem h hp kPtr ar cnt rr ks R m) :
    (array (t := i32) h.arena ar ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.tarjan_reach cnt ⋆
      array (t := i32) h.red_refs rr ⋆ array (t := i32) kPtr ks ⋆ R)) m := by
  dsimp only [TkMem] at hm; framecalc using hm

private theorem tk_mem_cnt (hm : TkMem h hp kPtr ar cnt rr ks R m) :
    (array (t := i32) h.tarjan_reach cnt ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.red_refs rr ⋆ array (t := i32) kPtr ks ⋆ R)) m := by
  dsimp only [TkMem] at hm; framecalc using hm

private theorem tk_mem_rr (hm : TkMem h hp kPtr ar cnt rr ks R m) :
    (array (t := i32) h.red_refs rr ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.tarjan_reach cnt ⋆ array (t := i32) kPtr ks ⋆ R)) m := by
  dsimp only [TkMem] at hm; framecalc using hm

private theorem tk_mem_ks (hm : TkMem h hp kPtr ar cnt rr ks R m) :
    (array (t := i32) kPtr ks ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.tarjan_reach cnt ⋆ array (t := i32) h.red_refs rr ⋆ R)) m := by
  dsimp only [TkMem] at hm; framecalc using hm

private theorem tk_of_ks (hm : (array (t := i32) kPtr ks ⋆ (Eq (h.At hp) ⋆
    array (t := i32) h.arena ar ⋆ array (t := i32) h.tarjan_reach cnt ⋆
    array (t := i32) h.red_refs rr ⋆ R)) m) : TkMem h hp kPtr ar cnt rr ks R m := by
  dsimp only [TkMem]; framecalc using hm

private theorem tk_mem_rr_ks (hm : TkMem h hp kPtr ar cnt rr ks R m) :
    (array (t := i32) h.red_refs rr ⋆ (array (t := i32) kPtr ks ⋆ (Eq (h.At hp) ⋆
      array (t := i32) h.arena ar ⋆ array (t := i32) h.tarjan_reach cnt ⋆ R))) m := by
  dsimp only [TkMem] at hm; framecalc using hm

private theorem tk_of_rr_ks (hm : (array (t := i32) h.red_refs rr ⋆ (array (t := i32) kPtr ks ⋆
    (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.tarjan_reach cnt ⋆ R))) m) :
    TkMem h hp kPtr ar cnt rr ks R m := by
  dsimp only [TkMem]; framecalc using hm

end TkFrame

private theorem tk_load2_keys {Γ : Env} {Q : Post []} {X : XPost}
    {kPtr idx : BitVec 64} {ks : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 32 → BitVec 32 → Expr Val Cont []}
    (hm : (array (t := i32) kPtr ks ⋆ R) m)
    (hbd : idx.toNat < 2 ^ 62) (h1 : 2 * idx.toNat + 1 < ks.length)
    (hk : ∀ a b : BitVec 32, wp Γ Q X (k a b) m) :
    wp Γ Q X
      (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 1, ()) } fun p =>
       .let_ { sig := [i64, i64], code := .shl i64, args := (.var idx, .var p.1, ()) } fun p =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var p.1, .imm 4, ()) } fun p =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var kPtr, .var p.1, ()) } fun p =>
       .load i32 (.var p.1) fun ld0 =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 1, ()) } fun p =>
       .let_ { sig := [i64, i64], code := .shl i64, args := (.var idx, .var p.1, ()) } fun p =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p.1, .imm 1, ()) } fun p =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var p.1, .imm 4, ()) } fun p =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var kPtr, .var p.1, ()) } fun p =>
       .load i32 (.var p.1) fun ld1 => k ld0 ld1) m := by
  have hshl : (idx <<< (1 : Nat)).toNat = 2 * idx.toNat := by bv_arith
  have hshl1 : ((idx <<< (1 : Nat)) + 1).toNat = 2 * idx.toNat + 1 := by
    rw [bv_OfNat_eq]; exact bv64_shl1_nat_add1_toNat (by pruned_omega)
  have hsext1 : (BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64 = 1 := rfl
  rw [wp_let_sext_eq, wp_let_shl_eq]; dsimp only [lift2, Arg.val, i64]; rw [hsext1]
  refine bv_load_u32 hm (by rw [hshl]; pruned_omega) ?_
  rw [wp_let_sext_eq, wp_let_shl_eq, wp_let_add_eq]; dsimp only [lift2, Arg.val, i64]; rw [hsext1]
  exact bv_load_u32 hm (by rw [hshl1]; exact h1) (hk _ _)

private theorem tk_store2_keys {Γ : Env} {Q : Post []} {X : XPost}
    {kPtr idx : BitVec 64} {v0 v1 : BitVec 32} {ks : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont []}
    (hm : (array (t := i32) kPtr ks ⋆ R) m)
    (hbd : idx.toNat < 2 ^ 62) (h1 : 2 * idx.toNat + 1 < ks.length)
    (hk : ∀ ks' m', ks'.length = ks.length →
      (array (t := i32) kPtr ks' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 1, ()) } fun p =>
       .let_ { sig := [i64, i64], code := .shl i64, args := (.var idx, .var p.1, ()) } fun p =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var p.1, .imm 4, ()) } fun p =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var kPtr, .var p.1, ()) } fun p =>
       .store (t := i32) (.var v0) (.var p.1)
         (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 1, ()) } fun p =>
          .let_ { sig := [i64, i64], code := .shl i64, args := (.var idx, .var p.1, ()) } fun p =>
          .let_ { sig := [i64, i64], code := .add i64, args := (.var p.1, .imm 1, ()) } fun p =>
          .let_ { sig := [i64, i64], code := .mul i64, args := (.var p.1, .imm 4, ()) } fun p =>
          .let_ { sig := [i64, i64], code := .add i64, args := (.var kPtr, .var p.1, ()) } fun p =>
          .store (t := i32) (.var v1) (.var p.1) k)) m := by
  have hshl : (idx <<< (1 : Nat)).toNat = 2 * idx.toNat := by bv_arith
  have hshl1 : ((idx <<< (1 : Nat)) + 1).toNat = 2 * idx.toNat + 1 := by
    rw [bv_OfNat_eq]; exact bv64_shl1_nat_add1_toNat (by pruned_omega)
  have hsext1 : (BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64 = 1 := rfl
  rw [wp_let_sext_eq, wp_let_shl_eq]; dsimp only [lift2, Arg.val, i64]; rw [hsext1]
  refine bv_store_u32 hm (by rw [hshl]; pruned_omega) fun m1 hm1 => ?_
  rw [wp_let_sext_eq, wp_let_shl_eq, wp_let_add_eq]; dsimp only [lift2, Arg.val, i64]; rw [hsext1]
  exact bv_store_u32 hm1 (by rw [List.length_set, hshl1]; exact h1) fun m2 hm2 =>
    hk _ m2 (by simp) hm2

/-! ## 2. Setup, Key-Fill, and Comparison Sub-Proofs -/

private theorem tk_setup_keys {h : FullHdr} {hp kPtr bn : BitVec 64}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {useRr : Bool}
    (hrr_len : vs.red_refs.length = h.red_cap.toNat)
    (hsc_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hbn_le : bn.toNat ≤ h.red_cap.toNat)
    (hmem : SiftRrInv vs.arena h.arena_len.toNat bn.toNat vs.red_refs)
    (huT : useRr = true → 3 * bn.toNat ≤ h.red_cap.toNat ∧ kPtr = h.red_refs + bn * 4#64)
    (huF : useRr = false → 2 * bn.toNat ≤ h.scratch_cap.toNat ∧ kPtr = h.scratch_buf)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R) m)
    (hQ : ∀ rr' scr' m', rr'.length = h.red_cap.toNat → scr'.length = h.scratch_cap.toNat →
      (∀ k < bn.toNat, (rr'[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.red_refs rr' ⋆
        array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m') :
    ∃ (rrLo0 keys0 : List (BitVec 32)) (keysLen rrLoLen : Nat) (Rrest : Mem 64 → Prop),
      rrLo0.length = rrLoLen ∧ keys0.length = keysLen ∧
      2 * bn.toNat ≤ keysLen ∧ bn.toNat ≤ rrLoLen ∧
      SiftRrInv vs.arena h.arena_len.toNat bn.toNat rrLo0 ∧
      TkMem h hp kPtr vs.arena vs.tarjan_reach rrLo0 keys0 Rrest m ∧
      (∀ rrG ksG mg', rrG.length = rrLoLen → ksG.length = keysLen →
        SiftRrInv vs.arena h.arena_len.toNat bn.toNat rrG →
        TkMem h hp kPtr vs.arena vs.tarjan_reach rrG ksG Rrest mg' → Q () mg') := by
  cases useRr
  · refine ⟨vs.red_refs, vs.scratch_buf, h.scratch_cap.toNat, h.red_cap.toNat, R,
      hrr_len, hsc_len, (huF rfl).1, hbn_le, hmem, ?_, ?_⟩
    · dsimp only [TkMem]; rw [(huF rfl).2]; framecalc
    · intro rrG ksG mg' hrrG hksG hmemG hmG
      refine hQ rrG ksG mg' hrrG hksG hmemG ?_
      dsimp only [TkMem] at hmG; rw [(huF rfl).2] at hmG; framecalc
  · have hmul : BitVec.ofNat 64 (4 * bn.toNat) = bn * 4#64 := bv64_mul4_eq bn
    have hsp := viv_array_i32_split_at h.red_refs vs.red_refs bn.toNat (by pruned_omega)
    refine ⟨vs.red_refs.take bn.toNat, vs.red_refs.drop bn.toNat,
      h.red_cap.toNat - bn.toNat, bn.toNat,
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R,
      by simp [hrr_len]; pruned_omega, by simp [hrr_len],
      by have := (huT rfl).1; pruned_omega, Nat.le_refl _, sift_rr_take hmem, ?_, ?_⟩
    · dsimp only [TkMem]; rw [(huT rfl).2, ← hmul]; rw [hsp] at hm; framecalc
    · intro rrG ksG mg' hrrG hksG hmemG hmG
      have hjoin := viv_array_i32_join h.red_refs rrG ksG
      have hmul' : BitVec.ofNat 64 (4 * rrG.length) = bn * 4#64 := by rw [hrrG]; exact hmul
      refine hQ (rrG ++ ksG) vs.scratch_buf mg' (by simp [hrrG, hksG]; pruned_omega) hsc_len
        (sift_rr_append hrrG hmemG) ?_
      dsimp only [TkMem] at hmG; rw [(huT rfl).2, ← hmul'] at hmG; rw [← hjoin]; framecalc

private theorem tk_fill_j_upd_wp {Γ : Env} {Q : Post []} {X : XPost} {mbi : Mem 64}
    {Jj : Cont [i32, i32, i32, i32, i32]} {k0 d0 k1 d1 j l dl : BitVec 32}
    (hNext : ∀ a b c d : BitVec 32, Jj (a, b, c, d, j + 1#32, ()) mbi) :
    wp Γ Q X (tkFillJUpdSub (Jj, ()) k0 d0 k1 d1 j l dl) mbi := by
  dsimp only [tkFillJUpdSub]
  refine wp_join_state (ts := [i32, i32, i32, i32])
    (α := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ())) (fun _ mk => mk = mbi) ?_ ?_
  · rintro _ ⟨a, b, c, d⟩ mk hmk; subst mk; rw [Blocks.get_here]; dsimp only
    rw [wp_let_add_eq, wp_jump]; exact hNext a b c d
  · intro Jk hJk
    have h1 : ∀ a b c d, wp Γ Q X (.jump Jk (.var a, .var b, .var c, .var d, ())) mbi :=
      fun a b c d => by rw [wp_jump]; exact hJk (a, b, c, d) mbi rfl
    refine bv_cmp32_jnz (h1 l dl k0 d0) (bv_cmp32_jnz (h1 l dl k0 d0) ?_)
    refine wp_join_state0 (α := Unit) (fun _ mk => mk = mbi) ?_ ?_
    · intro _ _ mk hmk; subst mk; rw [Blocks.get_here]; dsimp only
      refine wp_join_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
        (fun s => (s.1, s.2, ())) (fun _ mk2 => mk2 = mbi) ?_ ?_
      · rintro _ ⟨c, d⟩ mk2 hmk2; subst mk2; rw [Blocks.get_here]; dsimp only; exact h1 k0 d0 c d
      · intro Jk1 hJk1
        have h2 : ∀ c d, wp Γ Q X (.jump Jk1 (.var c, .var d, ())) mbi :=
          fun c d => by rw [wp_jump]; exact hJk1 (c, d) mbi rfl
        exact bv_cmp32_jnz (h2 l dl) (bv_cmp32_jnz (h2 l dl)
          (bv_cmp32_jnz (bv_cmp32_jnz (h2 l dl) (h2 k1 d1)) (h2 k1 d1)))
    · intro Je hJe
      have he : wp Γ Q X (.jump Je ()) mbi := by rw [wp_jump]; exact hJe () mbi rfl
      exact bv_cmp32_jnz (bv_cmp32_jnz (h1 l dl k0 d0) he) he

private theorem tk_cmp_chain {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {B : Cont [i64]} {Js : Cont []} {sj : BitVec 64} {op : CmpOp} {a b : BitVec 32}
    {inner : Tup Cont [[]] → Expr Val Cont []}
    (hB : B (sj, ()) m) (hJs : Js () m)
    (hIn : ∀ J1 : Cont [], (∀ u m', m' = m → J1 u m') → wp Γ Q X (inner (J1, ())) m) :
    wp Γ Q X
      (.let_ { sig := [i32, i32], code := .cmp op i32 .bool rfl,
               args := (.var a, .var b, ()) } fun p =>
       .jnz (.var p.1) (.jump B (.var sj, ()))
         (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump Js ()) Blocks.nil) fun J1 =>
          .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool rfl,
                  args := (.var a, .var b, ()) } fun p2 =>
          .jnz (.var p2.1) (inner J1) (.jump J1.1 ()))) m := by
  refine bv_cmp32_jnz (by rw [wp_jump]; exact hB) ?_
  refine sift_j0_blk hJs fun J1 hJ1 => ?_
  exact bv_cmp32_jnz (hIn J1 hJ1) (by rw [wp_jump]; exact hJ1 () m rfl)

private theorem tk_sj_cmp_wp {Γ : Env} {Q : Post []} {X : XPost}
    {h : FullHdr} {kPtr sj pj : BitVec 64} {B L : Cont [i64]}
    {cr sz k0 k1 dk0 dk1 pcr psz pk0 pk1 dpk0 dpk1 : BitVec 32} {v0 pv0 : Bool}
    {rrJ ksJ : List (BitVec 32)} {R : Mem 64 → Prop} {mj : Mem 64}
    (hsj_rr : sj.toNat < rrJ.length) (hsj_ks : 2 * sj.toNat + 1 < ksJ.length)
    (hsj_bd : sj.toNat < 2 ^ 62)
    (hm : (array (t := i32) h.red_refs rrJ ⋆ (array (t := i32) kPtr ksJ ⋆ R)) mj)
    (hkBk : B (sj, ()) mj)
    (hLshift : ∀ ks' m'', ks'.length = ksJ.length →
      (array (t := i32) h.red_refs (rrJ.set sj.toNat pcr) ⋆
        (array (t := i32) kPtr ks' ⋆ R)) m'' → L (pj, ()) m'') :
    wp Γ Q X
      (tkSjCmpSub h.red_refs kPtr cr sz k0 k1 v0 dk0 dk1 (B, ()) (L, ()) sj pj
        pcr psz pk0 pk1 pv0 dpk0 dpk1) mj := by
  dsimp only [tkSjCmpSub]
  refine wp_join_state0 (α := Unit) (fun _ mk => mk = mj) ?_ ?_
  · intro _ _ mk hmk; subst mk; rw [Blocks.get_here]
    refine wp_join_state0 (α := Unit) (fun _ mk2 => mk2 = mj) ?_ ?_
    · intro _ _ mk2 hmk2; subst mk2; rw [Blocks.get_here]
      refine bv_store_u32 hm hsj_rr fun m1 hm1 => ?_
      refine tk_store2_keys (by framecalc using hm1) hsj_bd hsj_ks fun ks' m2 hks' hm2 => ?_
      rw [wp_jump]; exact hLshift ks' m2 hks' (by framecalc using hm2)
    · intro _ hJsh
      rw [wp_let_ofBool_eq, wp_let_ofBool_eq]; dsimp only
      refine bv_cmp32_jnz ?_ (by rw [wp_jump]; exact hJsh () mj rfl)
      refine tk_cmp_chain hkBk (hJsh () mj rfl) fun _ hJ1 => ?_
      refine tk_cmp_chain hkBk (hJ1 () mj rfl) fun _ hJ2 => ?_
      refine tk_cmp_chain hkBk (hJ2 () mj rfl) fun J3 hJ3 => ?_
      have hb : wp Γ Q X (.jump B (.var sj, ())) mj := by rw [wp_jump]; exact hkBk
      have hj : wp Γ Q X (.jump J3 ()) mj := by rw [wp_jump]; exact hJ3 () mj rfl
      exact bv_cmp32_jnz hb (bv_cmp32_jnz (bv_cmp32_jnz hb
        (bv_cmp32_jnz (bv_cmp32_jnz hb hj) hj)) hj)
  · intro J0 hJ0
    have h0 : wp Γ Q X (.jump J0 ()) mj := by rw [wp_jump]; exact hJ0 () mj rfl
    exact bv_jnz_any h0 (bv_jnz_any (by rw [wp_jump]; exact hkBk) h0)

/-! ## 3. Key-Fill & Shell-Sort Loops (`fill`, `sj`, `si`, Knuth) and `sift_twokey_wp` -/

section TkLoops

variable {Γ : Env} {Q : Post []} {X : XPost} {F_cur : List (List Nat)}
  {h : FullHdr} {hp kPtr bn : BitVec 64} {vs : ArrVals} {rrLoLen keysLen : Nat}
  {Rrest : Mem 64 → Prop}

private theorem tk_fill_wp (hok : TkOk F_cur h bn vs rrLoLen keysLen)
    {rrLo0 keys0 : List (BitVec 32)} {m : Mem 64}
    (hrr0_l : rrLo0.length = rrLoLen) (hkeys0_len : keys0.length = keysLen)
    (hmem_lo0 : SiftRrInv vs.arena h.arena_len.toNat bn.toNat rrLo0)
    (hm_k : TkMem h hp kPtr vs.arena vs.tarjan_reach rrLo0 keys0 Rrest m)
    (hafter : ∀ keys mbi, keys.length = keysLen →
      TkMem h hp kPtr vs.arena vs.tarjan_reach rrLo0 keys Rrest mbi →
      wp Γ Q X (tkKnuthSub bn h.red_refs h.arena h.tarjan_reach (h.cur_vars <<< 1#64) kPtr) mbi) :
    wp Γ Q X (tkFillSub bn h.red_refs h.arena h.tarjan_reach (h.cur_vars <<< 1#64) kPtr) m := by
  obtain ⟨hal_le, hal_bd, hbn_db, hnlits, ha, hbn_keys, hbn_rrLo⟩ := hok
  dsimp only [tkFillSub]
  refine wp_while_state1 (α := BitVec 64 × List (BitVec 32)) (fun s => s.1)
    (fun s => bn.toNat - s.1.toNat)
    (fun (bi, keys) mbi => bi.toNat ≤ bn.toNat ∧ keys.length = keysLen ∧
      TkMem h hp kPtr vs.arena vs.tarjan_reach rrLo0 keys Rrest mbi) ?_ ?_
  · intro _ hLbi; rw [wp_jump]; exact hLbi (0#64, keys0) m ⟨Nat.zero_le _, hkeys0_len, hm_k⟩
  · rintro _ ⟨bi, keys⟩ mbi ⟨hbi_le, hkeys_l, hm_bi⟩ hLbi
    rw [Blocks.get_here]; dsimp only
    refine bv_jnz_ult (fun hbi_lt => ?_) (fun _ => hafter keys mbi hkeys_l hm_bi)
    have hbi_rr : bi.toNat < rrLo0.length := by pruned_omega
    have hcr_mem := sift_rr_get hbi_lt hbi_rr hmem_lo0
    have hcr_bd := viv_sort_cref_bounds ha hal_le hal_bd hcr_mem
    have hbi1 : (bi + 1#64).toNat = bi.toNat + 1 := bv64_add1_toNat (by pruned_omega)
    have hcr2 : (rrLo0[bi.toNat]'hbi_rr).toNat + 2 < vs.arena.length := by pruned_omega
    refine bv_load_u32 (tk_mem_rr hm_bi) hbi_rr ?_
    refine bv_load_ar_off (off := 2) (tk_mem_ar hm_bi) (by decide) hcr2 ?_
    let sz := vs.arena[(rrLo0[bi.toNat]'hbi_rr).toNat + 2]'hcr2
    refine wp_while_state (α := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32)
      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2, ()))
      (fun s => sz.toNat - s.2.2.2.2.toNat) (fun s mj => s.2.2.2.2.toNat ≤ sz.toNat ∧ mj = mbi)
      (fun _ hLj => by
        rw [wp_jump]
        exact hLj (0xFFFFFFFF#32, 0#32, 0xFFFFFFFF#32, 0#32, 0#32) mbi ⟨Nat.zero_le _, rfl⟩)
      fun _ ⟨k0, d0, k1, d1, j⟩ mj ⟨hj_le, hmj⟩ hLj => ?_
    subst mj; rw [Blocks.get_here]; dsimp only
    refine bv_jnz_ult (fun hj_lt => ?_) (fun _ => ?_)
    · change j.toNat < sz.toNat at hj_lt
      have hj1 : (j + 1#32).toNat = j.toNat + 1 := by bv_arith
      refine bv_load_ar3_j (tk_mem_ar hm_bi) (by dsimp only [sz] at hj_lt; pruned_omega) ?_
      refine bv_tarjan_join _ (tk_mem_cnt hm_bi) hnlits _ fun dl => ?_
      exact tk_fill_j_upd_wp fun a b c' d =>
        hLj (a, b, c', d, j + 1#32) mbi (by dsimp only; rw [hj1]; pruned_omega)
          ⟨by rw [hj1]; pruned_omega, rfl⟩
    · refine tk_store2_keys (tk_mem_ks hm_bi) (by pruned_omega) (by pruned_omega)
        fun ks' m' hks' hm' => ?_
      rw [wp_let_add_eq, wp_jump]
      exact hLbi (bi + 1#64, ks') m' (by dsimp only; rw [hbi1]; pruned_omega)
        ⟨by rw [hbi1]; pruned_omega, hks'.trans hkeys_l, tk_of_ks hm'⟩

private theorem tk_sj_step_wp (hok : TkOk F_cur h bn vs rrLoLen keysLen)
    {sj pj : BitVec 64} {cr sz k0 k1 dk0 dk1 : BitVec 32} {v0 : Bool}
    {rrJ ksJ : List (BitVec 32)} {mj : Mem 64} {B L : Cont [i64]}
    (hsj_lt : sj.toNat < bn.toNat) (hpj_lt : pj.toNat < bn.toNat)
    (hrrJ_l : rrJ.length = rrLoLen) (hksJ_l : ksJ.length = keysLen)
    (hmemJ : SiftRrInv vs.arena h.arena_len.toNat bn.toNat rrJ)
    (hmJ : TkMem h hp kPtr vs.arena vs.tarjan_reach rrJ ksJ Rrest mj) (hkBk : B (sj, ()) mj)
    (hLshift : ∀ rr' ks' m'', rr'.length = rrLoLen → ks'.length = keysLen →
      SiftRrInv vs.arena h.arena_len.toNat bn.toNat rr' →
      TkMem h hp kPtr vs.arena vs.tarjan_reach rr' ks' Rrest m'' → L (pj, ()) m'') :
    wp Γ Q X (tkSjStepSub h.red_refs h.arena h.tarjan_reach (h.cur_vars <<< 1#64) kPtr
      cr sz k0 k1 v0 dk0 dk1 (B, ()) (L, ()) sj pj) mj := by
  obtain ⟨hal_le, hal_bd, hbn_db, hnlits, ha, hbn_keys, hbn_rrLo⟩ := hok
  dsimp only [tkSjStepSub]
  have hpj_rr : pj.toNat < rrJ.length := by pruned_omega
  have hpcr_mem := sift_rr_get hpj_lt hpj_rr hmemJ
  have hpcr_bd := viv_sort_cref_bounds ha hal_le hal_bd hpcr_mem
  refine bv_load_u32 (tk_mem_rr hmJ) hpj_rr ?_
  refine bv_load_ar_off (off := 2) (tk_mem_ar hmJ) (by decide) (by pruned_omega) ?_
  refine tk_load2_keys (tk_mem_ks hmJ) (by pruned_omega) (by pruned_omega) fun pk0 pk1 => ?_
  refine bv_load_viv (tk_mem_ar hmJ) (by pruned_omega) fun pv0 => ?_
  refine bv_tarjan_join _ (tk_mem_cnt hmJ) hnlits _ fun dpk0 => ?_
  refine bv_tarjan_join _ (tk_mem_cnt hmJ) hnlits _ fun dpk1 => ?_
  have hsj_rr : sj.toNat < rrJ.length := by pruned_omega
  have hmemJ' := sift_rr_set (idx := sj.toNat) hmemJ hsj_rr hpcr_mem
  exact tk_sj_cmp_wp hsj_rr (by pruned_omega) (by pruned_omega) (tk_mem_rr_ks hmJ) hkBk
    fun ks' m'' hks' hm'' =>
      hLshift (rrJ.set sj.toNat (rrJ[pj.toNat]'hpj_rr)) ks' m''
        (by simp [hrrJ_l]) (hks'.trans hksJ_l) hmemJ' (tk_of_rr_ks hm'')

private theorem tk_si_wp (hok : TkOk F_cur h bn vs rrLoLen keysLen)
    {gp : BitVec 64} {rrG ksG : List (BitVec 32)} {mg : Mem 64} {Jgap : Cont [i64]}
    (hgp_pos : 0 < gp.toNat) (hgp_le : gp.toNat ≤ bn.toNat)
    (hrrG_l : rrG.length = rrLoLen) (hksG_l : ksG.length = keysLen)
    (hmemG : SiftRrInv vs.arena h.arena_len.toNat bn.toNat rrG)
    (hmG : TkMem h hp kPtr vs.arena vs.tarjan_reach rrG ksG Rrest mg)
    (hNext : ∀ rr' ks' m', rr'.length = rrLoLen → ks'.length = keysLen →
      SiftRrInv vs.arena h.arena_len.toNat bn.toNat rr' →
      TkMem h hp kPtr vs.arena vs.tarjan_reach rr' ks' Rrest m' → Jgap (gp / 3#64, ()) m') :
    wp Γ Q X (tkSiSub bn h.red_refs h.arena h.tarjan_reach (h.cur_vars <<< 1#64) kPtr
      (Jgap, ()) gp) mg := by
  have ⟨hal_le, hal_bd, hbn_db, hnlits, ha, hbn_keys, hbn_rrLo⟩ := hok
  dsimp only [tkSiSub]
  let SiInv : TkSt → Mem 64 → Prop := fun (si, rrS, ksS) ms =>
    gp.toNat ≤ si.toNat ∧ si.toNat ≤ bn.toNat ∧ rrS.length = rrLoLen ∧ ksS.length = keysLen ∧
    SiftRrInv vs.arena h.arena_len.toNat bn.toNat rrS ∧
    TkMem h hp kPtr vs.arena vs.tarjan_reach rrS ksS Rrest ms
  refine wp_while_state1 (α := TkSt) (fun s => s.1) (fun s => bn.toNat - s.1.toNat) SiInv ?_ ?_
  · intro _ hLsi; rw [wp_jump]
    exact hLsi (gp, rrG, ksG) mg ⟨Nat.le_refl _, hgp_le, hrrG_l, hksG_l, hmemG, hmG⟩
  · rintro _ ⟨si, rrS, ksS⟩ ms ⟨hgp_si, hsi_le, hrrS_l, hksS_l, hmemS, hmS⟩ hLsi
    rw [Blocks.get_here]; dsimp only
    refine bv_jnz_ult (fun hsi_lt => ?_) (fun _ => ?_)
    · have hsi_rr : si.toNat < rrS.length := by pruned_omega
      have hcr_mem := sift_rr_get hsi_lt hsi_rr hmemS
      have hcr_bd := viv_sort_cref_bounds ha hal_le hal_bd hcr_mem
      have hsi1 : (si + 1#64).toNat = si.toNat + 1 := bv64_add1_toNat (by pruned_omega)
      refine bv_load_u32 (tk_mem_rr hmS) hsi_rr ?_
      refine bv_load_ar_off (off := 2) (tk_mem_ar hmS) (by decide) (by pruned_omega) ?_
      refine tk_load2_keys (tk_mem_ks hmS) (by pruned_omega) (by pruned_omega) fun k0 k1 => ?_
      refine bv_load_viv (tk_mem_ar hmS) (by pruned_omega) fun v0 => ?_
      refine bv_tarjan_join _ (tk_mem_cnt hmS) hnlits _ fun dk0 => ?_
      refine bv_tarjan_join _ (tk_mem_cnt hmS) hnlits _ fun dk1 => ?_
      let SjInv : TkSt → Mem 64 → Prop := fun (sj, rrJ, ksJ) mj =>
        sj.toNat ≤ si.toNat ∧ rrJ.length = rrLoLen ∧ ksJ.length = keysLen ∧
        SiftRrInv vs.arena h.arena_len.toNat bn.toNat rrJ ∧
        TkMem h hp kPtr vs.arena vs.tarjan_reach rrJ ksJ Rrest mj
      let BrkInv : TkSt → Mem 64 → Prop := fun (sjF, rrF, ksF) mf =>
        sjF.toNat < bn.toNat ∧ rrF.length = rrLoLen ∧ ksF.length = keysLen ∧
        SiftRrInv vs.arena h.arena_len.toNat bn.toNat rrF ∧
        TkMem h hp kPtr vs.arena vs.tarjan_reach rrF ksF Rrest mf
      refine wp_while_break_state (brkTs := [i64]) (lpTs := [i64]) (β := TkSt) (α := TkSt)
        (fun b => (b.1, ())) BrkInv (fun s => (s.1, ())) (fun s => s.1.toNat) SjInv ?_ ?_ ?_
      · rintro _ ⟨sjF, rrF, ksF⟩ mf ⟨hsjF_lt, hrrF_l, hksF_l, hmemF, hmF⟩
        rw [Blocks.get_here]; dsimp only
        have hsjF_rr : sjF.toNat < rrF.length := by pruned_omega
        have hmemF' := sift_rr_set (idx := sjF.toNat) hmemF hsjF_rr hcr_mem
        refine bv_store_u32 (tk_mem_rr_ks hmF) hsjF_rr fun m1 hm1 => ?_
        refine tk_store2_keys (by framecalc using hm1) (by pruned_omega) (by pruned_omega)
          fun ks' m2 hks' hm2 => ?_
        rw [wp_let_add_eq, wp_jump]
        exact hLsi (si + 1#64, rrF.set sjF.toNat (rrS[si.toNat]'hsi_rr), ks') m2
          (by dsimp only; rw [hsi1]; pruned_omega)
          ⟨by rw [hsi1]; pruned_omega, by rw [hsi1]; pruned_omega, by simp [hrrF_l],
            hks'.trans hksF_l, hmemF', by dsimp only [TkMem]; framecalc using hm2⟩
      · rintro _ _ ⟨sj, rrJ, ksJ⟩ mj hBk hLsj ⟨hsj_le, hrrJ_l, hksJ_l, hmemJ, hmJ⟩
        rw [Blocks.get_here]; dsimp only
        refine bv_jnz_uge (fun hgp_sj => ?_) (fun _ => by
          rw [wp_jump]; exact hBk (sj, rrJ, ksJ) mj ⟨by pruned_omega, hrrJ_l, hksJ_l, hmemJ, hmJ⟩)
        have hpj_sub : (sj - gp).toNat = sj.toNat - gp.toNat := bv64_sub_toNat hgp_sj
        refine bv_sub_u64 ?_
        exact tk_sj_step_wp hok (by pruned_omega) (by rw [hpj_sub]; pruned_omega)
          hrrJ_l hksJ_l hmemJ hmJ
          (hBk (sj, rrJ, ksJ) mj ⟨by pruned_omega, hrrJ_l, hksJ_l, hmemJ, hmJ⟩)
          fun rr' ks' m'' h1 h2 h3 h4 =>
            hLsj (sj - gp, rr', ks') m'' (by dsimp only; rw [hpj_sub]; pruned_omega)
              ⟨by rw [hpj_sub]; pruned_omega, h1, h2, h3, h4⟩
      · intro _ _ _ hLsj; rw [wp_jump]
        exact hLsj (si, rrS, ksS) ms ⟨Nat.le_refl _, hrrS_l, hksS_l, hmemS, hmS⟩
    · rw [wp_let_udiv_eq]; dsimp only; refine ⟨by decide, ?_⟩
      rw [wp_jump]; exact hNext rrS ksS ms hrrS_l hksS_l hmemS hmS

private theorem tk_knuth_wp (hok : TkOk F_cur h bn vs rrLoLen keysLen)
    {rrLo0 keys : List (BitVec 32)} {mbi : Mem 64}
    (hbn_gt1 : 1 < bn.toNat) (hrr0_l : rrLo0.length = rrLoLen) (hkeys_l : keys.length = keysLen)
    (hmem0 : SiftRrInv vs.arena h.arena_len.toNat bn.toNat rrLo0)
    (hm_bi : TkMem h hp kPtr vs.arena vs.tarjan_reach rrLo0 keys Rrest mbi)
    (hFin : ∀ rrG ksG mg, rrG.length = rrLoLen → ksG.length = keysLen →
      SiftRrInv vs.arena h.arena_len.toNat bn.toNat rrG →
      TkMem h hp kPtr vs.arena vs.tarjan_reach rrG ksG Rrest mg → Q () mg) :
    wp Γ Q X (tkKnuthSub bn h.red_refs h.arena h.tarjan_reach (h.cur_vars <<< 1#64) kPtr) mbi := by
  have hbn_db := hok.2.2.1
  dsimp only [tkKnuthSub]
  rw [wp_let_udiv_eq]; dsimp only [Arg.val]; refine ⟨by decide, ?_⟩
  refine wp_while_state1 (α := BitVec 64) (fun g => g) (fun g => (bn / 3#64).toNat - g.toNat)
    (fun g mg => 1 ≤ g.toNat ∧ g.toNat ≤ bn.toNat ∧ mg = mbi) ?_ ?_
  · intro _ hLg; rw [wp_jump]; exact hLg 1#64 mbi ⟨by decide, by bv_arith, rfl⟩
  · rintro _ gap mg ⟨hgap_pos, hgap_le, hmg⟩ hLg
    subst mg; rw [Blocks.get_here]; dsimp only
    refine bv_jnz_ult (fun hgap_lt => ?_) (fun _ => ?_)
    · have hgap_lt' : gap.toNat < (bn / 3#64).toNat := by rwa [bv_OfNat_eq] at hgap_lt
      have hgap_mul : (gap * 3#64 + 1#64).toNat = gap.toNat * 3 + 1 :=
        bv64_knuth_step_toNat (by pruned_omega)
      have hgap_le' := viv_knuth_gap_le_bn (by unfold dimacsBound; pruned_omega) hgap_lt'
      rw [wp_let_mul_eq, wp_let_add_eq, wp_jump]
      exact hLg (gap * 3#64 + 1#64) mbi (by rw [hgap_mul]; pruned_omega)
        ⟨by rw [hgap_mul]; pruned_omega, hgap_le', rfl⟩
    · let GapInv : TkSt → Mem 64 → Prop := fun (gp, rrG, ksG) mg =>
        gp.toNat ≤ bn.toNat ∧ rrG.length = rrLoLen ∧ ksG.length = keysLen ∧
        SiftRrInv vs.arena h.arena_len.toNat bn.toNat rrG ∧
        TkMem h hp kPtr vs.arena vs.tarjan_reach rrG ksG Rrest mg
      refine wp_while_state1 (α := TkSt) (fun s => s.1) (fun s => s.1.toNat) GapInv
        (fun _ hLgap => by
          rw [wp_jump]; exact hLgap (gap, rrLo0, keys) mbi ⟨hgap_le, hrr0_l, hkeys_l, hmem0, hm_bi⟩)
        fun _ ⟨gp, rrG, ksG⟩ mg ⟨hgp_le, hrrG_l, hksG_l, hmemG, hmG⟩ hLgap => ?_
      rw [Blocks.get_here]; dsimp only
      refine bv_jnz_ugt0 (fun hgp_pos => ?_) (hFin rrG ksG mg hrrG_l hksG_l hmemG hmG)
      have hdiv := viv_knuth_gap_div3 hgp_pos
      exact tk_si_wp hok hgp_pos hgp_le hrrG_l hksG_l hmemG hmG fun rr' ks' m' h1 h2 h3 h4 =>
        hLgap (gp / 3#64, rr', ks') m' (by dsimp only; pruned_omega)
          ⟨by pruned_omega, h1, h2, h3, h4⟩

end TkLoops

private theorem tk_key_sel_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {hp bn mode : BitVec 64}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hdb : DenseHdrBounds h) (hbn_db : bn.toNat < 2 * 2 ^ 28)
    (hbn_le : bn.toNat ≤ h.red_cap.toNat) (hbn_gt1 : 1 < bn.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hrr_len : vs.red_refs.length = h.red_cap.toNat)
    (hsc_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hnlits : (h.cur_vars <<< 1#64).toNat ≤ vs.tarjan_reach.length)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hmode : (mode = 1#64 ∧ 3 * bn.toNat ≤ h.red_cap.toNat) ∨
             (mode = 2#64 ∧ 2 * bn.toNat ≤ h.scratch_cap.toNat))
    (hmem : SiftRrInv vs.arena h.arena_len.toNat bn.toNat vs.red_refs)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R) m)
    (hQ : ∀ rr' scr' m', rr'.length = h.red_cap.toNat → scr'.length = h.scratch_cap.toNat →
      (∀ k < bn.toNat, (rr'[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.red_refs rr' ⋆
        array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m') :
    wp Γ Q X (tkKeySelSub hp bn mode h.red_refs h.arena h.tarjan_reach
      (h.cur_vars <<< 1#64)) m := by
  dsimp only [tkKeySelSub]
  let KeyInv : BitVec 64 × Bool → Mem 64 → Prop := fun (kPtr, useRr) mk =>
    mk = m ∧ (useRr = true → 3 * bn.toNat ≤ h.red_cap.toNat ∧ kPtr = h.red_refs + bn * 4#64) ∧
    (useRr = false → 2 * bn.toNat ≤ h.scratch_cap.toNat ∧ kPtr = h.scratch_buf)
  refine wp_join_state (ts := [i64]) (α := BitVec 64 × Bool) (fun s => (s.1, ())) KeyInv ?_ ?_
  · rintro _ ⟨kPtr, useRr⟩ mk ⟨hmk_eq, huT, huF⟩
    subst mk; rw [Blocks.get_here]; dsimp only
    obtain ⟨rrLo0, keys0, keysLen, rrLoLen, Rrest, hrrLo0_len, hkeys0_len,
        hbn_keys, hbn_rrLo, hmem_lo0, hm_k, hFin⟩ :=
      tk_setup_keys hrr_len hsc_len hbn_le hmem huT huF hm hQ
    have hok : TkOk F_cur h bn vs rrLoLen keysLen :=
      ⟨har_len ▸ hdb.arena_len_le, Nat.lt_of_le_of_lt hdb.arena_len_le hdb.arena_cap_lt,
        hbn_db, hnlits, ha, hbn_keys, hbn_rrLo⟩
    exact tk_fill_wp hok hrrLo0_len hkeys0_len hmem_lo0 hm_k fun keys mbi hkeys_l hm_bi =>
      tk_knuth_wp hok hbn_gt1 hrrLo0_len hkeys_l hmem_lo0 hm_bi hFin
  · intro _ hJk
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hm1 : mode = 1#64 := by assumption
          rcases hmode with ⟨_, h1⟩ | ⟨h2, _⟩
          · exact hJk (h.red_refs + bn * 4#64, true) m
              ⟨rfl, fun _ => ⟨h1, rfl⟩, fun hf => Bool.noConfusion hf⟩
          · exact absurd (hm1.symm.trans h2) (by decide)
      · ftactic =>
          have hnm1 : mode ≠ 1#64 := by assumption
          rcases hmode with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1 hnm1
          · exact hJk (h.scratch_buf, false) m
              ⟨rfl, fun ht => Bool.noConfusion ht, fun _ => ⟨h2, rfl⟩⟩

/-- WP soundness for the `mode ≠ 10#64` (`mode = 1, 2`) branch of `kissat_vivify_sort_sift`. -/
public theorem sift_twokey_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {hp bn mode : BitVec 64}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcb : VivCapBounds h) (hdb : DenseHdrBounds h) (hlen : ArrLensOk h vivSortSiftArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hbn_le : bn.toNat ≤ h.red_cap.toNat) (hbn_gt1 : 1 < bn.toNat)
    (hm10 : mode ≠ 10#64)
    (hmode : (mode = 1#64 ∧ 3 * bn.toNat ≤ h.red_cap.toNat) ∨
             (mode = 2#64 ∧ 2 * bn.toNat ≤ h.scratch_cap.toNat))
    (hmem0 : ∀ k < bn.toNat, (vs.red_refs[k]?.getD 0#32).toNat ∈
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R) m)
    (hQ : ∀ rr' scr' m', rr'.length = h.red_cap.toNat → scr'.length = h.scratch_cap.toNat →
      (∀ k < bn.toNat, (rr'[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.red_refs rr' ⋆
        array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m') :
    Func.wp Γ kissat_vivify_sort_sift_body (hp, bn, mode, ()) m Q X := by
  have _ := hm10
  have hmv_bd := hdb.max_vars_lt; have hrc_bd := hcb.red_cap_lt
  unfold dimacsBound at hmv_bd hrc_bd
  have hcv_le := hdb.cur_vars_le
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hrr_len : vs.red_refs.length = h.red_cap.toNat := hlen .red_refs (by decide)
  have htr_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  have hsc_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hnlits : (h.cur_vars <<< 1#64).toNat ≤ vs.tarjan_reach.length := by
    have hshl : (h.cur_vars <<< 1#64).toNat = 2 * h.cur_vars.toNat := by bv_arith
    pruned_omega
  unfold Func.wp kissat_vivify_sort_sift_body; dsimp only
  sym =>
    fsteps_nogrp
    ftactic =>
      exact tk_key_sel_wp hdb (by pruned_omega) hbn_le hbn_gt1 har_len hrr_len hsc_len hnlits
        ha hmode hmem0 hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
