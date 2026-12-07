/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_collect_and_sort
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_forward_collect_and_sort`
(`Proofs.Forward.kissat_forward_collect_and_sort`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Pure Arithmetic, Arena, and Candidate-List Helpers -/

private theorem cs_half_toNat (rc : BitVec 64) :
    (rc >>> (1 : Nat)).toNat = rc.toNat / 2 := by grind

private theorem cs_lit_lt {F_cur : List (List Nat)} {cv al : Nat} {ar : List (BitVec 32)}
    {p : BitVec 64} {k sz : BitVec 32}
    (ha : ArenaClausesInv F_cur cv al ar) (hal : al ≤ ar.length)
    (hp : p.toNat ∈ arenaClauseRefs ar al) (hng : arenaClauseGarb ar p.toNat = false)
    (hsz : arenaClauseSize ar p.toNat = sz.toNat) (hk : k.toNat < sz.toNat)
    (hidx : p.toNat + k.toNat + 3 < ar.length) :
    (ar[p.toNat + k.toNat + 3]'hidx).toNat < 2 * cv := by
  have hwf := ha.refs_wf p.toNat hp
  have hmem : (ar[p.toNat + k.toNat + 3]'hidx).toNat ∈ arenaClauseLits ar p.toNat := by
    rw [arenaClauseLits_mem_iff (by omega)]
    refine ⟨k.toNat, by rw [hsz]; exact hk, ?_⟩
    have heq : p.toNat + 3 + k.toNat = p.toNat + k.toNat + 3 := by omega
    rw [heq, List.getElem?_eq_getElem hidx, Option.getD_some]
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
  have hgb : (v' &&& 0x00080000#32) = (arenaHdr ar p &&& 0x00080000#32) := by
    rw [← hhdr]; exact hcb.1
  have hsh : (v' &&& 0x00800000#32) = (arenaHdr ar p &&& 0x00800000#32) := by
    rw [← hhdr]; exact hcb.2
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
  subst hhdr
  have hm := arenaClausesInv_markGarb hal ha hp
  exact ⟨hm.2.1, hm.2.2.1 hnd, hm.1, arenaLargeSrchOk_markGarb hal ha hp hsrch⟩

private theorem cs_push_rr_refs {refs : List Nat} {rr : List (BitVec 32)} {ncand p : BitVec 64}
    (hrr : ∀ i < ncand.toNat, (rr[i]?.getD 0#32).toNat ∈ refs)
    (hnc_lt : ncand.toNat < rr.length) (hnc1 : (ncand + 1#64).toNat = ncand.toNat + 1)
    (hp32 : (p.setWidth 32).toNat = p.toNat) (hp_mem : p.toNat ∈ refs) :
    ∀ i < (ncand + 1#64).toNat,
      ((rr.set ncand.toNat (p.setWidth 32))[i]?.getD 0#32).toNat ∈ refs := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (hnc1 ▸ hi)) with h | h
  · rw [List.getElem?_set_ne (by omega)]; exact hrr i h
  · subst h; rw [List.getElem?_set_self hnc_lt, Option.getD_some, hp32]; exact hp_mem

private theorem cs_hist_step_refs {refs : List Nat} {rr0 rr : List (BitVec 32)}
    {half ncand i : Nat} (hi_lt : i < ncand) (hnc_le : ncand ≤ half)
    (hi_rr : i < rr.length) (hhi_rr : half + i < rr.length)
    (hrr0 : ∀ k < ncand, (rr0[k]?.getD 0#32).toNat ∈ refs)
    (hlo : ∀ k < ncand, rr[k]? = rr0[k]?)
    (hhi : ∀ k < i, (rr[half + k]?.getD 0#32).toNat ∈ refs) :
    let cr := rr[i]'hi_rr
    let rr' := rr.set (half + i) cr
    cr.toNat ∈ refs ∧
    (∀ k < ncand, rr'[k]? = rr0[k]?) ∧
    (∀ k < i + 1, (rr'[half + k]?.getD 0#32).toNat ∈ refs) := by
  intro cr rr'
  have hcr : cr.toNat ∈ refs := by
    have h0 := hrr0 i hi_lt
    rwa [← hlo i hi_lt, List.getElem?_eq_getElem hi_rr, Option.getD_some] at h0
  refine ⟨hcr, fun k hk => by
    dsimp only [rr']; rw [List.getElem?_set_ne (by omega)]; exact hlo k hk,
    fun k hk => by
    dsimp only [rr']
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with h | h
    · rw [List.getElem?_set_ne (by omega)]; exact hhi k h
    · subst h; rw [List.getElem?_set_self hhi_rr, Option.getD_some]; exact hcr⟩

private theorem cs_scatter_step_refs {refs : List Nat} {rr0 rr : List (BitVec 32)}
    {half ncand pos : Nat} {cr : BitVec 32}
    (hpos : pos < ncand) (hnc_le : ncand ≤ half) (hhi_rr : half + pos < rr.length)
    (hcr : cr.toNat ∈ refs)
    (hlo : ∀ k < ncand, rr[k]? = rr0[k]?)
    (hhi : ∀ k < ncand, (rr[half + k]?.getD 0#32).toNat ∈ refs) :
    let rr' := rr.set (half + pos) cr
    (∀ k < ncand, rr'[k]? = rr0[k]?) ∧
    (∀ k < ncand, (rr'[half + k]?.getD 0#32).toNat ∈ refs) := by
  intro rr'
  refine ⟨fun k hk => by dsimp only [rr']; rw [List.getElem?_set_ne (by omega)]; exact hlo k hk,
    fun k hk => by
    dsimp only [rr']
    by_cases hke : k = pos
    · subst hke; rw [List.getElem?_set_self hhi_rr, Option.getD_some]; exact hcr
    · rw [List.getElem?_set_ne (by omega)]; exact hhi k hk⟩

private theorem cs_copy_step_refs {refs : List Nat} {rr : List (BitVec 32)}
    {half ncand i : Nat} (hi_lt : i < ncand) (hnc_le : ncand ≤ half)
    (hi_rr : i < rr.length) (hhi_rr : half + i < rr.length)
    (hlo : ∀ k < i, (rr[k]?.getD 0#32).toNat ∈ refs)
    (hhi : ∀ k < ncand, (rr[half + k]?.getD 0#32).toNat ∈ refs) :
    let rr' := rr.set i (rr[half + i]'hhi_rr)
    (∀ k < i + 1, (rr'[k]?.getD 0#32).toNat ∈ refs) ∧
    (∀ k < ncand, (rr'[half + k]?.getD 0#32).toNat ∈ refs) := by
  intro rr'
  have hval : (rr[half + i]'hhi_rr).toNat ∈ refs := by
    have h0 := hhi i hi_lt
    rwa [List.getElem?_eq_getElem hhi_rr, Option.getD_some] at h0
  refine ⟨fun k hk => by
    dsimp only [rr']
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with h | h
    · rw [List.getElem?_set_ne (by omega)]; exact hlo k h
    · subst h; rw [List.getElem?_set_self hi_rr, Option.getD_some]; exact hval,
    fun k hk => by dsimp only [rr']; rw [List.getElem?_set_ne (by omega)]; exact hhi k hk⟩

private noncomputable def csH (h : FullHdr) (ni nr : BitVec 64) : FullHdr :=
  { h with num_irred := ni, num_redundant := nr }

@[simp] private theorem csH_max_vars (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).max_vars = h.max_vars := rfl
@[simp] private theorem csH_cur_vars (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).cur_vars = h.cur_vars := rfl
@[simp] private theorem csH_arena_cap (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).arena_cap = h.arena_cap := rfl
@[simp] private theorem csH_arena_len (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).arena_len = h.arena_len := rfl
@[simp] private theorem csH_red_cap (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).red_cap = h.red_cap := rfl
@[simp] private theorem csH_scratch_cap (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).scratch_cap = h.scratch_cap := rfl
@[simp] private theorem csH_arena_garbage (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).arena_garbage = h.arena_garbage := rfl
@[simp] private theorem csH_values (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).values = h.values := rfl
@[simp] private theorem csH_flags (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).flags = h.flags := rfl
@[simp] private theorem csH_arena (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).arena = h.arena := rfl
@[simp] private theorem csH_red_refs (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).red_refs = h.red_refs := rfl
@[simp] private theorem csH_scratch_buf (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).scratch_buf = h.scratch_buf := rfl

private abbrev CsMem (F : FwdExtraFrame) (hp : BitVec 64) (h : FullHdr)
    (vals : List (BitVec 8)) (fl : List (BitVec 32)) (R : Mem 64 → Prop)
    (ag : BitVec 64) (ar rr scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  (Eq ((h.set_arena_garbage ag).At hp) ⋆ array (t := i8) h.values vals ⋆
    array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆
    array (t := i32) h.red_refs rr ⋆ array (t := i32) h.scratch_buf scr ⋆ F hp h ⋆ R) m

private abbrev CsMem1 (F : FwdExtraFrame) (hp : BitVec 64) (h : FullHdr)
    (vals : List (BitVec 8)) (fl : List (BitVec 32)) (R : Mem 64 → Prop)
    (ag ni nr : BitVec 64) (ar rr scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  (Eq (((csH h ni nr).set_arena_garbage ag).At hp) ⋆ array (t := i8) h.values vals ⋆
    array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆
    array (t := i32) h.red_refs rr ⋆ array (t := i32) h.scratch_buf scr ⋆ F hp h ⋆ R) m

private theorem cs_hdrFrame_ag (h : FullHdr) (ag : BitVec 64) :
    DenseHdrFrame h (h.set_arena_garbage ag) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem csH_frame_ag (h : FullHdr) (ni nr ag : BitVec 64) :
    DenseHdrFrame h ((csH h ni nr).set_arena_garbage ag) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem csH_self (h : FullHdr) : csH h h.num_irred h.num_redundant = h := by
  unfold csH; cases h; rfl

private theorem csH_fin (h : FullHdr) (ag ni nr : BitVec 64) :
    ((h.set_arena_garbage ag).set_num_irred ni).set_num_redundant nr =
      (csH h ni nr).set_arena_garbage ag := by
  unfold csH FullHdr.set_arena_garbage FullHdr.set_num_irred FullHdr.set_num_redundant
  cases h; rfl

private theorem csH_decClauseCount (h : FullHdr) (ni nr ag : BitVec 64) (chdr : BitVec 32) :
    let hc := decClauseCountHdr ((csH h ni nr).set_arena_garbage ag) chdr
    hc = (csH h hc.num_irred hc.num_redundant).set_arena_garbage ag := by
  unfold csH decClauseCountHdr FullHdr.set_arena_garbage; cases h
  split <;> (try split) <;> (try split) <;> rfl

/-! ## 2. Phase 2 Bucket-Sort Sub-Proof (`cs_phase2_wp`) -/

private abbrev qL {ts rs : List Ty} (op : OpCode ts rs) (args : Tup (Arg Val) ts)
    (k : Tup Val rs → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := ts, code := op, args := args } k

private abbrev qA64 (a b : Arg Val i64) := qL (OpCode.add i64) (a, b, ())
private abbrev qM64 (a b : Arg Val i64) := qL (OpCode.mul i64) (a, b, ())
private abbrev qA32 (a b : Arg Val i32) := qL (OpCode.add i32) (a, b, ())
private abbrev qZ32 (a : Arg Val i32) := qL (OpCode.zext 32 64) (a, ())
private abbrev qT32 (a : Arg Val i64) := qL (OpCode.trunc 64 32) (a, ())
private abbrev qC64 (c : CmpOp) (a b : Arg Val i64) := qL (OpCode.cmp c i64 Ty.bool rfl) (a, b, ())
private abbrev qC32 (c : CmpOp) (a b : Arg Val i32) := qL (OpCode.cmp c i32 Ty.bool rfl) (a, b, ())

private abbrev csPhase2Ast (hp arPtr rrPtr half ncand : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.var ncand, ())) Blocks.nil) fun Js =>
  qC64 .ugt (Arg.var ncand) (Arg.imm 1) fun p => Expr.jnz (Arg.var p.1)
    (qA64 (Arg.var hp) (Arg.imm 928) fun p => Expr.load i64 (Arg.var p.1) fun ld =>
    qC64 .uge (Arg.var ld) (Arg.imm 1008) fun p => Expr.jnz (Arg.var p.1)
      (qA64 (Arg.var hp) (Arg.imm 920) fun p => Expr.load i64 (Arg.var p.1) fun scrPtr =>
      Expr.group (sig := [[i64]]) (fun Js1 => Blocks.cons (fun p =>
        qC64 .ule (Arg.var p.1) (Arg.imm 1000) fun p1 => Expr.jnz (Arg.var p1.1)
          (qM64 (Arg.var p.1) (Arg.imm 4) fun p2 =>
          qA64 (Arg.var scrPtr) (Arg.var p2.1) fun p3 =>
          Expr.store (t := i32) (Arg.imm 0) (Arg.var p3.1)
            (qA64 (Arg.var p.1) (Arg.imm 1) fun p => Expr.jump Js1.1 (Arg.var p.1, ())))
          (Expr.group (sig := [[i64]]) (fun Js2 => Blocks.cons (fun p =>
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
                qC32 .ule (Arg.var ld2) (Arg.imm 1000) fun p => Expr.jnz (Arg.var p.1)
                  (qZ32 (Arg.var ld2) fun p => qM64 (Arg.var p.1) (Arg.imm 4) fun p =>
                  qA64 (Arg.var scrPtr) (Arg.var p.1) fun p =>
                  qZ32 (Arg.var ld2) fun p12 => qM64 (Arg.var p12.1) (Arg.imm 4) fun p13 =>
                  qA64 (Arg.var scrPtr) (Arg.var p13.1) fun p14 =>
                  Expr.load i32 (Arg.var p14.1) fun ld3 => qA32 (Arg.var ld3) (Arg.imm 1) fun p15 =>
                  Expr.store (Arg.var p15.1) (Arg.var p.1) (Expr.jump Jj.1 ()))
                  (Expr.jump Jj.1 ())))
              (Expr.group (sig := [[i64, i32]]) (fun Js3 => Blocks.cons (fun p =>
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
                  (Expr.group (sig := [[i64]]) (fun Js4 => Blocks.cons (fun p =>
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
                      qC32 .ule (Arg.var ld2) (Arg.imm 1000) fun p => Expr.jnz (Arg.var p.1)
                        (qZ32 (Arg.var ld2) fun p => qM64 (Arg.var p.1) (Arg.imm 4) fun p =>
                        qA64 (Arg.var scrPtr) (Arg.var p.1) fun p =>
                        Expr.load i32 (Arg.var p.1) fun ld3 => qZ32 (Arg.var ld3) fun p =>
                        Expr.group (sig := [[]])
                          (fun _ => Blocks.cons (fun _ => Expr.jump Jj.1 ()) Blocks.nil) fun Jk =>
                        qC64 .ult (Arg.var p.1) (Arg.var ncand) fun p11 => Expr.jnz (Arg.var p11.1)
                          (qA64 (Arg.var half) (Arg.var p.1) fun p12 =>
                          qM64 (Arg.var p12.1) (Arg.imm 4) fun p13 =>
                          qA64 (Arg.var rrPtr) (Arg.var p13.1) fun p14 =>
                          Expr.store (Arg.var ld1) (Arg.var p14.1)
                            (qZ32 (Arg.var ld2) fun p15 =>
                            qM64 (Arg.var p15.1) (Arg.imm 4) fun p16 =>
                            qA64 (Arg.var scrPtr) (Arg.var p16.1) fun p17 =>
                            qA64 (Arg.var p.1) (Arg.imm 1) fun p =>
                            qT32 (Arg.var p.1) fun p =>
                            Expr.store (Arg.var p.1) (Arg.var p17.1) (Expr.jump Jk.1 ())))
                          (Expr.jump Jk.1 ()))
                        (Expr.jump Jj.1 ()))
                      (Expr.group (sig := [[i64]]) (fun Js5 => Blocks.cons (fun p =>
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
                          (Expr.jump Js.1 ())) Blocks.nil)
                        fun Js5 => Expr.jump Js5.1 (Arg.imm 0, ()))) Blocks.nil)
                    fun Js4 => Expr.jump Js4.1 (Arg.imm 0, ()))) Blocks.nil)
                fun Js3 => Expr.jump Js3.1 (Arg.imm 0, Arg.imm 0, ()))) Blocks.nil)
            fun Js2 => Expr.jump Js2.1 (Arg.imm 0, ()))) Blocks.nil)
        fun Js1 => Expr.jump Js1.1 (Arg.imm 0, ()))
      (Expr.jump Js.1 ()))
    (Expr.jump Js.1 ())

private theorem cs_phase2_wp (Γ : Env) (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (Q : Post [i64]) (X : XPost) (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr)
    (vals : List (BitVec 8)) (fl ar0 ar rr scr0 : List (BitVec 32)) (R : Mem 64 → Prop)
    (ncand ag : BitVec 64) (mp : Mem 64)
    (hok0 : CollectSortOk h vals fl ar0 rr scr0)
    (har_len : ar.length = h.arena_cap.toNat) (hrr_len : rr.length = h.red_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hnd : ArenaVarsNodup h.arena_len.toNat ar)
    (hsrch : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar)
    (hrefs : arenaClauseRefs ar h.arena_len.toNat = arenaClauseRefs ar0 h.arena_len.toNat)
    (hnc_le : ncand.toNat ≤ h.red_cap.toNat / 2)
    (hrr_ok : ∀ i < ncand.toNat, (rr[i]?.getD 0#32).toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat)
    (hmp : CsMem F hp h vals fl R ag ar rr scr0 mp)
    (hQ : ∀ (ncand ag' : BitVec 64) (ar' rr' scr' : List (BitVec 32)) (m' : Mem 64),
      let h' := h.set_arena_garbage ag'
      CollectSortOk h' vals fl ar' rr' scr' →
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
      ArenaVarsNodup h.arena_len.toNat ar' →
      arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs ar0 h.arena_len.toNat →
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
      ncand.toNat ≤ h.red_cap.toNat / 2 →
      (∀ i < ncand.toNat, (rr'[i]?.getD 0#32).toNat ∈ arenaClauseRefs ar' h.arena_len.toNat) →
      (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.arena ar' ⋆ array (t := i32) h.red_refs rr' ⋆
        array (t := i32) h.scratch_buf scr' ⋆ F hp h' ⋆ R) m' → Q (ncand, ()) m') :
    wp Γ Q X (csPhase2Ast hp h.arena h.red_refs (h.red_cap >>> (1 : Nat)) ncand) mp := by
  have hmv_lt := hok0.max_vars_lt; have hac_lt := hok0.arena_cap_lt
  have hrc_lt := hok0.red_cap_lt; have hsc_lt := hok0.scratch_cap_lt
  have hcv_le := hok0.cur_vars_le; have hal_le := hok0.arena_len_le
  have hvals_len := hok0.vals_len; have hfl_len := hok0.fl_len
  unfold dimacsBound at hmv_lt hac_lt hrc_lt hsc_lt
  have hhalf_eq : (h.red_cap >>> (1 : Nat)).toNat = h.red_cap.toNat / 2 := cs_half_toNat h.red_cap
  let refs0 := arenaClauseRefs ar0 h.arena_len.toNat
  let FinSt := List (BitVec 32) × List (BitVec 32)
  let FinInv : FinSt → Mem 64 → Prop := fun (rrf, scrf) mf =>
    rrf.length = h.red_cap.toNat ∧ scrf.length = h.scratch_cap.toNat ∧
    (∀ k < ncand.toNat, (rrf[k]?.getD 0#32).toNat ∈ refs0) ∧
    CsMem F hp h vals fl R ag ar rrf scrf mf
  unfold csPhase2Ast
  refine wp_join_state0 (α := FinSt) FinInv ?_ ?_
  · rintro _ ⟨rrf, scrf⟩ mf ⟨hrrf, hscrf, hrrf_ok, hmf⟩
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic =>
        refine hQ ncand ag ar rrf scrf mf
          ⟨hmv_lt, hac_lt, hrc_lt, hsc_lt, hcv_le, hal_le, hvals_len, hfl_len, har_len,
           hrrf, hscrf⟩ ha hnd hrefs hsrch hnc_le (fun i hi => hrefs.symm ▸ hrrf_ok i hi) ?_
        rw [hF hp h (h.set_arena_garbage ag) (cs_hdrFrame_ag h ag)] at hmf
        exact hmf
  · intro _ hJf
    have hskip : FinInv (rr, scr0) mp := ⟨hrr_len, hok0.scr_len, hrr_ok, hmp⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hsc_ge : 1008 ≤ h.scratch_cap.toNat := by assumption
          refine wp_while_state1 (α := BitVec 64 × List (BitVec 32)) (fun s => s.1)
            (fun s => 1001 - s.1.toNat)
            (fun (b, scr1) m1 => scr1.length = h.scratch_cap.toNat ∧ b.toNat ≤ 1001 ∧
              CsMem F hp h vals fl R ag ar rr scr1 m1) ?_ ?_
          · intro _ hL1
            sym =>
              fsteps_nogrp
              ftactic => exact hL1 (0#64, scr0) mp ⟨hok0.scr_len, Nat.zero_le _, hmp⟩
          · rintro _ ⟨b, scr1⟩ m1 ⟨hsc1, hb_le, hm1⟩ hL1
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hb_lt : b.toNat ≤ 1000 := by assumption
                  have hb1 : (b + 1#64).toNat = b.toNat + 1 := by grind (instances := 0)
                  exact hL1 (b + 1#64, scr1.set b.toNat 0#32) _ (by dsimp only; omega)
                    ⟨by simp [hsc1], by omega, by framecalc⟩
              · ftactic =>
                  let L2St := BitVec 64 × List (BitVec 32) × List (BitVec 32)
                  let L2Inv : L2St → Mem 64 → Prop := fun (i, scr2, rr2) m2 =>
                    scr2.length = h.scratch_cap.toNat ∧ rr2.length = h.red_cap.toNat ∧
                    i.toNat ≤ ncand.toNat ∧
                    (∀ k < ncand.toNat, rr2[k]? = rr[k]?) ∧
                    (∀ k < i.toNat, (rr2[h.red_cap.toNat / 2 + k]?.getD 0#32).toNat ∈ refs0) ∧
                    CsMem F hp h vals fl R ag ar rr2 scr2 m2
                  refine wp_while_state1 (α := L2St) (fun s => s.1)
                    (fun s => ncand.toNat - s.1.toNat) L2Inv ?_ ?_
                  · intro _ hL2
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hL2 (0#64, scr1, rr) m1 ⟨hsc1, hrr_len, Nat.zero_le _,
                          fun _ _ => rfl, fun _ hk => by simp at hk, hm1⟩
                  · rintro _ ⟨i, scr2, rr2⟩ m2 ⟨hsc2, hrr2, hi_le, hlo2, hhi2, hm2⟩ hL2
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hi_lt : i.toNat < ncand.toNat := by assumption
                          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by grind (instances := 0)
                          obtain ⟨hcr_ref, hlo3, hhi3⟩ := cs_hist_step_refs hi_lt hnc_le
                            (by omega) (by omega) hrr_ok hlo2 hhi2
                          have hcr_wf := ha.refs_wf _ (hrefs.symm ▸ hcr_ref)
                          have hhi_add : (h.red_cap >>> (1 : Nat)).toNat + i.toNat =
                              h.red_cap.toNat / 2 + i.toNat := by rw [hhalf_eq]
                          have hhi_lt : (h.red_cap >>> (1 : Nat)).toNat + i.toNat < rr2.length := by
                            omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              let rr3 := rr2.set (h.red_cap.toNat / 2 + i.toNat)
                                (rr2[i.toNat]'(by omega))
                              refine wp_join_state0 (α := List (BitVec 32))
                                (fun scr2' m2' => scr2'.length = h.scratch_cap.toNat ∧
                                  CsMem F hp h vals fl R ag ar rr3 scr2' m2') ?_ ?_
                              · intro _ scr2' m2' ⟨hsc2', hm2'⟩
                                rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact hL2 (i + 1#64, scr2', rr3) m2' (by dsimp only; omega)
                                      ⟨hsc2', by simp [rr3, hrr2], by omega, hlo3,
                                       by rw [hi1]; exact hhi3, hm2'⟩
                              · intro _ hJ2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hsz_le : (ar[(rr2[i.toNat]'(by omega)).toNat + 2]'(
                                          by omega)).toNat ≤ 1000 := by assumption
                                      let sz_i := (ar[(rr2[i.toNat]'(by omega)).toNat + 2]'(
                                        by omega)).toNat
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          exact hJ2 (scr2.set sz_i (scr2[sz_i]'(by omega) + 1#32)) _
                                            ⟨by simp [hsc2], by
                                              dsimp only [rr3, sz_i]; rw [← hhi_add]; framecalc⟩
                                  · ftactic =>
                                      exact hJ2 scr2 _ ⟨hsc2, by
                                        dsimp only [rr3]; rw [← hhi_add]; framecalc⟩
                      · ftactic =>
                          have hi_eq : i.toNat = ncand.toNat := by omega
                          refine wp_while_state (α := BitVec 64 × BitVec 32 × List (BitVec 32))
                            (fun s => (s.1, s.2.1, ())) (fun s => 1001 - s.1.toNat)
                            (fun (b, _, scr3) m3 => scr3.length = h.scratch_cap.toNat ∧
                              b.toNat ≤ 1001 ∧ CsMem F hp h vals fl R ag ar rr2 scr3 m3) ?_ ?_
                          · intro _ hL3
                            sym =>
                              fsteps_nogrp
                              ftactic => exact hL3 (0#64, 0#32, scr2) m2 ⟨hsc2, Nat.zero_le _, hm2⟩
                          · rintro _ ⟨b, sum_b, scr3⟩ m3 ⟨hsc3, hb_le, hm3⟩ hL3
                            rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hb_lt : b.toNat ≤ 1000 := by assumption
                                  have hb1 : (b + 1#64).toNat = b.toNat + 1 := by
                                    grind (instances := 0)
                                  exact hL3 (b + 1#64, _, scr3.set b.toNat sum_b) _
                                    (by dsimp only; omega) ⟨by simp [hsc3], by omega, by framecalc⟩
                              · ftactic =>
                                  let ScatInv : (List (BitVec 32) × List (BitVec 32)) →
                                      Mem 64 → Prop := fun (scr4, rr4) m4 =>
                                    scr4.length = h.scratch_cap.toNat ∧
                                    rr4.length = h.red_cap.toNat ∧
                                    (∀ k < ncand.toNat, rr4[k]? = rr[k]?) ∧
                                    (∀ k < ncand.toNat,
                                      (rr4[h.red_cap.toNat / 2 + k]?.getD 0#32).toNat ∈ refs0) ∧
                                    CsMem F hp h vals fl R ag ar rr4 scr4 m4
                                  refine wp_while_state1
                                    (α := BitVec 64 × List (BitVec 32) × List (BitVec 32))
                                    (fun s => s.1) (fun s => ncand.toNat - s.1.toNat)
                                    (fun (i, scr4, rr4) m4 => i.toNat ≤ ncand.toNat ∧
                                      ScatInv (scr4, rr4) m4) ?_ ?_
                                  · intro _ hL4
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact hL4 (0#64, scr3, rr2) m3 ⟨Nat.zero_le _, hsc3, hrr2,
                                          hlo2, fun k hk => hhi2 k (by omega), hm3⟩
                                  · rintro _ ⟨i, scr4, rr4⟩ m4
                                      ⟨hi_le, hsc4, hrr4, hlo4, hhi4, hm4⟩ hL4
                                    rw [Blocks.get_here]; dsimp only
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hi_lt : i.toNat < ncand.toNat := by assumption
                                          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                                            grind (instances := 0)
                                          have hcr_ref : (rr4[i.toNat]'(by omega)).toNat ∈ refs0 :=
                                            by
                                              have h0 := hrr_ok i.toNat hi_lt
                                              rwa [← hlo4 i.toNat hi_lt,
                                                List.getElem?_eq_getElem (by omega),
                                                Option.getD_some] at h0
                                          have hcr_wf := ha.refs_wf _ (by rw [hrefs]; exact hcr_ref)
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              refine wp_join_state0
                                                (α := List (BitVec 32) × List (BitVec 32))
                                                ScatInv ?_ ?_
                                              · rintro _ ⟨scr4', rr4'⟩ m4' hSc
                                                rw [Blocks.get_here]
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    exact hL4 (i + 1#64, scr4', rr4') m4'
                                                      (by dsimp only; omega) ⟨by omega, hSc⟩
                                              · intro _ hJ4
                                                have hsc0 : ScatInv (scr4, rr4) m4 :=
                                                  ⟨hsc4, hrr4, hlo4, hhi4, hm4⟩
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      have hsz_le : (ar[(rr4[i.toNat]'(
                                                          by omega)).toNat + 2]'(by omega)).toNat ≤
                                                          1000 := by assumption
                                                      let sz_i := (ar[(rr4[i.toNat]'(
                                                        by omega)).toNat + 2]'(by omega)).toNat
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic =>
                                                          refine wp_join_state0
                                                            (α := List (BitVec 32) ×
                                                              List (BitVec 32))
                                                            ScatInv
                                                            (fun _ p m' hS => by
                                                              rw [Blocks.get_here]
                                                              sym =>
                                                                fsteps_nogrp
                                                                ftactic => exact hJ4 p m' hS) ?_
                                                          intro _ hJ5
                                                          sym =>
                                                            fsteps_nogrp
                                                            · ftactic =>
                                                                let pos32 := scr4[sz_i]'(by omega)
                                                                have hpos_lt : pos32.toNat <
                                                                    ncand.toNat := by
                                                                  dsimp only [pos32, sz_i]
                                                                  have :=
                                                                    (scr4[sz_i]'(by omega)).isLt
                                                                  omega
                                                                have hhp_add :
                                                                    pos32.toNat +
                                                                      (h.red_cap >>> (1 : Nat)
                                                                        ).toNat
                                                                    = h.red_cap.toNat / 2 +
                                                                      pos32.toNat := by
                                                                  rw [hhalf_eq]; omega
                                                                obtain ⟨hlo5, hhi5⟩ :=
                                                                  cs_scatter_step_refs hpos_lt
                                                                    hnc_le (by omega) hcr_ref hlo4
                                                                    hhi4
                                                                exact hJ5
                                                                  (scr4.set sz_i
                                                                    ((pos32.setWidth 64 +
                                                                      1#64).setWidth 32),
                                                                   rr4.set
                                                                    (h.red_cap.toNat / 2 +
                                                                      pos32.toNat)
                                                                    (rr4[i.toNat]'(by omega))) _
                                                                  ⟨by simp [hsc4], by simp [hrr4],
                                                                   hlo5, hhi5, by
                                                                    dsimp only [pos32, sz_i]
                                                                    rw [← hhp_add]; framecalc⟩
                                                            · ftactic =>
                                                                exact hJ5 (scr4, rr4) m4 hsc0
                                                  · ftactic => exact hJ4 (scr4, rr4) m4 hsc0
                                      · ftactic =>
                                          refine wp_while_state1 (α := BitVec 64 × List (BitVec 32))
                                            (fun s => s.1) (fun s => ncand.toNat - s.1.toNat)
                                            (fun (i, rr5) m5 => rr5.length = h.red_cap.toNat ∧
                                              i.toNat ≤ ncand.toNat ∧
                                              (∀ k < i.toNat, (rr5[k]?.getD 0#32).toNat ∈ refs0) ∧
                                              (∀ k < ncand.toNat,
                                                (rr5[h.red_cap.toNat / 2 + k]?.getD 0#32).toNat ∈
                                                  refs0) ∧
                                              CsMem F hp h vals fl R ag ar rr5 scr4 m5) ?_ ?_
                                          · intro _ hL5
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                exact hL5 (0#64, rr4) m4 ⟨hrr4, Nat.zero_le _,
                                                  fun _ hk => by simp at hk, hhi4, hm4⟩
                                          · rintro _ ⟨i, rr5⟩ m5 ⟨hrr5, hi_le, hlo5, hhi5, hm5⟩ hL5
                                            rw [Blocks.get_here]; dsimp only
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hi_lt : i.toNat < ncand.toNat := by
                                                    assumption
                                                  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                                                    grind (instances := 0)
                                                  have hhi_add : (h.red_cap >>> (1 : Nat)).toNat +
                                                      i.toNat = h.red_cap.toNat / 2 + i.toNat := by
                                                    rw [hhalf_eq]
                                                  have hhi_lt : (h.red_cap >>> (1 : Nat)).toNat +
                                                      i.toNat < rr5.length := by omega
                                                  obtain ⟨hlo5', hhi5'⟩ := cs_copy_step_refs hi_lt
                                                    hnc_le (by omega) (by omega) hlo5 hhi5
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      exact hL5 (i + 1#64,
                                                        rr5.set i.toNat
                                                          (rr5[h.red_cap.toNat / 2 + i.toNat]'(
                                                            by omega))) _ (by dsimp only; omega)
                                                        ⟨by simp [hrr5], by omega,
                                                         by rw [hi1]; exact hlo5', hhi5', by
                                                          simp only [← hhi_add]; framecalc⟩
                                              · ftactic =>
                                                  have hi_eq : i.toNat = ncand.toNat := by omega
                                                  exact hJf (rr5, scr4) m5 ⟨hrr5, hsc4,
                                                    fun k hk => hlo5 k (by omega), hm5⟩
      · ftactic => exact hJf (rr, scr0) mp hskip
      · ftactic => exact hJf (rr, scr0) mp hskip

/-! ## 3. Framed and Unframed WP Soundness Proofs -/

/-- Framed WP soundness proof for `kissat_forward_collect_and_sort`. -/
public theorem kissat_forward_collect_and_sort_wp_framed (Γ : Env)
    (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hNext : Γ.Has "kissat_arena_next" (arenaNextSpecWith F))
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF)) :
    ∀ a m Q X, forwardCollectAndSortSpecWith F a m Q X →
      Func.wp Γ kissat_forward_collect_and_sort_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, F_cur, vals, fl0, ar0, rr0, scr0, R, hok0, ha0, hnd0, hsrch0,
    hm0, hQ⟩
  have hmv_lt := hok0.max_vars_lt; have hac_lt := hok0.arena_cap_lt
  have hrc_lt := hok0.red_cap_lt; have hsc_lt := hok0.scratch_cap_lt
  have hcv_le := hok0.cur_vars_le; have hal_le := hok0.arena_len_le
  have hvals_len := hok0.vals_len; have hfl0_len := hok0.fl_len
  unfold dimacsBound at hmv_lt hac_lt hrc_lt hsc_lt
  have hhalf_eq : (h.red_cap >>> (1 : Nat)).toNat = h.red_cap.toNat / 2 := cs_half_toNat h.red_cap
  let refs0 := arenaClauseRefs ar0 h.arena_len.toNat
  let Phase1St := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
  let Phase1Inv : Phase1St → Mem 64 → Prop := fun (ncand, p, ag, ni, nr, flc, ar, rr) mp =>
    p.toNat ≤ h.arena_len.toNat ∧
    (p.toNat = h.arena_len.toNat ∨ p.toNat ∈ refs0) ∧
    flc.length = h.max_vars.toNat ∧
    ar.length = h.arena_cap.toNat ∧ rr.length = h.red_cap.toNat ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
    ArenaVarsNodup h.arena_len.toNat ar ∧
    arenaClauseRefs ar h.arena_len.toNat = refs0 ∧
    Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
    ncand.toNat ≤ h.red_cap.toNat / 2 ∧
    (∀ i < ncand.toNat, (rr[i]?.getD 0#32).toNat ∈ refs0) ∧
    CsMem1 F hp h vals flc R ag ni nr ar rr scr0 mp
  unfold Func.wp kissat_forward_collect_and_sort_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (α := Phase1St) (fun st => (st.1, st.2.1, ()))
        (fun st => h.arena_len.toNat - st.2.1.toNat) Phase1Inv ?_ ?_
      · intro _ hLoop
        sym =>
          fsteps_nogrp
          ftactic =>
            refine hLoop (0#64, 0#64, h.arena_garbage, h.num_irred, h.num_redundant,
              fl0, ar0, rr0) m0 ⟨Nat.zero_le _, ?_, hfl0_len, hok0.ar_len, hok0.rr_len,
              ha0, hnd0, rfl, hsrch0, Nat.zero_le _, fun _ hi => by simp at hi, ?_⟩
            · by_cases hz : h.arena_len.toNat = 0
              · exact Or.inl hz.symm
              · exact Or.inr (arenaClauseRefs_zero_mem ha0 (Nat.pos_of_ne_zero hz))
            · rw [csH_self]; exact hm0
      · rintro _ ⟨ncand, p, ag, ni, nr, flc, ar, rr⟩ mp
          ⟨hp_le, hp_mem, hflc_len, har_len, hrr_len, ha, hnd, hrefs, hsrch,
           hnc_le, hrr_ok, hmp⟩ hLoop
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hp_lt : p.toNat < h.arena_len.toNat := by
                simpa only [FullHdr.set_arena_garbage, csH_arena_len] using
                  (by assumption : p.toNat < ((csH h ni nr).set_arena_garbage ag).arena_len.toNat)
              have hp_ref : p.toNat ∈ arenaClauseRefs ar h.arena_len.toNat :=
                hrefs.symm ▸ hp_mem.resolve_left (by omega)
              have hwf_p := ha.refs_wf p.toNat hp_ref
              have hp_ar : p.toNat < ar.length := by omega
              have hp2_ar : p.toNat + 2 < ar.length := by omega
              have hp32 : (p.setWidth 32).toNat = p.toNat := bv64_setWidth32_toNat (by omega)
              have hnb := arenaNextOff_bounds (ar := ar) (alen := h.arena_len.toNat)
                (cref := p.toNat) hwf_p.1
              have hnp_mem : arenaNextOff ar h.arena_len.toNat p.toNat = h.arena_len.toNat ∨
                  arenaNextOff ar h.arena_len.toNat p.toNat ∈ refs0 := by
                rw [← hrefs]; exact arenaClauseRefs_next_mem ha hp_ref
              sym =>
                fsteps_nogrp
                ftactic =>
                  let h_s := (csH h ni nr).set_arena_garbage ag
                  refine wp_call_of_spec _ _ (hNext _ mp _ X ?_)
                  dsimp only [arenaNextSpecWith, T.vals, Arg.val]
                  refine ⟨h_s, ar,
                    array (t := i8) h.values vals ⋆ array (t := i32) h.flags flc ⋆
                    array (t := i32) h.red_refs rr ⋆ array (t := i32) h.scratch_buf scr0 ⋆ R,
                    ⟨by simp only [h_s, FullHdr.set_arena_garbage, csH_arena_len, csH_arena_cap]
                        exact hal_le,
                     by simp only [h_s, FullHdr.set_arena_garbage, csH_arena_cap]; exact har_len,
                     by simp only [h_s, FullHdr.set_arena_garbage, csH_arena_cap]
                        change h.arena_cap.toNat < 2 ^ 62; omega⟩, ?_, ?_⟩
                  · rw [← hF hp h h_s (csH_frame_ag h ni nr ag)]
                    simp only [h_s, FullHdr.set_arena_garbage, csH_arena]
                    framecalc
                  · let np := (BitVec.ofNat 32 (arenaNextOff ar
                      h_s.arena_len.toNat (p.setWidth 32).toNat)).setWidth 64
                    have hnp_toNat : np.toNat = arenaNextOff ar h.arena_len.toNat p.toNat := by
                      have := hnb.2
                      have hal_s : h_s.arena_len = h.arena_len := by
                        simp only [h_s, FullHdr.set_arena_garbage, csH_arena_len]
                      dsimp only [np]; rw [hal_s, hp32]; grind (instances := 0)
                    let CandSt := BitVec 64 × BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64 ×
                      List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
                    let CandInv : CandSt → Mem 64 → Prop :=
                        fun (ncj, _hdj, agj, nij, nrj, flj, arj, rrj) mj =>
                      flj.length = h.max_vars.toNat ∧
                      arj.length = h.arena_cap.toNat ∧ rrj.length = h.red_cap.toNat ∧
                      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arj ∧
                      ArenaVarsNodup h.arena_len.toNat arj ∧
                      arenaClauseRefs arj h.arena_len.toNat = refs0 ∧
                      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs arj h.arena_len.toNat) arj ∧
                      ncj.toNat ≤ h.red_cap.toNat / 2 ∧
                      (∀ i < ncj.toNat, (rrj[i]?.getD 0#32).toNat ∈ refs0) ∧
                      CsMem1 F hp h vals flj R agj nij nrj arj rrj scr0 mj
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_state (ts := [i64, i32]) (α := CandSt)
                          (fun st => (st.1, st.2.1, ())) CandInv ?_ ?_
                        · rintro _ ⟨ncj, _hdj, agj, nij, nrj, flj, arj, rrj⟩ mj
                            ⟨hflj, harj, hrrj, haj, hndj, hrefsj, hsrchj, hncj, hrrj_ok, hmj⟩
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact hLoop (ncj, np, agj, nij, nrj, flj, arj, rrj) mj
                                (by dsimp only; rw [hnp_toNat]; have := hnb.1; have := hnb.2; omega)
                                ⟨by rw [hnp_toNat]; exact hnb.2,
                                 by rw [hnp_toNat]; exact hnp_mem,
                                 hflj, harj, hrrj, haj, hndj, hrefsj, hsrchj, hncj, hrrj_ok, hmj⟩
                        · intro _ hJp
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                let hdr_p := ar[p.toNat]'hp_ar
                                let sz_p := ar[p.toNat + 2]'hp2_ar
                                have hhdr_eq : hdr_p = arenaHdr ar p.toNat := by
                                  dsimp only [hdr_p]; unfold arenaHdr
                                  rw [List.getElem?_eq_getElem hp_ar, Option.getD_some]
                                have hsz_eq : sz_p.toNat = arenaClauseSize ar p.toNat := by
                                  dsimp only [sz_p]; unfold arenaClauseSize
                                  rw [List.getElem?_eq_getElem hp2_ar, Option.getD_some]
                                have hng : arenaClauseGarb ar p.toNat = false := by
                                  unfold arenaClauseGarb; rw [← hhdr_eq]
                                  have hgr := bv32_and_garb_red_eq_zero (by assumption)
                                  simp only [hdr_p, hgr, bne_self_eq_false]
                                let HdrSt := BitVec 32 × List (BitVec 32)
                                let HdrInv : HdrSt → Mem 64 → Prop := fun (hdr_c, arc) mc =>
                                  arc.length = h.arena_cap.toNat ∧
                                  ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arc ∧
                                  ArenaVarsNodup h.arena_len.toNat arc ∧
                                  arenaClauseRefs arc h.arena_len.toNat = refs0 ∧
                                  Spec.Arena.arenaLargeSrchOk
                                    (arenaClauseRefs arc h.arena_len.toNat)
                                    arc ∧
                                  arenaClauseGarb arc p.toNat = false ∧
                                  arenaClauseSize arc p.toNat = sz_p.toNat ∧
                                  hdr_c = arenaHdr arc p.toNat ∧
                                  CsMem1 F hp h vals flc R ag ni nr arc rr scr0 mc
                                refine wp_join_state (ts := [i32]) (α := HdrSt)
                                  (fun st => (st.1, ())) HdrInv ?_ ?_
                                · rintro _ ⟨hdr_c, arc⟩ mc
                                    ⟨harc, hac, hndc, hrefsc, hsrchc, hngc, hszc, hhc, hmc⟩
                                  rw [Blocks.get_here]; dsimp only
                                  have hp_refc : p.toNat ∈ arenaClauseRefs arc h.arena_len.toNat :=
                                    hrefsc.symm ▸ (hrefs ▸ hp_ref)
                                  have hwf_c := hac.refs_wf p.toNat hp_refc
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_while_break_state
                                        (brkTs := [.bool, i32, i32]) (lpTs := [i32, i32])
                                        (β := Bool × BitVec 32 × BitVec 32)
                                        (α := BitVec 32 × BitVec 32)
                                        (fun b => (b.1, b.2.1, b.2.2, ())) (fun _ ms => ms = mc)
                                        (fun s => (s.1, s.2, ())) (fun s => sz_p.toNat - s.2.toNat)
                                        (fun s mk => s.2.toNat ≤ sz_p.toNat ∧ mk = mc) ?_ ?_ ?_
                                      · rintro _ ⟨sat_b, _sc, _kk⟩ ms hms; subst ms
                                        rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            refine wp_join_state (ts := [i64])
                                              (α := BitVec 64 × BitVec 64 × BitVec 64 ×
                                                BitVec 64 × List (BitVec 32) ×
                                                List (BitVec 32) × List (BitVec 32))
                                              (fun st => (st.1, ()))
                                              (fun (nc', ag', ni', nr', fl', ar', rr') mr =>
                                                CandInv (nc', hdr_c, ag', ni', nr', fl', ar', rr')
                                                  mr) ?_ ?_
                                            · rintro _ ⟨nc', ag', ni', nr', fl', ar', rr'⟩ mr hC
                                              rw [Blocks.get_here]; dsimp only
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  exact hJp (nc', hdr_c, ag', ni', nr', fl',
                                                    ar', rr') mr hC
                                            · intro _ hJ40
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    refine wp_call_of_spec _ _
                                                      (hMarkRem (hp, p.setWidth 32, ()) mc _ X ?_)
                                                    refine ⟨h_s, arc, vals, flc,
                                                      array (t := i32) h.red_refs rr ⋆
                                                      array (t := i32) h.scratch_buf scr0 ⋆ R,
                                                      by simp only [h_s, FullHdr.set_arena_garbage,
                                                           csH_max_vars]; exact hmv_lt,
                                                      by simp only [h_s, FullHdr.set_arena_garbage,
                                                           csH_arena_cap]; exact hac_lt,
                                                      by simp only [h_s, FullHdr.set_arena_garbage,
                                                           csH_cur_vars, csH_max_vars]
                                                         exact hcv_le,
                                                      by simp only [h_s, FullHdr.set_arena_garbage,
                                                           csH_arena_len, csH_arena_cap]
                                                         exact hal_le,
                                                      by simp only [h_s, FullHdr.set_arena_garbage,
                                                           csH_arena_cap]; exact harc,
                                                      by simp only [h_s, FullHdr.set_arena_garbage,
                                                           csH_max_vars]; exact hvals_len,
                                                      by simp only [h_s, FullHdr.set_arena_garbage,
                                                           csH_max_vars]; exact hflc_len,
                                                      (by rw [hp32]; omega),
                                                      fun _ => by
                                                        have har2 : (arc[p.toNat + 2]'(
                                                            by omega)).toNat = sz_p.toNat := by
                                                          rw [← hszc]; unfold arenaClauseSize
                                                          rw [List.getElem?_eq_getElem (by omega),
                                                            Option.getD_some]
                                                        have hwf_bd : p.toNat + 3 + sz_p.toNat ≤
                                                            h.arena_len.toNat := by
                                                          rw [hszc] at hwf_c
                                                          exact Nat.le_trans hwf_c.2.2.1
                                                            hwf_c.2.2.2.1
                                                        have hal_s : h_s.arena_len = h.arena_len :=
                                                          by simp only [h_s,
                                                            FullHdr.set_arena_garbage,
                                                            csH_arena_len]
                                                        rw [hal_s, hp32, List.getElem?_eq_getElem
                                                          (by omega), Option.getD_some, har2]
                                                        exact hwf_bd,
                                                      ?_, fun fl' m1 hfl'_len _ hm1 => ?_⟩
                                                    · rw [← hF hp h h_s (csH_frame_ag h ni nr ag)]
                                                      simp only [h_s, FullHdr.set_arena_garbage,
                                                        csH_arena, csH_values, csH_flags]
                                                      framecalc
                                                    · have hfl' : fl'.length = h.max_vars.toNat :=
                                                        hfl'_len.trans hflc_len
                                                      refine wp_call_of_spec _ _
                                                        (hDec (hp, hdr_c, ()) m1 _ X ?_)
                                                      refine ⟨h_s,
                                                        array (t := i8) h.values vals ⋆
                                                        array (t := i32) h.flags fl' ⋆
                                                        array (t := i32) h.arena arc ⋆
                                                        array (t := i32) h.red_refs rr ⋆
                                                        array (t := i32) h.scratch_buf scr0 ⋆ R,
                                                        by simp only [h_s,
                                                             FullHdr.set_arena_garbage,
                                                             csH_values, csH_flags,
                                                             csH_arena] at hm1
                                                           framecalc,
                                                        fun m2 hm2 => ?_⟩
                                                      let hc := decClauseCountHdr h_s hdr_c
                                                      have hhc_eq := csH_decClauseCount h ni nr ag
                                                        hdr_c
                                                      rw [hhc_eq] at hm2
                                                      let ag' := ag + 3#64 + sz_p.setWidth 64
                                                      rw [← hF hp h _
                                                        (csH_frame_ag h _ _ ag)] at hm2
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic =>
                                                          have hmg := cs_mark_garb_pres (by omega)
                                                            hac hndc hsrchc hp_refc hhc
                                                          refine hJ40 (ncand, ag', hc.num_irred,
                                                            hc.num_redundant, fl',
                                                            arc.set p.toNat
                                                              (hdr_c ||| 0x00080000#32),
                                                            rr) _ ⟨hfl', by simp [harc], hrr_len,
                                                            hmg.1, hmg.2.1, hmg.2.2.1.trans hrefsc,
                                                            hmg.2.2.2, hnc_le, hrr_ok, ?_⟩
                                                          framecalc
                                                · ftactic =>
                                                    refine wp_join_state (ts := [i64])
                                                      (α := BitVec 64 × List (BitVec 32))
                                                      (fun st => (st.1, ()))
                                                      (fun (nc', rr') mr =>
                                                        CandInv (nc', hdr_c, ag, ni, nr, flc,
                                                          arc, rr') mr) ?_ ?_
                                                    · rintro _ ⟨nc', rr'⟩ mr hC
                                                      rw [Blocks.get_here]; dsimp only
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic =>
                                                          exact hJ40 (nc', ag, ni, nr, flc,
                                                            arc, rr') mr hC
                                                    · intro _ hJ41
                                                      have hkeep : CandInv (ncand, hdr_c, ag, ni,
                                                          nr, flc, arc, rr) mc :=
                                                        ⟨hflc_len, harc, hrr_len, hac, hndc, hrefsc,
                                                         hsrchc, hnc_le, hrr_ok, hmc⟩
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            have hnc_lt : ncand.toNat <
                                                                h.red_cap.toNat / 2 := by
                                                              rw [← hhalf_eq]; assumption
                                                            have hnc1 : (ncand + 1#64).toNat =
                                                                ncand.toNat + 1 := by
                                                              grind (instances := 0)
                                                            have hrr' := cs_push_rr_refs hrr_ok
                                                              (by omega) hnc1 hp32 (hrefs ▸ hp_ref)
                                                            sym =>
                                                              fsteps_nogrp
                                                              ftactic =>
                                                                refine hJ41 (ncand + 1#64,
                                                                  rr.set ncand.toNat
                                                                    (p.setWidth 32)) _
                                                                  ⟨hflc_len, harc,
                                                                    by simp [hrr_len],
                                                                   hac, hndc, hrefsc, hsrchc,
                                                                   by omega, hrr', ?_⟩
                                                                framecalc
                                                        · ftactic =>
                                                            exact hJ41 (ncand, rr) mc hkeep
                                                        · ftactic =>
                                                            exact hJ41 (ncand, rr) mc hkeep
                                                        · ftactic =>
                                                            exact hJ41 (ncand, rr) mc hkeep
                                      · rintro _ _ ⟨scnt_k, k⟩ mk hBk hLk ⟨hk_le, rfl⟩
                                        rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hk_lt : k.toNat < sz_p.toNat := by assumption
                                              have hpi_ar : p.toNat + k.toNat + 3 < arc.length := by
                                                omega
                                              have hl_lt := cs_lit_lt hac (by omega) hp_refc hngc
                                                hszc hk_lt hpi_ar
                                              have hl_vlt :
                                                  (arc[p.toNat + k.toNat + 3]'hpi_ar).toNat <
                                                    vals.length := by omega
                                              have hk1 : (k + 1#32).toNat = k.toNat + 1 := by
                                                grind (instances := 0)
                                              have hfl_lt :
                                                  ((arc[p.toNat + k.toNat + 3]'hpi_ar) >>>
                                                    (1 : Nat)).toNat < flc.length := by
                                                rw [BitVec.toNat_ushiftRight,
                                                  Nat.shiftRight_eq_div_pow]; omega
                                              refine wp_join_state_pure (ts := [i32])
                                                (α := BitVec 32) (fun x => (x, ()))
                                                (fun _ => True) ?_ ?_
                                              · intro _ sc' _
                                                rw [Blocks.get_here]; dsimp only
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic => exact hBk (true, sc', k) mk rfl
                                                  · ftactic =>
                                                      exact hLk (sc', k + 1#32) mk
                                                        (by dsimp only; omega)
                                                        ⟨by dsimp only; omega, rfl⟩
                                              · intro _ hJs
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic => exact trivial
                                                  · ftactic => exact trivial
                                          · ftactic => exact hBk (false, scnt_k, k) mk rfl
                                      · intro _ _ _ hLk
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => exact hLk (0#32, 0#32) mc ⟨Nat.zero_le _, rfl⟩
                                · intro _ hJc
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hcl := cs_clear_sub_pres (by omega) ha hnd hsrch
                                          hp_ref hp_ar hhdr_eq
                                        refine hJc (hdr_p &&& ~~~0x01000000#32,
                                          ar.set p.toNat (hdr_p &&& ~~~0x01000000#32)) _
                                          ⟨by simp [har_len], hcl.1, hcl.2.1,
                                           hcl.2.2.1.trans hrefs, hcl.2.2.2.1,
                                           hcl.2.2.2.2.1.trans hng,
                                           hcl.2.2.2.2.2.1.trans hsz_eq.symm, hcl.2.2.2.2.2.2,
                                           ?_⟩
                                        framecalc
                                    · ftactic =>
                                        exact hJc (hdr_p, ar) mp ⟨har_len, ha, hnd, hrefs, hsrch,
                                          hng, hsz_eq.symm, hhdr_eq, hmp⟩
                            · ftactic =>
                                exact hJp (ncand, ar[p.toNat]'hp_ar, ag, ni, nr, flc, ar, rr)
                                  mp ⟨hflc_len, har_len, hrr_len, ha, hnd, hrefs, hsrch,
                                    hnc_le, hrr_ok, hmp⟩
                            · ftactic =>
                                exact hJp (ncand, ar[p.toNat]'hp_ar, ag, ni, nr, flc, ar, rr)
                                  mp ⟨hflc_len, har_len, hrr_len, ha, hnd, hrefs, hsrch,
                                    hnc_le, hrr_ok, hmp⟩
          · ftactic =>
              rw [← csH_arena h ni nr, ← csH_red_refs h ni nr, ← csH_red_cap h ni nr]
              exact cs_phase2_wp Γ F hF Q X F_cur hp (csH h ni nr) vals flc ar0 ar rr scr0 R
                ncand ag mp
                ⟨by simpa only [csH_max_vars] using hok0.max_vars_lt,
                 by simpa only [csH_arena_cap] using hok0.arena_cap_lt,
                 by simpa only [csH_red_cap] using hok0.red_cap_lt,
                 by simpa only [csH_scratch_cap] using hok0.scratch_cap_lt,
                 by simpa only [csH_cur_vars, csH_max_vars] using hok0.cur_vars_le,
                 by simpa only [csH_arena_len, csH_arena_cap] using hok0.arena_len_le,
                 by simpa only [csH_max_vars] using hvals_len,
                 by simpa only [csH_max_vars] using hflc_len,
                 by simpa only [csH_arena_cap] using hok0.ar_len,
                 by simpa only [csH_red_cap] using hrr_len,
                 by simpa only [csH_scratch_cap] using hok0.scr_len⟩
                (by simp only [csH_arena_cap]; exact har_len)
                (by simp only [csH_red_cap]; exact hrr_len)
                (by simp only [csH_cur_vars, csH_arena_len]; exact ha)
                (by simp only [csH_arena_len]; exact hnd)
                (by simp only [csH_arena_len]; exact hsrch)
                (by simp only [csH_arena_len]; exact hrefs)
                (by simp only [csH_red_cap]; exact hnc_le)
                (by simp only [csH_arena_len]; exact hrr_ok)
                (by simp only [CsMem, csH_values, csH_flags, csH_arena, csH_red_refs,
                      csH_scratch_buf]
                    rwa [hF hp h (csH h ni nr) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩] at hmp)
                (fun ncand' ag' ar' rr' scr' m' hok' ha' hnd' hrefs' hsrch' hnc' hrr' hm' => by
                  rw [← csH_fin h ag' ni nr] at hok' hm'
                  simp only [csH_cur_vars, csH_arena_len, csH_red_cap]
                    at ha' hnd' hrefs' hsrch' hnc' hrr'
                  simp only [csH_values, csH_flags, csH_arena, csH_red_refs,
                    csH_scratch_buf] at hm'
                  exact hQ ncand' ag' ni nr flc ar' rr' scr' m' hok' ha' hnd' hrefs' hsrch' hnc'
                    hrr' hm')

/-- Unframed small-footprint WP soundness proof for `kissat_forward_collect_and_sort`. -/
public theorem kissat_forward_collect_and_sort_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec) :
    ∀ a m Q X, forwardCollectAndSortSpec a m Q X →
      Func.wp Γ kissat_forward_collect_and_sort_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F_cur, vals, fl, ar, rr, scr, R, hok, ha, hnd, hsrch, hm, hQ⟩
  exact kissat_forward_collect_and_sort_wp_framed Γ fwdEmpFrame fwdEmpFrame_ok
    (arenaNextSpecWith_emp_of_spec hNext) (forwardMarkRemovedClauseSpecWith_emp_of_spec hMarkRem)
    (decClauseCountSpecWith_emp_of_spec hDec) (hp, ()) m Q X
    ⟨h, F_cur, vals, fl, ar, rr, scr, R, hok, ha, hnd, hsrch,
      by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun ncand ag' ni' nr' fl' ar' rr' scr' m' hok' ha' hnd' hrefs' hsrch' hnc hrr hm' =>
        hQ ncand ag' ni' nr' fl' ar' rr' scr' m' hok' ha' hnd' hrefs' hsrch' hnc hrr
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward
