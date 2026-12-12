/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_arena
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Callees
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.ArenaPhases
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Compact.ArenaInv
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Canonical FrameCalc WP Proof for `kissat_compact_arena` (`Proofs.Compact.kissat_compact_arena`)

Verifies `Src.Compact.kissat_compact_arena_body` against both framed `compactArenaSpecWith F`
and small-footprint `compactArenaSpec` (`set_option framecalc.check true`, `0` `FullMem`,
`0` `Proof.*`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact

/-! ## 1. Loop State & Exit / Outer-Step Helpers -/

private structure CompactArenaSt (alen : Nat) where
  src : BitVec 64
  dst : BitVec 64
  fred : BitVec 64
  irred : BitVec 64
  redd : BitVec 64
  hsrc_le : src.toNat ≤ alen
  hd_le : dst.toNat ≤ src.toNat

private structure ClearLlSt where
  li : BitVec 64
  llL : List (BitVec 32)
  hli_le : li.toNat ≤ 16
  hll_len : llL.length = 16
  hclr : ∀ j < li.toNat, llL[j]? = some 0xFFFFFFFF#32

private theorem arenaLoopHdr_upd_eq (h : FullHdr) (al fr ni nr wl wu nb oom : BitVec 64) :
    (((((arenaLoopHdr h wl wu nb oom).set_arena_len al).set_arena_garbage
      0#64).set_first_reducible fr).set_num_irred ni).set_num_redundant nr =
    compactArenaUpdHdr h al fr ni nr wl wu nb oom := rfl

private theorem arena_dec_of_bounds {s o n al : Nat}
    (hb : s + 3 + o ≤ n ∧ n ≤ al) : al - n < al - s := by omega

private theorem arena_le_of_bounds {s o n : Nat} (h1 : s + 3 + o ≤ n) : s ≤ n := by omega

private theorem arena_lt31_of_lt {x al ac : Nat}
    (h1 : x < al) (h2 : al ≤ ac) (h3 : ac < 2 * dimacsBound) : x < 2 ^ 31 := by
  unfold dimacsBound at h3; omega

private theorem arena_ne_sent_of_lt {r s al ac : Nat}
    (hr : r = 2 ^ 32 - 1) (hs : s < al) (hal : al ≤ ac) (hac : ac < 2 * dimacsBound) :
    r ≠ s := by
  unfold dimacsBound at hac; omega

private theorem arena_min_sub_eq {s o al ac : Nat}
    (hf : s + 3 + o ≤ al) (hal : al ≤ ac) : min o (ac - (s + 3)) = o :=
  Nat.min_eq_left (by omega)

private theorem arena_lit_idx_lt {s j o al ac : Nat}
    (hj : j < o) (hf : s + 3 + o ≤ al) (hal : al ≤ ac) : s + 3 + j < ac := by omega

private theorem arena_bv32_roundtrip {n al ac : Nat}
    (hn : n ≤ al) (hal : al ≤ ac) (hac : ac < 2 * dimacsBound) :
    (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n ∧
    (BitVec.ofNat 64 n).toNat = n := by
  unfold dimacsBound at hac; constructor <;> grind (instances := 0)

private theorem arena_trunc32_toNat {x : BitVec 64} {al ac : Nat}
    (hx : x.toNat < al) (hal : al ≤ ac) (hac : ac < 2 * dimacsBound) :
    (x.setWidth 32).toNat = x.toNat := by
  unfold dimacsBound at hac; grind (instances := 0)

private theorem arena_cap_ok_bound {ac : Nat} (hac : ac < 2 * dimacsBound) :
    ac < 2 ^ 62 := by
  unfold dimacsBound at hac; omega

private theorem arena_shl1_toNat {cv : BitVec 64} (h : cv.toNat < 2 * dimacsBound) :
    (cv <<< (1 : BitVec 64)).toNat = 2 * cv.toNat := by
  unfold dimacsBound at h; grind (instances := 0)

private theorem compactArena_src3_check_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {src dst fred irred redd alen : BitVec 64}
    {J1 : Cont [i64, i64, i64, i64, i64, i64]}
    {K : Expr Val Cont [i64]} {M : Mem 64 → Prop} {mL : Mem 64}
    (hsrc3_le : src.toNat + 3 ≤ alen.toNat)
    (hal_lt : alen.toNat < 2 * dimacsBound)
    (_hm : M mL) (hK : wp Γ Q X K mL) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.add i64, (Arg.var src, Arg.imm 3, ())⟩ fun p_9 =>
       Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
         (Arg.var p_9.fst, Arg.var alen, ())⟩ fun p_10 =>
       Expr.jnz (Arg.var p_10.fst)
         (Expr.jump J1 (Arg.var src, Arg.var dst, Arg.var fred, Arg.var irred,
           Arg.var redd, Arg.imm 0, ()))
         K) mL := by
  unfold dimacsBound at hal_lt
  sym =>
    fsteps_nogrp
    ftactic => exact hK

private theorem compactArena_size_fit_check_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {src dst fred irred redd nsrc64 alen : BitVec 64} {old_sz : BitVec 32}
    {Jl : Cont [i64, i64, i64, i64, i64]}
    {K : Expr Val Cont [i64]} {M : Mem 64 → Prop} {mL : Mem 64}
    (hsz3 : 3 ≤ old_sz.toNat)
    (hfit : src.toNat + 3 + old_sz.toNat ≤ alen.toNat)
    (hal_lt : alen.toNat < 2 * dimacsBound)
    (_hm : M mL) (hK : wp Γ Q X K mL) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
        (Arg.var old_sz, Arg.imm 3, ())⟩ fun p_21 =>
       Expr.jnz (Arg.var p_21.fst)
         (Expr.jump Jl (Arg.var nsrc64, Arg.var dst, Arg.var fred, Arg.var irred,
           Arg.var redd, ()))
         (Expr.let_ ⟨OpCode.add i64, (Arg.var src, Arg.imm 3, ())⟩ fun p_22 =>
          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var old_sz, ())⟩ fun p_23 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var p_22.fst, Arg.var p_23.fst, ())⟩ fun p_24 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
            (Arg.var p_24.fst, Arg.var alen, ())⟩ fun p_25 =>
          Expr.jnz (Arg.var p_25.fst)
            (Expr.jump Jl (Arg.var nsrc64, Arg.var dst, Arg.var fred, Arg.var irred,
              Arg.var redd, ()))
            K)) mL := by
  unfold dimacsBound at hal_lt
  sym =>
    fsteps_nogrp
    ftactic => exact hK

private theorem sep4_box_tail {P0 P1 P2 P3 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ P3) m) : (P0 ⋆ (P1 ⋆ P2 ⋆ P3)) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem sep12_box_tail
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11) m) :
    (P0 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11)) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem sep12_to_arrset
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11) m) :
    (P0 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9) ⋆ P10 ⋆ P11) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem sep12_from_arrset_left
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9) ⋆ P10 ⋆ P11) m) :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem sep12_from_box_right
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ ((P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9) ⋆ P10 ⋆ P11)) m) :
    (P0 ⋆ (P1 ⋆ (P2 ⋆ (P3 ⋆ (P4 ⋆ (P5 ⋆ (P6 ⋆ (P7 ⋆ (P8 ⋆ (P9 ⋆ (P10 ⋆ P11))))))))))) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem sep12_pull8
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ (P1 ⋆ (P2 ⋆ (P3 ⋆ (P4 ⋆ (P5 ⋆ (P6 ⋆ (P7 ⋆ (P8 ⋆ (P9 ⋆ (P10 ⋆ P11))))))))))) m) :
    (P8 ⋆ (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P9 ⋆ P10 ⋆ P11)) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem sep12_unpull8
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P8 ⋆ (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P9 ⋆ P10 ⋆ P11)) m) :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem sep12_pull1_from_arrset
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9) ⋆ P10 ⋆ P11) m) :
    (P1 ⋆ (P0 ⋆ (P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11))) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem sep12_next_from_arrset
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9) ⋆ P10 ⋆ P11) m) :
    (P0 ⋆ P1 ⋆ (P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11)) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem sep11_add_emp10
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P11 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P11) m) :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ emp ⋆ P11) m := by
  simpa only [sep_emp] using hm

private theorem sep12_drop_emp10
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P11 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ emp ⋆ P11) m) :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P11) m := by
  simpa only [sep_emp] using hm

private theorem bv32_bit31_zero_of_lt {x : BitVec 32} (hlt31 : x.toNat < 2 ^ 31) :
    (x &&& 0x80000000#32) = 0#32 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases h31 : i = 31
  · subst h31
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow hlt31, Bool.false_and]
  · have hz : (0x80000000#32 : BitVec 32)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat,
        show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 by decide, Nat.testBit_two_pow]
      simp [Ne.symm h31]
    rw [hz, Bool.and_false]

private theorem clear_ll_idx_facts {li : BitVec 64} (hlt : li.toNat < 16) :
    (li + 1#64).toNat = li.toNat + 1 ∧
    (li * 4#64).toNat / 4 = li.toNat ∧
    16 - (li + 1#64).toNat < 16 - li.toNat ∧
    (li + 1#64).toNat ≤ 16 := by
  refine ⟨by grind (instances := 0), by grind (instances := 0), ?_⟩
  have : (li + 1#64).toNat = li.toNat + 1 := by grind (instances := 0)
  omega

private noncomputable def clearLlLoopExpr (llPtr status : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js =>
   Blocks.cons (fun p =>
   Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
     (Arg.var p.fst, Arg.imm 16, ())⟩ fun p_13 =>
   Expr.jnz (Arg.var p_13.fst)
   (Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p_14 =>
    Expr.let_ ⟨OpCode.add i64, (Arg.var llPtr, Arg.var p_14.fst, ())⟩ fun p_15 =>
    Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_15.fst)
    (Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
     Expr.jump Js.fst (Arg.var p.fst, ())))
   (Expr.ret (Arg.var status, ()))) Blocks.nil) fun Js =>
   Expr.jump Js.fst (Arg.imm 0, ())

private theorem clear_ll_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {llPtr status : BitVec 64} {ll : List (BitVec 32)} {R_ll : Mem 64 → Prop} {m5 : Mem 64}
    (hll_len : ll.length = 16)
    (hm5 : (array (t := i32) llPtr ll ⋆ R_ll) m5)
    (hQ : ∀ (ll' : List (BitVec 32)) (m' : Mem 64),
      ll'.length = 16 →
      (∀ j < 16, ll'[j]? = some 0xFFFFFFFF#32) →
      (array (t := i32) llPtr ll' ⋆ R_ll) m' →
      Q (status, ()) m') :
    wp Γ Q X (clearLlLoopExpr llPtr status) m5 := by
  unfold clearLlLoopExpr
  let LlInv : ClearLlSt → Mem 64 → Prop := fun st mLi =>
    (array (t := i32) llPtr st.llL ⋆ R_ll) mLi
  refine wp_while_state (fun st : ClearLlSt => (st.li, ()))
    (fun st => 16 - st.li.toNat) LlInv ?_ ?_
  · intro Jli hLoopLi
    sym =>
      fstep
      ftactic =>
        exact hLoopLi ⟨0#64, ll, Nat.zero_le _, hll_len,
          fun _ hj => absurd hj (Nat.not_lt_zero _)⟩ m5 hm5
  · rintro Jli st mLi hmLi hLoopLi
    rw [Blocks.get_here]; dsimp only
    sym =>
      fstep; fstep
      · ftactic =>
          have hli_lt : st.li.toNat < 16 := hc
          have hll_st := st.hll_len
          obtain ⟨hli1_eq, hm4, hdec, hle16⟩ := clear_ll_idx_facts hli_lt
          have hm4_lt : (st.li * 4#64).toNat / 4 < st.llL.length := by
            rw [hm4, hll_st]; exact hli_lt
          clear hc
          dsimp only [LlInv] at hmLi
          sym =>
            fsteps
            ftactic =>
              rename_i m_ll ll_raw heq_ll _ hm_ll
              let ll' := st.llL.set st.li.toNat 0xFFFFFFFF#32
              have hclr' : ∀ j < (st.li + 1#64).toNat, ll'[j]? = some 0xFFFFFFFF#32 := by
                intro j hj
                rw [hli1_eq] at hj
                dsimp only [ll']
                by_cases hje : j = st.li.toNat
                · subst hje; exact List.getElem?_set_self (hll_st ▸ hli_lt)
                · rw [List.getElem?_set_ne (Ne.symm hje)]
                  exact st.hclr j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hje)
              have hm_ll' : (array (t := i32) llPtr ll' ⋆ R_ll) m_ll := by
                dsimp only [ll']; rwa [← heq_ll]
              exact hLoopLi ⟨st.li + 1#64, ll', hle16, (List.length_set).trans hll_st, hclr'⟩
                m_ll hdec hm_ll'
      · ftactic =>
          have hli_16 : st.li.toNat = 16 := Nat.le_antisymm st.hli_le (Nat.not_lt.mp hc)
          clear hc hLoopLi Jli
          sym =>
            fsteps
            ftactic =>
              exact hQ st.llL mLi st.hll_len (fun j hj => st.hclr j (hli_16 ▸ hj)) hmLi

private noncomputable def arenaExitExpr
    (hp dst fred irred redd status : BitVec 64) : Expr Val Cont [i64] :=
  Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 48, ())⟩ fun p_8 =>
  Expr.store (t := i64) (Arg.var dst) (Arg.var p_8.fst)
  (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 472, ())⟩ fun p_9 =>
   Expr.store (t := i64) (Arg.imm 0) (Arg.var p_9.fst)
   (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 480, ())⟩ fun p_10 =>
    Expr.store (t := i64) (Arg.var fred) (Arg.var p_10.fst)
    (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 488, ())⟩ fun p_11 =>
     Expr.store (t := i64) (Arg.var irred) (Arg.var p_11.fst)
     (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 496, ())⟩ fun p_12 =>
      Expr.store (t := i64) (Arg.var redd) (Arg.var p_12.fst)
      (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 936, ())⟩ fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       clearLlLoopExpr ld status)))))

private theorem compactArena_exit_phase {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactFrameOk F)
    {hp : BitVec 64} {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {ncv : Nat}
    {old_cv srcE dst fred irred redd status : BitVec 64} {inv : List (BitVec 32)}
    {vals : List (BitVec 8)} {lvl rsns_orig ws1 ll ar wvec wstk ws : List (BitVec 32)}
    {R : Mem 64 → Prop} {arE rsnsE wvecE wstkE wsE : List (BitVec 32)}
    {wlE wuE nbE oomE : BitVec 64} {mE : Mem 64}
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (har0 : ar.length = h.arena_cap.toNat) (_hlvl : lvl.length = h.max_vars.toNat)
    (hrsns0 : rsns_orig.length = h.max_vars.toNat)
    (hwv0 : wvec.length = 4 * h.max_vars.toNat) (hws0 : wstk.length = h.wcap.toNat)
    (hll_len : ll.length = 16) (hws0' : ws.length = 2 * h.max_vars.toNat)
    (hd_le : dst.toNat ≤ h.arena_len.toNat)
    (hwlE : wlE.toNat ≤ h.wcap.toNat) (harE : arE.length = h.arena_cap.toNat)
    (hrsnsE : rsnsE.length = h.max_vars.toNat)
    (hwvE : wvecE.length = 4 * h.max_vars.toNat) (hwsE : wstkE.length = h.wcap.toNat)
    (hwsE' : wsE.length = 2 * h.max_vars.toNat)
    (hst_ok : status = 0#64 ∨ status = 2#64 ∨ status = 3#64)
    (hst2 : status = 2#64 → F0.Unsat) (hst3 : status = 3#64 → oomE = 1#64)
    (hpreE : CompactArenaPrefix ncv inv F_cur arE dst.toNat)
    (hfrE : FirstReducibleOk dst.toNat fred arE)
    (hbinE : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlE.toNat wvecE wstkE)
    (hpre_r : CompactReasonPre old_cv.toNat h.arena_len.toNat ar vals lvl rsns_orig ws1)
    (hreas_exit : status = 0#64 →
      CompactArenaReasonsInv F_cur old_cv.toNat ncv srcE.toNat dst.toNat inv
        ar arE vals lvl rsns_orig rsnsE ws1 ∧
      ∀ r ∈ arenaClauseRefs ar h.arena_len.toNat, r < srcE.toNat)
    (hmE : (Eq ((arenaLoopHdr h wlE wuE nbE oomE).At hp) ⋆
      ArrSet (arenaLoopHdr h wlE wuE nbE oomE) compactArenaArrs
        (arenaArrVals arE vals lvl rsnsE ws1 wvecE wstkE ll wsE) ⋆
      F hp (arenaLoopHdr h wlE wuE nbE oomE) ⋆ R) mE)
    (hQ : ∀ (ast al' fred' ni' nr' wl' wu' nb' oom' : BitVec 64)
      (ar' rsns' wvec' wstk' ll' ws' : List (BitVec 32)) (m' : Mem 64),
      let h' := compactArenaUpdHdr h al' fred' ni' nr' wl' wu' nb' oom'
      CompactArenaPost F0 F_cur ncv inv h old_cv ast al' fred' wl' oom'
        ar ar' vals lvl rsns_orig rsns' ws1 wvec wvec' wstk wstk' ll' ws ws' →
      (Eq (h'.At hp) ⋆ array (t := i32) h.arena ar' ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns' ⋆
        array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec' ⋆
        array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.last_learned ll' ⋆
        array (t := i32) h.wsort ws' ⋆ F hp h' ⋆ R) m' →
      Q (ast, ()) m') :
    wp Γ Q X (arenaExitExpr hp dst fred irred redd status) mE := by
  let hLoop := arenaLoopHdr h wlE wuE nbE oomE
  let hExit := compactArenaUpdHdr h dst fred irred redd wlE wuE nbE oomE
  let ExitBox := ArrSet hLoop compactArenaArrs
    (arenaArrVals arE vals lvl rsnsE ws1 wvecE wstkE ll wsE) ⋆ F hp hLoop ⋆ R
  have hmE_box : (Eq (hLoop.At hp) ⋆ ExitBox) mE := sep4_box_tail hmE
  generalize hexit_eq : ExitBox = R_exit at hmE_box
  clear hmE
  unfold arenaExitExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m5 hm5
      subst hexit_eq
      rw [arenaLoopHdr_upd_eq] at hm5
      dsimp only [ExitBox] at hm5
      rw [arenaArrSet_loopHdr] at hm5
      have hm5_flat : (Eq (hExit.At hp) ⋆
          (array (t := i32) h.arena arE ⋆ (array (t := i8) h.values vals ⋆
          (array (t := i32) h.level lvl ⋆ (array (t := i32) h.reason rsnsE ⋆
          (array (t := i32) h.work_stk1 ws1 ⋆ (array (t := i32) h.watch_vec wvecE ⋆
          (array (t := i32) h.watch_stk wstkE ⋆ (array (t := i32) h.last_learned ll ⋆
          (array (t := i32) h.wsort wsE ⋆ (F hp hLoop ⋆ R))))))))))) m5 :=
        sep12_from_box_right hm5
      have hm5' : (Eq (hExit.At hp) ⋆
          (array (t := i32) h.arena arE ⋆ (array (t := i8) h.values vals ⋆
          (array (t := i32) h.level lvl ⋆ (array (t := i32) h.reason rsnsE ⋆
          (array (t := i32) h.work_stk1 ws1 ⋆ (array (t := i32) h.watch_vec wvecE ⋆
          (array (t := i32) h.watch_stk wstkE ⋆ (array (t := i32) h.last_learned ll ⋆
          (array (t := i32) h.wsort wsE ⋆ (F hp hExit ⋆ R))))))))))) m5 :=
        arena_frame_upd hF (h := h) (h1 := hLoop) (h2 := hExit)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩ hm5_flat
      let LlBox := Eq (hExit.At hp) ⋆ array (t := i32) h.arena arE ⋆
        array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.reason rsnsE ⋆ array (t := i32) h.work_stk1 ws1 ⋆
        array (t := i32) h.watch_vec wvecE ⋆ array (t := i32) h.watch_stk wstkE ⋆
        array (t := i32) h.wsort wsE ⋆ F hp hExit ⋆ R
      have hm5_ll : (array (t := i32) h.last_learned ll ⋆ LlBox) m5 := sep12_pull8 hm5'
      refine clear_ll_loop_wp hll_len hm5_ll fun ll' m' hll'_len hclr' hm' => ?_
      have harF : CompactArenaOk ncv inv F_cur dst.toNat arE :=
        compactArenaPrefix_to_ok hpreE
      have hllF : LastLearnedWf dst.toNat arE ll' :=
        lastLearnedWf_of_cleared fun j hj => by
          rw [hclr' j (Nat.lt_trans hj (by decide)), Option.getD_some]
      have hreasF : status = 0#64 →
          CompactReasonPost F_cur old_cv.toNat ncv inv dst.toNat
            ar arE vals lvl rsns_orig rsnsE ws1 := fun h0 =>
        let ⟨hr_e, hdone⟩ := hreas_exit h0
        compactArenaReasonsInv_to_post hr_e hpre_r hdone
      have hpost : CompactArenaPost F0 F_cur ncv inv h old_cv status dst fred wlE oomE
          ar arE vals lvl rsns_orig rsnsE ws1 wvec wvecE wstk wstkE ll' ws wsE :=
        ⟨Nat.le_trans hd_le hal_le, hwlE, harE.trans har0.symm, hrsnsE.trans hrsns0.symm,
         hwvE.trans hwv0.symm, hwsE.trans hws0.symm, hll'_len,
         hwsE'.trans hws0'.symm, hst_ok, hst2, hst3, hbinE, harF, hllF, hfrE, hreasF⟩
      exact hQ status dst fred irred redd wlE wuE nbE oomE arE rsnsE wvecE wstkE ll' wsE m'
        hpost (sep12_unpull8 hm')

private noncomputable def arenaKeepInnerExpr
    (hp src dst fred irred redd nsrc64 nlits arP valsP lvlP rsnP ws1P : BitVec 64)
    (ld_4 ld_5 : BitVec 32)
    (J1 : Cont [i64, i64, i64, i64, i64, i64])
    (Jl : Cont [i64, i64, i64, i64, i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[.bool, i32, i32, i32, i32]]) (fun _Js_2 =>
   Blocks.cons (fun p_28 =>
   arenaKeepExpr Val Cont hp src dst fred irred redd nsrc64 arP
     rsnP ld_4 p_28.fst p_28.snd.fst p_28.snd.snd.fst p_28.snd.snd.snd.fst J1 Jl)
     Blocks.nil) fun Js_2 =>
   arenaInnerExpr Val Cont src dst nlits arP valsP lvlP rsnP
     ws1P ld_5 ld_4 Js_2.fst

private theorem compactArena_keep_inner_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactFrameOk F)
    (hpush : Γ.Has "kissat_push_watch" (Dense.pushWatchSpecWith compactArenaArrs F))
    {J1 : Cont [i64, i64, i64, i64, i64, i64]} {Jl : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {ncv : Nat} {hp : BitVec 64} {h : FullHdr}
    {old_cv nlits : BitVec 64} {inv : List (BitVec 32)} {ar_orig : List (BitVec 32)}
    {vals : List (BitVec 8)} {lvl rsns_orig rsnsL ws1 ll : List (BitVec 32)} {R : Mem 64 → Prop}
    {st : CompactArenaSt h.arena_len.toNat} {arL wvecL wstkL wsL : List (BitVec 32)}
    {wlL wuL nbL oomL : BitVec 64} {hdr old_sz : BitVec 32} {nsrc_nat : Nat} {mL : Mem 64}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound)
    (hcur : h.cur_vars = old_cv) (hcv_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hwl_le : wlL.toNat ≤ h.wcap.toNat)
    (har0_len : ar_orig.length = h.arena_cap.toNat)
    (harL_len : arL.length = h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat)
    (hlvl_len : lvl.length = h.max_vars.toNat)
    (hrsns_len : rsnsL.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hwv_len : wvecL.length = 4 * h.max_vars.toNat) (hws_len : wstkL.length = h.wcap.toNat)
    (hll_len : ll.length = 16) (hwsL_len : wsL.length = 2 * h.max_vars.toNat)
    (hnlits : nlits.toNat = 2 * old_cv.toNat)
    (hext_u : ExtUnsatSound F0 old_cv.toNat F_cur)
    (har_inv : ArenaClausesInv F_cur old_cv.toNat h.arena_len.toNat ar_orig)
    (hnd : ArenaVarsNodup h.arena_len.toNat ar_orig)
    (hncv_le : ncv ≤ old_cv.toNat)
    (hbij : CompactBijOk old_cv.toNat ncv vals ws1 inv)
    (hdom : ∀ l < 2 * old_cv.toNat,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8)
    (hfent : ∀ l < 2 * old_cv.toNat, (lvl[l / 2]?.getD 0#32).toNat = 0 →
      vals[l]?.getD 0#8 = 0xFF#8 → (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    (hsrc_lt : st.src.toNat < h.arena_len.toNat)
    (hsrc_ref : st.src.toNat ∈ arenaClauseRefs ar_orig h.arena_len.toNat)
    (har_s0_def : ar_orig[st.src.toNat]?.getD 0#32 = hdr)
    (hosz_eq : arenaClauseSize ar_orig st.src.toNat = old_sz.toNat)
    (hsz3 : 3 ≤ old_sz.toNat)
    (hfit_src : st.src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hnsrc_def : nsrc_nat = arenaNextOff ar_orig h.arena_len.toNat st.src.toNat)
    (hnsrc_bounds : st.src.toNat + 3 + old_sz.toNat ≤ nsrc_nat ∧
      nsrc_nat ≤ h.arena_len.toNat ∧
      (nsrc_nat = h.arena_len.toNat ∨ nsrc_nat + 3 ≤ h.arena_len.toNat))
    (hnsrc64 : (BitVec.ofNat 32 nsrc_nat).setWidth 64 = BitVec.ofNat 64 nsrc_nat)
    (hnsrc_to : (BitVec.ofNat 64 nsrc_nat).toNat = nsrc_nat)
    (hnsrc_mem : nsrc_nat = h.arena_len.toNat ∨
      nsrc_nat ∈ arenaClauseRefs ar_orig h.arena_len.toNat)
    (hsrc_le_nsrc : st.src.toNat ≤ nsrc_nat)
    (hng : (hdr &&& 0x00080000#32) = 0#32)
    (har_tail : ∀ j, st.src.toNat ≤ j → j < h.arena_len.toNat → arL[j]? = ar_orig[j]?)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL st.dst.toNat)
    (hfrL : FirstReducibleOk st.dst.toNat st.fred arL)
    (hbinL : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlL.toNat wvecL wstkL)
    (hpre_r : CompactReasonPre old_cv.toNat h.arena_len.toNat ar_orig vals lvl rsns_orig ws1)
    (hr_invL : CompactArenaReasonsInv F_cur old_cv.toNat ncv st.src.toNat st.dst.toNat inv
      ar_orig arL vals lvl rsns_orig rsnsL ws1)
    (hmL : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      ArrSet (arenaLoopHdr h wlL wuL nbL oomL) compactArenaArrs
        (arenaArrVals arL vals lvl rsnsL ws1 wvecL wstkL ll wsL) ⋆
      F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mL)
    (hJ1 : ∀ (xs : Tup Val [i64, i64, i64, i64, i64, i64]) (mE : Mem 64),
      ArenaJ1Post F F0 F_cur ncv inv hp h old_cv ar_orig vals lvl rsns_orig ws1 ll R xs mE →
      J1 xs mE)
    (hLoopL : ∀ (xs : Tup Val [i64, i64, i64, i64, i64]) (m' : Mem 64),
      h.arena_len.toNat - xs.1.toNat < h.arena_len.toNat - st.src.toNat →
      ArenaJlPost F F_cur ncv inv hp h old_cv ar_orig vals lvl rsns_orig ws1 ll R xs m' →
      Jl xs m') :
    wp Γ Q X (arenaKeepInnerExpr hp st.src st.dst st.fred st.irred st.redd
      ((BitVec.ofNat 32 nsrc_nat).setWidth 64) nlits h.arena h.values h.level h.reason h.work_stk1
      hdr old_sz J1 Jl) mL := by
  let hL := arenaLoopHdr h wlL wuL nbL oomL
  unfold arenaKeepInnerExpr
  have hgarb_f : arenaClauseGarb ar_orig st.src.toNat = false := by
    unfold arenaClauseGarb arenaHdr
    rw [har_s0_def, hng]; rfl
  let olits := arenaClauseLits ar_orig st.src.toNat
  have hol_len : olits.length = old_sz.toNat := by
    unfold olits arenaClauseLits
    rw [List.length_map, List.length_take, List.length_drop, har0_len, hosz_eq]
    exact arena_min_sub_eq hfit_src hal_le
  have hol_mem : ∀ j < old_sz.toNat,
      olits[j]? = (ar_orig[st.src.toNat + 3 + j]?).map BitVec.toNat := fun j hj => by
    have hj' : j < (arenaClauseLits ar_orig st.src.toNat).length := hol_len ▸ hj
    unfold olits arenaClauseLits at hj' ⊢
    rw [List.getElem?_eq_getElem hj', List.getElem_map,
      List.getElem_take, List.getElem_drop,
      List.getElem?_eq_getElem (har0_len.symm ▸ arena_lit_idx_lt hj hfit_src hal_le),
      Option.map_some]
  have hol_lt : ∀ l ∈ olits, l < 2 * old_cv.toNat :=
    har_inv.lits_lt st.src.toNat hsrc_ref hgarb_f
  have hol_nd : (olits.map (· / 2)).Nodup := hnd st.src.toNat hsrc_ref hgarb_f
  refine wp_join_group (ts := [.bool, i32, i32, i32, i32])
    (fun xs mI =>
      xs.2.1.toNat ≤ old_sz.toNat ∧
      ∃ arI : List (BitVec 32), arI.length = h.arena_cap.toNat ∧
        (∀ k, (k < st.dst.toNat ∨ st.dst.toNat + 3 + xs.2.1.toNat ≤ k) →
          k < h.arena_len.toNat → arI[k]? = arL[k]?) ∧
        (xs.1 = false →
          let kept := ((arI.drop (st.dst.toNat + 3)).take xs.2.1.toNat).map BitVec.toNat
          (∀ j < xs.2.1.toNat, (arI[st.dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
          (kept.map (· / 2)).Nodup ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause (kept.map (compactUnmapLit inv)))) ∧
        ArenaInnerReasonPost old_cv.toNat st.src.toNat inv ar_orig vals lvl rsns_orig
          xs.1 xs.2.1.toNat
          ((((arI.drop (st.dst.toNat + 3)).take xs.2.1.toNat).map BitVec.toNat).map
            (compactUnmapLit inv))
          xs.2.2.1 xs.2.2.2.1 ∧
        (Eq (hL.At hp) ⋆ array (t := i32) h.arena arI ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsnsL ⋆
          array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
          array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.last_learned ll ⋆
          array (t := i32) h.wsort wsL ⋆ F hp hL ⋆ R) mI) ?_ ?_
  · rintro _ ⟨sat, new_sz, forced_v, other_old, _i, ⟨⟩⟩ mI
      ⟨hns_le, arI, harI, hpresI, hsatI, hreas, hmI⟩
    dsimp only at hns_le hsatI hreas
    exact kissat_compact_arena_keep hF hpush (wuL := wuL) (nbL := nbL) (oomL := oomL)
      hmax_lt hcap_lt hwc_lt hcur hcv_le
      hal_le hwl_le har0_len hvals_len hlvl_len hrsns_len hws1_len hwv_len hws_len
      hll_len hwsL_len hext_u hncv_le st.hd_le hsrc_lt hsrc_ref hsz3 hfit_src
      hnsrc_bounds hnsrc_def hnsrc_to hnsrc64 hnsrc_mem hng
      (fun j hj1 hj2 => har_tail j (Nat.le_trans hsrc_le_nsrc hj1) hj2)
      hpreL hfrL hbinL hpre_r hr_invL
      hns_le harI hpresI hsatI hreas
      (by rw [arenaArrSet_loopHdr]; exact sep12_to_arrset hmI) hJ1 hLoopL
  · intro Ji hJi
    rw [arenaArrSet_loopHdr] at hmL
    exact kissat_compact_arena_inner (wlL := wlL) (wuL := wuL) (nbL := nbL)
      (oomL := oomL) hmax_lt hcap_lt hcv_le hal_le harL_len har0_len
      hvals_len hlvl_len hrsns_len hws1_len hnlits hbij hdom hfent st.hd_le hfit_src
      rfl har_s0_def.symm hol_len hol_mem hol_lt hol_nd
      (har_inv.entails st.src.toNat hsrc_ref hgarb_f)
      (fun j hj1 hj2 =>
        har_tail j (Nat.le_trans (Nat.le_add_right _ _) hj1) (Nat.lt_of_lt_of_le hj2 hfit_src))
      hpreL hpre_r hr_invL
      (sep12_from_arrset_left hmL) hJi

private noncomputable def arenaPostNextExpr
    (hp src dst fred irred redd alen nlits arP valsP lvlP rsnP ws1P : BitVec 64)
    (ld_4 ld_5 nsrc32 : BitVec 32)
    (J1 : Cont [i64, i64, i64, i64, i64, i64])
    (Jl : Cont [i64, i64, i64, i64, i64]) : Expr Val Cont [i64] :=
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var nsrc32, ())⟩ fun p_18 =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var ld_4, Arg.imm 524288, ())⟩ fun p_19 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
    (Arg.var p_19.fst, Arg.imm 0, ())⟩ fun p_20 =>
  Expr.jnz (Arg.var p_20.fst)
  (Expr.jump Jl (Arg.var p_18.fst, Arg.var dst, Arg.var fred, Arg.var irred,
    Arg.var redd, ()))
  (Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
    (Arg.var ld_5, Arg.imm 3, ())⟩ fun p_21 =>
   Expr.jnz (Arg.var p_21.fst)
   (Expr.jump Jl (Arg.var p_18.fst, Arg.var dst, Arg.var fred, Arg.var irred,
     Arg.var redd, ()))
   (Expr.let_ ⟨OpCode.add i64, (Arg.var src, Arg.imm 3, ())⟩ fun p_22 =>
    Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_5, ())⟩ fun p_23 =>
    Expr.let_ ⟨OpCode.add i64, (Arg.var p_22.fst, Arg.var p_23.fst, ())⟩ fun p_24 =>
    Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
      (Arg.var p_24.fst, Arg.var alen, ())⟩ fun p_25 =>
    Expr.jnz (Arg.var p_25.fst)
    (Expr.jump Jl (Arg.var p_18.fst, Arg.var dst, Arg.var fred, Arg.var irred,
      Arg.var redd, ()))
    (arenaKeepInnerExpr hp src dst fred irred redd p_18.fst nlits arP valsP lvlP rsnP ws1P
      ld_4 ld_5 J1 Jl)))

private theorem compactArena_post_next {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactFrameOk F)
    (hpush : Γ.Has "kissat_push_watch" (Dense.pushWatchSpecWith compactArenaArrs F))
    {J1 : Cont [i64, i64, i64, i64, i64, i64]} {Jl : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {ncv : Nat} {hp : BitVec 64} {h : FullHdr}
    {old_cv nlits : BitVec 64} {inv : List (BitVec 32)} {ar_orig : List (BitVec 32)}
    {vals : List (BitVec 8)} {lvl rsns_orig rsnsL ws1 ll : List (BitVec 32)} {R : Mem 64 → Prop}
    {st : CompactArenaSt h.arena_len.toNat} {arL wvecL wstkL wsL : List (BitVec 32)}
    {wlL wuL nbL oomL : BitVec 64} {hdr old_sz : BitVec 32} {nsrc_nat : Nat} {mL : Mem 64}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound)
    (hcur : h.cur_vars = old_cv) (hcv_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hwl_le : wlL.toNat ≤ h.wcap.toNat)
    (har0_len : ar_orig.length = h.arena_cap.toNat)
    (harL_len : arL.length = h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat)
    (hlvl_len : lvl.length = h.max_vars.toNat)
    (hrsns_len : rsnsL.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hwv_len : wvecL.length = 4 * h.max_vars.toNat) (hws_len : wstkL.length = h.wcap.toNat)
    (hll_len : ll.length = 16) (hwsL_len : wsL.length = 2 * h.max_vars.toNat)
    (hnlits : nlits.toNat = 2 * old_cv.toNat)
    (hext_u : ExtUnsatSound F0 old_cv.toNat F_cur)
    (har_inv : ArenaClausesInv F_cur old_cv.toNat h.arena_len.toNat ar_orig)
    (hnd : ArenaVarsNodup h.arena_len.toNat ar_orig)
    (hncv_le : ncv ≤ old_cv.toNat)
    (hbij : CompactBijOk old_cv.toNat ncv vals ws1 inv)
    (hdom : ∀ l < 2 * old_cv.toNat,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8)
    (hfent : ∀ l < 2 * old_cv.toNat, (lvl[l / 2]?.getD 0#32).toNat = 0 →
      vals[l]?.getD 0#8 = 0xFF#8 → (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    (hsrc_lt : st.src.toNat < h.arena_len.toNat)
    (hsrc_ref : st.src.toNat ∈ arenaClauseRefs ar_orig h.arena_len.toNat)
    (har_s0_def : ar_orig[st.src.toNat]?.getD 0#32 = hdr)
    (hosz_eq : arenaClauseSize ar_orig st.src.toNat = old_sz.toNat)
    (hsz3 : 3 ≤ old_sz.toNat)
    (hfit_src : st.src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hnsrc_def : nsrc_nat = arenaNextOff ar_orig h.arena_len.toNat st.src.toNat)
    (hnsrc_bounds : st.src.toNat + 3 + old_sz.toNat ≤ nsrc_nat ∧
      nsrc_nat ≤ h.arena_len.toNat ∧
      (nsrc_nat = h.arena_len.toNat ∨ nsrc_nat + 3 ≤ h.arena_len.toNat))
    (hnsrc64 : (BitVec.ofNat 32 nsrc_nat).setWidth 64 = BitVec.ofNat 64 nsrc_nat)
    (hnsrc_to : (BitVec.ofNat 64 nsrc_nat).toNat = nsrc_nat)
    (hnsrc_mem : nsrc_nat = h.arena_len.toNat ∨
      nsrc_nat ∈ arenaClauseRefs ar_orig h.arena_len.toNat)
    (har_tail : ∀ j, st.src.toNat ≤ j → j < h.arena_len.toNat → arL[j]? = ar_orig[j]?)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL st.dst.toNat)
    (hfrL : FirstReducibleOk st.dst.toNat st.fred arL)
    (hbinL : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlL.toNat wvecL wstkL)
    (hpre_r : CompactReasonPre old_cv.toNat h.arena_len.toNat ar_orig vals lvl rsns_orig ws1)
    (hr_invL : CompactArenaReasonsInv F_cur old_cv.toNat ncv st.src.toNat st.dst.toNat inv
      ar_orig arL vals lvl rsns_orig rsnsL ws1)
    (hmL : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      ArrSet (arenaLoopHdr h wlL wuL nbL oomL) compactArenaArrs
        (arenaArrVals arL vals lvl rsnsL ws1 wvecL wstkL ll wsL) ⋆
      F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mL)
    (hJ1 : ∀ (xs : Tup Val [i64, i64, i64, i64, i64, i64]) (mE : Mem 64),
      ArenaJ1Post F F0 F_cur ncv inv hp h old_cv ar_orig vals lvl rsns_orig ws1 ll R xs mE →
      J1 xs mE)
    (hLoopL : ∀ (xs : Tup Val [i64, i64, i64, i64, i64]) (m' : Mem 64),
      h.arena_len.toNat - xs.1.toNat < h.arena_len.toNat - st.src.toNat →
      ArenaJlPost F F_cur ncv inv hp h old_cv ar_orig vals lvl rsns_orig ws1 ll R xs m' →
      Jl xs m') :
    wp Γ Q X (arenaPostNextExpr hp st.src st.dst st.fred st.irred st.redd h.arena_len
      nlits h.arena h.values h.level h.reason h.work_stk1 hdr old_sz (BitVec.ofNat 32 nsrc_nat)
      J1 Jl) mL := by
  let hL := arenaLoopHdr h wlL wuL nbL oomL
  have hsrc_le_nsrc : st.src.toNat ≤ nsrc_nat := arena_le_of_bounds hnsrc_bounds.1
  let PostMem := Eq (hL.At hp) ⋆
    ArrSet hL compactArenaArrs (arenaArrVals arL vals lvl rsnsL ws1 wvecL wstkL ll wsL) ⋆
    F hp hL ⋆ R
  have hmL_box : PostMem mL := hmL
  generalize hpm_eq : PostMem = M_post at hmL_box
  clear hmL
  unfold arenaPostNextExpr
  sym =>
    fstep; fstep; fstep; fstep
    · ftactic =>
        subst hpm_eq
        have hgarb_t : (hdr &&& 524288#32) ≠ 0#32 := hc
        have hno_src : ∀ v < old_cv.toNat, ∀ s < 2,
            vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
            (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat ≠ st.src.toNat :=
          fun v hv s hs hv1 hl hrs => by
          by_cases hff : rsns_orig[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
          · rw [hff] at hrs
            exact arena_ne_sent_of_lt (by decide) hsrc_lt hal_le hcap_lt hrs
          · have hbit : (rsns_orig[v]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) = 0#32 :=
              bv32_bit31_zero_of_lt (hrs.symm ▸ arena_lt31_of_lt hsrc_lt hal_le hcap_lt)
            have hgarb_f := (hpre_r v hv s hs hv1 hl hff hbit).2.2.2.1
            rw [hrs] at hgarb_f
            unfold arenaClauseGarb arenaHdr at hgarb_f
            rw [har_s0_def] at hgarb_f
            exact hgarb_t (bne_eq_false_iff_eq.mp hgarb_f)
        have hr_next := compactArenaReasonsInv_step_skip hr_invL hpre_r hsrc_ref hnsrc_def
          hno_src
        sym =>
          fstep
          ftactic =>
            refine hLoopL _ mL ?_ ?_
            · dsimp only; rw [hnsrc64, hnsrc_to]
              exact arena_dec_of_bounds ⟨hnsrc_bounds.1, hnsrc_bounds.2.1⟩
            · unfold ArenaJlPost; dsimp only; rw [hnsrc64, hnsrc_to]
              exact ⟨Nat.le_trans st.hd_le hsrc_le_nsrc, hnsrc_bounds.2.1, hnsrc_mem,
                arL, rsnsL, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL, hwl_le, harL_len, hrsns_len,
                hwv_len, hws_len, hwsL_len,
                fun j hj1 hj2 => har_tail j (Nat.le_trans hsrc_le_nsrc hj1) hj2,
                hpreL, hfrL, hbinL, hr_next, hmL_box⟩
    · ftactic =>
        have hng : (hdr &&& 0x00080000#32) = 0#32 := by
          first | assumption | exact Classical.byContradiction (by assumption)
        clear hc
        subst hpm_eq
        refine compactArena_size_fit_check_wp hsz3 hfit_src (Nat.lt_of_le_of_lt hal_le hcap_lt)
          hmL_box ?_
        exact compactArena_keep_inner_wp hF hpush hmax_lt hcap_lt hwc_lt hcur hcv_le
          hal_le hwl_le har0_len harL_len hvals_len hlvl_len hrsns_len hws1_len hwv_len
          hws_len hll_len hwsL_len hnlits hext_u har_inv hnd hncv_le hbij hdom hfent
          hsrc_lt hsrc_ref har_s0_def hosz_eq hsz3 hfit_src hnsrc_def hnsrc_bounds
          hnsrc64 hnsrc_to hnsrc_mem hsrc_le_nsrc hng har_tail hpreL hfrL hbinL hpre_r
          hr_invL hmL_box hJ1 hLoopL

private noncomputable def arenaOuterStepExpr
    (hp src dst fred irred redd alen nlits arP valsP lvlP rsnP ws1P : BitVec 64)
    (J1 : Cont [i64, i64, i64, i64, i64, i64])
    (Jl : Cont [i64, i64, i64, i64, i64]) : Expr Val Cont [i64] :=
  Expr.let_ ⟨OpCode.add i64, (Arg.var src, Arg.imm 3, ())⟩ fun p_9 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
    (Arg.var p_9.fst, Arg.var alen, ())⟩ fun p_10 =>
  Expr.jnz (Arg.var p_10.fst)
  (Expr.jump J1 (Arg.var src, Arg.var dst, Arg.var fred, Arg.var irred,
    Arg.var redd, Arg.imm 0, ()))
  (Expr.let_ ⟨OpCode.mul i64, (Arg.var src, Arg.imm 4, ())⟩ fun p_11 =>
   Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_11.fst, ())⟩ fun p_12 =>
   Expr.load i32 (Arg.var p_12.fst) fun ld_4 =>
   Expr.let_ ⟨OpCode.add i64, (Arg.var src, Arg.imm 2, ())⟩ fun p_13 =>
   Expr.let_ ⟨OpCode.mul i64, (Arg.var p_13.fst, Arg.imm 4, ())⟩ fun p_14 =>
   Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_14.fst, ())⟩ fun p_15 =>
   Expr.load i32 (Arg.var p_15.fst) fun ld_5 =>
   Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var src, ())⟩ fun p_16 =>
   Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
     (Arg.var hp, Arg.var p_16.fst, ()) fun p_17 =>
   arenaPostNextExpr hp src dst fred irred redd alen nlits
     arP valsP lvlP rsnP ws1P ld_4 ld_5 p_17.fst J1 Jl)

private noncomputable def arenaOuterIterExpr
    (hp src dst fred irred redd alen nlits arP valsP lvlP rsnP ws1P : BitVec 64)
    (J1 : Cont [i64, i64, i64, i64, i64, i64])
    (Jl : Cont [i64, i64, i64, i64, i64]) : Expr Val Cont [i64] :=
  Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
    (Arg.var src, Arg.var alen, ())⟩ fun p_cmp =>
  Expr.jnz (Arg.var p_cmp.fst)
    (arenaOuterStepExpr hp src dst fred irred redd alen nlits arP valsP lvlP rsnP ws1P J1 Jl)
    (Expr.jump J1 (Arg.var src, Arg.var dst, Arg.var fred, Arg.var irred, Arg.var redd,
      Arg.imm 0, ()))

private theorem compactArena_outer_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactFrameOk F)
    (hnext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hpush : Γ.Has "kissat_push_watch" (Dense.pushWatchSpecWith compactArenaArrs F))
    {J1 : Cont [i64, i64, i64, i64, i64, i64]} {Jl : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {ncv : Nat} {hp : BitVec 64} {h : FullHdr}
    {old_cv nlits : BitVec 64} {inv : List (BitVec 32)} {ar_orig : List (BitVec 32)}
    {vals : List (BitVec 8)} {lvl rsns_orig rsnsL ws1 ll : List (BitVec 32)} {R : Mem 64 → Prop}
    {st : CompactArenaSt h.arena_len.toNat} {arL wvecL wstkL wsL : List (BitVec 32)}
    {wlL wuL nbL oomL : BitVec 64} {mL : Mem 64}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound)
    (hcur : h.cur_vars = old_cv) (hcv_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hwl_le : wlL.toNat ≤ h.wcap.toNat)
    (har0_len : ar_orig.length = h.arena_cap.toNat)
    (harL_len : arL.length = h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat)
    (hlvl_len : lvl.length = h.max_vars.toNat)
    (hrsns_len : rsnsL.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hwv_len : wvecL.length = 4 * h.max_vars.toNat) (hws_len : wstkL.length = h.wcap.toNat)
    (hll_len : ll.length = 16) (hwsL_len : wsL.length = 2 * h.max_vars.toNat)
    (hnlits : nlits.toNat = 2 * old_cv.toNat)
    (hext_u : ExtUnsatSound F0 old_cv.toNat F_cur)
    (har_inv : ArenaClausesInv F_cur old_cv.toNat h.arena_len.toNat ar_orig)
    (hnd : ArenaVarsNodup h.arena_len.toNat ar_orig)
    (hncv_le : ncv ≤ old_cv.toNat)
    (hbij : CompactBijOk old_cv.toNat ncv vals ws1 inv)
    (hdom : ∀ l < 2 * old_cv.toNat,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8)
    (hfent : ∀ l < 2 * old_cv.toNat, (lvl[l / 2]?.getD 0#32).toNat = 0 →
      vals[l]?.getD 0#8 = 0xFF#8 → (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    (hsrc_lt : st.src.toNat < h.arena_len.toNat)
    (hsrc_ok : st.src.toNat = h.arena_len.toNat ∨
      st.src.toNat ∈ arenaClauseRefs ar_orig h.arena_len.toNat)
    (har_tail : ∀ j, st.src.toNat ≤ j → j < h.arena_len.toNat → arL[j]? = ar_orig[j]?)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL st.dst.toNat)
    (hfrL : FirstReducibleOk st.dst.toNat st.fred arL)
    (hbinL : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlL.toNat wvecL wstkL)
    (hpre_r : CompactReasonPre old_cv.toNat h.arena_len.toNat ar_orig vals lvl rsns_orig ws1)
    (hr_invL : CompactArenaReasonsInv F_cur old_cv.toNat ncv st.src.toNat st.dst.toNat inv
      ar_orig arL vals lvl rsns_orig rsnsL ws1)
    (hmL : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      ArrSet (arenaLoopHdr h wlL wuL nbL oomL) compactArenaArrs
        (arenaArrVals arL vals lvl rsnsL ws1 wvecL wstkL ll wsL) ⋆
      F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mL)
    (hJ1 : ∀ (xs : Tup Val [i64, i64, i64, i64, i64, i64]) (mE : Mem 64),
      ArenaJ1Post F F0 F_cur ncv inv hp h old_cv ar_orig vals lvl rsns_orig ws1 ll R xs mE →
      J1 xs mE)
    (hLoopL : ∀ (xs : Tup Val [i64, i64, i64, i64, i64]) (m' : Mem 64),
      h.arena_len.toNat - xs.1.toNat < h.arena_len.toNat - st.src.toNat →
      ArenaJlPost F F_cur ncv inv hp h old_cv ar_orig vals lvl rsns_orig ws1 ll R xs m' →
      Jl xs m') :
    wp Γ Q X (arenaOuterStepExpr hp st.src st.dst st.fred st.irred st.redd h.arena_len nlits
      h.arena h.values h.level h.reason h.work_stk1 J1 Jl) mL := by
  have hsrc_ref : st.src.toNat ∈ arenaClauseRefs ar_orig h.arena_len.toNat :=
    hsrc_ok.elim (fun heq => absurd heq (Nat.ne_of_lt hsrc_lt)) id
  have hwf := har_inv.refs_wf st.src.toNat hsrc_ref
  have hsrc3_le : st.src.toNat + 3 ≤ h.arena_len.toNat := hwf.1
  have hsrc2_lt : st.src.toNat + 2 < h.arena_len.toNat := hsrc3_le
  have hsrc_lt_cap : st.src.toNat < h.arena_cap.toNat := Nat.lt_of_lt_of_le hsrc_lt hal_le
  have hsrc2_lt_cap : st.src.toNat + 2 < h.arena_cap.toNat := Nat.lt_of_lt_of_le hsrc2_lt hal_le
  have hsrc_lt_ar : st.src.toNat < arL.length := harL_len.symm ▸ hsrc_lt_cap
  have hsrc2_lt_ar : st.src.toNat + 2 < arL.length := harL_len.symm ▸ hsrc2_lt_cap
  have hsrc_lt_ar0 : st.src.toNat < ar_orig.length := har0_len.symm ▸ hsrc_lt_cap
  have hsrc2_lt_ar0 : st.src.toNat + 2 < ar_orig.length := har0_len.symm ▸ hsrc2_lt_cap
  have har_s0 : arL[st.src.toNat]? = ar_orig[st.src.toNat]? :=
    har_tail st.src.toNat (Nat.le_refl _) hsrc_lt
  have har_s2 : arL[st.src.toNat + 2]? = ar_orig[st.src.toNat + 2]? :=
    har_tail (st.src.toNat + 2) (Nat.le_add_right _ _) hsrc2_lt
  let hdr := ar_orig[st.src.toNat]'hsrc_lt_ar0
  let old_sz := ar_orig[st.src.toNat + 2]'hsrc2_lt_ar0
  have hhdr_arL : arL[st.src.toNat]'hsrc_lt_ar = hdr := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hsrc_lt_ar, har_s0, List.getElem?_eq_getElem]
  have hosz_arL : arL[st.src.toNat + 2]'hsrc2_lt_ar = old_sz := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hsrc2_lt_ar, har_s2, List.getElem?_eq_getElem]
  have hsrc32_eq : (st.src.setWidth 32).toNat = st.src.toNat :=
    arena_trunc32_toNat hsrc_lt hal_le hcap_lt
  have har_s0_def : ar_orig[st.src.toNat]?.getD 0#32 = hdr := by
    rw [List.getElem?_eq_getElem hsrc_lt_ar0, Option.getD_some]
  have hnxt_eq : arenaNextOff arL h.arena_len.toNat st.src.toNat =
      arenaNextOff ar_orig h.arena_len.toNat st.src.toNat :=
    Dense.arenaNextOff_congr_block har_s0 har_s2 fun k hk1 hk2 =>
      har_tail k (arena_le_of_bounds hk1) (Nat.lt_of_lt_of_le hk2 hwf.2.2.2.1)
  have hosz_eq : arenaClauseSize ar_orig st.src.toNat = old_sz.toNat := by
    unfold arenaClauseSize
    rw [List.getElem?_eq_getElem hsrc2_lt_ar0, Option.getD_some]
  let nsrc_nat := arenaNextOff ar_orig h.arena_len.toNat st.src.toNat
  have hnsrc_bounds : st.src.toNat + 3 + old_sz.toNat ≤ nsrc_nat ∧
      nsrc_nat ≤ h.arena_len.toNat ∧
      (nsrc_nat = h.arena_len.toNat ∨ nsrc_nat + 3 ≤ h.arena_len.toNat) :=
    ⟨hosz_eq ▸ hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2⟩
  obtain ⟨hnsrc64, hnsrc_to⟩ := arena_bv32_roundtrip hnsrc_bounds.2.1 hal_le hcap_lt
  have hnsrc_mem : nsrc_nat = h.arena_len.toNat ∨
      nsrc_nat ∈ arenaClauseRefs ar_orig h.arena_len.toNat := by
    rcases hwf.2.2.2.2 with heq | h3
    · exact Or.inl heq
    · exact Or.inr (arenaNextOff_mem_of_mem hsrc_ref h3)
  let hL := arenaLoopHdr h wlL wuL nbL oomL
  have harL_ok : ArenaOk hL arL := ⟨hal_le, harL_len, arena_cap_ok_bound hcap_lt⟩
  have hmL_save : True → (Eq (hL.At hp) ⋆ ArrSet hL compactArenaArrs
      (arenaArrVals arL vals lvl rsnsL ws1 wvecL wstkL ll wsL) ⋆ F hp hL ⋆ R) mL :=
    fun _ => hmL
  rw [arenaArrSet_loopHdr] at hmL
  let NonArBox := array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
    array (t := i32) h.reason rsnsL ⋆ array (t := i32) h.work_stk1 ws1 ⋆
    array (t := i32) h.watch_vec wvecL ⋆ array (t := i32) h.watch_stk wstkL ⋆
    array (t := i32) h.last_learned ll ⋆ array (t := i32) h.wsort wsL ⋆ F hp hL ⋆ R
  let ArBox := Eq (hL.At hp) ⋆ NonArBox
  have hmL_ar : (array (t := i32) h.arena arL ⋆ ArBox) mL := sep12_pull1_from_arrset hmL
  generalize har_box_eq : ArBox = R_ar at hmL_ar
  clear hmL
  unfold arenaOuterStepExpr
  refine compactArena_src3_check_wp hsrc3_le (Nat.lt_of_le_of_lt hal_le hcap_lt) hmL_ar ?_
  sym =>
    fsteps_nogrp
    ftactic =>
      clear hmL_ar har_box_eq R_ar
      have hmL_restored := hmL_save trivial
      clear hmL_save
      have hmL_flat := hmL_restored
      rw [arenaArrSet_loopHdr] at hmL_flat
      refine wp_call_of_spec _ _ (hnext _ _ _ X ?_)
      refine ⟨hL, arL, NonArBox, harL_ok, sep12_next_from_arrset hmL_flat, ?_⟩
      dsimp only [Arg.val, hL, arenaLoopHdr]
      rw [hsrc32_eq, hnxt_eq, hhdr_arL, hosz_arL]
      exact compactArena_post_next hF hpush hmax_lt hcap_lt hwc_lt hcur hcv_le hal_le hwl_le
        har0_len harL_len hvals_len hlvl_len hrsns_len hws1_len hwv_len hws_len hll_len
        hwsL_len hnlits hext_u har_inv hnd hncv_le hbij hdom hfent hsrc_lt hsrc_ref
        har_s0_def hosz_eq (hosz_eq ▸ hwf.2.1) (Nat.le_trans hnsrc_bounds.1 hnsrc_bounds.2.1)
        rfl hnsrc_bounds hnsrc64 hnsrc_to hnsrc_mem har_tail hpreL hfrL hbinL hpre_r hr_invL
        hmL_restored hJ1 hLoopL

/-! ## 2. Framed & Unframed Top-Level WP Theorems -/

private noncomputable def arenaOuterLoopExpr
    (hp alen nlits arP valsP lvlP rsnP ws1P : BitVec 64)
    (J1 : Cont [i64, i64, i64, i64, i64, i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64, i64, i64]]) (fun Jl =>
    Blocks.cons (fun p_9 =>
      arenaOuterIterExpr hp p_9.fst p_9.snd.fst p_9.snd.snd.fst p_9.snd.snd.snd.fst
        p_9.snd.snd.snd.snd.fst alen nlits arP valsP lvlP rsnP ws1P J1 Jl.fst)
      Blocks.nil) fun Jl =>
    Expr.jump Jl.fst (Arg.imm 0, Arg.imm 0, Arg.imm 4294967295, Arg.imm 0, Arg.imm 0, ())

private noncomputable def arenaBodyGroupExpr
    (hp alen nlits arP valsP lvlP rsnP ws1P : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64, i64, i64, i64]])
    (fun _Js =>
      Blocks.cons (fun p_9 =>
        arenaExitExpr hp p_9.snd.fst p_9.snd.snd.fst p_9.snd.snd.snd.fst
          p_9.snd.snd.snd.snd.fst p_9.snd.snd.snd.snd.snd.fst)
        Blocks.nil)
    (fun Js =>
      arenaOuterLoopExpr hp alen nlits arP valsP lvlP rsnP ws1P Js.fst)

/-- Framed canonical FrameCalc WP proof for `kissat_compact_arena` (`compactArenaSpecWith F`). -/
private theorem kissat_compact_arena_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (hF : CompactFrameOk F)
    (hnext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hpush : Γ.Has "kissat_push_watch" (Dense.pushWatchSpecWith compactArenaArrs F)) :
    ∀ a m Q X, compactArenaSpecWith F a m Q X →
      Func.wp Γ kissat_compact_arena_body a m Q X := by
  rintro ⟨hp, old_cv, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, ncv, inv, ar, vals, lvl, rsns, ws1, wvec, wstk, ll, ws, R, hpre, hm, hQ⟩
  have hmax_lt := hpre.max_vars_lt; have hcap_lt := hpre.arena_cap_lt
  have hwc_lt := hpre.wcap_lt; have hcur := hpre.cur_vars_eq; have hcv_le := hpre.cur_vars_le
  have hal_le := hpre.arena_len_le; have hwl_le := hpre.wlen_le; have har0 := hpre.ar_len
  have hvals := hpre.vals_len; have hlvl := hpre.lvl_len; have hrsns0 := hpre.rsns_len
  have hws1 := hpre.ws1_len; have hwv0 := hpre.wvec_len
  have hws0 := hpre.wstk_len; have hll := hpre.ll_len; have hws0' := hpre.ws_len
  have hext_u := hpre.ext_sound; have har_inv := hpre.arena_inv; have hnd := hpre.nodup
  have hncv_le := hpre.ncv_le; have hbij := hpre.bij; have hdom := hpre.vals_tri
  have hfent := hpre.false_entails; have hbin0 := hpre.bins_ok; have hpre_r := hpre.reasons_pre
  have hcv_le' : old_cv.toNat ≤ h.max_vars.toNat := hcur ▸ hcv_le
  have hnlits : (old_cv <<< (1 : BitVec 64)).toNat = 2 * old_cv.toNat :=
    arena_shl1_toNat (Nat.lt_of_le_of_lt hcv_le' hmax_lt)
  have hsrc0 : h.arena_len.toNat = 0 ∨ 0 ∈ arenaClauseRefs ar h.arena_len.toNat := by
    rcases har_inv.len_ok with hz | h3
    · exact Or.inl hz
    · right; unfold arenaClauseRefs
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 3) h3))
      have hf : arenaScanRefs ar h.arena_len.toNat 0 h.arena_len.toNat =
          arenaScanRefs ar h.arena_len.toNat 0 k.succ :=
        congrArg (arenaScanRefs ar h.arena_len.toNat 0) hk
      rw [hf]; unfold arenaScanRefs; simp [h3]
  have hm_save : True → _ := fun _ => hm
  let InitBox := array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
    array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
    array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec ⋆
    array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.last_learned ll ⋆
    array (t := i32) h.wsort ws ⋆ F hp h ⋆ R
  have hm_init : (Eq (h.At hp) ⋆ InitBox) m := sep12_box_tail hm
  generalize hinit_eq : InitBox = R_init at hm_init
  clear hm
  unfold Func.wp kissat_compact_arena_body
  change wp Γ Q X
    (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 112, ())⟩ fun p_1 =>
     Expr.load i64 (Arg.var p_1.fst) fun ld =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 64, ())⟩ fun p_2 =>
     Expr.load i64 (Arg.var p_2.fst) fun ld_1 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 80, ())⟩ fun p_3 =>
     Expr.load i64 (Arg.var p_3.fst) fun ld_2 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 88, ())⟩ fun p_4 =>
     Expr.load i64 (Arg.var p_4.fst) fun ld_3 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 848, ())⟩ fun p_5 =>
     Expr.load i64 (Arg.var p_5.fst) fun ld_4 =>
     Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p_6 =>
     Expr.let_ ⟨OpCode.shl i64, (Arg.var old_cv, Arg.var p_6.fst, ())⟩ fun p_7 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 48, ())⟩ fun p_8 =>
     Expr.load i64 (Arg.var p_8.fst) fun ld_5 =>
     arenaBodyGroupExpr hp ld_5 p_7.fst ld ld_1 ld_2 ld_3 ld_4) m
  sym =>
    fsteps_nogrp
    ftactic =>
      unfold arenaBodyGroupExpr
      refine wp_join_group (ts := [i64, i64, i64, i64, i64, i64])
        (ArenaJ1Post F F0 F_cur ncv inv hp h old_cv ar vals lvl rsns ws1 ll R) ?_ ?_
      · rintro _ ⟨srcE, dst, fred, irred, redd, status, ⟨⟩⟩ mE
          ⟨hd_le, hst_ok, hst2, arE, rsnsE, wvecE, wstkE, wsE, wlE, wuE, nbE, oomE,
           hwlE, harE, hrsnsE, hwvE, hwsE, hwsE', hst3, hpreE, hfrE, hbinE, hreasE, hmE⟩
        dsimp only at hd_le hst_ok hst2 hst3 hreasE
        exact compactArena_exit_phase hF hal_le har0 hlvl hrsns0 hwv0 hws0 hll hws0' hd_le
          hwlE harE hrsnsE hwvE hwsE hwsE' hst_ok hst2 hst3 hpreE hfrE hbinE hpre_r hreasE hmE hQ
      · intro J1 hJ1
        unfold arenaOuterLoopExpr
        let OuterInv : CompactArenaSt h.arena_len.toNat → Mem 64 → Prop := fun st mL =>
          ArenaJlPost F F_cur ncv inv hp h old_cv ar vals lvl rsns ws1 ll R
            (st.src, st.dst, st.fred, st.irred, st.redd, ()) mL
        refine wp_while_state
          (fun st : CompactArenaSt h.arena_len.toNat =>
            (st.src, st.dst, st.fred, st.irred, st.redd, ()))
          (fun st => h.arena_len.toNat - st.src.toNat) OuterInv ?_ ?_
        · intro Jl hLoopL
          sym =>
            fstep
            ftactic =>
              clear hm_init hinit_eq R_init
              have hm := hm_save trivial
              clear hm_save
              refine hLoopL ⟨0#64, 0#64, 0xFFFFFFFF#64, 0#64, 0#64,
                Nat.zero_le _, Nat.zero_le _⟩ m
                ⟨Nat.zero_le _, Nat.zero_le _, hsrc0.elim (fun hz => Or.inl hz.symm) Or.inr,
                 ar, rsns, wvec, wstk, ws, h.wlen, h.wusable, h.num_binary, h.oom,
                 hwl_le, har0, hrsns0, hwv0, hws0, hws0',
                 fun _ _ _ => rfl, compactArenaPrefix_empty _ _ _ _, Or.inl rfl, hbin0,
                 compactArenaReasonsInv_init _ _ _ _ _ _ _ _ _, ?_⟩
              rw [arenaArrSet_loopHdr, arenaLoopHdr_eq_init]
              exact sep12_to_arrset hm
        · rintro Jl st mL
            ⟨_, _, hsrc_ok, arL, rsnsL, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL,
             hwlL, harL, hrsnsL, hwvL, hwsL, hwsL', har_tail, hpreL, hfrL, hbinL, hr_invL, hmL⟩
            hLoopL
          rw [Blocks.get_here]; dsimp only
          unfold arenaOuterIterExpr
          sym =>
            fstep; fstep
            · ftactic =>
                have hsrc_lt : st.src.toNat < h.arena_len.toNat := hc
                clear hc
                have hLoopL' : ∀ (xs : Tup Val [i64, i64, i64, i64, i64]) (m' : Mem 64),
                    h.arena_len.toNat - xs.1.toNat < h.arena_len.toNat - st.src.toNat →
                    ArenaJlPost F F_cur ncv inv hp h old_cv ar vals lvl rsns ws1 ll R xs m' →
                    Jl xs m' :=
                  fun xs m' hdec ⟨hd', hs', rest⟩ =>
                    hLoopL ⟨xs.1, xs.2.1, xs.2.2.1, xs.2.2.2.1, xs.2.2.2.2.1, hs', hd'⟩ m'
                      hdec ⟨hd', hs', rest⟩
                exact compactArena_outer_step hF hnext hpush hmax_lt hcap_lt hwc_lt hcur hcv_le'
                  hal_le hwlL har0 harL hvals hlvl hrsnsL hws1 hwvL hwsL hll hwsL' hnlits hext_u
                  har_inv hnd hncv_le hbij hdom hfent hsrc_lt hsrc_ok har_tail hpreL hfrL hbinL
                  hpre_r hr_invL hmL hJ1 hLoopL'
            · ftactic =>
                have hsrc_eq : st.src.toNat = h.arena_len.toNat :=
                  Nat.le_antisymm st.hsrc_le (Nat.not_lt.mp hc)
                have h3ne2 : (0#64 : BitVec 64) ≠ 2#64 := by decide
                have h0ne3 : (0#64 : BitVec 64) ≠ 3#64 := by decide
                sym =>
                  fsteps
                  ftactic =>
                    unfold ArenaJ1Post; dsimp only
                    exact ⟨Nat.le_trans st.hd_le st.hsrc_le, Or.inl rfl,
                      fun h2 => absurd h2 h3ne2,
                      arL, rsnsL, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL,
                      hwlL, harL, hrsnsL, hwvL, hwsL, hwsL', fun h3 => absurd h3 h0ne3,
                      hpreL, hfrL, hbinL,
                      fun _ => ⟨hr_invL, fun r hr =>
                        hsrc_eq.symm ▸ Nat.lt_of_lt_of_le
                          (Nat.lt_add_of_pos_right (by decide))
                          (Dense.arenaScanRefs_mem_bounds hr).2⟩,
                      hmL⟩

/-- Small-footprint canonical FrameCalc WP proof for `kissat_compact_arena` (`compactArenaSpec`). -/
public theorem kissat_compact_arena_wp (Γ : Env)
    (hnext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hpush : Γ.Has "kissat_push_watch" Dense.pushWatchSpec) :
    ∀ a m Q X, compactArenaSpec a m Q X →
      Func.wp Γ kissat_compact_arena_body a m Q X := by
  rintro ⟨hp, old_cv, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, ncv, inv, ar, vals, lvl, rsns, ws1, wvec, wstk,
    ll, ws, R, hpre, hm, hQ⟩
  refine kissat_compact_arena_wp_framed Γ compactEmpFrame compactFrameOk_emp hnext
    (fun a' m' Q' X' hs' =>
      hpush a' m' Q' X' (Dense.pushWatchSpecWith_of_spec compactArenaArrs_nodup
        compactArenaArrs_push_sub a' m' Q' X' hs'))
    (hp, old_cv, ()) m Q X
    ⟨h, F0, F_cur, ncv, inv, ar, vals, lvl, rsns, ws1, wvec, wstk, ll, ws, R, hpre,
      sep11_add_emp10 hm, ?_⟩
  · intro ast al' fred' ni' nr' wl' wu' nb' oom' ar' rsns' wvec' wstk' ll' ws' m' _h' hpost hm'
    exact hQ ast al' fred' ni' nr' wl' wu' nb' oom' ar' rsns' wvec' wstk' ll' ws' m' hpost
      (sep12_drop_emp10 hm')

end LeanQbe.T.Examples.Kissat.Proofs.Compact
