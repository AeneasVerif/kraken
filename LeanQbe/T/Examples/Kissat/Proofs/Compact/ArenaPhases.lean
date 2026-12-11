/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_arena
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Callees
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.ArenaInv
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Compact.BinsInv
import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Logic.ControlComb
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# FrameCalc Phase Helpers for `kissat_compact_arena` (`Proofs.Compact.ArenaPhases`)

Exports `@[expose] public` AST sub-expressions (`arenaKeepBinExpr`, `arenaKeepExpr`,
`arenaInnerExpr`), loop-header helpers (`arenaLoopHdr`, `arenaArrVals`), and their framed WP
proofs parameterized over `F : BitVec 64 → FullHdr → Mem 64 → Prop` (`0` `FullMem`, `0` `Proof.*`,
`0` `public section`, `set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_shr1_toNat
open LeanQbe.T.FC.Ext hiding bv64_mul4_div4
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Loop-Header, `ArrVals`, `StateLens` & Frame Helpers -/

c0_arr_set_lens!

/-- Header state tracked inside the outer compaction loop (`wlen`, `wusable`, `num_binary`,
`oom`). -/
@[expose] public def arenaLoopHdr (h : FullHdr) (wl wu nb oom : BitVec 64) : FullHdr :=
  { h with wlen := wl, wusable := wu, num_binary := nb, oom := oom }

public theorem arenaLoopHdr_eq_init (h : FullHdr) :
    arenaLoopHdr h h.wlen h.wusable h.num_binary h.oom = h := rfl

private theorem arenaLoopHdr_set_oom (h : FullHdr) (wl wu nb oom oom' : BitVec 64) :
    (arenaLoopHdr h wl wu nb oom).set_oom oom' = arenaLoopHdr h wl wu nb oom' := rfl

/-- `ArrVals` bundle populated on the `9` fields in `compactArenaArrs`. -/
@[expose] public def arenaArrVals (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)) : ArrVals :=
  { ArrVals.empty with
    arena := ar, values := vals, level := lvl, reason := rsns,
    work_stk1 := ws1, watch_vec := wvec, watch_stk := wstk, last_learned := ll, wsort := ws }

@[simp] private theorem arenaArrVals_get_arena (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)) :
    (arenaArrVals ar vals lvl rsns ws1 wvec wstk ll ws).get .arena = ar := rfl

@[simp] private theorem arenaArrVals_get_values (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)) :
    (arenaArrVals ar vals lvl rsns ws1 wvec wstk ll ws).get .values = vals := rfl

@[simp] private theorem arenaArrVals_get_level (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)) :
    (arenaArrVals ar vals lvl rsns ws1 wvec wstk ll ws).get .level = lvl := rfl

@[simp] private theorem arenaArrVals_get_reason (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)) :
    (arenaArrVals ar vals lvl rsns ws1 wvec wstk ll ws).get .reason = rsns := rfl

@[simp] private theorem arenaArrVals_get_ws1 (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)) :
    (arenaArrVals ar vals lvl rsns ws1 wvec wstk ll ws).get .work_stk1 = ws1 := rfl

@[simp] private theorem arenaArrVals_set_arena (ar : List (BitVec 32))
    (ar' : List (Val ArrayFieldTag.arena.elemTy)) (vals : List (BitVec 8))
    (lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)) :
    (arenaArrVals ar vals lvl rsns ws1 wvec wstk ll ws).set .arena ar' =
      arenaArrVals ar' vals lvl rsns ws1 wvec wstk ll ws := rfl

@[simp] private theorem arenaArrVals_set_reason (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns : List (BitVec 32)) (rsns' : List (Val ArrayFieldTag.reason.elemTy))
    (ws1 wvec wstk ll ws : List (BitVec 32)) :
    (arenaArrVals ar vals lvl rsns ws1 wvec wstk ll ws).set .reason rsns' =
      arenaArrVals ar vals lvl rsns' ws1 wvec wstk ll ws := rfl

public theorem arenaArrSet_loopHdr {h : FullHdr} {wl wu nb oom : BitVec 64}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)} :
    ArrSet (arenaLoopHdr h wl wu nb oom) compactArenaArrs
      (arenaArrVals ar vals lvl rsns ws1 wvec wstk ll ws) =
    (array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.last_learned ll ⋆
      array (t := i32) h.wsort ws) := by
  simp only [compactArenaArrs, arenaArrVals, arenaLoopHdr, ArrSet.cons, ArrSet.nil,
    arrset_simp, sep_emp, sep_assoc]

@[reducible] private def arenaLens (h : FullHdr) :=
  (arrSetLens h compactArenaArrs compactArenaArrs_nodup).toStateLens

private theorem arenaArrSet_eq_ws {h : FullHdr} {wl wu nb oom : BitVec 64} {vs : ArrVals} :
    ArrSet (arenaLoopHdr h wl wu nb oom) compactArenaArrs vs = Ws.At (arenaLens h) vs :=
  (show ArrSet (arenaLoopHdr h wl wu nb oom) compactArenaArrs vs = ArrSet h compactArenaArrs vs by
    simp only [compactArenaArrs, arenaLoopHdr, ArrSet.cons, ArrSet.nil, arrset_simp]).trans
    (arrSet_eq_wsAt h compactArenaArrs compactArenaArrs_nodup vs)

private theorem ws_eq_arenaArrSet {h : FullHdr} (wl wu nb oom : BitVec 64) {vs : ArrVals} :
    Ws.At (arenaLens h) vs = ArrSet (arenaLoopHdr h wl wu nb oom) compactArenaArrs vs :=
  arenaArrSet_eq_ws.symm

local macro "focus_arr " t:term " at " h:ident : tactic =>
  `(tactic| (focus_slice $t at $h:ident;
             simp only [arenaArrVals_get_arena, arenaArrVals_get_values,
               arenaArrVals_get_level, arenaArrVals_get_reason, arenaArrVals_get_ws1] at $h:ident))

local macro "unfocus_arr " "at " h:ident : tactic =>
  `(tactic| (unfocus_slice at $h:ident;
             (try dsimp only [id, SetLens.set, arrSetLens] at $h:ident);
             try simp only [arenaArrVals_set_arena, arenaArrVals_set_reason] at $h:ident))

public theorem arena_frame_upd {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactFrameOk F) {hp : BitVec 64} {h h1 h2 : FullHdr} (hrel : CompactFrameRel h1 h2)
    {ar lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)} {vals : List (BitVec 8)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h2.toBytes.At hp) ⋆ (array (t := i32) h.arena ar ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i32) h.level lvl ⋆ (array (t := i32) h.reason rsns ⋆
      (array (t := i32) h.work_stk1 ws1 ⋆ (array (t := i32) h.watch_vec wvec ⋆
      (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.last_learned ll ⋆
      (array (t := i32) h.wsort ws ⋆ (F hp h1 ⋆ R))))))))))) m) :
    (Eq (h2.At hp) ⋆ (array (t := i32) h.arena ar ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i32) h.level lvl ⋆ (array (t := i32) h.reason rsns ⋆
      (array (t := i32) h.work_stk1 ws1 ⋆ (array (t := i32) h.watch_vec wvec ⋆
      (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.last_learned ll ⋆
      (array (t := i32) h.wsort ws ⋆ (F hp h2 ⋆ R))))))))))) m :=
  sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ =>
    sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ =>
      sep_mono_r (fun _ => sep_mono_r (fun _ =>
        sep_mono (fun y hy => hF hp h1 h2 y hrel hy))))))))))) hm

private theorem ws_repack {P Q : Mem 64 → Prop} {m : Mem 64} (hm : P m)
    (heq : P = Q := by
      (try dsimp only [FullHdr.At, id]);
      (try dsimp only);
      ac_rfl) : Q m :=
  heq ▸ hm

private theorem arena_frame_upd_arr {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactFrameOk F) {hp : BitVec 64} {h1 h2 : FullHdr} (hrel : CompactFrameRel h1 h2)
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : ∀ a ∈ compactArenaArrs, ArrayFieldTag.ptr h1 a = ArrayFieldTag.ptr h2 a)
    (hm : (Eq (h2.toBytes.At hp) ⋆ (ArrSet h1 compactArenaArrs vs ⋆ (F hp h1 ⋆ R))) m) :
    (Eq (h2.At hp) ⋆ ArrSet h2 compactArenaArrs vs ⋆ F hp h2 ⋆ R) m := by
  have harr : ArrSet h1 compactArenaArrs vs = ArrSet h2 compactArenaArrs vs := by
    have h0 := hcfg .arena (by decide); have h1' := hcfg .values (by decide)
    have h2' := hcfg .level (by decide); have h3 := hcfg .reason (by decide)
    have h4 := hcfg .work_stk1 (by decide); have h5 := hcfg .watch_vec (by decide)
    have h6 := hcfg .watch_stk (by decide); have h7 := hcfg .last_learned (by decide)
    have h8 := hcfg .wsort (by decide)
    dsimp only [ArrayFieldTag.ptr] at h0 h1' h2' h3 h4 h5 h6 h7 h8
    simp only [compactArenaArrs, ArrSet.cons, ArrSet.nil, arrset_simp,
      h0, h1', h2', h3, h4, h5, h6, h7, h8]
  rw [harr] at hm
  have hm' : (Eq (h2.At hp) ⋆ (ArrSet h2 compactArenaArrs vs ⋆ (F hp h2 ⋆ R))) m :=
    sep_mono_r (fun _ => sep_mono_r (fun _ =>
      sep_mono (fun y hy => hF hp h1 h2 y hrel hy))) hm
  exact sep_cast hm' (by ac_rfl)

private theorem rsns_ne_ff_msb0 {r : BitVec 32} {src : Nat} (hrs : r.toNat = src)
    (hsrc31 : src < 2 ^ 31) : r ≠ 0xFFFFFFFF#32 ∧ (r &&& 0x80000000#32) = 0#32 := by
  subst hrs; constructor <;> c0_bv_bit_grind

/-! ## 2. Extracted Sub-Expressions of `Src.Compact.kissat_compact_arena_body` -/

c0_subexpr! computable arenaKeepSub from kissat_compact_arena_body at
  [to_group, entry, to_group, body 0, to_jnz, jnzT, to_jnz 4, jnzF, to_group, body 0]

c0_subexpr! computable arenaInnerSub from kissat_compact_arena_body at
  [to_group, entry, to_group, body 0, to_jnz, jnzT, to_jnz 4, jnzF, to_group, entry]

private c0_subexpr! arenaKeepBinSub from arenaKeepSub at [jnzF, to_jnz 3, jnzT]

private c0_subexpr! arenaInnerKeptSub from arenaInnerSub at
  [group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, body 0, group, body 0, to_jnz, jnzF]

@[expose, reducible] public def arenaKeepExpr (_ : Ty → Type) (_ : List Ty → Type)
    (h src dst fred irred redd nsrc arP rsnsP : Val i64) (hdr : Val i32)
    (sat : Val .bool) (new_sz forced_v other_old : Val i32)
    (J1 : Cont [i64, i64, i64, i64, i64, i64])
    (Jl : Cont [i64, i64, i64, i64, i64]) : Expr Val Cont [i64] :=
  arenaKeepSub h arP rsnsP (J1, ()) (Jl, ()) src dst fred irred redd hdr nsrc
    sat new_sz forced_v other_old

@[expose, reducible] public def arenaInnerExpr (_ : Ty → Type) (_ : List Ty → Type)
    (src dst nlits arP valsP lvlP rsnsP mapP : Val i64) (old_sz hdr : Val i32)
    (Ji : Cont [.bool, i32, i32, i32, i32]) : Expr Val Cont [i64] :=
  arenaInnerSub arP valsP lvlP rsnsP mapP nlits src dst hdr old_sz (Ji, ())

/-! ## 3. Shared Loop-Exit & Binary Watch Promotion (`arenaKeepBinExpr`) -/

/-- Shared exit-join postcondition `J1` across `kissat_compact_arena` and phase helpers. -/
@[expose] public def ArenaJ1Post (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (ncv : Nat) (inv : List (BitVec 32))
    (hp : BitVec 64) (h : FullHdr) (old_cv : BitVec 64)
    (ar_orig : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns_orig ws1 ll : List (BitVec 32)) (R : Mem 64 → Prop)
    (xs : Tup Val [i64, i64, i64, i64, i64, i64]) (mE : Mem 64) : Prop :=
  xs.2.1.toNat ≤ h.arena_len.toNat ∧
  (xs.2.2.2.2.2.1 = 0#64 ∨ xs.2.2.2.2.2.1 = 2#64 ∨ xs.2.2.2.2.2.1 = 3#64) ∧
  (xs.2.2.2.2.2.1 = 2#64 → F0.Unsat) ∧
  ∃ (arE rsnsE wvecE wstkE wsE : List (BitVec 32)) (wlE wuE nbE oomE : BitVec 64),
    wlE.toNat ≤ h.wcap.toNat ∧ arE.length = h.arena_cap.toNat ∧
    rsnsE.length = h.max_vars.toNat ∧ wvecE.length = 4 * h.max_vars.toNat ∧
    wstkE.length = h.wcap.toNat ∧ wsE.length = 2 * h.max_vars.toNat ∧
    (xs.2.2.2.2.2.1 = 3#64 → oomE = 1#64) ∧
    CompactArenaPrefix ncv inv F_cur arE xs.2.1.toNat ∧
    FirstReducibleOk xs.2.1.toNat xs.2.2.1 arE ∧
    CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlE.toNat wvecE wstkE ∧
    (xs.2.2.2.2.2.1 = 0#64 →
      CompactArenaReasonsInv F_cur old_cv.toNat ncv xs.1.toNat xs.2.1.toNat inv
        ar_orig arE vals lvl rsns_orig rsnsE ws1 ∧
      ∀ r ∈ arenaClauseRefs ar_orig h.arena_len.toNat, r < xs.1.toNat) ∧
    (Eq ((arenaLoopHdr h wlE wuE nbE oomE).At hp) ⋆
      ArrSet (arenaLoopHdr h wlE wuE nbE oomE) compactArenaArrs
        (arenaArrVals arE vals lvl rsnsE ws1 wvecE wstkE ll wsE) ⋆
      F hp (arenaLoopHdr h wlE wuE nbE oomE) ⋆ R) mE

/-- Shared outer-loop continuation invariant `Jl` across `kissat_compact_arena` helpers. -/
@[expose] public def ArenaJlPost (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (F_cur : List (List Nat)) (ncv : Nat) (inv : List (BitVec 32))
    (hp : BitVec 64) (h : FullHdr) (old_cv : BitVec 64)
    (ar_orig : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns_orig ws1 ll : List (BitVec 32)) (R : Mem 64 → Prop)
    (xs : Tup Val [i64, i64, i64, i64, i64]) (m' : Mem 64) : Prop :=
  xs.2.1.toNat ≤ xs.1.toNat ∧ xs.1.toNat ≤ h.arena_len.toNat ∧
  (xs.1.toNat = h.arena_len.toNat ∨
    xs.1.toNat ∈ arenaClauseRefs ar_orig h.arena_len.toNat) ∧
  ∃ (arL' rsnsL' wvecL' wstkL' wsL' : List (BitVec 32)) (wlL' wuL' nbL' oomL' : BitVec 64),
    wlL'.toNat ≤ h.wcap.toNat ∧ arL'.length = h.arena_cap.toNat ∧
    rsnsL'.length = h.max_vars.toNat ∧ wvecL'.length = 4 * h.max_vars.toNat ∧
    wstkL'.length = h.wcap.toNat ∧ wsL'.length = 2 * h.max_vars.toNat ∧
    (∀ j, xs.1.toNat ≤ j → j < h.arena_len.toNat → arL'[j]? = ar_orig[j]?) ∧
    CompactArenaPrefix ncv inv F_cur arL' xs.2.1.toNat ∧
    FirstReducibleOk xs.2.1.toNat xs.2.2.1 arL' ∧
    CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlL'.toNat wvecL' wstkL' ∧
    CompactArenaReasonsInv F_cur old_cv.toNat ncv xs.1.toNat xs.2.1.toNat inv
      ar_orig arL' vals lvl rsns_orig rsnsL' ws1 ∧
    (Eq ((arenaLoopHdr h wlL' wuL' nbL' oomL').At hp) ⋆
      ArrSet (arenaLoopHdr h wlL' wuL' nbL' oomL') compactArenaArrs
        (arenaArrVals arL' vals lvl rsnsL' ws1 wvecL' wstkL' ll wsL') ⋆
      F hp (arenaLoopHdr h wlL' wuL' nbL' oomL') ⋆ R) m'

/-- Reason-tracking invariant guaranteed on exit from `arenaInnerExpr`. -/
@[expose] public def ArenaInnerReasonPost (old_cv src : Nat) (_inv : List (BitVec 32))
    (ar_orig : List (BitVec 32)) (vals : List (BitVec 8)) (lvl rsns_orig : List (BitVec 32))
    (sat : Bool) (new_sz : Nat) (keptU : List Nat) (forced_v other_old : BitVec 32) : Prop :=
  (∀ v < old_cv, ∀ s < 2,
    vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
    (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src →
    sat = false ∧ 2 ≤ new_sz ∧ forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat) ∧
  (sat = false → forced_v ≠ 0xFFFFFFFF#32 →
    ∃ s < 2, forced_v.toNat < old_cv ∧
      vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
      0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
      (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src ∧
      (new_sz = 2 →
        other_old ≠ 0xFFFFFFFF#32 ∧ other_old.toNat ∈ arenaClauseLits ar_orig src ∧
        other_old.toNat ≠ 2 * forced_v.toNat + s ∧
        0 < (lvl[other_old.toNat / 2]?.getD 0#32).toNat ∧
        other_old.toNat ∈ keptU ∧ (2 * forced_v.toNat + s) ∈ keptU) ∧
      (2 * forced_v.toNat + s) ∈ keptU ∧
      ∀ nq ∈ keptU, nq ∈ arenaClauseLits ar_orig src ∧
        (nq = 2 * forced_v.toNat + s ∨
          (0 < (lvl[nq / 2]?.getD 0#32).toNat ∧ nq ≠ 2 * forced_v.toNat + s)))

private theorem arena_keep_bin_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactFrameOk F)
    (hpush : Γ.Has "kissat_push_watch" (Dense.pushWatchSpecWith compactArenaArrs F))
    {J1 : Cont [i64, i64, i64, i64, i64, i64]} {Jl : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {ncv : Nat} {hp : BitVec 64} {h : FullHdr}
    {old_cv : BitVec 64} {inv : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns_orig rsnsL ws1 ll ar_orig : List (BitVec 32)} {R : Mem 64 → Prop}
    {arI wvecL wstkL wsL : List (BitVec 32)} {wlL wuL nbL oomL : BitVec 64}
    {src dst fred irred redd nsrc : BitVec 64} {old_sz new_sz forced_v other_old : BitVec 32}
    {nsrc_nat : Nat} {mI : Mem 64}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound)
    (hcur : h.cur_vars = old_cv) (hcv_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hwl_le : wlL.toNat ≤ h.wcap.toNat)
    (harI_len : arI.length = h.arena_cap.toNat) (_har0_len : ar_orig.length = h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat)
    (hlvl_len : lvl.length = h.max_vars.toNat)
    (hrsns_len : rsnsL.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hwv_len : wvecL.length = 4 * h.max_vars.toNat) (hws_len : wstkL.length = h.wcap.toNat)
    (hll_len : ll.length = 16) (hwsL_len : wsL.length = 2 * h.max_vars.toNat)
    (hncv_le : ncv ≤ old_cv.toNat) (hd_le : dst.toNat ≤ src.toNat)
    (hsrc_ref : src.toNat ∈ arenaClauseRefs ar_orig h.arena_len.toNat)
    (hfit_src : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hnsrc_bounds : src.toNat + 3 + old_sz.toNat ≤ nsrc_nat ∧ nsrc_nat ≤ h.arena_len.toNat ∧
      (nsrc_nat = h.arena_len.toNat ∨ nsrc_nat + 3 ≤ h.arena_len.toNat))
    (hnsrc_eq : nsrc_nat = arenaNextOff ar_orig h.arena_len.toNat src.toNat)
    (hnsrc_to : (BitVec.ofNat 64 nsrc_nat).toNat = nsrc_nat)
    (hnsrc64 : nsrc = BitVec.ofNat 64 nsrc_nat)
    (hnsrc_mem :
      nsrc_nat = h.arena_len.toNat ∨ nsrc_nat ∈ arenaClauseRefs ar_orig h.arena_len.toNat)
    (har_tailI : ∀ j, nsrc_nat ≤ j → j < h.arena_len.toNat → arI[j]? = ar_orig[j]?)
    (hpreI : CompactArenaPrefix ncv inv F_cur arI dst.toNat)
    (hfrI : FirstReducibleOk dst.toNat fred arI)
    (hbinI : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlL.toNat wvecL wstkL)
    (hpre_r : CompactReasonPre old_cv.toNat h.arena_len.toNat ar_orig vals lvl rsns_orig ws1)
    (hr_invI : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arI vals lvl rsns_orig rsnsL ws1)
    (hns2 : new_sz.toNat = 2) (hns_le : new_sz.toNat ≤ old_sz.toNat)
    (hkl_lt : ∀ j < new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv)
    (hkl_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
        (compactUnmapLit inv))))
    (hreas : ArenaInnerReasonPost old_cv.toNat src.toNat inv ar_orig vals lvl rsns_orig
      false new_sz.toNat
      (((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
        (compactUnmapLit inv)))
      forced_v other_old)
    (hmI : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      ArrSet (arenaLoopHdr h wlL wuL nbL oomL) compactArenaArrs
        (arenaArrVals arI vals lvl rsnsL ws1 wvecL wstkL ll wsL) ⋆
      F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI)
    (hJ1 : ∀ xs mE,
      ArenaJ1Post F F0 F_cur ncv inv hp h old_cv ar_orig vals lvl rsns_orig ws1 ll R xs mE →
      J1 xs mE)
    (hLoopL : ∀ xs m',
      h.arena_len.toNat - xs.1.toNat < h.arena_len.toNat - src.toNat →
      ArenaJlPost F F_cur ncv inv hp h old_cv ar_orig vals lvl rsns_orig ws1 ll R xs m' →
      Jl xs m') :
    wp Γ Q X (arenaKeepBinSub hp h.arena h.reason (J1, ()) (Jl, ()) src dst fred irred redd
      nsrc forced_v other_old) mI := by
  obtain ⟨hnsrc1, hnsrc2, _⟩ := hnsrc_bounds
  unfold arenaKeepBinSub
  have hmx := hmax_lt; have hac := hcap_lt; have hwc := hwc_lt
  unfold dimacsBound at hmx hac hwc
  have hd3_lt : dst.toNat + 3 < arI.length := by omega
  have hd4_lt : dst.toNat + 4 < arI.length := by omega
  let l0 := arI[dst.toNat + 3]'hd3_lt
  let l1 := arI[dst.toNat + 4]'hd4_lt
  have hl0_lt : l0.toNat < 2 * ncv := by
    have := hkl_lt 0 (by omega); rwa [List.getElem?_eq_getElem hd3_lt, Option.getD_some] at this
  have hl1_lt : l1.toNat < 2 * ncv := by
    have := hkl_lt 1 (by omega); rwa [List.getElem?_eq_getElem hd4_lt, Option.getD_some] at this
  have hkept2 : ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat =
      [l0.toNat, l1.toNat] := by
    rw [hns2]
    have ha := drop_take_succ hd3_lt (off := dst.toNat + 3) (n := 0)
    have hb := drop_take_succ hd4_lt (off := dst.toNat + 3) (n := 1)
    simp only [Nat.add_zero, List.take_zero, List.nil_append] at ha
    rw [hb, ha]; rfl
  rw [hkept2] at hkl_ent hreas
  have hkl_ent10 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [compactUnmapLit inv l1.toNat, compactUnmapLit inv l0.toNat]) := by
    refine entails_of_mem_or_false hkl_ent fun x hx => ?_
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨a, rfl | rfl, rfl⟩ := hx <;> exact Or.inl (by simp)
  have hbw0 := bv32_bin_word_props (show l1.toNat < 0x7FFFFFFF by omega)
  have hbw1 := bv32_bin_word_props (show l0.toNat < 0x7FFFFFFF by omega)
  have hd3_eq : (dst + 3#64).toNat = dst.toNat + 3 := by c0_grind
  have hd4_eq : (dst + 4#64).toNat = dst.toNat + 4 := by c0_grind
  have hd3_m4 : ((dst + 3#64) * 4#64).toNat / 4 < arI.length := by
    rw [Common.bv64_mul4_div4 (by omega)]; omega
  have hd4_m4 : ((dst + 4#64) * 4#64).toNat / 4 < arI.length := by
    rw [Common.bv64_mul4_div4 (by omega)]; omega
  have h_ar_d3 : arI[(dst + 3#64).toNat]'(by rw [hd3_eq]; exact hd3_lt) = l0 := by congr 1
  have h_ar_d4 : arI[(dst + 4#64).toNat]'(by rw [hd4_eq]; exact hd4_lt) = l1 := by congr 1
  have hno_other : ∀ v < old_cv.toNat, ∀ s < 2,
      vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
      (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src.toNat →
      forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat := fun v hv s hs hval hlvl hrs => by
    obtain ⟨_, _, h3, h4⟩ := hreas.1 v hv s hs hval hlvl hrs; exact ⟨h3, h4⟩
  have hforced_bin : forced_v ≠ 0xFFFFFFFF#32 →
      ∃ s < 2, forced_v.toNat < old_cv.toNat ∧
        vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
        0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
        (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src.toNat ∧
        other_old ≠ 0xFFFFFFFF#32 ∧
        other_old.toNat ∈ arenaClauseLits ar_orig src.toNat ∧
        other_old.toNat ≠ 2 * forced_v.toNat + s ∧
        0 < (lvl[other_old.toNat / 2]?.getD 0#32).toNat ∧
        other_old.toNat / 2 < old_cv.toNat ∧
        (ws1[other_old.toNat / 2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [2 * forced_v.toNat + s, other_old.toNat]) := by
    intro hfn
    obtain ⟨s, hs, hlt, hv, hl, hrs, h2, _⟩ := hreas.2 rfl hfn
    obtain ⟨ho_ne, ho_mem, ho_nep, ho_lvl, ho_in, hp_in⟩ := h2 hns2
    have hsrc_lt31 : src.toNat < 2 ^ 31 := by
      have := Dense.arenaScanRefs_mem_bounds hsrc_ref; omega
    obtain ⟨hne, hbit⟩ := rsns_ne_ff_msb0 hrs hsrc_lt31
    obtain ⟨_, _, _, _, _, _, hqs, _⟩ := hpre_r forced_v.toNat hlt s hs hv hl hne hbit
    rw [hrs] at hqs
    obtain ⟨_, ho_rest⟩ := hqs other_old.toNat ho_mem ho_nep
    have ho_pos : other_old.toNat / 2 < old_cv.toNat ∧
        (ws1[other_old.toNat / 2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
      rcases ho_rest with hl0 | ⟨hws, hcv⟩
      · omega
      · exact ⟨hcv, hws⟩
    have ho_ent : (cnfOfClauses F_cur).EntailsClause
        (cnfClause [2 * forced_v.toNat + s, other_old.toNat]) := by
      refine entails_of_mem_or_false hkl_ent fun x hx => ?_
      rw [List.mem_map] at hp_in ho_in hx
      obtain ⟨xp, hxp, hxp_eq⟩ := hp_in
      obtain ⟨xo, hxo, hxo_eq⟩ := ho_in
      obtain ⟨y, hy, hy_eq⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp hxo hy
      rcases hy with rfl | rfl
      · rcases hxp with rfl | rfl
        · exact Or.inl (by simp [hy_eq.symm.trans hxp_eq])
        · rcases hxo with rfl | rfl
          · exact Or.inl (by simp [hy_eq.symm.trans hxo_eq])
          · exact absurd (hxp_eq.symm.trans hxo_eq) ho_nep.symm
      · rcases hxp with rfl | rfl
        · rcases hxo with rfl | rfl
          · exact absurd (hxp_eq.symm.trans hxo_eq) ho_nep.symm
          · exact Or.inl (by simp [hy_eq.symm.trans hxo_eq])
        · exact Or.inl (by simp [hy_eq.symm.trans hxp_eq])
    exact ⟨s, hs, hlt, hv, hl, hrs, ho_ne, ho_mem, ho_nep, ho_lvl, ho_pos.1, ho_pos.2, ho_ent⟩
  let hL := arenaLoopHdr h wlL wuL nbL oomL
  have hmI_arr := hmI
  rw [arenaArrSet_eq_ws] at hmI
  focus_arr .arena at hmI
  sym =>
    fsteps_nogrp
    fjoin0 (fun mO =>
      ∃ (wlO wuO : BitVec 64) (wvecO wstkO wsO : List (BitVec 32)),
        wlO.toNat ≤ h.wcap.toNat ∧ wvecO.length = 4 * h.max_vars.toNat ∧
        wstkO.length = h.wcap.toNat ∧ wsO.length = 2 * h.max_vars.toNat ∧
        CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlO.toNat wvecO wstkO ∧
        (Eq ((arenaLoopHdr h wlO wuO nbL oomL).At hp) ⋆
          ArrSet (arenaLoopHdr h wlO wuO nbL oomL) compactArenaArrs
            (arenaArrVals arI vals lvl rsnsL ws1 wvecO wstkO ll wsO) ⋆
          F hp (arenaLoopHdr h wlO wuO nbL oomL) ⋆ R) mO)
    · ftactic =>
        rename_i _ mO wlO wuO wvecO wstkO wsO hwlO hwvO hwsO hwsO' hbinO hmO
        let hO := arenaLoopHdr h wlO wuO nbL oomL
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i mO' hmO'
            rw [arenaLoopHdr_set_oom h wlO wuO nbL oomL 1#64] at hmO'
            have hmO'' := arena_frame_upd_arr hF (hp := hp) (h1 := hO)
              (h2 := arenaLoopHdr h wlO wuO nbL 1#64) ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
              (fun a _ => by cases a <;> rfl) hmO'
            unfold ArenaJ1Post; dsimp only
            exact ⟨by omega, Or.inr (Or.inr rfl), fun h2 => absurd h2 (by decide),
              arI, rsnsL, wvecO, wstkO, wsO, wlO, wuO, nbL, 1#64,
              hwlO, harI_len, hrsns_len, hwvO, hwsO, hwsO', fun _ => rfl, hpreI, hfrI, hbinO,
              fun h0 => absurd h0 (by decide), hmO''⟩
    · ftactic =>
        rename_i Jo hJo
        refine wp_call_of_spec _ _ (hpush _ _ _ X ?_)
        refine ⟨hL, arenaArrVals arI vals lvl rsnsL ws1 wvecL wstkL ll wsL, R,
          hmax_lt, hcap_lt, hwc_lt, hcur.symm ▸ hcv_le, hal_le, hwl_le, by arr_lens_sub,
          by rw [show hL.cur_vars = old_cv from hcur, show hL.wlen = wlL from rfl]
             exact hbinI.layout,
          fun _ => by dsimp only [Arg.val]; rw [h_ar_d4]; exact hbw0.2.1,
          fun hc2 => absurd hc2 (by decide),
          hmI_arr, fun ok0 wl0 wu0 wvec0 wstk0 ws0 m0 hp0 hm0 => ?_⟩
        dsimp only [Arg.val] at hp0 hm0
        change (Eq ((arenaLoopHdr h wl0 wu0 nbL oomL).At hp) ⋆
          ArrSet (arenaLoopHdr h wl0 wu0 nbL oomL) compactArenaArrs
            (arenaArrVals arI vals lvl rsnsL ws1 wvec0 wstk0 ll ws0) ⋆
          F hp (arenaLoopHdr h wl0 wu0 nbL oomL) ⋆ R) m0 at hm0
        rw [h_ar_d3, h_ar_d4] at hp0
        have hbin0' : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wl0.toNat wvec0 wstk0 :=
          hcur.symm ▸ compactArena_push_watch_bins_ok (h := hL) (inv := inv) (F_cur := F_cur)
            (hncv := hcur.symm ▸ hncv_le) hl0_lt hl1_lt (by omega) hkl_ent (hcur ▸ hbinI) hp0
        have hwl0 := hp0.1; have hwv0 := hp0.2.1; have hws0 := hp0.2.2.1; have hws0' := hp0.2.2.2.1
        sym =>
          fsteps_nogrp
          · ftactic =>
              let h0 := arenaLoopHdr h wl0 wu0 nbL oomL
              refine wp_call_of_spec _ _ (hpush _ m0 _ X ?_)
              refine ⟨h0, arenaArrVals arI vals lvl rsnsL ws1 wvec0 wstk0 ll ws0, R,
                hmax_lt, hcap_lt, hwc_lt, hcur.symm ▸ hcv_le, hal_le, hwl0, by arr_lens_sub,
                by rw [show h0.cur_vars = old_cv from hcur, show h0.wlen = wl0 from rfl]
                   exact hbin0'.layout,
                fun _ => by dsimp only [Arg.val]; rw [h_ar_d3]; exact hbw1.2.1,
                fun hc2 => absurd hc2 (by decide),
                hm0, fun ok1 wl1 wu1 wvec1 wstk1 ws1_new m1 hp1 hm1 => ?_⟩
              dsimp only [Arg.val] at hp1 hm1
              change (Eq ((arenaLoopHdr h wl1 wu1 nbL oomL).At hp) ⋆
                ArrSet (arenaLoopHdr h wl1 wu1 nbL oomL) compactArenaArrs
                  (arenaArrVals arI vals lvl rsnsL ws1 wvec1 wstk1 ll ws1_new) ⋆
                F hp (arenaLoopHdr h wl1 wu1 nbL oomL) ⋆ R) m1 at hm1
              rw [h_ar_d4, h_ar_d3] at hp1
              have hbin1' : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wl1.toNat
                  wvec1 wstk1 :=
                hcur.symm ▸ compactArena_push_watch_bins_ok (h := h0) (inv := inv)
                  (F_cur := F_cur) (hncv := hcur.symm ▸ hncv_le) hl1_lt hl0_lt (by omega)
                  hkl_ent10 (hcur ▸ hbin0') hp1
              have hwl1 := hp1.1; have hwv1 := hp1.2.1
              have hws1_new_len := hp1.2.2.1; have hws1' := hp1.2.2.2.1
              sym =>
                fsteps_nogrp
                · ftactic =>
                    let h1 := arenaLoopHdr h wl1 wu1 nbL oomL
                    sym =>
                      fjoin0 (fun mB =>
                        ∃ rsnsB : List (BitVec 32), rsnsB.length = h.max_vars.toNat ∧
                          CompactArenaReasonsInv F_cur old_cv.toNat ncv nsrc_nat dst.toNat inv
                            ar_orig arI vals lvl rsns_orig rsnsB ws1 ∧
                          (Eq (h1.At hp) ⋆
                            ArrSet h1 compactArenaArrs
                              (arenaArrVals arI vals lvl rsnsB ws1 wvec1 wstk1 ll ws1_new) ⋆
                            F hp h1 ⋆ R) mB)
                      · ftactic =>
                          rename_i _ mB rsnsB hrsnsB_len hr_invB hmB
                          sym =>
                            fsteps_nogrp
                            · ftactic => rw [hnsrc64, hnsrc_to]; omega
                            · ftactic =>
                                rename_i m' hm'
                                change (Eq ((arenaLoopHdr h wl1 wu1 (nbL + 1#64) oomL).toBytes.At
                                  hp) ⋆ (ArrSet h1 compactArenaArrs
                                    (arenaArrVals arI vals lvl rsnsB ws1 wvec1 wstk1 ll ws1_new) ⋆
                                      (F hp h1 ⋆ R))) m' at hm'
                                have hm1' := arena_frame_upd_arr hF (hp := hp) (h1 := h1)
                                  (h2 := arenaLoopHdr h wl1 wu1 (nbL + 1#64) oomL)
                                  ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
                                  (fun a _ => by cases a <;> rfl) hm'
                                unfold ArenaJlPost; dsimp only
                                exact ⟨by rw [hnsrc64, hnsrc_to]; omega,
                                  by rw [hnsrc64, hnsrc_to]; exact hnsrc2,
                                  by rw [hnsrc64, hnsrc_to]; exact hnsrc_mem,
                                  arI, rsnsB, wvec1, wstk1, ws1_new, wl1, wu1, nbL + 1#64, oomL,
                                  hwl1, harI_len, hrsnsB_len, hwv1, hws1_new_len, hws1',
                                  by rw [hnsrc64, hnsrc_to]; exact har_tailI,
                                  hpreI, hfrI, hbin1',
                                  by rw [hnsrc64, hnsrc_to]; exact hr_invB, hm1'⟩
                      · ftactic =>
                          have hm1_arr := hm1
                          rw [arenaArrSet_eq_ws] at hm1
                          focus_arr .reason at hm1
                          fbox_ctx hctx := [hpreI, hbin1']
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hfn : forced_v ≠ 0xFFFFFFFF#32 := by assumption
                                have ho_ne : other_old ≠ 0xFFFFFFFF#32 := hc
                                rename_i pk pk_h _ hmB
                                subst pk_h
                                unfocus_arr at hmB
                                rw [ws_eq_arenaArrSet wl1 wu1 nbL oomL] at hmB
                                let rsnsB' := rsnsL.set forced_v.toNat
                                  ((other_old &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
                                have hr_invB := compactArenaReasonsInv_step_bin
                                  hr_invI hpre_r (by omega) (by omega) hsrc_ref hnsrc_eq
                                  hno_other hforced_bin (rsnsL' := rsnsB') (by
                                    split
                                    · rfl
                                    · rename_i hneg; exact absurd ⟨hfn, ho_ne⟩ hneg)
                                exact ⟨rsnsB', by simp [rsnsB', hrsns_len], hr_invB,
                                  sep_cast hmB (by dsimp only [h1, rsnsB']; ac_rfl)⟩
                            · ftactic =>
                                have hneg : ¬ (forced_v ≠ 0xFFFFFFFF#32 ∧
                                    other_old ≠ 0xFFFFFFFF#32) := fun ⟨hf, _⟩ => hf hc
                                have hr_invB := compactArenaReasonsInv_step_bin
                                  hr_invI hpre_r (by omega) (by omega) hsrc_ref hnsrc_eq
                                  hno_other hforced_bin (rsnsL' := rsnsL)
                                  (by simp only [hneg, ↓reduceIte])
                                exact ⟨rsnsL, hrsns_len, hr_invB, hm1_arr⟩
                · ftactic =>
                    exact ⟨wl1, wu1, wvec1, wstk1, ws1_new,
                      hwl1, hwv1, hws1_new_len, hws1', hbin1', hm1⟩
          · ftactic =>
              exact ⟨wl0, wu0, wvec0, wstk0, ws0, hwl0, hwv0, hws0, hws0', hbin0', hm0⟩

/-! ## 4. Kept-Clause Dispatch & Rewrite (`arenaKeepExpr`) -/

private theorem arena_keep_drop_eq {arI : List (BitVec 32)} {dst nsz : Nat}
    {h0 h2 hsz : BitVec 32} (har_len : dst + 3 + nsz ≤ arI.length) :
    let arW := ((arI.set dst h0).set (dst + 1) h2).set (dst + 2) hsz
    (arW.drop (dst + 3)).take nsz = (arI.drop (dst + 3)).take nsz := by
  intro arW
  have hlen : ((arW.drop (dst + 3)).take nsz).length =
      ((arI.drop (dst + 3)).take nsz).length := by
    simp [arW]
  refine List.ext_getElem hlen fun j h1 h2 => ?_
  simp only [List.length_take, List.length_drop, arW, List.length_set] at h1 h2
  rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem (by simp [arW]; omega),
    ← List.getElem?_eq_getElem (by omega : dst + 3 + j < arI.length)]
  dsimp only [arW]
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
    List.getElem?_set_ne (by omega)]

/-- Framed WP proof for post-inner-loop clause retention/relocation (`arenaKeepExpr`). -/
public theorem kissat_compact_arena_keep {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactFrameOk F)
    (hpush : Γ.Has "kissat_push_watch" (Dense.pushWatchSpecWith compactArenaArrs F))
    {J1 : Cont [i64, i64, i64, i64, i64, i64]} {Jl : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {ncv : Nat} {hp : BitVec 64} {h : FullHdr}
    {old_cv : BitVec 64} {inv : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns_orig rsnsL ws1 ll ar_orig : List (BitVec 32)} {R : Mem 64 → Prop}
    {arL arI wvecL wstkL wsL : List (BitVec 32)} {wlL wuL nbL oomL : BitVec 64}
    {src dst fred irred redd nsrc : BitVec 64}
    {hdr old_sz new_sz forced_v other_old : BitVec 32} {sat : Bool}
    {nsrc_nat : Nat} {mI : Mem 64}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound)
    (hcur : h.cur_vars = old_cv) (hcv_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hwl_le : wlL.toNat ≤ h.wcap.toNat)
    (har0_len : ar_orig.length = h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat)
    (hlvl_len : lvl.length = h.max_vars.toNat)
    (hrsns_len : rsnsL.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hwv_len : wvecL.length = 4 * h.max_vars.toNat) (hws_len : wstkL.length = h.wcap.toNat)
    (hll_len : ll.length = 16) (hwsL_len : wsL.length = 2 * h.max_vars.toNat)
    (hext_u : ExtUnsatSound F0 old_cv.toNat F_cur)
    (hncv_le : ncv ≤ old_cv.toNat) (hd_le : dst.toNat ≤ src.toNat)
    (hsrc_lt : src.toNat < h.arena_len.toNat)
    (hsrc_ref : src.toNat ∈ arenaClauseRefs ar_orig h.arena_len.toNat)
    (hsz3 : 3 ≤ old_sz.toNat)
    (hfit_src : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hnsrc_bounds : src.toNat + 3 + old_sz.toNat ≤ nsrc_nat ∧ nsrc_nat ≤ h.arena_len.toNat ∧
      (nsrc_nat = h.arena_len.toNat ∨ nsrc_nat + 3 ≤ h.arena_len.toNat))
    (hnsrc_eq : nsrc_nat = arenaNextOff ar_orig h.arena_len.toNat src.toNat)
    (hnsrc_to : (BitVec.ofNat 64 nsrc_nat).toNat = nsrc_nat)
    (hnsrc64 : nsrc = BitVec.ofNat 64 nsrc_nat)
    (hnsrc_mem :
      nsrc_nat = h.arena_len.toNat ∨ nsrc_nat ∈ arenaClauseRefs ar_orig h.arena_len.toNat)
    (hng : (hdr &&& 0x00080000#32) = 0#32)
    (har_tail : ∀ j, nsrc_nat ≤ j → j < h.arena_len.toNat → arL[j]? = ar_orig[j]?)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL dst.toNat)
    (hfrL : FirstReducibleOk dst.toNat fred arL)
    (hbinL : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlL.toNat wvecL wstkL)
    (hpre_r : CompactReasonPre old_cv.toNat h.arena_len.toNat ar_orig vals lvl rsns_orig ws1)
    (hr_invL : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arL vals lvl rsns_orig rsnsL ws1)
    (hns_le : new_sz.toNat ≤ old_sz.toNat) (harI_len : arI.length = h.arena_cap.toNat)
    (hpresI : ∀ k, (k < dst.toNat ∨ dst.toNat + 3 + new_sz.toNat ≤ k) →
      k < h.arena_len.toNat → arI[k]? = arL[k]?)
    (hsatI : sat = false →
      let kept := ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat
      (∀ j < new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
      (kept.map (· / 2)).Nodup ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (kept.map (compactUnmapLit inv))))
    (hreas : ArenaInnerReasonPost old_cv.toNat src.toNat inv ar_orig vals lvl rsns_orig
      sat new_sz.toNat
      ((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
        (compactUnmapLit inv))
      forced_v other_old)
    (hmI : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      ArrSet (arenaLoopHdr h wlL wuL nbL oomL) compactArenaArrs
        (arenaArrVals arI vals lvl rsnsL ws1 wvecL wstkL ll wsL) ⋆
      F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI)
    (hJ1 : ∀ xs mE,
      ArenaJ1Post F F0 F_cur ncv inv hp h old_cv ar_orig vals lvl rsns_orig ws1 ll R xs mE →
      J1 xs mE)
    (hLoopL : ∀ xs m',
      h.arena_len.toNat - xs.1.toNat < h.arena_len.toNat - src.toNat →
      ArenaJlPost F F_cur ncv inv hp h old_cv ar_orig vals lvl rsns_orig ws1 ll R xs m' →
      Jl xs m') :
    wp Γ Q X (arenaKeepExpr Val Cont hp src dst fred irred redd nsrc h.arena h.reason
      hdr sat new_sz forced_v other_old J1 Jl) mI := by
  obtain ⟨hnsrc1, hnsrc2, hnsrc3⟩ := hnsrc_bounds
  have hmx := hmax_lt; have hac := hcap_lt; have hwc := hwc_lt
  unfold dimacsBound at hmx hac hwc
  have hpreI : CompactArenaPrefix ncv inv F_cur arI dst.toNat :=
    compactArenaPrefix_congr hpreL (by omega) fun i hi => hpresI i (Or.inl hi) (by omega)
  have hfrI : FirstReducibleOk dst.toNat fred arI :=
    firstReducibleOk_congr hpreL (fun i hi => hpresI i (Or.inl hi) (by omega)) hfrL
  have hr_invI : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arI vals lvl rsns_orig rsnsL ws1 :=
    compactArenaReasonsInv_congr_ar hr_invL hpreL (Nat.le_refl _) (by omega)
      fun i hi => hpresI i (Or.inl hi) (by omega)
  have har_tailI : ∀ j, nsrc_nat ≤ j → j < h.arena_len.toNat → arI[j]? = ar_orig[j]? :=
    fun j hj1 hj2 => (hpresI j (Or.inr (by omega)) hj2).trans (har_tail j (by omega) hj2)
  unfold arenaKeepExpr
  sym =>
    fstep
    · ftactic =>
        have hsat_t : sat = true := hc
        have hno_src : ∀ v < old_cv.toNat, ∀ s < 2,
            vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
            (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat ≠ src.toNat := fun v hv s hs hv1 hl hrs => by
          have := (hreas.1 v hv s hs hv1 hl hrs).1; simp [hsat_t] at this
        have hr_next := compactArenaReasonsInv_step_skip hr_invI hpre_r hsrc_ref hnsrc_eq hno_src
        exact hLoopL (nsrc, dst, fred, irred, redd, ()) mI
          (by dsimp only; rw [hnsrc64, hnsrc_to]; omega)
          ⟨by dsimp only; rw [hnsrc64, hnsrc_to]; omega,
           by dsimp only; rw [hnsrc64, hnsrc_to]; omega,
           by dsimp only; rw [hnsrc64, hnsrc_to]; exact hnsrc_mem,
           arI, rsnsL, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL, hwl_le, harI_len, hrsns_len,
           hwv_len, hws_len, hwsL_len, by dsimp only; rw [hnsrc64, hnsrc_to]; exact har_tailI,
           hpreI, hfrI, hbinL, by dsimp only; rw [hnsrc64, hnsrc_to]; exact hr_next, hmI⟩
    · ftactic =>
        have hsat_f : sat = false := hc
        clear hc
        obtain ⟨hkl_lt, hkl_nd, hkl_ent⟩ := hsatI hsat_f
        sym =>
          fstep; fstep
          · ftactic =>
              have hns0 : new_sz.toNat = 0 := by
                have heq : new_sz = 0#32 := hc
                simp [heq]
              have hnil : ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat = [] := by
                simp [hns0]
              rw [hnil, List.map_nil] at hkl_ent
              have hunsat : F0.Unsat := hext_u.2 (unsat_of_entails_nil hkl_ent)
              have h2ne3 : (2#64 : BitVec 64) ≠ 3#64 := by decide
              have h2ne0 : (2#64 : BitVec 64) ≠ 0#64 := by decide
              exact hJ1 (src, dst, fred, irred, redd, 2#64, ()) mI
                ⟨by dsimp only; omega, Or.inr (Or.inl rfl), fun _ => hunsat,
                 arI, rsnsL, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL, hwl_le, harI_len,
                 hrsns_len, hwv_len, hws_len, hwsL_len, fun h2 => absurd h2 h2ne3,
                 hpreI, hfrI, hbinL, fun h0 => absurd h0 h2ne0, hmI⟩
          · ftactic =>
              sym =>
                fstep; fstep
                · ftactic =>
                    have hns1 : new_sz.toNat = 1 := by
                      have heq : new_sz = 1#32 := hc
                      simp [heq]
                    have hno_src : ∀ v < old_cv.toNat, ∀ s < 2,
                        vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
                        (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat ≠ src.toNat :=
                      fun v hv s hs hv1 hl hrs => by
                        have := (hreas.1 v hv s hs hv1 hl hrs).2.1; omega
                    have hr_next := compactArenaReasonsInv_step_skip
                      hr_invI hpre_r hsrc_ref hnsrc_eq hno_src
                    exact hLoopL (nsrc, dst, fred, irred, redd, ()) mI
                      (by dsimp only; rw [hnsrc64, hnsrc_to]; omega)
                      ⟨by dsimp only; rw [hnsrc64, hnsrc_to]; omega,
                       by dsimp only; rw [hnsrc64, hnsrc_to]; omega,
                       by dsimp only; rw [hnsrc64, hnsrc_to]; exact hnsrc_mem,
                       arI, rsnsL, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL, hwl_le, harI_len,
                       hrsns_len, hwv_len, hws_len, hwsL_len,
                       by dsimp only; rw [hnsrc64, hnsrc_to]; exact har_tailI,
                       hpreI, hfrI, hbinL,
                       by dsimp only; rw [hnsrc64, hnsrc_to]; exact hr_next, hmI⟩
                · ftactic =>
                    sym =>
                      fstep; fstep
                      · ftactic =>
                          have hns2 : new_sz.toNat = 2 := by rw [hc]; rfl
                          exact arena_keep_bin_wp hF hpush hmax_lt hcap_lt hwc_lt
                            hcur hcv_le hal_le hwl_le harI_len har0_len hvals_len hlvl_len
                            hrsns_len hws1_len hwv_len hws_len hll_len hwsL_len hncv_le hd_le
                            hsrc_ref hfit_src ⟨hnsrc1, hnsrc2, hnsrc3⟩ hnsrc_eq hnsrc_to hnsrc64
                            hnsrc_mem har_tailI hpreI hfrI hbinL hpre_r hr_invI hns2 hns_le
                            hkl_lt hkl_ent (hsat_f ▸ hreas) hmI hJ1 hLoopL
                      · ftactic =>
              have hne0 : new_sz ≠ 0#32 := by assumption
              have hne1 : new_sz ≠ 1#32 := by assumption
              have hne2 : new_sz ≠ 2#32 := by assumption
              have hns3 : 3 ≤ new_sz.toNat := by c0_grind
              have hd_lt_cap : dst.toNat + 3 + new_sz.toNat ≤ h.arena_len.toNat := by omega
              have hd3_eq : (dst + 3#64 + new_sz.setWidth 64).toNat =
                  dst.toNat + 3 + new_sz.toNat := by c0_grind
              have hd1_eq : (dst + 1#64).toNat = dst.toNat + 1 := by c0_grind
              have hd2_eq : (dst + 2#64).toNat = dst.toNat + 2 := by c0_grind
              let arW :=
                ((arI.set dst.toNat (hdr &&& ~~~(0x00800000#32 ||| 0x00200000#32))).set
                  (dst.toNat + 1) 2#32).set (dst.toNat + 2) new_sz
              have hclear := bv32_clear_shrk_rsn hdr hng
              have hdrop_eq := arena_keep_drop_eq (arI := arI) (dst := dst.toNat)
                (nsz := new_sz.toNat) (h0 := hdr &&& ~~~(0x00800000#32 ||| 0x00200000#32))
                (h2 := 2#32) (hsz := new_sz) (by omega)
              have hpreW :
                  CompactArenaPrefix ncv inv F_cur arW (dst.toNat + 3 + new_sz.toNat) := by
                apply compactArenaPrefix_append hpreI hns3 (by simp [arW, harI_len]; omega)
                · intro j hj; dsimp only [arW]
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                    List.getElem?_set_ne (by omega)]
                · dsimp only [arW]
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                    List.getElem?_set_self (by omega), Option.getD_some]; exact hclear.1
                · dsimp only [arW]
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                    List.getElem?_set_self (by omega), Option.getD_some]; exact hclear.2
                · dsimp only [arW]
                  rw [List.getElem?_set_ne (by omega),
                    List.getElem?_set_self (by simp [harI_len]; omega), Option.getD_some]; rfl
                · dsimp only [arW]
                  rw [List.getElem?_set_self (by simp [harI_len]; omega), Option.getD_some]
                · intro j hj; dsimp only [arW]
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                    List.getElem?_set_ne (by omega)]
                  exact hkl_lt j hj
                · rw [hdrop_eq]; exact hkl_nd
                · rw [hdrop_eq]; exact hkl_ent
              have hagreeW : ∀ i < dst.toNat, arW[i]? = arI[i]? := fun j hj => by
                dsimp only [arW]
                rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                  List.getElem?_set_ne (by omega)]
              have hszW : (arW[dst.toNat + 2]?.getD 0#32).toNat = new_sz.toNat := by
                dsimp only [arW]
                rw [List.getElem?_set_self (by simp [harI_len]; omega), Option.getD_some]
              have hdst_mem : dst.toNat ∈ arenaScanRefs arW (dst.toNat + 3 + new_sz.toNat) 0
                  (dst.toNat + 3 + new_sz.toNat) := by
                have hpreW_pre := compactArenaPrefix_congr hpreI (by simp [arW, harI_len]; omega)
                  hagreeW
                have hlastW : dst.toNat = 0 ∨
                    ∃ r ∈ arenaScanRefs arW dst.toNat 0 dst.toNat,
                      arenaNextOff arW dst.toNat r = dst.toNat := by
                  rcases hpreW_pre.dst_ok with hz | h3
                  · exact Or.inl hz
                  · right; exact arenaScanRefs_last (by omega) h3 fun r hr =>
                      (hpreW_pre.refs_wf r hr).2.2.2.2
                have hnxtsW : ∀ r ∈ arenaScanRefs arW dst.toNat 0 dst.toNat,
                    arenaNextOff arW (dst.toNat + 3 + new_sz.toNat) r =
                      arenaNextOff arW dst.toNat r := fun r hr => by
                  have hwf := hpreW_pre.refs_wf r hr
                  have hnsr := hpreW_pre.no_shrk r hr
                  have h1 : ¬ (r + 3 > dst.toNat) := by omega
                  have h1' : ¬ (r + 3 > dst.toNat + 3 + new_sz.toNat) := by omega
                  have h2 : ¬ (r + 3 + (arW[r + 2]?.getD 0#32).toNat > dst.toNat) := by omega
                  have h2' : ¬ (r + 3 + (arW[r + 2]?.getD 0#32).toNat >
                      dst.toNat + 3 + new_sz.toNat) := by omega
                  unfold arenaNextOff; simp [h1, h1', h2, h2', hnsr]
                have hnsW : (arW[dst.toNat]?.getD 0#32 &&& 0x00800000#32) = 0#32 := by
                  dsimp only [arW]
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                    List.getElem?_set_self (by omega), Option.getD_some]; exact hclear.1
                rw [arenaScanRefs_eq_of_prefix hns3 hnsW hszW
                  (fun r hr => (hpreW_pre.refs_wf r hr).2.2.2.2) hlastW hnxtsW]
                simp
              have har_tailW :
                  ∀ j, nsrc_nat ≤ j → j < h.arena_len.toNat → arW[j]? = ar_orig[j]? :=
                fun j hj1 hj2 => by
                  dsimp only [arW]
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                    List.getElem?_set_ne (by omega)]
                  exact har_tailI j hj1 hj2
              have harW_len : arW.length = h.arena_cap.toNat := by simp [arW, harI_len]
              rw [arenaArrSet_eq_ws] at hmI
              sym =>
                fjoin0 (fun mR =>
                  ∃ rsnsR : List (BitVec 32), rsnsR.length = h.max_vars.toNat ∧
                    rsnsR = (if forced_v ≠ 0xFFFFFFFF#32 then
                      rsnsL.set forced_v.toNat (BitVec.ofNat 32 dst.toNat) else rsnsL) ∧
                    (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
                      Ws.At (arenaLens h)
                        (arenaArrVals arI vals lvl rsnsR ws1 wvecL wstkL ll wsL) ⋆
                      F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mR)
                · ftactic =>
                    rename_i _ mR rsnsR hrsnsR_len hrsnsR_eq hmR
                    have hno_other : ∀ v < old_cv.toNat, ∀ s < 2,
                        vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
                        (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src.toNat →
                        forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat :=
                      fun v hv s hs hv1 hl hrs => by
                        obtain ⟨_, _, h3, h4⟩ := hreas.1 v hv s hs hv1 hl hrs; exact ⟨h3, h4⟩
                    have hforced_lg : forced_v ≠ 0xFFFFFFFF#32 →
                        ∃ s < 2, forced_v.toNat < old_cv.toNat ∧
                          vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
                          0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
                          (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src.toNat ∧
                          (∃ np ∈ arenaClauseLits arW dst.toNat,
                            compactUnmapLit inv np = 2 * forced_v.toNat + s) ∧
                          (∀ nq ∈ arenaClauseLits arW dst.toNat,
                            compactUnmapLit inv nq ∈ arenaClauseLits ar_orig src.toNat ∧
                            (compactUnmapLit inv nq = 2 * forced_v.toNat + s ∨
                              (0 < (lvl[(compactUnmapLit inv nq) / 2]?.getD 0#32).toNat ∧
                               compactUnmapLit inv nq ≠ 2 * forced_v.toNat + s))) := by
                      intro hfn
                      obtain ⟨s, hs, hlt, hv1, hl, hrs, _, hp_in, hall⟩ := hreas.2 hsat_f hfn
                      have hlitsW : arenaClauseLits arW dst.toNat =
                          ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat := by
                        unfold arenaClauseLits arenaClauseSize
                        rw [hszW, hdrop_eq]
                      rw [hlitsW]
                      refine ⟨s, hs, hlt, hv1, hl, hrs, ?_, fun nq hnq => ?_⟩
                      · rw [List.mem_map] at hp_in
                        obtain ⟨np, hnp1, hnp2⟩ := hp_in
                        exact ⟨np, hnp1, hnp2⟩
                      · exact hall (compactUnmapLit inv nq) (List.mem_map_of_mem hnq)
                    have hr_invW := compactArenaReasonsInv_step_large hr_invI hpre_r hpreI hpreW
                      (by omega) (by omega) hagreeW (by omega) hsrc_ref hnsrc_eq hszW hdst_mem
                      hno_other hforced_lg hrsnsR_eq
                    have hd0_m4 : (dst * 4#64).toNat / 4 < arI.length := by
                      rw [Common.bv64_mul4_div4 (by omega)]; omega
                    have hd1_m4 : ((dst + 1#64) * 4#64).toNat / 4 < arI.length := by
                      rw [Common.bv64_mul4_div4 (by omega)]; omega
                    have hd2_m4 : ((dst + 2#64) * 4#64).toNat / 4 < arI.length := by
                      rw [Common.bv64_mul4_div4 (by omega)]; omega
                    have hfr_keepW :
                        FirstReducibleOk (dst.toNat + 3 + new_sz.toNat) fred arW :=
                      firstReducibleOk_append hpreI hns3 (by simp [arW, harI_len]; omega)
                        hagreeW (by
                          dsimp only [arW]
                          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                            List.getElem?_set_self (by omega), Option.getD_some]
                          exact hclear.1) hszW hfrI
                    have hfr_dstW :
                        FirstReducibleOk (dst.toNat + 3 + new_sz.toNat) dst arW :=
                      Or.inr hdst_mem
                    focus_arr .arena at hmR
                    fbox_ctx hctx := [hpreW, hfr_keepW, hfr_dstW, hbinL, hr_invW]
                    sym =>
                      fsteps_nogrp
                      fjoin_same (fun (fred', _, _, ()) => fred' = dst ∨ fred' = fred)
                      · fsteps_nogrp
                        · ftactic => rw [hnsrc64, hnsrc_to]; omega
                        · ftactic =>
                            rename_i pk1 pk1_h _ _ _ pk2 pk2_h _ _ _ pk3 pk3_h _ hmW0 _ _ _ hfr_c
                            funbox_ctx hctx => [hpreW, hfr_keepW, hfr_dstW, hbinL, hr_invW]
                            subst pk3_h pk2_h pk1_h
                            try simp only [hd1_eq, hd2_eq] at hmW0
                            unfocus_arr at hmW0
                            rw [ws_eq_arenaArrSet wlL wuL nbL oomL] at hmW0
                            unfold ArenaJlPost; dsimp only
                            exact ⟨by erw [hd3_eq]; rw [hnsrc64, hnsrc_to]; omega,
                              by rw [hnsrc64, hnsrc_to]; omega,
                              by rw [hnsrc64, hnsrc_to]; exact hnsrc_mem,
                              arW, rsnsR, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL,
                              hwl_le, harW_len, hrsnsR_len, hwv_len, hws_len, hwsL_len,
                              by rw [hnsrc64, hnsrc_to]; exact har_tailW,
                              by erw [hd3_eq]; exact hpreW,
                              by
                                erw [hd3_eq]
                                rcases hfr_c with rfl | rfl
                                · exact hfr_dstW
                                · exact hfr_keepW,
                              hbinL,
                              by erw [hd3_eq]; rw [hnsrc64, hnsrc_to]; exact hr_invW,
                              ws_repack hmW0⟩
                      · fsteps_nogrp
                        · fjoin_same (fun (fred1, ()) => fred1 = dst ∨ fred1 = fred)
                          · fsteps_nogrp; ftactic => assumption
                          · fsteps_nogrp
                            · ftactic => exact Or.inl rfl
                            · ftactic => exact Or.inr rfl
                        · fsteps_nogrp; ftactic => exact Or.inr rfl
                · ftactic =>
                    have hmI_ws := hmI
                    focus_arr .reason at hmI
                    fbox_ctx hctx := [hpreW, hbinL, hr_invI, hpre_r]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hfn : forced_v ≠ 0xFFFFFFFF#32 := hc
                          have hfv_lt : forced_v.toNat < old_cv.toNat := by
                            obtain ⟨_, _, h3, _⟩ := hreas.2 hsat_f hfn; exact h3
                          have hfv_m4 : (forced_v.setWidth 64 * 4#64).toNat / 4 < rsnsL.length := by
                            rw [Common.bv64_mul4_div4 (by c0_grind)]; c0_grind
                          sym =>
                            fsteps
                            ftactic =>
                              rename_i pk pk_h _ hmR
                              subst pk_h
                              have hsw : dst.setWidth 32 = BitVec.ofNat 32 dst.toNat := by c0_grind
                              try simp only [hsw] at hmR
                              unfocus_arr at hmR
                              let rsnsR' := rsnsL.set forced_v.toNat (BitVec.ofNat 32 dst.toNat)
                              refine ⟨rsnsR', by simp [rsnsR', hrsns_len], by simp [hfn, rsnsR'],
                                ws_repack hmR⟩
                      · ftactic =>
                          have hf0 : ¬ forced_v ≠ 0xFFFFFFFF#32 := fun h => h hc
                          exact ⟨rsnsL, hrsns_len, by simp [hf0], hmI_ws⟩

/-! ## 5. Inner Literal Remapping & Filtering Loop (`arenaInnerExpr`) -/

private theorem arena_inner_post_step {arI arI' : List (BitVec 32)} {dst i new_sz ncv : Nat}
    {old_cv : Nat} {inv : List (BitVec 32)} {F_cur : List (List Nat)}
    {olits : List Nat} {lvl : List (BitVec 32)} {lnew lit : BitVec 32}
    (harI_len : dst + 3 + new_sz < arI.length)
    (harI' : arI' = arI.set (dst + 3 + new_sz) lnew)
    (hol_nd : (olits.map (· / 2)).Nodup)
    (htake_succ : olits.take (i + 1) = olits.take i ++ [lit.toNat])
    (hjl : ∀ j < new_sz, (arI[dst + 3 + j]?.getD 0#32).toNat < 2 * ncv)
    (hndK : ((((arI.drop (dst + 3)).take new_sz).map BitVec.toNat).map (· / 2)).Nodup)
    (hcovK : ∀ x ∈ ((arI.drop (dst + 3)).take new_sz).map BitVec.toNat,
      x / 2 < ncv ∧ (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take i).map (· / 2))
    (hsubK : ∀ l ∈ olits.take i,
      l ∈ (((arI.drop (dst + 3)).take new_sz).map BitVec.toNat).map (compactUnmapLit inv) ∨
      (l < 2 * old_cv ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])))
    (hlnew_lt : lnew.toNat < 2 * ncv)
    (hinv_new : (inv[lnew.toNat / 2]?.getD 0#32).toNat = lit.toNat / 2)
    (hum_new : compactUnmapLit inv lnew.toNat = lit.toNat)
    (hinv_inj : ∀ {n1 n2}, n1 < ncv → n2 < ncv →
      (inv[n1]?.getD 0#32).toNat = (inv[n2]?.getD 0#32).toNat → n1 = n2) :
    let kept' := ((arI'.drop (dst + 3)).take (new_sz + 1)).map BitVec.toNat
    (∀ j < new_sz + 1, (arI'[dst + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
    (kept'.map (· / 2)).Nodup ∧
    (∀ x ∈ kept', x / 2 < ncv ∧ (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take (i + 1)).map (· / 2)) ∧
    ∀ l ∈ olits.take (i + 1), l ∈ kept'.map (compactUnmapLit inv) ∨
      (l < 2 * old_cv ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])) := by
  intro kept'
  have hkept' :
      kept' = ((arI.drop (dst + 3)).take new_sz).map BitVec.toNat ++ [lnew.toNat] := by
    dsimp only [kept']
    have hlen_pre : (arI'.drop (dst + 3)).take new_sz = (arI.drop (dst + 3)).take new_sz := by
      refine List.ext_getElem (by simp [harI']) fun j hj _ => ?_
      simp only [List.length_take, List.length_drop, harI', List.length_set] at hj
      rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem (by simp [harI']; omega),
        ← List.getElem?_eq_getElem (by omega : dst + 3 + j < arI.length), harI',
        List.getElem?_set_ne (by omega)]
    have hdt := drop_take_succ (xs := arI') (off := dst + 3) (n := new_sz) (by simp [harI']; omega)
    rw [hdt, hlen_pre, List.map_append, List.map_singleton]
    congr 2
    have harI'_len : dst + 3 + new_sz < arI'.length := by simp [harI']; exact harI_len
    have hset : arI'[dst + 3 + new_sz]'harI'_len = lnew := by
      simp only [harI']; exact List.getElem_set_self _
    exact congrArg BitVec.toNat hset
  refine ⟨fun j hj => ?_, ?_, fun x hx => ?_, fun l hl => ?_⟩
  · by_cases hjn : j = new_sz
    · subst hjn; rw [harI', List.getElem?_set_self (by omega), Option.getD_some]; exact hlnew_lt
    · rw [harI', List.getElem?_set_ne (by omega)]; exact hjl j (by omega)
  · rw [hkept']
    refine nodup_unmap_kept (fun x hx => (hcovK x hx).1) hndK (by omega) hinv_new
      (fun hn1 hn2 heq => hinv_inj hn1 hn2 heq) ?_
    intro hmem_in
    rw [List.mem_map] at hmem_in; obtain ⟨x, hx, hxe⟩ := hmem_in
    have hxo := (hcovK x hx).2
    rw [hxe, List.mem_map] at hxo; obtain ⟨y, hy, hye⟩ := hxo
    have hnd_take : ((olits.take (i + 1)).map (· / 2)).Nodup :=
      List.Pairwise.sublist (List.Sublist.map _ (List.take_sublist _ _)) hol_nd
    rw [htake_succ, List.map_append, List.map_singleton, List.nodup_append] at hnd_take
    exact hnd_take.2.2 _ (List.mem_map_of_mem hy) _ (List.mem_singleton.mpr rfl) hye
  · rw [hkept', List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · obtain ⟨h1, h2⟩ := hcovK x hx
      refine ⟨h1, ?_⟩
      rw [htake_succ, List.map_append]; exact List.mem_append_left _ h2
    · refine ⟨by omega, ?_⟩
      rw [hinv_new, htake_succ, List.map_append, List.map_singleton]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · rw [htake_succ, List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · rcases hsubK l hl with hin | hunit
      · rw [hkept', List.map_append]; exact Or.inl (List.mem_append_left _ hin)
      · exact Or.inr hunit
    · left; rw [hkept', List.map_append, List.map_singleton]
      exact List.mem_append_right _ (List.mem_singleton.mpr hum_new.symm)

private structure InnerReasonInv (old_cv src : Nat) (hdr : BitVec 32)
    (olits : List Nat) (vals : List (BitVec 8)) (lvl rsns_orig : List (BitVec 32))
    (i new_sz : Nat) (keptU : List Nat) (forced_v other_old : BitVec 32) : Prop where
  kept_sub : ∀ nq ∈ keptU, nq ∈ olits.take i
  kept_pos : ∀ nq ∈ keptU, ¬ ((lvl[nq / 2]?.getD 0#32).toNat = 0 ∧ vals[nq]?.getD 0#8 = 0xFF#8)
  fv_none : forced_v = 0xFFFFFFFF#32 →
    ∀ l ∈ olits.take i, ∀ v < old_cv, ∀ s < 2, l = 2 * v + s →
      vals[l]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
      (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src → False
  oo_pre : (hdr &&& 0x200000#32) ≠ 0#32 → 1 ≤ new_sz → forced_v = 0xFFFFFFFF#32 →
    other_old ≠ 0xFFFFFFFF#32 ∧ other_old.toNat ∈ keptU
  fv_some : forced_v ≠ 0xFFFFFFFF#32 →
    ∃ s < 2, forced_v.toNat < old_cv ∧
      vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
      0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
      (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src ∧
      (2 * forced_v.toNat + s) ∈ keptU ∧
      (∀ nq ∈ keptU, nq = 2 * forced_v.toNat + s ∨
        (0 < (lvl[nq / 2]?.getD 0#32).toNat ∧ nq ≠ 2 * forced_v.toNat + s)) ∧
      (2 ≤ new_sz →
        other_old ≠ 0xFFFFFFFF#32 ∧ other_old.toNat ∈ keptU ∧
        other_old.toNat ≠ 2 * forced_v.toNat + s)

private theorem arena_inner_sat_no_reason {old_cv src alen : Nat}
    {inv : List (BitVec 32)} {ar_orig : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns_orig ws1 : List (BitVec 32)} {new_sz : Nat} {keptU : List Nat}
    {forced_v other_old : BitVec 32} {lit : Nat}
    (hpre_r : CompactReasonPre old_cv alen ar_orig vals lvl rsns_orig ws1)
    (hal_lt : alen < 2 ^ 31) (hsrc_lt : src < alen)
    (hlit_mem : lit ∈ arenaClauseLits ar_orig src)
    (hfail : ((lvl[lit / 2]?.getD 0#32).toNat = 0 ∧ vals[lit]?.getD 0#8 = 1#8) ∨
      ((ws1[lit / 2]?.getD 0xFFFFFFFF#32) = 0xFFFFFFFF#32 ∧
        ¬ ((lvl[lit / 2]?.getD 0#32).toNat = 0 ∧ vals[lit]?.getD 0#8 = 0xFF#8))) :
    ArenaInnerReasonPost old_cv src inv ar_orig vals lvl rsns_orig true
      new_sz keptU forced_v other_old := by
  refine ⟨fun v hv s hs hv1 hl0 hrs => False.elim ?_, fun hf => Bool.noConfusion hf⟩
  obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrs (Nat.lt_trans hsrc_lt hal_lt)
  obtain ⟨_, hws_v, _, _, _, hp_mem, hq_all, _⟩ := hpre_r v hv s hs hv1 hl0 hrs_ne hrs_bit
  rw [hrs] at hp_mem hq_all
  rcases hfail with ⟨hl0_lit, hv1_lit⟩ | ⟨hws_lit, hnskip⟩
  · by_cases heq : lit = 2 * v + s
    · subst heq; simp [show (2 * v + s) / 2 = v by omega] at hl0_lit; omega
    · have hff := (hq_all lit hlit_mem heq).1
      rw [hv1_lit] at hff; cases hff
  · by_cases heq : lit = 2 * v + s
    · subst heq; simp [show (2 * v + s) / 2 = v by omega] at hws_lit; exact hws_v hws_lit
    · obtain ⟨hq_val, hq_lvl⟩ := hq_all lit hlit_mem heq
      rcases hq_lvl with h0 | ⟨hws_ne, _⟩
      · exact hnskip ⟨h0, hq_val⟩
      · exact hws_ne hws_lit

private theorem arena_inner_reason_skip {old_cv src : Nat} {hdr : BitVec 32}
    {olits : List Nat} {vals : List (BitVec 8)} {lvl rsns_orig : List (BitVec 32)}
    {i new_sz : Nat} {keptU : List Nat} {forced_v other_old lit : BitVec 32}
    (hinv : InnerReasonInv old_cv src hdr olits vals lvl rsns_orig i new_sz keptU forced_v
      other_old)
    (htake_succ : olits.take (i + 1) = olits.take i ++ [lit.toNat])
    (_hlvl0 : (lvl[lit.toNat / 2]?.getD 0#32).toNat = 0)
    (hvalff : vals[lit.toNat]?.getD 0#8 = 0xFF#8) :
    InnerReasonInv old_cv src hdr olits vals lvl rsns_orig (i + 1) new_sz keptU
      forced_v other_old := by
  refine ⟨fun nq hnq => ?_, hinv.kept_pos, fun hfn l hl v hv s hs heq hv1 hl0 hrs => ?_,
    hinv.oo_pre, hinv.fv_some⟩
  · rw [htake_succ]; exact List.mem_append_left _ (hinv.kept_sub nq hnq)
  · rw [htake_succ, List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact hinv.fv_none hfn l hl v hv s hs heq hv1 hl0 hrs
    · rw [hvalff] at hv1; cases hv1

private theorem arena_inner_reason_keep {old_cv src alen : Nat} {hdr : BitVec 32}
    {olits : List Nat} {ar_orig : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns_orig ws1 : List (BitVec 32)} {i new_sz : Nat} {keptU : List Nat}
    {forced_v other_old lit fv' oo' : BitVec 32}
    (hinv : InnerReasonInv old_cv src hdr olits vals lvl rsns_orig i new_sz keptU forced_v
      other_old)
    (hpre_r : CompactReasonPre old_cv alen ar_orig vals lvl rsns_orig ws1)
    (hal_lt : alen < 2 ^ 31) (hsrc_lt : src < alen) (hcv_lt : old_cv < 2 ^ 30)
    (hol_eq : olits = arenaClauseLits ar_orig src)
    (hhdr_eq : hdr = ar_orig[src]?.getD 0#32)
    (hol_nd : (olits.map (· / 2)).Nodup)
    (htake_succ : olits.take (i + 1) = olits.take i ++ [lit.toNat])
    (hlit_lt : lit.toNat < 2 * old_cv)
    (hnot_skip : ¬ ((lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧ vals[lit.toNat]?.getD 0#8 = 0xFF#8))
    (hbranch : (fv', oo') =
      if (hdr &&& 0x200000#32) = 0#32 then (forced_v, other_old)
      else if vals[lit.toNat]?.getD 0#8 = 1#8 ∧
          0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat ∧
          (rsns_orig[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src
      then (lit >>> (1 : Nat), other_old) else (forced_v, lit)) :
    InnerReasonInv old_cv src hdr olits vals lvl rsns_orig (i + 1) (new_sz + 1)
      (keptU ++ [lit.toNat]) fv' oo' := by
  have hkept_sub' : ∀ nq ∈ keptU ++ [lit.toNat], nq ∈ olits.take (i + 1) := by
    intro nq hnq
    rw [htake_succ]; rw [List.mem_append, List.mem_singleton] at hnq ⊢
    rcases hnq with hnq | rfl
    · exact Or.inl (hinv.kept_sub nq hnq)
    · exact Or.inr rfl
  have hkept_pos' : ∀ nq ∈ keptU ++ [lit.toNat],
      ¬ ((lvl[nq / 2]?.getD 0#32).toNat = 0 ∧ vals[nq]?.getD 0#8 = 0xFF#8) := by
    intro nq hnq
    rw [List.mem_append, List.mem_singleton] at hnq
    rcases hnq with hnq | rfl
    · exact hinv.kept_pos nq hnq
    · exact hnot_skip
  have hlit_ne_ff : lit ≠ 0xFFFFFFFF#32 := by
    intro h; rw [h] at hlit_lt; have : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
    omega
  have hlit_lt_prev : ∀ nq ∈ keptU, nq / 2 ≠ lit.toNat / 2 := by
    intro nq hnq heq
    have hm1 := hinv.kept_sub nq hnq
    have hnd_take : ((olits.take (i + 1)).map (· / 2)).Nodup :=
      List.Pairwise.sublist (List.Sublist.map _ (List.take_sublist _ _)) hol_nd
    rw [htake_succ, List.map_append, List.map_singleton, List.nodup_append] at hnd_take
    exact hnd_take.2.2 _ (List.mem_map_of_mem hm1) _ (List.mem_singleton.mpr rfl) heq
  split at hbranch
  · rename_i hhdr0
    obtain ⟨hfv_eq, hoo_eq⟩ := Prod.mk.inj hbranch
    rw [hfv_eq, hoo_eq]
    refine ⟨hkept_sub', hkept_pos', fun hfn l hl v hv s hs heq hv1 hl0 hrs => ?_,
      fun hnz => absurd hhdr0 hnz, fun hne => ?_⟩
    · rw [htake_succ, List.mem_append, List.mem_singleton] at hl
      rcases hl with hl | rfl
      · exact hinv.fv_none hfn l hl v hv s hs heq hv1 hl0 hrs
      · obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrs (Nat.lt_trans hsrc_lt hal_lt)
        obtain ⟨_, _, _, _, hbit_hdr, _⟩ := hpre_r v hv s hs (by rwa [← heq]) hl0 hrs_ne hrs_bit
        rw [hrs] at hbit_hdr
        exact hbit_hdr (by unfold arenaHdr; rw [← hhdr_eq]; exact hhdr0)
    · obtain ⟨_, _, hf_lt, hvf, hlf, hrsf, _⟩ := hinv.fv_some hne
      obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrsf (Nat.lt_trans hsrc_lt hal_lt)
      obtain ⟨_, _, _, _, hbit_hdr, _⟩ := hpre_r forced_v.toNat hf_lt _ ‹_› hvf hlf hrs_ne hrs_bit
      rw [hrsf] at hbit_hdr
      exact absurd (by unfold arenaHdr; rw [← hhdr_eq]; exact hhdr0) hbit_hdr
  · rename_i hhdr_nz
    split at hbranch
    · rename_i hhit0
      have hhit : (hdr &&& 0x200000#32) ≠ 0#32 ∧ vals[lit.toNat]?.getD 0#8 = 1#8 ∧
          0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat ∧
          (rsns_orig[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src :=
        ⟨hhdr_nz, hhit0⟩
      obtain ⟨hfv_eq, hoo_eq⟩ := Prod.mk.inj hbranch
      rw [hfv_eq, hoo_eq]
      have hfv_not_already : forced_v = 0xFFFFFFFF#32 := Classical.byContradiction fun hne => by
        obtain ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, hmem_f, _⟩ := hinv.fv_some hne
        obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrsf (Nat.lt_trans hsrc_lt hal_lt)
        obtain ⟨_, _, _, _, _, _, hq_all, _⟩ :=
          hpre_r forced_v.toNat hf_lt sf hsf hvf hlf hrs_ne hrs_bit
        rw [hrsf, ← hol_eq] at hq_all
        have hlit_ol : lit.toNat ∈ olits := by
          have hmem_t : lit.toNat ∈ olits.take (i + 1) := by rw [htake_succ]; simp
          exact List.mem_of_mem_take hmem_t
        have hne_q : lit.toNat ≠ 2 * forced_v.toNat + sf := by
          have := hlit_lt_prev (2 * forced_v.toNat + sf) hmem_f
          intro heq; apply this; omega
        have hff := (hq_all lit.toNat hlit_ol hne_q).1
        rw [hhit.2.1] at hff; cases hff
      have hshr_ne : (lit >>> (1 : Nat)) ≠ 0xFFFFFFFF#32 := by
        intro h; have h1 : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := bv32_shr1_toNat lit
        rw [h] at h1; have : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
        omega
      have hshr_nat : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := bv32_shr1_toNat lit
      obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hhit.2.2.2 (Nat.lt_trans hsrc_lt hal_lt)
      have hmod_lt : lit.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
      have h2m : 2 * (lit.toNat / 2) + lit.toNat % 2 = lit.toNat := by omega
      obtain ⟨_, _, _, _, _, _, hq_all, _⟩ := hpre_r (lit.toNat / 2) (by omega) (lit.toNat % 2)
        hmod_lt (by rw [h2m]; exact hhit.2.1) hhit.2.2.1 hrs_ne hrs_bit
      rw [hhit.2.2.2, ← hol_eq] at hq_all
      refine ⟨hkept_sub', hkept_pos', fun h => absurd h hshr_ne, fun _ _ h => absurd h hshr_ne,
        fun _ => ?_⟩
      refine ⟨lit.toNat % 2, hmod_lt, by omega, by rw [hshr_nat, h2m]; exact hhit.2.1,
        by rw [hshr_nat]; exact hhit.2.2.1, by rw [hshr_nat]; exact hhit.2.2.2,
        by rw [hshr_nat, h2m]; simp, fun nq hnq => ?_, fun h2 => ?_⟩
      · rw [List.mem_append, List.mem_singleton] at hnq
        rcases hnq with hnq | rfl
        · have hnq_ne : nq ≠ lit.toNat := by
            intro heq; apply hlit_lt_prev nq hnq; omega
          have hnq_ol : nq ∈ olits := List.mem_of_mem_take (hinv.kept_sub nq hnq)
          have hff := (hq_all nq hnq_ol (by omega)).1
          have hpos_nq : 0 < (lvl[nq / 2]?.getD 0#32).toNat :=
            Classical.byContradiction fun hz => (hinv.kept_pos nq hnq) ⟨by omega, hff⟩
          right; rw [hshr_nat, h2m]; exact ⟨hpos_nq, hnq_ne⟩
        · left; rw [hshr_nat, h2m]
      · obtain ⟨ho_ne, ho_mem⟩ := hinv.oo_pre hhit.1 (by omega) hfv_not_already
        have ho_ne_l : other_old.toNat ≠ lit.toNat := by
          intro heq; apply hlit_lt_prev other_old.toNat ho_mem; omega
        refine ⟨ho_ne, List.mem_append_left _ ho_mem, ?_⟩
        rw [hshr_nat, h2m]; exact ho_ne_l
    · rename_i hnhit
      obtain ⟨hfv_eq, hoo_eq⟩ := Prod.mk.inj hbranch
      rw [hfv_eq, hoo_eq]
      refine ⟨hkept_sub', hkept_pos', fun hfn l hl v hv s hs heq hv1 hl0 hrs => ?_,
        fun _ _ _ => ⟨hlit_ne_ff, by simp⟩, fun hne => ?_⟩
      · rw [htake_succ, List.mem_append, List.mem_singleton] at hl
        rcases hl with hl | rfl
        · exact hinv.fv_none hfn l hl v hv s hs heq hv1 hl0 hrs
        · obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrs (Nat.lt_trans hsrc_lt hal_lt)
          obtain ⟨_, _, _, _, hbit_hdr, _⟩ := hpre_r v hv s hs (by rwa [← heq]) hl0 hrs_ne hrs_bit
          rw [hrs] at hbit_hdr
          have hv_eq : lit.toNat / 2 = v := by omega
          exact hnhit ⟨hv1, by rwa [hv_eq], by rwa [hv_eq]⟩
      · obtain ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, hmem_f, hrest_f, _⟩ := hinv.fv_some hne
        obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrsf (Nat.lt_trans hsrc_lt hal_lt)
        obtain ⟨_, _, _, _, _, _, hq_all, _⟩ :=
          hpre_r forced_v.toNat hf_lt sf hsf hvf hlf hrs_ne hrs_bit
        rw [hrsf, ← hol_eq] at hq_all
        have hlit_ol : lit.toNat ∈ olits := by
          have hmem_t : lit.toNat ∈ olits.take (i + 1) := by rw [htake_succ]; simp
          exact List.mem_of_mem_take hmem_t
        have hlit_ne_f : lit.toNat ≠ 2 * forced_v.toNat + sf := by
          have := hlit_lt_prev (2 * forced_v.toNat + sf) hmem_f
          intro heq; apply this; omega
        have hff := (hq_all lit.toNat hlit_ol hlit_ne_f).1
        have hpos_lit : 0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat :=
          Classical.byContradiction fun hz => hnot_skip ⟨by omega, hff⟩
        refine ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, List.mem_append_left _ hmem_f, fun nq hnq => ?_,
          fun _ => ⟨hlit_ne_ff, by simp, hlit_ne_f⟩⟩
        rw [List.mem_append, List.mem_singleton] at hnq
        rcases hnq with hnq | rfl
        · exact hrest_f nq hnq
        · exact Or.inr ⟨hpos_lit, hlit_ne_f⟩

private theorem arena_inner_reason_exit {old_cv src alen : Nat} {hdr : BitVec 32}
    {inv : List (BitVec 32)} {ar_orig : List (BitVec 32)} {olits : List Nat}
    {vals : List (BitVec 8)} {lvl rsns_orig ws1 : List (BitVec 32)} {F_cur : List (List Nat)}
    {old_sz new_sz : Nat} {keptU : List Nat} {forced_v other_old : BitVec 32}
    (hinv : InnerReasonInv old_cv src hdr olits vals lvl rsns_orig old_sz new_sz keptU
      forced_v other_old)
    (hpre_r : CompactReasonPre old_cv alen ar_orig vals lvl rsns_orig ws1)
    (hal_lt : alen < 2 ^ 31) (hsrc_lt : src < alen)
    (hol_eq : olits = arenaClauseLits ar_orig src)
    (hol_len : olits.length = old_sz) (hol_nd : (olits.map (· / 2)).Nodup)
    (hlen_kept : keptU.length = new_sz)
    (hsubK : ∀ l ∈ olits, l ∈ keptU ∨
      (l < 2 * old_cv ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))) :
    ArenaInnerReasonPost old_cv src inv ar_orig vals lvl rsns_orig false new_sz keptU
      forced_v other_old := by
  have htake_all : olits.take old_sz = olits := by rw [← hol_len]; exact List.take_length
  have htwo_pos : ∀ {v s}, v < old_cv → s < 2 → vals[2 * v + s]?.getD 0#8 = 1#8 →
      0 < (lvl[v]?.getD 0#32).toNat → (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src →
      2 ≤ new_sz ∧ forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat := by
    intro v s hv hs hv1 hl0 hrs
    obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrs (Nat.lt_trans hsrc_lt hal_lt)
    obtain ⟨_, _, _, _, _, hp_mem, hq_all, hcnt⟩ := hpre_r v hv s hs hv1 hl0 hrs_ne hrs_bit
    rw [hrs, ← hol_eq] at hp_mem hq_all hcnt
    have hfn_ne : forced_v ≠ 0xFFFFFFFF#32 := fun hff =>
      hinv.fv_none hff (2 * v + s) (by rwa [htake_all]) v hv s hs rfl hv1 hl0 hrs
    obtain ⟨sf, hsf, _, hvf, _, _, hmem_f, _⟩ := hinv.fv_some hfn_ne
    have hf_in_ol : 2 * forced_v.toNat + sf ∈ olits := by
      have := hinv.kept_sub _ hmem_f; rwa [htake_all] at this
    have hv_eq : v = forced_v.toNat := Classical.byContradiction fun hne => by
      have hp_ne : 2 * forced_v.toNat + sf ≠ 2 * v + s := by omega
      have hff := (hq_all _ hf_in_ol hp_ne).1
      rw [hvf] at hff; cases hff
    have hnd_ol : olits.Nodup := by
      have go : ∀ l : List Nat, (l.map (· / 2)).Nodup → l.Nodup := fun l hl => by
        induction l with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
          rw [List.map_cons, List.nodup_cons] at hl
          exact List.nodup_cons.mpr ⟨fun hx => hl.1 (List.mem_map_of_mem hx), ih hl.2⟩
      exact go olits hol_nd
    let pfilt := olits.filter (fun q => decide (0 < (lvl[q / 2]?.getD 0#32).toNat))
    have hpfilt_nd : pfilt.Nodup := hnd_ol.filter _
    have hpfilt_len : 2 ≤ pfilt.length := by
      have hcf : ∀ (p : Nat → Bool) (l : List Nat), l.countP p = (l.filter p).length :=
        fun p l => by
          induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.countP_cons, List.filter_cons]; cases p x <;> simp [ih]
      dsimp only [pfilt]; rw [← hcf]; exact hcnt
    have h2_kept : 2 ≤ keptU.length := by
      match hp_eq : pfilt with
      | [] => simp at hpfilt_len
      | [_] => simp at hpfilt_len
      | a :: b :: t =>
        rw [List.nodup_cons] at hpfilt_nd
        have ha_filt : a ∈ pfilt := hp_eq ▸ List.mem_cons_self
        have ha_ol : a ∈ olits := (List.mem_filter.mp ha_filt).1
        have ha_pos : 0 < (lvl[a / 2]?.getD 0#32).toNat :=
          of_decide_eq_true (List.mem_filter.mp ha_filt).2
        have hb_filt : b ∈ pfilt := hp_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self
        have hb_ol : b ∈ olits := (List.mem_filter.mp hb_filt).1
        have hb_pos : 0 < (lvl[b / 2]?.getD 0#32).toNat :=
          of_decide_eq_true (List.mem_filter.mp hb_filt).2
        have ha_k : a ∈ keptU := by
          rcases hsubK a ha_ol with h | ⟨_, hz, _⟩
          · exact h
          · omega
        have hb_k : b ∈ keptU := by
          rcases hsubK b hb_ol with h | ⟨_, hz, _⟩
          · exact h
          · omega
        have hab : a ≠ b := fun h => hpfilt_nd.1 (h ▸ List.mem_cons_self)
        cases keptU with
        | nil => cases ha_k
        | cons x xs =>
          cases xs with
          | nil =>
            simp at ha_k hb_k
            exact absurd (ha_k.trans hb_k.symm) hab
          | cons _ _ => simp
    exact ⟨hlen_kept ▸ h2_kept, hfn_ne, hv_eq⟩
  refine ⟨fun v hv s hs hv1 hl0 hrs => ⟨rfl, htwo_pos hv hs hv1 hl0 hrs⟩, fun _ hfn => ?_⟩
  obtain ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, hmem_f, hrest_f, hoo_f⟩ := hinv.fv_some hfn
  refine ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, fun h2 => ?_, hmem_f, fun nq hnq => ?_⟩
  · obtain ⟨ho_ne, ho_mem, ho_nep⟩ := hoo_f (by omega)
    have ho_ol : other_old.toNat ∈ olits := by
      have := hinv.kept_sub _ ho_mem; rwa [htake_all] at this
    have ho_pos : 0 < (lvl[other_old.toNat / 2]?.getD 0#32).toNat := by
      rcases hrest_f _ ho_mem with heq | ⟨hp, _⟩
      · exact absurd heq ho_nep
      · exact hp
    exact ⟨ho_ne, hol_eq ▸ ho_ol, ho_nep, ho_pos, ho_mem, hmem_f⟩
  · have hnq_ol : nq ∈ olits := by have := hinv.kept_sub nq hnq; rwa [htake_all] at this
    exact ⟨hol_eq ▸ hnq_ol, hrest_f nq hnq⟩

private def ArenaInnerInv (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (F_cur : List (List Nat)) (ncv : Nat) (hp : BitVec 64) (h : FullHdr)
    (old_cv src dst : BitVec 64) (inv lvl rsns_orig rsnsL ws1 wvecL wstkL ll wsL arL :
      List (BitVec 32)) (vals : List (BitVec 8)) (wlL wuL nbL oomL : BitVec 64)
    (R : Mem 64 → Prop) (old_sz hdr : BitVec 32) (olits : List Nat)
    (new_sz forced_v other_old i : BitVec 32) (mI : Mem 64) : Prop :=
  i.toNat ≤ old_sz.toNat ∧ new_sz.toNat ≤ i.toNat ∧
  ∃ arI : List (BitVec 32), arI.length = h.arena_cap.toNat ∧
    (∀ k, (k < dst.toNat ∨ dst.toNat + 3 + new_sz.toNat ≤ k) →
      k < h.arena_len.toNat → arI[k]? = arL[k]?) ∧
    (let kept := ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat
     (∀ j < new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
     (kept.map (· / 2)).Nodup ∧
     (∀ x ∈ kept, x / 2 < ncv ∧
       (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take i.toNat).map (· / 2)) ∧
     (∀ l ∈ olits.take i.toNat, l ∈ kept.map (compactUnmapLit inv) ∨
       (l < 2 * old_cv.toNat ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
         (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))) ∧
     InnerReasonInv old_cv.toNat src.toNat hdr olits vals lvl rsns_orig i.toNat
       new_sz.toNat (kept.map (compactUnmapLit inv)) forced_v other_old) ∧
    (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      Ws.At (arenaLens h) (arenaArrVals arI vals lvl rsnsL ws1 wvecL wstkL ll wsL) ⋆
      F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI

private theorem arena_inner_kept_branch {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {Js_3 : Cont [.bool, i32, i32, i32, i32]}
    {F_cur : List (List Nat)} {ncv : Nat} {hp : BitVec 64} {h : FullHdr}
    {old_cv src dst : BitVec 64}
    {inv lvl rsns_orig rsnsL ws1 wvecL wstkL ll wsL arL ar_orig arI : List (BitVec 32)}
    {vals : List (BitVec 8)} {wlL wuL nbL oomL : BitVec 64} {R : Mem 64 → Prop}
    {old_sz hdr new_sz forced_v other_old i lit ld_8 ld_9 : BitVec 32}
    {ld_7 : BitVec 8} {olits : List Nat} {mI : Mem 64} {nv : Nat}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound)
    (hcv_le : old_cv.toNat ≤ h.max_vars.toNat) (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (harI_len : arI.length = h.arena_cap.toNat)
    (hrsns_len : rsnsL.length = h.max_vars.toNat)
    (hbij : CompactBijOk old_cv.toNat ncv vals ws1 inv)
    (hdom : ∀ l < 2 * old_cv.toNat,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8)
    (hd_le : dst.toNat ≤ src.toNat) (hfit_src : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hol_eq : olits = arenaClauseLits ar_orig src.toNat)
    (hhdr_eq : hdr = ar_orig[src.toNat]?.getD 0#32) (hol_nd : (olits.map (· / 2)).Nodup)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL dst.toNat)
    (hpre_r : CompactReasonPre old_cv.toNat h.arena_len.toNat ar_orig vals lvl rsns_orig ws1)
    (hr_invL : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arL vals lvl rsns_orig rsnsL ws1)
    (hi_lt : i.toNat < old_sz.toNat) (hns_le : new_sz.toNat ≤ i.toNat)
    (hlit_lt_cv : lit.toNat < 2 * old_cv.toNat)
    (htake_succ : olits.take (i.toNat + 1) = olits.take i.toNat ++ [lit.toNat])
    (hnv : nv < ncv) (hi_l : inv[nv]? = some (BitVec.ofNat 32 (lit.toNat / 2)))
    (hld7 : ld_7 = vals[lit.toNat]?.getD 0#8)
    (hld8 : ld_8 = lvl[lit.toNat / 2]?.getD 0#32)
    (hld9 : ld_9 = BitVec.ofNat 32 nv)
    (hnot_skip : ¬ ((lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧ vals[lit.toNat]?.getD 0#8 = 0xFF#8))
    (hpresI : ∀ k, (k < dst.toNat ∨ dst.toNat + 3 + new_sz.toNat ≤ k) →
      k < h.arena_len.toNat → arI[k]? = arL[k]?)
    (hjl : ∀ j < new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv)
    (hndK : ((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
      (· / 2)).Nodup)
    (hcovK : ∀ x ∈ ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat,
      x / 2 < ncv ∧ (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take i.toNat).map (· / 2))
    (hsubK : ∀ l ∈ olits.take i.toNat,
      l ∈ (((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
        (compactUnmapLit inv) ∨
      (l < 2 * old_cv.toNat ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])))
    (hri : InnerReasonInv old_cv.toNat src.toNat hdr olits vals lvl rsns_orig i.toNat
      new_sz.toNat
      ((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
        (compactUnmapLit inv))
      forced_v other_old)
    (hmI : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      Ws.At (arenaLens h) (arenaArrVals arI vals lvl rsnsL ws1 wvecL wstkL ll wsL) ⋆
      F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI)
    (hJs3 : ∀ (xs : Tup Val [.bool, i32, i32, i32, i32]) (mJ : Mem 64),
      (xs.2.2.2.2.1 = i ∧
        ArenaInnerInv F F_cur ncv hp h old_cv src dst inv lvl rsns_orig rsnsL ws1 wvecL
          wstkL ll wsL arL vals wlL wuL nbL oomL R old_sz hdr olits
          xs.2.1 xs.2.2.1 xs.2.2.2.1 (i + 1#32) mJ) →
      Js_3 xs mJ) :
    wp Γ Q X
      (arenaInnerKeptSub h.arena h.reason src dst hdr new_sz forced_v other_old i lit
        (Js_3, ()) ld_7 ld_8 ld_9) mI := by
  have hmx := hmax_lt; have hac := hcap_lt
  unfold dimacsBound at hmx hac
  have hal_lt : h.arena_len.toNat < 2 ^ 31 := by omega
  have hsrc_lt : src.toNat < h.arena_len.toNat := by omega
  have hcv_lt : old_cv.toNat < 2 ^ 30 := by omega
  have hncv_le : ncv ≤ old_cv.toNat := hbij.ncv_le
  have hpack := bv32_lit_pack (show nv < 2 ^ 30 by omega) lit
  let lnew : BitVec 32 := (BitVec.ofNat 32 nv <<< 1#32) ||| (lit &&& 1#32)
  have hns1_eq : (new_sz + 1#32).toNat = new_sz.toNat + 1 := by c0_grind
  have hi1_val : (i + 1#32).toNat = i.toNat + 1 := by c0_grind
  have hd_eq : (dst + 3#64 + new_sz.setWidth 64).toNat = dst.toNat + 3 + new_sz.toNat := by
    c0_grind
  have hd_lt : dst.toNat + 3 + new_sz.toNat < arI.length := by omega
  let arI' := arI.set (dst.toNat + 3 + new_sz.toNat) lnew
  let keptU := (((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
    (compactUnmapLit inv)
  have hkeep_fn := fun fv' oo' hbr =>
    arena_inner_reason_keep (fv' := fv') (oo' := oo') hri hpre_r hal_lt hsrc_lt hcv_lt hol_eq
      hhdr_eq hol_nd htake_succ hlit_lt_cv hnot_skip hbr
  have hdom_l := hdom lit.toNat hlit_lt_cv
  have hlit_rsns : lit.toNat / 2 < rsnsL.length := by omega
  have hlit_s1_eq : ((lit >>> (1 : Nat)).setWidth 64).toNat = lit.toNat / 2 := by c0_grind
  have hd_lt_n : (dst + 3#64 + new_sz.setWidth 64).toNat < arI.length := by omega
  have hd_m4 : ((dst + 3#64 + new_sz.setWidth 64) * 4#64).toNat / 4 < arI.length := by
    rw [Common.bv64_mul4_div4 (by omega)]; omega
  have hlit_s1_m4 : ((lit >>> (1 : Nat)).setWidth 64 * 4#64).toNat / 4 < rsnsL.length := by
    rw [Common.bv64_mul4_div4 (by omega)]; omega
  have h_rsns_eq : ∀ {a b} (ha : a < rsnsL.length) (hb : b < rsnsL.length),
      a = b → rsnsL[a]'ha = rsnsL[b]'hb := by rintro _ _ _ _ rfl; rfl
  unfold arenaInnerKeptSub
  sym =>
    fjoin_same (fun (fv', oo', ()) =>
      InnerReasonInv old_cv.toNat src.toNat hdr olits vals lvl rsns_orig
        (i.toNat + 1) (new_sz.toNat + 1) (keptU ++ [lit.toNat]) fv' oo')
    · ftactic =>
        rename_i _ hri'
        focus_arr .arena at hmI
        fbox_ctx hctx := [hbij, hpreL, hpre_r, hr_invL, hri']
        sym =>
          fsteps
          ftactic =>
            rename_i pk pk_h _ hm'
            subst pk_h
            funbox_ctx hctx => [hbij, hpreL, hpre_r, hr_invL, hri']
            try simp only [hd_eq] at hm'
            try simp only [hld9] at hm'
            unfocus_arr at hm'
            have hlnew_eq : (BitVec.ofNat 32 nv <<< (1 : Nat)) ||| (lit &&& 1#32) = lnew := rfl
            erw [hlnew_eq] at hm'
            have hinv_new : (inv[lnew.toNat / 2]?.getD 0#32).toNat = lit.toNat / 2 := by
              have : lnew.toNat / 2 = nv := by rw [hpack]; omega
              rw [this, hi_l, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hum_new : compactUnmapLit inv lnew.toNat = lit.toNat := by
              have h1 := compactUnmapLit_pair (inv := inv) (nv := nv) (ov := lit.toNat / 2)
                (p := lit.toNat % 2)
                (by rw [hi_l, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
                (Nat.mod_lt _ (by decide))
              rw [hpack, h1]; omega
            have hkept_eq' :
                ((((arI'.drop (dst.toNat + 3)).take (new_sz.toNat + 1)).map BitVec.toNat).map
                  (compactUnmapLit inv)) = keptU ++ [lit.toNat] := by
              have hlen_pre : (arI'.drop (dst.toNat + 3)).take new_sz.toNat =
                  (arI.drop (dst.toNat + 3)).take new_sz.toNat := by
                refine List.ext_getElem (by simp [arI']) fun j hj _ => ?_
                simp only [List.length_take, List.length_drop, arI', List.length_set] at hj
                rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
                apply Option.some.inj
                rw [← List.getElem?_eq_getElem (by simp [arI']; omega),
                  ← List.getElem?_eq_getElem (by omega : dst.toNat + 3 + j < arI.length),
                  List.getElem?_set_ne (by omega)]
              rw [drop_take_succ (xs := arI') (off := dst.toNat + 3) (n := new_sz.toNat)
                (by simp [arI']; omega), hlen_pre]
              have hset : arI'[dst.toNat + 3 + new_sz.toNat]'(by simp [arI']; exact hd_lt) =
                  lnew := List.getElem_set_self _
              simp [keptU, hset, hum_new]
            have hpost := arena_inner_post_step hd_lt rfl hol_nd htake_succ hjl hndK hcovK hsubK
              (by rw [hpack]; omega) hinv_new hum_new
              (fun h1 h2 heq => compactBijOk_inv_inj hbij h1 h2 heq)
            refine ⟨rfl, by rw [hi1_val]; omega, by erw [hns1_eq, hi1_val]; omega,
              arI', by simp [arI', harI_len], fun k hk hk_al => ?_, ?_, ?_⟩
            · rw [List.getElem?_set_ne (by erw [hns1_eq] at hk; omega)]
              exact hpresI k (hk.elim Or.inl fun h2 => Or.inr (by
                erw [hns1_eq] at h2; omega)) hk_al
            · erw [hns1_eq, hi1_val]
              refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2, ?_⟩
              rw [hkept_eq']; exact hri'
            · exact sep_cast hm' (by dsimp only [FullHdr.At, arI']; ac_rfl)
    · ftactic =>
        rename_i _ hJs
        focus_arr .reason at hmI
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hhdr_nz : (hdr &&& 0x200000#32) ≠ 0#32 := hc
              have hhdr_f : ((hdr &&& 0x200000#32) = 0#32) = False := eq_false hhdr_nz
              sym =>
                fjoin_same (fun (fv', oo', ()) =>
                  InnerReasonInv old_cv.toNat src.toNat hdr olits vals lvl rsns_orig
                    (i.toNat + 1) (new_sz.toNat + 1) (keptU ++ [lit.toNat]) fv' oo')
                · ftactic => assumption
                · fsteps_nogrp
                  · ftactic =>
                      rename_i hsgt hpos_hc
                      have hpos_v : vals[lit.toNat]?.getD 0#8 = 1#8 :=
                        (bv8_sext32_sgt0_iff hdom_l).mp (hld7 ▸ hsgt)
                      have hpos_l : 0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat := hld8 ▸ hpos_hc
                      have hrl : (rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat := by
                        rw [List.getElem?_eq_getElem hlit_rsns, Option.getD_some]
                        have heq := congrArg BitVec.toNat hc
                        erw [← h_rsns_eq _ hlit_rsns (bv32_shr1_toNat lit)]
                        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at heq
                        exact heq
                      have hrs_eq := (compactArenaReasonsInv_rsns_eq_src hr_invL hpreL hsrc_lt
                        hal_lt hd_le (v := lit.toNat / 2) (s := lit.toNat % 2)
                        (by omega) (Nat.mod_lt _ (by decide))
                        (by rw [show 2 * (lit.toNat / 2) + lit.toNat % 2 = lit.toNat by omega]
                            exact hpos_v)
                        hpos_l).mp hrl
                      refine hkeep_fn (lit >>> (1 : Nat)) other_old ?_
                      simp only [hhdr_f, hpos_v, hpos_l, hrs_eq, and_self, ↓reduceIte]
                  · ftactic =>
                      rename_i hsgt hpos_hc
                      have hpos_v : vals[lit.toNat]?.getD 0#8 = 1#8 :=
                        (bv8_sext32_sgt0_iff hdom_l).mp (hld7 ▸ hsgt)
                      have hpos_l : 0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat := hld8 ▸ hpos_hc
                      have hrl : (rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ src.toNat := by
                        rw [List.getElem?_eq_getElem hlit_rsns, Option.getD_some]
                        intro heq; apply hc
                        have heq64 : (rsnsL[lit.toNat / 2]'hlit_rsns).setWidth 64 = src := by
                          apply BitVec.eq_of_toNat_eq
                          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact heq
                        erw [h_rsns_eq _ hlit_rsns (bv32_shr1_toNat lit)]; exact heq64
                      have hrs_ne :
                          (rsns_orig[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ src.toNat :=
                        fun h => hrl ((compactArenaReasonsInv_rsns_eq_src hr_invL hpreL
                          hsrc_lt hal_lt hd_le (v := lit.toNat / 2) (s := lit.toNat % 2)
                          (by omega) (Nat.mod_lt _ (by decide))
                          (by rw [show 2 * (lit.toNat / 2) + lit.toNat % 2 = lit.toNat by omega]
                              exact hpos_v)
                          hpos_l).mpr h)
                      refine hkeep_fn forced_v lit ?_
                      simp only [hhdr_f, hrs_ne, and_false, ↓reduceIte]
                  · ftactic =>
                      have hnl : ¬ 0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat := hld8 ▸ hc
                      refine hkeep_fn forced_v lit ?_
                      simp only [hhdr_f, hnl, and_false, false_and, ↓reduceIte]
                  · ftactic =>
                      have hnv0 : vals[lit.toNat]?.getD 0#8 ≠ 1#8 := fun hv1 => by
                        have h1 := (bv8_sext32_sgt0_iff hdom_l).mpr hv1
                        rw [← hld7, hc] at h1; cases h1
                      refine hkeep_fn forced_v lit ?_
                      simp only [hhdr_f, hnv0, false_and, ↓reduceIte]
          · ftactic =>
              have hhdr0 : (hdr &&& 0x200000#32) = 0#32 := hc
              refine hkeep_fn forced_v other_old ?_
              simp only [hhdr0, ↓reduceIte]

/-- Framed WP proof for literal remapping & satisfied/falsified filtering (`arenaInnerExpr`). -/
public theorem kissat_compact_arena_inner {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {Ji : Cont [.bool, i32, i32, i32, i32]} {F_cur : List (List Nat)} {ncv : Nat}
    {hp : BitVec 64} {h : FullHdr} {old_cv nlits src dst : BitVec 64}
    {inv lvl rsns_orig rsnsL ws1 wvecL wstkL ll wsL arL ar_orig : List (BitVec 32)}
    {vals : List (BitVec 8)} {wlL wuL nbL oomL : BitVec 64} {R : Mem 64 → Prop}
    {old_sz hdr : BitVec 32} {olits : List Nat} {mL : Mem 64}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound) (hcv_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (harL_len : arL.length = h.arena_cap.toNat) (_har0_len : ar_orig.length = h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat)
    (hlvl_len : lvl.length = h.max_vars.toNat)
    (hrsns_len : rsnsL.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat) (hnlits : nlits.toNat = 2 * old_cv.toNat)
    (hbij : CompactBijOk old_cv.toNat ncv vals ws1 inv)
    (hdom : ∀ l < 2 * old_cv.toNat,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8)
    (hfent : ∀ l < 2 * old_cv.toNat, (lvl[l / 2]?.getD 0#32).toNat = 0 →
      vals[l]?.getD 0#8 = 0xFF#8 → (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    (hd_le : dst.toNat ≤ src.toNat)
    (hfit_src : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hol_eq : olits = arenaClauseLits ar_orig src.toNat)
    (hhdr_eq : hdr = ar_orig[src.toNat]?.getD 0#32)
    (hol_len : olits.length = old_sz.toNat)
    (hol_mem : ∀ j < old_sz.toNat,
      olits[j]? = (ar_orig[src.toNat + 3 + j]?).map BitVec.toNat)
    (hol_lt : ∀ l ∈ olits, l < 2 * old_cv.toNat)
    (hol_nd : (olits.map (· / 2)).Nodup)
    (hent_ol : (cnfOfClauses F_cur).EntailsClause (cnfClause olits))
    (har_tail_inner : ∀ j, src.toNat + 3 ≤ j → j < src.toNat + 3 + old_sz.toNat →
      arL[j]? = ar_orig[j]?)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL dst.toNat)
    (hpre_r : CompactReasonPre old_cv.toNat h.arena_len.toNat ar_orig vals lvl rsns_orig ws1)
    (hr_invL : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arL vals lvl rsns_orig rsnsL ws1)
    (hmL : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      array (t := i32) h.arena arL ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsnsL ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
      array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.last_learned ll ⋆
      array (t := i32) h.wsort wsL ⋆ F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mL)
    (hJi : ∀ (xs : Tup Val [.bool, i32, i32, i32, i32]) (mI : Mem 64),
      (xs.2.1.toNat ≤ old_sz.toNat ∧
        ∃ arI : List (BitVec 32), arI.length = h.arena_cap.toNat ∧
          (∀ k, (k < dst.toNat ∨ dst.toNat + 3 + xs.2.1.toNat ≤ k) →
            k < h.arena_len.toNat → arI[k]? = arL[k]?) ∧
          (xs.1 = false →
            let kept := ((arI.drop (dst.toNat + 3)).take xs.2.1.toNat).map BitVec.toNat
            (∀ j < xs.2.1.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
            (kept.map (· / 2)).Nodup ∧
            (cnfOfClauses F_cur).EntailsClause
              (cnfClause (kept.map (compactUnmapLit inv)))) ∧
          ArenaInnerReasonPost old_cv.toNat src.toNat inv ar_orig vals lvl rsns_orig
            xs.1 xs.2.1.toNat
            ((((arI.drop (dst.toNat + 3)).take xs.2.1.toNat).map BitVec.toNat).map
              (compactUnmapLit inv))
            xs.2.2.1 xs.2.2.2.1 ∧
          (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
            array (t := i32) h.arena arI ⋆ array (t := i8) h.values vals ⋆
            array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsnsL ⋆
            array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
            array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.last_learned ll ⋆
            array (t := i32) h.wsort wsL ⋆ F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI) →
      Ji xs mI) :
    wp Γ Q X
      (arenaInnerExpr Val Cont src dst nlits h.arena h.values h.level h.reason h.work_stk1
        old_sz hdr Ji) mL := by
  have hmx := hmax_lt; have hac := hcap_lt
  unfold dimacsBound at hmx hac
  have hal_lt : h.arena_len.toNat < 2 ^ 31 := by omega
  have hsrc_lt : src.toNat < h.arena_len.toNat := by omega
  have hmL_ws : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      Ws.At (arenaLens h) (arenaArrVals arL vals lvl rsnsL ws1 wvecL wstkL ll wsL) ⋆
      F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mL := by
    rw [ws_eq_arenaArrSet wlL wuL nbL oomL, arenaArrSet_loopHdr]
    exact sep_cast hmL (by ac_rfl)
  have hws_to_9 : ∀ {arI mI},
      (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
        Ws.At (arenaLens h) (arenaArrVals arI vals lvl rsnsL ws1 wvecL wstkL ll wsL) ⋆
        F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI →
      (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
        array (t := i32) h.arena arI ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsnsL ⋆
        array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
        array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.last_learned ll ⋆
        array (t := i32) h.wsort wsL ⋆ F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI := by
    intro arI mI hm
    rw [ws_eq_arenaArrSet wlL wuL nbL oomL, arenaArrSet_loopHdr] at hm
    dsimp only [FullHdr.At] at hm ⊢
    exact sep_cast hm (by ac_rfl)
  unfold arenaInnerExpr arenaInnerSub
  sym =>
    floop_inv
      (inv := fun (new_sz, forced_v, other_old, i, ()) mI =>
        ArenaInnerInv F F_cur ncv hp h old_cv src dst inv lvl rsns_orig rsnsL ws1 wvecL
          wstkL ll wsL arL vals wlL wuL nbL oomL R old_sz hdr olits
          new_sz forced_v other_old i mI)
      (μ := fun (_, _, _, i, ()) => old_sz.toNat - i.toNat)
    · fjump
      ftactic =>
        refine ⟨Nat.zero_le _, Nat.zero_le _, arL, harL_len, fun _ _ _ => rfl, ?_, hmL_ws⟩
        refine ⟨fun j hj => absurd hj (Nat.not_lt_zero j),
          (by simp), (by simp), (by simp), ?_⟩
        exact ⟨(by simp), (by simp), (by simp),
          fun _ h1 => absurd h1 (by decide), fun h => absurd rfl h⟩
    · ftactic =>
        rename_i Ji' mI hInv hLoopI
        obtain ⟨hi_le, hns_le, arI, harI_len, hpresI, hsatI, hmI⟩ := hInv
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_lt : i.toNat < old_sz.toNat := hc
              have hsi_eq : (src + 3#64 + i.setWidth 64).toNat = src.toNat + 3 + i.toNat := by
                c0_grind
              have hsi_lt : src.toNat + 3 + i.toNat < arI.length := by omega
              have hsi_m4 : ((src + 3#64 + i.setWidth 64) * 4#64).toNat / 4 < arI.length := by
                rw [Common.bv64_mul4_div4 (by omega)]; omega
              have hsi_ar : arI[src.toNat + 3 + i.toNat]? = ar_orig[src.toNat + 3 + i.toNat]? :=
                (hpresI _ (Or.inr (by omega)) (by omega)).trans
                  (har_tail_inner _ (by omega) (by omega))
              let lit := arI[src.toNat + 3 + i.toNat]'hsi_lt
              have hlit_n : arI[(src + 3#64 + i.setWidth 64).toNat]'(by
                  rw [hsi_eq]; exact hsi_lt) = lit := by congr 1
              have hlit_eq_ol : olits[i.toNat]? = some lit.toNat := by
                have hm' := hol_mem i.toNat hi_lt
                rwa [← hsi_ar, List.getElem?_eq_getElem hsi_lt, Option.map_some] at hm'
              have hlit_mem : lit.toNat ∈ olits := List.mem_of_getElem? hlit_eq_ol
              have hlit_lt_cv : lit.toNat < 2 * old_cv.toNat := hol_lt lit.toNat hlit_mem
              have htake_succ : olits.take (i.toNat + 1) = olits.take i.toNat ++ [lit.toNat] := by
                rw [List.take_add_one, hlit_eq_ol, Option.toList_some]
              have hi1_val : (i + 1#32).toNat = i.toNat + 1 := by c0_grind
              have hlit_vals : lit.toNat < vals.length := by omega
              have hlit_lvl : lit.toNat / 2 < lvl.length := by omega
              have hlit_ws1 : lit.toNat / 2 < ws1.length := by omega
              have hlit_s1_m4_l :
                  ((lit >>> (1 : Nat)).setWidth 64 * 4#64).toNat / 4 < lvl.length := by
                rw [Common.bv64_mul4_div4 (by c0_grind)]; c0_grind
              have hlit_s1_m4_w :
                  ((lit >>> (1 : Nat)).setWidth 64 * 4#64).toNat / 4 < ws1.length := by
                rw [Common.bv64_mul4_div4 (by c0_grind)]; c0_grind
              have hmI_ws := hmI
              focus_arr [.arena, .values, .level, .work_stk1] at hmI
              sym =>
                fsteps_nogrp
                fjoin (fun (_b, nsz', fv', oo', ii', ()) mJ =>
                  ii' = i ∧
                    ArenaInnerInv F F_cur ncv hp h old_cv src dst inv lvl rsns_orig rsnsL ws1
                      wvecL wstkL ll wsL arL vals wlL wuL nbL oomL R old_sz hdr olits
                      nsz' fv' oo' (i + 1#32) mJ)
                · ftactic =>
                    rename_i _ _ hii' hinv'
                    subst hii'
                    sym =>
                      fsteps_nogrp
                      · ftactic => erw [hi1_val]; omega
                      · ftactic => exact hinv'
                · ftactic =>
                    rename_i Js_3 hJs3
                    sym =>
                      fsteps_nogrp
                      fjoin0_same (¬ ((lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
                        vals[lit.toNat]?.getD 0#8 = 1#8))
                      · ftactic =>
                          rename_i _ hnsat0
                          sym =>
                            fjoin0_same (¬ ((lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
                              vals[lit.toNat]?.getD 0#8 = 0xFF#8))
                            · ftactic =>
                                rename_i _ hnskip
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hws_get : ws1[lit.toNat / 2]?.getD 0xFFFFFFFF#32 =
                                          0xFFFFFFFF#32 := by
                                        rw [List.getElem?_eq_getElem hlit_ws1, Option.getD_some]
                                        exact hc
                                      exact ⟨Nat.le_trans hns_le hi_le, arI, harI_len, hpresI,
                                        fun hf => Bool.noConfusion hf,
                                        arena_inner_sat_no_reason hpre_r hal_lt hsrc_lt
                                          (hol_eq ▸ hlit_mem) (Or.inr ⟨hws_get, hnskip⟩),
                                        hws_to_9 hmI_ws⟩
                                  · ftactic =>
                                      have hmap_ne : ws1[lit.toNat / 2]? ≠ some 0xFFFFFFFF#32 := by
                                        rw [List.getElem?_eq_getElem hlit_ws1]
                                        exact fun h => hc (Option.some.inj h)
                                      rcases hbij.map_ok (lit.toNat / 2) (by omega) with
                                          hff | ⟨nv, hnv, _, hm_l, hi_l⟩
                                      · exact absurd hff hmap_ne
                                      · obtain ⟨hjl, hndK, hcovK, hsubK, hri⟩ := hsatI
                                        have hld7 :
                                            vals[(arI[(src + 3#64 + i.setWidth 64).toNat]'(by
                                              rw [hsi_eq]; exact hsi_lt)).toNat]'(by
                                                rw [hlit_n]; exact hlit_vals) =
                                              vals[(arI[(src + 3#64 + i.setWidth 64).toNat]'(by
                                                rw [hsi_eq]; exact hsi_lt)).toNat]?.getD 0#8 := by
                                          rw [List.getElem?_eq_getElem
                                              (by rw [hlit_n]; exact hlit_vals),
                                            Option.getD_some]
                                        have hld8 :
                                            lvl[((arI[(src + 3#64 + i.setWidth 64).toNat]'(by
                                              rw [hsi_eq]; exact hsi_lt)) >>> (1 : Nat)).toNat]'(by
                                                rw [hlit_n, bv32_shr1_toNat]; exact hlit_lvl) =
                                              lvl[(arI[(src + 3#64 + i.setWidth 64).toNat]'(by
                                                rw [hsi_eq]; exact hsi_lt)).toNat / 2]?.getD
                                                  0#32 := by
                                          simp only [bv32_shr1_toNat]
                                          rw [List.getElem?_eq_getElem
                                              (by rw [hlit_n]; exact hlit_lvl),
                                            Option.getD_some]
                                        have hld9 :
                                            ws1[((arI[(src + 3#64 + i.setWidth 64).toNat]'(by
                                              rw [hsi_eq]; exact hsi_lt)) >>> (1 : Nat)).toNat]'(by
                                                rw [hlit_n, bv32_shr1_toNat]; exact hlit_ws1) =
                                              BitVec.ofNat 32 nv := by
                                          have h1 := hm_l
                                          rw [List.getElem?_eq_getElem hlit_ws1] at h1
                                          refine Eq.trans ?_ (Option.some.inj h1)
                                          congr 1; rw [hlit_n, bv32_shr1_toNat]
                                        exact arena_inner_kept_branch hmax_lt hcap_lt hcv_le hal_le
                                          harI_len hrsns_len hbij hdom hd_le hfit_src hol_eq
                                          hhdr_eq hol_nd hpreL hpre_r hr_invL hi_lt hns_le
                                          (by rw [hlit_n]; exact hlit_lt_cv)
                                          (by rw [hlit_n]; exact htake_succ) hnv
                                          (by rw [hlit_n]; exact hi_l) hld7 hld8 hld9
                                          (by rw [hlit_n]; exact hnskip) hpresI hjl hndK hcovK
                                          hsubK hri hmI_ws hJs3
                            · ftactic =>
                                have hdom_l := hdom lit.toNat hlit_lt_cv
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => erw [hi1_val]; omega
                                  · ftactic =>
                                      rename_i hl_hc
                                      have hl0 : (lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 := by
                                        rw [List.getElem?_eq_getElem hlit_lvl, Option.getD_some,
                                          hl_hc]; rfl
                                      have hff : vals[lit.toNat]?.getD 0#8 = 0xFF#8 := by
                                        have hslt := hc
                                        rw [← Option.getD_some
                                            (a := vals[lit.toNat]'hlit_vals) (b := 0#8),
                                          ← List.getElem?_eq_getElem hlit_vals] at hslt
                                        exact (bv8_sext32_slt0_iff hdom_l).mp hslt
                                      have hent_neg := hfent lit.toNat hlit_lt_cv hl0 hff
                                      obtain ⟨hjl, hndK, hcovK, hsubK, hri⟩ := hsatI
                                      refine ⟨by erw [hi1_val]; omega,
                                        by erw [hi1_val]; omega,
                                        arI, harI_len, hpresI, ?_, hmI_ws⟩
                                      erw [hi1_val, htake_succ]
                                      refine ⟨hjl, hndK, fun x hx => ?_, fun l hl => ?_,
                                        arena_inner_reason_skip hri htake_succ hl0 hff⟩
                                      · obtain ⟨h1, h2⟩ := hcovK x hx
                                        rw [List.map_append]
                                        exact ⟨h1, List.mem_append_left _ h2⟩
                                      · rw [List.mem_append, List.mem_singleton] at hl
                                        rcases hl with hl | rfl
                                        · exact hsubK l hl
                                        · exact Or.inr ⟨hlit_lt_cv, hl0, hent_neg⟩
                                  · ftactic =>
                                      intro ⟨_, hff⟩
                                      have hs0 := (bv8_sext32_slt0_iff hdom_l).mpr hff
                                      rw [List.getElem?_eq_getElem hlit_vals,
                                        Option.getD_some] at hs0
                                      rw [hs0] at hc; cases hc
                                  · ftactic =>
                                      intro ⟨hl0, _⟩
                                      rw [List.getElem?_eq_getElem hlit_lvl,
                                        Option.getD_some] at hl0
                                      exact hc (BitVec.eq_of_toNat_eq hl0)
                      · ftactic =>
                          have hdom_l := hdom lit.toNat hlit_lt_cv
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i hl_hc
                                have hl0 : (lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 := by
                                  rw [List.getElem?_eq_getElem hlit_lvl, Option.getD_some,
                                    hl_hc]; rfl
                                have hv1 : vals[lit.toNat]?.getD 0#8 = 1#8 := by
                                  have hsgt := hc
                                  rw [← Option.getD_some
                                      (a := vals[lit.toNat]'hlit_vals) (b := 0#8),
                                    ← List.getElem?_eq_getElem hlit_vals] at hsgt
                                  exact (bv8_sext32_sgt0_iff hdom_l).mp hsgt
                                exact ⟨Nat.le_trans hns_le hi_le, arI, harI_len, hpresI,
                                  fun hf => Bool.noConfusion hf,
                                  arena_inner_sat_no_reason hpre_r hal_lt hsrc_lt
                                    (hol_eq ▸ hlit_mem) (Or.inl ⟨hl0, hv1⟩),
                                  hws_to_9 hmI_ws⟩
                            · ftactic =>
                                intro ⟨_, hv1⟩
                                have hs0 := (bv8_sext32_sgt0_iff hdom_l).mpr hv1
                                rw [List.getElem?_eq_getElem hlit_vals, Option.getD_some] at hs0
                                rw [hs0] at hc; cases hc
                            · ftactic =>
                                intro ⟨hl0, _⟩
                                rw [List.getElem?_eq_getElem hlit_lvl, Option.getD_some] at hl0
                                exact hc (BitVec.eq_of_toNat_eq hl0)
          · ftactic =>
              have hi_eq : i.toNat = old_sz.toNat := by omega
              clear hLoopI Ji'
              sym =>
                fsteps
                ftactic =>
                  obtain ⟨hjl, hndK, _, hsubK, hri⟩ := hsatI
                  have htake_all : olits.take i.toNat = olits := by
                    rw [hi_eq, ← hol_len]; exact List.take_length
                  rw [htake_all] at hsubK; rw [hi_eq] at hri
                  have hlen_kept :
                      ((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
                        (compactUnmapLit inv)).length = new_sz.toNat := by
                    simp only [List.length_map, List.length_take, List.length_drop]
                    exact Nat.min_eq_left (by omega)
                  refine ⟨Nat.le_trans hns_le (Nat.le_of_eq hi_eq), arI, harI_len,
                    hpresI, fun _ => ?_,
                    arena_inner_reason_exit hri hpre_r hal_lt hsrc_lt hol_eq hol_len hol_nd
                      hlen_kept hsubK,
                    hws_to_9 hmI⟩
                  refine ⟨hjl, hndK, compactArena_entails_kept hent_ol fun l hl => ?_⟩
                  rcases hsubK l hl with hin | ⟨_, _, hunit⟩
                  · exact Or.inl hin
                  · exact Or.inr hunit

end LeanQbe.T.Examples.Kissat.Proofs.Compact
