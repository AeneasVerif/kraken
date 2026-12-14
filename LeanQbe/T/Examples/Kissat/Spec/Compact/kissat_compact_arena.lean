/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base

/-!
# Specification of `kissat_compact_arena` (`Spec.Compact.kissat_compact_arena`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Compact

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `9`-array specification of `kissat_compact_arena(h, old_cv)`:
compacts and remaps large arena clauses, updating `reason` for surviving forced variables,
promoting surviving binaries via `kissat_push_watch`, and clearing `last_learned`, returning `0`
(ok), `2` (UNSAT), or `3` (OOM). `values`, `level`, and `work_stk1` are read-only. -/
@[expose] def compactArenaSpec : Spec [i64, i64] [i64] :=
  fun (hp, old_cv, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ncv : Nat)
      (inv : List (BitVec 32)) (ar : List (BitVec 32)) (vals : List (BitVec 8))
      (lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)) (R : Mem 64 → Prop),
      CompactArenaPre F0 F_cur ncv inv h old_cv ar vals lvl rsns ws1 wvec wstk ll ws ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
        array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.last_learned ll ⋆
        array (t := i32) h.wsort ws ⋆ R) m ∧
      ∀ (ast al' fred' ni' nr' wl' wu' nb' oom' : BitVec 64)
        (ar' rsns' wvec' wstk' ll' ws' : List (BitVec 32)) (m' : Mem 64),
        let h' := compactArenaUpdHdr h al' fred' ni' nr' wl' wu' nb' oom'
        CompactArenaPost F0 F_cur ncv inv h old_cv ast al' fred' wl' oom'
          ar ar' vals lvl rsns rsns' ws1 wvec wvec' wstk wstk' ll' ws ws' →
        (Eq (h'.At hp) ⋆ array (t := i32) h.arena ar' ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns' ⋆
          array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.last_learned ll' ⋆
          array (t := i32) h.wsort ws' ⋆ R) m' →
        Q (ast, ()) m'

theorem compactArenaSpec_xfree : Spec.XFree compactArenaSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Compact
