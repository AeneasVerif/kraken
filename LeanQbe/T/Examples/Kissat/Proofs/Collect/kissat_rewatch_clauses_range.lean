/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Collect.RewatchHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules

/-!
# WP Soundness Proof for `kissat_rewatch_clauses_range`
(`Proofs.Collect.kissat_rewatch_clauses_range`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect

/-! ## 0. Pure `Nat`, `BitVec`, `WatchArenaBounds` & Separation Micro-Kit -/

private theorem rw_le_add3 {a b : Nat} : a ≤ a + 3 + b :=
  Nat.le_trans (Nat.le_add_right a 3) (Nat.le_add_right _ _)

private theorem rw_lt_add3_self {a b : Nat} : a < a + 3 + b :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) (Nat.le_add_right _ _)

private theorem rw_lt_add3 {x a b : Nat} (h : x < a) : x < a + 3 + b :=
  Nat.lt_of_lt_of_le h rw_le_add3

private theorem rw_cap_lt64 {x cap : Nat} (hx : x ≤ cap) (hc : cap < 2 * dimacsBound) :
    x < 2 ^ 64 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt hx hc) (by decide : 2 * dimacsBound < 2 ^ 64)

private theorem rw_cap_lt32 {x cap : Nat} (hx : x ≤ cap) (hc : cap < 2 * dimacsBound) :
    x < 2 ^ 32 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt hx hc) (by decide : 2 * dimacsBound < 2 ^ 32)

private theorem rw_bv64_add_k_toNat {p k : Nat} (h : p + k < 2 ^ 64) :
    (BitVec.ofNat 64 p + BitVec.ofNat 64 k).toNat = p + k := by
  rw [← BitVec.ofNat_add, Common.bv64_ofNat_toNat h]

private theorem rw_bv64_add3_zext_eq {p : Nat} {x : BitVec 32} {n : Nat} (hx : x.toNat = n)
    (h64 : p + 3 + n < 2 ^ 64) :
    BitVec.ofNat 64 p + 3#64 + BitVec.setWidth 64 x = BitVec.ofNat 64 (p + 3 + n) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, rw_bv64_add_k_toNat (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h64),
      Common.bv32_setWidth64_toNat, hx, Nat.mod_eq_of_lt h64, Common.bv64_ofNat_toNat h64])

private theorem rw_bv64_ofNat_toNat_eq (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (Common.bv64_ofNat_toNat x.isLt)

private theorem rw_bv32_ofNat_add1 (n : Nat) :
    BitVec.ofNat 32 n + 1 = BitVec.ofNat 32 (n + 1) :=
  (BitVec.ofNat_add n 1).symm

private theorem rw_addr4 {p x : BitVec 64} {n : Nat} (hx : x.toNat = n) :
    p + x * 4#64 = p + BitVec.ofNat 64 (4 * n) :=
  congrArg (p + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hx, Nat.mul_comm])

private theorem rw_addr_add_k {p : BitVec 64} {n c : Nat} (h64 : n + c < 2 ^ 64) :
    p + (BitVec.ofNat 64 n + BitVec.ofNat 64 c) * 4#64 = p + BitVec.ofNat 64 (4 * (n + c)) :=
  rw_addr4 (rw_bv64_add_k_toNat h64)

private theorem rw_addr_add3_u32 {p : BitVec 64} {n : Nat} {idx : BitVec 32}
    (h64 : n + 3 + idx.toNat < 2 ^ 64) :
    p + (BitVec.ofNat 64 n + 3#64 + BitVec.setWidth 64 idx) * 4#64 =
      p + BitVec.ofNat 64 (4 * (n + 3 + idx.toNat)) :=
  rw_addr4 (by
    rw [BitVec.toNat_add, rw_bv64_add_k_toNat (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h64),
      Common.bv32_setWidth64_toNat, Nat.mod_eq_of_lt h64])

private theorem rw_and_7fffffff_lt {l : BitVec 32} {cv mv : Nat}
    (hl : l.toNat < 2 * cv) (hcv : cv ≤ mv) (hmv : mv < 2 * dimacsBound) :
    (l &&& 0x7FFFFFFF#32).toNat < 2 * cv := by
  have h31 : l.toNat < 2 ^ 31 := Nat.lt_trans
    (Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv))
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hmv (by decide : 0 < 2)) (by decide))
  rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h31]
  exact hl

private theorem rw_ne_p3_add {p sz x idx : Nat} (hx : x < sz)
    (hi : idx < p + 3 ∨ p + 3 + sz ≤ idx) : p + 3 + x ≠ idx :=
  hi.elim (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))
    (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _) h))

private theorem rw_bounds_oom {h : FullHdr} {wl wu oom oom' : BitVec 64}
    (hb : WatchArenaBounds (collectRewatchHdr h wl wu oom)) :
    WatchArenaBounds (collectRewatchHdr h wl wu oom') :=
  { hdr := { max_vars_lt := hb.hdr.max_vars_lt, wcap_lt := hb.hdr.wcap_lt,
             cur_vars_le := hb.hdr.cur_vars_le, wlen_le := hb.hdr.wlen_le }
    arena_cap_lt := hb.arena_cap_lt, arena_len_le := hb.arena_len_le }

private theorem rw_bounds_of_push {h : FullHdr} {wl wu oom wl' wu' : BitVec 64}
    (hb : WatchArenaBounds (collectRewatchHdr h wl wu oom))
    (hbp : WatchHdrBounds (pushWatchHdr (collectRewatchHdr h wl wu oom) wl' wu')) :
    WatchArenaBounds (collectRewatchHdr h wl' wu' oom) :=
  { hdr := { max_vars_lt := hb.hdr.max_vars_lt, wcap_lt := hb.hdr.wcap_lt,
             cur_vars_le := hb.hdr.cur_vars_le, wlen_le := hbp.wlen_le }
    arena_cap_lt := hb.arena_cap_lt, arena_len_le := hb.arena_len_le }

section Sep
variable {A B C D E F G H : Mem 64 → Prop} {m : Mem 64}

private theorem sep_assoc_r (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m := sep_assoc A B C ▸ h

private theorem sep_rot2 (h : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h

private theorem sep_rot3 (h : (A ⋆ (B ⋆ (C ⋆ D))) m) : (C ⋆ (A ⋆ (B ⋆ D))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_rot2) h)

private theorem sep_to_rank4 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m) : (C ⋆ D ⋆ (A ⋆ (B ⋆ E))) m :=
  sep_rot3 (sep_mono_r (fun _ => sep_mono_r (fun _ x => (sep_assoc C D E).symm ▸ x)) h)

private theorem sep7_r_to_l (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ H))))))) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H) m := by
  rw [sep_assoc (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F), sep_assoc (A ⋆ B ⋆ C ⋆ D ⋆ E),
    sep_assoc (A ⋆ B ⋆ C ⋆ D), sep_assoc (A ⋆ B ⋆ C), sep_assoc (A ⋆ B), sep_assoc A]
  exact h

private theorem sep7_l_to_r (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H) m) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ H))))))) m := by
  rw [sep_assoc (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F), sep_assoc (A ⋆ B ⋆ C ⋆ D ⋆ E),
    sep_assoc (A ⋆ B ⋆ C ⋆ D), sep_assoc (A ⋆ B ⋆ C), sep_assoc (A ⋆ B), sep_assoc A] at h
  exact h
end Sep

/-! ## 1. Opaque Memory & Invariant Predicates and Preservation Lemmas -/

private def RwMem (hp : BitVec 64) (h : FullHdr) (wl wu oom : BitVec 64)
    (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((collectRewatchHdr h wl wu oom).At hp) ⋆
    (array (t := i32) h.arena ar ⋆
      (array (t := i8) h.values vals ⋆
        (array (t := i32) h.level lvl ⋆
          (array (t := i32) h.watch_vec wvec ⋆
            (array (t := i32) h.watch_stk wstk ⋆
              (array (t := i32) h.wsort wsort ⋆ R))))))

private theorem rwMem_to_l {hp : BitVec 64} {h : FullHdr} {wl wu oom : BitVec 64}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)} {lvl wvec wstk wsort : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RwMem hp h wl wu oom ar vals lvl wvec wstk wsort R m) :
    RewatchMem hp h wl wu oom ar vals lvl wvec wstk wsort R m :=
  sep7_r_to_l hm

private theorem rwMem_of_l {hp : BitVec 64} {h : FullHdr} {wl wu oom : BitVec 64}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)} {lvl wvec wstk wsort : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RewatchMem hp h wl wu oom ar vals lvl wvec wstk wsort R m) :
    RwMem hp h wl wu oom ar vals lvl wvec wstk wsort R m :=
  sep7_l_to_r hm

private def RwWatchLt (cv bound : Nat) (wvec wstk : List (BitVec 32)) : Prop :=
  ∀ l < 2 * cv, ∀ pr ∈ Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l),
    pr.2.toNat < bound

private def RwWatchLargeOk (alen cv : Nat) (oom : BitVec 64)
    (ar wvec wstk : List (BitVec 32)) : Prop :=
  ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar alen) ar oom cv l
    (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))

private def RwPost (hp : BitVec 64) (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals)
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (arena' wvec' wstk' wsort' : List (BitVec 32))
    (wlen' wu' oom' : BitVec 64) (m' : Mem 64),
    let h' := collectRewatchHdr h wlen' wu' oom'
    let vs' :=
      (((vs.set .arena arena').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    WatchArenaBounds h' →
    ArrLensOk h' collectRewatchArrs vs' →
    ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat arena' →
    WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat arena' wvec' wstk' →
    ArenaPermEq h.arena_len.toNat vs.arena arena' →
    (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      arenaHdr arena' r = arenaHdr vs.arena r ∧
      arenaClauseSize arena' r = arenaClauseSize vs.arena r) →
    Arena.arenaLargeSrchOk (arenaClauseRefs arena' h'.arena_len.toNat) arena' →
    DenseWatchLargeOk h' vs' →
    (ok = false → oom' = 1#64) → (ok = true → oom' = h.oom) →
    (Eq (h'.At hp) ⋆ ArrSet h' collectRewatchArrs vs' ⋆ R) m' → Q (ok, ()) m'

private def RwCtx (Γ : Env) (hp : BitVec 64) (h : FullHdr) (F_cur : List (List Nat))
    (vs : ArrVals) (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  Γ.Has "kissat_collect_lit_rank" collectLitRankSpec ∧
  Γ.Has "kissat_push_watch_impl" pushWatchImplSpec ∧
  h.arena_cap.toNat < 2 * dimacsBound ∧
  h.arena_len.toNat ≤ h.arena_cap.toNat ∧
  h.max_vars.toNat < 2 * dimacsBound ∧
  h.cur_vars.toNat ≤ h.max_vars.toNat ∧
  ArrLensOk h collectRewatchArrs vs ∧
  vs.values.length = 2 * h.max_vars.toNat ∧
  vs.level.length = h.max_vars.toNat ∧
  ArenaVarsNodup h.arena_len.toNat vs.arena ∧
  RwPost hp h F_cur vs R Q

private theorem RwCtx.rank {Γ hp h F vs R Q} (c : RwCtx Γ hp h F vs R Q) :
    Γ.Has "kissat_collect_lit_rank" collectLitRankSpec := c.1
private theorem RwCtx.push {Γ hp h F vs R Q} (c : RwCtx Γ hp h F vs R Q) :
    Γ.Has "kissat_push_watch_impl" pushWatchImplSpec := c.2.1
private theorem RwCtx.hac {Γ hp h F vs R Q} (c : RwCtx Γ hp h F vs R Q) :
    h.arena_cap.toNat < 2 * dimacsBound := c.2.2.1
private theorem RwCtx.halle {Γ hp h F vs R Q} (c : RwCtx Γ hp h F vs R Q) :
    h.arena_len.toNat ≤ h.arena_cap.toNat := c.2.2.2.1
private theorem RwCtx.hmx {Γ hp h F vs R Q} (c : RwCtx Γ hp h F vs R Q) :
    h.max_vars.toNat < 2 * dimacsBound := c.2.2.2.2.1
private theorem RwCtx.hcv {Γ hp h F vs R Q} (c : RwCtx Γ hp h F vs R Q) :
    h.cur_vars.toNat ≤ h.max_vars.toNat := c.2.2.2.2.2.1
private theorem RwCtx.hlen {Γ hp h F vs R Q} (c : RwCtx Γ hp h F vs R Q) :
    ArrLensOk h collectRewatchArrs vs := c.2.2.2.2.2.2.1
private theorem RwCtx.hv {Γ hp h F vs R Q} (c : RwCtx Γ hp h F vs R Q) :
    vs.values.length = 2 * h.max_vars.toNat := c.2.2.2.2.2.2.2.1
private theorem RwCtx.hlvl {Γ hp h F vs R Q} (c : RwCtx Γ hp h F vs R Q) :
    vs.level.length = h.max_vars.toNat := c.2.2.2.2.2.2.2.2.1
private theorem RwCtx.hnd {Γ hp h F vs R Q} (c : RwCtx Γ hp h F vs R Q) :
    ArenaVarsNodup h.arena_len.toNat vs.arena := c.2.2.2.2.2.2.2.2.2.1
private theorem RwCtx.post {Γ hp h F vs R Q} (c : RwCtx Γ hp h F vs R Q) :
    RwPost hp h F vs R Q := c.2.2.2.2.2.2.2.2.2.2

private def RwNoGarb (start alen : Nat) (ar0 ar : List (BitVec 32)) : Prop :=
  ∀ r ∈ arenaClauseRefs ar0 alen,
    arenaHdr ar r = arenaHdr ar0 r ∧ arenaClauseSize ar r = arenaClauseSize ar0 r ∧
    (start ≤ r → arenaClauseGarb ar r = false ∧ (arenaHdr ar r &&& 0x00800000#32) = 0#32)

private def RwClauseInv (start p sz : Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (wl : BitVec 64) (wvec wstk : List (BitVec 32)) (ar : List (BitVec 32)) : Prop :=
  ar.length = h.arena_cap.toNat ∧
  p ∈ arenaClauseRefs ar h.arena_len.toNat ∧
  ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
  WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl.toNat ar wvec wstk ∧
  ArenaPermEq h.arena_len.toNat vs.arena ar ∧
  RwNoGarb start h.arena_len.toNat vs.arena ar ∧
  arenaClauseSize ar p = sz ∧
  Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
  RwWatchLargeOk h.arena_len.toNat h.cur_vars.toNat h.oom ar wvec wstk

private def RwClauseSt (start p sz : Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (hp : BitVec 64) (R : Mem 64 → Prop) (wl wu : BitVec 64)
    (wvec wstk wsort ar : List (BitVec 32)) (m : Mem 64) : Prop :=
  RwClauseInv start p sz F_cur h vs wl wvec wstk ar ∧
  RwMem hp h wl wu h.oom ar vs.values vs.level wvec wstk wsort R m

private def RwPushSt (hp : BitVec 64) (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals)
    (R : Mem 64 → Prop) (bound : Nat) (ar1 wvec wstk wsort : List (BitVec 32))
    (wl wu : BitVec 64) (m : Mem 64) : Prop :=
  RwMem hp h wl wu h.oom ar1 vs.values vs.level wvec wstk wsort R m ∧
  WatchArenaBounds (collectRewatchHdr h wl wu h.oom) ∧
  wvec.length = 4 * h.max_vars.toNat ∧ wstk.length = h.wcap.toNat ∧
  wsort.length = 2 * h.max_vars.toNat ∧
  WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl.toNat ar1 wvec wstk ∧
  RwWatchLargeOk h.arena_len.toNat h.cur_vars.toNat h.oom ar1 wvec wstk ∧
  RwWatchLt h.cur_vars.toNat bound wvec wstk

private def RwOomInv (hp : BitVec 64) (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals)
    (R : Mem 64 → Prop) (ar1 wvecO wstkO wsortO : List (BitVec 32))
    (wlO wuO : BitVec 64) (mO : Mem 64) : Prop :=
  RwMem hp h wlO wuO h.oom ar1 vs.values vs.level wvecO wstkO wsortO R mO ∧
  WatchArenaBounds (collectRewatchHdr h wlO wuO h.oom) ∧
  wvecO.length = 4 * h.max_vars.toNat ∧ wstkO.length = h.wcap.toNat ∧
  wsortO.length = 2 * h.max_vars.toNat ∧
  WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlO.toNat ar1 wvecO wstkO ∧
  RwWatchLargeOk h.arena_len.toNat h.cur_vars.toNat 1#64 ar1 wvecO wstkO

private def RwOuterInv (start : Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (hp : BitVec 64) (R : Mem 64 → Prop) (p : Nat)
    (ar wvec wstk wsort : List (BitVec 32)) (wl wu : BitVec 64) (mp : Mem 64) : Prop :=
  RwMem hp h wl wu h.oom ar vs.values vs.level wvec wstk wsort R mp ∧
  (start ≤ p ∧ p ≤ h.arena_len.toNat ∧
    (p < h.arena_len.toNat → p ∈ arenaClauseRefs ar h.arena_len.toNat) ∧
    WatchArenaBounds (collectRewatchHdr h wl wu h.oom)) ∧
  (ar.length = h.arena_cap.toNat ∧ wvec.length = 4 * h.max_vars.toNat ∧
    wstk.length = h.wcap.toNat ∧ wsort.length = 2 * h.max_vars.toNat) ∧
  (ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl.toNat ar wvec wstk ∧
    ArenaPermEq h.arena_len.toNat vs.arena ar ∧
    RwNoGarb start h.arena_len.toNat vs.arena ar) ∧
  (Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
    RwWatchLargeOk h.arena_len.toNat h.cur_vars.toNat h.oom ar wvec wstk ∧
    RwWatchLt h.cur_vars.toNat p wvec wstk)

private theorem rw_ar_upd_preserves {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {wl : BitVec 64} {ar ar1 wvec wstk : List (BitVec 32)} {start p sz : Nat}
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hstart : start ≤ p)
    (hC : RwClauseInv start p sz F_cur h vs wl wvec wstk ar)
    (hlt : RwWatchLt h.cur_vars.toNat p wvec wstk)
    (har1 : ar1.length = h.arena_cap.toNat)
    (hout : ∀ idx, idx < p + 1 ∨ p + 3 + sz ≤ idx → ar1[idx]? = ar[idx]?)
    (h2eq : ar1[p + 2]? = ar[p + 2]?)
    (hperm : (arenaClauseLits ar1 p).Perm (arenaClauseLits ar p))
    (hsrch_step : ∀ r ∈ arenaClauseRefs ar h.arena_len.toNat,
      (∀ r' ∈ arenaClauseRefs ar h.arena_len.toNat, r' ≠ p → ar1[r' + 1]? = ar[r' + 1]?) →
      ar1[r + 1]? = ar[r + 1]? ∨
        (2 ≤ (ar1[r + 1]?.getD 0#32).toNat ∧
          (ar1[r + 1]?.getD 0#32).toNat < arenaClauseSize ar1 r)) :
    RwClauseInv start p sz F_cur h vs wl wvec wstk ar1 := by
  have hno_p := (hC.2.2.2.2.2.1 p (hC.2.2.2.2.1.1 ▸ hC.2.1)).2.2 hstart
  have hmod := rw_arena_modify_body hal_le hC.1 har1 hC.2.1 hno_p hC.2.2.1 hC.2.2.2.1
    hC.2.2.2.2.2.2.1 hout h2eq hperm
  have hsrch1 := rw_arenaLargeSrchOk_reloc hC.2.2.2.2.2.2.2.1 hmod.1
    (fun r hr => (hmod.2.2.2.2.1 r hr).1) (fun r hr => (hmod.2.2.2.2.1 r hr).2)
    fun r hr _ => hsrch_step r hr hmod.2.2.2.2.2
  refine ⟨har1, hmod.1 ▸ hC.2.1, hmod.2.1, hmod.2.2.1,
    rw_arenaPermEq_trans hC.2.2.2.2.1 hmod.2.2.2.1, fun r hr0 => ?_,
    (hmod.2.2.2.2.1 p hC.2.1).2.trans hC.2.2.2.2.2.2.1, hsrch1,
    rw_watchLargePairsOk_ar_prefix hC.2.1 hC.2.2.1 hmod.1 hout hlt hC.2.2.2.2.2.2.2.2⟩
  have hr : r ∈ arenaClauseRefs ar h.arena_len.toNat := hC.2.2.2.2.1.1.symm ▸ hr0
  have hm := hmod.2.2.2.2.1 r hr; have h0 := hC.2.2.2.2.2.1 r hr0
  exact ⟨hm.1.trans h0.1, hm.2.trans h0.2.1, fun hsr =>
    ⟨by unfold arenaClauseGarb; rw [hm.1]; exact (h0.2.2 hsr).1,
     by rw [hm.1]; exact (h0.2.2 hsr).2⟩⟩

private theorem rw_swap_ar_preserves {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {wl : BitVec 64} {ar wvec wstk : List (BitVec 32)} {start p sz a b : Nat}
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hstart : start ≤ p)
    (hfit : p + 3 + sz ≤ h.arena_len.toNat) (ha : a < sz) (hb : b < sz)
    (ha_lt : p + 3 + a < ar.length) (hb_lt : p + 3 + b < ar.length)
    (hC : RwClauseInv start p sz F_cur h vs wl wvec wstk ar)
    (hlt : RwWatchLt h.cur_vars.toNat p wvec wstk) :
    RwClauseInv start p sz F_cur h vs wl wvec wstk
      ((ar.set (p + 3 + a) (ar[p + 3 + b]'hb_lt)).set (p + 3 + b) (ar[p + 3 + a]'ha_lt)) := by
  let ar1 := (ar.set (p + 3 + a) (ar[p + 3 + b]'hb_lt)).set (p + 3 + b) (ar[p + 3 + a]'ha_lt)
  have har1 : ar1.length = h.arena_cap.toNat :=
    (List.length_set ..).trans ((List.length_set ..).trans hC.1)
  have hout_p3 : ∀ idx, idx < p + 3 ∨ p + 3 + sz ≤ idx → ar1[idx]? = ar[idx]? := fun idx hi => by
    dsimp only [ar1]
    rw [List.getElem?_set_ne (rw_ne_p3_add hb hi), List.getElem?_set_ne (rw_ne_p3_add ha hi)]
  have hout : ∀ idx, idx < p + 1 ∨ p + 3 + sz ≤ idx → ar1[idx]? = ar[idx]? := fun idx hi =>
    hout_p3 idx (hi.imp (fun h1 => Nat.lt_trans h1 (Nat.add_lt_add_left (by decide : 1 < 3) p)) id)
  have h2eq : ar1[p + 2]? = ar[p + 2]? :=
    hout_p3 (p + 2) (Or.inl (Nat.add_lt_add_left (by decide : 2 < 3) p))
  have h2lits : (((ar1.drop (p + 3)).take sz).map BitVec.toNat) = arenaClauseLits ar1 p := by
    unfold arenaClauseLits arenaClauseSize; rw [h2eq]
    exact congrArg (fun k => ((ar1.drop (p + 3)).take k).map BitVec.toNat) hC.2.2.2.2.2.2.1.symm
  have hperm := rw_swap_clause_lits_perm (hC.1.symm ▸ Nat.le_trans hfit hal_le) ha hb
    hC.2.2.2.2.2.2.1 h2lits
  refine rw_ar_upd_preserves hal_le hstart hC hlt har1 hout h2eq hperm fun r hr hr1_eq => ?_
  by_cases hrp : r = p
  · subst hrp; exact Or.inl (hout_p3 (r + 1) (Or.inl (Nat.add_lt_add_left (by decide : 1 < 3) r)))
  · exact Or.inl (hr1_eq r hr hrp)

private theorem rw_set_p1_preserves {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {wl : BitVec 64} {ar wvec wstk : List (BitVec 32)} {start p sz : Nat}
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hstart : start ≤ p)
    (h3 : 3 ≤ sz) (hfit : p + 3 + sz ≤ h.arena_len.toNat)
    (hC : RwClauseInv start p sz F_cur h vs wl wvec wstk ar)
    (hlt : RwWatchLt h.cur_vars.toNat p wvec wstk) :
    RwClauseInv start p sz F_cur h vs wl wvec wstk (ar.set (p + 1) 2#32) := by
  let ar1 := ar.set (p + 1) 2#32
  have har1 : ar1.length = h.arena_cap.toNat := (List.length_set ..).trans hC.1
  have hout : ∀ idx, idx < p + 1 ∨ p + 3 + sz ≤ idx → ar1[idx]? = ar[idx]? := fun idx hi =>
    List.getElem?_set_ne (hi.elim Nat.ne_of_gt fun h1 =>
      Nat.ne_of_lt (Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) p) (Nat.le_add_right _ _)) h1))
  have h2eq : ar1[p + 2]? = ar[p + 2]? := List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_succ_self _))
  have hperm : (arenaClauseLits ar1 p).Perm (arenaClauseLits ar p) := by
    have hl : arenaClauseLits ar1 p = arenaClauseLits ar p := by
      unfold arenaClauseLits arenaClauseSize; rw [h2eq]
      have hdrop : ar1.drop (p + 3) = ar.drop (p + 3) :=
        List.ext_getElem (by rw [List.length_drop, List.length_drop, hC.1, har1]) fun i _ _ => by
          rw [List.getElem_drop, List.getElem_drop]
          exact List.getElem_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le
            (Nat.add_lt_add_left (by decide : 1 < 3) p) (Nat.le_add_right _ _))) _
      rw [hdrop]
    rw [hl]
  refine rw_ar_upd_preserves hal_le hstart hC hlt har1 hout h2eq hperm fun r hr hr1_eq => ?_
  by_cases hrp : r = p
  · subst hrp
    have hp1_len : r + 1 < ar.length := hC.1.symm ▸ Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) r) (Nat.le_add_right _ _))
      (Nat.le_trans hfit hal_le)
    have h2eq' : (ar1[r + 1]?.getD 0#32).toNat = 2 := by
      dsimp only [ar1]; rw [List.getElem?_set_self hp1_len, Option.getD_some]; rfl
    have hsz1 : arenaClauseSize ar1 r = sz := by
      unfold arenaClauseSize; rw [h2eq]; exact hC.2.2.2.2.2.2.1
    refine Or.inr ⟨Nat.le_of_eq h2eq'.symm, ?_⟩
    rw [h2eq', hsz1]; exact Nat.lt_of_lt_of_le (by decide : 2 < 3) h3
  · exact Or.inl (hr1_eq r hr hrp)

private theorem rw_lit_in_bounds {F_cur : List (List Nat)} {cv alen p sz j mv : Nat}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)} {lvl : List (BitVec 32)}
    (hinv : ArenaClausesInv F_cur cv alen ar) (hp_ref : p ∈ arenaClauseRefs ar alen)
    (hng : arenaClauseGarb ar p = false) (hsz : arenaClauseSize ar p = sz)
    (hj : j < sz) (hlt_ar : p + 3 + j < ar.length)
    (hv_len : vals.length = 2 * mv) (hl_len : lvl.length = mv) (hcv : cv ≤ mv) :
    (ar[p + 3 + j]'hlt_ar).toNat < 2 * cv ∧
    (ar[p + 3 + j]'hlt_ar).toNat < vals.length ∧
    (ar[p + 3 + j]'hlt_ar).toNat / 2 < lvl.length := by
  have hmem : (ar[p + 3 + j]'hlt_ar).toNat ∈ arenaClauseLits ar p := by
    unfold arenaClauseLits; rw [hsz, List.mem_map]
    refine ⟨ar[p + 3 + j]'hlt_ar, ?_, rfl⟩
    rw [List.mem_take_iff_getElem]
    have hjd : j < (ar.drop (p + 3)).length := by
      rw [List.length_drop]; exact Nat.lt_sub_of_add_lt (Nat.add_comm j (p + 3) ▸ hlt_ar)
    exact ⟨j, Nat.lt_min.mpr ⟨hj, hjd⟩, List.getElem_drop⟩
  have hlt := hinv.lits_lt p hp_ref hng (ar[p + 3 + j]'hlt_ar).toNat hmem
  exact ⟨hlt, hv_len.symm ▸ Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left 2 hcv),
    hl_len.symm ▸ Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hlt) hcv⟩

private theorem rw_push1_hlt {F_cur : List (List Nat)} {cv alen wl bound : Nat}
    {ar wvec wstk wvec' wstk' : List (BitVec 32)} {lit w0 cr : BitVec 32}
    (hlt : RwWatchLt cv bound wvec wstk) (hcr : cr.toNat < bound)
    (hw : WatchesInv F_cur cv alen wl ar wvec wstk) (hw0 : (w0 &&& 0x80000000#32) = 0#32)
    (hoth : ∀ l < 2 * cv, l ≠ lit.toNat →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hok : lit.toNat < 2 * cv ∧ (2 = 1 ∨ 2 = 2) ∧
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat + 2 ∧
      (∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?) ∧
      wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat]? = some w0 ∧
      (2 = 2 → wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat + 1]? = some cr)) :
    RwWatchLt cv bound wvec' wstk' := by
  intro l hl pr hpr
  by_cases hll : l = lit.toNat
  · subst hll
    rw [hok.2.2.1, rw_wlp_append_large hok.2.2.2.1 (hw.slices lit.toNat hl) hok.2.2.2.2.1
      (hok.2.2.2.2.2 rfl) hw0] at hpr
    rcases List.mem_append.mp hpr with hm | hm
    · exact hlt lit.toNat hl pr hm
    · rw [List.mem_singleton.mp hm]; exact hcr
  · have ho := hoth l hl hll
    rw [ho.1, fb_wlp_congr ho.2] at hpr; exact hlt l hl pr hpr

/-! ## 2. Compact AST Builders & Monomorphic `FC.Head` / Control Combinators -/

private noncomputable abbrev rwArK (base p c : BitVec 64)
    (k : Tup Val [i64] → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (Op.mk (.add i64) (.var p, .imm c, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var base, .var p2.fst, ())) k

private noncomputable abbrev rwAr3U (base p : BitVec 64) (idx : BitVec 32)
    (k : Tup Val [i64] → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (Op.mk (.add i64) (.var p, .imm 3, ())) fun p1 =>
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var p1.fst, .var p2.fst, ())) fun p3 =>
  .let_ (Op.mk (.mul i64) (.var p3.fst, .imm 4, ())) fun p4 =>
  .let_ (Op.mk (.add i64) (.var base, .var p4.fst, ())) k

private noncomputable abbrev rwValCmp0 (val_p : BitVec 64) (o : CmpOp) (li : BitVec 32)
    (k : Tup Val [.bool] → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (Op.mk (.zext 32 64) (.var li, ())) fun q1 =>
  .let_ (Op.mk (.add i64) (.var val_p, .var q1.fst, ())) fun qa =>
  .load i8 (.var qa.fst) fun v =>
  .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun a =>
  .let_ (Op.mk (.sext 8 32) (.var v, ())) fun b =>
  .let_ (Op.mk (.sext 8 32) (.var a.fst, ())) fun c0 =>
  .let_ (Op.mk (.cmp o i32 .bool rfl) (.var b.fst, .var c0.fst, ())) k

private noncomputable abbrev rwSwapIfNe (ar_p p : BitVec 64) (a : Nat) (b : BitVec 32)
    (J : Cont []) : Expr Val Cont [.bool] :=
  .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var b, .imm (BitVec.ofNat 32 a), ())) fun c =>
  .jnz (.var c.fst)
    (rwArK ar_p p (BitVec.ofNat 64 (3 + a)) fun p3 => .load i32 (.var p3.fst) fun ld =>
     rwArK ar_p p (BitVec.ofNat 64 (3 + a)) fun p6 =>
     rwAr3U ar_p p b fun p11 => .load i32 (.var p11.fst) fun ld1 =>
     .store (t := i32) (.var ld1) (.var p6.fst)
       (rwAr3U ar_p p b fun q5 => .store (t := i32) (.var ld) (.var q5.fst) (.jump J ())))
    (.jump J ())

private noncomputable abbrev rwRankUpd (vals_p lvl_p : BitVec 64) (li idx iBest : BitVec 32)
    (rcur : BitVec 64) (JsL : Cont [i32, i32, i64]) : Expr Val Cont [.bool] :=
  .call (as := [i64, i64, i32]) (bs := [i64]) "kissat_collect_lit_rank"
    (.var vals_p, .var lvl_p, .var li, ()) fun rk =>
  .group (sig := [[i32, i64]]) (fun _ => Blocks.cons (fun u =>
    .let_ (Op.mk (.add i32) (.var idx, .imm 1, ())) fun ni =>
    .jump JsL (.var ni.fst, .var u.fst, .var u.snd.fst, ())) Blocks.nil) fun Ju =>
  .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var rk.fst, .var rcur, ())) fun cmp =>
  .jnz (.var cmp.fst)
    (.jump Ju.fst (.var idx, .var rk.fst, ()))
    (.jump Ju.fst (.var iBest, .var rcur, ()))

section HeadKit
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
variable {hp : BitVec 64} {h : FullHdr} {wl wu oom : BitVec 64}
variable {ar : List (BitVec 32)} {vals : List (BitVec 8)} {lvl wvec wstk wsort : List (BitVec 32)}
variable {R : Mem 64 → Prop}

private theorem rw_hdr_slice {off : Nat} {val : BitVec 64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : (Eq (h.At hp) ⋆ R) m) :
    (cell64 (hp + BitVec.ofNat 64 off) val ⋆ (bytes hp (h.toBytes.take off) ⋆
      bytes (hp + BitVec.ofNat 64 (off + 8)) (h.toBytes.drop (off + 8)) ⋆ R)) m := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1; exact hm1

private theorem rw_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont [.bool]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl (wp_load_cell64 (rw_hdr_slice hoff hslice hm) hk)

private theorem rw_st_oom {k : Expr Val Cont [.bool]}
    (hm : RwMem hp h wl wu oom ar vals lvl wvec wstk wsort R m)
    (hk : ∀ m', RwMem hp h wl wu 1#64 ar vals lvl wvec wstk wsort R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm 760, ())) fun p =>
      .store (t := i64) (.imm 1) (.var p.fst) k) m := by
  let h0 := collectRewatchHdr h wl wu oom
  refine head_wp_add rfl rfl (wp_store_cell64 (rw_hdr_slice (h := h0) (by decide)
    (FullHdr.slice_oom h0) hm) fun m' hm' => hk m' ?_)
  have hbl := FullHdr.toBytes_length h0
  show (bytes hp (collectRewatchHdr h wl wu 1#64).toBytes ⋆ _) m'
  have hupd : h0.toBytes.take 760 ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
      h0.toBytes.drop (760 + 8) = (collectRewatchHdr h wl wu 1#64).toBytes :=
    FullHdr.set_oom_toBytes h0 1#64
  rw [← hupd, bytes_slice_replace hp h0.toBytes (Int.toBytes 8 (1#64 : BitVec 64).toInt) 760 8
    (hbl.symm ▸ (by decide)) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide)), sep_assoc]
  exact hm'

private theorem rw_entry_step {k : Val i64 → Val i64 → Val i64 → Expr Val Cont [.bool]}
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k h.arena h.values h.level) m) :
    wp Γ Q X (
      .let_ (Op.mk (.add i64) (.var hp, .imm 112, ())) fun p1 => .load i64 (.var p1.fst) fun ar =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 64, ())) fun p2 => .load i64 (.var p2.fst) fun vals =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 80, ())) fun p3 => .load i64 (.var p3.fst) fun lvl =>
      k ar vals lvl) m :=
  rw_ld_hdr (by decide) (FullHdr.slice_arena h) hm <|
  rw_ld_hdr (by decide) (FullHdr.slice_values h) hm <|
  rw_ld_hdr (by decide) (FullHdr.slice_level h) hm hk

private theorem rw_ld_ar_k {p c : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (h64 : p + c < 2 ^ 64) (hlt : p + c < ar.length)
    (hm : RwMem hp h wl wu oom ar vals lvl wvec wstk wsort R m)
    (hk : wp Γ Q X (k (ar[p + c]'hlt)) m) :
    wp Γ Q X (rwArK h.arena (BitVec.ofNat 64 p) (BitVec.ofNat 64 c) fun pa =>
      .load i32 (.var pa.fst) k) m :=
  head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (rw_addr_add_k h64) hlt (sep_rot2 hm) hk

private theorem rw_st_ar_k {p c : Nat} {v : Arg Val i32} {val : BitVec 32}
    {k : Expr Val Cont [.bool]} (hv : v.val = val) (h64 : p + c < 2 ^ 64) (hlt : p + c < ar.length)
    (hm : RwMem hp h wl wu oom ar vals lvl wvec wstk wsort R m)
    (hk : ∀ m', RwMem hp h wl wu oom (ar.set (p + c) val) vals lvl wvec wstk wsort R m' →
      wp Γ Q X k m') :
    wp Γ Q X (rwArK h.arena (BitVec.ofNat 64 p) (BitVec.ofNat 64 c) fun pa =>
      .store (t := i32) v (.var pa.fst) k) m :=
  head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (rw_addr_add_k h64) hlt (sep_rot2 hm)
      (fun m' hm' => hk m' (sep_rot2 (hv ▸ hm')))

private theorem rw_ld_ar3_u {p : Nat} {idx : BitVec 32} {k : Val i32 → Expr Val Cont [.bool]}
    (h64 : p + 3 + idx.toNat < 2 ^ 64) (hlt : p + 3 + idx.toNat < ar.length)
    (hm : RwMem hp h wl wu oom ar vals lvl wvec wstk wsort R m)
    (hk : wp Γ Q X (k (ar[p + 3 + idx.toNat]'hlt)) m) :
    wp Γ Q X (rwAr3U h.arena (BitVec.ofNat 64 p) idx fun pa => .load i32 (.var pa.fst) k) m :=
  head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (rw_addr_add3_u32 h64) hlt (sep_rot2 hm) hk

private theorem rw_st_ar3_u {p : Nat} {idx : BitVec 32} {v : Arg Val i32} {val : BitVec 32}
    {k : Expr Val Cont [.bool]} (hv : v.val = val) (h64 : p + 3 + idx.toNat < 2 ^ 64)
    (hlt : p + 3 + idx.toNat < ar.length)
    (hm : RwMem hp h wl wu oom ar vals lvl wvec wstk wsort R m)
    (hk : ∀ m',
      RwMem hp h wl wu oom (ar.set (p + 3 + idx.toNat) val) vals lvl wvec wstk wsort R m' →
      wp Γ Q X k m') :
    wp Γ Q X (rwAr3U h.arena (BitVec.ofNat 64 p) idx fun pa =>
      .store (t := i32) v (.var pa.fst) k) m :=
  head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (rw_addr_add3_u32 h64) hlt (sep_rot2 hm)
      (fun m' hm' => hk m' (sep_rot2 (hv ▸ hm')))

private theorem rw_val_cmp0 {o : CmpOp} {idx : BitVec 32}
    {k : Tup Val [.bool] → Expr Val Cont [.bool]} (hlt : idx.toNat < vals.length)
    (hm : RwMem hp h wl wu oom ar vals lvl wvec wstk wsort R m)
    (hk : ∀ b : Bool, wp Γ Q X (k (b, ())) m) :
    wp Γ Q X (rwValCmp0 h.values o idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| wp_load_array (t := i8) (by decide)
    (congrArg (h.values + ·) <| BitVec.eq_of_toNat_eq <| by
      dsimp only [Arg.val]; rw [Common.bv32_setWidth64_toNat, show i8.bytes = 1 from rfl,
        Nat.one_mul, Common.bv64_ofNat_toNat (Nat.lt_trans idx.isLt (by decide))]) hlt
    (sep_rot3 hm) <|
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_bits rfl rfl (hk _)

private theorem rw_ld_val_jnz0 {o : CmpOp} {idx : BitVec 32} {e₁ e₂ : Expr Val Cont [.bool]}
    (hlt : idx.toNat < vals.length) (hm : RwMem hp h wl wu oom ar vals lvl wvec wstk wsort R m)
    (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (rwValCmp0 h.values o idx fun d => .jnz (.var d.fst) e₁ e₂) m :=
  rw_val_cmp0 hlt hm fun _ => head_wp_jnz rfl (fun _ => hT) (fun _ => hF)

private theorem rw_ld_ar_val_cmp0 {o : CmpOp} {p c : Nat}
    {k : Tup Val [.bool] → Expr Val Cont [.bool]} (h64 : p + c < 2 ^ 64) (ha : p + c < ar.length)
    (hv : (ar[p + c]'ha).toNat < vals.length)
    (hm : RwMem hp h wl wu oom ar vals lvl wvec wstk wsort R m)
    (hk : ∀ b : Bool, wp Γ Q X (k (b, ())) m) :
    wp Γ Q X (rwArK h.arena (BitVec.ofNat 64 p) (BitVec.ofNat 64 c) fun pa =>
      .load i32 (.var pa.fst) fun li => rwValCmp0 h.values o li k) m :=
  rw_ld_ar_k h64 ha hm <| rw_val_cmp0 hv hm hk

private theorem rw_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem rw_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))

private theorem rw_jnz_cmp_any {o : CmpOp} {n : Nat} {a b : Arg Val (.bits n)}
    {e₁ e₂ : Expr Val Cont [.bool]} (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp o (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl (fun _ => hT) (fun _ => hF)

private theorem rw_call_rank (hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec)
    {lit : BitVec 32} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hv : lit.toNat < vals.length) (hl : lit.toNat / 2 < lvl.length)
    (hm : RwMem hp h wl wu oom ar vals lvl wvec wstk wsort R m)
    (hk : ∀ r : BitVec 64, wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64]) "kissat_collect_lit_rank"
      (.var h.values, .var h.level, .var lit, ()) k) m :=
  head_wp_call rfl (hRank (h.values, h.level, lit, ()) m _ X
    ⟨vals, lvl, _, hv, hl, sep_to_rank4 hm, hk⟩)

private theorem rw_join_pure0 {b : Tup Val [] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[]] → Expr Val Cont [.bool]}
    (hbody : wp Γ Q X (b ()) m)
    (hentry : ∀ J : Cont [], J () m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => Blocks.cons b Blocks.nil) entry) m :=
  wp_join_group (fun _ m' => m' = m) (fun _ _ _ hm => hm ▸ hbody)
    (fun J hJ => hentry J (hJ () m rfl))

private theorem rw_join_ar {b : Tup Val [] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[]] → Expr Val Cont [.bool]}
    (P : List (BitVec 32) → Mem 64 → Prop)
    (hbody : ∀ ar' m', P ar' m' → wp Γ Q X (b ()) m')
    (hentry : ∀ J : Cont [], (∀ ar' m', P ar' m' → J () m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => Blocks.cons b Blocks.nil) entry) m :=
  wp_join_group (fun _ m' => ∃ ar', P ar' m')
    (fun _ _ m' hx => Exists.elim hx fun ar' hp => hbody ar' m' hp)
    (fun J hJ => hentry J fun ar' m' hp => hJ () m' ⟨ar', hp⟩)

private theorem rw_join_i32_ar {b : Tup Val [i32] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[i32]] → Expr Val Cont [.bool]}
    (P : List (BitVec 32) → Mem 64 → Prop)
    (hbody : ∀ (v : BitVec 32) ar' m', P ar' m' → wp Γ Q X (b (v, ())) m')
    (hentry : ∀ J : Cont [i32], (∀ v ar' m', P ar' m' → J (v, ()) m') →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => Blocks.cons b Blocks.nil) entry) m :=
  wp_join_group (fun _ m' => ∃ ar', P ar' m')
    (fun _ xs m' hx => Exists.elim hx fun ar' hp => hbody xs.fst ar' m' hp)
    (fun J hJ => hentry J fun v ar' m' hp => hJ (v, ()) m' ⟨ar', hp⟩)

private theorem rw_join_i32_i32_pure {b : Tup Val [i32, i32] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[i32, i32]] → Expr Val Cont [.bool]}
    (P : Nat → Prop)
    (hbody : ∀ ii i1, P i1 → wp Γ Q X (b (ii, BitVec.ofNat 32 i1, ())) m)
    (hentry : ∀ J : Cont [i32, i32], (∀ ii i1, P i1 → J (ii, BitVec.ofNat 32 i1, ()) m) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i32, i32]]) (fun _ => Blocks.cons b Blocks.nil) entry) m :=
  wp_join_group (fun xs m' => m' = m ∧ ∃ i1, xs = (xs.fst, BitVec.ofNat 32 i1, ()) ∧ P i1)
    (fun _ xs _ hx => hx.1 ▸ Exists.elim hx.2 fun i1 hi => hi.1.symm ▸ hbody xs.fst i1 hi.2)
    (fun J hJ => hentry J fun ii i1 hp => hJ (ii, BitVec.ofNat 32 i1, ()) m ⟨rfl, i1, rfl, hp⟩)

private theorem rw_join_oom {b : Tup Val [] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[]] → Expr Val Cont [.bool]}
    (P : List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (hbody : ∀ wv ws wr wl wu mO, P wv ws wr wl wu mO → wp Γ Q X (b ()) mO)
    (hentry : ∀ J : Cont [],
      (∀ wv ws wr wl wu mO, P wv ws wr wl wu mO → J () mO) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => Blocks.cons b Blocks.nil) entry) m :=
  wp_join_group (fun _ mO => ∃ wv ws wr wl wu, P wv ws wr wl wu mO)
    (fun _ _ mO hx =>
      Exists.elim hx fun wv hx => Exists.elim hx fun ws hx => Exists.elim hx fun wr hx =>
      Exists.elim hx fun wl hx => Exists.elim hx fun wu hp => hbody wv ws wr wl wu mO hp)
    (fun J hJ => hentry J fun wv ws wr wl wu mO hp => hJ () mO ⟨wv, ws, wr, wl, wu, hp⟩)

private theorem rw_while_break3_pure
    {ob : Tup Val [i32, i32, i64] → Expr Val Cont [.bool]}
    {ib : Tup Cont [[i32, i32, i64]] → Tup Cont [[i32, i32, i64]] →
      Tup Val [i32, i32, i64] → Expr Val Cont [.bool]}
    {ie : Tup Cont [[i32, i32, i64]] → Tup Cont [[i32, i32, i64]] → Expr Val Cont [.bool]}
    (sz : Nat) (BInv : Nat → Prop) (LInv : Nat → Nat → Prop)
    (hafter : ∀ (ib0 iBest : Nat) (rb : BitVec 64), BInv iBest →
      wp Γ Q X (ob (BitVec.ofNat 32 ib0, BitVec.ofNat 32 iBest, rb, ())) m)
    (hbody : ∀ (B L : Cont [i32, i32, i64]) (ii iBest : Nat) (rcur : BitVec 64),
      (∀ ib0 iBestB rb, BInv iBestB →
        B (BitVec.ofNat 32 ib0, BitVec.ofNat 32 iBestB, rb, ()) m) →
      (∀ ii' iBest' rcur', sz - ii' < sz - ii → LInv ii' iBest' →
        L (BitVec.ofNat 32 ii', BitVec.ofNat 32 iBest', rcur', ()) m) →
      LInv ii iBest →
      wp Γ Q X (ib (B, ()) (L, ()) (BitVec.ofNat 32 ii, BitVec.ofNat 32 iBest, rcur, ())) m)
    (hentry : ∀ (B L : Cont [i32, i32, i64]),
      (∀ ii iBest rcur, LInv ii iBest →
        L (BitVec.ofNat 32 ii, BitVec.ofNat 32 iBest, rcur, ()) m) →
      wp Γ Q X (ie (B, ()) (L, ())) m) :
    wp Γ Q X (.group (sig := [[i32, i32, i64]]) (fun _ => Blocks.cons ob Blocks.nil)
      (fun oJs => .group (sig := [[i32, i32, i64]])
        (fun iJs => Blocks.cons (ib oJs iJs) Blocks.nil) (ie oJs))) m :=
  wp_loop_break_group
    (fun xs m' => m' = m ∧ ∃ ib0 iBest rb,
      (BitVec.ofNat 32 ib0, BitVec.ofNat 32 iBest, rb, ()) = xs ∧ BInv iBest)
    (fun n xs m' => m' = m ∧ ∃ ii iBest rcur,
      (BitVec.ofNat 32 ii, BitVec.ofNat 32 iBest, rcur, ()) = xs ∧ sz - ii = n ∧ LInv ii iBest)
    (fun _ _ _ hx => hx.1 ▸ Exists.elim hx.2 fun ib0 hx => Exists.elim hx fun iBest hx =>
      Exists.elim hx fun rb hb => hb.1 ▸ hafter ib0 iBest rb hb.2)
    (fun B L _ _ _ hB hL hx => hx.1 ▸ Exists.elim hx.2 fun ii hx => Exists.elim hx fun iBest hx =>
      Exists.elim hx fun rcur hl => hl.1 ▸ hbody B L ii iBest rcur
        (fun ib0 iBestB rb hb => hB _ m ⟨rfl, ib0, iBestB, rb, rfl, hb⟩)
        (fun ii' iBest' rcur' hlt hl' =>
          hL (sz - ii') _ m (hl.2.1 ▸ hlt) ⟨rfl, ii', iBest', rcur', rfl, rfl, hl'⟩) hl.2.2)
    (fun B L _ hL => hentry B L fun ii iBest rcur hl =>
      hL (sz - ii) _ m ⟨rfl, ii, iBest, rcur, rfl, rfl, hl⟩)

private theorem rw_while_outer
    {body : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[i64]] → Expr Val Cont [.bool]}
    (alen : Nat)
    (Inv : Nat → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 32) → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (hentry : ∀ J : Cont [i64],
      (∀ p ar wv ws wr wl wu m', Inv p ar wv ws wr wl wu m' → J (BitVec.ofNat 64 p, ()) m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont [i64]) p ar wv ws wr wl wu mp,
      Inv p ar wv ws wr wl wu mp →
      (∀ p' ar' wv' ws' wr' wl' wu' m', alen - p' < alen - p →
        Inv p' ar' wv' ws' wr' wl' wu' m' → J (BitVec.ofNat 64 p', ()) m') →
      wp Γ Q X (body (J, ()) (BitVec.ofNat 64 p, ())) mp) :
    wp Γ Q X (.group (sig := [[i64]]) (fun Js => Blocks.cons (body Js) Blocks.nil) entry) m :=
  wp_loop_group
    (fun n xs m' => ∃ p ar wv ws wr wl wu,
      (BitVec.ofNat 64 p, ()) = xs ∧ alen - p = n ∧ Inv p ar wv ws wr wl wu m')
    (fun J _ _ mp ih hx =>
      Exists.elim hx fun p hx => Exists.elim hx fun ar hx => Exists.elim hx fun wv hx =>
      Exists.elim hx fun ws hx => Exists.elim hx fun wr hx => Exists.elim hx fun wl hx =>
      Exists.elim hx fun wu hI =>
      hI.1 ▸ hbody J p ar wv ws wr wl wu mp hI.2.2 fun p' ar' wv' ws' wr' wl' wu' m' hlt hInv' =>
        ih (alen - p') _ m' (hI.2.1 ▸ hlt) ⟨p', ar', wv', ws', wr', wl', wu', rfl, rfl, hInv'⟩)
    (fun J hJ => hentry J fun p ar wv ws wr wl wu m' hInv =>
      hJ (alen - p) _ m' ⟨p, ar, wv, ws, wr, wl, wu, rfl, rfl, hInv⟩)

private theorem rw_rank_upd_wp (hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec)
    {li : BitVec 32} {ii iBest : Nat} {rcur : BitVec 64} {JsL : Cont [i32, i32, i64]}
    {P : Nat → Prop} (hv : li.toNat < vals.length) (hl : li.toNat / 2 < lvl.length)
    (hm : RwMem hp h wl wu oom ar vals lvl wvec wstk wsort R m)
    (hii : P ii) (hiB : P iBest)
    (hNext : ∀ iBest' rcur', P iBest' →
      JsL (BitVec.ofNat 32 (ii + 1), BitVec.ofNat 32 iBest', rcur', ()) m) :
    wp Γ Q X (rwRankUpd h.values h.level li (BitVec.ofNat 32 ii) (BitVec.ofNat 32 iBest)
      rcur JsL) m :=
  rw_call_rank hRank hv hl hm fun rk =>
    wp_join_group
      (fun xs m' => m' = m ∧ ∃ iB' r', (BitVec.ofNat 32 iB', r', ()) = xs ∧ P iB')
      (fun _ _ _ hx => hx.1 ▸ Exists.elim hx.2 fun iB' hx => Exists.elim hx fun r' hP =>
        hP.1 ▸ head_wp_add rfl rfl
          (head_wp_jump rfl (by dsimp only [T.vals, Arg.val]; rw [rw_bv32_ofNat_add1])
            (hNext iB' r' hP.2)))
      (fun Ju hJu => rw_jnz_cmp_any
        (head_wp_jump rfl rfl (hJu _ m ⟨rfl, ii, rk, rfl, hii⟩))
        (head_wp_jump rfl rfl (hJu _ m ⟨rfl, iBest, rcur, rfl, hiB⟩)))

private theorem rw_swap_if_ne_wp {p a b : Nat} {J : Cont []}
    (hb32 : b < 2 ^ 32) (ha64 : p + (3 + a) < 2 ^ 64) (hb64 : p + 3 + b < 2 ^ 64)
    (ha_lt : p + 3 + a < ar.length) (hb_lt : p + 3 + b < ar.length)
    (hm : RwMem hp h wl wu oom ar vals lvl wvec wstk wsort R m)
    (hSwap : ∀ m', RwMem hp h wl wu oom
        ((ar.set (p + 3 + a) (ar[p + 3 + b]'hb_lt)).set (p + 3 + b) (ar[p + 3 + a]'ha_lt))
        vals lvl wvec wstk wsort R m' → J () m')
    (hKeep : J () m) :
    wp Γ Q X (rwSwapIfNe h.arena (BitVec.ofNat 64 p) a (BitVec.ofNat 32 b) J) m := by
  have hb_to : (BitVec.ofNat 32 b).toNat = b := Common.bv32_ofNat_toNat hb32
  have ha_lt' : p + (3 + a) < ar.length := Nat.add_assoc p 3 a ▸ ha_lt
  have hb64' : p + 3 + (BitVec.ofNat 32 b).toNat < 2 ^ 64 := hb_to.symm ▸ hb64
  have hb_lt' : p + 3 + (BitVec.ofNat 32 b).toNat < ar.length := hb_to.symm ▸ hb_lt
  refine rw_jnz_cmp_any ?_ (head_wp_jump rfl rfl hKeep)
  refine rw_ld_ar_k ha64 ha_lt' hm <|
    head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    rw_ld_ar3_u hb64' hb_lt' hm <|
    wp_store_array (t := i32) (by decide) (rw_addr_add_k ha64) ha_lt' (sep_rot2 hm) fun m1 hm1 =>
    rw_st_ar3_u rfl hb64' (List.length_set.symm ▸ hb_lt') (sep_rot2 hm1) fun m2 hm2 =>
    head_wp_jump rfl rfl (hSwap m2 ?_)
  have h1 : (ar.set (p + (3 + a)) (ar[p + 3 + (BitVec.ofNat 32 b).toNat]'hb_lt')).set
      (p + 3 + (BitVec.ofNat 32 b).toNat) (ar[p + (3 + a)]'ha_lt') =
      (ar.set (p + 3 + a) (ar[p + 3 + b]'hb_lt)).set (p + 3 + b) (ar[p + 3 + a]'ha_lt) := by
    simp only [hb_to, Nat.add_assoc]
  exact h1 ▸ hm2

end HeadKit

/-! ## 3. Disjoint Continuation-Passing Phase Proofs -/

section Phases
variable {Γ : Env} {hp : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)}
variable {vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost}
variable {wl wu : BitVec 64} {ar wvec wstk wsort : List (BitVec 32)} {mp : Mem 64}
variable {start p sz : Nat}

private theorem rw_swap_clause_wp {a b : Nat} {J : Cont []}
    (hc : RwCtx Γ hp h F_cur vs R Q) (hstart : start ≤ p) (hfit : p + 3 + sz ≤ h.arena_len.toNat)
    (ha : a < sz) (hb : b < sz)
    (hS : RwClauseSt start p sz F_cur h vs hp R wl wu wvec wstk wsort ar mp)
    (hlt : RwWatchLt h.cur_vars.toNat p wvec wstk)
    (hJ : ∀ ar' m', RwClauseSt start p sz F_cur h vs hp R wl wu wvec wstk wsort ar' m' → J () m') :
    wp Γ Q X (rwSwapIfNe h.arena (BitVec.ofNat 64 p) a (BitVec.ofNat 32 b) J) mp := by
  have hfit_cap : p + 3 + sz ≤ h.arena_cap.toNat := Nat.le_trans hfit hc.halle
  have ha_lt : p + 3 + a < ar.length :=
    hS.1.1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left ha _) hfit_cap
  have hb_lt : p + 3 + b < ar.length :=
    hS.1.1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) hfit_cap
  exact rw_swap_if_ne_wp
    (rw_cap_lt32 (Nat.le_trans (Nat.le_add_left b _) (Nat.le_of_lt (hS.1.1 ▸ hb_lt))) hc.hac)
    (rw_cap_lt64 (Nat.add_assoc p 3 a ▸ (hS.1.1 ▸ Nat.le_of_lt ha_lt)) hc.hac)
    (rw_cap_lt64 (hS.1.1 ▸ Nat.le_of_lt hb_lt) hc.hac) ha_lt hb_lt hS.2
    (fun m' hm' => hJ _ m'
      ⟨rw_swap_ar_preserves hc.halle hstart hfit ha hb ha_lt hb_lt hS.1 hlt, hm'⟩)
    (hJ ar mp hS)

private theorem rw_i0_loop_wp {szv : BitVec 32} {r0 : BitVec 64}
    {afterExpr : Tup Val [i32, i32, i64] → Expr Val Cont [.bool]}
    (hc : RwCtx Γ hp h F_cur vs R Q) (hszv : szv.toNat = sz) (h3 : 3 ≤ sz) (hstart : start ≤ p)
    (hfit : p + 3 + sz ≤ h.arena_len.toNat)
    (hS : RwClauseSt start p sz F_cur h vs hp R wl wu wvec wstk wsort ar mp)
    (hAfter : ∀ (ii i0 : Nat) (rcur : BitVec 64), i0 < sz →
      wp Γ Q X (afterExpr (BitVec.ofNat 32 ii, BitVec.ofNat 32 i0, rcur, ())) mp) :
    wp Γ Q X (.group (sig := [[i32, i32, i64]]) (fun _ => Blocks.cons afterExpr Blocks.nil)
      fun JsB => .group (sig := [[i32, i32, i64]]) (fun JsL => Blocks.cons (fun st =>
        .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var st.fst, .var szv, ())) fun c =>
        .jnz (.var c.fst)
          (rwAr3U h.arena (BitVec.ofNat 64 p) st.fst fun p5 => .load i32 (.var p5.fst) fun li =>
           rwValCmp0 h.values .eq li fun c2 =>
           .jnz (.var c2.fst)
             (.jump JsB.fst (.var st.fst, .var st.fst, .var st.snd.snd.fst, ()))
             (rwRankUpd h.values h.level li st.fst st.snd.fst st.snd.snd.fst JsL.fst))
          (.jump JsB.fst (.var st.fst, .var st.snd.fst, .var st.snd.snd.fst, ()))) Blocks.nil)
      fun JsL => .jump JsL.fst (.imm 1, .imm 0, .var r0, ())) mp := by
  have hfit_cap : p + 3 + sz ≤ h.arena_cap.toNat := Nat.le_trans hfit hc.halle
  have hsz32 : sz < 2 ^ 32 := rw_cap_lt32 (Nat.le_trans (Nat.le_add_left sz _) hfit_cap) hc.hac
  have hng : arenaClauseGarb ar p = false :=
    ((hS.1.2.2.2.2.2.1 p (hS.1.2.2.2.2.1.1 ▸ hS.1.2.1)).2.2 hstart).1
  refine rw_while_break3_pure sz (fun i0 => i0 < sz) (fun ii i0 => 1 ≤ ii ∧ ii ≤ sz ∧ i0 < sz)
    (fun ib i0b rb hi0b => hAfter ib i0b rb hi0b) (fun B L ii i0 rcur hB hL hI => ?_)
    (fun _ L hL => head_wp_jump rfl rfl (hL 1 0 r0
      ⟨Nat.le_refl 1, Nat.le_trans (by decide : 1 ≤ 3) h3,
        Nat.lt_of_lt_of_le (by decide : 0 < 3) h3⟩))
  refine rw_jnz_ult (va := BitVec.ofNat 32 ii) (vb := szv) rfl rfl (fun hlt => ?_)
    (fun _ => head_wp_jump rfl rfl (hB ii i0 rcur hI.2.2))
  have hii_to : (BitVec.ofNat 32 ii).toNat = ii :=
    Common.bv32_ofNat_toNat (Nat.lt_of_le_of_lt hI.2.1 hsz32)
  have hii_lt : ii < sz := hszv ▸ hii_to ▸ hlt
  have hi_ar : p + 3 + (BitVec.ofNat 32 ii).toNat < ar.length :=
    hS.1.1.symm ▸ hii_to.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hii_lt _) hfit_cap
  have hi64 : p + 3 + (BitVec.ofNat 32 ii).toNat < 2 ^ 64 :=
    rw_cap_lt64 (hS.1.1 ▸ Nat.le_of_lt hi_ar) hc.hac
  have hbd := rw_lit_in_bounds hS.1.2.2.1 hS.1.2.1 hng hS.1.2.2.2.2.2.2.1
    (hii_to.symm ▸ hii_lt) hi_ar hc.hv hc.hlvl hc.hcv
  exact rw_ld_ar3_u hi64 hi_ar hS.2 <| rw_ld_val_jnz0 hbd.2.1 hS.2
    (head_wp_jump rfl rfl (hB ii ii rcur hii_lt)) <|
    rw_rank_upd_wp hc.rank hbd.2.1 hbd.2.2 hS.2 hii_lt hI.2.2 fun i0' rcur' hi0' =>
      hL (ii + 1) i0' rcur' (Nat.sub_lt_sub_left hii_lt (Nat.lt_succ_self ii))
        ⟨Nat.le_succ_of_le hI.1, Nat.succ_le_of_lt hii_lt, hi0'⟩

private theorem rw_i0_skel_wp {Ji0 : Cont [i32]} {kLoop : Tup Val [i64] → Expr Val Cont [.bool]}
    (hc : RwCtx Γ hp h F_cur vs R Q) (h3 : 3 ≤ sz) (hstart : start ≤ p)
    (hfit : p + 3 + sz ≤ h.arena_len.toNat)
    (hS : RwClauseSt start p sz F_cur h vs hp R wl wu wvec wstk wsort ar mp)
    (hLoop : ∀ r0 : BitVec 64, wp Γ Q X (kLoop (r0, ())) mp) (hSkip : Ji0 (1#32, ()) mp) :
    wp Γ Q X (rwArK h.arena (BitVec.ofNat 64 p) 3 fun q => .load i32 (.var q.fst) fun li =>
      rwValCmp0 h.values .ne li fun c =>
      .jnz (.var c.fst)
        (rwArK h.arena (BitVec.ofNat 64 p) 3 fun q2 => .load i32 (.var q2.fst) fun ld =>
         .call (as := [i64, i64, i32]) (bs := [i64]) "kissat_collect_lit_rank"
           (.var h.values, .var h.level, .var ld, ()) kLoop)
        (.jump Ji0 (.imm 1, ()))) mp := by
  have hfit_cap : p + 3 + sz ≤ h.arena_cap.toNat := Nat.le_trans hfit hc.halle
  have h0_lt : 0 < sz := Nat.lt_of_lt_of_le (by decide : 0 < 3) h3
  have hp3_lt : p + 3 < ar.length :=
    hS.1.1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left h0_lt (p + 3)) hfit_cap
  have hp3_64 : p + 3 < 2 ^ 64 := rw_cap_lt64 (hS.1.1 ▸ Nat.le_of_lt hp3_lt) hc.hac
  have hng : arenaClauseGarb ar p = false :=
    ((hS.1.2.2.2.2.2.1 p (hS.1.2.2.2.2.1.1 ▸ hS.1.2.1)).2.2 hstart).1
  have hbd := rw_lit_in_bounds hS.1.2.2.1 hS.1.2.1 hng hS.1.2.2.2.2.2.2.1 h0_lt hp3_lt
    hc.hv hc.hlvl hc.hcv
  exact rw_ld_ar_val_cmp0 hp3_64 hp3_lt hbd.2.1 hS.2 fun _ => head_wp_jnz rfl
    (fun _ => rw_ld_ar_k hp3_64 hp3_lt hS.2 <| rw_call_rank hc.rank hbd.2.1 hbd.2.2 hS.2 hLoop)
    (fun _ => head_wp_jump rfl rfl hSkip)

private theorem rw_i1_loop_wp {szv : BitVec 32} {sie1 : Bool} {r1 : BitVec 64}
    {JsA : Cont [i32, i32]} (hc : RwCtx Γ hp h F_cur vs R Q) (hszv : szv.toNat = sz)
    (h3 : 3 ≤ sz) (hstart : start ≤ p) (hfit : p + 3 + sz ≤ h.arena_len.toNat)
    (hS : RwClauseSt start p sz F_cur h vs hp R wl wu wvec wstk wsort ar mp)
    (hAfter : ∀ (ii : BitVec 32) (i1 : Nat), 1 ≤ i1 ∧ i1 < sz →
      JsA (ii, BitVec.ofNat 32 i1, ()) mp) :
    wp Γ Q X (.group (sig := [[i32, i32, i64]])
      (fun _ => Blocks.cons (fun b => .jump JsA (.var b.fst, .var b.snd.fst, ())) Blocks.nil)
      fun Js2 => .group (sig := [[i32, i32, i64]]) (fun JsL => Blocks.cons (fun p16 =>
        .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p16.fst, .var szv, ())) fun c =>
        .jnz (.var c.fst)
          (rwAr3U h.arena (BitVec.ofNat 64 p) p16.fst fun q5 => .load i32 (.var q5.fst) fun li =>
           .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
             rwRankUpd h.values h.level li p16.fst p16.snd.fst p16.snd.snd.fst JsL.fst) Blocks.nil)
           fun Jk => .jnz (.var sie1)
             (rwValCmp0 h.values .sge li fun c2 =>
              .jnz (.var c2.fst)
                (.jump Js2.fst (.var p16.fst, .var p16.fst, .var p16.snd.snd.fst, ()))
                (.jump Jk.fst ()))
             (.jump Jk.fst ()))
          (.jump Js2.fst (.var p16.fst, .var p16.snd.fst, .var p16.snd.snd.fst, ()))) Blocks.nil)
      fun JsL => .jump JsL.fst (.imm 2, .imm 1, .var r1, ())) mp := by
  have hfit_cap : p + 3 + sz ≤ h.arena_cap.toNat := Nat.le_trans hfit hc.halle
  have hsz32 : sz < 2 ^ 32 := rw_cap_lt32 (Nat.le_trans (Nat.le_add_left sz _) hfit_cap) hc.hac
  have hng : arenaClauseGarb ar p = false :=
    ((hS.1.2.2.2.2.2.1 p (hS.1.2.2.2.2.1.1 ▸ hS.1.2.1)).2.2 hstart).1
  refine rw_while_break3_pure sz (fun i1 => 1 ≤ i1 ∧ i1 < sz)
    (fun ii i1 => 2 ≤ ii ∧ ii ≤ sz ∧ 1 ≤ i1 ∧ i1 < sz)
    (fun ib i1b _ hi1 => head_wp_jump rfl rfl (hAfter (BitVec.ofNat 32 ib) i1b hi1))
    (fun B L ii i1 rcur hB hL hI => ?_)
    (fun _ L hL => head_wp_jump rfl rfl (hL 2 1 r1
      ⟨Nat.le_refl 2, Nat.le_trans (by decide : 2 ≤ 3) h3, Nat.le_refl 1,
        Nat.lt_of_lt_of_le (by decide : 1 < 3) h3⟩))
  have h1ii : 1 ≤ ii := Nat.le_trans (by decide : 1 ≤ 2) hI.1
  refine rw_jnz_ult (va := BitVec.ofNat 32 ii) (vb := szv) rfl rfl (fun hlt => ?_)
    (fun _ => head_wp_jump rfl rfl (hB ii i1 rcur hI.2.2))
  have hii_to : (BitVec.ofNat 32 ii).toNat = ii :=
    Common.bv32_ofNat_toNat (Nat.lt_of_le_of_lt hI.2.1 hsz32)
  have hii_lt : ii < sz := hszv ▸ hii_to ▸ hlt
  have hi_ar : p + 3 + (BitVec.ofNat 32 ii).toNat < ar.length :=
    hS.1.1.symm ▸ hii_to.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hii_lt _) hfit_cap
  have hi64 : p + 3 + (BitVec.ofNat 32 ii).toNat < 2 ^ 64 :=
    rw_cap_lt64 (hS.1.1 ▸ Nat.le_of_lt hi_ar) hc.hac
  have hbd := rw_lit_in_bounds hS.1.2.2.1 hS.1.2.1 hng hS.1.2.2.2.2.2.2.1
    (hii_to.symm ▸ hii_lt) hi_ar hc.hv hc.hlvl hc.hcv
  refine rw_ld_ar3_u hi64 hi_ar hS.2 <| rw_join_pure0 ?_ ?_
  · exact rw_rank_upd_wp hc.rank hbd.2.1 hbd.2.2 hS.2 ⟨h1ii, hii_lt⟩ hI.2.2 fun i1' rcur' hi1' =>
      hL (ii + 1) i1' rcur' (Nat.sub_lt_sub_left hii_lt (Nat.lt_succ_self ii))
        ⟨Nat.le_succ_of_le hI.1, Nat.succ_le_of_lt hii_lt, hi1'⟩
  · intro _ hJk
    exact head_wp_jnz rfl
      (fun _ => rw_ld_val_jnz0 hbd.2.1 hS.2
        (head_wp_jump rfl rfl (hB ii ii rcur ⟨h1ii, hii_lt⟩)) (head_wp_jump rfl rfl hJk))
      (fun _ => head_wp_jump rfl rfl hJk)

private theorem rw_i1_skel_wp {ii_v : BitVec 32} {Js1 : Cont []}
    {kSwap : Tup Val [i32, i32] → Tup Cont [[]] → Expr Val Cont [.bool]}
    {kLoop : Tup Val [.bool] → Tup Cont [[i32, i32]] → Tup Val [i64] → Expr Val Cont [.bool]}
    (hc : RwCtx Γ hp h F_cur vs R Q) (h3 : 3 ≤ sz) (hstart : start ≤ p)
    (hfit : p + 3 + sz ≤ h.arena_len.toNat)
    (hS : RwClauseSt start p sz F_cur h vs hp R wl wu wvec wstk wsort ar mp)
    (hJs1 : ∀ arS mS, RwClauseSt start p sz F_cur h vs hp R wl wu wvec wstk wsort arS mS →
      Js1 () mS)
    (hSwap : ∀ (ii : BitVec 32) (i1 : Nat) (Js_sw1 : Cont []), 1 ≤ i1 ∧ i1 < sz →
      (∀ arS mS, RwClauseSt start p sz F_cur h vs hp R wl wu wvec wstk wsort arS mS →
        Js_sw1 () mS) →
      wp Γ Q X (kSwap (ii, BitVec.ofNat 32 i1, ()) (Js_sw1, ())) mp)
    (hLoop : ∀ (sie1 : Bool) (JsA : Cont [i32, i32]) (r1 : BitVec 64),
      (∀ (ii : BitVec 32) (i1 : Nat), 1 ≤ i1 ∧ i1 < sz → JsA (ii, BitVec.ofNat 32 i1, ()) mp) →
      wp Γ Q X (kLoop (sie1, ()) (JsA, ()) (r1, ())) mp) :
    wp Γ Q X (rwArK h.arena (BitVec.ofNat 64 p) 3 fun q => .load i32 (.var q.fst) fun li =>
      rwValCmp0 h.values .sge li fun sie1 =>
      .group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun p11 =>
        .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump Js1 ()) Blocks.nil)
          fun Js_sw1 => kSwap p11 Js_sw1) Blocks.nil) fun JsA =>
      .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        rwArK h.arena (BitVec.ofNat 64 p) 4 fun p14 => .load i32 (.var p14.fst) fun ld =>
        .call (as := [i64, i64, i32]) (bs := [i64]) "kissat_collect_lit_rank"
          (.var h.values, .var h.level, .var ld, ()) fun p15 => kLoop sie1 JsA p15) Blocks.nil)
        fun Js1i =>
      .jnz (.var sie1.fst)
        (rwArK h.arena (BitVec.ofNat 64 p) 4 fun q3 => .load i32 (.var q3.fst) fun ld =>
         rwValCmp0 h.values .slt ld fun c =>
         .jnz (.var c.fst) (.jump Js1i.fst ()) (.jump JsA.fst (.var ii_v, .imm 1, ())))
        (.jump Js1i.fst ())) mp := by
  have hfit_cap : p + 3 + sz ≤ h.arena_cap.toNat := Nat.le_trans hfit hc.halle
  have h0_lt : 0 < sz := Nat.lt_of_lt_of_le (by decide : 0 < 3) h3
  have h1_lt : 1 < sz := Nat.lt_of_lt_of_le (by decide : 1 < 3) h3
  have hp3_lt : p + 3 < ar.length :=
    hS.1.1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left h0_lt (p + 3)) hfit_cap
  have hp4_lt : p + 4 < ar.length :=
    hS.1.1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1_lt (p + 3)) hfit_cap
  have hp3_64 : p + 3 < 2 ^ 64 := rw_cap_lt64 (hS.1.1 ▸ Nat.le_of_lt hp3_lt) hc.hac
  have hp4_64 : p + 4 < 2 ^ 64 := rw_cap_lt64 (hS.1.1 ▸ Nat.le_of_lt hp4_lt) hc.hac
  have hng : arenaClauseGarb ar p = false :=
    ((hS.1.2.2.2.2.2.1 p (hS.1.2.2.2.2.1.1 ▸ hS.1.2.1)).2.2 hstart).1
  have hbd3 := rw_lit_in_bounds hS.1.2.2.1 hS.1.2.1 hng hS.1.2.2.2.2.2.2.1 h0_lt hp3_lt
    hc.hv hc.hlvl hc.hcv
  have hbd4 := rw_lit_in_bounds hS.1.2.2.1 hS.1.2.1 hng hS.1.2.2.2.2.2.2.1 h1_lt hp4_lt
    hc.hv hc.hlvl hc.hcv
  refine rw_ld_ar_val_cmp0 hp3_64 hp3_lt hbd3.2.1 hS.2 fun sie1 =>
    rw_join_i32_i32_pure (fun i1 => 1 ≤ i1 ∧ i1 < sz) (fun ii i1 hi1 => ?_) (fun JsA hJsA => ?_)
  · exact rw_join_ar (RwClauseSt start p sz F_cur h vs hp R wl wu wvec wstk wsort)
      (fun arS mS hSS => head_wp_jump rfl rfl (hJs1 arS mS hSS))
      fun Js_sw1 hSw => hSwap ii i1 Js_sw1 hi1 hSw
  · refine rw_join_pure0 (rw_ld_ar_k hp4_64 hp4_lt hS.2 <|
      rw_call_rank hc.rank hbd4.2.1 hbd4.2.2 hS.2 fun r1 => hLoop sie1 JsA r1 hJsA)
      fun _ hJif1 => head_wp_jnz rfl
        (fun _ => rw_ld_ar_val_cmp0 hp4_64 hp4_lt hbd4.2.1 hS.2 fun _ =>
          head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl hJif1)
            (fun _ => head_wp_jump rfl rfl (hJsA ii_v 1 ⟨Nat.le_refl 1, h1_lt⟩)))
        (fun _ => head_wp_jump rfl rfl hJif1)

private theorem rw_push_one_wp {bound : Nat} {lit other : BitVec 32} {Js : Cont []}
    {kOk : Expr Val Cont [.bool]} (hc : RwCtx Γ hp h F_cur vs R Q)
    (har1 : ar.length = h.arena_cap.toNat)
    (hP : RwPushSt hp h F_cur vs R bound ar wvec wstk wsort wl wu mp)
    (hcr : (BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat = p ∧
      (BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat < 0x80000000 ∧
      BitVec.truncate 32 (BitVec.ofNat 64 p) ≠ 0xFFFFFFFF#32)
    (hcr_lt : (BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat < bound)
    (hcr_ref : (BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat ∈
      arenaClauseRefs ar h.arena_len.toNat)
    (hoth_lt : other.toNat < 2 * h.cur_vars.toNat)
    (hlit_mem : (ar[(BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat + 3]?.getD 0#32).toNat =
        lit.toNat ∨
      (ar[(BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat + 4]?.getD 0#32).toNat = lit.toNat)
    (hfresh : ∀ pr ∈ Arena.arenaWatchLargePairs wstk (watchOff wvec lit.toNat)
      (watchSize wvec lit.toNat), pr.2.toNat ≠ (BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat)
    (hJo : ∀ wvO wsO wrO wlO wuO mO,
      RwOomInv hp h F_cur vs R ar wvO wsO wrO wlO wuO mO → Js () mO)
    (hkOk : ∀ wvec1 wstk1 wsort1 wl1 wu1 m1,
      RwPushSt hp h F_cur vs R bound ar wvec1 wstk1 wsort1 wl1 wu1 m1 →
      (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
        watchSize wvec1 l = watchSize wvec l ∧
        ∀ k < watchSize wvec l, wstk1[watchOff wvec1 l + k]? = wstk[watchOff wvec l + k]?) →
      wp Γ Q X kOk m1) :
    wp Γ Q X (
      .let_ (Op.mk (.and i32) (.var other, .imm 2147483647, ())) fun w0 =>
      .let_ (Op.mk (.trunc 64 32) (.var (BitVec.ofNat 64 p), ())) fun cr =>
      .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch_impl"
        (.var hp, .var lit, .var w0.fst, .var cr.fst, .imm 2, ()) fun ok =>
      .jnz (.var ok.fst) kOk (.jump Js ())) mp := by
  have hw0 := rw_bv32_large_props other
  have hw0_lt : (other &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat :=
    rw_and_7fffffff_lt hoth_lt hc.hcv hc.hmx
  let vs0 := (((vs.set .arena ar).set .watch_vec wvec).set .watch_stk wstk).set .wsort wsort
  refine head_wp_and rfl rfl <| head_wp_trunc rfl (by decide) <|
    head_wp_call rfl (pushWatchImplRewatchSpec_of_spec hc.push _ mp _ X
      ⟨collectRewatchHdr h wl wu h.oom, vs0, R, hP.2.1.hdr,
        rewatch_arrLensOk_upd hc.hlen har1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1,
        hP.2.2.2.2.2.1.layout, fun h => absurd h (by decide), fun _ => ⟨hw0.2, hcr.2.2⟩,
        rewatchMem_to_push_pre (rwMem_to_l hP.1),
        fun ok1 wvec1 wstk1 wsort1 wl1 wu1 m1 hb1 hlen1 hlay1 hoth1 hok1 hfail1 hm1 => ?_⟩)
  have hwv1 : wvec1.length = 4 * h.max_vars.toNat := hlen1 .watch_vec (by decide)
  have hwl1 : wstk1.length = h.wcap.toNat := hlen1 .watch_stk (by decide)
  have hws1 : wsort1.length = 2 * h.max_vars.toNat := hlen1 .wsort (by decide)
  have hm1' := rwMem_of_l (rewatchMem_of_push_post hm1)
  have hw1' := rw_pushWatch_preserves_watchesInv hP.2.2.2.2.2.1 hlay1 hw0.1 hcr.2.1 hcr_ref hoth1
    hok1 (fun hf => (hfail1 hf).1)
  have hwok1 := rw_pushWatch_preserves_watchLargePairsOk hP.2.2.2.2.2.1 hP.2.2.2.2.2.2.1 hw0.1
    hw0_lt hcr_ref hlit_mem hfresh hoth1 hok1 (fun hf => (hfail1 hf).1)
  have hbm1 := rw_bounds_of_push hP.2.1 hb1
  refine head_wp_jnz rfl (fun hok1_t => ?_) (fun hok1_f => head_wp_jump rfl rfl
    (hJo wvec1 wstk1 wsort1 wl1 wu1 m1 ⟨hm1', hbm1, hwv1, hwl1, hws1, hw1', hwok1.2 hok1_f⟩))
  exact hkOk wvec1 wstk1 wsort1 wl1 wu1 m1
    ⟨hm1', hbm1, hwv1, hwl1, hws1, hw1', hwok1.1 hok1_t,
      rw_push1_hlt hP.2.2.2.2.2.2.2 hcr_lt hP.2.2.2.2.2.1 hw0.1 hoth1 (hok1 hok1_t)⟩ hoth1

private theorem rw_push_pair_wp {szv : BitVec 32} {nextJ : Cont [i64]}
    (hc : RwCtx Γ hp h F_cur vs R Q) (hszv : szv.toNat = sz) (h3 : 3 ≤ sz) (hstart : start ≤ p)
    (hfit : p + 3 + sz ≤ h.arena_len.toNat)
    (hbm : WatchArenaBounds (collectRewatchHdr h wl wu h.oom))
    (hwv_l : wvec.length = 4 * h.max_vars.toNat) (hwl_l : wstk.length = h.wcap.toNat)
    (hws_l : wsort.length = 2 * h.max_vars.toNat)
    (hS : RwClauseSt start p sz F_cur h vs hp R wl wu wvec wstk wsort ar mp)
    (hlt : RwWatchLt h.cur_vars.toNat p wvec wstk)
    (hNext : ∀ ar1 wvec2 wstk2 wsort2 wl2 wu2 m2,
      RwOuterInv start F_cur h vs hp R (p + 3 + sz) ar1 wvec2 wstk2 wsort2 wl2 wu2 m2 →
      nextJ (BitVec.ofNat 64 (p + 3 + sz), ()) m2) :
    wp Γ Q X (
      rwArK h.arena (BitVec.ofNat 64 p) 1 fun p8 => .store (t := i32) (.imm 2) (.var p8.fst)
        (rwArK h.arena (BitVec.ofNat 64 p) 3 fun p11 => .load i32 (.var p11.fst) fun ld1 =>
         rwArK h.arena (BitVec.ofNat 64 p) 4 fun p14 => .load i32 (.var p14.fst) fun ld2 =>
         .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
           .let_ (Op.mk (.add i64) (.var hp, .imm 760, ())) fun po =>
           .store (t := i64) (.imm 1) (.var po.fst) (.ret (.imm false, ()))) Blocks.nil) fun Js =>
         .let_ (Op.mk (.and i32) (.var ld2, .imm 2147483647, ())) fun w0a =>
         .let_ (Op.mk (.trunc 64 32) (.var (BitVec.ofNat 64 p), ())) fun cr1 =>
         .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch_impl"
           (.var hp, .var ld1, .var w0a.fst, .var cr1.fst, .imm 2, ()) fun ok1 =>
         .jnz (.var ok1.fst)
           (.let_ (Op.mk (.and i32) (.var ld1, .imm 2147483647, ())) fun w0b =>
            .let_ (Op.mk (.trunc 64 32) (.var (BitVec.ofNat 64 p), ())) fun cr2 =>
            .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch_impl"
              (.var hp, .var ld2, .var w0b.fst, .var cr2.fst, .imm 2, ()) fun ok2 =>
            .jnz (.var ok2.fst)
              (.let_ (Op.mk (.add i64) (.var (BitVec.ofNat 64 p), .imm 3, ())) fun pn1 =>
               .let_ (Op.mk (.zext 32 64) (.var szv, ())) fun pn2 =>
               .let_ (Op.mk (.add i64) (.var pn1.fst, .var pn2.fst, ())) fun pn3 =>
               .jump nextJ (.var pn3.fst, ()))
              (.jump Js.fst ()))
           (.jump Js.fst ()))) mp := by
  have hfit_cap : p + 3 + sz ≤ h.arena_cap.toNat := Nat.le_trans hfit hc.halle
  have hfit_64 : p + 3 + sz < 2 ^ 64 := rw_cap_lt64 hfit_cap hc.hac
  have hp1_lt : p + 1 < ar.length := hS.1.1.symm ▸ Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) p) (Nat.le_add_right _ _)) hfit_cap
  have hp1_64 : p + 1 < 2 ^ 64 := rw_cap_lt64 (hS.1.1 ▸ Nat.le_of_lt hp1_lt) hc.hac
  let ar1 := ar.set (p + 1) 2#32
  have hC1 := rw_set_p1_preserves hc.halle hstart h3 hfit hS.1 hlt
  have hp3_lt : p + 3 < ar1.length := hC1.1.symm ▸ Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 0 < 3) h3) (p + 3)) hfit_cap
  have hp4_lt : p + 4 < ar1.length := hC1.1.symm ▸ Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 1 < 3) h3) (p + 3)) hfit_cap
  have hp3_64 : p + 3 < 2 ^ 64 := rw_cap_lt64 (hC1.1 ▸ Nat.le_of_lt hp3_lt) hc.hac
  have hp4_64 : p + 4 < 2 ^ 64 := rw_cap_lt64 (hC1.1 ▸ Nat.le_of_lt hp4_lt) hc.hac
  let l0 := ar1[p + 3]'hp3_lt; let l1 := ar1[p + 4]'hp4_lt
  have hng1 : arenaClauseGarb ar1 p = false :=
    ((hC1.2.2.2.2.2.1 p (hC1.2.2.2.2.1.1 ▸ hC1.2.1)).2.2 hstart).1
  have hlits1 := rw_clause_first_two_lits (rw_arenaVarsNodup_of_perm hc.hnd hC1.2.2.2.2.1)
    hC1.2.2.1 hC1.2.1 hng1 hc.halle hC1.1 hC1.2.2.2.2.2.2.1 h3 hfit
  have hcr := rw_u32_ofNat_lt hc.hac (Nat.lt_of_lt_of_le rw_lt_add3_self hfit_cap)
  have hcr_lt : (BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat < p + 3 + sz :=
    Eq.subst (motive := fun x => x < p + 3 + sz) hcr.1.symm rw_lt_add3_self
  have hcr_ref : (BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat ∈
      arenaClauseRefs ar1 h.arena_len.toNat := hcr.1.symm ▸ hC1.2.1
  have hlit0_mem : (ar1[(BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat + 3]?.getD 0#32).toNat =
      l0.toNat ∨ (ar1[(BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat + 4]?.getD 0#32).toNat =
      l0.toNat := Or.inl (by rw [hcr.1, List.getElem?_eq_getElem hp3_lt, Option.getD_some])
  have hlit1_mem : (ar1[(BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat + 3]?.getD 0#32).toNat =
      l1.toNat ∨ (ar1[(BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat + 4]?.getD 0#32).toNat =
      l1.toNat := Or.inr (by rw [hcr.1, List.getElem?_eq_getElem hp4_lt, Option.getD_some])
  have hfresh1 : ∀ pr ∈ Arena.arenaWatchLargePairs wstk (watchOff wvec l0.toNat)
      (watchSize wvec l0.toNat), pr.2.toNat ≠ (BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat :=
    fun pr hpr => hcr.1.symm ▸ Nat.ne_of_lt (hlt l0.toNat hlits1.1 pr hpr)
  refine rw_st_ar_k rfl hp1_64 hp1_lt hS.2 fun m_s hm_s =>
    rw_ld_ar_k hp3_64 hp3_lt hm_s <| rw_ld_ar_k hp4_64 hp4_lt hm_s <|
    rw_join_oom (RwOomInv hp h F_cur vs R ar1) ?_ ?_
  · intro wvecO wstkO wsortO wlO wuO mO hO
    refine rw_st_oom hO.1 fun mF hmF => head_wp_ret rfl ?_
    exact hc.post false ar1 wvecO wstkO wsortO wlO wuO 1#64 mF (rw_bounds_oom hO.2.1)
      (rewatch_arrLensOk_upd hc.hlen hC1.1 hO.2.2.1 hO.2.2.2.1 hO.2.2.2.2.1)
      hC1.2.2.1 hO.2.2.2.2.2.1 hC1.2.2.2.2.1
      (fun r hr => ⟨(hC1.2.2.2.2.2.1 r hr).1, (hC1.2.2.2.2.2.1 r hr).2.1⟩) hC1.2.2.2.2.2.2.2.1
      (fun _ l hl => hO.2.2.2.2.2.2 l hl) (fun _ => rfl) (fun h => Bool.noConfusion h)
      (rewatchMem_to_arrSet (rwMem_to_l hmF))
  · intro _ hJo
    have hP0 : RwPushSt hp h F_cur vs R (p + 3 + sz) ar1 wvec wstk wsort wl wu m_s :=
      ⟨hm_s, hbm, hwv_l, hwl_l, hws_l, hC1.2.2.2.1, hC1.2.2.2.2.2.2.2.2,
        fun l hl pr hpr => rw_lt_add3 (hlt l hl pr hpr)⟩
    refine rw_push_one_wp hc hC1.1 hP0 hcr hcr_lt hcr_ref hlits1.2.1 hlit0_mem hfresh1 hJo
      fun wvec1 wstk1 wsort1 wl1 wu1 m1 hP1 hoth1 => ?_
    have hfresh2 : ∀ pr ∈ Arena.arenaWatchLargePairs wstk1 (watchOff wvec1 l1.toNat)
        (watchSize wvec1 l1.toNat),
        pr.2.toNat ≠ (BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat := by
      have ho := hoth1 l1.toNat hlits1.2.1 (Ne.symm hlits1.2.2)
      rw [ho.1, fb_wlp_congr ho.2]
      exact fun pr hpr => hcr.1.symm ▸ Nat.ne_of_lt (hlt l1.toNat hlits1.2.1 pr hpr)
    refine rw_push_one_wp hc hC1.1 hP1 hcr hcr_lt hcr_ref hlits1.1 hlit1_mem hfresh2 hJo
      fun wvec2 wstk2 wsort2 wl2 wu2 m2 hP2 _ => ?_
    refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_jump rfl (congrArg (·, ()) (rw_bv64_add3_zext_eq hszv hfit_64)) ?_
    refine hNext ar1 wvec2 wstk2 wsort2 wl2 wu2 m2 ⟨hP2.1,
      ⟨Nat.le_trans hstart rw_le_add3, hfit, fun hlt2' => ?_, hP2.2.1⟩,
      ⟨hC1.1, hP2.2.2.1, hP2.2.2.2.1, hP2.2.2.2.2.1⟩,
      ⟨hC1.2.2.1, hP2.2.2.2.2.2.1, hC1.2.2.2.2.1, hC1.2.2.2.2.2.1⟩,
      ⟨hC1.2.2.2.2.2.2.2.1, hP2.2.2.2.2.2.2.1, hP2.2.2.2.2.2.2.2⟩⟩
    exact rw_next_ref_mem hC1.2.2.1 ((hC1.2.2.2.2.2.1 p (hC1.2.2.2.2.1.1 ▸ hC1.2.1)).2.2 hstart).2
      hC1.2.1 hC1.2.2.2.2.2.2.1 hlt2'

private theorem rw_outer_skel_wp {start dst : BitVec 64} {m : Mem 64}
    {kPush : Val i64 → Tup Cont [[i64]] → Tup Val [i64] → Val i32 → Expr Val Cont [.bool]}
    {kI1 : Val i64 → Val i64 → Val i64 → Tup Cont [[]] → Tup Val [i64] → Val i32 →
      Tup Val [i32] → Expr Val Cont [.bool]}
    {kI0 : Val i64 → Val i64 → Val i64 → Tup Cont [[i32]] → Tup Val [i64] → Val i32 →
      Expr Val Cont [.bool]}
    (hc : RwCtx Γ hp h F_cur vs R Q) (hdst_eq : dst.toNat = h.arena_len.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h collectRewatchArrs vs ⋆ R) m)
    (hInv0 : RwOuterInv start.toNat F_cur h vs hp R start.toNat vs.arena vs.watch_vec
      vs.watch_stk vs.wsort h.wlen h.wusable m)
    (hPush : ∀ p sz (szv : BitVec 32) arS wvec wstk wsort wl wu mS (J : Cont [i64]),
      szv.toNat = sz → 3 ≤ sz → start.toNat ≤ p → p + 3 + sz ≤ h.arena_len.toNat →
      WatchArenaBounds (collectRewatchHdr h wl wu h.oom) →
      wvec.length = 4 * h.max_vars.toNat → wstk.length = h.wcap.toNat →
      wsort.length = 2 * h.max_vars.toNat →
      RwClauseSt start.toNat p sz F_cur h vs hp R wl wu wvec wstk wsort arS mS →
      RwWatchLt h.cur_vars.toNat p wvec wstk →
      (∀ ar2 wv2 ws2 wr2 wl2 wu2 m2,
        RwOuterInv start.toNat F_cur h vs hp R (p + 3 + sz) ar2 wv2 ws2 wr2 wl2 wu2 m2 →
        J (BitVec.ofNat 64 (p + 3 + sz), ()) m2) →
      wp Γ Q X (kPush h.arena (J, ()) (BitVec.ofNat 64 p, ()) szv) mS)
    (hI1 : ∀ p sz (szv ii_v : BitVec 32) ar0' wvec wstk wsort wl wu m0' (Js1 : Cont []),
      szv.toNat = sz → 3 ≤ sz → start.toNat ≤ p → p + 3 + sz ≤ h.arena_len.toNat →
      RwClauseSt start.toNat p sz F_cur h vs hp R wl wu wvec wstk wsort ar0' m0' →
      RwWatchLt h.cur_vars.toNat p wvec wstk →
      (∀ arS mS, RwClauseSt start.toNat p sz F_cur h vs hp R wl wu wvec wstk wsort arS mS →
        Js1 () mS) →
      wp Γ Q X (kI1 h.arena h.values h.level (Js1, ()) (BitVec.ofNat 64 p, ()) szv (ii_v, ())) m0')
    (hI0 : ∀ p sz (szv : BitVec 32) ar wvec wstk wsort wl wu mp (Ji0 : Cont [i32]),
      szv.toNat = sz → 3 ≤ sz → start.toNat ≤ p → p + 3 + sz ≤ h.arena_len.toNat →
      RwClauseSt start.toNat p sz F_cur h vs hp R wl wu wvec wstk wsort ar mp →
      RwWatchLt h.cur_vars.toNat p wvec wstk →
      (∀ v ar0' m0', RwClauseSt start.toNat p sz F_cur h vs hp R wl wu wvec wstk wsort ar0' m0' →
        Ji0 (v, ()) m0') →
      wp Γ Q X (kI0 h.arena h.values h.level (Ji0, ()) (BitVec.ofNat 64 p, ()) szv) mp) :
    wp Γ Q X (
      .let_ (Op.mk (.add i64) (.var hp, .imm 112, ())) fun p1 => .load i64 (.var p1.fst) fun ar =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 64, ())) fun p2 => .load i64 (.var p2.fst) fun vals =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 80, ())) fun p3 => .load i64 (.var p3.fst) fun lvl =>
      .group (sig := [[i64]]) (fun Js => Blocks.cons (fun p4 =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p4.fst, .var dst, ())) fun p5 =>
        .jnz (.var p5.fst)
          (rwArK ar p4.fst 2 fun p8 => .load i32 (.var p8.fst) fun sz =>
           .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => kPush ar Js p4 sz) Blocks.nil)
             fun Js1 =>
           .let_ (Op.mk (.cmp .uge i32 .bool rfl) (.var sz, .imm 3, ())) fun c3 =>
           .jnz (.var c3.fst)
             (.group (sig := [[i32]]) (fun _ => Blocks.cons
               (fun ii => kI1 ar vals lvl Js1 p4 sz ii) Blocks.nil) fun Ji0 =>
               kI0 ar vals lvl Ji0 p4 sz)
             (.jump Js1.fst ()))
          (.ret (.imm true, ()))) Blocks.nil)
      fun Js => .jump Js.fst (.var start, ())) m := by
  refine rw_entry_step (sep_assoc_r hm) <|
    rw_while_outer h.arena_len.toNat (RwOuterInv start.toNat F_cur h vs hp R) ?_ ?_
  · intro _ hJ
    exact head_wp_jump rfl (by dsimp only [T.vals, Arg.val]; rw [rw_bv64_ofNat_toNat_eq])
      (hJ start.toNat vs.arena vs.watch_vec vs.watch_stk vs.wsort h.wlen h.wusable m hInv0)
  · intro J p ar wvec wstk wsort wl wu mp hI ih
    have hp_64 : p < 2 ^ 64 := rw_cap_lt64 (Nat.le_trans hI.2.1.2.1 hc.halle) hc.hac
    have hp_to : (BitVec.ofNat 64 p).toNat = p := Common.bv64_ofNat_toNat hp_64
    refine rw_jnz_ult (va := BitVec.ofNat 64 p) (vb := dst) rfl rfl (fun hlt_raw => ?_)
      (fun hge_raw => head_wp_ret rfl ?_)
    · have hlt : p < h.arena_len.toNat := hdst_eq ▸ hp_to ▸ hlt_raw
      have hp_ref : p ∈ arenaClauseRefs ar h.arena_len.toNat := hI.2.1.2.2.1 hlt
      have hrw := hI.2.2.2.1.1.refs_wf p hp_ref
      have hp2_lt : p + 2 < ar.length := hI.2.2.1.1.symm ▸ Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (by decide : 2 < 3) p) (Nat.le_trans hrw.1 hc.halle)
      have hp2_64 : p + 2 < 2 ^ 64 := rw_cap_lt64 (hI.2.2.1.1 ▸ Nat.le_of_lt hp2_lt) hc.hac
      refine rw_ld_ar_k hp2_64 hp2_lt hI.1 ?_
      let szv := ar[p + 2]'hp2_lt; let sz := szv.toNat
      have hsz_eq : arenaClauseSize ar p = sz := by
        unfold arenaClauseSize; rw [List.getElem?_eq_getElem hp2_lt, Option.getD_some]
      have h3 : 3 ≤ sz := hsz_eq ▸ hrw.2.1
      have hfit : p + 3 + sz ≤ h.arena_len.toNat := hsz_eq ▸ Nat.le_trans hrw.2.2.1 hrw.2.2.2.1
      have hS_p : RwClauseSt start.toNat p sz F_cur h vs hp R wl wu wvec wstk wsort ar mp :=
        ⟨⟨hI.2.2.1.1, hp_ref, hI.2.2.2.1.1, hI.2.2.2.1.2.1, hI.2.2.2.1.2.2.1,
          hI.2.2.2.1.2.2.2, hsz_eq, hI.2.2.2.2.1, hI.2.2.2.2.2.1⟩, hI.1⟩
      refine rw_join_ar (RwClauseSt start.toNat p sz F_cur h vs hp R wl wu wvec wstk wsort)
        (fun arS mS hSS => hPush p sz szv arS wvec wstk wsort wl wu mS J rfl h3 hI.2.1.1 hfit
          hI.2.1.2.2.2 hI.2.2.1.2.1 hI.2.2.1.2.2.1 hI.2.2.1.2.2.2 hSS hI.2.2.2.2.2.2
          fun ar2 wv2 ws2 wr2 wl2 wu2 m2 hInv2 =>
            ih (p + 3 + sz) ar2 wv2 ws2 wr2 wl2 wu2 m2
              (Nat.sub_lt_sub_left hlt rw_lt_add3_self) hInv2)
        fun Js1 hJs1 => rw_jnz_uge (va := szv) (vb := 3#32) rfl rfl (fun _ => ?_)
          (fun hlt3 => absurd h3 (Nat.not_le.mpr hlt3))
      refine rw_join_i32_ar (RwClauseSt start.toNat p sz F_cur h vs hp R wl wu wvec wstk wsort)
        (fun ii_v ar0' m0' hS0' => hI1 p sz szv ii_v ar0' wvec wstk wsort wl wu m0' Js1
          rfl h3 hI.2.1.1 hfit hS0' hI.2.2.2.2.2.2 hJs1)
        fun Ji0 hJi0 => hI0 p sz szv ar wvec wstk wsort wl wu mp Ji0 rfl h3 hI.2.1.1 hfit hS_p
          hI.2.2.2.2.2.2 hJi0
    · have hp_eq : p = h.arena_len.toNat := Nat.le_antisymm hI.2.1.2.1 (hdst_eq ▸ hp_to ▸ hge_raw)
      subst hp_eq
      exact hc.post true ar wvec wstk wsort wl wu h.oom mp hI.2.1.2.2.2
        (rewatch_arrLensOk_upd hc.hlen hI.2.2.1.1 hI.2.2.1.2.1 hI.2.2.1.2.2.1 hI.2.2.1.2.2.2)
        hI.2.2.2.1.1 hI.2.2.2.1.2.1 hI.2.2.2.1.2.2.1
        (fun r hr => ⟨(hI.2.2.2.1.2.2.2 r hr).1, (hI.2.2.2.1.2.2.2 r hr).2.1⟩) hI.2.2.2.2.1
        (fun _ l hl => hI.2.2.2.2.2.1 l hl) (fun h => Bool.noConfusion h) (fun _ => rfl)
        (rewatchMem_to_arrSet (rwMem_to_l hI.1))

end Phases

/-! ## 4. Main WP Soundness Theorem (`kissat_rewatch_clauses_range_wp`) -/

public theorem kissat_rewatch_clauses_range_wp (Γ : Env)
    (hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec)
    (hPush : Γ.Has "kissat_push_watch_impl" pushWatchImplSpec) :
    ∀ xs m Q X, rewatchClausesRangeSpec xs m Q X →
      Func.wp Γ kissat_rewatch_clauses_range_body xs m Q X := by
  rintro ⟨hp, start, dst, ⟨⟩⟩ m Q X ⟨h, F_cur, vs, R, hS⟩
  change BitVec 64 at hp start dst
  have hc : RwCtx Γ hp h F_cur vs R Q :=
    ⟨hRank, hPush, hS.1.arena_cap_lt, hS.1.arena_len_le, hS.1.hdr.max_vars_lt, hS.1.hdr.cur_vars_le,
      hS.2.1, hS.2.1 .values (by decide), hS.2.1 .level (by decide), hS.2.2.2.2.2.2.1,
      hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hInv0 : RwOuterInv start.toNat F_cur h vs hp R start.toNat vs.arena vs.watch_vec
      vs.watch_stk vs.wsort h.wlen h.wusable m :=
    ⟨rwMem_of_l (rewatchMem_of_arrSet hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      ⟨Nat.le_refl _, hS.2.2.1, hS.2.2.2.1, hS.1⟩,
      ⟨hS.2.1 .arena (by decide), hS.2.1 .watch_vec (by decide),
        hS.2.1 .watch_stk (by decide), hS.2.1 .wsort (by decide)⟩,
      ⟨hS.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.1,
        rw_arenaPermEq_refl h.arena_len.toNat vs.arena,
        fun r hr => ⟨rfl, rfl, fun hsr => hS.2.2.2.2.2.2.2.2.2.2.2.2.1 r hr hsr⟩⟩,
      ⟨hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.1⟩⟩
  have hdst_eq := hS.2.2.2.2.1
  have hm := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hS hRank hPush
  dsimp only [Func.wp, kissat_rewatch_clauses_range_body]
  refine rw_outer_skel_wp hc hdst_eq hm hInv0
    (fun p sz szv arS wvec wstk wsort wl wu mS J hszv h3 hst_p hfit hbm hwv hwl hws hSS hlt_p
        hNext =>
      rw_push_pair_wp hc hszv h3 hst_p hfit hbm hwv hwl hws hSS hlt_p hNext)
    (fun p sz szv ii_v ar0' wvec wstk wsort wl wu m0' Js1 hszv h3 hst_p hfit hS0' hlt_p hJs1 =>
      rw_i1_skel_wp hc h3 hst_p hfit hS0' hJs1
        (fun _ i1 _ hi1 hSw =>
          rw_swap_clause_wp hc hst_p hfit (Nat.lt_of_lt_of_le (by decide : 1 < 3) h3) hi1.2
            hS0' hlt_p hSw)
        (fun _ _ _ hJsA => rw_i1_loop_wp hc hszv h3 hst_p hfit hS0' hJsA))
    (fun p sz szv ar wvec wstk wsort wl wu mp Ji0 hszv h3 hst_p hfit hS_p hlt_p hJi0 =>
      rw_i0_skel_wp hc h3 hst_p hfit hS_p (fun _ =>
        rw_i0_loop_wp hc hszv h3 hst_p hfit hS_p fun ii i0 _ hi0 =>
          rw_join_ar (RwClauseSt start.toNat p sz F_cur h vs hp R wl wu wvec wstk wsort)
            (fun ar0' m0' hS0' => head_wp_jump rfl rfl (hJi0 (BitVec.ofNat 32 ii) ar0' m0' hS0'))
            fun _ hJsw0 =>
              rw_swap_clause_wp hc hst_p hfit (Nat.lt_of_lt_of_le (by decide : 0 < 3) h3) hi0
                hS_p hlt_p hJsw0)
        (hJi0 1#32 ar mp hS_p))

end LeanQbe.T.Examples.Kissat.Proofs.Collect
