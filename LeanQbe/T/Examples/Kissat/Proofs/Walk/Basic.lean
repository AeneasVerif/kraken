/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Decide.Base
public import LeanQbe.T.Examples.Kissat.Spec.Forward.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Decide.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.Std.ArrayView
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit

/-!
# Shared Pure, BitVec, `ArrSet` & Witness Helpers for `Proofs.Walk` (`Proofs.Walk.Basic`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Decide
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Decide
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Vivify

/-! ## 1. `ArrSet` Congruence, Length & Carve/Merge Helpers -/

public theorem walk_arrSet_congr_unowned {h h' : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (hc : h.CfgEq h') (hun : ∀ a, a ∉ sub → vs' a = vs a) :
    ArrSet h (as.filter (· ∉ sub)) vs = ArrSet h' (as.filter (· ∉ sub)) vs' := by
  rw [ArrSet.congr_hdr hc]
  exact ArrSet.congr_vals fun a ha => by
    simp only [List.mem_filter, decide_not, Bool.not_eq_true',
      decide_eq_false_iff_not] at ha
    exact (hun a ha.2).symm

public theorem walk_unowned_mono {sub as : List ArrayFieldTag} {vs vs' : ArrVals}
    (hsub : sub ⊆ as) (hun : ∀ a, a ∉ sub → vs' a = vs a) :
    ∀ a, a ∉ as → vs' a = vs a :=
  fun a ha => hun a (fun hs => ha (hsub hs))

public theorem walk_unowned_trans {as : List ArrayFieldTag} {vs₁ vs₂ vs₃ : ArrVals}
    (h₁₂ : ∀ a, a ∉ as → vs₂ a = vs₁ a) (h₂₃ : ∀ a, a ∉ as → vs₃ a = vs₂ a) :
    ∀ a, a ∉ as → vs₃ a = vs₁ a :=
  fun a ha => (h₂₃ a ha).trans (h₁₂ a ha)

public theorem walk_arrLensOk_set {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {a : ArrayFieldTag} {xs : List (Val a.elemTy)} (hlen : ArrLensOk h as vs)
    (hx : xs.length = (vs a).length) : ArrLensOk h as (vs.set a xs) := by
  intro b hb
  by_cases hba : b = a
  · subst hba; rw [ArrVals.get_set_self, hx]; exact hlen b hb
  · rw [ArrVals.get_set_ne (vs := vs) hba xs]; exact hlen b hb

public theorem walk_arrLensOk_merge {h h' : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (hcfg : h.CfgEq h') (hlen : ArrLensOk h as vs)
    (hlen' : ArrLensOk h' sub vs') (hun : ∀ a, a ∉ sub → vs' a = vs a) :
    ArrLensOk h' as vs' := fun a ha => by
  by_cases hs : a ∈ sub
  · exact hlen' a hs
  · have hl := arrLensOk_congr_hdr hcfg hlen a ha
    rw [hun a hs]; exact hl

public theorem walkHdrBounds_of_cfgEq {h h' : FullHdr} (hc : h.CfgEq h')
    (hb : WalkHdrBounds h) (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (hwl : h'.wlen = h.wlen)
    (hte : h'.trail_end = h.trail_end) (hpr : h'.propagated = h.propagated) :
    WalkHdrBounds h' :=
  have hmx : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hc
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hc
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hc
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hc
  { dense :=
      { max_vars_lt := by rw [hmx]; exact hb.dense.max_vars_lt
        arena_cap_lt := by rw [hac]; exact hb.dense.arena_cap_lt
        wcap_lt := by rw [hwc]; exact hb.dense.wcap_lt
        cur_vars_le := by rw [hcv, hmx]; exact hb.dense.cur_vars_le
        arena_len_le := by rw [hal, hac]; exact hb.dense.arena_len_le
        wlen_le := by rw [hwl, hwc]; exact hb.dense.wlen_le
        trail_end_le := by rw [hte, hcv]; exact hb.dense.trail_end_le
        propagated_le := by rw [hpr, hte]; exact hb.dense.propagated_le }
    scratch_cap_lt := by rw [hsc]; exact hb.scratch_cap_lt }

public theorem walk_carve {hp : BitVec 64} {h : FullHdr} {as sub : List ArrayFieldTag}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ as) (hnd : as.Nodup) (hnds : sub.Nodup)
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆ (ArrSet h (as.filter (· ∉ sub)) vs ⋆ R)) m := by
  rw [ArrSet.carve sub hsub hnd hnds] at hm
  simpa only [sep_assoc] using hm

public theorem walk_merge {hp : BitVec 64} {h h' : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ as) (hnd : as.Nodup) (hnds : sub.Nodup) (hcfg : h.CfgEq h')
    (hun : ∀ a, a ∉ sub → vs' a = vs a)
    (hm : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆ (ArrSet h (as.filter (· ∉ sub)) vs ⋆ R)) m) :
    (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ R) m := by
  rw [walk_arrSet_congr_unowned (as := as) hcfg hun] at hm
  rw [ArrSet.carve sub hsub hnd hnds]
  simpa only [sep_assoc] using hm

public theorem walk_carve_x {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {as sub : List ArrayFieldTag} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ as) (hnd : as.Nodup) (hnds : sub.Nodup)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h as vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆
      (array64 (hp - 2304#64) ext ⋆ ArrSet h (as.filter (· ∉ sub)) vs ⋆ R)) m := by
  rw [ArrSet.carve sub hsub hnd hnds] at hm
  framecalc using hm

public theorem walk_merge_x {hp : BitVec 64} {h h' : FullHdr} {ext : List (BitVec 64)}
    {as sub : List ArrayFieldTag} {vs vs' : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ as) (hnd : as.Nodup) (hnds : sub.Nodup) (hcfg : h.CfgEq h')
    (hun : ∀ a, a ∉ sub → vs' a = vs a)
    (hm : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (array64 (hp - 2304#64) ext ⋆ ArrSet h (as.filter (· ∉ sub)) vs ⋆ R)) m) :
    (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' as vs' ⋆ R) m := by
  rw [walk_arrSet_congr_unowned (as := as) hcfg hun] at hm
  rw [ArrSet.carve sub hsub hnd hnds]
  framecalc using hm

public theorem walk_carve_xin {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {as sub : List ArrayFieldTag} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ as) (hnd : as.Nodup) (hnds : sub.Nodup)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h as vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h sub vs ⋆
      (ArrSet h (as.filter (· ∉ sub)) vs ⋆ R)) m := by
  rw [ArrSet.carve sub hsub hnd hnds] at hm
  simpa only [sep_assoc] using hm

public theorem walk_merge_xin {hp : BitVec 64} {h h' : FullHdr} {ext : List (BitVec 64)}
    {as sub : List ArrayFieldTag} {vs vs' : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ as) (hnd : as.Nodup) (hnds : sub.Nodup) (hcfg : h.CfgEq h')
    (hun : ∀ a, a ∉ sub → vs' a = vs a)
    (hm : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (as.filter (· ∉ sub)) vs ⋆ R)) m) :
    (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' as vs' ⋆ R) m := by
  rw [walk_arrSet_congr_unowned (as := as) hcfg hun] at hm
  rw [ArrSet.carve sub hsub hnd hnds]
  simpa only [sep_assoc] using hm

/-! ## 2. BitVec, Array Split, `ArrayView`, `WalkTblExpsOk` & `WalkScrPrefixPres` -/

public theorem array_i32_split_at (a : BitVec 64) (xs : List (BitVec 32)) (k : Nat)
    (hk : k ≤ xs.length) :
    array (t := i32) a xs =
      (array (t := i32) a (xs.take k) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * k)) (xs.drop k)) :=
  Lib.SortKit.array_i32_split_at a xs k hk

public theorem array_i8_split_at (a : BitVec 64) (xs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ xs.length) :
    array (t := i8) a xs =
      (array (t := i8) a (xs.take k) ⋆
        array (t := i8) (a + BitVec.ofNat 64 k) (xs.drop k)) := by
  have h := (array_isArray i8 1 rfl).append a (xs.take k) (xs.drop k)
  simp only [Nat.one_mul, List.take_append_drop, List.length_take_of_le hk] at h
  exact h

public theorem bv64_add1_lt {x : BitVec 64} {n : Nat}
    (h1 : x.toNat < n) (h2 : n + 1 < 2 ^ 64) : (x + 1#64).toNat = x.toNat + 1 := by
  bv_omega

public theorem bv64_rshift32_lt {x : BitVec 64} : (x >>> 32#64).toNat < 2 ^ 32 := by
  change (x >>> (32 : Nat)).toNat < 2 ^ 32
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt; omega

public theorem bv64_shr2_add1_le {cv mv : Nat} (hcv_pos : 0 < cv) (hcv : cv ≤ mv)
    (hmv : mv < 2 * dimacsBound) :
    ((BitVec.ofNat 64 cv >>> BitVec.signExtend 64 2#32) + 1#64).toNat ≤ 2 * mv := by
  unfold dimacsBound at hmv
  have hsh : (BitVec.ofNat 64 cv >>> BitVec.signExtend 64 2#32).toNat = cv / 4 := by
    change (BitVec.ofNat 64 cv >>> (2 : Nat)).toNat = cv / 4
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow]
  rw [BitVec.toNat_add, hsh, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega)]
  omega

public theorem lit_pos_shl64 {r : BitVec 64} (hr : r.toNat < 2 * dimacsBound) :
    ((r <<< (1 : Nat)).setWidth 32).toNat = 2 * r.toNat := by
  unfold dimacsBound at hr
  have hsh : (r <<< (1 : Nat)).toNat = 2 * r.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_setWidth, hsh, Nat.mod_eq_of_lt (by omega)]

public theorem lit_neg_shl64 {r : BitVec 64} (hr : r.toNat < 2 * dimacsBound) :
    (((r <<< (1 : Nat)).setWidth 32) ||| 1#32).toNat = 2 * r.toNat + 1 := by
  unfold dimacsBound at hr
  exact bv32_lit_odd (by omega)

public theorem walkTblExpsOk_unpackU64ToU32 {tbl : List (BitVec 64)} {rest : List (BitVec 32)}
    (hlen : 1081 ≤ tbl.length) (hexp : (tbl[1080]?.getD 0#64).toNat ≤ 1080) :
    WalkTblExpsOk (unpackU64ToU32 tbl ++ rest) := by
  unfold WalkTblExpsOk
  have h2160 : 2160 < (unpackU64ToU32 tbl).length := by rw [unpackU64ToU32_length]; omega
  have h2161 : 2161 < (unpackU64ToU32 tbl).length := by rw [unpackU64ToU32_length]; omega
  rw [List.getElem?_append_left h2160, List.getElem?_append_left h2161]
  have hp0 : (unpackU64ToU32 tbl)[2160]? = some (u64ToU32Lo (tbl[1080]?.getD 0#64)) := by
    rw [List.getElem?_eq_getElem h2160, unpackU64ToU32_getElem_even tbl 1080 (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hp1 : (unpackU64ToU32 tbl)[2161]? = some (u64ToU32Hi (tbl[1080]?.getD 0#64)) := by
    rw [List.getElem?_eq_getElem h2161, unpackU64ToU32_getElem_odd tbl 1080 (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hp0, hp1, Option.getD_some, Option.getD_some]
  have hpair : ((u64ToU32Lo (tbl[1080]?.getD 0#64)).setWidth 64 |||
      (u64ToU32Hi (tbl[1080]?.getD 0#64)).setWidth 64 <<< 32) = tbl[1080]?.getD 0#64 := by
    rw [BitVec.or_comm]
    exact u32PairToU64_lo_hi (tbl[1080]?.getD 0#64)
  rwa [hpair]

public theorem walkTblExpsOk_to_tbl1080 {scr : List (BitVec 32)}
    (h : WalkTblExpsOk scr) (hl : 2200 ≤ scr.length) :
    ((packU32ToU64 (scr.take 2200))[1080]?.getD 0#64).toNat ≤ 1080 := by
  have htlen : (scr.take 2200).length = 2200 := List.length_take_of_le hl
  have hpk : 1080 < (packU32ToU64 (scr.take 2200)).length := by
    rw [packU32ToU64_length, htlen]; omega
  rw [List.getElem?_eq_getElem hpk, Option.getD_some,
    packU32ToU64_getElem (scr.take 2200) 1080 hpk]
  unfold u32PairToU64
  rw [BitVec.or_comm]
  have he0 : (scr.take 2200)[2160] = scr[2160]'(by omega) := List.getElem_take
  have he1 : (scr.take 2200)[2161] = scr[2161]'(by omega) := List.getElem_take
  rw [he0, he1]
  unfold WalkTblExpsOk at h
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    Option.getD_some, Option.getD_some] at h
  exact h

public theorem walkScrPrefixPres_refl (scr : List (BitVec 32)) : WalkScrPrefixPres scr scr :=
  fun _ _ => rfl

public theorem walkScrPrefixPres_trans {s1 s2 s3 : List (BitVec 32)}
    (h12 : WalkScrPrefixPres s1 s2) (h23 : WalkScrPrefixPres s2 s3) : WalkScrPrefixPres s1 s3 :=
  fun j hj => (h23 j hj).trans (h12 j hj)

public theorem walkScrPrefixPres_set_ge {scr : List (BitVec 32)} {k : Nat} {v : BitVec 32}
    (hk : 2200 ≤ k) : WalkScrPrefixPres scr (scr.set k v) :=
  fun j hj => List.getElem?_set_ne (by omega)

public theorem walkTblExpsOk_of_prefixPres {scr scr' : List (BitVec 32)}
    (hp : WalkScrPrefixPres scr scr') (ht : WalkTblExpsOk scr) : WalkTblExpsOk scr' := by
  unfold WalkTblExpsOk at ht ⊢
  rwa [hp 2160 (by omega), hp 2161 (by omega)]

/-! ## 3. `CoreWitnessInv`, `ArenaRefsGarbPerm` & Decision Preservation Helpers -/

public theorem arenaRefsGarbPerm_refl {alen : Nat} {ar : List (BitVec 32)} :
    ArenaRefsGarbPerm alen ar ar :=
  ⟨rfl, fun _ _ => ⟨rfl, fun hg => hg, List.Perm.refl _⟩⟩

public theorem arenaRefsGarbPerm_trans {alen : Nat} {a b c : List (BitVec 32)}
    (h12 : ArenaRefsGarbPerm alen a b) (h23 : ArenaRefsGarbPerm alen b c) :
    ArenaRefsGarbPerm alen a c := by
  refine ⟨h23.1.trans h12.1, fun r hr => ?_⟩
  have h1 := h12.2 r hr
  have h2 := h23.2 r (h12.1 ▸ hr)
  exact ⟨h2.1.trans h1.1, fun hg => h2.2.1 (h1.2.1 hg), h2.2.2.trans h1.2.2⟩

public theorem arenaPermEq_to_arenaRefsGarbPerm {alen : Nat} {a b : List (BitVec 32)}
    (hp : ArenaPermEq alen a b) : ArenaRefsGarbPerm alen a b :=
  ⟨hp.1, fun r hr =>
    let hm := hp.2 r hr
    ⟨hm.1, fun hg => by rw [hm.2.1]; exact hg, hm.2.2⟩⟩

public theorem walk_arenaVarsNodup_of_perm {alen : Nat} {ar ar' : List (BitVec 32)}
    (hperm : ArenaRefsGarbPerm alen ar ar') (hnd : ArenaVarsNodup alen ar) :
    ArenaVarsNodup alen ar' := fun r hr hng => by
  rw [hperm.1] at hr
  have hmeta := hperm.2 r hr
  have hng0 : arenaClauseGarb ar r = false := by
    cases hg : arenaClauseGarb ar r
    · rfl
    · have h1 := hmeta.2.1 hg; rw [hng] at h1; cases h1
  exact (hmeta.2.2.map (· / 2)).nodup_iff.mpr (hnd r hr hng0)

public theorem walk_coreWitnessInv_congr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {A B : ArrVals} (hw : CoreWitnessInv F0 F_cur h A)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hcl : h'.cur_level = h.cur_level) (hdm : h'.dense_mode = h.dense_mode)
    (hin : h'.inconsistent = h.inconsistent)
    (e1 : B.values = A.values) (e2 : B.level = A.level) (e3 : B.reason = A.reason)
    (e4 : B.trail = A.trail) (e5 : B.trail_pos = A.trail_pos)
    (e6 : B.frame_trail = A.frame_trail) (e7 : B.arena = A.arena)
    (e8 : B.watch_vec = A.watch_vec) (e9 : B.watch_stk = A.watch_stk) :
    CoreWitnessInv F0 F_cur h' B := by
  have hw' : CoreWitnessInv F0 F_cur h B := by
    cases A; cases B
    simp only at e1 e2 e3 e4 e5 e6 e7 e8 e9
    subst e1 e2 e3 e4 e5 e6 e7 e8 e9
    exact
      { ext_sound := hw.ext_sound, inconsistent_sound := hw.inconsistent_sound,
        arena := hw.arena, watches := hw.watches, cur_level_le := hw.cur_level_le,
        trail_lits_lt := hw.trail_lits_lt, trail_vars_nodup := hw.trail_vars_nodup,
        vals_domain := hw.vals_domain, vals_neg_iff := hw.vals_neg_iff,
        trail_vals_true := hw.trail_vals_true, vals_pos_on_trail := hw.vals_pos_on_trail,
        vals_lvl_le := hw.vals_lvl_le,
        dec_earliest := hw.dec_earliest, levels_inhabited := hw.levels_inhabited,
        vals_level0_sound := hw.vals_level0_sound, trail_pos_inv := hw.trail_pos_inv,
        vals_level0_rsn_none := hw.vals_level0_rsn_none, frame_trail_lt := hw.frame_trail_lt,
        frame_trail_mono := hw.frame_trail_mono,
        frame_trail_before_lt := hw.frame_trail_before_lt, reason_inv := hw.reason_inv,
        reason_lit_mem := hw.reason_lit_mem, srch_ok := hw.srch_ok }
  exact
    { ext_sound := hcv ▸ hw'.ext_sound
      inconsistent_sound := hin ▸ hw'.inconsistent_sound
      arena := hcv ▸ hal ▸ hw'.arena
      watches := hcv ▸ hal ▸ hwl ▸ hdm ▸ hw'.watches
      cur_level_le := hcl ▸ hte ▸ hw'.cur_level_le
      trail_lits_lt := hte ▸ hcv ▸ hw'.trail_lits_lt
      trail_vars_nodup := hte ▸ hw'.trail_vars_nodup
      vals_domain := hcv ▸ hw'.vals_domain
      vals_neg_iff := hcv ▸ hw'.vals_neg_iff
      trail_vals_true := hte ▸ hw'.trail_vals_true
      vals_pos_on_trail := hcv ▸ hte ▸ hw'.vals_pos_on_trail
      vals_lvl_le := hcv ▸ hcl ▸ hw'.vals_lvl_le
      dec_earliest := hte ▸ hw'.dec_earliest
      levels_inhabited := hcl ▸ hte ▸ hw'.levels_inhabited
      vals_level0_sound := hcv ▸ hw'.vals_level0_sound
      trail_pos_inv := hte ▸ hw'.trail_pos_inv
      vals_level0_rsn_none := hcv ▸ hw'.vals_level0_rsn_none
      frame_trail_lt := hcl ▸ hte ▸ hw'.frame_trail_lt
      frame_trail_mono := hcl ▸ hw'.frame_trail_mono
      frame_trail_before_lt := hcl ▸ hw'.frame_trail_before_lt
      reason_inv := hte ▸ hcv ▸ hal ▸ hw'.reason_inv
      reason_lit_mem := hte ▸ hw'.reason_lit_mem
      srch_ok := hal ▸ hw'.srch_ok }

public theorem walk_coreWitnessInv_of_arenaPermEq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hcl0 : h.cur_level = 0#64)
    (hcv : h'.cur_vars = h.cur_vars) (_hal : h'.arena_len = h.arena_len)
    (hte : h'.trail_end = h.trail_end) (hcl : h'.cur_level = h.cur_level)
    (hin : h'.inconsistent = h.inconsistent)
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level)
    (hrs : vs'.reason = vs.reason) (htr : vs'.trail = vs.trail)
    (htp : vs'.trail_pos = vs.trail_pos) (hftr : vs'.frame_trail = vs.frame_trail)
    (har : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena)
    (hwat : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk)
    (_hperm : ArenaRefsGarbPerm h.arena_len.toNat vs.arena vs'.arena)
    (hsrch : arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena) :
    CoreWitnessInv F0 F_cur h' vs' :=
  { ext_sound := hcv ▸ hw.ext_sound
    inconsistent_sound := hin ▸ hw.inconsistent_sound
    arena := har
    watches := hwat
    cur_level_le := hcl ▸ hte ▸ hw.cur_level_le
    trail_lits_lt := by rw [hte, hcv, htr]; exact hw.trail_lits_lt
    trail_vars_nodup := by rw [hte, htr]; exact hw.trail_vars_nodup
    vals_domain := by rw [hcv, hva]; exact hw.vals_domain
    vals_neg_iff := by rw [hcv, hva]; exact hw.vals_neg_iff
    trail_vals_true := by rw [hte, hva, htr]; exact hw.trail_vals_true
    vals_pos_on_trail := by rw [hcv, hte, hva, hlv, htr]; exact hw.vals_pos_on_trail
    vals_lvl_le := by rw [hcv, hcl, hva, hlv]; exact hw.vals_lvl_le
    dec_earliest := by rw [hte, hlv, hrs, htr]; exact hw.dec_earliest
    levels_inhabited := by rw [hcl, hte, hlv, htr]; exact hw.levels_inhabited
    vals_level0_sound := by rw [hcv, hva, hlv]; exact hw.vals_level0_sound
    trail_pos_inv := by rw [hte, htp, htr]; exact hw.trail_pos_inv
    vals_level0_rsn_none := by rw [hcv, hva, hlv, hrs]; exact hw.vals_level0_rsn_none
    frame_trail_lt := by rw [hcl, hte, hftr]; exact hw.frame_trail_lt
    frame_trail_mono := by rw [hcl, hftr]; exact hw.frame_trail_mono
    frame_trail_before_lt := by rw [hcl, hftr, hlv, htr]; exact hw.frame_trail_before_lt
    reason_inv := fun idx hidx hne => by
      rw [hte] at hidx
      rw [htr, hrs] at hne
      have hle := hw.lvl_le idx hidx
      rw [hcl0] at hle
      exact absurd (hw.level0_rsn_none idx hidx (Nat.le_zero.mp hle)) hne
    reason_lit_mem := fun idx hidx hne _ => by
      rw [hte] at hidx
      rw [htr, hrs] at hne
      have hle := hw.lvl_le idx hidx
      rw [hcl0] at hle
      exact absurd (hw.level0_rsn_none idx hidx (Nat.le_zero.mp hle)) hne
    srch_ok := hsrch }

public theorem walk_vals_opp_zero_of_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {v : Nat} (hv : v < h.cur_vars.toNat) (hz : vs.values[2 * v]?.getD 0#8 = 0#8) :
    vs.values[2 * v + 1]?.getD 0#8 = 0#8 := by
  have h1 : 2 * v + 1 < 2 * h.cur_vars.toNat := by omega
  have h2 : 2 * v < 2 * h.cur_vars.toNat := by omega
  have hx1 : (2 * v + 1) ^^^ 1 = 2 * v := by
    change litNeg (2 * v + 1) = 2 * v; rw [litNeg_eq]; split <;> omega
  have hx2 : 2 * v ^^^ 1 = 2 * v + 1 := by
    change litNeg (2 * v) = 2 * v + 1; rw [litNeg_eq]; split <;> omega
  rcases hw.vals_domain _ h1 with h0 | ht | hf
  · exact h0
  · have hfl := (hw.vals_neg_iff (2 * v) h2).mpr (by rwa [hx2])
    rw [hz] at hfl; cases hfl
  · have htr := (hw.vals_neg_iff (2 * v + 1) h1).mp hf
    rw [hx1, hz] at htr; cases htr

public theorem walk_val0_even_of_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) {lit : Nat}
    (hlit : lit < 2 * h.cur_vars.toNat) (hval0 : vs.values[lit]?.getD 0#8 = 0#8) :
    vs.values[2 * (lit / 2)]?.getD 0#8 = 0#8 := by
  have h2 : 2 * (lit / 2) < 2 * h.cur_vars.toNat := by omega
  rcases (by omega : lit = 2 * (lit / 2) ∨ lit = 2 * (lit / 2) + 1) with he | ho
  · rw [← he]; exact hval0
  · have hx1 : 2 * (lit / 2) ^^^ 1 = lit := by
      change litNeg (2 * (lit / 2)) = lit; rw [litNeg_eq]; split <;> omega
    have hx2 : lit ^^^ 1 = 2 * (lit / 2) := by
      change litNeg lit = _; rw [litNeg_eq]; split <;> omega
    rcases hw.vals_domain _ h2 with h0 | h1 | hff
    · exact h0
    · have hfl := (hw.vals_neg_iff lit hlit).mpr (by rwa [hx2])
      rw [hval0] at hfl; cases hfl
    · have htr := (hw.vals_neg_iff (2 * (lit / 2)) h2).mp hff
      rw [hx1, hval0] at htr; cases htr

/-- Post-state arrays on the active branch of `kissat_assign(h, lit, rsn)`. -/
@[expose] public def walkAssignVals (h : FullHdr) (vs : ArrVals) (lit rsn : BitVec 32) :
    ArrVals :=
  let alvl := BitVec.ofNat 32 h.cur_level.toNat
  let v := lit.toNat / 2
  { vs with
    values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
    phases := if h.probing = 0#64 then
        vs.phases.set v (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8)
      else vs.phases
    flags := if alvl = 0#32 then vs.flags.set v (vs.flags[v]?.getD 0#32 &&& ~~~1#32)
      else vs.flags
    level := vs.level.set v alvl
    reason := vs.reason.set v (if alvl = 0#32 then 0xFFFFFFFF#32 else rsn)
    trail := vs.trail.set h.trail_end.toNat lit
    trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat) }

public theorem walk_decide_assign {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {lit : BitVec 32}
    (hbd : WalkHdrBounds h) (hlen : ArrLensOk h walkWarmupArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat) (hval0 : vs.values[lit.toNat]?.getD 0#8 = 0#8) :
    let nlvl := h.cur_level + 1#64
    let h1 := h.set_cur_level nlvl
    let vs1 : ArrVals :=
      { vs with
        frame_trail := vs.frame_trail.set nlvl.toNat (h.trail_end.setWidth 32)
        frame_dec := vs.frame_dec.set nlvl.toNat lit }
    let h' := assignHdrSet h1 lit vs1.flags (BitVec.ofNat 32 h1.cur_level.toNat)
    let vs' := walkAssignVals h1 vs1 lit 0xFFFFFFFF#32
    nlvl.toNat = h.cur_level.toNat + 1 ∧ nlvl.toNat ≤ h.max_vars.toNat ∧
    h.trail_end.toNat < h.cur_vars.toNat ∧
    WalkHdrBounds h' ∧ h.CfgEq h' ∧ ArrLensOk h' walkWarmupArrs vs' ∧
    CoreWitnessInv F0 F_cur h' vs' := by
  intro nlvl h1 vs1 h' vs'
  have hmx := hbd.dense.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hbd.dense.cur_vars_le
  have hcvpos : 0 < h.cur_vars.toNat := by omega
  let vs0 : ArrVals :=
    { vs with
      frame_dec := List.replicate (expectedArrLen h .frame_dec) 0#32
      glue_used := List.replicate (expectedArrLen h .glue_used) 0 }
  have hsub0 : ∀ a ∈ decideArrs,
      a ∉ [ArrayFieldTag.frame_dec, .glue_used] → a ∈ walkWarmupArrs := by decide
  have hlen0 : ArrLensOk h decideArrs vs0 := fun a ha => by
    by_cases hx : a ∈ [ArrayFieldTag.frame_dec, .glue_used]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact List.length_replicate ..
    · have := hlen a (hsub0 a ha hx)
      cases a <;> first | exact absurd ha (by decide) | exact this | exact absurd (by decide) hx
  have hw0 : CoreWitnessInv F0 F_cur h vs0 :=
    walk_coreWitnessInv_congr hw rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hfd0 : DecideFrameDecOk h vs0.frame_dec := fun L _ _ => by
    have h0 : ((List.replicate (expectedArrLen h .frame_dec) (0#32))[L]?.getD 0#32) = 0#32 := by
      rw [List.getElem?_replicate]; split <;> rfl
    show ((List.replicate _ (0#32))[L]?.getD 0#32).toNat < _
    rw [h0]; show 0 < _; omega
  have hph : vs'.phases.length = h.max_vars.toNat := by
    show (walkAssignVals h1 vs1 lit _).phases.length = _
    unfold walkAssignVals; dsimp only
    split <;> (try simp only [List.length_set]) <;> exact hlen .phases (by decide)
  have hres := decide_preserves_coreWitness (vs := vs0) (v := lit.toNat / 2) (lit := lit)
    (flags' := vs.flags) (phases' := vs'.phases) (unass' := h'.unassigned)
    (rng' := h.rng_state) (hl' := h.heap_len) (qsi' := h.q_search_idx)
    (qss' := h.q_search_stamp) hbd.dense hlen0 hw0 hfd0 (hlen .flags (by decide)) hph (by omega)
    (walk_val0_even_of_core hw hlit hval0) (by omega)
  obtain ⟨hbd2, -, hw2, -, -, hte_lt, hnl⟩ := hres
  have hcl := hw.cur_level_le; have hte := hbd.dense.trail_end_le
  have hnl1 : nlvl.toNat = h.cur_level.toNat + 1 := bv64_add1_toNat (by omega)
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  refine ⟨hnl1, hnl, hte_lt, ?_, hcfg, ?_, ?_⟩
  · exact
      { dense :=
          { max_vars_lt := hbd2.max_vars_lt, arena_cap_lt := hbd2.arena_cap_lt
            wcap_lt := hbd2.wcap_lt, cur_vars_le := hbd2.cur_vars_le
            arena_len_le := hbd2.arena_len_le, wlen_le := hbd2.wlen_le
            trail_end_le := hbd2.trail_end_le, propagated_le := hbd2.propagated_le }
        scratch_cap_lt := hsc ▸ hbd.scratch_cap_lt }
  · refine arrLensOk_congr_hdr hcfg fun a ha => ?_
    have hl := hlen a ha
    cases a <;> first | exact absurd ha (by decide) |
      (dsimp only [vs', vs1, walkAssignVals, ArrVals.get, ArrayFieldTag.elemTy, Val] at *;
        first | exact hl | (simp only [List.length_set]; exact hl) |
          (split <;> (try simp only [List.length_set]) <;> exact hl))
  · refine walk_coreWitnessInv_congr hw2 rfl rfl rfl rfl rfl rfl rfl
      rfl rfl ?_ rfl rfl ?_ rfl rfl rfl
    · show (walkAssignVals h1 vs1 lit _).reason = _
      simp only [walkAssignVals, ite_self]; rfl
    · show vs.frame_trail.set _ (h.trail_end.setWidth 32) =
        vs.frame_trail.set _ (BitVec.ofNat 32 h.trail_end.toNat)
      congr 1

end LeanQbe.T.Examples.Kissat.Proofs.Walk

namespace LeanQbe.T.Examples.Kissat.Spec.Walk

public theorem walkFitCbvalArrs_nodup : walkFitCbvalArrs.Nodup := by decide
public theorem walkInitValsArrs_nodup : walkInitValsArrs.Nodup := by decide
public theorem walkCollectArrs_nodup : walkCollectArrs.Nodup := by decide
public theorem walkConnectArrs_nodup : walkConnectArrs.Nodup := by decide
public theorem walkBreakArrs_nodup : walkBreakArrs.Nodup := by decide
public theorem walkPickArrs_nodup : walkPickArrs.Nodup := by decide
public theorem walkFlipArrs_nodup : walkFlipArrs.Nodup := by decide
public theorem walkSaveMinArrs_nodup : walkSaveMinArrs.Nodup := by decide
public theorem walkEnterDenseArrs_nodup : walkEnterDenseArrs.Nodup := by decide
public theorem walkRunArrs_nodup : walkRunArrs.Nodup := by decide
public theorem walkWarmupArrs_nodup : walkWarmupArrs.Nodup := by decide
public theorem walkArrs_nodup : walkArrs.Nodup := by decide

end LeanQbe.T.Examples.Kissat.Spec.Walk
