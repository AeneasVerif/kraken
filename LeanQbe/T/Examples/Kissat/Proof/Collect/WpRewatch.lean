/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Collect
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts1
public import LeanQbe.T.Examples.Kissat.Proof.Collect.Spec
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts
import LeanQbe.T.Examples.Kissat.Proof.Spec.MemBridges
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.WitnessInv
import LeanQbe.T.Examples.Kissat.Proof.Spec.WitnessInv1
import LeanQbe.T.Examples.Kissat.Proof.Collect.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Collect.HelpersWatch
import LeanQbe.T.Examples.Kissat.Proof.Collect.HelpersArena
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.ControlComb
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# Arena Rewatching WP Proofs (`Proof.Collect.WpRewatch`)

Canonical `Func.wp` proofs for `kissat_rewatch_clauses_range`, `kissat_rewatch_arena_impl`, and
`kissat_rewatch_arena` from `Src.Collect`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Collect

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec.FullKissatMath
open LeanQbe.T.Examples.Kissat.Proof.Spec.FullArenaTactics
open LeanQbe.T.Examples.Kissat.Proof.Collect.Spec
open Kraken.Bedrock2.Test
open scoped LeanQbe.T.Examples.Kissat.Proof.Spec.FullArenaTactics
open scoped LeanQbe.T.Examples.Kissat.Proof.Collect.M6Tactics1

public section

private theorem collect_fwd1_rw {t : Ty} {Q : Post [t]} :
    (fun (r : Tup Val [t]) m' => Q (r.fst, ()) m') = Q := funext fun ⟨_, ⟨⟩⟩ => rfl

private theorem full_mem_cast_rw {c : FullCfg} {s1 s2 : FullState} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (FullMem c s1 ⋆ R) m) (heq : s1 = s2) : (FullMem c s2 ⋆ R) m :=
  heq ▸ hm

private theorem modeWatchesInv_to_sparse {F_cur : List (List Nat)} {k : FullCoreState}
    (h : ModeWatchesInv F_cur k) (hdm : k.dense_mode = 0#64) : WatchesInv F_cur k := by
  unfold ModeWatchesInv at h; rwa [rw_ite_pos hdm] at h

private theorem bv32_large_props (l : BitVec 32) :
    ((l &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧ (l &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x80000000#32) = 0#32 from rfl,
      BitVec.and_zero]
  · intro h; have h31 := congrArg (fun x : BitVec 32 => x[31]) h; revert h31; simp

private theorem list_swap_eq_idx {xs : List (BitVec 32)} {i j i' j' : Nat}
    (hi : i = i') (hj : j = j') (hi_lt : i < xs.length) (hj_lt : j < xs.length) :
    (xs.set i (xs[j]'hj_lt)).set j (xs[i]'hi_lt) =
    (xs.set i' (xs[j']?.getD 0#32)).set j' (xs[i']?.getD 0#32) := by
  subst hi hj; simp only [List.getElem?_eq_getElem hi_lt, List.getElem?_eq_getElem hj_lt,
    Option.getD_some]

private theorem rw_lit_lt {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {k : FullCoreState} {p sz : Nat} (hsz_fit : p + 3 + sz ≤ k.arena.length)
    (hw : FullWitnessInv c F0 F_cur k) (href : p ∈ fullArenaClauseRefsCore k)
    (hng : fullArenaClauseGarbCore k p = false) (hsz : fullArenaClauseSizeCore k p = sz)
    {j : Nat} (hj : j < sz) : (k.arena[p + 3 + j]?.getD 0#32).toNat < 2 * k.cur_vars := by
  have hbd : p + 3 + fullArenaClauseSizeCore k p ≤ k.arena.length := by rw [hsz]; omega
  have hmem := (mem_fullArenaClauseLitsCore_iff hbd).mpr ⟨j, by rw [hsz]; exact hj, rfl⟩
  have hlt := hw.arena.lits_lt p href hng _ hmem
  rwa [List.getElem?_eq_getElem (by omega : p + 3 + j < k.arena.length), Option.getD_some]

private theorem rw_lit_bds {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {k : FullCoreState} {ar : List (BitVec 32)} {p sz j idx : Nat}
    {vals : List (BitVec 8)} {lvl : List (BitVec 32)}
    (har : k.arena = ar) (hsz_fit : p + 3 + sz ≤ ar.length) (hw : FullWitnessInv c F0 F_cur k)
    (href : p ∈ fullArenaClauseRefsCore k) (hng : fullArenaClauseGarbCore k p = false)
    (hsz : fullArenaClauseSizeCore k p = sz) (hj : j < sz) (hidx : idx = p + 3 + j)
    (hv_len : vals.length = 2 * c.max_vars) (hl_len : lvl.length = c.max_vars)
    (hcv_le : k.cur_vars ≤ c.max_vars) :
    (ar[idx]'(by omega)).toNat < vals.length ∧ (ar[idx]'(by omega)).toNat / 2 < lvl.length := by
  subst hidx; subst har
  have h1 := rw_lit_lt hsz_fit hw href hng hsz hj
  rw [List.getElem?_eq_getElem (by omega : p + 3 + j < k.arena.length), Option.getD_some] at h1
  exact ⟨by rw [hv_len]; omega, by rw [hl_len]; omega⟩

private theorem rw_body_step {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s sL : FullState} {p sz : Nat} {ar0 ar1 : List (BitVec 32)}
    (hlenL : sL.LengthsOk c) (hp_ref0 : p ∈ fullArenaClauseRefs s) (har0 : ar0.length = c.arena_cap)
    (hw0 : FullWitnessInv c F0 F_cur { sL.core with arena := ar0 })
    (hrefs0 : fullArenaClauseRefs { sL with core := { sL.core with arena := ar0 } } =
      fullArenaClauseRefs s)
    (hno0 : ∀ r ∈ fullArenaClauseRefs s,
      (fullArenaHdr { sL with core := { sL.core with arena := ar0 } } r &&& 0x00800000#32) = 0#32 ∧
      fullArenaClauseGarb { sL with core := { sL.core with arena := ar0 } } r = false)
    (hsz0 : fullArenaClauseSize { sL with core := { sL.core with arena := ar0 } } p = sz)
    (hnd0 : FullArenaVarsNodup s →
      FullArenaVarsNodup { sL with core := { sL.core with arena := ar0 } })
    (har1 : ar1.length = c.arena_cap)
    (hout : OutsideSliceAgrees (p + 1) (p + 3 + sz) ar0 ar1) (h2eq : ar1[p + 2]? = ar0[p + 2]?)
    (hperm : List.Perm (fullArenaClauseLitsCore { sL.core with arena := ar1 } p)
      (fullArenaClauseLitsCore { sL.core with arena := ar0 } p))
    (hsrch : fullArenaClauseGarbCore { sL.core with arena := ar0 } p = false →
      2 ≤ (ar1[p + 1]?.getD 0#32).toNat ∧
      (ar1[p + 1]?.getD 0#32).toNat < fullArenaClauseSizeCore { sL.core with arena := ar0 } p)
    (hp_unw : sL.core.dense_mode = 0#64 → ∀ l < 2 * sL.core.cur_vars,
      ∀ pr ∈ watchLargePairs sL.core.wstk (fullWatchOffCore sL.core l)
        (fullWatchSizeCore sL.core l),
        pr.2.toNat ≠ p) :
    let s1 : FullState := { sL with core := { sL.core with arena := ar1 } }
    ar1.length = c.arena_cap ∧ s1.LengthsOk c ∧ FullWitnessInv c F0 F_cur s1.core ∧
    fullArenaClauseRefs s1 = fullArenaClauseRefs s ∧ p ∈ fullArenaClauseRefsCore s1.core ∧
    (∀ r ∈ fullArenaClauseRefs s,
      (fullArenaHdr s1 r &&& 0x00800000#32) = 0#32 ∧ fullArenaClauseGarb s1 r = false) ∧
    fullArenaClauseSize s1 p = sz ∧ (FullArenaVarsNodup s → FullArenaVarsNodup s1) := by
  intro s1
  let s0 : FullState := { sL with core := { sL.core with arena := ar0 } }
  have hlen0 : s0.core.LengthsOk c := { hlenL.core_ok with arena_len_arr := har0 }
  have href0 : p ∈ fullArenaClauseRefsCore s0.core := by
    change p ∈ fullArenaClauseRefs s0; rw [hrefs0]; exact hp_ref0
  have hsz1 : fullArenaClauseSizeCore s1.core p = fullArenaClauseSizeCore s0.core p := by
    unfold fullArenaClauseSizeCore s1 s0; exact congrArg (fun o => (o.getD 0#32).toNat) h2eq
  obtain ⟨hrefs1, hmeta1, hlits_oth1, hw1⟩ := modifyClauseBody_preserves_witness hlen0 hw0 href0
    (ar' := ar1) har1 (by rw [show fullArenaClauseSizeCore s0.core p = sz from hsz0]; exact hout)
    h2eq (fun l => hperm.mem_iff) hsrch hp_unw
  refine ⟨har1, ⟨{ hlenL.core_ok with arena_len_arr := har1 }, hlenL.scratch_ok⟩, hw1,
    hrefs1.trans hrefs0, by rw [hrefs1]; exact href0,
    fun r hr => ?_, hsz1.trans hsz0, fun hnd => ?_⟩
  · have hr0 : r ∈ fullArenaClauseRefsCore s0.core := by
      change r ∈ fullArenaClauseRefs s0; rw [hrefs0]; exact hr
    have hm := hmeta1 r hr0; have ho := hno0 r hr
    exact ⟨by change (fullArenaHdrCore s1.core r &&& 0x00800000#32) = 0#32; rw [hm.1]; exact ho.1,
      by change fullArenaClauseGarbCore s1.core r = false; rw [hm.2.2]; exact ho.2⟩
  · intro r hr hng
    have hr0 : r ∈ fullArenaClauseRefsCore s0.core := by
      change r ∈ fullArenaClauseRefsCore s1.core at hr; rw [hrefs1] at hr; exact hr
    by_cases hrp : r = p
    · subst r; exact (hperm.map (· / 2)).nodup_iff.mpr (hnd0 hnd p href0 (hno0 p hp_ref0).2)
    · change ((fullArenaClauseLitsCore s1.core r).map (· / 2)).Nodup; rw [hlits_oth1 r hr0 hrp]
      exact hnd0 hnd r hr0 (by change fullArenaClauseGarbCore s0.core r = false
                               rw [← (hmeta1 r hr0).2.2]; exact hng)

private theorem rw_swap_step {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s sL : FullState} {p sz a b : Nat} {ar0 : List (BitVec 32)}
    (hlenL : sL.LengthsOk c) (hp_ref0 : p ∈ fullArenaClauseRefs s)
    (hsz_fit : p + 3 + sz ≤ s.core.arena_len) (hal_le : s.core.arena_len ≤ c.arena_cap)
    (har0 : ar0.length = c.arena_cap)
    (hw0 : FullWitnessInv c F0 F_cur { sL.core with arena := ar0 })
    (hrefs0 : fullArenaClauseRefs { sL with core := { sL.core with arena := ar0 } } =
      fullArenaClauseRefs s)
    (hno0 : ∀ r ∈ fullArenaClauseRefs s,
      (fullArenaHdr { sL with core := { sL.core with arena := ar0 } } r &&& 0x00800000#32) = 0#32 ∧
      fullArenaClauseGarb { sL with core := { sL.core with arena := ar0 } } r = false)
    (hsz0 : fullArenaClauseSize { sL with core := { sL.core with arena := ar0 } } p = sz)
    (hnd0 : FullArenaVarsNodup s →
      FullArenaVarsNodup { sL with core := { sL.core with arena := ar0 } })
    (hp_unw : sL.core.dense_mode = 0#64 → ∀ l < 2 * sL.core.cur_vars,
      ∀ pr ∈ watchLargePairs sL.core.wstk (fullWatchOffCore sL.core l)
        (fullWatchSizeCore sL.core l),
        pr.2.toNat ≠ p)
    (ha : a < sz) (hb : b < sz) :
    let pa := p + 3 + a; let pb := p + 3 + b
    let ar1 := (ar0.set pa (ar0[pb]'(by omega))).set pb (ar0[pa]'(by omega))
    let s1 : FullState := { sL with core := { sL.core with arena := ar1 } }
    ar1.length = c.arena_cap ∧ FullWitnessInv c F0 F_cur s1.core ∧
    fullArenaClauseRefs s1 = fullArenaClauseRefs s ∧
    (∀ r ∈ fullArenaClauseRefs s,
      (fullArenaHdr s1 r &&& 0x00800000#32) = 0#32 ∧ fullArenaClauseGarb s1 r = false) ∧
    fullArenaClauseSize s1 p = sz ∧ (FullArenaVarsNodup s → FullArenaVarsNodup s1) := by
  intro pa pb ar1 s1
  have h2eq : ar1[p + 2]? = ar0[p + 2]? := by
    dsimp only [ar1, pa, pb]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hsz1 : fullArenaClauseSizeCore s1.core p = sz := by
    unfold fullArenaClauseSizeCore s1; rw [h2eq]; exact hsz0
  have hperm : List.Perm (fullArenaClauseLitsCore s1.core p)
      (fullArenaClauseLitsCore { sL.core with arena := ar0 } p) := by
    unfold fullArenaClauseLitsCore; rw [hsz1, show fullArenaClauseSizeCore _ p = sz from hsz0]
    exact swapClauseLits_perm ha hb (by omega)
  obtain ⟨h1, _, h3, h4, _, h6, h7, h8⟩ := rw_body_step hlenL hp_ref0 har0 hw0 hrefs0 hno0 hsz0
    hnd0 (ar1 := ar1) (by simp [ar1, har0])
    (fun idx hidx => by
      dsimp only [ar1, pa, pb]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
    h2eq hperm
    (fun hng => by
      have har1_p1 : ar1[p + 1]? = ar0[p + 1]? := by
        dsimp only [ar1, pa, pb]; rw [List.getElem?_set_ne (by
            omega), List.getElem?_set_ne (by omega)]
      rw [har1_p1]
      exact hw0.bcp_ok.srch_ok p (by
        change p ∈ fullArenaClauseRefs { sL with core := { sL.core with arena := ar0 } }
        rw [hrefs0]; exact hp_ref0) hng)
    hp_unw
  exact ⟨h1, h3, h4, h6, h7, h8⟩

private theorem rw_set_saved_step {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s sL : FullState} {p : BitVec 64} {sz : Nat} {arA : List (BitVec 32)}
    (hlenL : sL.LengthsOk c) (hp_ref0 : p.toNat ∈ fullArenaClauseRefs s)
    (hsz_fit : p.toNat + 3 + sz ≤ s.core.arena_len) (hal_le : s.core.arena_len ≤ c.arena_cap)
    (harA : arA.length = c.arena_cap)
    (hwA : FullWitnessInv c F0 F_cur { sL.core with arena := arA })
    (hrefsA : fullArenaClauseRefs { sL with core := { sL.core with arena := arA } } =
      fullArenaClauseRefs s)
    (hnoA : ∀ r ∈ fullArenaClauseRefs s,
      (fullArenaHdr { sL with core := { sL.core with arena := arA } } r &&& 0x00800000#32) = 0#32 ∧
      fullArenaClauseGarb { sL with core := { sL.core with arena := arA } } r = false)
    (hszA : fullArenaClauseSize { sL with core := { sL.core with arena := arA } } p.toNat = sz)
    (hndA : FullArenaVarsNodup s →
      FullArenaVarsNodup { sL with core := { sL.core with arena := arA } })
    (hp_unw : sL.core.dense_mode = 0#64 → ∀ l < 2 * sL.core.cur_vars,
      ∀ pr ∈ watchLargePairs sL.core.wstk (fullWatchOffCore sL.core l)
        (fullWatchSizeCore sL.core l),
        pr.2.toNat ≠ p.toNat)
    (hp1_eq : (p + 1#64).toNat = p.toNat + 1) :
    let arB := arA.set (p + 1#64).toNat 2#32
    let sB : FullState := { sL with core := { sL.core with arena := arB } }
    arB.length = c.arena_cap ∧ sB.LengthsOk c ∧ FullWitnessInv c F0 F_cur sB.core ∧
    fullArenaClauseRefs sB = fullArenaClauseRefs s ∧ p.toNat ∈ fullArenaClauseRefsCore sB.core ∧
    (∀ r ∈ fullArenaClauseRefs s,
      (fullArenaHdr sB r &&& 0x00800000#32) = 0#32 ∧ fullArenaClauseGarb sB r = false) ∧
    (FullArenaVarsNodup s → FullArenaVarsNodup sB) := by
  intro arB sB
  have h2eq : arB[p.toNat + 2]? = arA[p.toNat + 2]? := List.getElem?_set_ne (by omega)
  have hszA' : fullArenaClauseSizeCore { sL.core with arena := arA } p.toNat = sz := hszA
  have hszB : fullArenaClauseSizeCore sB.core p.toNat = sz := by
    unfold fullArenaClauseSizeCore sB; rw [h2eq]; exact hszA'
  have hlitsB : fullArenaClauseLitsCore sB.core p.toNat =
      fullArenaClauseLitsCore { sL.core with arena := arA } p.toNat :=
    fullArenaClauseLitsCore_eq_of_hold
      (by rw [hszA']; change p.toNat + 3 + sz ≤ arA.length; omega)
      (by rw [hszA']; change p.toNat + 3 + sz ≤ arB.length; simp [arB, harA]; omega)
      (hszB.trans hszA'.symm) (fun j _ => List.getElem?_set_ne (by omega))
  obtain ⟨h1, h2, h3, h4, h5, h6, _, h8⟩ := rw_body_step hlenL hp_ref0 harA hwA hrefsA hnoA
    hszA hndA (ar1 := arB) (by simp [arB, harA])
    (fun idx hidx => List.getElem?_set_ne (by omega)) h2eq (hlitsB ▸ List.Perm.refl _)
    (fun _ => by
      have harB_p1 : arB[p.toNat + 1]? = some 2#32 := by
        dsimp only [arB]; rw [hp1_eq, List.getElem?_set_self (by omega)]
      rw [harB_p1]
      have hpwf := hwA.arena.refs_wf p.toNat (by
        change p.toNat ∈ fullArenaClauseRefs { sL with core := { sL.core with arena := arA } }
        rw [hrefsA]; exact hp_ref0)
      exact ⟨by decide, Nat.lt_of_lt_of_le (by decide) hpwf.2.1⟩)
    hp_unw
  exact ⟨h1, h2, h3, h4, h5, h6, h8⟩

private theorem rw_push_step {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {k : FullCoreState} {lit w0 w1 : BitVec 32} {ok : Bool} {wvec' wstk' : List (BitVec 32)}
    {wlen' : Nat} {wu' : BitVec 64}
    (hw : FullWitnessInv c F0 F_cur k) (hdm : k.dense_mode = 0#64)
    (hlay' : WatchStackLayout { k with wvec := wvec', wstk := wstk', wlen := wlen',
                                       wusable := wu' })
    (hlit : lit.toNat < 2 * k.cur_vars)
    (hw0 : (w0 &&& 0x80000000#32) = 0#32) (hw0_lt : w0.toNat < 2 * k.cur_vars)
    (hw1_lt : w1.toNat < 0x80000000) (href : w1.toNat ∈ fullArenaClauseRefsCore k)
    (hfresh : w1.toNat ∉ (watchLargePairs k.wstk (fullWatchOffCore k lit.toNat)
      (fullWatchSizeCore k lit.toNat)).map (·.2.toNat))
    (hwatch : (k.arena[w1.toNat + 3]?.getD 0#32).toNat = lit.toNat ∨
      (k.arena[w1.toNat + 4]?.getD 0#32).toNat = lit.toNat)
    (hoth : ∀ l < 2 * k.cur_vars, l ≠ lit.toNat →
      fullWatchSizeCore { k with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } l =
        fullWatchSizeCore k l ∧
      ∀ i < fullWatchSizeCore k l,
        wstk'[fullWatchOffCore { k with wvec := wvec', wstk := wstk', wlen := wlen',
                                        wusable := wu' } l + i]? =
          k.wstk[fullWatchOffCore k l + i]?)
    (hokt : ok = true →
      lit.toNat < 2 * k.cur_vars ∧ (2 = 1 ∨ 2 = 2) ∧
      fullWatchSizeCore { k with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
          lit.toNat = fullWatchSizeCore k lit.toNat + 2 ∧
      (∀ i < fullWatchSizeCore k lit.toNat,
        wstk'[fullWatchOffCore { k with wvec := wvec', wstk := wstk', wlen := wlen',
                                        wusable := wu' } lit.toNat + i]? =
          k.wstk[fullWatchOffCore k lit.toNat + i]?) ∧
      wstk'[fullWatchOffCore { k with wvec := wvec', wstk := wstk', wlen := wlen',
                                      wusable := wu' } lit.toNat + fullWatchSizeCore k lit.toNat]? =
        some w0 ∧
      (2 = 2 →
        wstk'[fullWatchOffCore { k with wvec := wvec', wstk := wstk', wlen := wlen',
                                        wusable := wu' } lit.toNat +
          fullWatchSizeCore k lit.toNat + 1]? = some w1))
    (hokf : ok = false → lit.toNat < 2 * k.cur_vars →
      fullWatchSizeCore { k with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
          lit.toNat = fullWatchSizeCore k lit.toNat ∧
      ∀ i < fullWatchSizeCore k lit.toNat,
        wstk'[fullWatchOffCore { k with wvec := wvec', wstk := wstk', wlen := wlen',
                                        wusable := wu' } lit.toNat + i]? =
          k.wstk[fullWatchOffCore k lit.toNat + i]?) :
    FullWitnessInv c F0 F_cur
      { k with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } :=
  { hw with
    arena := { hw.arena with len_ok := hw.arena.len_ok }
    watches := fullWatchPush_preserves_modeWatchesInv (cnt := 2#32) hw.watches hlay' rfl rfl
      (fun _ hr => hr) (fun hc => by exfalso; revert hc; decide)
      (fun _ => ⟨hw0, fun h => absurd hdm h, hw1_lt, href⟩) hoth
      (fun h => by simpa using hokt h) hokf
    bcp_ok := by
      cases ok with
      | false =>
        exact FullBcpInv.with_sublist hw.bcp_ok rfl rfl rfl rfl (fun _ l hl => by
          by_cases hle : l = lit.toNat
          · subst hle; obtain ⟨hsz, hpre⟩ := hokf rfl hlit
            rw [hsz, watchLargePairs_congr hpre]; exact List.Sublist.refl _
          · obtain ⟨hsz, hpre⟩ := hoth l hl hle
            rw [hsz, watchLargePairs_congr hpre]; exact List.Sublist.refl _)
          (fun _ h => h)
      | true =>
        exact FullBcpInv.push_large hw.bcp_ok hw.watches rfl rfl rfl rfl hlit
          (hokt rfl).2.2.1 (hokt rfl).2.2.2.1 (hokt rfl).2.2.2.2.1 ((hokt rfl).2.2.2.2.2 rfl)
          hw0 (fun _ => ⟨hw0_lt, href, hfresh, fun _ _ => hwatch⟩) hoth (fun _ h => h) }

private def RewatchRangeLoopInv (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (s : FullState) (R : Mem 64 → Prop) (arg : Tup Val [i64]) (mL : Mem 64) : Prop :=
  let (p, ()) := arg
  p.toNat ≤ s.core.arena_len ∧ (p.toNat < s.core.arena_len → p.toNat ∈ fullArenaClauseRefs s) ∧
  ∃ arL wvecL wstkL wlenL wuL wsL,
    let sL : FullState :=
      { core := { s.core with arena := arL, wvec := wvecL, wstk := wstkL, wlen := wlenL,
                              wusable := wuL }
        scratch := { s.scratch with wsort := wsL } }
    sL.LengthsOk c ∧ FullWitnessInv c F0 F_cur sL.core ∧
    fullArenaClauseRefs sL = fullArenaClauseRefs s ∧
    (∀ r ∈ fullArenaClauseRefs s,
      (fullArenaHdr sL r &&& 0x00800000#32) = 0#32 ∧ fullArenaClauseGarb sL r = false) ∧
    (∀ l < 2 * s.core.cur_vars, ∀ pr ∈ watchLargePairs wstkL (fullWatchOff sL l)
      (fullWatchSize sL l), pr.2.toNat < p.toNat) ∧
    (FullArenaVarsNodup s → FullArenaVarsNodup sL) ∧ (FullMem c sL ⋆ R) mL

private def RewatchRangeSwapInv (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (s sL : FullState) (R : Mem 64 → Prop) (p : BitVec 64) (sz32 : BitVec 32)
    (_ : Tup Val []) (mA : Mem 64) : Prop :=
  ∃ arA : List (BitVec 32), arA.length = c.arena_cap ∧
    let sA : FullState := { sL with core := { sL.core with arena := arA } }
    FullWitnessInv c F0 F_cur sA.core ∧ fullArenaClauseRefs sA = fullArenaClauseRefs s ∧
    (∀ r ∈ fullArenaClauseRefs s,
      (fullArenaHdr sA r &&& 0x00800000#32) = 0#32 ∧ fullArenaClauseGarb sA r = false) ∧
    fullArenaClauseSize sA p.toNat = sz32.toNat ∧
    (FullArenaVarsNodup s → FullArenaVarsNodup sA) ∧ (FullMem c sA ⋆ R) mA

private theorem rw_push_pr_lt {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {k : FullCoreState} {l0 l1 : BitVec 32} {p : BitVec 64} {sz : Nat}
    {wvec1 wstk1 wvec2 wstk2 : List (BitVec 32)} {wlen1 wlen2 : Nat} {wu1 wu2 : BitVec 64}
    (hwB : FullWitnessInv c F0 F_cur k) (hdm0 : k.dense_mode = 0#64)
    (hl0_lt : l0.toNat < 2 * k.cur_vars) (hl1_lt : l1.toNat < 2 * k.cur_vars)
    (hlw0 : ((l1 &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32)
    (hlw1 : ((l0 &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32)
    (hp32_eq : (p.setWidth 32).toNat = p.toNat) (hsz_pos : 0 < sz)
    (hpr_ltB : ∀ l < 2 * k.cur_vars,
      ∀ pr ∈ watchLargePairs k.wstk (fullWatchOffCore k l) (fullWatchSizeCore k l),
        pr.2.toNat < p.toNat)
    (hw1 : FullWitnessInv c F0 F_cur { k with wvec := wvec1, wstk := wstk1, wlen := wlen1,
                                               wusable := wu1 })
    (hoth1 : ∀ l < 2 * k.cur_vars, l ≠ l0.toNat →
      fullWatchSizeCore { k with wvec := wvec1, wstk := wstk1, wlen := wlen1, wusable := wu1 } l =
        fullWatchSizeCore k l ∧
      ∀ i < fullWatchSizeCore k l,
        wstk1[fullWatchOffCore { k with wvec := wvec1, wstk := wstk1, wlen := wlen1,
                                        wusable := wu1 } l + i]? =
          k.wstk[fullWatchOffCore k l + i]?)
    (hok1_sz : fullWatchSizeCore { k with wvec := wvec1, wstk := wstk1, wlen := wlen1,
                                          wusable := wu1 } l0.toNat =
      fullWatchSizeCore k l0.toNat + 2)
    (hok1_pre : ∀ i < fullWatchSizeCore k l0.toNat,
      wstk1[fullWatchOffCore { k with wvec := wvec1, wstk := wstk1, wlen := wlen1,
                                      wusable := wu1 } l0.toNat + i]? =
        k.wstk[fullWatchOffCore k l0.toNat + i]?)
    (hw10 : wstk1[fullWatchOffCore { k with wvec := wvec1, wstk := wstk1, wlen := wlen1,
                                            wusable := wu1 } l0.toNat +
      fullWatchSizeCore k l0.toNat]? = some (l1 &&& 0x7FFFFFFF#32))
    (hw11 : wstk1[fullWatchOffCore { k with wvec := wvec1, wstk := wstk1, wlen := wlen1,
                                            wusable := wu1 } l0.toNat +
      fullWatchSizeCore k l0.toNat + 1]? = some (p.setWidth 32))
    (hoth2 : ∀ l < 2 * k.cur_vars, l ≠ l1.toNat →
      fullWatchSizeCore { k with wvec := wvec2, wstk := wstk2, wlen := wlen2, wusable := wu2 } l =
        fullWatchSizeCore { k with wvec := wvec1, wstk := wstk1, wlen := wlen1, wusable := wu1 } l ∧
      ∀ i < fullWatchSizeCore { k with wvec := wvec1, wstk := wstk1, wlen := wlen1,
                                       wusable := wu1 } l,
        wstk2[fullWatchOffCore { k with wvec := wvec2, wstk := wstk2, wlen := wlen2,
                                        wusable := wu2 } l + i]? =
          wstk1[fullWatchOffCore { k with wvec := wvec1, wstk := wstk1, wlen := wlen1,
                                          wusable := wu1 } l + i]?)
    (hok2_sz : fullWatchSizeCore { k with wvec := wvec2, wstk := wstk2, wlen := wlen2,
                                          wusable := wu2 } l1.toNat =
      fullWatchSizeCore { k with wvec := wvec1, wstk := wstk1, wlen := wlen1, wusable := wu1 }
        l1.toNat + 2)
    (hok2_pre : ∀ i < fullWatchSizeCore { k with wvec := wvec1, wstk := wstk1, wlen := wlen1,
                                                 wusable := wu1 } l1.toNat,
      wstk2[fullWatchOffCore { k with wvec := wvec2, wstk := wstk2, wlen := wlen2,
                                      wusable := wu2 } l1.toNat + i]? =
        wstk1[fullWatchOffCore { k with wvec := wvec1, wstk := wstk1, wlen := wlen1,
                                        wusable := wu1 } l1.toNat + i]?)
    (hw20 : wstk2[fullWatchOffCore { k with wvec := wvec2, wstk := wstk2, wlen := wlen2,
                                            wusable := wu2 } l1.toNat +
      fullWatchSizeCore { k with wvec := wvec1, wstk := wstk1, wlen := wlen1, wusable := wu1 }
        l1.toNat]? = some (l0 &&& 0x7FFFFFFF#32))
    (hw21 : wstk2[fullWatchOffCore { k with wvec := wvec2, wstk := wstk2, wlen := wlen2,
                                            wusable := wu2 } l1.toNat +
      fullWatchSizeCore { k with wvec := wvec1, wstk := wstk1, wlen := wlen1, wusable := wu1 }
        l1.toNat + 1]? = some (p.setWidth 32)) :
    ∀ l < 2 * k.cur_vars,
      ∀ pr ∈ watchLargePairs wstk2
        (fullWatchOffCore
          { k with wvec := wvec2, wstk := wstk2, wlen := wlen2, wusable := wu2 } l)
        (fullWatchSizeCore
          { k with wvec := wvec2, wstk := wstk2, wlen := wlen2, wusable := wu2 } l),
        pr.2.toNat < p.toNat + 3 + sz := by
  let k1 : FullCoreState := { k with wvec := wvec1, wstk := wstk1, wlen := wlen1, wusable := wu1 }
  let k2 : FullCoreState := { k with wvec := wvec2, wstk := wstk2, wlen := wlen2, wusable := wu2 }
  have hwB_sp := modeWatchesInv_to_sparse hwB.watches hdm0
  have hw1_sp := modeWatchesInv_to_sparse hw1.watches hdm0
  intro l hl pr hpr
  have hpr1 : ∀ pr1 ∈ watchLargePairs wstk1 (fullWatchOffCore k1 l) (fullWatchSizeCore k1 l),
      pr1.2.toNat < p.toNat ∨ pr1.2.toNat = p.toNat := by
    intro pr1 hmem1
    by_cases hll0 : l = l0.toNat
    · subst hll0
      have heq1 : watchLargePairs wstk1 (fullWatchOffCore k1 l0.toNat)
        (fullWatchSizeCore k1 l0.toNat) =
          watchLargePairs k.wstk (fullWatchOffCore k l0.toNat) (fullWatchSizeCore k l0.toNat) ++
            [(l1 &&& 0x7FFFFFFF#32, p.setWidth 32)] := by
        have ha := watchLargePairs_append (k := k1)
          (p := fullWatchOffCore k1 l0.toNat) (n1 := fullWatchSizeCore k l0.toNat) (n2 := 2)
          (fullWatchSlice_relocate (k := k) (k' := k1)
            (CNF.entails_refl _) (Nat.le_refl _) (fun _ r => r)
            hok1_pre (hwB_sp.slices l0.toNat hl0_lt))
        dsimp only [k1] at ha
        rw [hok1_sz, ha, watchLargePairs_congr hok1_pre]
        unfold watchLargePairs
        rw [hw10, hw11]
        simp [Option.getD_some, hlw0, watchLargePairs]
      rw [heq1, List.mem_append, List.mem_singleton] at hmem1
      rcases hmem1 with hm_old | rfl
      · exact Or.inl (hpr_ltB l0.toNat hl0_lt pr1 hm_old)
      · exact Or.inr hp32_eq
    · obtain ⟨hsz1, hpre1⟩ := hoth1 l hl hll0
      rw [hsz1, watchLargePairs_congr hpre1] at hmem1
      exact Or.inl (hpr_ltB l hl pr1 hmem1)
  by_cases hll1 : l = l1.toNat
  · subst hll1
    have heq2 : watchLargePairs wstk2 (fullWatchOffCore k2 l1.toNat)
      (fullWatchSizeCore k2 l1.toNat) =
        watchLargePairs wstk1 (fullWatchOffCore k1 l1.toNat) (fullWatchSizeCore k1 l1.toNat) ++
          [(l0 &&& 0x7FFFFFFF#32, p.setWidth 32)] := by
      have ha := watchLargePairs_append (k := k2)
        (p := fullWatchOffCore k2 l1.toNat) (n1 := fullWatchSizeCore k1 l1.toNat) (n2 := 2)
        (fullWatchSlice_relocate (k := k1) (k' := k2)
          (CNF.entails_refl _) (Nat.le_refl _) (fun _ r => r)
          hok2_pre (hw1_sp.slices l1.toNat hl1_lt))
      dsimp only [k1, k2] at ha
      rw [hok2_sz, ha, watchLargePairs_congr hok2_pre]
      dsimp only [k1, k2]
      unfold watchLargePairs
      rw [hw20, hw21]
      simp [Option.getD_some, hlw1, watchLargePairs]
    rw [heq2, List.mem_append, List.mem_singleton] at hpr
    rcases hpr with hm1 | rfl
    · rcases hpr1 pr hm1 with hlt | heq <;> omega
    · rw [hp32_eq]; omega
  · obtain ⟨hsz2, hpre2⟩ := hoth2 l hl hll1
    rw [hsz2, watchLargePairs_congr hpre2] at hpr
    rcases hpr1 pr hpr with hlt | heq <;> omega

private theorem rw_swap_pair {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s sL : FullState}
    {R : Mem 64 → Prop} {p : BitVec 64} {sz32 : BitVec 32} {ar0 : List (BitVec 32)}
    {a b : Nat} {m0 : Mem 64} {J : Cont []}
    (hJ : ∀ m', RewatchRangeSwapInv c F0 F_cur s sL R p sz32 () m' → J () m')
    (hlenL : sL.LengthsOk c) (hp_ref0 : p.toNat ∈ fullArenaClauseRefs s)
    (hsz_fit : p.toNat + 3 + sz32.toNat ≤ s.core.arena_len)
    (hal_le : s.core.arena_len ≤ c.arena_cap) (har0 : ar0.length = c.arena_cap)
    (hw0 : FullWitnessInv c F0 F_cur { sL.core with arena := ar0 })
    (hrefs0 : fullArenaClauseRefs { sL with core := { sL.core with arena := ar0 } } =
      fullArenaClauseRefs s)
    (hno0 : ∀ r ∈ fullArenaClauseRefs s,
      (fullArenaHdr { sL with core := { sL.core with arena := ar0 } } r &&& 0x00800000#32) = 0#32 ∧
      fullArenaClauseGarb { sL with core := { sL.core with arena := ar0 } } r = false)
    (hsz0 : fullArenaClauseSize { sL with core := { sL.core with arena := ar0 } } p.toNat =
      sz32.toNat)
    (hnd0 : FullArenaVarsNodup s →
      FullArenaVarsNodup { sL with core := { sL.core with arena := ar0 } })
    (hp_unw : sL.core.dense_mode = 0#64 → ∀ l < 2 * sL.core.cur_vars,
      ∀ pr ∈ watchLargePairs sL.core.wstk (fullWatchOffCore sL.core l)
        (fullWatchSizeCore sL.core l),
        pr.2.toNat ≠ p.toNat)
    (ha : a < sz32.toNat) (hb : b < sz32.toNat)
    (hm0 : (FullMem c { sL with core := { sL.core with arena := ar0 } } ⋆ R) m0) :
    let pa := p.toNat + 3 + a; let pb := p.toNat + 3 + b
    let ar1 := (ar0.set pa (ar0[pb]?.getD 0#32)).set pb (ar0[pa]?.getD 0#32)
    J () m0 ∧
      ∀ m' ar_s, ar_s = ar1 →
        (FullMem c { sL with core := { sL.core with arena := ar_s } } ⋆ R) m' → J () m' := by
  intro pa pb ar1
  obtain ⟨har1, hw1, hrefs1, hno1, hsz1, hnd1⟩ := rw_swap_step hlenL hp_ref0 hsz_fit hal_le har0 hw0
    hrefs0 hno0 hsz0 hnd0 hp_unw ha hb
  exact ⟨hJ m0 ⟨ar0, har0, hw0, hrefs0, hno0, hsz0, hnd0, hm0⟩, fun m' ar_s heq hm' =>
    hJ m' ⟨_, har1, hw1, hrefs1, hno1, hsz1, hnd1, by
      dsimp only [ar1] at heq
      rw [List.getElem?_eq_getElem (by omega : pa < ar0.length),
        List.getElem?_eq_getElem (by omega : pb < ar0.length),
        Option.getD_some, Option.getD_some] at heq; rwa [← heq]⟩⟩

theorem kissat_rewatch_clauses_range_wp (Γ : Env)
    (hrank : ∀ a m Q X, fullLitRankSpec a m Q X →
      Γ "kissat_collect_lit_rank" [i64, i64, i32] [i64] a m Q X)
    (hpush : ∀ a m Q X, fullWatchPushSpec a m Q X →
      Γ "kissat_push_watch_impl" [i64, i32, i32, i32, i32] [.bool] a m Q X) :
    ∀ a m Q X, fullRewatchRangeSpec a m Q X →
      Func.wp Γ kissat_rewatch_clauses_range_body a m Q X := by
  rintro ⟨h, start, dst, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, rfl, hlen, hst_le, hst_mem, hdst_eq, hw, hnd, hdm0, hpr_lt, hno_sg,
     hm, hQ⟩
  change fullRewatchArenaPost c F0 F_cur s R Q at hQ
  have hcap_lt : c.arena_cap < 2 * dimacsBound := c.harena
  have hmax_lt : c.max_vars < 2 * dimacsBound := c.hmaxv
  unfold dimacsBound at hcap_lt hmax_lt
  have hal_le := hlen.core_ok.arena_len_le
  have hcv_le := hlen.core_ok.cur_vars_le
  have hv_len := hlen.core_ok.vals_len
  have hl_len := hlen.core_ok.lvl_len
  m6_steps
  refine wp_loop_inv (RewatchRangeLoopInv c F0 F_cur s R)
    (fun (p, ()) _ => s.core.arena_len - p.toNat) (fun JL hLoopL => ?_) ?_
  · m6_steps
    exact hLoopL (start, ()) m ⟨hst_le, hst_mem, s.core.arena, s.core.wvec, s.core.wstk,
      s.core.wlen, s.core.wusable, s.scratch.wsort, hlen, hw, rfl, hno_sg, hpr_lt, id, hm⟩
  · rintro JL ⟨p, ⟨⟩⟩ mL
      ⟨hp_le, hp_mem, arL, wvecL, wstkL, wlenL, wuL, wsL, hlenL, hwL, hrefsL, hnoL, hpr_ltL,
       hndL, hmL⟩
      hLoopL
    let sL : FullState :=
      { core := { s.core with arena := arL, wvec := wvecL, wstk := wstkL, wlen := wlenL,
                              wusable := wuL }
        scratch := { s.scratch with wsort := wsL } }
    have harL_len : arL.length = c.arena_cap := hlenL.core_ok.arena_len_arr
    have hp_unwL : sL.core.dense_mode = 0#64 → ∀ l < 2 * sL.core.cur_vars,
        ∀ pr ∈ watchLargePairs sL.core.wstk (fullWatchOffCore sL.core l)
          (fullWatchSizeCore sL.core l), pr.2.toNat ≠ p.toNat := fun _ l hl pr hpr =>
      Nat.ne_of_lt (hpr_ltL l hl pr hpr)
    m6_split
    · have hp_lt : p.toNat < s.core.arena_len := by
        have : p.toNat < dst.toNat := by c0_bound
        omega
      have hp_ref0 : p.toNat ∈ fullArenaClauseRefs s := hp_mem hp_lt
      have hp_ref : p.toNat ∈ fullArenaClauseRefsCore sL.core := by
        change p.toNat ∈ fullArenaClauseRefs sL; rw [hrefsL]; exact hp_ref0
      have hpwf := hwL.arena.refs_wf p.toNat hp_ref
      have hp_no := hnoL p.toNat hp_ref0
      have hsz_ge3 : 3 ≤ fullArenaClauseSizeCore sL.core p.toNat := hpwf.2.1
      have hsz_fit : p.toNat + 3 + fullArenaClauseSizeCore sL.core p.toNat ≤ s.core.arena_len := by
        have h1 : p.toNat + 3 + fullArenaClauseSizeCore sL.core p.toNat ≤
            fullArenaNextOff arL s.core.arena_len p.toNat := hpwf.2.2.1
        have h2 : fullArenaNextOff arL s.core.arena_len p.toNat ≤ s.core.arena_len := hpwf.2.2.2.1
        omega
      have hp2_eq : (p + 2#64).toNat = p.toNat + 2 := bv64_add2_lt (by omega)
      have hp2_lt : (p + 2#64).toNat < arL.length := by omega
      let sz32 := arL[(p + 2#64).toNat]'hp2_lt
      have hsz_eq : sz32.toNat = fullArenaClauseSizeCore sL.core p.toNat := by
        have h1 : sz32 = arL[p.toNat + 2]'(by omega) := by dsimp only [sz32]; simp only [hp2_eq]
        unfold fullArenaClauseSizeCore sL
        simp [h1, List.getElem?_eq_getElem (by omega : p.toNat + 2 < arL.length)]
      have hsz_fit2 : p.toNat + 3 + sz32.toNat ≤ s.core.arena_len := by rw [hsz_eq]; exact hsz_fit
      have hsz_ge32 : 3 ≤ sz32.toNat := by omega
      have hnext_eq : fullArenaNextOff arL s.core.arena_len p.toNat = p.toNat + 3 + sz32.toNat := by
        have h1 : (arL[p.toNat]?.getD 0#32 &&& 0x00800000#32) = 0#32 := hp_no.1
        have h2 : (arL[p.toNat + 2]?.getD 0#32).toNat = sz32.toNat := by rw [hsz_eq]; rfl
        simp [fullArenaNextOff, show ¬ (p.toNat + 3 > s.core.arena_len) by omega, h2,
          show ¬ (p.toNat + 3 + sz32.toNat > s.core.arena_len) by omega, h1]
      have hnext_mem : p.toNat + 3 + sz32.toNat = s.core.arena_len ∨
          p.toNat + 3 + sz32.toNat ∈ fullArenaClauseRefs s := by
        have h := fullArenaClauseRefs_next_or_end hwL.arena hp_ref
        change _ = s.core.arena_len ∨ _ ∈ fullArenaClauseRefs sL at h
        rwa [show fullArenaNextOff sL.core.arena sL.core.arena_len p.toNat =
          p.toNat + 3 + sz32.toNat from hnext_eq, hrefsL] at h
      clear hnext_eq
      m6_to_group
      refine wp_join_group (RewatchRangeSwapInv c F0 F_cur s sL R p sz32) ?_ ?_
      · rintro _ ⟨⟩ mA ⟨arA, harA, hwA, hrefsA, hnoA, hszA, hndA, hmA⟩
        clear hrank hwL hrefsL hnoL hndL hp_ref hp_no hpwf hsz_fit hsz_eq harL_len hmL
        have hp1_eq : (p + 1#64).toNat = p.toNat + 1 := bv64_add1_lt (by omega)
        have hp1_lt : (p + 1#64).toNat < arA.length := by omega
        let arB := arA.set (p + 1#64).toNat 2#32
        let sB : FullState := { sL with core := { sL.core with arena := arB } }
        obtain ⟨harB, hlenB, hwB, hrefsB_s, hrefB, hnoB, hndB⟩ :=
          rw_set_saved_step hlenL hp_ref0 hsz_fit2 hal_le harA hwA hrefsA hnoA hszA hndA
            hp_unwL hp1_eq
        have harB_len : arB.length = c.arena_cap := harB
        have hp3_eq : (p + 3#64).toNat = p.toNat + 3 := bv64_add3_lt (by omega)
        have hp4_eq : (p + 4#64).toNat = p.toNat + 4 := bv64_add4_lt (by omega)
        have hp3_lt : (p + 3#64).toNat < arB.length := by omega
        have hp4_lt : (p + 4#64).toNat < arB.length := by omega
        let l0 := arB[(p + 3#64).toNat]'hp3_lt
        let l1 := arB[(p + 4#64).toNat]'hp4_lt
        have hp32_eq : (p.setWidth 32).toNat = p.toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
        have hp32_lt : (p.setWidth 32).toNat < 0x80000000 := by omega
        have hp32_ne : p.setWidth 32 ≠ 0xFFFFFFFF#32 := fun h => by
          have := congrArg BitVec.toNat h; simp at this; omega
        have hlw0 := bv32_large_props l1
        have hlw1 := bv32_large_props l0
        have hszB : fullArenaClauseSizeCore sB.core p.toNat = sz32.toNat := by
          unfold fullArenaClauseSizeCore sB arB; rw [List.getElem?_set_ne (by omega)]; exact hszA
        have hp3_len : p.toNat + 3 < arB.length := by rw [← hp3_eq]; exact hp3_lt
        have hp4_len : p.toNat + 4 < arB.length := by rw [← hp4_eq]; exact hp4_lt
        have hl0_eq : arB[p.toNat + 3] = l0 := Option.some.inj (by
          rw [← List.getElem?_eq_getElem hp3_len, ← hp3_eq, List.getElem?_eq_getElem hp3_lt])
        have hl1_eq : arB[p.toNat + 4] = l1 := Option.some.inj (by
          rw [← List.getElem?_eq_getElem hp4_len, ← hp4_eq, List.getElem?_eq_getElem hp4_lt])
        have hl0_lt : l0.toNat < 2 * sB.core.cur_vars := by
          have h := rw_lit_lt (by rw [harB]; omega) hwB hrefB (hnoB p.toNat hp_ref0).2 hszB
            (j := 0) (by omega)
          rw [Nat.add_zero, List.getElem?_eq_getElem hp3_len, Option.getD_some, hl0_eq] at h
          exact h
        have hl1_lt : l1.toNat < 2 * sB.core.cur_vars := by
          have h := rw_lit_lt (by rw [harB]; omega) hwB hrefB (hnoB p.toNat hp_ref0).2 hszB
            (j := 1) (by omega)
          rw [show p.toNat + 3 + 1 = p.toNat + 4 by omega, List.getElem?_eq_getElem hp4_len,
            Option.getD_some, hl1_eq] at h
          exact h
        have hl0_ne_l1 : l1.toNat ≠ l0.toNat := by
          intro heq
          have hnd_p := hndB hnd p.toNat hrefB (hnoB p.toNat hp_ref0).2
          change ((fullArenaClauseLitsCore sB.core p.toNat).map (· / 2)).Nodup at hnd_p
          unfold fullArenaClauseLitsCore at hnd_p
          obtain ⟨m, hm_sz⟩ : ∃ m, sz32.toNat = m + 2 := ⟨sz32.toNat - 2, by omega⟩
          have hd0 : arB.drop (p.toNat + 3) = arB[p.toNat + 3] :: arB.drop (p.toNat + 4) :=
            List.drop_eq_getElem_cons hp3_len
          have hd1 : arB.drop (p.toNat + 4) = arB[p.toNat + 4] :: arB.drop (p.toNat + 5) :=
            List.drop_eq_getElem_cons hp4_len
          rw [hszB, hm_sz, hd0, hd1, List.take_succ_cons, List.take_succ_cons, List.map_cons,
            List.map_cons, List.map_cons, List.map_cons, List.nodup_cons, List.mem_cons] at hnd_p
          exact hnd_p.1 (Or.inl (by rw [hl0_eq, hl1_eq, heq]))
        have hwB_sp : WatchesInv F_cur sB.core := modeWatchesInv_to_sparse hwB.watches hdm0
        m6_steps; c0_call hpush
        refine ⟨c, sB, R, rfl, hlenB, hwB_sp.layout, fun h => by exfalso; revert h; decide,
          fun _ => ⟨hlw0.2, hp32_ne⟩, hm,
          fun ok1 wvec1 wstk1 wlen1 wu1 ws1 m1 hlen1 hlay1 hoth1 hok1t hok1f hm1 => ?_⟩
        have hfresh1 : (p.setWidth 32).toNat ∉ (watchLargePairs sB.core.wstk
            (fullWatchOffCore sB.core l0.toNat) (fullWatchSizeCore sB.core l0.toNat)).map
            (·.2.toNat) := by
          rw [hp32_eq]; intro hmem
          obtain ⟨pr, hpr, hpreq⟩ := List.mem_map.mp hmem
          exact Nat.ne_of_lt (hpr_ltL l0.toNat hl0_lt pr hpr) hpreq
        have hw1 := rw_push_step hwB hdm0 hlay1 hl0_lt hlw0.1
          (by rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left hl1_lt)
          hp32_lt (by rw [hp32_eq]; exact hrefB) hfresh1
          (Or.inl (by
            rw [hp32_eq, List.getElem?_eq_getElem hp3_len, Option.getD_some, hl0_eq]))
          hoth1 hok1t (fun h hlt => (hok1f h).1 hlt)
        clear hlenB hm
        m6_split
        · have hok1_t : ok1 = true := by assumption
          let k1 : FullCoreState :=
            { sB.core with wvec := wvec1, wstk := wstk1, wlen := wlen1, wusable := wu1 }
          m6_steps; c0_call hpush
          refine ⟨c, { core := k1, scratch := { s.scratch with wsort := ws1 } }, R, rfl, hlen1,
            hlay1, fun h => by exfalso; revert h; decide, fun _ => ⟨hlw1.2, hp32_ne⟩, hm1,
            fun ok2 wvec2 wstk2 wlen2 wu2 ws2 m2 hlen2 hlay2 hoth2 hok2t hok2f hm2 => ?_⟩
          have hs1_l1 : fullWatchSizeCore k1 l1.toNat = fullWatchSizeCore sB.core l1.toNat ∧
              ∀ i < fullWatchSizeCore sB.core l1.toNat,
                wstk1[fullWatchOffCore k1 l1.toNat + i]? =
                sB.core.wstk[fullWatchOffCore sB.core l1.toNat + i]? :=
            hoth1 l1.toNat hl1_lt hl0_ne_l1
          have hfresh2 : (p.setWidth 32).toNat ∉ (watchLargePairs wstk1
              (fullWatchOffCore k1 l1.toNat) (fullWatchSizeCore k1 l1.toNat)).map (·.2.toNat) := by
            rw [hs1_l1.1, watchLargePairs_congr hs1_l1.2, hp32_eq]
            intro hmem
            obtain ⟨pr, hpr, hpreq⟩ := List.mem_map.mp hmem
            exact Nat.ne_of_lt (hpr_ltL l1.toNat hl1_lt pr hpr) hpreq
          have hw2 := rw_push_step hw1 hdm0 hlay2 hl1_lt hlw1.1
            (by rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left hl0_lt)
            hp32_lt (by rw [hp32_eq]; exact hrefB) hfresh2
            (Or.inr (by
              rw [hp32_eq, List.getElem?_eq_getElem hp4_len, Option.getD_some, hl1_eq]))
            hoth2 hok2t (fun h hlt => (hok2f h).1 hlt)
          m6_split
          · have hok2_t : ok2 = true := by assumption
            have hp_next_eq : (p + 3#64 + sz32.setWidth 64).toNat = p.toNat + 3 + sz32.toNat :=
              bv64_add3_zext_lt (by omega)
            obtain ⟨_, _, hok1_sz, hok1_pre, hw10, hw11⟩ := hok1t hok1_t
            obtain ⟨_, _, hok2_sz, hok2_pre, hw20, hw21⟩ := hok2t hok2_t
            let k2 : FullCoreState :=
              { sB.core with wvec := wvec2, wstk := wstk2, wlen := wlen2, wusable := wu2 }
            have hpr_next : ∀ l < 2 * s.core.cur_vars,
                ∀ pr ∈ watchLargePairs wstk2 (fullWatchOffCore k2 l) (fullWatchSizeCore k2 l),
                  pr.2.toNat < (p + 3#64 + sz32.setWidth 64).toNat := by
              rw [hp_next_eq]
              exact rw_push_pr_lt (k := sB.core) hwB hdm0 hl0_lt hl1_lt hlw0.1 hlw1.1 hp32_eq
                (by omega) hpr_ltL hw1 hoth1 hok1_sz hok1_pre hw10 (hw11 rfl)
                hoth2 hok2_sz hok2_pre hw20 (hw21 rfl)
            clear hoth1 hok1t hok1_t hok1f hwB_sp hlw0 hoth2 hok2t hok2_t hok2f hlw1
              hlen1 hlay1 hm1 hpush
            m6_steps
            refine hLoopL (p + 3#64 + sz32.setWidth 64, ()) m2
              (by dsimp only; rw [hp_next_eq]; omega)
              ⟨by rw [hp_next_eq]; omega, fun hlt => by
                rw [hp_next_eq] at hlt ⊢; exact hnext_mem.resolve_left (by omega),
               arB, wvec2, wstk2, wlen2, wu2, ws2, hlen2, hw2, hrefsB_s, hnoB, hpr_next, hndB,
               hm2⟩
          · clear hoth1 hok1t hok1_t hok1f hwB_sp hlw0 hoth2 hok2t hok2f hlw1 hlen1 hlay1 hm1 hpush
            m6_steps
            exact hQ false arB wvec2 wstk2 wlen2 wu2 1#64 ws2 m
              ⟨{ hlen2.core_ok with }, hlen2.scratch_ok⟩
              (fullWitnessInv_with_oom hw2 (fun h => by cases h)) hndB hrefsB_s (fun _ => rfl)
              Bool.noConfusion (full_mem_cast_rw hm rfl)
        · clear hoth1 hok1t hok1f hwB_sp hlw0 hm
          m6_steps
          exact hQ false arB wvec1 wstk1 wlen1 wu1 1#64 ws1 m
            ⟨{ hlen1.core_ok with }, hlen1.scratch_ok⟩
            (fullWitnessInv_with_oom hw1 (fun h => by cases h)) hndB hrefsB_s (fun _ => rfl)
            Bool.noConfusion (full_mem_cast_rw hm rfl)
      · intro JA hJA
        clear hLoopL JL hQ hpush hnext_mem hw hlen hno_sg hdst_eq hdm0 hp_le hp_mem hsz_ge3
          hsz_fit hp2_eq hst_le hst_mem hpr_lt hpr_ltL
        m6_split
        · have hp3_eq : (p + 3#64).toNat = p.toNat + 3 := bv64_add3_lt (by omega)
          have hb0 := rw_lit_bds (k := sL.core) rfl (by change _ ≤ arL.length; omega) hwL hp_ref
            hp_no.2 hsz_eq.symm (by omega : 0 < sz32.toNat) hp3_eq hv_len hl_len hcv_le
          m6_steps; c0_call hrank
          refine ⟨s.core.vals, s.core.lvl, FullValsLvlRest c sL ⋆ R,
            by simpa using hb0.1, by simpa using hb0.2, focus_full_vals_lvl hmL, fun r0 => ?_⟩
          m6_steps
          refine wp_loop_inv
            (fun (i0, _r0, i, ()) m1 =>
              mL = m1 ∧ i0.toNat < sz32.toNat ∧ 1 ≤ i.toNat ∧ i.toNat ≤ sz32.toNat)
            (fun (_, _, i, ()) _ => sz32.toNat - i.toNat)
            (fun J1 hLoop1 => by
              m6_steps; exact hLoop1 (0#32, r0, 1#32, ()) mL
                ⟨rfl, by simp; omega, by decide, by simp; omega⟩)
            (fun J1 (i0, r0c, i, ()) _ ⟨rfl, hi0_lt, hi1, hi_le⟩ hLoop1 => ?_)
          m6_split
          · have hi_lt : i.toNat < sz32.toNat := by c0_bound
            have hi_next : (i + 1#32).toNat = i.toNat + 1 := bv32_add1_lt (by omega)
            have hpi_eq : (p + 3#64 + i.setWidth 64).toNat = p.toNat + 3 + i.toNat :=
              bv64_add3_zext_lt (by omega)
            have hb_i := rw_lit_bds (k := sL.core) rfl (by change _ ≤ arL.length; omega) hwL hp_ref
              hp_no.2 hsz_eq.symm hi_lt hpi_eq hv_len hl_len hcv_le
            m6_steps; c0_call hrank
            refine ⟨s.core.vals, s.core.lvl, FullValsLvlRest c sL ⋆ R,
              by simpa using hb_i.1, by simpa using hb_i.2, focus_full_vals_lvl hmL, fun rk => ?_⟩
            m6_steps
            · exact hLoop1 (i, rk, i + 1#32, ()) mL (by dsimp only; rw [hi_next]; omega)
                ⟨rfl, hi_lt, by rw [hi_next]; omega, by rw [hi_next]; omega⟩
            · exact hLoop1 (i0, r0c, i + 1#32, ()) mL (by dsimp only; rw [hi_next]; omega)
                ⟨rfl, hi0_lt, by rw [hi_next]; omega, by rw [hi_next]; omega⟩
          · clear hLoop1 J1
            m6_to_group
            refine wp_join_group (RewatchRangeSwapInv c F0 F_cur s sL R p sz32) ?_ ?_
            · rintro _ ⟨⟩ m1 ⟨ar1, har1, hw1, hrefs1, hno1, hsz1, hnd1, hm1⟩
              clear hwL hrefsL hnoL hndL hp_ref hp_no hpwf harL_len hb0 r0 hmL
              let s1 : FullState := { sL with core := { sL.core with arena := ar1 } }
              have hp_ref1 : p.toNat ∈ fullArenaClauseRefsCore s1.core :=
                show p.toNat ∈ fullArenaClauseRefs s1 by rw [hrefs1]; exact hp_ref0
              have hp4_eq : (p + 4#64).toNat = p.toNat + 4 := bv64_add4_lt (by omega)
              have hb0s := rw_lit_bds (k := s1.core) rfl (by rw [har1]; omega) hw1 hp_ref1
                (hno1 _ hp_ref0).2 hsz1 (by omega : 0 < sz32.toNat) hp3_eq hv_len hl_len hcv_le
              have hl0_v1 : (ar1[(p + 3#64).toNat]'(by omega)).toNat < s.core.vals.length :=
                hb0s.1
              have hb1 := rw_lit_bds (k := s1.core) rfl (by rw [har1]; omega) hw1 hp_ref1
                (hno1 _ hp_ref0).2 hsz1 (by omega : 1 < sz32.toNat) (idx := (p + 4#64).toNat)
                (by rw [hp4_eq]) hv_len hl_len hcv_le
              have hl1_v : (ar1[(p + 4#64).toNat]'(by omega)).toNat < s.core.vals.length := hb1.1
              c0_hsteps_nogrp
              refine wp_join_group (fun (_, i1, ()) m2 => m1 = m2 ∧ i1.toNat < sz32.toNat) ?_ ?_
              · rintro _ ⟨_, i1, ⟨⟩⟩ m2 ⟨hm2, hi1_lt⟩
                subst m2; clear hrank hl0_v1 hb0s hb1 hl1_v
                refine wp_join_group (ts := []) (RewatchRangeSwapInv c F0 F_cur s sL R p sz32)
                  (fun _ ⟨⟩ mA h => by c0_hsteps_nogrp; exact hJA () mA h) ?_
                intro Js0 hJs0
                have hpi1_eq : (p + 3#64 + i1.setWidth 64).toNat = p.toNat + 3 + i1.toNat :=
                  bv64_add3_zext_lt (by omega)
                have hpi1_lt : (p + 3#64 + i1.setWidth 64).toNat < ar1.length := by omega
                obtain ⟨hkeep1, hswap1⟩ := rw_swap_pair (fun m' => hJs0 () m') hlenL hp_ref0
                  hsz_fit2 hal_le har1 hw1 hrefs1 hno1 hsz1 hnd1 hp_unwL
                  (a := 1) (b := i1.toNat) (by omega) hi1_lt hm1
                clear hw1 hrefs1 hno1 hsz1 hnd1
                c0_hsplit
                · c0_hsteps_nogrp
                  have hp31_eq : (p + 4#64).toNat = p.toNat + 3 + 1 := bv64_add4_lt (by omega)
                  exact hswap1 m _ (list_swap_eq_idx hp31_eq hpi1_eq (by omega) hpi1_lt) hm
                · c0_hsteps_nogrp; exact hkeep1
              · intro Js hJs
                refine wp_join_group (fun _ m2 => m1 = m2) ?_ ?_
                · rintro _ ⟨⟩ m2 hm2; subst m2; c0_hsteps_nogrp; c0_call hrank
                  refine ⟨s.core.vals, s.core.lvl, FullValsLvlRest c s1 ⋆ R, by simpa using hb1.1,
                    by simpa using hb1.2, focus_full_vals_lvl hm1, fun r1 => ?_⟩
                  c0_hsteps_nogrp
                  refine wp_join_group (fun (_, i1, _, ()) m2 => m1 = m2 ∧ i1.toNat < sz32.toNat)
                    (fun _ ⟨i', i1', _, ⟨⟩⟩ m2 h => by
                      c0_hsteps_nogrp; exact hJs (i', i1', ()) m2 h) ?_
                  intro Jbrk hJbrk; c0_hsteps_nogrp
                  refine wp_loop_inv (ts := [i32, i32, i64])
                    (fun (i, i1, _r1, ()) m2 =>
                      m1 = m2 ∧ i1.toNat < sz32.toNat ∧ 2 ≤ i.toNat ∧ i.toNat ≤ sz32.toNat)
                    (fun (i, _, _, _) _ => sz32.toNat - i.toNat)
                    (fun J2 hLoop2 => by
                      c0_hsteps_nogrp; exact hLoop2 (2#32, 1#32, r1, ()) m1
                        ⟨rfl, by simp; omega, by decide, by simp; omega⟩)
                    (fun J2 (i, i1, r1c, ()) _ ⟨rfl, hi1_lt, hi2, hi_le2⟩ hLoop2 => ?_)
                  c0_hsplit
                  · have hi_lt : i.toNat < sz32.toNat := by c0_bound
                    have hi_next : (i + 1#32).toNat = i.toNat + 1 := bv32_add1_lt (by omega)
                    have hpi_eq : (p + 3#64 + i.setWidth 64).toNat = p.toNat + 3 + i.toNat :=
                      bv64_add3_zext_lt (by omega)
                    have hbi := rw_lit_bds (k := s1.core) rfl (by change _ ≤ ar1.length; omega) hw1
                      hp_ref1 (hno1 _ hp_ref0).2 hsz1 hi_lt hpi_eq hv_len hl_len hcv_le
                    have hli_v : (ar1[(p + 3#64 + i.setWidth 64).toNat]'(by omega)).toNat <
                        s.core.vals.length := hbi.1
                    c0_hsteps_nogrp
                    refine wp_join_group (fun _ m2 => m1 = m2) ?_ ?_
                    · rintro _ ⟨⟩ m2 hm2; subst m2; c0_hsteps_nogrp; c0_call hrank
                      refine ⟨s.core.vals, s.core.lvl, FullValsLvlRest c s1 ⋆ R,
                        by simpa using hbi.1, by simpa using hbi.2,
                        focus_full_vals_lvl hm1, fun rk => ?_⟩
                      refine wp_join_group (ts := [i32, i64])
                        (fun (i1', _) mJ => mJ = m1 ∧ i1'.toNat < sz32.toNat)
                        (fun _ ⟨i1', r1', ⟨⟩⟩ mJ ⟨hmJ, hi1'_lt⟩ => by
                          c0_hsteps_nogrp; exact hLoop2 (i + 1#32, i1', r1', ()) mJ
                            (by dsimp only; rw [hi_next]; omega)
                            ⟨hmJ.symm, hi1'_lt, by rw [hi_next]; omega, by rw [hi_next]; omega⟩)
                        (fun Js2 hJs2 => by
                          c0_hsteps_nogrp
                          · exact hJs2 (i, rk, ()) m1 ⟨rfl, hi_lt⟩
                          · exact hJs2 (i1, r1c, ()) m1 ⟨rfl, hi1_lt⟩)
                    · intro Js3 hJs3; c0_hsplit
                      · c0_hsplit
                        · c0_hsteps_nogrp; exact hJbrk (i, i, r1c, ()) m1 ⟨rfl, hi_lt⟩
                        · c0_hsteps_nogrp; exact hJs3 () m1 rfl
                      · c0_hsteps_nogrp; exact hJs3 () m1 rfl
                  · c0_hsteps_nogrp; exact hJbrk (i, i1, r1c, ()) m1 ⟨rfl, hi1_lt⟩
                · intro Js1 hJs1; c0_hsplit
                  · c0_hsplit
                    · c0_hsteps_nogrp; exact hJs1 () m1 rfl
                    · c0_hsteps_nogrp; exact hJs _ m1 ⟨rfl, by simp; omega⟩
                  · c0_hsteps_nogrp; exact hJs1 () m1 rfl
            · intro J1s hJ1s
              have hpi0_eq : (p + 3#64 + i0.setWidth 64).toNat = p.toNat + 3 + i0.toNat :=
                bv64_add3_zext_lt (by omega)
              have hpi0_lt : (p + 3#64 + i0.setWidth 64).toNat < arL.length := by omega
              obtain ⟨hkeep0, hswap0⟩ := rw_swap_pair (fun m' => hJ1s () m') hlenL hp_ref0
                hsz_fit2 hal_le harL_len hwL hrefsL hnoL hsz_eq.symm hndL hp_unwL
                (a := 0) (b := i0.toNat) (by omega) hi0_lt hmL
              clear hrank r0 hb0 hp_no hpwf hwL hrefsL hnoL hndL hp_unwL hp_ref0 hsz_eq hnd hJ1s JA
                hJA hp_ref hp_lt hsz_ge32 hmax_lt hcv_le hv_len hl_len
              c0_hsplit
              · c0_hsteps_nogrp; exact hswap0 m _ (list_swap_eq_idx hp3_eq hpi0_eq (by
                    omega) hpi0_lt) hm
              · c0_hsteps_nogrp; exact hkeep0
        · m6_steps; exact hJA () mL ⟨arL, harL_len, hwL, hrefsL, hnoL, hsz_eq.symm, hndL, hmL⟩
    · m6_steps
      exact hQ true arL wvecL wstkL wlenL wuL s.core.oom wsL mL hlenL hwL hndL hrefsL
        (fun h => Bool.noConfusion h) (fun _ => rfl) hmL

theorem kissat_rewatch_arena_impl_wp (Γ : Env)
    (hRange : ∀ a m Q X, fullRewatchRangeSpec a m Q X →
      Γ "kissat_rewatch_clauses_range" [i64, i64, i64] [.bool] a m Q X) :
    ∀ a m Q X, fullRewatchArenaSpec a m Q X →
      Func.wp Γ kissat_rewatch_arena_impl_body a m Q X := by
  rintro ⟨h, dst, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, rfl, hlen, hw, hnd, hdm0, hdst_eq, hzero, hno_sg, hm, hQ⟩
  m6_steps; c0_call hRange
  exact ⟨c, F0, F_cur, s, R, rfl, hlen, Nat.zero_le _,
    fun hpos => fullArenaClauseRefs_zero_mem hw.arena hpos, hdst_eq, hw, hnd, hdm0,
    fun l hl pr (hm : pr ∈ watchLargePairs s.core.wstk (fullWatchOff s l) (fullWatchSize s l)) =>
      False.elim (by have := hzero l hl; rw [this] at hm; cases hm),
    fun r hr => ⟨(hno_sg r hr).2, (hno_sg r hr).1⟩, hm, hQ⟩

theorem kissat_rewatch_arena_wp (Γ : Env)
    (hSub : ∀ a m Q X, fullRewatchArenaSpec a m Q X →
      Γ "kissat_rewatch_arena_impl" [i64, i64] [.bool] a m Q X) :
    ∀ a m Q X, fullRewatchArenaSpec a m Q X →
      Func.wp Γ kissat_rewatch_arena_body a m Q X := by
  intro ⟨_, _, ⟨⟩⟩ _ _ _ hs; unfold Func.wp kissat_rewatch_arena_body
  c0_hsteps; c0_call hSub; rwa [collect_fwd1_rw]

end

end LeanQbe.T.Examples.Kissat.Proof.Collect
