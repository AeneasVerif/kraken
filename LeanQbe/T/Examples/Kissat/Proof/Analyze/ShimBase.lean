/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Analyze.Spec
public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Analyze.Base
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Logic.MemLemmas

/-!
# Stage-2a Legacy State & Frame Bridges for `Proof.Analyze` (`Proof.Analyze.ShimBase`)

Pure invariant bridges, `FullState` patching, and the `4` extra-frame predicates + `FullM6HdrMem`
open/reconstruct lemmas (`reasons`, `restoreBump`, `failedLit`, `analyze`) used by
`Proof.Analyze.Shim` and `Proof.Analyze.Cert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Analyze.Shim

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Proofs.Analyze
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Pure Arena / Watch / Header Projection Equalities -/

public theorem arenaSkipShrk_eq_legacy (ar : List (BitVec 32)) (alen : Nat) :
    ∀ p fuel, Spec.Arena.arenaSkipShrk ar alen p fuel = fullArenaSkipShrk ar alen p fuel
  | _, 0 => rfl
  | p, fuel + 1 => by
    unfold Spec.Arena.arenaSkipShrk fullArenaSkipShrk
    split
    · split
      · exact arenaSkipShrk_eq_legacy ar alen (p + 1) fuel
      · rfl
    · rfl

public theorem arenaNextOff_eq_legacy (ar : List (BitVec 32)) (alen cref : Nat) :
    Spec.Arena.arenaNextOff ar alen cref = fullArenaNextOff ar alen cref := by
  unfold Spec.Arena.arenaNextOff fullArenaNextOff
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · exact arenaSkipShrk_eq_legacy ar alen _ _
      · rfl

public theorem arenaScanRefs_eq_legacy (ar : List (BitVec 32)) (alen : Nat) :
    ∀ pos fuel, arenaScanRefs ar alen pos fuel = fullArenaScanRefs ar alen pos fuel
  | _, 0 => rfl
  | pos, fuel + 1 => by
    unfold arenaScanRefs fullArenaScanRefs
    split
    · rw [arenaNextOff_eq_legacy, arenaScanRefs_eq_legacy]
    · rfl

public theorem arenaClauseRefs_eq_legacy {h : FullHdr} {k : FullCoreState}
    (hal : h.arena_len.toNat = k.arena_len) :
    arenaClauseRefs h k.arena = fullArenaClauseRefsCore k := by
  unfold arenaClauseRefs fullArenaClauseRefsCore
  rw [hal]
  exact arenaScanRefs_eq_legacy k.arena k.arena_len 0 k.arena_len

public theorem ofNat64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

public theorem keep_nat_eq {n : Nat} (hlt : n < 2 ^ 64) (x : BitVec 64) :
    (if BitVec.ofNat 64 n = x then n else x.toNat) = x.toNat := by
  by_cases h : BitVec.ofNat 64 n = x
  · simp only [h, ↓reduceIte]; rw [← h, ofNat64_toNat_of_lt hlt]
  · simp only [h, ↓reduceIte]

public theorem bv64_ofNat_32_eq_setWidth (x : BitVec 64) :
    BitVec.ofNat 32 x.toNat = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

public theorem toFullHdr_cfgEq (c : FullCfg) (s₁ s₂ : FullState) :
    (toFullHdr c s₁).CfgEq (toFullHdr c s₂) := rfl

private def patchExtFrom (a b : List (BitVec 64)) (lo : Nat) : Nat → List (BitVec 64)
  | 0 => a
  | n + 1 => (patchExtFrom a b lo n).set (lo + n) (b[lo + n]?.getD 0#64)

private theorem patchExtFrom_w2b (a b : List (BitVec 64)) (lo : Nat) (hlo : 8 ≤ lo) :
    ∀ n, Proof.Spec.M6ExtW2bPres a (patchExtFrom a b lo n)
  | 0 => Proof.Spec.M6ExtW2bPres.refl a
  | n + 1 =>
    Proof.Spec.M6ExtW2bPres.trans (patchExtFrom_w2b a b lo hlo n)
      (Proof.Spec.M6ExtW2bPres.set_ge8 _ (by omega))

private theorem patchExtFrom_len (a b : List (BitVec 64)) (lo : Nat) :
    ∀ n, (patchExtFrom a b lo n).length = a.length
  | 0 => rfl
  | n + 1 => by simp only [patchExtFrom, List.length_set, patchExtFrom_len a b lo n]

private theorem patchExtFrom_get_lt (a b : List (BitVec 64)) (lo : Nat) :
    ∀ n k, k < lo → (patchExtFrom a b lo n)[k]? = a[k]?
  | 0, _, _ => rfl
  | n + 1, k, hk => by
    simp only [patchExtFrom]
    rw [List.getElem?_set_ne (by omega)]
    exact patchExtFrom_get_lt a b lo n k hk

private theorem patchExtFrom_get_in (a b : List (BitVec 64)) (lo : Nat) :
    ∀ n k, lo ≤ k → k < lo + n → k < a.length →
      (patchExtFrom a b lo n)[k]? = some (b[k]?.getD 0#64)
  | 0, _, _, hk, _ => by omega
  | n + 1, k, hlo, hk, ha => by
    simp only [patchExtFrom]
    by_cases heq : k = lo + n
    · subst heq
      rw [List.getElem?_set_self (by rw [patchExtFrom_len]; exact ha)]
    · rw [List.getElem?_set_ne (by omega)]
      exact patchExtFrom_get_in a b lo n k hlo (by omega) ha

public theorem extFrame_w2aOnly_of_m6ExtW2aRel {ext ext' : List (BitVec 64)}
    (h : M6ExtW2aRel ext ext') : ExtFrame.w2aOnly.rel ext ext' := by
  intro hi
  have ⟨hi', hw2b⟩ := h hi
  have hlen : ext.length = 288 := hi.1
  have hlen' : ext'.length = 288 := hi'.1
  refine ⟨hi', ?_⟩
  have hpeq : patchExtFrom ext ext' 8 280 = ext' := by
    apply List.ext_getElem?
    intro k
    by_cases hk0 : k = 0
    · subst hk0; rw [patchExtFrom_get_lt ext ext' 8 280 0 (by omega), hi.2, hi'.2]; rfl
    · by_cases hk8 : k < 8
      · rw [patchExtFrom_get_lt ext ext' 8 280 k hk8, hw2b k (by omega) hk8]
      · by_cases hk288 : k < 288
        · rw [patchExtFrom_get_in ext ext' 8 280 k (by omega) (by omega)
            (by rw [hlen]; exact hk288)]
          have hk' : k < ext'.length := by rw [hlen']; exact hk288
          rw [List.getElem?_eq_getElem hk', Option.getD_some]
        · rw [List.getElem?_eq_none (by rw [patchExtFrom_len, hlen]; omega),
            List.getElem?_eq_none (by rw [hlen']; omega)]
  rw [← hpeq]
  exact patchExtFrom_w2b ext ext' 8 (Nat.le_refl 8) 280

public theorem extFrame_w2aOnly_refl (ext : List (BitVec 64)) :
    ExtFrame.w2aOnly.rel ext ext :=
  fun hi => ⟨hi, Proof.Spec.M6ExtW2bPres.refl ext⟩

public theorem extFrame_w2aOnly_trans {e1 e2 e3 : List (BitVec 64)}
    (h12 : ExtFrame.w2aOnly.rel e1 e2) (h23 : ExtFrame.w2aOnly.rel e2 e3) :
    ExtFrame.w2aOnly.rel e1 e3 := fun hi =>
  let ⟨hi2, hp12⟩ := h12 hi
  let ⟨hi3, hp23⟩ := h23 hi2
  ⟨hi3, Proof.Spec.M6ExtW2bPres.trans hp12 hp23⟩

public theorem fullM6_focus_fullMem {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    (FullMem c s ⋆ (array64 (c.hdr - 2304) ext ⋆ R)) m := by
  unfold FullM6HdrMem m6ExtMem m6ExtAddr at hm
  rw [sep_assoc] at hm
  exact sep_swap_l hm

public theorem fullM6_unfocus_fullMem {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullMem c s ⋆ (array64 (c.hdr - 2304) ext ⋆ R)) m) :
    (FullM6HdrMem c ext s ⋆ R) m := by
  unfold FullM6HdrMem m6ExtMem m6ExtAddr
  rw [sep_assoc]
  exact sep_swap_l hm

public theorem hdr_cap_toNat_eqs (c : FullCfg) (s : FullState) :
    let h := toFullHdr c s
    h.max_vars.toNat = c.max_vars ∧
    h.arena_cap.toNat = c.arena_cap ∧
    h.wcap.toNat = c.wcap ∧
    h.delayed_cap.toNat = c.delayed_cap ∧
    h.scratch_cap.toNat = c.scratch_cap ∧
    h.red_cap.toNat = c.red_cap ∧
    h.extend_cap.toNat = c.extend_cap ∧
    h.d.mv.toNat = c.mv ∧
    h.bva_cap.toNat = c.bva_cap := by
  have hm := c.hmaxv; have ha := c.harena; have hw := c.hwcap
  have hd := c.hdel; have hs := c.hscr; have hr := c.hred; have he := c.hext
  have hmv := c.hmv; have hbva := c.hbva
  unfold dimacsBound at hm ha hw hd hs hr he hmv
  dsimp only [toFullHdr, toKissatDimacs]
  exact ⟨ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega)⟩

public theorem hdr_cur_toNat_eqs (c : FullCfg) (s : FullState) (hlen : s.LengthsOk c) :
    let h := toFullHdr c s
    h.cur_vars.toNat = s.core.cur_vars ∧
    h.arena_len.toNat = s.core.arena_len ∧
    h.wlen.toNat = s.core.wlen ∧
    h.trail_end.toNat = s.core.trail_end ∧
    h.propagated.toNat = s.core.propagated ∧
    h.tmp_len.toNat = s.core.tmp_len ∧
    h.min_clr_len.toNat = s.core.min_clr_len := by
  have hm := c.hmaxv; have ha := c.harena; have hw := c.hwcap
  unfold dimacsBound at hm ha hw
  have hcv := hlen.core_ok.cur_vars_le; have hal := hlen.core_ok.arena_len_le
  have hwl := hlen.core_ok.wlen_le; have hte := hlen.core_ok.trail_end_le
  have hpr := hlen.core_ok.propagated_le; have htl := hlen.core_ok.tmp_len_le
  have hmc := hlen.core_ok.min_clr_len_le
  dsimp only [toFullHdr]
  exact ⟨ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega)⟩

public theorem hdr_cur_level_toNat {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hcl : s.core.cur_level ≤ s.core.trail_end) :
    (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
  have hm := c.hmaxv; unfold dimacsBound at hm
  have hcv := hlen.core_ok.cur_vars_le; have hte := hlen.core_ok.trail_end_le
  dsimp only [toFullHdr]
  exact ofNat64_toNat_of_lt (by omega)

public theorem hdr_extend_len_toNat {c : FullCfg} {s : FullState}
    (hext : s.scratch.extend_len ≤ c.extend_cap) :
    (toFullHdr c s).extend_len.toNat = s.scratch.extend_len := by
  have he := c.hext; unfold dimacsBound at he
  dsimp only [toFullHdr]
  exact ofNat64_toNat_of_lt (by omega)

public theorem restoreBumpHdrFrame_symm {h₁ h₂ : FullHdr} (hf : RestoreBumpHdrFrame h₁ h₂) :
    RestoreBumpHdrFrame h₂ h₁ :=
  ⟨hf.cfg.symm, hf.core.symm, hf.extend_len.symm⟩

public theorem withHdr_core_of_coreExceptMcl {c : FullCfg} {s : FullState} {h : FullHdr}
    (hc : coreHdrExceptMcl h = coreHdrExceptMcl (toFullHdr c s))
    (hmc_lt : s.core.min_clr_len < 2 ^ 64) :
    (s.withHdr h).core = { s.core with min_clr_len := h.min_clr_len.toNat } := by
  rcases s with ⟨core, scratch⟩
  cases core
  dsimp only [coreHdrExceptMcl, toFullHdr, toKissatDimacs] at hc
  simp only [CoreHdrExceptMcl.mk.injEq] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28⟩ := hc
  dsimp only [FullState.withHdr]
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, ↓reduceIte, keep_nat_eq hmc_lt]

public theorem withHdr_extend_len_of_eq {c : FullCfg} {s : FullState} {h : FullHdr}
    (he : h.extend_len = (toFullHdr c s).extend_len) :
    (s.withHdr h).scratch.extend_len = s.scratch.extend_len := by
  simp only [withHdr_scratch_extend_len, he, toFullHdr, ↓reduceIte]

/-! ## 2. Arena, Watch, Witness, Cut, OTFS, Conflict & Mark Bridges -/

public theorem arenaClausesInv_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (h : FullArenaClausesInv c F_cur s.core) :
    ArenaClausesInv F_cur (toFullHdr c s) s.core.arena := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  refine ⟨hal.symm ▸ h.len_ok, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [hrefs] at hr; have hwf := h.refs_wf r hr
    simp only [hal, arenaNextOff_eq_legacy, arenaClauseSize, fullArenaClauseSizeCore] at hwf ⊢
    exact hwf
  · rw [hrefs] at hr; rw [hal]; exact h.shrk_term r hr
  · rw [hrefs] at hr; rw [hcv]; exact h.lits_lt r hr
  · rw [hrefs] at hr; exact h.entails r hr

public theorem arenaClausesInv_to_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c)
    (h : ArenaClausesInv F_cur (toFullHdr c s) s.core.arena) :
    FullArenaClausesInv c F_cur s.core := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  refine ⟨hal ▸ h.len_ok, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [← hrefs] at hr; have hwf := h.refs_wf r hr
    simp only [hal, arenaNextOff_eq_legacy, arenaClauseSize, fullArenaClauseSizeCore] at hwf ⊢
    exact hwf
  · rw [← hrefs] at hr; have hs := h.shrk_term r hr; rwa [hal] at hs
  · rw [← hrefs] at hr; have hl := h.lits_lt r hr; rwa [hcv] at hl
  · rw [← hrefs] at hr; exact h.entails r hr

public theorem arenaVarsNodup_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (h : FullArenaVarsNodup s) :
    ArenaVarsNodup (toFullHdr c s) s.core.arena := by
  obtain ⟨_, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  intro r hr hng; rw [arenaClauseRefs_eq_legacy hal] at hr; exact h r hr hng

public theorem arenaVarsNodup_to_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (h : ArenaVarsNodup (toFullHdr c s) s.core.arena) :
    FullArenaVarsNodup s := by
  obtain ⟨_, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  intro r hr hng; change r ∈ fullArenaClauseRefsCore s.core at hr
  rw [← arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal] at hr; exact h r hr hng

public theorem lastLearnedWf_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (h : FullLastLearnedWf s) :
    LastLearnedWf (toFullHdr c s) s.core.arena s.scratch.last_learned := by
  obtain ⟨_, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  intro i hi; have h0 := h i hi; dsimp only at h0 ⊢; rwa [arenaClauseRefs_eq_legacy hal]

public theorem lastLearnedWf_to_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c)
    (h : LastLearnedWf (toFullHdr c s) s.core.arena s.scratch.last_learned) :
    FullLastLearnedWf s := by
  obtain ⟨_, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  intro i hi; have h0 := h i hi; dsimp only at h0 ⊢
  change _ = 0xFFFFFFFF#32 ∨ _ ∈ fullArenaClauseRefsCore s.core
  rwa [← arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal]

public theorem sparseWatchSliceOk_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) {lit p rem : Nat}
    (h : Proof.Spec.WatchSliceOk F_cur s.core lit p rem) :
    SparseWatchSliceOk F_cur (toFullHdr c s) s.core.arena s.core.wstk lit p rem := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 (hcv.symm ▸ h4) h5 ih
  | large h1 h2 h3 h4 h5 _ ih => exact .large h1 h2 h3 h4 (hrefs.symm ▸ h5) ih

public theorem sparseWatchSliceOk_to_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) {lit p rem : Nat}
    (h : SparseWatchSliceOk F_cur (toFullHdr c s) s.core.arena s.core.wstk lit p rem) :
    Proof.Spec.WatchSliceOk F_cur s.core lit p rem := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 (hcv ▸ h4) h5 ih
  | large h1 h2 h3 h4 h5 _ ih => exact .large h1 h2 h3 h4 (hrefs ▸ h5) ih

public theorem watchLargePairs_eq_arena {wstk : List (BitVec 32)} :
    ∀ rem p : Nat,
      Proof.Spec.watchLargePairs wstk p rem = Spec.Arena.arenaWatchLargePairs wstk p rem
  | 0, _ => rfl
  | r + 1, p => by
    unfold Proof.Spec.watchLargePairs Spec.Arena.arenaWatchLargePairs
    by_cases hfl : (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32
    · simp only [hfl, ↓reduceIte]; cases r with
      | zero => rfl | succ r' => exact congrArg _ (watchLargePairs_eq_arena r' (p + 2))
    · simp only [hfl, ↓reduceIte]; exact watchLargePairs_eq_arena r (p + 1)

public theorem sparseWatchesInv_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hdm : s.core.dense_mode = 0#64)
    (h : Proof.Spec.ModeWatchesInv F_cur s.core) (hb : FullBcpInv s.core) :
    SparseWatchesInv F_cur (toFullHdr c s) s.core.arena s.core.wvec s.core.wstk := by
  obtain ⟨hcv, hal, hwl, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  simp only [Proof.Spec.ModeWatchesInv, hdm, ↓reduceIte] at h
  have hoom : (toFullHdr c s).oom = s.core.oom := rfl
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  exact
    { bounds := by rw [hcv, hwl]; exact h.layout.bounds
      pos_off := by rw [hcv]; exact h.layout.pos_off
      disjoint := by rw [hcv]; exact h.layout.disjoint
      no_sentinel := by rw [hcv]; exact h.layout.no_sentinel
      slices := fun l hl => sparseWatchSliceOk_of_legacy hlen (h.slices l (hcv ▸ hl))
      srch_ok := by
        intro r hr hng
        exact hb.srch_ok r (hrefs ▸ hr)
          (by simpa only [fullArenaClauseGarbCore, fullArenaHdrCore] using hng)
      large_pairs_ok := fun l hl => by
        have hwp := hb.watch_ok hdm l (hcv ▸ hl)
        rw [← watchLargePairs_eq_arena]
        refine ⟨by simpa only [watchOff, watchSize, fullWatchOffCore, fullWatchSizeCore] using
          hwp.1, fun pr hmem => ?_⟩
        have hmem' : pr ∈ Proof.Spec.watchLargePairs s.core.wstk (fullWatchOffCore s.core l)
            (fullWatchSizeCore s.core l) := by
          simpa only [watchOff, watchSize, fullWatchOffCore, fullWatchSizeCore] using hmem
        have hpr := hwp.2 pr hmem'
        exact ⟨hcv ▸ hpr.1, hrefs ▸ hpr.2.1, fun ho hng =>
          hpr.2.2 (hoom ▸ ho)
            (by simpa only [fullArenaClauseGarbCore, fullArenaHdrCore] using hng)⟩ }

public theorem fullBcpInv_of_sparse {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (_hdm : s.core.dense_mode = 0#64)
    (hw : SparseWatchesInv F_cur (toFullHdr c s) s.core.arena s.core.wvec s.core.wstk) :
    FullBcpInv s.core := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  have hoom : (toFullHdr c s).oom = s.core.oom := rfl
  refine ⟨fun r hr hng => ?_, fun _ l hl => ?_⟩
  · exact hw.srch_ok r (hrefs ▸ hr)
      (by simpa only [fullArenaClauseGarbCore, fullArenaHdrCore] using hng)
  · have hwp := hw.large_pairs_ok l (hcv.symm ▸ hl)
    rw [← watchLargePairs_eq_arena] at hwp
    refine ⟨by simpa only [watchOff, watchSize, fullWatchOffCore, fullWatchSizeCore] using hwp.1,
      fun pr hmem => ?_⟩
    rw [watchLargePairs_eq_arena] at hwp
    have hmem' : pr ∈ Spec.Arena.arenaWatchLargePairs s.core.wstk (watchOff s.core.wvec l)
        (watchSize s.core.wvec l) := by
      rw [← watchLargePairs_eq_arena]
      simpa only [watchOff, watchSize, fullWatchOffCore, fullWatchSizeCore] using hmem
    have hpr := hwp.2 pr hmem'
    exact ⟨hcv.symm ▸ hpr.1, hrefs.symm ▸ hpr.2.1, fun ho hng =>
      hpr.2.2 (hoom.symm ▸ ho)
        (by simpa only [fullArenaClauseGarbCore, fullArenaHdrCore] using hng)⟩

public theorem watchLargePairs0_of_sparse {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c)
    (hp : SparseWatchLargePairs0 (toFullHdr c s) (toArrVals s)) :
    WatchLargePairs0 s.core := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  intro hdm l hl
  have hwp := hp hdm l (hcv.symm ▸ hl)
  dsimp only [toArrVals] at hwp
  rw [← watchLargePairs_eq_arena] at hwp
  refine ⟨by simpa only [watchOff, watchSize, fullWatchOffCore, fullWatchSizeCore] using hwp.1,
    fun pr hmem => ?_⟩
  have hmem' : pr ∈ Spec.Arena.arenaWatchLargePairs s.core.wstk (watchOff s.core.wvec l)
      (watchSize s.core.wvec l) := by
    rw [← watchLargePairs_eq_arena]
    simpa only [watchOff, watchSize, fullWatchOffCore, fullWatchSizeCore] using hmem
  rw [watchLargePairs_eq_arena] at hwp
  have hpr := hwp.2 pr hmem'
  exact ⟨hcv.symm ▸ hpr.1, hrefs.symm ▸ hpr.2.1, fun _ hng =>
    hpr.2.2 rfl (by simpa only [fullArenaClauseGarbCore, fullArenaHdrCore] using hng)⟩

public theorem sparseWatchLargePairs0_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hp : WatchLargePairs0 s.core) :
    SparseWatchLargePairs0 (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  intro hdm l hl
  have hwp := hp hdm l (hcv ▸ hl)
  dsimp only [toArrVals]
  rw [← watchLargePairs_eq_arena]
  refine ⟨by simpa only [watchOff, watchSize, fullWatchOffCore, fullWatchSizeCore] using hwp.1,
    fun pr hmem => ?_⟩
  have hmem' : pr ∈ Proof.Spec.watchLargePairs s.core.wstk (fullWatchOffCore s.core l)
      (fullWatchSizeCore s.core l) := by
    simpa only [watchOff, watchSize, fullWatchOffCore, fullWatchSizeCore] using hmem
  have hpr := hwp.2 pr hmem'
  exact ⟨hcv ▸ hpr.1, hrefs ▸ hpr.2.1, fun _ hng =>
    hpr.2.2 rfl (by simpa only [fullArenaClauseGarbCore, fullArenaHdrCore] using hng)⟩

public theorem sparseWatchesInv_to_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hdm : s.core.dense_mode = 0#64)
    (h : SparseWatchesInv F_cur (toFullHdr c s) s.core.arena s.core.wvec s.core.wstk) :
    Proof.Spec.ModeWatchesInv F_cur s.core := by
  obtain ⟨hcv, _, hwl, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  simp only [Proof.Spec.ModeWatchesInv, hdm, ↓reduceIte]
  exact
    { layout :=
        { bounds := by have hb := h.bounds; rwa [hcv, hwl] at hb
          pos_off := by have hp := h.pos_off; rwa [hcv] at hp
          disjoint := by have hd := h.disjoint; rwa [hcv] at hd
          no_sentinel := by have hn := h.no_sentinel; rwa [hcv] at hn }
      slices := fun l hl => sparseWatchSliceOk_to_legacy hlen (h.slices l (hcv.symm ▸ hl)) }

public theorem reduceSparseCoreInvW_of_legacy {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} (hlen : s.LengthsOk c)
    (hdm : s.core.dense_mode = 0#64) (hnd : FullArenaVarsNodup s)
    (hll : FullLastLearnedWf s) (hw : FullWitnessInv c F0 F_cur s.core) :
    ReduceSparseCoreInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hw.cur_level_le
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  refine
    { ext_sound := hcv.symm ▸ hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
      dense_zero := hdm, arena := arenaClausesInv_of_legacy hlen hw.arena
      arena_nodup := arenaVarsNodup_of_legacy hlen hnd
      watches := sparseWatchesInv_of_legacy hlen hdm hw.watches hw.bcp_ok
      last_learned := lastLearnedWf_of_legacy hlen hll
      cur_level_le := by rw [hcl, hte]; exact hw.cur_level_le
      trail_lits_lt := by rw [hte, hcv]; exact hw.trail_lits_lt
      trail_vars_nodup := by rw [hte]; exact hw.trail_vars_nodup
      vals_domain := by rw [hcv]; exact hw.vals_domain
      vals_true_iff := by rw [hcv, hte]; exact hw.vals_true_iff
      vals_false_iff := by rw [hcv, hte]; exact hw.vals_false_iff
      lvl_le := by rw [hte, hcl]; exact hw.lvl_le
      dec_earliest := by rw [hte]; exact hw.dec_earliest
      levels_inhabited := by rw [hcl, hte]; exact hw.levels_inhabited
      level0_sound := by rw [hte]; exact hw.level0_sound
      trail_pos_inv := by rw [hte]; exact hw.trail_pos_inv
      level0_rsn_none := by rw [hte]; exact hw.level0_rsn_none
      frame_trail_lt := by rw [hcl, hte]; exact hw.frame_trail_lt
      frame_trail_mono := by rw [hcl]; exact hw.frame_trail_mono
      frame_trail_before_lt := by rw [hcl]; exact hw.frame_trail_before_lt
      reason_inv := fun idx hidx hne => by
        rw [hte] at hidx; have hrs := hw.reason_inv idx hidx hne
        dsimp only [toArrVals] at hrs ⊢; rw [hcv, hrefs]; exact hrs
      reason_lit_mem := fun idx hidx hne hlg => by
        rw [hte] at hidx; exact hw.reason_lit_mem idx hidx hne hlg }

public theorem learnOtfsCoreInvW_of_legacy {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} (hlen : s.LengthsOk c)
    (hdm : s.core.dense_mode = 0#64) (hnd : FullArenaVarsNodup s)
    (hw : FullOtfsWitnessInv c F0 F_cur s.core) :
    LearnOtfsCoreInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hw.cur_level_le
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  refine
    { ext_sound := hcv.symm ▸ hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
      dense_zero := hdm, arena := arenaClausesInv_of_legacy hlen hw.arena
      arena_nodup := arenaVarsNodup_of_legacy hlen hnd
      watches := sparseWatchesInv_of_legacy hlen hdm hw.watches hw.bcp_ok
      cur_level_le := by rw [hcl, hte]; exact hw.cur_level_le
      trail_lits_lt := by rw [hte, hcv]; exact hw.trail_lits_lt
      trail_vars_nodup := by rw [hte]; exact hw.trail_vars_nodup
      vals_domain := by rw [hcv]; exact hw.vals_domain
      vals_true_iff := by rw [hcv, hte]; exact hw.vals_true_iff
      vals_false_iff := by rw [hcv, hte]; exact hw.vals_false_iff
      lvl_le := by rw [hte, hcl]; exact hw.lvl_le
      dec_earliest := by rw [hte]; exact hw.dec_earliest
      levels_inhabited := by rw [hcl, hte]; exact hw.levels_inhabited
      level0_sound := by rw [hte]; exact hw.level0_sound
      trail_pos_inv := by rw [hte]; exact hw.trail_pos_inv
      level0_rsn_none := by rw [hte]; exact hw.level0_rsn_none
      frame_trail_lt := by rw [hcl, hte]; exact hw.frame_trail_lt
      frame_trail_mono := by rw [hcl]; exact hw.frame_trail_mono
      frame_trail_before_lt := by rw [hcl]; exact hw.frame_trail_before_lt
      reason_inv_below := fun idx hidx hlv hne => by
        rw [hte] at hidx; rw [hcl] at hlv
        have hrs := hw.reason_inv_below idx hidx hlv hne
        dsimp only [toArrVals] at hrs ⊢; rw [hcv, hrefs]; exact hrs
      reason_lit_mem_below := fun idx hidx hlv hne hlg => by
        rw [hte] at hidx; rw [hcl] at hlv
        exact hw.reason_lit_mem_below idx hidx hlv hne hlg }

public theorem learnCutCoreInvW_of_legacy {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {cut : Nat} {s : FullState} (hlen : s.LengthsOk c)
    (hdm : s.core.dense_mode = 0#64) (hnd : FullArenaVarsNodup s)
    (hw : FullWitnessCutInv c F0 F_cur cut s.core) :
    LearnCutCoreInvW F0 F_cur cut (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  exact
    { toLearnOtfsCoreInvW := learnOtfsCoreInvW_of_legacy hlen hdm hnd hw.toFullOtfsWitnessInv
      cut_le := by rw [hte]; exact hw.cut_le
      reason_inv_cut := fun idx hidx hne => by
        have hrs := hw.reason_inv_cut idx hidx hne
        dsimp only [toArrVals] at hrs ⊢; rw [hcv, hrefs]; exact hrs
      reason_lit_mem_cut := fun idx hidx hne hlg => hw.reason_lit_mem_cut idx hidx hne hlg }

public theorem fullWitnessInv_of_reduceSparse {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s' : FullState} (hlen' : s'.LengthsOk c)
    (hcl' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level)
    (hfd' : FrameDecOk (toFullHdr c s') s'.core.frame_dec)
    (hw : ReduceSparseCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s')) :
    FullWitnessInv c F0 F_cur s'.core := by
  obtain ⟨hcv, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s') hal
  refine
    { ext_sound := hcv ▸ hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
      arena := arenaClausesInv_to_legacy hlen' hw.arena
      watches := sparseWatchesInv_to_legacy hlen' hw.dense_zero hw.watches
      bcp_ok := fullBcpInv_of_sparse hlen' hw.dense_zero hw.watches
      cur_level_le := by have h := hw.cur_level_le; rwa [hcl', hte] at h
      trail_lits_lt := by have h := hw.trail_lits_lt; rwa [hte, hcv] at h
      trail_vars_nodup := by have h := hw.trail_vars_nodup; rwa [hte] at h
      vals_domain := by have h := hw.vals_domain; rwa [hcv] at h
      vals_true_iff := by have h := hw.vals_true_iff; rwa [hcv, hte] at h
      vals_false_iff := by have h := hw.vals_false_iff; rwa [hcv, hte] at h
      lvl_le := by have h := hw.lvl_le; rwa [hte, hcl'] at h
      dec_earliest := by have h := hw.dec_earliest; rwa [hte] at h
      levels_inhabited := by have h := hw.levels_inhabited; rwa [hcl', hte] at h
      level0_sound := by have h := hw.level0_sound; rwa [hte] at h
      trail_pos_inv := by have h := hw.trail_pos_inv; rwa [hte] at h
      level0_rsn_none := by have h := hw.level0_rsn_none; rwa [hte] at h
      frame_trail_lt := by have h := hw.frame_trail_lt; rwa [hcl', hte] at h
      frame_trail_mono := by have h := hw.frame_trail_mono; rwa [hcl'] at h
      frame_trail_before_lt := by have h := hw.frame_trail_before_lt; rwa [hcl'] at h
      frame_dec_lt := fun L h1 hle => by
        have hf := hfd' L h1 (hcl'.symm ▸ hle); rwa [hcv] at hf
      reason_inv := fun idx hidx hne => by
        have hrs := hw.reason_inv idx (hte.symm ▸ hidx) hne
        dsimp only [toArrVals] at hrs; rw [hcv, hrefs] at hrs; exact hrs
      reason_lit_mem := fun idx hidx hne hlg =>
        hw.reason_lit_mem idx (hte.symm ▸ hidx) hne hlg }

public theorem fullOtfsWitnessInv_of_learnOtfs {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s' : FullState} (hlen' : s'.LengthsOk c)
    (hcl' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level)
    (hfd' : FrameDecOk (toFullHdr c s') s'.core.frame_dec)
    (hw : LearnOtfsCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s')) :
    FullOtfsWitnessInv c F0 F_cur s'.core := by
  obtain ⟨hcv, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s') hal
  refine
    { ext_sound := hcv ▸ hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
      arena := arenaClausesInv_to_legacy hlen' hw.arena
      watches := sparseWatchesInv_to_legacy hlen' hw.dense_zero hw.watches
      bcp_ok := fullBcpInv_of_sparse hlen' hw.dense_zero hw.watches
      cur_level_le := by have h := hw.cur_level_le; rwa [hcl', hte] at h
      trail_lits_lt := by have h := hw.trail_lits_lt; rwa [hte, hcv] at h
      trail_vars_nodup := by have h := hw.trail_vars_nodup; rwa [hte] at h
      vals_domain := by have h := hw.vals_domain; rwa [hcv] at h
      vals_true_iff := by have h := hw.vals_true_iff; rwa [hcv, hte] at h
      vals_false_iff := by have h := hw.vals_false_iff; rwa [hcv, hte] at h
      lvl_le := by have h := hw.lvl_le; rwa [hte, hcl'] at h
      dec_earliest := by have h := hw.dec_earliest; rwa [hte] at h
      levels_inhabited := by have h := hw.levels_inhabited; rwa [hcl', hte] at h
      level0_sound := by have h := hw.level0_sound; rwa [hte] at h
      trail_pos_inv := by have h := hw.trail_pos_inv; rwa [hte] at h
      level0_rsn_none := by have h := hw.level0_rsn_none; rwa [hte] at h
      frame_trail_lt := by have h := hw.frame_trail_lt; rwa [hcl', hte] at h
      frame_trail_mono := by have h := hw.frame_trail_mono; rwa [hcl'] at h
      frame_trail_before_lt := by have h := hw.frame_trail_before_lt; rwa [hcl'] at h
      frame_dec_lt := fun L h1 hle => by
        have hf := hfd' L h1 (hcl'.symm ▸ hle); rwa [hcv] at hf
      reason_inv_below := fun idx hidx hlv hne => by
        have hrs := hw.reason_inv_below idx (hte.symm ▸ hidx) (hcl'.symm ▸ hlv) hne
        dsimp only [toArrVals] at hrs; rw [hcv, hrefs] at hrs; exact hrs
      reason_lit_mem_below := fun idx hidx hlv hne hlg =>
        hw.reason_lit_mem_below idx (hte.symm ▸ hidx) (hcl'.symm ▸ hlv) hne hlg }

public theorem fullWitnessCutInv_of_learnCut {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {cut : Nat} {s' : FullState} (hlen' : s'.LengthsOk c)
    (hcl' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level)
    (hfd' : FrameDecOk (toFullHdr c s') s'.core.frame_dec)
    (hw : LearnCutCoreInvW F0 F_cur cut (toFullHdr c s') (toArrVals s')) :
    FullWitnessCutInv c F0 F_cur cut s'.core := by
  obtain ⟨hcv, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s') hal
  exact
    { toFullOtfsWitnessInv := fullOtfsWitnessInv_of_learnOtfs hlen' hcl' hfd' hw.toLearnOtfsCoreInvW
      cut_le := hte ▸ hw.cut_le
      reason_inv_cut := fun idx hidx hne => by
        have hrs := hw.reason_inv_cut idx hidx hne
        dsimp only [toArrVals] at hrs; rw [hcv, hrefs] at hrs; exact hrs
      reason_lit_mem_cut := fun idx hidx hne hlg => hw.reason_lit_mem_cut idx hidx hne hlg }

public theorem failedLitSparseCoreInvW_of_legacy {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} (hlen : s.LengthsOk c)
    (hdm : s.core.dense_mode = 0#64) (hw : FullWitnessInv c F0 F_cur s.core) :
    FailedLitSparseCoreInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hw.cur_level_le
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  refine
    { ext_sound := hcv.symm ▸ hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
      dense_zero := hdm, arena := arenaClausesInv_of_legacy hlen hw.arena
      cur_level_le := by rw [hcl, hte]; exact hw.cur_level_le
      trail_lits_lt := by rw [hte, hcv]; exact hw.trail_lits_lt
      trail_vars_nodup := by rw [hte]; exact hw.trail_vars_nodup
      vals_domain := by rw [hcv]; exact hw.vals_domain
      vals_true_iff := by rw [hcv, hte]; exact hw.vals_true_iff
      vals_false_iff := by rw [hcv, hte]; exact hw.vals_false_iff
      lvl_le := by rw [hte, hcl]; exact hw.lvl_le
      dec_earliest := by rw [hte]; exact hw.dec_earliest
      levels_inhabited := by rw [hcl, hte]; exact hw.levels_inhabited
      level0_sound := by rw [hte]; exact hw.level0_sound
      trail_pos_inv := by rw [hte]; exact hw.trail_pos_inv
      level0_rsn_none := by rw [hte]; exact hw.level0_rsn_none
      frame_trail_lt := by rw [hcl, hte]; exact hw.frame_trail_lt
      frame_trail_mono := by rw [hcl]; exact hw.frame_trail_mono
      frame_trail_before_lt := by rw [hcl]; exact hw.frame_trail_before_lt
      reason_inv_below := fun idx hidx hlv hne => by
        rw [hte] at hidx; have hrs := hw.reason_inv idx hidx hne
        dsimp only [toArrVals] at hrs ⊢; rw [hcv, hrefs]; exact hrs
      reason_lit_mem_below := fun idx hidx _ hne hlg => by
        rw [hte] at hidx; exact hw.reason_lit_mem idx hidx hne hlg
      reason_inv := fun idx hidx hne => by
        rw [hte] at hidx; have hrs := hw.reason_inv idx hidx hne
        dsimp only [toArrVals] at hrs ⊢; rw [hcv, hrefs]; exact hrs
      reason_lit_mem := fun idx hidx hne hlg => by
        rw [hte] at hidx; exact hw.reason_lit_mem idx hidx hne hlg }

public theorem fullOtfsWitnessInv_of_failedLit {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s' : FullState} (hlen' : s'.LengthsOk c)
    (hcl' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level)
    (hfd' : FrameDecOk (toFullHdr c s') s'.core.frame_dec)
    (hw_w : SparseWatchesInv F_cur (toFullHdr c s') s'.core.arena s'.core.wvec s'.core.wstk)
    (hw : FailedLitOtfsCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s')) :
    FullOtfsWitnessInv c F0 F_cur s'.core := by
  obtain ⟨hcv, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s') hal
  refine
    { ext_sound := hcv ▸ hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
      arena := arenaClausesInv_to_legacy hlen' hw.arena
      watches := sparseWatchesInv_to_legacy hlen' hw.dense_zero hw_w
      bcp_ok := fullBcpInv_of_sparse hlen' hw.dense_zero hw_w
      cur_level_le := by have h := hw.cur_level_le; rwa [hcl', hte] at h
      trail_lits_lt := by have h := hw.trail_lits_lt; rwa [hte, hcv] at h
      trail_vars_nodup := by have h := hw.trail_vars_nodup; rwa [hte] at h
      vals_domain := by have h := hw.vals_domain; rwa [hcv] at h
      vals_true_iff := by have h := hw.vals_true_iff; rwa [hcv, hte] at h
      vals_false_iff := by have h := hw.vals_false_iff; rwa [hcv, hte] at h
      lvl_le := by have h := hw.lvl_le; rwa [hte, hcl'] at h
      dec_earliest := by have h := hw.dec_earliest; rwa [hte] at h
      levels_inhabited := by have h := hw.levels_inhabited; rwa [hcl', hte] at h
      level0_sound := by have h := hw.level0_sound; rwa [hte] at h
      trail_pos_inv := by have h := hw.trail_pos_inv; rwa [hte] at h
      level0_rsn_none := by have h := hw.level0_rsn_none; rwa [hte] at h
      frame_trail_lt := by have h := hw.frame_trail_lt; rwa [hcl', hte] at h
      frame_trail_mono := by have h := hw.frame_trail_mono; rwa [hcl'] at h
      frame_trail_before_lt := by have h := hw.frame_trail_before_lt; rwa [hcl'] at h
      frame_dec_lt := fun L h1 hle => by
        have hf := hfd' L h1 (hcl'.symm ▸ hle); rwa [hcv] at hf
      reason_inv_below := fun idx hidx hlv hne => by
        have hrs := hw.reason_inv_below idx (hte.symm ▸ hidx) (hcl'.symm ▸ hlv) hne
        dsimp only [toArrVals] at hrs; rw [hcv, hrefs] at hrs; exact hrs
      reason_lit_mem_below := fun idx hidx hlv hne hlg =>
        hw.reason_lit_mem_below idx (hte.symm ▸ hidx) (hcl'.symm ▸ hlv) hne hlg }

public theorem fullWitnessInv_of_failedLitSparse {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s' : FullState} (hlen' : s'.LengthsOk c)
    (hcl' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level)
    (hfd' : FrameDecOk (toFullHdr c s') s'.core.frame_dec)
    (hw_w : SparseWatchesInv F_cur (toFullHdr c s') s'.core.arena s'.core.wvec s'.core.wstk)
    (hw : FailedLitSparseCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s')) :
    FullWitnessInv c F0 F_cur s'.core := by
  obtain ⟨hcv, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s') hal
  have ho := fullOtfsWitnessInv_of_failedLit hlen' hcl' hfd' hw_w hw.toFailedLitOtfsCoreInvW
  exact
    { ext_sound := ho.ext_sound, inconsistent_sound := ho.inconsistent_sound
      arena := ho.arena, watches := ho.watches, bcp_ok := ho.bcp_ok
      cur_level_le := ho.cur_level_le
      trail_lits_lt := ho.trail_lits_lt, trail_vars_nodup := ho.trail_vars_nodup
      vals_domain := ho.vals_domain, vals_true_iff := ho.vals_true_iff
      vals_false_iff := ho.vals_false_iff, lvl_le := ho.lvl_le, dec_earliest := ho.dec_earliest
      levels_inhabited := ho.levels_inhabited, level0_sound := ho.level0_sound
      trail_pos_inv := ho.trail_pos_inv, level0_rsn_none := ho.level0_rsn_none
      frame_trail_lt := ho.frame_trail_lt, frame_trail_mono := ho.frame_trail_mono
      frame_trail_before_lt := ho.frame_trail_before_lt, frame_dec_lt := ho.frame_dec_lt
      reason_inv := fun idx hidx hne => by
        have hrs := hw.reason_inv idx (hte.symm ▸ hidx) hne
        dsimp only [toArrVals] at hrs; rw [hcv, hrefs] at hrs; exact hrs
      reason_lit_mem := fun idx hidx hne hlg =>
        hw.reason_lit_mem idx (hte.symm ▸ hidx) hne hlg }

public theorem learnConflictOkW_of_legacy {c : FullCfg} {F_cur : List (List Nat)} {s : FullState}
    (hlen : s.LengthsOk c) (hcf : FullConflictOkW F_cur s) :
    LearnConflictOkW F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  rcases hcf with ⟨ht, h0, h1, hf0, hf1, he⟩ | ⟨ht, hr, hg, hf⟩
  · exact Or.inl ⟨ht, hcv.symm ▸ h0, hcv.symm ▸ h1, hf0, hf1, he⟩
  · exact Or.inr ⟨ht, hrefs.symm ▸ hr, hg, hf⟩

public theorem fullConflictOkW_of_learn {c : FullCfg} {F_cur : List (List Nat)} {s : FullState}
    (hlen : s.LengthsOk c) (hcf : LearnConflictOkW F_cur (toFullHdr c s) (toArrVals s)) :
    FullConflictOkW F_cur s := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  rcases hcf with ⟨ht, h0, h1, hf0, hf1, he⟩ | ⟨ht, hr, hg, hf⟩
  · exact Or.inl ⟨ht, hcv ▸ h0, hcv ▸ h1, hf0, hf1, he⟩
  · exact Or.inr ⟨ht,
      by change s.core.confl_ref.toNat ∈ fullArenaClauseRefsCore s.core; rwa [← hrefs],
      hg, hf⟩

public theorem learnConflictOkCut_of_legacy {c : FullCfg} {F_cur : List (List Nat)} {cut : Nat}
    {s : FullState} (hlen : s.LengthsOk c)
    (hcl : (toFullHdr c s).cur_level.toNat = s.core.cur_level)
    (hcf : FullConflictOkCut F_cur cut s) :
    LearnConflictOkCut F_cur cut (toFullHdr c s) (toArrVals s) := by
  refine ⟨learnConflictOkW_of_legacy hlen hcf.1, ?_⟩
  have h2 := hcf.2
  dsimp only [toFullHdr, toArrVals] at hcl ⊢
  rw [hcl]; exact h2

public theorem fullConflictOkCut_of_learn {c : FullCfg} {F_cur : List (List Nat)} {cut : Nat}
    {s : FullState} (hlen : s.LengthsOk c)
    (hcl : (toFullHdr c s).cur_level.toNat = s.core.cur_level)
    (hcf : LearnConflictOkCut F_cur cut (toFullHdr c s) (toArrVals s)) :
    FullConflictOkCut F_cur cut s := by
  refine ⟨fullConflictOkW_of_learn hlen hcf.1, ?_⟩
  have h2 := hcf.2
  dsimp only [toFullHdr, toArrVals] at hcl h2
  rwa [hcl] at h2

public theorem anaMarksCov_iff_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c) :
    AnaMarksCov (toFullHdr c s) s.core.mrk s.scratch.work_stk1 ↔ FullAnaMarksCov c s := by
  obtain ⟨hmv, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, _, _, _, _, _, hmc⟩ := hdr_cur_toNat_eqs c s hlen
  unfold AnaMarksCov FullAnaMarksCov
  rw [hmc, hcv, hmv]

public theorem mrkZero_iff_legacy {c : FullCfg} {s : FullState} :
    MrkZero (toFullHdr c s) s.core.mrk ↔ FullMrkZero c s := by
  obtain ⟨hmv, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  unfold MrkZero FullMrkZero; rw [hmv]

/-! ## 3. Lengths & High-Level Invariant Bridges (`RestoreBump`, `FailedLit`, `Analyze`) -/

public theorem restoreBumpLengthsOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : RestoreBumpLengthsOk (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hmv, hac, _, _, hsc, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, hal, _, _, _, htl, hmc⟩ := hdr_cur_toNat_eqs c s hlen
  exact
    { max_vars_lt := hmv.symm ▸ c.hmaxv, arena_cap_lt := hac.symm ▸ c.harena
      scratch_cap_lt := hsc.symm ▸ c.hscr
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      tmp_len_le := by rw [htl, hmv]; exact hlen.core_ok.tmp_len_le
      min_clr_len_le := by rw [hmc, hmv]; exact hlen.core_ok.min_clr_len_le
      values_len := hmv.symm ▸ hlen.core_ok.vals_len
      mark_len := hmv.symm ▸ hlen.core_ok.mrk_len
      flags_len := hmv.symm ▸ hlen.core_ok.flags_len
      level_len := hmv.symm ▸ hlen.core_ok.lvl_len
      reason_len := hmv.symm ▸ hlen.core_ok.rsns_len
      tmp_lits_len := hmv.symm ▸ hlen.core_ok.tmp_len_arr
      repr_len := hmv.symm ▸ hlen.core_ok.repr_len
      arena_len_arr := hac.symm ▸ hlen.core_ok.arena_len_arr
      heap_len_arr := hmv.symm ▸ hlen.scratch_ok.heap_len_arr
      pos_len := hmv.symm ▸ hlen.scratch_ok.pos_len
      q_prev_len := hmv.symm ▸ hlen.scratch_ok.q_prev_len
      q_next_len := hmv.symm ▸ hlen.scratch_ok.q_next_len
      q_stamp_len := hmv.symm ▸ hlen.scratch_ok.q_stamp_len
      wsort_len := hmv.symm ▸ hlen.scratch_ok.wsort_len
      work_stk1_len := hmv.symm ▸ hlen.scratch_ok.work_stk1_len
      score_len := hmv.symm ▸ hlen.scratch_ok.score_len
      scratch_buf_len := hsc.symm ▸ hlen.scratch_ok.scratch_buf_len }

public theorem failedLitLengthsOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : FailedLitLengthsOk (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hmv, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, _, _, hte, hpr, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  exact
    { toRestoreBumpLengthsOk := restoreBumpLengthsOk_of_legacy hlen
      trail_end_le := by rw [hte, hcv]; exact hlen.core_ok.trail_end_le
      propagated_le := by rw [hpr, hte]; exact hlen.core_ok.propagated_le
      trail_len := hmv.symm ▸ hlen.core_ok.trl_len
      trail_pos_len := hmv.symm ▸ hlen.core_ok.trail_pos_len
      frame_trail_len := hmv.symm ▸ hlen.core_ok.frame_trail_len
      frame_dec_len := hmv.symm ▸ hlen.core_ok.frame_dec_len
      phases_len := hmv.symm ▸ hlen.scratch_ok.phases_len
      phases_target_len := hmv.symm ▸ hlen.scratch_ok.phases_target_len
      phases_best_len := hmv.symm ▸ hlen.scratch_ok.phases_best_len }

public theorem analyzeLengthsOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hext_le : s.scratch.extend_len ≤ c.extend_cap) :
    AnalyzeLengthsOk (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hmv, hac, hwc, hdc, hsc, hrc, hec, hcmv, hbva⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, hal, hwl, hte, hpr, htl, hmc⟩ := hdr_cur_toNat_eqs c s hlen
  have hdel2 : c.delayed_cap < 2 * dimacsBound := by have := c.hdel; omega
  exact
    { max_vars_lt := hmv.symm ▸ c.hmaxv, arena_cap_lt := hac.symm ▸ c.harena
      wcap_lt := hwc.symm ▸ c.hwcap, delayed_cap_lt := hdc.symm ▸ hdel2
      scratch_cap_lt := hsc.symm ▸ c.hscr, red_cap_lt := hrc.symm ▸ c.hred
      extend_cap_lt := hec.symm ▸ c.hext
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
      trail_end_le := by rw [hte, hcv]; exact hlen.core_ok.trail_end_le
      propagated_le := by rw [hpr, hte]; exact hlen.core_ok.propagated_le
      tmp_len_le := by rw [htl, hmv]; exact hlen.core_ok.tmp_len_le
      min_clr_len_le := by rw [hmc, hmv]; exact hlen.core_ok.min_clr_len_le
      extend_len_le := by rw [hdr_extend_len_toNat hext_le, hec]; exact hext_le
      mv_le_max := by rw [hcmv, hmv]; have := c.hbva; omega
      bva_cap_eq := by rw [hbva, hmv, hcmv]; have := c.hbva; omega
      values_len := hmv.symm ▸ hlen.core_ok.vals_len
      lit_mark_len := hmv.symm ▸ hlen.core_ok.lit_mark_len
      mark_len := hmv.symm ▸ hlen.core_ok.mrk_len
      flags_len := hmv.symm ▸ hlen.core_ok.flags_len
      level_len := hmv.symm ▸ hlen.core_ok.lvl_len
      reason_len := hmv.symm ▸ hlen.core_ok.rsns_len
      trail_len := hmv.symm ▸ hlen.core_ok.trl_len
      trail_pos_len := hmv.symm ▸ hlen.core_ok.trail_pos_len
      tmp_lits_len := hmv.symm ▸ hlen.core_ok.tmp_len_arr
      min_clr_len_arr := hmv.symm ▸ hlen.core_ok.min_clr_len_arr
      frame_trail_len := hmv.symm ▸ hlen.core_ok.frame_trail_len
      frame_dec_len := hmv.symm ▸ hlen.core_ok.frame_dec_len
      watch_vec_len := hmv.symm ▸ hlen.core_ok.wvec_len
      repr_len := hmv.symm ▸ hlen.core_ok.repr_len
      arena_len_arr := hac.symm ▸ hlen.core_ok.arena_len_arr
      watch_stk_len := hwc.symm ▸ hlen.core_ok.wstk_len_arr
      phases_len := hmv.symm ▸ hlen.scratch_ok.phases_len
      phases_target_len := hmv.symm ▸ hlen.scratch_ok.phases_target_len
      phases_best_len := hmv.symm ▸ hlen.scratch_ok.phases_best_len
      walk_best_len := hmv.symm ▸ hlen.scratch_ok.walk_best_len
      heap_len_arr := hmv.symm ▸ hlen.scratch_ok.heap_len_arr
      pos_len := hmv.symm ▸ hlen.scratch_ok.pos_len
      shrink_stk_len := hmv.symm ▸ hlen.scratch_ok.shrink_stk_len
      q_prev_len := hmv.symm ▸ hlen.scratch_ok.q_prev_len
      q_next_len := hmv.symm ▸ hlen.scratch_ok.q_next_len
      q_stamp_len := hmv.symm ▸ hlen.scratch_ok.q_stamp_len
      wsort_len := hmv.symm ▸ hlen.scratch_ok.wsort_len
      work_stk1_len := hmv.symm ▸ hlen.scratch_ok.work_stk1_len
      work_stk2_len := hmv.symm ▸ hlen.scratch_ok.work_stk2_len
      score_len := hmv.symm ▸ hlen.scratch_ok.score_len
      last_learned_len := hlen.scratch_ok.last_learned_len
      delayed_len_arr := hdc.symm ▸ hlen.scratch_ok.delayed_len_arr
      red_refs_len := hrc.symm ▸ hlen.scratch_ok.red_refs_len
      extend_stk_len := hec.symm ▸ hlen.scratch_ok.extend_stk_len
      scratch_buf_len := hsc.symm ▸ hlen.scratch_ok.scratch_buf_len }

public theorem analyzeSparseInvW_of_legacy {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ext : List (BitVec 64)} {s : FullState}
    (hcfg : FullM6HdrCfgOk c) (hext : M6HdrExtOk ext) (hsp : FullSparseInvW c F0 F_cur s) :
    AnalyzeSparseInvW F0 F_cur c.hdr (toFullHdr c s) ext (toArrVals s) := by
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hdm⟩ := hsp
  obtain ⟨hmv, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hw0.cur_level_le
  exact
    { m6 := m6Geom_of_legacy hcfg hext
      lengths := analyzeLengthsOk_of_legacy hlen hext_ok.2
      core := reduceSparseCoreInvW_of_legacy hlen hdm hnd hext_ok.1 hw0
      frame_dec_ok := fun L h1 hL => by rw [hcv]; exact hw0.frame_dec_lt L h1 (hcl ▸ hL)
      mrk_zero := fun v hv => hlm.1 v (hmv ▸ hv)
      lit_mark_zero := fun l hl => hlm.2 l (hmv ▸ hl) }

public theorem analyzeOtfsInvW_of_legacy {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ext : List (BitVec 64)} {s : FullState}
    (hcfg : FullM6HdrCfgOk c) (hext : M6HdrExtOk ext) (ho : FullOtfsInvW c F0 F_cur s) :
    AnalyzeOtfsInvW F0 F_cur c.hdr (toFullHdr c s) ext (toArrVals s) := by
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hdm⟩ := ho
  obtain ⟨hmv, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hw0.cur_level_le
  exact
    { m6 := m6Geom_of_legacy hcfg hext
      lengths := analyzeLengthsOk_of_legacy hlen hext_ok.2
      core := learnOtfsCoreInvW_of_legacy hlen hdm hnd hw0
      last_learned := lastLearnedWf_of_legacy hlen hext_ok.1
      frame_dec_ok := fun L h1 hL => by rw [hcv]; exact hw0.frame_dec_lt L h1 (hcl ▸ hL)
      mrk_zero := fun v hv => hlm.1 v (hmv ▸ hv)
      lit_mark_zero := fun l hl => hlm.2 l (hmv ▸ hl) }

public theorem analyzeCutInvW_of_legacy {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {cut : Nat} {ext : List (BitVec 64)} {s : FullState}
    (hcfg : FullM6HdrCfgOk c) (hext : M6HdrExtOk ext) (hc : FullCutInvW c F0 F_cur cut s) :
    AnalyzeCutInvW F0 F_cur cut c.hdr (toFullHdr c s) ext (toArrVals s) := by
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hdm⟩ := hc
  obtain ⟨hmv, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hw0.cur_level_le
  exact
    { m6 := m6Geom_of_legacy hcfg hext
      lengths := analyzeLengthsOk_of_legacy hlen hext_ok.2
      core := learnCutCoreInvW_of_legacy hlen hdm hnd hw0
      last_learned := lastLearnedWf_of_legacy hlen hext_ok.1
      frame_dec_ok := fun L h1 hL => by rw [hcv]; exact hw0.frame_dec_lt L h1 (hcl ▸ hL)
      mrk_zero := fun v hv => hlm.1 v (hmv ▸ hv)
      lit_mark_zero := fun l hl => hlm.2 l (hmv ▸ hl) }

public theorem failedLitPre_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {ext : List (BitVec 64)} {s : FullState}
    (hcfg : FullM6HdrCfgOk c) (hext : M6HdrExtOk ext) (hc : FullCutInvW c F0 F_cur cut s)
    (hpos : 0 < s.core.cur_level) (hcf : FullConflictOkCut F_cur cut s) :
    FailedLitPre F0 F_cur cut c.hdr (toFullHdr c s) ext (toArrVals s) := by
  have hi := analyzeCutInvW_of_legacy hcfg hext hc
  have hcl := hdr_cur_level_toNat hc.1 hc.2.1.cur_level_le
  exact ⟨hi.m6, hi.lengths.toFailedLit, Spec.Analyze.LearnCutCoreInvW.toFailedLit hi.core,
    hi.frame_dec_ok, hi.mrk_zero, hcl.symm ▸ hpos, learnConflictOkCut_of_legacy hc.1 hcl hcf⟩

/-! ## 4. Unified `patchState` & `ArrVals` Congruence Helpers -/

@[expose] public def patchState (tags : List ArrayFieldTag) (s : FullState) (vs : ArrVals) :
    FullState :=
  let v := patchArrVals tags (toArrVals s) vs
  { core :=
      { s.core with
        vals := v.values, lit_mark := v.lit_mark, mrk := v.mark, flags := v.flags
        lvl := v.level, rsns := v.reason, trl := v.trail, trail_pos := v.trail_pos
        tmp := v.tmp_lits, min_clr := v.min_clr, frame_trail := v.frame_trail
        frame_dec := v.frame_dec, wvec := v.watch_vec, repr := v.repr
        min_stk := v.min_stk, arena := v.arena, wstk := v.watch_stk }
    scratch :=
      { s.scratch with
        walk_vals := v.walk_vals, phases := v.phases, phases_target := v.phases_target
        phases_best := v.phases_best, walk_best := v.walk_best, heap := v.heap
        pos := v.pos, shrink_stk := v.shrink_stk, q_prev := v.q_prev
        q_next := v.q_next, q_stamp := v.q_stamp, wsort := v.wsort
        work_stk1 := v.work_stk1, work_stk2 := v.work_stk2
        tarjan_mark := v.tarjan_mark, tarjan_reach := v.tarjan_reach
        score := v.score, sim_sig := v.sim_sig, glue_used := v.glue_used
        last_learned := v.last_learned, delayed := v.delayed, red_refs := v.red_refs
        extend_stk := v.extend_stk, scratch_buf := v.scratch_buf } }

public theorem toArrVals_patchState_in (tags : List ArrayFieldTag) (s : FullState) (vs : ArrVals) :
    ∀ a ∈ tags, (toArrVals (patchState tags s vs)) a = vs a := by
  intro a ha; cases a <;> (simp only [toArrVals, patchState, patchArrVals, ha, ↓reduceIte]; rfl)

public theorem toArrVals_patchState_out (tags : List ArrayFieldTag) (s : FullState) (vs : ArrVals) :
    ∀ a ∉ tags, (toArrVals (patchState tags s vs)) a = (toArrVals s) a := by
  intro a ha; cases a <;> (simp only [toArrVals, patchState, patchArrVals, ha, ↓reduceIte]; rfl)

@[expose] public def zeroNatScalars (s : FullState) : FullState :=
  { core := { s.core with cur_level := 0 }
    scratch := { s.scratch with extend_len := 0 } }

public theorem failedLitOtfsCoreInvW_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (har : vs₂.arena = vs₁.arena) (hc : FailedLitOtfsCoreInvW F0 F_cur h vs₁) :
    FailedLitOtfsCoreInvW F0 F_cur h vs₂ :=
  ⟨hc.ext_sound, hc.inconsistent_sound, hc.dense_zero, har.symm ▸ hc.arena,
   hc.cur_level_le, htr.symm ▸ hc.trail_lits_lt, htr.symm ▸ hc.trail_vars_nodup,
   hva.symm ▸ hc.vals_domain, hva.symm ▸ htr.symm ▸ hc.vals_true_iff,
   hva.symm ▸ htr.symm ▸ hc.vals_false_iff, hlv.symm ▸ htr.symm ▸ hc.lvl_le,
   hlv.symm ▸ hrs.symm ▸ htr.symm ▸ hc.dec_earliest, hlv.symm ▸ htr.symm ▸ hc.levels_inhabited,
   hlv.symm ▸ htr.symm ▸ hc.level0_sound, htp.symm ▸ htr.symm ▸ hc.trail_pos_inv,
   hlv.symm ▸ hrs.symm ▸ htr.symm ▸ hc.level0_rsn_none, hft.symm ▸ hc.frame_trail_lt,
   hft.symm ▸ hc.frame_trail_mono, hft.symm ▸ hlv.symm ▸ htr.symm ▸ hc.frame_trail_before_lt,
   htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hc.reason_inv_below,
   htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hc.reason_lit_mem_below⟩

public theorem failedLitSparseCoreInvW_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (har : vs₂.arena = vs₁.arena) (hc : FailedLitSparseCoreInvW F0 F_cur h vs₁) :
    FailedLitSparseCoreInvW F0 F_cur h vs₂ :=
  ⟨failedLitOtfsCoreInvW_congr_vals hva hlv hrs htr htp hft har hc.toFailedLitOtfsCoreInvW,
   htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hc.reason_inv,
   htr.symm ▸ hrs.symm ▸ har.symm ▸ hc.reason_lit_mem⟩

public theorem learnOtfsCoreInvW_congr_vals_s {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (hwv : vs₂.watch_vec = vs₁.watch_vec) (har : vs₂.arena = vs₁.arena)
    (hws : vs₂.watch_stk = vs₁.watch_stk) (hc : LearnOtfsCoreInvW F0 F_cur h vs₁) :
    LearnOtfsCoreInvW F0 F_cur h vs₂ :=
  ⟨hc.ext_sound, hc.inconsistent_sound, hc.dense_zero, har.symm ▸ hc.arena,
   har.symm ▸ hc.arena_nodup, har.symm ▸ hwv.symm ▸ hws.symm ▸ hc.watches,
   hc.cur_level_le, htr.symm ▸ hc.trail_lits_lt, htr.symm ▸ hc.trail_vars_nodup,
   hva.symm ▸ hc.vals_domain, hva.symm ▸ htr.symm ▸ hc.vals_true_iff,
   hva.symm ▸ htr.symm ▸ hc.vals_false_iff, hlv.symm ▸ htr.symm ▸ hc.lvl_le,
   hlv.symm ▸ hrs.symm ▸ htr.symm ▸ hc.dec_earliest, hlv.symm ▸ htr.symm ▸ hc.levels_inhabited,
   hlv.symm ▸ htr.symm ▸ hc.level0_sound, htp.symm ▸ htr.symm ▸ hc.trail_pos_inv,
   hlv.symm ▸ hrs.symm ▸ htr.symm ▸ hc.level0_rsn_none, hft.symm ▸ hc.frame_trail_lt,
   hft.symm ▸ hc.frame_trail_mono, hft.symm ▸ hlv.symm ▸ htr.symm ▸ hc.frame_trail_before_lt,
   htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hc.reason_inv_below,
   htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hc.reason_lit_mem_below⟩

public theorem learnCutCoreInvW_congr_vals_s {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (hwv : vs₂.watch_vec = vs₁.watch_vec) (har : vs₂.arena = vs₁.arena)
    (hws : vs₂.watch_stk = vs₁.watch_stk) (hc : LearnCutCoreInvW F0 F_cur cut h vs₁) :
    LearnCutCoreInvW F0 F_cur cut h vs₂ :=
  ⟨learnOtfsCoreInvW_congr_vals_s hva hlv hrs htr htp hft hwv har hws hc.toLearnOtfsCoreInvW,
   hc.cut_le, htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hc.reason_inv_cut,
   htr.symm ▸ hrs.symm ▸ har.symm ▸ hc.reason_lit_mem_cut⟩

public theorem reduceSparseCoreInvW_congr_vals_s {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (hwv : vs₂.watch_vec = vs₁.watch_vec) (har : vs₂.arena = vs₁.arena)
    (hws : vs₂.watch_stk = vs₁.watch_stk) (hll : vs₂.last_learned = vs₁.last_learned)
    (hc : ReduceSparseCoreInvW F0 F_cur h vs₁) : ReduceSparseCoreInvW F0 F_cur h vs₂ :=
  let ho := learnOtfsCoreInvW_congr_vals_s hva hlv hrs htr htp hft hwv har hws
    (ReduceSparseCoreInvW.toLearnSparse hc).toLearnOtfsCoreInvW
  ⟨ho.ext_sound, ho.inconsistent_sound, ho.dense_zero, ho.arena, ho.arena_nodup, ho.watches,
   har.symm ▸ hll.symm ▸ hc.last_learned, ho.cur_level_le, ho.trail_lits_lt, ho.trail_vars_nodup,
   ho.vals_domain, ho.vals_true_iff, ho.vals_false_iff, ho.lvl_le, ho.dec_earliest,
   ho.levels_inhabited, ho.level0_sound, ho.trail_pos_inv, ho.level0_rsn_none, ho.frame_trail_lt,
   ho.frame_trail_mono, ho.frame_trail_before_lt,
   htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hc.reason_inv,
   htr.symm ▸ hrs.symm ▸ har.symm ▸ hc.reason_lit_mem⟩

end LeanQbe.T.Examples.Kissat.Proof.Analyze.Shim
