/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Compiled Header Walk (`SingleFile/UnivV2IndObsHeader`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`) compiled header
observation & walk for `P4-IndObs-1`:

1. **CPS Conjunction & Cell-Frame Stepping**:
   - `v2Obs_call1_conj`, `v2Obs_call0_conj`: direct `v2ObsEnvConj` combinators for `v2Call1` and
     `v2Call0`.
   - `v2Obs_cell_eq_of_sep`, `v2Obs_cell_upd_frame`, `v2Obs_rd64_step`, `v2Obs_wr64_step`,
     `v2Obs_wr32_step`: deterministic read/write stepping preserving arbitrary caller frames.
   - `v2Obs_retErr_nonzero`: closes any nonzero `v2AdRetErr` exit branch automatically.
2. **Compiled `lk_v2_ind_check_dup_lparams` & `lk_ngen_init_kernel_fresh` Refinements**:
   - `sfV2IndPreEnv_has_check_dup_lparams`: lifts `MR 159`'s exact `lkV2IndCheckDupLparamsSpec`
     (`0#32 ↔ lps.Nodup`) directly into `sfV2IndPreEnv ro sfBotCodeSpec Γbase`.
   - `v2Obs_check_dup_lparams_refine`: extracts `m11 = m10 ∧ (r.1 = 0#32 → lps.Nodup)` for ANY
     caller postcondition `Q0` via `v2ObsEnvConj`.
   - `v2Obs_upNameAt_of_twoZone` & `v2Obs_envTableAligned_of_subHeap`: preserve `UpNameAt` and
     `V2IndObsEnvTableAligned` across two-zone heap extensions `H0 ⊆_heap H'`.
   - `v2Obs_ngen_init_refine`: extracts `r.1 ≠ 0#32 → V2IndObsSt0 env lkenv rt pool st lps lkIt m43`
     for ANY caller postcondition `Q0` via `v2ObsEnvConj` + `v2NgenInitSpec`.
3. **Full 19-Step Compiled Header Walk (`v2Obs_header_walk`) & Pipeline Plug-In**:
   - Walks ALL 19 header/init steps of `v2AdAddInductiveSpec` starting from `V2IndObsEntryInv`
     (closing all 13 early-exit error paths automatically), delivering `lps.Nodup` and
     `V2IndObsSt0 env lkenv rt pool st lps lkIt m43` at entry to `v2AdPipeline`.
   - `v2Obs_ad_add_inductive_of_stages_canon`: plugs `v2Obs_header_walk` directly into
     `UnivV2SimpleIndExtractTop.v2AdPipeline_extract` + `sfV2IndCanonΓ_has_ad_add_inductive_canon`
     (ZERO `v2IndHeaderObs` hypothesis!).
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.X86" || s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV2IndObsHeader: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsData Core.ProofsTwoZone Core.ProofsCoreAlgName Core.ProofsCoreAlgLevel
open Env.Spec Env.ProofsUpstreamBase Env.ProofsEnv Env.AddDeclProofs Env.InductiveCicBridge
open Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp
open FullWpCanon FullWpL1Env2 FullWpL2Api FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivAddDeclIndWpBase
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivTcCicEnvWpBase (liveNameIn_to_upNameAt liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf)
open UnivMpzBoundLeBase (LkHeapStrictSub lkHeapReachPart lkHeapStrictSub_le heapReach_mono_le_sub)
open UnivMpzBoundLeCache (lkLiveHeapInv_of_sub)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivTcBudgetStepSoundBase UnivTcBudgetStepSoundTop
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop
open UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState
open UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeStOps
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeChecks1
open UnivV2SimpleIndSafeAddIndBase UnivV2SimpleIndSafeTop
open UnivV2IndObsBase

/-! ## 1. CPS Conjunction & Deterministic Cell-Frame Step Lemmas -/

public section

/-- Lift any `Γc.Has f S` into `v2Call1 Γc f as b xs k m`. -/
theorem v2Obs_call1_of_has {Γc : Env} {f : Sym} {as : List Ty} {b : Ty} {S : Spec as [b]}
    (h : Γc.Has f S) {xs : Tup Val as} {m : Mem 64} {k : Val b → Mem 64 → Prop}
    (hs : S xs m (fun r => k r.1) (fun _ _ _ _ => False)) :
    v2Call1 Γc f as b xs k m :=
  ⟨fun r => k r.1, h xs m (fun r => k r.1) (fun _ _ _ _ => False) hs, fun _ _ hq => hq⟩

/-- Lift any `Γc.Has f S` into `v2Call0 Γc f as xs k m`. -/
theorem v2Obs_call0_of_has {Γc : Env} {f : Sym} {as : List Ty} {S : Spec as []}
    (h : Γc.Has f S) {xs : Tup Val as} {m : Mem 64} {k : Mem 64 → Prop}
    (hs : S xs m (fun _ => k) (fun _ _ _ _ => False)) :
    v2Call0 Γc f as xs k m :=
  ⟨fun _ => k, h xs m (fun _ => k) (fun _ _ _ _ => False) hs, fun _ _ hq => hq⟩

/-- Strengthen the postcondition of any `v2Call1 Γc` run using a raw `Γc` refinement. -/
theorem v2Obs_call1_strengthen {Γc : Env} {f : Sym} {as : List Ty} {b : Ty}
    {xs : Tup Val as} {m : Mem 64} {k : Val b → Mem 64 → Prop} {P : Val b → Mem 64 → Prop}
    (h : v2Call1 Γc f as b xs k m)
    (href : ∀ Q0 : Post [b],
      Γc f as [b] xs m Q0 (fun _ _ _ _ => False) →
      Γc f as [b] xs m (fun r m' => Q0 r m' ∧ P r.1 m') (fun _ _ _ _ => False)) :
    v2Call1 Γc f as b xs (fun r m' => k r m' ∧ P r m') m := by
  obtain ⟨Q0, hQ0, hk⟩ := h
  exact ⟨fun r m' => Q0 r m' ∧ P r.1 m', href Q0 hQ0, fun r m' ⟨hq, hp⟩ => ⟨hk r m' hq, hp⟩⟩

/-- Combine two `v2Call1 Γc` runs via `v2ObsEnvConj Γc`. -/
theorem v2Obs_call1_conj {Γc : Env} (hConj : v2ObsEnvConj Γc)
    {f : Sym} {as : List Ty} {b : Ty} {xs : Tup Val as} {m : Mem 64}
    {k1 k2 : Val b → Mem 64 → Prop}
    (h1 : v2Call1 Γc f as b xs k1 m) (h2 : v2Call1 Γc f as b xs k2 m) :
    v2Call1 Γc f as b xs (fun r m' => k1 r m' ∧ k2 r m') m := by
  obtain ⟨Q1, hQ1, hk1⟩ := h1
  obtain ⟨Q2, hQ2, hk2⟩ := h2
  exact ⟨fun r m' => Q1 r m' ∧ Q2 r m', hConj hQ1 hQ2,
    fun r m' ⟨hq1, hq2⟩ => ⟨hk1 r m' hq1, hk2 r m' hq2⟩⟩

/-- Combine two `v2Call0 Γc` runs via `v2ObsEnvConj Γc`. -/
theorem v2Obs_call0_conj {Γc : Env} (hConj : v2ObsEnvConj Γc)
    {f : Sym} {as : List Ty} {xs : Tup Val as} {m : Mem 64}
    {k1 k2 : Mem 64 → Prop}
    (h1 : v2Call0 Γc f as xs k1 m) (h2 : v2Call0 Γc f as xs k2 m) :
    v2Call0 Γc f as xs (fun m' => k1 m' ∧ k2 m') m := by
  obtain ⟨Q1, hQ1, hk1⟩ := h1
  obtain ⟨Q2, hQ2, hk2⟩ := h2
  exact ⟨fun r m' => Q1 r m' ∧ Q2 r m', hConj hQ1 hQ2,
    fun r m' ⟨hq1, hq2⟩ => ⟨hk1 r m' hq1, hk2 r m' hq2⟩⟩

/-- Branch-preserving monotonicity for `if c then t else e` CPS continuations. -/
theorem v2Obs_if_mono {c : Prop} [Decidable c] {t1 t2 e1 e2 : Prop}
    (h : if c then t1 else e1) (ht : c → t1 → t2) (he : ¬ c → e1 → e2) :
    if c then t2 else e2 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h ⊢; exact ht hc h
  · rw [ite_eq_right hc] at h ⊢; exact he hc h

private theorem bytes_complement_eq {p : BitVec 64} {bs1 bs2 : List UInt8}
    {m1 m2 m : Mem 64} (hlen : bs1.length = bs2.length)
    (hu1 : (bs1.At p).union m1 = m) (hd1 : (bs1.At p).inter m1 = ∅)
    (hu2 : (bs2.At p).union m2 = m) (hd2 : (bs2.At p).inter m2 = ∅) : m1 = m2 := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  by_cases hk : k ∈ bs1.At p
  · have hk2 : k ∈ bs2.At p := by rw [mem_At_iff] at hk ⊢; rw [← hlen]; exact hk
    have hn1 : k ∉ m1 := fun hm => by
      have hb : k ∈ (bs1.At p).inter m1 := by rw [inter_eq, mem_inter_iff]; exact ⟨hk, hm⟩
      rw [hd1] at hb; exact absurd hb (by simp)
    have hn2 : k ∉ m2 := fun hm => by
      have hb : k ∈ (bs2.At p).inter m2 := by rw [inter_eq, mem_inter_iff]; exact ⟨hk2, hm⟩
      rw [hd2] at hb; exact absurd hb (by simp)
    rw [Std.ExtHashMap.getElem?_eq_none hn1, Std.ExtHashMap.getElem?_eq_none hn2]
  · have hk2 : k ∉ bs2.At p := fun h => hk (by rw [mem_At_iff] at h ⊢; rw [hlen]; exact h)
    have heq := congrArg (fun mp : Mem 64 => mp[k]?) (hu1.trans hu2.symm)
    simp only [union_eq, getElem?_union, Std.ExtHashMap.getElem?_eq_none hk,
      Std.ExtHashMap.getElem?_eq_none hk2, Option.or_none] at heq
    exact heq

private theorem bytes_at_eq_of_sep {p : BitVec 64} {bs1 bs2 : List UInt8}
    {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (hlen : bs1.length = bs2.length) (hfit : bs1.length < 2 ^ 64)
    (h1 : (bytes p bs1 ⋆ F1) m) (h2 : (bytes p bs2 ⋆ F2) m) : bs1 = bs2 := by
  obtain ⟨_, mF1, hu1, hd1, rfl, _⟩ := sep_iff.mp h1
  obtain ⟨_, mF2, hu2, hd2, rfl, _⟩ := sep_iff.mp h2
  apply List.ext_getElem hlen; intro k hk1 hk2
  have hklt : k < 2 ^ 64 := Nat.lt_trans hk1 hfit
  have heq := congrArg (fun mp : Mem 64 => mp[p + BitVec.ofNat 64 k]?) (hu1.trans hu2.symm)
  have hsub : (p + BitVec.ofNat 64 k - p).toNat = k := by
    have hbv : p + BitVec.ofNat 64 k - p = BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt]
  have hb1 : (bs1.At p)[p + BitVec.ofNat 64 k]? = some (bs1[k]'hk1) := by
    rw [get?_At bs1 p (p + BitVec.ofNat 64 k) (by omega), hsub, List.getElem?_eq_getElem hk1]
  have hb2 : (bs2.At p)[p + BitVec.ofNat 64 k]? = some (bs2[k]'hk2) := by
    rw [get?_At bs2 p (p + BitVec.ofNat 64 k) (by omega), hsub, List.getElem?_eq_getElem hk2]
  have hin1 : p + BitVec.ofNat 64 k ∈ bs1.At p :=
    Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hb1]; rfl)
  have hin2 : p + BitVec.ofNat 64 k ∈ bs2.At p :=
    Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hb2]; rfl)
  have hn1 : p + BitVec.ofNat 64 k ∉ mF1 := fun hm => by
    have hb : p + BitVec.ofNat 64 k ∈ (bs1.At p).inter mF1 := by
      rw [inter_eq, mem_inter_iff]; exact ⟨hin1, hm⟩
    rw [hd1] at hb; exact absurd hb (by simp)
  have hn2 : p + BitVec.ofNat 64 k ∉ mF2 := fun hm => by
    have hb : p + BitVec.ofNat 64 k ∈ (bs2.At p).inter mF2 := by
      rw [inter_eq, mem_inter_iff]; exact ⟨hin2, hm⟩
    rw [hd2] at hb; exact absurd hb (by simp)
  simp only [union_eq, getElem?_union, hb1, hb2, Std.ExtHashMap.getElem?_eq_none hn1,
    Std.ExtHashMap.getElem?_eq_none hn2, Option.none_or] at heq
  exact Option.some.inj heq

/-- Two `cell` assertions at the same address in the same `Mem 64` hold equal values. -/
theorem v2Obs_cell_eq_of_sep {t : Ty} {a : BitVec 64} {v1 v2 : Val t}
    {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell (t := t) a v1 ⋆ F1) m) (h2 : (cell (t := t) a v2 ⋆ F2) m)
    (hfit : t.bytes < 2 ^ 64)
    (hinj : ∀ x y : Val t, scalarToBytes t x = scalarToBytes t y → x = y) : v1 = v2 := by
  have hlen : (scalarToBytes t v1).length = (scalarToBytes t v2).length := by
    rw [scalarToBytes_length, scalarToBytes_length]
  have hlt : (scalarToBytes t v1).length < 2 ^ 64 := by rw [scalarToBytes_length]; exact hfit
  exact hinj v1 v2 (bytes_at_eq_of_sep hlen hlt h1 h2)

/-- Deterministic `v2Rd64` step: reading `a` when `(cell64 a v0 ⋆ F0) m` yields `v = v0`. -/
theorem v2Obs_rd64_step {a v0 : BitVec 64} {F0 : Mem 64 → Prop}
    {k1 k2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a v0 ⋆ F0) m) (h : v2Rd64 a k1 m)
    (himp : k1 v0 m → k2 v0 m) : v2Rd64 a k2 m := by
  obtain ⟨v, F, hmF, hk⟩ := h
  have hv : v = v0 := v2Obs_cell_eq_of_sep (t := i64) hmF hm (by decide) fun x y hxy => by
    have h1 := congrArg (scalarFromBytes i64) hxy
    rwa [scalarFromBytes_toBytes i64 rfl, scalarFromBytes_toBytes i64 rfl] at h1
  subst hv
  exact ⟨v, F, hmF, himp hk⟩

/-- Deterministic `v2Wr64` step: writing `v` to `a` updates `cell64 a old0` to `cell64 a v`
inside `F0` while preserving `k1` at the exact resulting memory `m'`. -/
theorem v2Obs_wr64_step {a old0 v : BitVec 64} {F0 : Mem 64 → Prop}
    {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a old0 ⋆ F0) m) (h : v2Wr64 a v k1 m)
    (himp : ∀ m', (cell64 a v ⋆ F0) m' → k1 m' → k2 m') : v2Wr64 a v k2 m := by
  obtain ⟨old, F, hmF, hk⟩ := h
  obtain ⟨_, mF0, hu0, hd0, rfl, hF0⟩ := sep_iff.mp hm
  obtain ⟨_, mF, huF, hdF, rfl, hF⟩ := sep_iff.mp hmF
  have hlen1 : (scalarToBytes i64 old0).length = (scalarToBytes i64 old).length := by
    rw [scalarToBytes_length, scalarToBytes_length]
  have hEq : mF0 = mF := bytes_complement_eq hlen1 hu0 hd0 huF hdF
  have hlen2 : (scalarToBytes i64 v).length = (scalarToBytes i64 old0).length := by
    rw [scalarToBytes_length, scalarToBytes_length]
  have hd_v : ((scalarToBytes i64 v).At a).inter mF0 = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    simp only [inter_eq, Std.ExtHashMap.getElem?_eq_none (by simp : k ∉ (∅ : Mem 64))]
    by_cases hk' : k ∈ (scalarToBytes i64 v).At a
    · have hk0 : k ∈ (scalarToBytes i64 old0).At a := by
        rw [mem_At_iff] at hk' ⊢; rw [← hlen2]; exact hk'
      have hn : k ∉ mF0 := fun hm' => by
        have hb : k ∈ ((scalarToBytes i64 old0).At a).inter mF0 := by
          rw [inter_eq, mem_inter_iff]; exact ⟨hk0, hm'⟩
        change ((scalarToBytes i64 old0).At a).inter mF0 = ∅ at hd0
        rw [hd0] at hb; exact absurd hb (by simp)
      exact Std.ExtHashMap.getElem?_eq_none (fun h => hn (mem_inter_iff.mp h).2)
    · exact Std.ExtHashMap.getElem?_eq_none (fun h => hk' (mem_inter_iff.mp h).1)
  refine ⟨old0, Eq mF0, sep_iff.mpr ⟨_, mF0, hu0, hd0, rfl, rfl⟩, fun m' hm' => ?_⟩
  obtain ⟨_, mF', hu', hd', rfl, hmF'⟩ := sep_iff.mp hm'
  subst hmF'
  have hmF'_in_F : (cell64 a v ⋆ F) m' :=
    sep_iff.mpr ⟨_, mF0, hu', hd_v, rfl, hEq ▸ hF⟩
  have hmF'_in_F0 : (cell64 a v ⋆ F0) m' :=
    sep_iff.mpr ⟨_, mF0, hu', hd_v, rfl, hF0⟩
  exact himp m' hmF'_in_F0 (hk m' hmF'_in_F)

/-- Deterministic `v2Wr32` step: writing `v` to `a` updates `cell (t := i32) a old0` to
`cell (t := i32) a v` inside `F0` while preserving `k1` at the exact resulting memory `m'`. -/
theorem v2Obs_wr32_step {a : BitVec 64} {old0 v : BitVec 32} {F0 : Mem 64 → Prop}
    {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i32) a old0 ⋆ F0) m) (h : v2Wr32 a v k1 m)
    (himp : ∀ m', (cell (t := i32) a v ⋆ F0) m' → k1 m' → k2 m') : v2Wr32 a v k2 m := by
  obtain ⟨old, F, hmF, hk⟩ := h
  obtain ⟨_, mF0, hu0, hd0, rfl, hF0⟩ := sep_iff.mp hm
  obtain ⟨_, mF, huF, hdF, rfl, hF⟩ := sep_iff.mp hmF
  have hlen1 : (scalarToBytes i32 old0).length = (scalarToBytes i32 old).length := by
    rw [scalarToBytes_length, scalarToBytes_length]
  have hEq : mF0 = mF := bytes_complement_eq hlen1 hu0 hd0 huF hdF
  have hlen2 : (scalarToBytes i32 v).length = (scalarToBytes i32 old0).length := by
    rw [scalarToBytes_length, scalarToBytes_length]
  have hd_v : ((scalarToBytes i32 v).At a).inter mF0 = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    simp only [inter_eq, Std.ExtHashMap.getElem?_eq_none (by simp : k ∉ (∅ : Mem 64))]
    by_cases hk' : k ∈ (scalarToBytes i32 v).At a
    · have hk0 : k ∈ (scalarToBytes i32 old0).At a := by
        rw [mem_At_iff] at hk' ⊢; rw [← hlen2]; exact hk'
      have hn : k ∉ mF0 := fun hm' => by
        have hb : k ∈ ((scalarToBytes i32 old0).At a).inter mF0 := by
          rw [inter_eq, mem_inter_iff]; exact ⟨hk0, hm'⟩
        change ((scalarToBytes i32 old0).At a).inter mF0 = ∅ at hd0
        rw [hd0] at hb; exact absurd hb (by simp)
      exact Std.ExtHashMap.getElem?_eq_none (fun h => hn (mem_inter_iff.mp h).2)
    · exact Std.ExtHashMap.getElem?_eq_none (fun h => hk' (mem_inter_iff.mp h).1)
  refine ⟨old0, Eq mF0, sep_iff.mpr ⟨_, mF0, hu0, hd0, rfl, rfl⟩, fun m' hm' => ?_⟩
  obtain ⟨_, mF', hu', hd', rfl, hmF'⟩ := sep_iff.mp hm'
  subst hmF'
  have hmF'_in_F : (cell (t := i32) a v ⋆ F) m' :=
    sep_iff.mpr ⟨_, mF0, hu', hd_v, rfl, hEq ▸ hF⟩
  have hmF'_in_F0 : (cell (t := i32) a v ⋆ F0) m' :=
    sep_iff.mpr ⟨_, mF0, hu', hd_v, rfl, hF0⟩
  exact himp m' hmF'_in_F0 (hk m' hmF'_in_F)

/-- Close any nonzero `v2AdRetErr` exit branch with an arbitrary success-only conclusion `PRes`. -/
theorem v2Obs_retErr_nonzero {out_err : BitVec 64} {rc : BitVec 32} {Q : Post [i32]}
    {m : Mem 64} {PRes : Prop} (hrc : rc ≠ 0#32)
    (h : v2AdRetErr out_err rc Q m) :
    v2AdRetErr out_err rc (fun r m' => Q r m' ∧ (r.1 = 0#32 → PRes)) m := by
  unfold v2AdRetErr at h ⊢
  by_cases ho : out_err ≠ 0#64
  · rw [ite_eq_left ho] at h ⊢
    exact v2Wr32_mono h fun _ hq => ⟨hq, fun h0 => absurd h0 hrc⟩
  · rw [ite_eq_right ho] at h ⊢
    exact ⟨h, fun h0 => absurd h0 hrc⟩

/-! ## 2. Compiled `lk_v2_ind_check_dup_lparams` & `lk_ngen_init_kernel_fresh` Refinements -/

/-- Lift `MR 159`'s exact `lkV2IndCheckDupLparamsSpec` (`0#32 ↔ lps.Nodup`) directly into
`sfV2IndPreEnv ro sfBotCodeSpec Γbase` from `lk_is_scalar`, `lk_ctor_get`, and `lk_name_eq`. -/
theorem sfV2IndPreEnv_has_check_dup_lparams (ro : RoState) {Γbase : Env}
    (hx : EnvXFree Γbase)
    (hScal : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γbase.Has "lk_ctor_get" lkCtorGetSpec)
    (hEq : Γbase.Has "lk_name_eq" Core.ProofsCoreAlgName.lkNameEqSpec) :
    (sfV2IndPreEnv ro sfBotCodeSpec Γbase).Has "lk_v2_ind_check_dup_lparams"
      lkV2IndCheckDupLparamsSpec := by
  have hnd31 : (sfV2IndPreFns.map Fn.name).Nodup := by
    have h := lkSfV2SimpleInd_names_nodup
    rw [sfV2Ind_split32_eq, List.map_append, List.nodup_append] at h
    exact h.1
  have hSpIn : sfV2IndPreFns =
      (lkSfV2SyncSrc_fns ++ [lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
        lk_v2_ind_mk_short_name]) ++
      lk_v2_ind_name_in_list ::
      ([lk_v2_ind_check_dup_lparams, lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n,
        lk_v2_ind_has_occ, lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check,
        lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for,
        lk_v2_ind_is_valid_app, lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg] ++
       lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
       [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]) := rfl
  have hSpDup : sfV2IndPreFns =
      (lkSfV2SyncSrc_fns ++ [lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
        lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list]) ++
      lk_v2_ind_check_dup_lparams ::
      ([lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
        lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check,
        lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for,
        lk_v2_ind_is_valid_app, lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg] ++
       lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
       [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]) := rfl
  let p7 := lkSfV2SyncSrc_fns ++ [lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name]
  let p8 := lkSfV2SyncSrc_fns ++ [lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list]
  have hNotMem : ∀ (fs : List Fn) (nm : Sym), (∀ f ∈ fs, f.name ≠ nm) →
      ∀ as bs xs m Q X, Γbase nm as bs xs m Q (fun _ _ _ _ => False) →
        foldFnEnv ro sfBotCodeSpec Γbase fs nm as bs xs m Q X := by
    intro fs nm hne as bs xs m Q X h
    rw [foldFnEnv_eq_of_not_mem (by
      intro hm; obtain ⟨f, hf, hfn⟩ := List.mem_map.mp hm; exact hne f hf hfn)]
    exact h
  have hScal7 : (foldFnEnv ro sfBotCodeSpec Γbase p7).Has "lk_is_scalar" lkIsScalarSpec :=
    fun xs m Q X hs => hNotMem p7 "lk_is_scalar" (by decide) _ _ xs m Q X (hScal xs m Q _ hs)
  have hGet7 : (foldFnEnv ro sfBotCodeSpec Γbase p7).Has "lk_ctor_get" lkCtorGetSpec :=
    fun xs m Q X hs => hNotMem p7 "lk_ctor_get" (by decide) _ _ xs m Q X (hGet xs m Q _ hs)
  have hEq7 : (foldFnEnv ro sfBotCodeSpec Γbase p7).Has "lk_name_eq"
      Core.ProofsCoreAlgName.lkNameEqSpec :=
    fun xs m Q X hs => hNotMem p7 "lk_name_eq" (by decide) _ _ xs m Q X (hEq xs m Q _ hs)
  have hScal8 : (foldFnEnv ro sfBotCodeSpec Γbase p8).Has "lk_is_scalar" lkIsScalarSpec :=
    fun xs m Q X hs => hNotMem p8 "lk_is_scalar" (by decide) _ _ xs m Q X (hScal xs m Q _ hs)
  have hGet8 : (foldFnEnv ro sfBotCodeSpec Γbase p8).Has "lk_ctor_get" lkCtorGetSpec :=
    fun xs m Q X hs => hNotMem p8 "lk_ctor_get" (by decide) _ _ xs m Q X (hGet xs m Q _ hs)
  have hIn8 : (foldFnEnv ro sfBotCodeSpec Γbase p8).Has "lk_v2_ind_name_in_list"
      lkV2IndNameInListSpec := by
    have hEqP8 : p8 = p7 ++ [lk_v2_ind_name_in_list] := by
      simp only [p8, p7, List.append_assoc]; rfl
    rw [hEqP8, foldFnEnv_append _ _ hx, foldFnEnv, foldFnEnv]
    intro xs m Q X hs
    dsimp only [extendFnEnv]
    have hnm : "lk_v2_ind_name_in_list" = lk_v2_ind_name_in_list.name := rfl
    rw [ite_eq_left hnm]
    exact ⟨rfl, rfl, func_wp_to_wpRoInd
      (lk_v2_ind_name_in_list_wp _ hScal7 hGet7 hEq7 xs m Q _ hs)⟩
  have hnp : lk_v2_ind_check_dup_lparams.name ∉
      ([lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
        lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check,
        lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for,
        lk_v2_ind_is_valid_app, lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg] ++
       lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
       [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]).map Fn.name := by
    rw [hSpDup, List.map_append, List.map_cons, List.nodup_append] at hnd31
    exact (List.nodup_cons.mp hnd31.2.1).1
  unfold sfV2IndPreEnv
  rw [hSpDup]
  exact foldFnEnv_has_of_funcWp_split (f := lk_v2_ind_check_dup_lparams) hx hnp
    (fun xs m Q hs => lk_v2_ind_check_dup_lparams_wp _ hScal8 hGet8 hIn8 xs m Q _ hs)
    (fun _ _ _ _ _ h => h)

/-- Compiled `lk_v2_ind_check_dup_lparams` observation refinement: conjoins ANY caller `Q0` with
`MR 159`'s exact `lkV2IndCheckDupLparamsSpec` via `v2ObsEnvConj` to extract `m11 = m10` and
`r.1 = 0#32 → lps.Nodup`. -/
theorem v2Obs_check_dup_lparams_refine {Γc : Env}
    (hConj : v2ObsEnvConj Γc) (hMono : v2ObsEnvPostMono Γc)
    (hDup : Γc.Has "lk_v2_ind_check_dup_lparams" lkV2IndCheckDupLparamsSpec)
    {rt pool lpsPtr : BitVec 64} {H0 : LkHeapMap} {lps : List LkName}
    {m10 : Mem 64} {Q0 : Post [i32]}
    (hInv : LkLiveHeapInv rt H0 m10) (hPair : LkNatPairCompat (LiveNatIn H0) m10)
    (hLps : LiveLpsIn H0 lpsPtr lps)
    (hQ0 : Γc "lk_v2_ind_check_dup_lparams" [i64, i64] [i32] (pool, lpsPtr, ()) m10 Q0
      (fun _ _ _ _ => False)) :
    Γc "lk_v2_ind_check_dup_lparams" [i64, i64] [i32] (pool, lpsPtr, ()) m10
      (fun r m11 => Q0 r m11 ∧ m11 = m10 ∧ (r.1 = 0#32 → lps.Nodup))
      (fun _ _ _ _ => False) := by
  have hSpec : Γc "lk_v2_ind_check_dup_lparams" [i64, i64] [i32] (pool, lpsPtr, ()) m10
      (fun r m11 => r.1 = (if lps.Nodup then 0#32 else 4#32) ∧ m11 = m10)
      (fun _ _ _ _ => False) :=
    hDup (pool, lpsPtr, ()) m10 _ _ ⟨H0, rt, lps, hInv, hPair, hLps, rfl, rfl⟩
  refine hMono _ _ _ _ _ _ _ _ ?_ (hConj hQ0 hSpec)
  rintro ⟨rc, ⟨⟩⟩ m11 ⟨hq, hrc, hm⟩
  refine ⟨hq, hm, fun h0 => ?_⟩
  by_cases hnd : lps.Nodup
  · exact hnd
  · rw [ite_eq_right hnd] at hrc; rw [h0] at hrc; cases hrc

/-- Extract `UpNameAt m p nm` from `LkTwoZoneExtInv` + `v2HeapInv H R` + `LiveNameIn H p nm` +
`HeapReach H (rcSupp R) p`. -/
theorem v2Obs_upNameAt_of_twoZone {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {nm : LkName} {F : Mem 64 → Prop} {m : Mem 64}
    (hInv : v2HeapInv H R)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hNm : LiveNameIn H p nm) (hR : HeapReach H (rcSupp R) p) :
    UpNameAt m p nm := by
  have hSub := v2HeapInv_strictSub hInv
  have hLiveReal : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
  have hLiveSub : LkLiveHeapInv rt (lkHeapReachPart H (rcSupp R)) m :=
    lkLiveHeapInv_of_sub hLiveReal hSub.1
  have hNmSub : LiveNameIn (lkHeapReachPart H (rcSupp R)) p nm :=
    liveNameIn_mono_on (fun q o hrq hq => ⟨o, hSub.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
      (heapClosed_reach H (rcSupp R)) hR hNm
  exact liveNameIn_to_upNameAt hLiveSub hSub.2.1 hNmSub

private theorem v2Obs_twoZoneCtor_le {H H' : LkHeapMap} {p : BitVec 64} {tg : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} (hLe : H ⊆_heap H')
    (h : LkTwoZoneCtor H LkPersistMap.empty p tg objs sc) :
    LkTwoZoneCtor H' LkPersistMap.empty p tg objs sc := by
  rcases h with ⟨h0, hns, ⟨o, ho, htg, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨o', ho', hpay', htg', hoth', _⟩ := hLe p o trivial ho
    exact ⟨h0, hns, Or.inl ⟨o', ho', (congrArg BitVec.toNat htg').trans htg,
      (congrArg BitVec.toNat hoth').trans hoth, hpay'.trans hpay⟩⟩
  · cases hp

private theorem v2Obs_listRealizes_le {α : Type} {H H' : LkHeapMap}
    {P : LkHeapMap → α → BitVec 64 → Prop} (hLe : H ⊆_heap H')
    (hP : ∀ x p, P H x p → P H' x p) :
    ∀ {xs : List α} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty (P H) xs p →
      LkListRealizes H' LkPersistMap.empty (P H') xs p
  | [], _, h => h
  | _ :: _, _, ⟨hp, tp, hc, hx, hrest⟩ =>
    ⟨hp, tp, v2Obs_twoZoneCtor_le hLe hc, hP _ _ hx, v2Obs_listRealizes_le hLe hP hrest⟩

private theorem v2Obs_ctor_realizes_le {H H' : LkHeapMap} {c : LkConstructor} {p : BitVec 64}
    (hLe : H ⊆_heap H') (h : LkConstructor.Realizes H LkPersistMap.empty c p) :
    LkConstructor.Realizes H' LkPersistMap.empty c p := by
  rcases h with ⟨np, tp, hc, hnm, hty⟩
  exact ⟨np, tp, v2Obs_twoZoneCtor_le hLe hc, liveNameIn_mono hLe hnm, liveExprIn_mono hLe hty⟩

private theorem v2Obs_indType_realizes_le {H H' : LkHeapMap} {it : LkInductiveType} {p : BitVec 64}
    (hLe : H ⊆_heap H') (h : LkInductiveType.Realizes H LkPersistMap.empty it p) :
    LkInductiveType.Realizes H' LkPersistMap.empty it p := by
  rcases h with ⟨np, tp, cp, hc, hnm, hty, hcs⟩
  exact ⟨np, tp, cp, v2Obs_twoZoneCtor_le hLe hc, liveNameIn_mono hLe hnm,
    liveExprIn_mono hLe hty,
    v2Obs_listRealizes_le (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
      hLe (fun _ _ => v2Obs_ctor_realizes_le hLe) hcs⟩

private theorem v2Obs_liveNameIn_ne_zero {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ | num _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

private theorem v2Obs_decodePres_of_le {H H' : LkHeapMap} {ext : AllocMap}
    (hLe : H ⊆_heap H') (R : Bag) (KeepRaw : BitVec 64 → Prop) :
    LkDecodePreservesOn (H, ext) (H', ext) R KeepRaw :=
  lkDecodePreservesOn_of_heapLeOn (fun p o _ hp => hLe p o trivial hp) (fun _ _ _ h => h)

private theorem v2Obs_v2EnvRecArityOk_mono {H H' : LkHeapMap} {ext : AllocMap}
    {envRaw : BitVec 64} {d : LkDecodeEnvData} (hLe : H ⊆_heap H')
    (hEnv : sfSafeEnvInv (H, ext) envRaw d)
    (hWf' : LkHeapWf H')
    (h : v2EnvRecArityOk (H, ext) d) : v2EnvRecArityOk (H', ext) d := by
  intro s rv hs hu hrv
  by_cases hes : d.es = 0#64
  · rw [(hEnv.2.1 hes).2.2.2.1] at hs; cases hs
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hOcc, _, _⟩ := hEnv.2.2 hes
    obtain ⟨_, ci0, _, _, hci0, _⟩ := hOcc s hs hu
    have hci0' : LiveCInfoIn H' s.cinfo ci0 := liveCInfoIn_mono hLe hci0
    rcases hrv with ⟨vp', hciC', hrv'⟩
    cases ci0 with
    | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ =>
      rcases hci0' with ⟨_, hciC0, _⟩
      rcases hciC' with ⟨_, _, ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hp1, _⟩⟩
      · rcases hciC0 with ⟨_, _, ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hp2, _⟩⟩
        · dsimp only at ho1 ho2; rw [ho1] at ho2; injection ho2 with hoEq; subst hoEq; omega
        · cases hp2
      · cases hp1
    | recInfo rv0 =>
      have hAr0 := h s rv0 hs hu hci0
      rcases hci0' with ⟨vp0, hciC0, hrv0⟩
      rcases hciC' with ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩⟩
      · rcases hciC0 with ⟨_, _, ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩⟩
        · dsimp only at ho1 ho2; rw [ho1] at ho2; injection ho2 with hoEq; subst hoEq
          rw [hp1] at hp2; injection hp2 with hobs _; injection hobs with hvp _; subst hvp
          rcases hrv' with ⟨_, _, np1, ni1, nm1, nmin1, _, hrc1, _, _, hnp1, hni1, hnm1, hnmin1, _⟩
          rcases hrv0 with ⟨_, _, np0, ni0, nm0, nmin0, _, hrc0, _, _, hnp0, hni0, hnm0, hnmin0, _⟩
          rcases hrc1 with ⟨_, _, ⟨ov1, hov1, _, _, hpo1⟩ | ⟨_, hpe, _⟩⟩
          · rcases hrc0 with ⟨_, _, ⟨ov0, hov0, _, _, hpo0⟩ | ⟨_, hpe, _⟩⟩
            · dsimp only at hov1 hov0; rw [hov1] at hov0; injection hov0 with hovEq; subst hovEq
              rw [hpo1] at hpo0; injection hpo0 with hobs' _
              injection hobs' with _ h1; injection h1 with _ h2
              injection h2 with hnpEq h3; injection h3 with hniEq h4
              injection h4 with hnmEq h5; injection h5 with hnminEq _
              subst hnpEq; subst hniEq; subst hnmEq; subst hnminEq
              rw [liveNatIn_func hWf' hnp1 hnp0, liveNatIn_func hWf' hni1 hni0,
                liveNatIn_func hWf' hnm1 hnm0, liveNatIn_func hWf' hnmin1 hnmin0]
              exact hAr0
            · cases hpe
          · cases hpe
        · cases hpe
      · cases hpe

private theorem bagOfEnvSlots_pos_name {ss : List LkEnvSlot} {s : LkEnvSlot}
    (hm : s ∈ ss) (hu : (s.state &&& 3#64) = 1#64) : 0 < bagOfEnvSlots ss s.name := by
  induction ss with
  | nil => cases hm
  | cons x xs ih =>
    simp only [List.mem_cons] at hm
    dsimp only [bagOfEnvSlots]
    rcases hm with rfl | hm'
    · rw [ite_eq_left hu]; dsimp only [bagAdd, bagSingle]; simp only [ite_true]; omega
    · have hih := ih hm'
      by_cases hx : (x.state &&& 3#64) = 1#64
      · rw [ite_eq_left hx]; dsimp only [bagAdd, bagSingle]; omega
      · rw [ite_eq_right hx]; exact hih

/-- Preserve `V2IndObsEnvTableAligned` across any sub-heap extension `H0 ⊆_heap H'` where
`ed.mem` remains framed in `m'`. -/
theorem v2Obs_envTableAligned_of_subHeap {rt envRaw : BitVec 64} {H0 H' : LkHeapMap}
    {ext0 ext' : AllocMap} {R0 R' : Bag} {ed : LkDecodeEnvData} {lkenv : LkEnv}
    {F0 F' : Mem 64 → Prop} {m m' : Mem 64}
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw ed)
    (hLe : H0 ⊆_heap H')
    (hInv0 : v2HeapInv H0 (bagAdd ed.bag R0))
    (hInv' : v2HeapInv H' (bagAdd ed.bag R'))
    (hm0 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ ed.mem (H0, ext0) envRaw ⋆ F0) m)
    (hm' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ ed.mem (H', ext') envRaw ⋆ F') m')
    (hAl : V2IndObsEnvTableAligned m ed lkenv) :
    V2IndObsEnvTableAligned m' ed lkenv := by
  unfold V2IndObsEnvTableAligned at hAl ⊢
  by_cases hloc : ed.cap ≠ 0#64 ∧ ed.es ≠ 0#64
  · rw [ite_eq_left hloc] at hAl ⊢
    obtain ⟨kns, _, hpow, hclt, hsl, _, hMeta0, hIff⟩ := hAl
    obtain ⟨_, _, _, _, _, htok, _, _, _, _, hOcc, _, _⟩ := hEnv0.2.2 hloc.2
    have hSlots' : ∃ Rs', (lkEnvSlots ed.es ed.slots ⋆ Rs') m' := by
      obtain ⟨mE, mRest, hu, hd, hEm, _⟩ := sep_iff.mp (by fperm hm' :
        (ed.mem (H', ext') envRaw ⋆ (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ F')) m')
      unfold LkDecodeEnvData.mem at hEm
      rw [ite_eq_right hloc.2, htok] at hEm
      rcases hEm with ⟨_, _, hMemE⟩
      refine ⟨_, by have hComb := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, rfl⟩; fperm hComb⟩
    obtain ⟨Rs', hRs'⟩ := hSlots'
    refine ⟨kns, Rs', hpow, hclt, hsl, hRs', ?_, hIff⟩
    intro i hi hused
    obtain ⟨nm, hkns, hne, hUp0⟩ := hMeta0 i hi hused
    have hMemS : ed.slots[i]'hi ∈ ed.slots := List.getElem_mem hi
    obtain ⟨nm0, _, hNm0, _, _, _⟩ := hOcc _ hMemS hused
    have hBagPos : 0 < bagAdd ed.bag R0 (ed.slots[i]'hi).name := by
      dsimp only [bagAdd, LkDecodeEnvData.bag]
      have hp := bagOfEnvSlots_pos_name hMemS hused; omega
    have hBagPos' : 0 < bagAdd ed.bag R' (ed.slots[i]'hi).name := by
      dsimp only [bagAdd, LkDecodeEnvData.bag]
      have hp := bagOfEnvSlots_pos_name hMemS hused; omega
    have hUp0' : UpNameAt m (ed.slots[i]'hi).name nm0 :=
      v2Obs_upNameAt_of_twoZone hInv0 (by fperm hm0) hNm0 (TwoZoneReach.root hBagPos)
    have hNmEq : nm0 = nm := upNameAt_det hUp0' hUp0
    subst hNmEq
    have hNm' : LiveNameIn H' (ed.slots[i]'hi).name nm0 := liveNameIn_mono hLe hNm0
    have hUp' : UpNameAt m' (ed.slots[i]'hi).name nm0 :=
      v2Obs_upNameAt_of_twoZone hInv' (by fperm hm') hNm' (TwoZoneReach.root hBagPos')
    exact ⟨nm0, hkns, hne, hUp'⟩
  · rw [ite_eq_right hloc] at hAl ⊢; exact hAl

/-- Compiled `lk_ngen_init_kernel_fresh` observation refinement: conjoins ANY caller `Q0` with
`MR 159`'s `v2NgenInitSpec` via `v2ObsEnvConj` to produce `V2IndObsSt0` whenever `r.1 ≠ 0#32`. -/
theorem v2Obs_ngen_init_refine {Γc : Env}
    (hConj : v2ObsEnvConj Γc)
    (hNgen : Γc.Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec)
    {env : Spec.VEnv} {lkenv : LkEnv}
    {st rt pool envRaw stRaw lparams nparams indType indName origTy ctors nctors : BitVec 64}
    {isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 tmpErr0 : BitVec 32}
    {params0 ta seen0 added0 idx0 min0 : List (BitVec 64)}
    {H0 : LkHeapMap} {ext0 : AllocMap} {envData : LkDecodeEnvData} {td0 : LkDecodeTcStateData}
    {lps : List LkName} {lkIt : LkInductiveType} {rest : Bag}
    {F : Mem 64 → Prop} {m42 : Mem 64} {Q0 : Post [i32]}
    (hLpsNd : lps.Nodup) (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16)
    (hncEq : nctors.toNat = lkIt.ctors.length) (hncLe : lkIt.ctors.length ≤ 64)
    (hparL : params0.length = 16) (htaL : ta.length = 32)
    (hseenL : seen0.length = 64) (haddL : added0.length = 68)
    (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (hrtNe : rt ≠ 0#64) (hCtxNe : st + 4912#64 ≠ 0#64) (hLctxNe : st + 168#64 ≠ 0#64)
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw envData)
    (hTc0 : sfSafeTcInv (H0, ext0) stRaw envRaw td0)
    (hAr0 : v2EnvRecArityOk (H0, ext0) envData)
    (hNg0 : td0.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hLps0 : LiveLpsIn H0 lparams lps)
    (hLpsR : HeapReach H0 (rcSupp rest) lparams)
    (hIndT0 : LkInductiveType.Realizes H0 LkPersistMap.empty lkIt indType)
    (hIndTR : HeapReach H0 (rcSupp rest) indType)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR : HeapReach H0 (rcSupp rest) indName)
    (hOrig0 : LiveExprIn H0 origTy lkIt.type)
    (hOrigR : HeapReach H0 (rcSupp rest) origTy)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      lkIt.ctors ctors)
    (hCtorsR : HeapReach H0 (rcSupp rest) ctors)
    (hInv0 : v2HeapInv H0 (bagAdd td0.bag (bagAdd envData.bag rest)))
    (hSp0 : v2ExtFramedSplit ext0 0#64 stRaw envRaw envData td0
      (v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ region (st + 192#64) 16 ⋆
         cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) params0 ⋆
         array64 (st + 2096#64) ta ⋆
         v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))))
    (hFr0 : LkExtFramed ext0
      (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ envData.mem (H0, ext0) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ region (st + 192#64) 16 ⋆
         cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) params0 ⋆
         array64 (st + 2096#64) ta ⋆
         v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))))
    (hm42 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
      td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ envData.mem (H0, ext0) envRaw ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ region (st + 192#64) 16 ⋆
         cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) params0 ⋆
         array64 (st + 2096#64) ta ⋆
         v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))) m42)
    (hAl42 : V2IndObsEnvTableAligned m42 envData lkenv)
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hQ0 : Γc "lk_ngen_init_kernel_fresh" [i64, i64] [i32] (rt, st + 192#64, ()) m42 Q0
      (fun _ _ _ _ => False)) :
    Γc "lk_ngen_init_kernel_fresh" [i64, i64] [i32] (rt, st + 192#64, ()) m42
      (fun r m43 => Q0 r m43 ∧ (r.1 ≠ 0#32 → V2IndObsSt0 env lkenv rt pool st lps lkIt m43))
      (fun _ _ _ _ => False) := by
  let F36 := v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Rtot := bagAdd td0.bag (bagAdd envData.bag rest)
  let Frest := td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ envData.mem (H0, ext0) envRaw ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) params0 ⋆
         array64 (st + 2096#64) ta ⋆
         v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆ F36))
  have hFrPerm : LkExtFramed ext0 (region (st + 192#64) 16 ⋆ Frest) := by
    intro q c hq mx hmx
    exact hFr0 q c hq mx (by dsimp only [Frest, v2IndTcOuterMem] at hmx ⊢; fperm hmx)
  have hmPerm : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
      region (st + 192#64) 16 ⋆ Frest) m42 := by
    dsimp only [Frest, v2IndTcOuterMem] at hm42 ⊢; fperm hm42
  have hSpec : Γc "lk_ngen_init_kernel_fresh" [i64, i64] [i32] (rt, st + 192#64, ()) m42
      (fun r m43 => r.1 ≠ 0#32 → V2IndObsSt0 env lkenv rt pool st lps lkIt m43)
      (fun _ _ _ _ => False) := by
    refine hNgen (rt, st + 192#64, ()) m42 _ _
      ⟨H0, ext0, Rtot, Frest, hInv0, hFrPerm, hmPerm,
       fun _ _ _ _ _ hne => absurd rfl hne,
       fun pfx pfxNm H' m43 hLe hInv' hPfx hm43 _ => ?_⟩
    have hBagEq : bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr pfx) rest)) =
        rcAdd1 Rtot pfx := by
      funext q; dsimp only [Rtot, bagAdd, v2BagOfOptPtr, rcAdd1]
      have hne : pfx ≠ 0#64 := v2Obs_liveNameIn_ne_zero hPfx
      rw [ite_eq_right hne]; dsimp only [bagSingle]
      by_cases hqp : q = pfx
      · subst hqp; simp only [ite_true]; omega
      · simp only [hqp, ite_false]; omega
    have hInvSt : v2HeapInv H'
        (bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr pfx) rest))) := by
      rwa [hBagEq]
    have hWfH' : LkHeapWf H' := hInvSt.1.1
    have hEnv' : sfSafeEnvInv (H', ext0) envRaw envData :=
      sfSafeEnvInv_preserve hEnv0 (v2Obs_decodePres_of_le hLe _ (fun _ => True)) hWfH'
    have hTc' : sfSafeTcInv (H', ext0) stRaw envRaw td0 :=
      sfSafeTcInv_preserve hTc0 (v2Obs_decodePres_of_le hLe _ (fun _ => True))
    have hAr' : v2EnvRecArityOk (H', ext0) envData :=
      v2Obs_v2EnvRecArityOk_mono hLe hEnv0 hWfH' hAr0
    have hRkeepSub : ∀ q, rcSupp rest q →
        rcSupp (bagAdd (v2BagOfOptPtr pfx) rest) q := by
      intro q hq; dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    have hRestSub : ∀ q, rcSupp rest q →
        rcSupp (bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr pfx) rest))) q := by
      intro q hq; dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    have hIndNm' : LiveNameIn H' indName lkIt.name := liveNameIn_mono hLe hIndNm0
    have hIndNmR' : HeapReach H' (rcSupp rest) indName := heapReach_mono_le_sub hLe indName hIndNmR
    have hUpInd' : UpNameAt m43 indName lkIt.name :=
      v2Obs_upNameAt_of_twoZone hInvSt (by fperm hm43) hIndNm'
        (heapReach_mono_roots hRestSub hIndNmR')
    have hEdMem' : ∀ mx, envData.mem (H0, ext0) envRaw mx → envData.mem (H', ext0) envRaw mx :=
      fun _ h => h
    have hTdMem' : ∀ mx, td0.mem (H0, ext0) stRaw rt pool envRaw mx →
        td0.mem (H', ext0) stRaw rt pool envRaw mx := fun _ h => h
    have hmAl0 : ∃ F0, (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
        envData.mem (H0, ext0) envRaw ⋆ F0) m42 := ⟨_, by fperm hm42⟩
    obtain ⟨F0Al, hF0Al⟩ := hmAl0
    have hmAl' : ∃ F', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆
        envData.mem (H', ext0) envRaw ⋆ F') m43 := by
      have h1 := sep_mono hEdMem' (by dsimp only [Frest] at hm43; fperm hm43 :
        (envData.mem (H0, ext0) envRaw ⋆ _) m43)
      exact ⟨_, by fperm h1⟩
    obtain ⟨F'Al, hF'Al⟩ := hmAl'
    have hInv0Swap : v2HeapInv H0 (bagAdd envData.bag (bagAdd td0.bag rest)) := by
      have hEq : bagAdd envData.bag (bagAdd td0.bag rest) =
          bagAdd td0.bag (bagAdd envData.bag rest) := by
        funext q; dsimp only [bagAdd]; omega
      rwa [hEq]
    have hInv'Swap : v2HeapInv H'
        (bagAdd envData.bag (bagAdd td0.bag (bagAdd (v2BagOfOptPtr pfx) rest))) := by
      have hEq : bagAdd envData.bag (bagAdd td0.bag (bagAdd (v2BagOfOptPtr pfx) rest)) =
          bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr pfx) rest)) := by
        funext q; dsimp only [bagAdd]; omega
      rwa [hEq]
    have hAl43 : V2IndObsEnvTableAligned m43 envData lkenv :=
      v2Obs_envTableAligned_of_subHeap hEnv0 hLe hInv0Swap hInv'Swap hF0Al hF'Al hAl42
    have hDomNg : ∀ (P : Mem 64 → Prop) (mx : Mem 64),
        (sfNameGenMem (st + 192#64) pfx 0#64 ⋆ P) mx →
        ∃ mx', (region (st + 192#64) 16 ⋆ P) mx' ∧ ∀ q, q ∈ mx ↔ q ∈ mx' := by
      intro P mx hmx
      obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hmx
      refine ⟨mx, ?_, fun _ => Iff.rfl⟩
      have hreg : region (st + 192#64) 16 m1 := by
        unfold sfNameGenMem at hm1
        rw [region_split_at (a := 8) (b := 16) (by decide) (by decide)]
        obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hm1
        exact sep_iff.mpr ⟨ma, mb, hua, hda,
          ⟨scalarToBytes i64 pfx, by rw [scalarToBytes_length]; rfl, hma.symm⟩,
          ⟨scalarToBytes i64 0#64, by rw [scalarToBytes_length]; rfl, hmb.symm⟩⟩
      exact sep_iff.mpr ⟨m1, m2, hu, hd, hreg, hm2⟩
    have hSp' : v2ExtFramedSplit ext0 0#64 stRaw envRaw envData td0
        (v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0
          (v2IndPosExtraMem st pool nparams indName 0#64 pfx 0#64 0#64 params0 ta
            (v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
              (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
               cell64 (st + 88#64) nctors ⋆
               cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
               cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
               cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
               cell (t := i32) (st + 160#64) isRec0 ⋆ F36)))) := by
      intro q c hq
      rcases hSp0 q c hq with h | h | h | h | h | hF
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx => ?_))))
        have hmx1 : (sfNameGenMem (st + 192#64) pfx 0#64 ⋆
            (cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr0 ⋆
             sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
             cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
             cell64 (st + 104#64) 0#64 ⋆ cell64 (st + 216#64) 0#64 ⋆
             array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆
             v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
              (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
               cell64 (st + 88#64) nctors ⋆
               cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
               cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
               cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
               cell (t := i32) (st + 160#64) isRec0 ⋆ F36))) mx := by
          unfold v2IndTcOuterMem v2IndPosExtraMem at hmx; fperm hmx
        obtain ⟨mx', hmx', hiff⟩ := hDomNg _ mx hmx1
        exact (hiff q).mpr (hF mx'
          (by unfold v2IndTcOuterMem; dsimp only [F36] at hmx'; fperm hmx'))
    have hFrSlice : LkExtFramed ext0
        (v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H' ext0 envData td0
          (v2IndPosExtraMem st pool nparams indName 0#64 pfx 0#64 0#64 params0 ta
            (v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
              (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
               cell64 (st + 88#64) nctors ⋆
               cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
               cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
               cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
               cell (t := i32) (st + 160#64) isRec0 ⋆ F36)))) := by
      intro q c hq mx hmx
      exact v2ExtFramed_of_split hSp' q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
    have hInvSt1 : v2HeapInv H'
        (bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
          (bagAdd (v2BagOfOptPtr pfx) rest)))) := by
      have hsc := v2HeapInv_add_scalar hInvSt (Or.inr (by decide : isTaggedScalar 1#64 = true))
      have hEq1 : bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr pfx) rest))) =
          rcAdd1 (bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr pfx) rest))) 1#64 := by
        funext q; dsimp only [bagAdd, v2BagOfOptPtr, rcAdd1]
        rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
        dsimp only [bagSingle]
        by_cases hq1 : q = 1#64
        · subst hq1; simp only [ite_true]; omega
        · simp only [hq1, ite_false]; omega
      rwa [hEq1]
    have hmPre : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H' ext0 envData td0 []
        (bagAdd (v2BagOfOptPtr pfx) rest)
        (v2IndPosExtraMem st pool nparams indName 0#64 pfx 0#64 0#64 params0 ta
          (v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
             cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
             cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
             cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
             cell (t := i32) (st + 160#64) isRec0 ⋆ F36))) m43 := by
      refine ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg0, LiveLctxChainMemSafe.nil,
        hInvSt1, hSp', hFrSlice, ?_⟩
      have h1 := sep_mono hTdMem' (by dsimp only [Frest] at hm43; fperm hm43 :
        (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ _) m43)
      have h2 := sep_mono hEdMem' (by fperm h1 : (envData.mem (H0, ext0) envRaw ⋆ _) m43)
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
      unfold v2IndTcOuterMem at h2
      fperm h2
    refine ⟨hLpsNd, hPiSort, envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors,
      nctors, pfx, 0#64, isNz0, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, tmpErr0,
      params0, ta, seen0, added0, idx0, min0, H', ext0, envData, td0, pfxNm, rest, F,
      hst192, hst2352, hst2480, hnpLe, hncEq, hncLe, hparL, htaL, hseenL, haddL, hidxL, hminL,
      by decide,
      liveLpsIn_mono hLe hLps0,
      heapReach_mono_roots hRkeepSub (heapReach_mono_le_sub hLe lparams hLpsR),
      v2Obs_indType_realizes_le hLe hIndT0,
      heapReach_mono_roots hRkeepSub (heapReach_mono_le_sub hLe indType hIndTR),
      hIndNm', hIndNmR', hUpInd',
      liveExprIn_mono hLe hOrig0,
      heapReach_mono_roots hRkeepSub (heapReach_mono_le_sub hLe origTy hOrigR),
      v2Obs_listRealizes_le (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
        hLe (fun _ _ => v2Obs_ctor_realizes_le hLe) hCtors0,
      heapReach_mono_roots hRkeepSub (heapReach_mono_le_sub hLe ctors hCtorsR),
      hPfx, hmPre, hAl43, hHook⟩
  exact hConj hQ0 hSpec

/-! ## 3. Full 19-Step Compiled Header Walk (`v2Obs_header_walk`) & Pipeline Bridge -/

private theorem v2Obs_listRealizes_to_memAt {α : Type} {rt : BitVec 64} {H : LkHeapMap}
    {m : Mem 64} {P : α → BitVec 64 → Prop} (hinv : LkLiveHeapInv rt H m) :
    ∀ {xs : List α} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty P xs p →
      lkListMemAt (fun _ _ => True) m xs p
  | [], _, h => h
  | _ :: _, p, h => by
    rcases h with ⟨hp, tp, hc, _, hrest⟩
    obtain ⟨hdr, R, htag, _, _, hm⟩ := liveCtor_sep hinv hc
    have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
    refine ⟨hc.2.1, hdr, hp, tp, bytes (p + 24#64) [] ⋆ R, htag1, ?_, trivial,
      v2Obs_listRealizes_to_memAt hinv hrest⟩
    have hm1 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) hp ⋆
        cell64 (p + 8#64 + 8#64) tp ⋆ (bytes (p + 24#64) [] ⋆ R)) m := by
      simp only [array64, List.length_cons, List.length_nil] at hm
      have h24 : BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8) = 24#64 := by decide
      rw [h24, show (8 : BitVec 64) = 8#64 from rfl] at hm; fperm hm
    rw [BitVec.add_assoc] at hm1
    exact hm1

private theorem v2Obs_listRealizes_len_det {α : Type} {H : LkHeapMap}
    {P : α → BitVec 64 → Prop} :
    ∀ {xs1 xs2 : List α} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty P xs1 p →
      LkListRealizes H LkPersistMap.empty P xs2 p → xs1.length = xs2.length
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h1, h2 => by
    subst h1; rcases h2 with ⟨_, _, hc, _, _⟩; exact absurd hc.2.1 (by decide)
  | _ :: _, [], _, h1, h2 => by
    subst h2; rcases h1 with ⟨_, _, hc, _, _⟩; exact absurd hc.2.1 (by decide)
  | _ :: t1, _ :: t2, p, h1, h2 => by
    rcases h1 with ⟨_, tp1, hc1, _, ht1⟩
    rcases h2 with ⟨_, tp2, hc2, _, ht2⟩
    rcases hc1.2.2 with ⟨o1, ho1, _, _, hp1'⟩ | ⟨_, hp1', _⟩
    · rcases hc2.2.2 with ⟨o2, ho2, _, _, hp2'⟩ | ⟨_, hp2', _⟩
      · rw [ho1] at ho2; cases ho2; rw [hp1'] at hp2'
        injection hp2' with hobjs _
        injection hobjs with _ htail
        injection htail with htpEq _
        subst htpEq
        simp only [List.length_cons, v2Obs_listRealizes_len_det ht1 ht2]
      · simp [LkPersistMap.empty] at hp2'
    · simp [LkPersistMap.empty] at hp1'

private theorem v2Obs_listRealizes_ptrs {α : Type} {H : LkHeapMap}
    {P : α → BitVec 64 → Prop} :
    ∀ {xs : List α} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty P xs p →
      ∃ ps : List (BitVec 64), ps.length = xs.length ∧ ps.Nodup ∧
        ∀ q ∈ ps, q ≠ 0#64 ∧ ∃ ys : List α, ys.length ≤ xs.length ∧
          LkListRealizes H LkPersistMap.empty P ys q
  | [], _, _ => ⟨[], rfl, List.nodup_nil, fun _ h => nomatch h⟩
  | x :: rest, p, h => by
    rcases h with ⟨hp, tp, hc, hx, hrest⟩
    obtain ⟨ps, hlen, hnd, hall⟩ := v2Obs_listRealizes_ptrs hrest
    have hp_not : p ∉ ps := fun hmem => by
      obtain ⟨_, ys, hyl, hys⟩ := hall p hmem
      have heq := v2Obs_listRealizes_len_det (xs1 := x :: rest) (xs2 := ys)
        ⟨hp, tp, hc, hx, hrest⟩ hys
      simp only [List.length_cons] at heq; omega
    refine ⟨p :: ps, by simp [hlen], List.nodup_cons.mpr ⟨hp_not, hnd⟩, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨hc.1, x :: rest, Nat.le_refl _, ⟨hp, tp, hc, hx, hrest⟩⟩
    · obtain ⟨hne, ys, hyl, hys⟩ := hall q hq'
      exact ⟨hne, ys, Nat.le_succ_of_le hyl, hys⟩

private theorem v2Obs_nodup_nat_length_le : ∀ (n : Nat) (L : List Nat),
    L.Nodup → (∀ x ∈ L, x < n) → L.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hb => absurd (hb x (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | n + 1, L, hnd, hb => by
    by_cases hmem : n ∈ L
    · have hnd' : (L.erase n).Nodup := hnd.erase n
      have hNotMem : n ∉ L.erase n := by
        clear hb hnd' hmem
        induction L with
        | nil => simp
        | cons y ys ih =>
          rw [List.nodup_cons] at hnd
          by_cases hy : y == n
          · have hyeq : y = n := eq_of_beq hy
            subst hyeq; simp [List.erase_cons_head, hnd.1]
          · simp only [List.erase_cons_tail hy, List.mem_cons]
            rintro (rfl | h)
            · exact hy (beq_self_eq_true _)
            · exact ih hnd.2 h
      have hb' : ∀ x ∈ L.erase n, x < n := fun x hx => by
        have hlt := hb x (List.mem_of_mem_erase hx)
        have hne : x ≠ n := fun he => hNotMem (he ▸ hx)
        omega
      have hih := v2Obs_nodup_nat_length_le n (L.erase n) hnd' hb'
      have hlen : (L.erase n).length + 1 = L.length := by
        rw [List.length_erase_of_mem hmem]
        have hpos : 0 < L.length := List.length_pos_of_mem hmem
        omega
      omega
    · have hb' : ∀ x ∈ L, x < n := fun x hx => by
        have hlt := hb x hx; have hne : x ≠ n := fun he => hmem (he ▸ hx); omega
      exact Nat.le_succ_of_le (v2Obs_nodup_nat_length_le n L hnd hb')

private theorem v2Obs_listRealizes_len_lt {α : Type} {H : LkHeapMap}
    {P : α → BitVec 64 → Prop} {xs : List α} {p : BitVec 64}
    (h : LkListRealizes H LkPersistMap.empty P xs p) : xs.length < 2 ^ 64 := by
  obtain ⟨ps, hlen, hnd, hall⟩ := v2Obs_listRealizes_ptrs h
  let L : List Nat := ps.map (fun q => q.toNat - 1)
  have hndL : L.Nodup := by
    have hne0 : ∀ q ∈ ps, q ≠ 0#64 := fun q hq => (hall q hq).1
    clear hall hlen h
    induction ps with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      refine List.nodup_cons.mpr ⟨fun hm => ?_,
        ih hnd.2 (fun q hq => hne0 q (List.mem_cons_of_mem a hq))⟩
      rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
      have ha0 : a.toNat ≠ 0 := fun hz => hne0 a (List.mem_cons_self ..) (BitVec.eq_of_toNat_eq hz)
      have hb0 : b.toNat ≠ 0 := fun hz =>
        hne0 b (List.mem_cons_of_mem a hb) (BitVec.eq_of_toNat_eq hz)
      dsimp only at hba
      have heq : b = a := BitVec.eq_of_toNat_eq (by omega)
      exact hnd.1 (heq ▸ hb)
  have hbdL : ∀ x ∈ L, x < 2 ^ 64 - 1 := fun x hx => by
    rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
    have hq0 : q.toNat ≠ 0 := fun hz => (hall q hq).1 (BitVec.eq_of_toNat_eq hz)
    have hlt := q.isLt
    omega
  have hle := v2Obs_nodup_nat_length_le (2 ^ 64 - 1) L hndL hbdL
  have hLlen : L.length = xs.length := by simp [L, hlen]
  omega

private theorem v2Obs_cell64_mem_base {p v : BitVec 64} {m : Mem 64}
    (h : cell64 p v m) : p ∈ m := by
  change (scalarToBytes i64 v).At p = m at h; subst h
  rw [mem_At_iff, scalarToBytes_length]
  exact ⟨0, by decide, by simp⟩

private theorem v2Obs_region24_to_lctx {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ R) m) :
    ∃ (h0 n0 p0 : BitVec 64), (sfLocalCtxMem p h0 n0 p0 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hr1, hR⟩ := sep_iff.mp hm
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 3 (by decide) hr1
  rcases xs with _ | ⟨h0, _ | ⟨n0, _ | ⟨p0, _ | _⟩⟩⟩ <;> simp at hlen
  refine ⟨h0, n0, p0, sep_iff.mpr ⟨m1, m2, hu, hd, ?_, hR⟩⟩
  unfold sfLocalCtxMem
  simp only [array64, sep_emp] at hxs
  rw [show (8 : BitVec 64) = 8#64 from rfl, BitVec.add_assoc p 8#64 8#64,
    show (8#64 : BitVec 64) + 8#64 = 16#64 by decide] at hxs
  fperm hxs

private theorem v2Obs_header_init_walk {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {tcCtx rt pool envRaw outErr st stRaw hooks mrdP fuelP lpsPtr np itPtr ctPtr nc : BitVec 64}
    {errP padP oe0 : BitVec 32} {stCap : Nat}
    {H0 : LkHeapMap} {ext0 : AllocMap} {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData}
    {R0 : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {indName origTy : BitVec 64} {F : Mem 64 → Prop} {mF_actual m16 : Mem 64}
    {Q : Post [i32]} {PRes : Prop}
    (hConj : v2ObsEnvConj Γc)
    (hInm : Γc.Has "lk_indtype_name" (lkFieldGetSpec 0))
    (hIty : Γc.Has "lk_indtype_type" (lkFieldGetSpec 1))
    (hLctx : Γc.Has "lk_lctx_init" sfLctxInitSpec)
    (hNgen : Γc.Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec)
    (hrtNe : rt ≠ 0#64) (hstNe : st ≠ 0#64) (hcap4952 : 4952 ≤ stCap)
    (hstFit : st.toNat + stCap < 2 ^ 64) (hstNone : ext0 st = none)
    (hnpLe : np.toNat ≤ 16) (hLpsNd : lps.Nodup)
    (hncEq : nc.toNat = lkIt.ctors.length) (hncLe : lkIt.ctors.length ≤ 64)
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw ed0)
    (hTc0 : sfSafeTcInv (H0, ext0) stRaw envRaw td0)
    (hAr0 : v2EnvRecArityOk (H0, ext0) ed0)
    (hNg0 : td0.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hInv0 : v2HeapInv H0 (bagAdd td0.bag (bagAdd ed0.bag R0)))
    (hLps0 : LiveLpsIn H0 lpsPtr lps) (hLpsR0 : HeapReach H0 (rcSupp R0) lpsPtr)
    (hIndT0 : LkInductiveType.Realizes H0 LkPersistMap.empty lkIt itPtr)
    (hIndTR0 : HeapReach H0 (rcSupp R0) itPtr)
    (hcInd : LkTwoZoneCtor H0 LkPersistMap.empty itPtr 0 [indName, origTy, ctPtr]
      [if lkIt.isImpredicative then 1 else 0, if lkIt.isK then 1 else 0,
       if lkIt.hasProjections then 1 else 0, if lkIt.hasEta then 1 else 0,
       if lkIt.hasLargeElim then 1 else 0])
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hOrig0 : LiveExprIn H0 origTy lkIt.type)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      lkIt.ctors ctPtr)
    (hmFCall : (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F) mF_actual)
    (hSp0 : v2ExtFramedSplit ext0 0#64 stRaw envRaw ed0 td0 (Eq mF_actual))
    (hAl16 : V2IndObsEnvTableAligned m16 ed0 lkenv)
    (hHook : V2IndObsHookGuard env lkenv lps np.toNat lkIt)
    (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hm16 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆ region st stCap ⋆
      td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual) m16)
    (hPipeExt : ∀ (m43 : Mem 64),
      V2IndObsSt0 env lkenv rt pool st lps lkIt m43 →
      v2AdPipeline Γc st rt envRaw outErr Q m43 →
      v2AdPipeline Γc st rt envRaw outErr
        (fun r m' => Q r m' ∧ (r.1 = 0#32 → PRes)) m43)
    (hInit : v2AdInitFields Γc st tcCtx rt pool envRaw lpsPtr np itPtr ctPtr nc outErr Q m16) :
    v2AdInitFields Γc st tcCtx rt pool envRaw lpsPtr np itPtr ctPtr nc outErr
      (fun r m' => Q r m' ∧ (r.1 = 0#32 → PRes)) m16 := by
  let ext1 := ext0.insert st stCap
  have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
  have ⟨eNm, _, hInmCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcInd (k := 0) (by simp) (by simp)
  have ⟨eTy, _, hItyCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcInd (k := 1) (by simp) (by simp)
  have ⟨eCt, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcInd (k := 2) (by simp) (by simp)
  have hIndNmR0 : HeapReach H0 (rcSupp R0) indName := TwoZoneReach.step hIndTR0 eNm
  have hOrigR0 : HeapReach H0 (rcSupp R0) origTy := TwoZoneReach.step hIndTR0 eTy
  have hCtorsR0 : HeapReach H0 (rcSupp R0) ctPtr := TwoZoneReach.step hIndTR0 eCt
  have hKeep01 : ∀ q c, ext0 q = some c → ext1 q = some c := fun q c hq => by
    have hne : q ≠ st := fun he => by subst he; rw [hstNone] at hq; cases hq
    simp only [ext1, AllocMap.insert, hne, ↓reduceIte]; exact hq
  have hmRegSp : ((region st 4952 ⋆ region (st + 4952#64) (stCap - 4952)) ⋆
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
       ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual)) m16 := by
    have h0 : (region st stCap ⋆ (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
        td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆
          Eq mF_actual)) m16 := by fperm hm16
    rw [region_split_at (a := 4952) (b := stCap) hcap4952 (by omega)] at h0; exact h0
  obtain ⟨rt0, pl0, ev0, ts0, hk0, lp0, np0, it0, in0, ot0, ct0, nc0, lv0, ic0, rl0, el0, rn0,
    nz0, im0, ik0, hp0, he0, hl0, ir0, te0, npi0, ni0, nii0, mm0, mc0, nm0, na0, tf0,
    par0, idx0, min0, add0, seen0, ta0, ti0, ui0, bu0, uv0, vv0, xs0, ra0,
    cs0, ch0, cm0, cf0, ce0, cp0,
    hparL, hidxL, hminL, haddL, hseenL, htaL, htiL, huiL, hbuL, huvL, hvvL, hxsL, hraL, hmUnp⟩ :=
    v2_region4952_to_indSt (by fperm hmRegSp)
  obtain ⟨lh0, ln0, lpL0, hmLc0⟩ :=
    v2Obs_region24_to_lctx (by fperm hmUnp : (region (st + 168#64) 24 ⋆ _) m16)
  have hParCells : ∀ (R : Mem 64 → Prop) (mx : Mem 64), (Eq mF_actual ⋆ R) mx →
      ∃ R', (cell64 tcCtx stRaw ⋆ cell64 (tcCtx + 8#64) hooks ⋆ R') mx := fun R mx hmx => by
    obtain ⟨mA, mB, hu, hd, hmA, hmB⟩ := sep_iff.mp hmx; subst hmA
    have h1 : (cell64 tcCtx stRaw ⋆ cell64 (tcCtx + 8#64) hooks ⋆
        (cell64 (tcCtx + 16#64) mrdP ⋆ cell64 (tcCtx + 24#64) fuelP ⋆
         cell (t := i32) (tcCtx + 32#64) errP ⋆ cell (t := i32) (tcCtx + 36#64) padP ⋆
         (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F)) mF_actual := by
      unfold sfCtxMem at hmFCall; fperm hmFCall
    exact ⟨_, by have h2 := sep_iff.mpr ⟨mF_actual, mB, hu, hd, h1, hmB⟩; fperm h2⟩
  let RestArrs := array64 (st + 272#64) par0 ⋆ array64 (st + 400#64) idx0 ⋆
    array64 (st + 528#64) min0 ⋆ array64 (st + 1040#64) add0 ⋆
    array64 (st + 1584#64) seen0 ⋆ array64 (st + 2096#64) ta0 ⋆
    array64 (st + 2352#64) ti0 ⋆ array64 (st + 2480#64) ui0 ⋆
    array64 (st + 2608#64) bu0 ⋆ array64 (st + 3120#64) uv0 ⋆
    array64 (st + 3632#64) vv0 ⋆ array64 (st + 4144#64) xs0 ⋆
    array64 (st + 4400#64) ra0 ⋆ region (st + 4952#64) (stCap - 4952) ⋆
    LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
    td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual
  have hmS0 : (cell64 st rt0 ⋆ cell64 (st + 8#64) pl0 ⋆ cell64 (st + 16#64) ev0 ⋆
      cell64 (st + 24#64) ts0 ⋆ cell64 (st + 32#64) hk0 ⋆ cell64 (st + 40#64) lp0 ⋆
      cell64 (st + 48#64) np0 ⋆ cell64 (st + 56#64) it0 ⋆ cell64 (st + 64#64) in0 ⋆
      cell64 (st + 72#64) ot0 ⋆ cell64 (st + 80#64) ct0 ⋆ cell64 (st + 88#64) nc0 ⋆
      cell64 (st + 96#64) lv0 ⋆ cell64 (st + 104#64) ic0 ⋆ cell64 (st + 112#64) rl0 ⋆
      cell64 (st + 120#64) el0 ⋆ cell64 (st + 128#64) rn0 ⋆
      cell (t := i32) (st + 136#64) nz0 ⋆ cell (t := i32) (st + 140#64) im0 ⋆
      cell (t := i32) (st + 144#64) ik0 ⋆ cell (t := i32) (st + 148#64) hp0 ⋆
      cell (t := i32) (st + 152#64) he0 ⋆ cell (t := i32) (st + 156#64) hl0 ⋆
      cell (t := i32) (st + 160#64) ir0 ⋆ cell (t := i32) (st + 164#64) te0 ⋆
      sfLocalCtxMem (st + 168#64) lh0 ln0 lpL0 ⋆ region (st + 192#64) 16 ⋆
      cell64 (st + 208#64) npi0 ⋆ cell64 (st + 216#64) ni0 ⋆ cell64 (st + 224#64) nii0 ⋆
      cell64 (st + 232#64) mm0 ⋆ cell64 (st + 240#64) mc0 ⋆ cell64 (st + 248#64) nm0 ⋆
      cell64 (st + 256#64) na0 ⋆ cell64 (st + 264#64) tf0 ⋆
      cell64 (st + 4912#64) cs0 ⋆ cell64 (st + 4920#64) ch0 ⋆
      cell64 (st + 4928#64) cm0 ⋆ cell64 (st + 4936#64) cf0 ⋆
      cell (t := i32) (st + 4944#64) ce0 ⋆ cell (t := i32) (st + 4948#64) cp0 ⋆ RestArrs) m16 := by
    dsimp only [RestArrs]; unfold v2IndStHdrMem sfCtxMem at hmLc0
    rw [BitVec.add_assoc st 4912#64 8#64, BitVec.add_assoc st 4912#64 16#64,
      BitVec.add_assoc st 4912#64 24#64, BitVec.add_assoc st 4912#64 32#64,
      BitVec.add_assoc st 4912#64 36#64,
      show (4912#64 : BitVec 64) + 8#64 = 4920#64 by decide,
      show (4912#64 : BitVec 64) + 16#64 = 4928#64 by decide,
      show (4912#64 : BitVec 64) + 24#64 = 4936#64 by decide,
      show (4912#64 : BitVec 64) + 32#64 = 4944#64 by decide,
      show (4912#64 : BitVec 64) + 36#64 = 4948#64 by decide] at hmLc0
    fperm hmLc0
  unfold v2AdInitFields at hInit ⊢
  refine v2Obs_wr64_step (by fperm hmS0) hInit fun m1 hm1 h1 => ?_
  refine v2Obs_wr64_step (by fperm hm1) h1 fun m2 hm2 h2 => ?_
  refine v2Obs_wr64_step (by fperm hm2) h2 fun m3 hm3 h3 => ?_
  obtain ⟨Rp1, hRp1⟩ := hParCells _ m3 (by dsimp only [RestArrs] at hm3; fperm hm3)
  refine v2Obs_rd64_step (by fperm hRp1) h3 fun h3a => ?_
  refine v2Obs_wr64_step (by fperm hm3) h3a fun m4 hm4 h4 => ?_
  obtain ⟨Rp2, hRp2⟩ := hParCells _ m4 (by dsimp only [RestArrs] at hm4; fperm hm4)
  refine v2Obs_rd64_step (by fperm hRp2) h4 fun h4a => ?_
  refine v2Obs_wr64_step (by fperm hm4) h4a fun m5 hm5 h5 => ?_
  refine v2Obs_wr64_step (by fperm hm5) h5 fun m6 hm6 h6 => ?_
  refine v2Obs_wr64_step (by fperm hm6) h6 fun m7 hm7 h7 => ?_
  refine v2Obs_wr64_step (by fperm hm7) h7 fun m8 hm8 h8 => ?_
  have hLh8 : LkLiveHeapInv rt H0 m8 :=
    lkTwoZoneExt_to_liveHeapInv (by dsimp only [RestArrs] at hm8; fperm hm8) hInv0.1.2.2.2.2.2.1
  have hInmRun : v2Call1 Γc "lk_indtype_name" [i64] i64 (itPtr, ())
      (fun v mx => v = indName ∧ mx = m8) m8 :=
    v2Obs_call1_of_has hInm (hInmCell m8 hLh8 _ _ ⟨rfl, rfl⟩)
  refine v2Call1_mono (v2Obs_call1_conj hConj h8 hInmRun) fun inm m9 ⟨h9, hinm, hm9eq⟩ => ?_
  cases hinm; cases hm9eq
  refine v2Obs_wr64_step (by fperm hm8) h9 fun m10 hm10 h10 => ?_
  have hLh10 : LkLiveHeapInv rt H0 m10 :=
    lkTwoZoneExt_to_liveHeapInv (by dsimp only [RestArrs] at hm10; fperm hm10) hInv0.1.2.2.2.2.2.1
  have hItyRun : v2Call1 Γc "lk_indtype_type" [i64] i64 (itPtr, ())
      (fun v mx => v = origTy ∧ mx = m10) m10 :=
    v2Obs_call1_of_has hIty (hItyCell m10 hLh10 _ _ ⟨rfl, rfl⟩)
  refine v2Call1_mono (v2Obs_call1_conj hConj h10 hItyRun) fun oty m11 ⟨h11, hoty, hm11eq⟩ => ?_
  cases hoty; cases hm11eq
  refine v2Obs_wr64_step (by fperm hm10) h11 fun m12 hm12 h12 => ?_
  refine v2Obs_wr64_step (by fperm hm12) h12 fun m13 hm13 h13 => ?_
  refine v2Obs_wr64_step (by fperm hm13) h13 fun m14 hm14 h14 => ?_
  refine v2Obs_wr64_step (by fperm hm14) h14 fun m15 hm15 h15w => ?_
  refine v2Obs_wr64_step (by fperm hm15) h15w fun m16w hm16w h16w => ?_
  refine v2Obs_wr64_step (by fperm hm16w) h16w fun m17 hm17 h17 => ?_
  refine v2Obs_wr64_step (by fperm hm17) h17 fun m18 hm18 h18 => ?_
  refine v2Obs_wr64_step (by fperm hm18) h18 fun m19 hm19 h19 => ?_
  refine v2Obs_wr32_step (by fperm hm19) h19 fun m20 hm20 h20 => ?_
  refine v2Obs_wr32_step (by fperm hm20) h20 fun m21 hm21 h21 => ?_
  refine v2Obs_wr32_step (by fperm hm21) h21 fun m22 hm22 h22 => ?_
  refine v2Obs_wr32_step (by fperm hm22) h22 fun m23 hm23 h23 => ?_
  refine v2Obs_wr32_step (by fperm hm23) h23 fun m24 hm24 h24 => ?_
  refine v2Obs_wr32_step (by fperm hm24) h24 fun m25 hm25 h25 => ?_
  refine v2Obs_wr32_step (by fperm hm25) h25 fun m26 hm26 h26 => ?_
  refine v2Obs_wr32_step (by fperm hm26) h26 fun m27 hm27 h27 => ?_
  unfold v2AdInitTail at h27 ⊢
  refine v2Obs_wr64_step (by fperm hm27) h27 fun m28 hm28 h28 => ?_
  refine v2Obs_wr64_step (by fperm hm28) h28 fun m29 hm29 h29 => ?_
  refine v2Obs_wr64_step (by fperm hm29) h29 fun m30 hm30 h30 => ?_
  refine v2Obs_wr64_step (by fperm hm30) h30 fun m31 hm31 h31 => ?_
  refine v2Obs_wr64_step (by fperm hm31) h31 fun m32 hm32 h32 => ?_
  refine v2Obs_wr64_step (by fperm hm32) h32 fun m33 hm33 h33 => ?_
  refine v2Obs_wr64_step (by fperm hm33) h33 fun m34 hm34 h34 => ?_
  refine v2Obs_wr64_step (by fperm hm34) h34 fun m35 hm35 h35 => ?_
  obtain ⟨Rp3, hRp3⟩ := hParCells _ m35 (by dsimp only [RestArrs] at hm35; fperm hm35)
  refine v2Obs_rd64_step (by fperm hRp3) h35 fun h35a => ?_
  refine v2Obs_wr64_step (by fperm hm35) h35a fun m36 hm36 h36 => ?_
  refine v2Obs_wr64_step (by fperm hm36) h36 fun m37 hm37 h37 => ?_
  refine v2Obs_wr64_step (by fperm hm37) h37 fun m38 hm38 h38 => ?_
  refine v2Obs_wr64_step (by fperm hm38) h38 fun m39 hm39 h39 => ?_
  refine v2Obs_wr32_step (by fperm hm39) h39 fun m40 hm40 h40 => ?_
  refine v2Obs_wr32_step (by fperm hm40) h40 fun m41 hm41 h41 => ?_
  -- Step `lk_lctx_init(st + 168#64, pool)`
  have hLctxRun : v2Call0 Γc "lk_lctx_init" [i64, i64] (st + 168#64, pool, ())
      (fun m42 => (sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ _) m42) m41 :=
    v2Obs_call0_of_has hLctx ⟨lh0, ln0, lpL0, _, by fperm hm41, fun _ hm' => hm'⟩
  refine v2Call_mono (v2Obs_call0_conj hConj h41 hLctxRun) fun _ m42 ⟨h42, hm42⟩ => ?_
  -- Assemble pre-`ngen` invariants and invoke `v2Obs_ngen_init_refine`
  have hst192 : st + 192#64 ≠ 0#64 := by
    intro h0; have : (st + 192#64).toNat = 0 := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
  have hst2352 : st + 2352#64 ≠ 0#64 := by
    intro h0; have : (st + 2352#64).toNat = 0 := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
  have hst2480 : st + 2480#64 ≠ 0#64 := by
    intro h0; have : (st + 2480#64).toNat = 0 := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
  have hst4912 : st + 4912#64 ≠ 0#64 := by
    intro h0; have : (st + 4912#64).toNat = 0 := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
  have hst168 : st + 168#64 ≠ 0#64 := by
    intro h0; have : (st + 168#64).toNat = 0 := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
  have hEnv1 : sfSafeEnvInv (H0, ext1) envRaw ed0 := hEnv0
  have hTc1 : sfSafeTcInv (H0, ext1) stRaw envRaw td0 := hTc0
  have hAr1 : v2EnvRecArityOk (H0, ext1) ed0 := hAr0
  have hEd01 : ∀ mx, ed0.mem (H0, ext0) envRaw mx → ed0.mem (H0, ext1) envRaw mx := fun mx h => by
    unfold LkDecodeEnvData.mem at h ⊢
    by_cases hes : ed0.es = 0#64
    · rw [ite_eq_left hes] at h ⊢; exact h
    · rw [ite_eq_right hes] at h ⊢
      cases htok : ed0.tokEs with
      | none => simp only [htok] at h ⊢
      | some c => simp only [htok] at h ⊢; exact ⟨h.1, ⟨hKeep01 _ _ h.2.1.1, h.2.1.2⟩, h.2.2⟩
  have hTd01 : ∀ mx, td0.mem (H0, ext0) stRaw rt pool envRaw mx →
      td0.mem (H0, ext1) stRaw rt pool envRaw mx := fun _ h =>
    v2_tc_mem_mono_ext (fun q c _ hq => hKeep01 q c hq) h
  let FtailInner := cell64 (st + 24#64) stRaw ⋆ cell64 (st + 32#64) hooks ⋆
    region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual
  let Ftail := v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 add0 seen0 FtailInner
  have hm42_full : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
      td0.mem (H0, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext1) envRaw ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 0#32
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) np ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ region (st + 192#64) 16 ⋆
         cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par0 ⋆
         array64 (st + 2096#64) ta0 ⋆
         v2CtExtraMem st lpsPtr origTy 0#64 0#64 0#64 0#32 0#64
          (cell64 (st + 56#64) itPtr ⋆ cell64 (st + 80#64) ctPtr ⋆ cell64 (st + 88#64) nc ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) 0#32 ⋆
           cell (t := i32) (st + 144#64) 0#32 ⋆ cell (t := i32) (st + 148#64) 0#32 ⋆
           cell (t := i32) (st + 152#64) 0#32 ⋆ cell (t := i32) (st + 156#64) 0#32 ⋆
           cell (t := i32) (st + 160#64) 0#32 ⋆ Ftail))) m42 := by
    have h1 := sep_mono hTd01 (by dsimp only [RestArrs] at hm42; fperm hm42 :
      (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ _) m42)
    have h2 := sep_mono hEd01 (by fperm h1 : (ed0.mem (H0, ext0) envRaw ⋆ _) m42)
    have hScr : (v2ObsRecScratchMem st FtailInner ⋆
        (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
         td0.mem (H0, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext1) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) 0#32 ⋆
         sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) np ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ region (st + 192#64) 16 ⋆
         cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par0 ⋆
         array64 (st + 2096#64) ta0 ⋆ cell64 (st + 40#64) lpsPtr ⋆
         cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) 0#64 ⋆
         cell64 (st + 112#64) 0#64 ⋆ cell64 (st + 128#64) 0#64 ⋆
         cell (t := i32) (st + 136#64) 0#32 ⋆ cell64 (st + 208#64) 0#64 ⋆
         cell64 (st + 56#64) itPtr ⋆ cell64 (st + 80#64) ctPtr ⋆ cell64 (st + 88#64) nc ⋆
         cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) 0#32 ⋆
         cell (t := i32) (st + 144#64) 0#32 ⋆ cell (t := i32) (st + 148#64) 0#32 ⋆
         cell (t := i32) (st + 152#64) 0#32 ⋆ cell (t := i32) (st + 156#64) 0#32 ⋆
         cell (t := i32) (st + 160#64) 0#32 ⋆
         cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆
         cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆
         cell64 (st + 256#64) 0#64 ⋆ cell64 (st + 264#64) 0#64 ⋆
         array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
         array64 (st + 1040#64) add0 ⋆ array64 (st + 1584#64) seen0)) m42 := by
      refine sep_mono (fun _ ha => ⟨ti0, ui0, bu0, uv0, vv0, xs0, ra0,
        htiL, huiL, hbuL, huvL, hvvL, hxsL, hraL, ha⟩) ?_
      dsimp only [FtailInner]; unfold sfCtxMem
      rw [BitVec.add_assoc st 4912#64 8#64, BitVec.add_assoc st 4912#64 16#64,
        BitVec.add_assoc st 4912#64 24#64, BitVec.add_assoc st 4912#64 32#64,
        BitVec.add_assoc st 4912#64 36#64,
        show (4912#64 : BitVec 64) + 8#64 = 4920#64 by decide,
        show (4912#64 : BitVec 64) + 16#64 = 4928#64 by decide,
        show (4912#64 : BitVec 64) + 24#64 = 4936#64 by decide,
        show (4912#64 : BitVec 64) + 32#64 = 4944#64 by decide,
        show (4912#64 : BitVec 64) + 36#64 = 4948#64 by decide]
      fperm h2
    unfold v2IndTcOuterMem v2CtExtraMem; dsimp only [Ftail]; unfold v2ObsStage36TailMem
    fperm hScr
  have hInv0Swap : v2HeapInv H0 (bagAdd ed0.bag (bagAdd td0.bag R0)) := by
    have hEq : bagAdd ed0.bag (bagAdd td0.bag R0) = bagAdd td0.bag (bagAdd ed0.bag R0) := by
      funext q; dsimp only [bagAdd]; omega
    rwa [hEq]
  have hm16_ext1 : ∃ F16, (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
      ed0.mem (H0, ext1) envRaw ⋆ F16) m16 := by
    have h1 := sep_mono hEd01 (by fperm hm16 : (ed0.mem (H0, ext0) envRaw ⋆ _) m16)
    exact ⟨_, by fperm h1⟩
  obtain ⟨F16Al, hF16Al⟩ := hm16_ext1
  have hAl42 : V2IndObsEnvTableAligned m42 ed0 lkenv :=
    v2Obs_envTableAligned_of_subHeap hEnv1 (fun _ o _ ho => ⟨o, ho, rfl, rfl, rfl, rfl⟩)
      hInv0Swap hInv0Swap hF16Al (by fperm hm42_full) hAl16
  have hSp1 : v2ExtFramedSplit ext1 0#64 stRaw envRaw ed0 td0
      (v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 0#32
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) np ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ region (st + 192#64) 16 ⋆
         cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par0 ⋆
         array64 (st + 2096#64) ta0 ⋆
         v2CtExtraMem st lpsPtr origTy 0#64 0#64 0#64 0#32 0#64
          (cell64 (st + 56#64) itPtr ⋆ cell64 (st + 80#64) ctPtr ⋆ cell64 (st + 88#64) nc ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) 0#32 ⋆
           cell (t := i32) (st + 144#64) 0#32 ⋆ cell (t := i32) (st + 148#64) 0#32 ⋆
           cell (t := i32) (st + 152#64) 0#32 ⋆ cell (t := i32) (st + 156#64) 0#32 ⋆
           cell (t := i32) (st + 160#64) 0#32 ⋆ Ftail))) := by
    intro q c hq
    by_cases hqs : q = st
    · subst hqs; refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx => ?_))))
      have hmx' : ∃ R, (cell64 q rt ⋆ R) mx := ⟨_, by unfold v2IndTcOuterMem at hmx; fperm hmx⟩
      obtain ⟨_, hmx'⟩ := hmx'
      exact sep_mem_of_left hmx' (fun _ => v2Obs_cell64_mem_base)
    · have hq0 : ext0 q = some c := by
        simp only [ext1, AllocMap.insert, hqs, ↓reduceIte] at hq; exact hq
      rcases hSp0 q c hq0 with h | h | h | h | h | hF
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx => ?_))))
        have hmx1 : ∃ R, (v2ObsRecScratchMem st FtailInner ⋆ R) mx :=
          ⟨_, by unfold v2IndTcOuterMem v2CtExtraMem at hmx; dsimp only [Ftail] at hmx
                 unfold v2ObsStage36TailMem at hmx; fperm hmx⟩
        obtain ⟨_, hmx1⟩ := hmx1
        obtain ⟨mS, mR, huS, hdS, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hmS⟩, hmR⟩ :=
          sep_iff.mp hmx1
        have hmx' : ∃ R, (Eq mF_actual ⋆ R) mx :=
          ⟨_, by have h2 := sep_iff.mpr ⟨mS, mR, huS, hdS, hmS, hmR⟩
                 dsimp only [FtailInner] at h2; fperm h2⟩
        obtain ⟨_, hmx'⟩ := hmx'
        exact sep_mem_of_left hmx' (fun _ h => hF _ h)
  have hFr1 : LkExtFramed ext1
      (td0.mem (H0, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext1) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 0#32
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) np ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ region (st + 192#64) 16 ⋆
         cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par0 ⋆
         array64 (st + 2096#64) ta0 ⋆
         v2CtExtraMem st lpsPtr origTy 0#64 0#64 0#64 0#32 0#64
          (cell64 (st + 56#64) itPtr ⋆ cell64 (st + 80#64) ctPtr ⋆ cell64 (st + 88#64) nc ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) 0#32 ⋆
           cell (t := i32) (st + 144#64) 0#32 ⋆ cell (t := i32) (st + 148#64) 0#32 ⋆
           cell (t := i32) (st + 152#64) 0#32 ⋆ cell (t := i32) (st + 156#64) 0#32 ⋆
           cell (t := i32) (st + 160#64) 0#32 ⋆ Ftail))) :=
    v2ExtFramed_of_split hSp1
  have hNgenStep := v2Obs_call1_strengthen
    (P := fun r m43 => r ≠ 0#32 → V2IndObsSt0 env lkenv rt pool st lps lkIt m43) h42 (fun Q0 hq =>
    v2Obs_ngen_init_refine hConj hNgen hLpsNd hPiSort hst192 hst2352 hst2480 hnpLe hncEq hncLe
      hparL htaL hseenL haddL hidxL hminL hrtNe hst4912 hst168 hEnv1 hTc1 hAr1 hNg0
      hLps0 hLpsR0 hIndT0 hIndTR0 hIndNm0 hIndNmR0 hOrig0 hOrigR0 hCtors0 hCtorsR0
      hInv0 hSp1 hFr1 hm42_full hAl42 hHook hq)
  refine v2Call1_mono hNgenStep fun ok m43 ⟨h43, hSt0Of⟩ => ?_
  refine v2Obs_if_mono h43
    (fun _ h => v2Call_mono h fun _ _ h' => v2Call_mono h' fun _ _ h'' =>
      v2Obs_retErr_nonzero h15 h'')
    (fun hne h => hPipeExt m43 (hSt0Of hne) h)

/-- Pure-`Prop` L1 + header callee bundle needed to walk all 19 header steps of
`v2AdAddInductiveSpec` without any unguarded `v2IndHeaderObs` hypothesis. -/
@[expose] def V2IndObsHeaderCallees (Γc : Env) : Prop :=
  v2ObsEnvPostMono Γc ∧ v2ObsEnvConj Γc ∧
  Γc.Has "lk_is_scalar" lkIsScalarSpec ∧
  Γc.Has "lk_decl_kind" lkObjTagSpec ∧
  Γc.Has "lk_decl_is_unsafe_induct" lkDeclIsUnsafeInductSpec ∧
  Γc.Has "lk_decl_induct_nparams" (lkFieldGetSpec 1) ∧
  Γc.Has "lk_decl_induct_types" (lkFieldGetSpec 2) ∧
  Γc.Has "lk_decl_induct_lparams" (lkFieldGetSpec 0) ∧
  Γc.Has "lk_ctor_get" lkCtorGetSpec ∧
  Γc.Has "lk_v2_ind_check_dup_lparams" lkV2IndCheckDupLparamsSpec ∧
  Γc.Has "lk_indtype_ctors" (lkFieldGetSpec 2) ∧
  Γc.Has "lk_list_len" lkListLenSpec ∧
  Γc.Has "lk_indtype_name" (lkFieldGetSpec 0) ∧
  Γc.Has "lk_indtype_type" (lkFieldGetSpec 1) ∧
  Γc.Has "c0_mheap_malloc" c0MheapMallocSpec ∧
  Γc.Has "lk_lctx_init" sfLctxInitSpec ∧
  Γc.Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec

/-- **Full 19-Step Compiled Header Walk with Exact `declV` Match (`v2Obs_header_walk_decl`)**:
starting ONLY from `V2IndObsEntryInv` (ZERO `v2IndHeaderObs`!) and `V2IndObsHeaderCallees Γc`,
walks ALL 19 header/init steps of `v2AdAddInductiveSpec` (closing all 13 early-exit error paths
automatically), proves `∃ np, declV = .inductDecl lps np [lkIt] false`, `lps.Nodup`, and
`V2IndObsSt0 env lkenv rt pool st lps lkIt m43`, handing control directly to `hPipeExt`! -/
theorem v2Obs_header_walk_decl {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {tcCtx rt pool envRaw decl outErr : BitVec 64} {declV : LkDecl}
    {m : Mem 64} {Q : Post [i32]} {PRes : Prop}
    (hCal : V2IndObsHeaderCallees Γc)
    (hEntry : V2IndObsEntryInv env lkenv tcCtx rt pool envRaw decl outErr declV m)
    (hPipeExt : ∀ (st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType) (m43 : Mem 64),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      lps.Nodup → V2IndObsSt0 env lkenv rt pool st lps lkIt m43 →
      v2AdPipeline Γc st rt envRaw outErr Q m43 →
      v2AdPipeline Γc st rt envRaw outErr
        (fun r m' => Q r m' ∧ (r.1 = 0#32 → PRes)) m43)
    (hPre : v2AdAddInductiveSpec Γc (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q
      (fun _ _ _ _ => False)) :
    v2AdAddInductiveSpec Γc (tcCtx, rt, pool, envRaw, decl, outErr, ()) m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 → PRes)) (fun _ _ _ _ => False) := by
  obtain ⟨hMono, hConj, hScal, hDk, hUn, hNp, hTys, hLps, hGet, hDup, hCt, hLen,
    hInm, hIty, hMal, hLctx, hNgen⟩ := hCal
  obtain ⟨stRaw, hooks, mrdP, fuelP, errP, padP, oe0, H0, ext0, ed0, td0, R0, F,
    hrtNe, htcNe, henvNe, hstRawNe, hdeclNe, hEnv0, hTc0, hAr0, hNg0, hLh0, hPair0,
    hDecl0, hDeclR0, hInv0, hSp0, hFr0, hm0, hAl0, hHook0⟩ := hEntry
  have h13 : (13#32 : BitVec 32) ≠ 0#32 := by decide
  have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
  unfold v2AdAddInductiveSpec at hPre ⊢; dsimp only at hPre ⊢
  refine v2Obs_if_mono hPre (fun _ h => v2Obs_retErr_nonzero h13 h) (fun _ h0 => ?_)
  obtain ⟨mZ0, mF_actual, hu0, hd0, hmZ0, hmFCall⟩ := sep_iff.mp (by fperm hm0 :
    ((LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
      td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw) ⋆
     (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F)) m)
  have hm0' : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
      td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual) m := by
    have h1 := sep_iff.mpr ⟨mZ0, mF_actual, hu0, hd0, hmZ0, rfl⟩; fperm h1
  have hSp0' : v2ExtFramedSplit ext0 0#64 stRaw envRaw ed0 td0 (Eq mF_actual) := fun q c hq => by
    rcases hSp0 q c hq with h | h | h | h | h | hF
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx => hF mx (hmx ▸ hmFCall)))))
  -- Step 1: `lk_is_scalar(decl)`
  have hScalD : v2Call1 Γc "lk_is_scalar" [i64] i32 (decl, ())
      (fun scD m1 => scD = (if isTaggedScalar decl then 1#32 else 0#32) ∧ m1 = m) m :=
    v2Obs_call1_of_has hScal ⟨rfl, rfl⟩
  refine v2Call1_mono (v2Obs_call1_conj hConj h0 hScalD) fun scD m1 ⟨h1, hscD, hm1⟩ => ?_
  cases hm1
  refine v2Obs_if_mono h1 (fun _ h => v2Obs_retErr_nonzero h13 h) (fun hsc0 h1 => ?_)
  cases declV with
  | quotDecl =>
    have hsc1 : isTaggedScalar decl = true := by rw [hDecl0]; decide
    simp only [hsc1, ↓reduceIte] at hscD; exact False.elim (hsc0 (hscD ▸ by decide))
  | axDecl v | defnDecl v | thmDecl v | opaqueDecl v | mutualDefnDecl v =>
    have hTagNot6 : ∃ tg : BitVec 32, tg ≠ 6#32 ∧
        v2Call1 Γc "lk_decl_kind" [i64] i32 (decl, ()) (fun dk m2 => dk = tg ∧ m2 = m) m := by
      rcases hDecl0 with ⟨_, hc, _⟩
      obtain ⟨hdr, Fh, htg, _, _, hmh⟩ := liveCtor_sep hLh0 hc
      refine ⟨BitVec.setWidth 32 hdr.tag, fun he => by
          have := congrArg BitVec.toNat he; simp [htg] at this,
        v2Obs_call1_of_has hDk (by
          dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hc.2.1]; decide)]
          exact ⟨hdr, _, by fperm hmh, rfl, rfl⟩)⟩
    obtain ⟨tg, htgNe, hDkRun⟩ := hTagNot6
    refine v2Call1_mono (v2Obs_call1_conj hConj h1 hDkRun) fun dk m2 ⟨h2, hdk, hm2⟩ => ?_
    cases hm2; subst hdk
    exact v2Obs_if_mono h2 (fun _ h => v2Obs_retErr_nonzero h13 h)
      (fun hne => False.elim (hne htgNe))
  | inductDecl lps np tys isUnsafe =>
    rcases hDecl0 with ⟨lpPtr, npPtr, tpPtr, hcD, hLps0, hNp0, hTys0⟩
    have ⟨eLp, _, hLpCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcD (k := 0) (by simp) (by simp)
    have ⟨_, _, hNpCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcD (k := 1) (by simp) (by simp)
    have ⟨eTp, _, hTpCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcD (k := 2) (by simp) (by simp)
    have hLpsR0 : HeapReach H0 (rcSupp R0) lpPtr := TwoZoneReach.step hDeclR0 eLp
    have hTpR0 : HeapReach H0 (rcSupp R0) tpPtr := TwoZoneReach.step hDeclR0 eTp
    -- Step 2: `lk_decl_kind(decl) = 6`
    obtain ⟨hdrD, FhD, htgD, _, _, hmhD⟩ := liveCtor_sep hLh0 hcD
    have hDkRun : v2Call1 Γc "lk_decl_kind" [i64] i32 (decl, ())
        (fun dk m2 => dk = 6#32 ∧ m2 = m) m :=
      v2Obs_call1_of_has hDk (by
        dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcD.2.1]; decide)]
        exact ⟨hdrD, _, by fperm hmhD, BitVec.eq_of_toNat_eq (by simp [htgD]), rfl⟩)
    refine v2Call1_mono (v2Obs_call1_conj hConj h1 hDkRun) fun dk m2 ⟨h2, _, hm2⟩ => ?_
    cases hm2
    refine v2Obs_if_mono h2 (fun _ h => v2Obs_retErr_nonzero h13 h) fun _ h2 => ?_
    -- Step 3: `lk_decl_is_unsafe_induct(decl)`
    have htag6 : hdrD.tag = 6#8 := BitVec.eq_of_toNat_eq (by simpa using htgD)
    have hscU8 : ∃ Ru, (bytes (decl + 32#64) [if isUnsafe then 1 else 0] ⋆ Ru) m := by
      have h32 : BitVec.ofNat 64 (8 + [lpPtr, npPtr, tpPtr].length * 8) = 32#64 := rfl
      rw [h32] at hmhD; exact ⟨_, by fperm hmhD⟩
    obtain ⟨RuU8, hRuU8⟩ := hscU8
    have hUnRun : v2Call1 Γc "lk_decl_is_unsafe_induct" [i64] i32 (decl, ())
        (fun iu m3 => iu = (if isUnsafe then 1#32 else 0#32) ∧ m3 = m) m :=
      v2Obs_call1_of_has hUn (by
        refine ⟨hcD.2.1, hdrD, _, by fperm hmhD, ?_⟩
        rw [ite_eq_left htag6]
        refine ⟨if isUnsafe then 1#8 else 0#8, RuU8, ?_, ?_, rfl⟩
        · cases isUnsafe <;> exact hRuU8
        · cases isUnsafe <;> decide)
    refine v2Call1_mono (v2Obs_call1_conj hConj h2 hUnRun) fun iu m3 ⟨h3, hiu, hm3⟩ => ?_
    cases hm3
    refine v2Obs_if_mono h3 (fun _ h => v2Obs_retErr_nonzero h13 h) fun hiu0 h3 => ?_
    have hSafeFalse : isUnsafe = false := by
      cases isUnsafe; rfl; simp only [↓reduceIte] at hiu; exact False.elim (hiu0 (hiu ▸ by decide))
    subst hSafeFalse
    -- Step 4: `lk_decl_induct_nparams(decl)` + `lk_is_scalar(npb)`
    have hNpRun : v2Call1 Γc "lk_decl_induct_nparams" [i64] i64 (decl, ())
        (fun npb m4 => npb = npPtr ∧ m4 = m) m :=
      v2Obs_call1_of_has hNp (hNpCell m hLh0 _ _ ⟨rfl, rfl⟩)
    refine v2Call1_mono (v2Obs_call1_conj hConj h3 hNpRun) fun npb m4 ⟨h4, hnpb, hm4⟩ => ?_
    cases hnpb; cases hm4
    have hScNp : v2Call1 Γc "lk_is_scalar" [i64] i32 (npPtr, ())
        (fun scN m5 => scN = (if isTaggedScalar npPtr then 1#32 else 0#32) ∧ m5 = m) m :=
      v2Obs_call1_of_has hScal ⟨rfl, rfl⟩
    refine v2Call1_mono (v2Obs_call1_conj hConj h4 hScNp) fun scN m5 ⟨h5, hscN, hm5⟩ => ?_
    cases hm5
    refine v2Obs_if_mono h5 (fun _ h => v2Obs_retErr_nonzero h13 h) fun hscNne h5 => ?_
    have hNpSc : isTaggedScalar npPtr = true := by
      cases hs : isTaggedScalar npPtr
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hscN; exact False.elim (hscNne hscN)
      · rfl
    have hNpShift : (npPtr >>> 1).toNat = np := by
      rcases hNp0 with (⟨hlt, rfl⟩ | ⟨_, e, _, _, _, _, _, he, _⟩) | ⟨_, _, hns, _⟩
      · unfold lkMaxSmallNat at hlt
        have h1 : lkBox (BitVec.ofNat 64 np) = BitVec.ofNat 64 (2 * np + 1) := by
          unfold lkBox
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          cases i with
          | zero =>
            simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
              show (0 : Nat) < 64 by omega, decide_true, Bool.true_and, Nat.testBit_zero]
            simp [show (2 * np + 1) % 2 = 1 by omega]
          | succ j =>
            have hj1 : (1#64 : BitVec 64).getLsbD (j + 1) = false := by
              simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
            simp only [BitVec.getLsbD_or, hj1, Bool.or_false, BitVec.getLsbD_shiftLeft,
              BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
              show ¬ (j + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel,
              show j < 64 by omega, Nat.testBit_succ]
            simp [show (2 * np + 1) / 2 = np by omega]
        rw [h1, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 2 * np + 1 < 2 ^ 64)]
        omega
      · have hns := (hInv0.1.1 npPtr e he).2
        rw [hns] at hNpSc; cases hNpSc
      · rw [hns] at hNpSc; cases hNpSc
    -- Step 5: `lk_decl_induct_types(decl)` + `np ≤ 16`
    have hTysRun : v2Call1 Γc "lk_decl_induct_types" [i64] i64 (decl, ())
        (fun tysP m6 => tysP = tpPtr ∧ m6 = m) m :=
      v2Obs_call1_of_has hTys (hTpCell m hLh0 _ _ ⟨rfl, rfl⟩)
    refine v2Call1_mono (v2Obs_call1_conj hConj h5 hTysRun) fun tysP m6 ⟨h6, htysP, hm6⟩ => ?_
    cases htysP; cases hm6
    refine v2Obs_if_mono h6 (fun _ h => v2Obs_retErr_nonzero h13 h) fun hnpUlt h6 => ?_
    have hnpLe : (npPtr >>> 1).toNat ≤ 16 := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hnpUlt; omega
    -- Step 6: `lk_is_scalar(tpPtr)` + singleton check `tys = [lkIt]`
    have hScTp : v2Call1 Γc "lk_is_scalar" [i64] i32 (tpPtr, ())
        (fun scT m7 => scT = (if isTaggedScalar tpPtr then 1#32 else 0#32) ∧ m7 = m) m :=
      v2Obs_call1_of_has hScal ⟨rfl, rfl⟩
    refine v2Call1_mono (v2Obs_call1_conj hConj h6 hScTp) fun scT m7 ⟨h7, hscT, hm7⟩ => ?_
    cases hm7
    refine v2Obs_if_mono h7 (fun _ h => v2Obs_retErr_nonzero h13 h) fun hscT0 h7 => ?_
    cases tys with
    | nil =>
      subst hTys0
      have h1sc : isTaggedScalar 1#64 = true := by decide
      simp only [h1sc, ↓reduceIte] at hscT; exact False.elim (hscT0 (hscT ▸ by decide))
    | cons lkIt restTys =>
      rcases hTys0 with ⟨itPtr, tpTail, hcTp, hIndT0, hRestTys⟩
      have ⟨eIt, _, _, hTpGet0⟩ := v2_ctor_obj_cell64 (rt := rt) hcTp (k := 0) (by simp) (by simp)
      have ⟨_, _, _, hTpGet1⟩ := v2_ctor_obj_cell64 (rt := rt) hcTp (k := 1) (by simp) (by simp)
      have hIndTR0 : HeapReach H0 (rcSupp R0) itPtr := TwoZoneReach.step hTpR0 eIt
      have hTlRun : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tpPtr, 1#32, ())
          (fun tl m8 => tl = tpTail ∧ m8 = m) m :=
        v2Obs_call1_of_has hGet (hTpGet1 (by decide) m hLh0 _ _ ⟨rfl, rfl⟩)
      refine v2Call1_mono (v2Obs_call1_conj hConj h7 hTlRun) fun tl m8 ⟨h8, htl, hm8⟩ => ?_
      cases htl; cases hm8
      have hScTl : v2Call1 Γc "lk_is_scalar" [i64] i32 (tpTail, ())
          (fun scTl m9 => scTl = (if isTaggedScalar tpTail then 1#32 else 0#32) ∧ m9 = m) m :=
        v2Obs_call1_of_has hScal ⟨rfl, rfl⟩
      refine v2Call1_mono (v2Obs_call1_conj hConj h8 hScTl) fun scTl m9 ⟨h9, hscTl, hm9⟩ => ?_
      cases hm9
      refine v2Obs_if_mono h9 (fun _ h => v2Obs_retErr_nonzero h13 h) fun hscTlNe h9 => ?_
      cases restTys with
      | cons _ _ =>
        rcases hRestTys with ⟨_, _, hcT2, _, _⟩
        simp only [hcT2.2.1, Bool.false_eq_true, ↓reduceIte] at hscTl
        exact False.elim (hscTlNe hscTl)
      | nil =>
        -- Step 7: `lk_decl_induct_lparams(decl)` + `lk_v2_ind_check_dup_lparams(pool, lpPtr)`
        have hLpRun : v2Call1 Γc "lk_decl_induct_lparams" [i64] i64 (decl, ())
            (fun lpsP m10 => lpsP = lpPtr ∧ m10 = m) m :=
          v2Obs_call1_of_has hLps (hLpCell m hLh0 _ _ ⟨rfl, rfl⟩)
        refine v2Call1_mono (v2Obs_call1_conj hConj h9 hLpRun) fun lpsP m10 ⟨h10, hlpsP, hm10⟩ => ?_
        cases hlpsP; cases hm10
        have hDupRef := v2Obs_call1_strengthen
          (P := fun r m11 => m11 = m ∧ (r = 0#32 → lps.Nodup)) h10 (fun Q0 hq =>
          v2Obs_check_dup_lparams_refine hConj hMono hDup hLh0 hPair0 hLps0 hq)
        refine v2Call1_mono hDupRef fun drc m11 ⟨h11, hm11, hDupOk⟩ => ?_
        cases hm11
        refine v2Obs_if_mono h11 (fun hdrc h => v2Obs_retErr_nonzero hdrc h) fun hdrc0 h11 => ?_
        have hLpsNd : lps.Nodup := hDupOk (Classical.not_not.mp hdrc0)
        -- Step 8: `it = lk_ctor_get(tpPtr, 0)`, `ct = lk_indtype_ctors(it)`, `nc = lk_list_len(ct)`
        have hItRun : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tpPtr, 0#32, ())
            (fun it m12 => it = itPtr ∧ m12 = m) m :=
          v2Obs_call1_of_has hGet (hTpGet0 (by decide) m hLh0 _ _ ⟨rfl, rfl⟩)
        refine v2Call1_mono (v2Obs_call1_conj hConj h11 hItRun) fun it m12 ⟨h12, hit, hm12⟩ => ?_
        cases hit; cases hm12
        have hIndT_copy := hIndT0
        rcases hIndT0 with ⟨indName, origTy, ctPtr, hcInd, hIndNm0, hOrig0, hCtors0⟩
        have ⟨_, _, hCtCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcInd (k := 2) (by simp) (by simp)
        have hCtRun : v2Call1 Γc "lk_indtype_ctors" [i64] i64 (itPtr, ())
            (fun ct m13 => ct = ctPtr ∧ m13 = m) m :=
          v2Obs_call1_of_has hCt (hCtCell m hLh0 _ _ ⟨rfl, rfl⟩)
        refine v2Call1_mono (v2Obs_call1_conj hConj h12 hCtRun) fun ct m13 ⟨h13c, hct, hm13⟩ => ?_
        cases hct; cases hm13
        have hCtLt : lkIt.ctors.length < 2 ^ 64 := v2Obs_listRealizes_len_lt hCtors0
        have hLenRun : v2Call1 Γc "lk_list_len" [i64] i64 (ctPtr, ())
            (fun nc m14 => nc = BitVec.ofNat 64 lkIt.ctors.length ∧ m14 = m) m :=
          v2Obs_call1_of_has hLen
            ⟨LkConstructor, fun _ _ => True, lkIt.ctors, hCtLt,
             v2Obs_listRealizes_to_memAt hLh0 hCtors0, rfl, rfl⟩
        refine v2Call1_mono (v2Obs_call1_conj hConj h13c hLenRun) fun nc m14 ⟨h14, hnc, hm14⟩ => ?_
        cases hnc; cases hm14
        refine v2Obs_if_mono h14 (fun _ h => v2Obs_retErr_nonzero h13 h) fun hncUlt h14 => ?_
        have hncLe : lkIt.ctors.length ≤ 64 := by
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hCtLt] at hncUlt; omega
        have hncEq : (BitVec.ofNat 64 lkIt.ctors.length).toNat = lkIt.ctors.length := by
          simp [Nat.mod_eq_of_lt hCtLt]
        -- Step 9: `v2Rd64 tcCtx` (`pst = stRaw ≠ 0#64`)
        have hmCtx : ∃ RCtx, (cell64 tcCtx stRaw ⋆ RCtx) m := by
          unfold sfCtxMem at hmFCall
          have h := sep_iff.mpr ⟨mZ0, mF_actual, hu0, hd0, hmZ0, hmFCall⟩
          exact ⟨_, by fperm h⟩
        obtain ⟨_, hmCtx⟩ := hmCtx
        refine v2Obs_rd64_step hmCtx h14 fun h15' => ?_
        refine v2Obs_if_mono h15' (fun _ h => v2Obs_retErr_nonzero h13 h) fun _ h15' => ?_
        -- Step 10: `c0_mheap_malloc(rt, 4952#64)`
        let FM := td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual
        have hm0M : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ FM) m := by
          dsimp only [FM]; fperm hm0'
        have hMalRun : v2Call1 Γc "c0_mheap_malloc" [i64, i64] i64 (rt, 4952#64, ())
            (fun st m16 => (st = 0#64 ∧ (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
                td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆
                Eq mF_actual) m16) ∨
              (∃ stCap, st ≠ 0#64 ∧ 4952 ≤ stCap ∧ st.toNat + stCap < 2 ^ 64 ∧ ext0 st = none ∧
                (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆ region st stCap ⋆
                 td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆
                 Eq mF_actual) m16)) m :=
          v2Obs_call1_of_has hMal (lkTwoZoneExt_malloc_buf hm0M fun p mx hres => by
            rcases hres with ⟨h0p, h0m⟩ | ⟨cap, hne, _, hsz, _, _, _, hfit, hnone, _, hmx⟩
            · exact Or.inl ⟨h0p, by dsimp only [FM] at h0m; fperm h0m⟩
            · exact Or.inr ⟨cap, hne, hsz, hfit, hnone, by dsimp only [FM] at hmx; fperm hmx⟩)
        refine v2Call1_mono (v2Obs_call1_conj hConj h15' hMalRun) fun st m16 ⟨h16, hmal⟩ => ?_
        refine v2Obs_if_mono h16 (fun _ h => v2Obs_retErr_nonzero h15 h) fun hstNe h16 => ?_
        rcases hmal with ⟨h0, _⟩ | ⟨stCap, _, hcap4952, hstFit, hstNone, hm16⟩
        · exact False.elim (hstNe h0)
        · have hInv0Swap : v2HeapInv H0 (bagAdd ed0.bag (bagAdd td0.bag R0)) := by
            have hEq : bagAdd ed0.bag (bagAdd td0.bag R0) = bagAdd td0.bag (bagAdd ed0.bag R0) := by
              funext q; dsimp only [bagAdd]; omega
            rwa [hEq]
          have hEdIns : ∀ mx, ed0.mem (H0, ext0) envRaw mx →
              ed0.mem (H0, ext0.insert st stCap) envRaw mx := fun mx h => by
            unfold LkDecodeEnvData.mem at h ⊢
            by_cases hes : ed0.es = 0#64
            · rw [ite_eq_left hes] at h ⊢; exact h
            · rw [ite_eq_right hes] at h ⊢
              cases htok : ed0.tokEs with
              | none => simp only [htok] at h ⊢
              | some c =>
                simp only [htok] at h ⊢
                have hne : ed0.es ≠ st := fun he => by
                  have hr : ext0 ed0.es = some c := h.2.1.1
                  rw [he, hstNone] at hr; cases hr
                exact ⟨h.1, ⟨by simp only [AllocMap.insert, hne, ↓reduceIte]; exact h.2.1.1,
                  h.2.1.2⟩, h.2.2⟩
          have hm16Al : ∃ F16, (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
              ed0.mem (H0, ext0.insert st stCap) envRaw ⋆ F16) m16 := by
            have h1 := sep_mono hEdIns (by fperm hm16 : (ed0.mem (H0, ext0) envRaw ⋆ _) m16)
            exact ⟨_, by fperm h1⟩
          obtain ⟨_, hm16Al⟩ := hm16Al
          have hAl16 : V2IndObsEnvTableAligned m16 ed0 lkenv :=
            v2Obs_envTableAligned_of_subHeap hEnv0 (fun _ o _ ho => ⟨o, ho, rfl, rfl, rfl, rfl⟩)
              hInv0Swap hInv0Swap (by fperm hm0) hm16Al hAl0
          have hHook : V2IndObsHookGuard env lkenv lps (npPtr >>> 1).toNat lkIt := by
            rw [hNpShift]; exact (hHook0 lps np lkIt rfl).1
          have hPiSort : v2ObsIsPiSort lkIt.type = true := (hHook0 lps np lkIt rfl).2
          exact v2Obs_header_init_walk hConj hInm hIty hLctx hNgen
            hrtNe hstNe hcap4952 hstFit hstNone hnpLe hLpsNd hncEq hncLe
            hEnv0 hTc0 hAr0 hNg0 hInv0 hLps0 hLpsR0 hIndT_copy hIndTR0 hcInd hIndNm0 hOrig0 hCtors0
            hmFCall hSp0' hAl16 hHook hPiSort hm16
            (fun m43 hSt0 hp => hPipeExt st lps lkIt m43 ⟨np, rfl⟩ hLpsNd hSt0 hp)
            h16

/-- **Full 19-Step Compiled Header Walk (`v2Obs_header_walk`)**:
backwards-compatible wrapper around `v2Obs_header_walk_decl`. -/
theorem v2Obs_header_walk {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {tcCtx rt pool envRaw decl outErr : BitVec 64} {declV : LkDecl}
    {m : Mem 64} {Q : Post [i32]} {PRes : Prop}
    (hCal : V2IndObsHeaderCallees Γc)
    (hEntry : V2IndObsEntryInv env lkenv tcCtx rt pool envRaw decl outErr declV m)
    (hPipeExt : ∀ (st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType) (m43 : Mem 64),
      lps.Nodup → V2IndObsSt0 env lkenv rt pool st lps lkIt m43 →
      v2AdPipeline Γc st rt envRaw outErr Q m43 →
      v2AdPipeline Γc st rt envRaw outErr
        (fun r m' => Q r m' ∧ (r.1 = 0#32 → PRes)) m43)
    (hPre : v2AdAddInductiveSpec Γc (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q
      (fun _ _ _ _ => False)) :
    v2AdAddInductiveSpec Γc (tcCtx, rt, pool, envRaw, decl, outErr, ()) m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 → PRes)) (fun _ _ _ _ => False) :=
  v2Obs_header_walk_decl hCal hEntry
    (fun st lps lkIt m43 _ hNd hSt0 hp => hPipeExt st lps lkIt m43 hNd hSt0 hp) hPre

/-- **End-to-End Compiled `lk_sf_v2_ad_add_inductive` Extraction from `V2IndObsEntryInv` +
`v2IndStagesObs` (ZERO `v2IndHeaderObs`!)**:
plugs `v2Obs_header_walk` directly into `UnivV2SimpleIndExtractTop.v2AdPipeline_extract` and
`sfV2IndCanonΓ_has_ad_add_inductive_canon` over `sfV2IndCanonPreEnv`. -/
theorem v2Obs_ad_add_inductive_of_stages_canon.{u}
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env} {ro : RoState}
    {InBound : Nat → Prop} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {tcCtx rt pool envRaw decl outErr : BitVec 64} {declV : LkDecl}
    {St1 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Mem 64 → Prop}
    {St2 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Mem 64 → Prop}
    {St3 St4 St5 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      List VInductCtor → (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
      Mem 64 → Prop}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hFresh : EnvFreshAligned lkenv env)
    (hCal : V2IndObsHeaderCallees (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
    (hStages : v2IndStagesObs InBound budSub env lkenv
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      (V2IndObsSt0 env lkenv rt pool) St1 St2 St3 St4 St5)
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hEntry : V2IndObsEntryInv env lkenv tcCtx rt pool envRaw decl outErr declV m)
    (hPre : v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q (fun _ _ _ _ => False)) :
    sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
      [i64, i64, i64, i64, i64, i64] [i32] (tcCtx, rt, pool, envRaw, decl, outErr, ()) m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{u} InBound budSub bud env oc vd okInd lkenv')) X :=
  sfV2IndCanonΓ_has_ad_add_inductive_canon L1Mod L2PlainMod semL2Plain ro
    (tcCtx, rt, pool, envRaw, decl, outErr, ()) m _ X
    (v2Obs_header_walk hCal hEntry
      (fun _ _ _ _ hNd hSt0 hPipe =>
        v2AdPipeline_extract.{u} htr hFresh hNd hStages hSt0 hPipe) hPre)

end

#assert_std3 v2Obs_call1_of_has
#assert_std3 v2Obs_call0_of_has
#assert_std3 v2Obs_call1_strengthen
#assert_std3 v2Obs_call1_conj
#assert_std3 v2Obs_call0_conj
#assert_std3 v2Obs_if_mono
#assert_std3 v2Obs_cell_eq_of_sep
#assert_std3 v2Obs_rd64_step
#assert_std3 v2Obs_wr64_step
#assert_std3 v2Obs_wr32_step
#assert_std3 v2Obs_retErr_nonzero
#assert_std3 sfV2IndPreEnv_has_check_dup_lparams
#assert_std3 v2Obs_check_dup_lparams_refine
#assert_std3 v2Obs_upNameAt_of_twoZone
#assert_std3 v2Obs_envTableAligned_of_subHeap
#assert_std3 v2Obs_ngen_init_refine
#assert_std3 V2IndObsHeaderCallees
#assert_std3 v2Obs_header_walk_decl
#assert_std3 v2Obs_header_walk
#assert_std3 v2Obs_ad_add_inductive_of_stages_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader
