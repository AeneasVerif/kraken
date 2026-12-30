/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckRec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Live-Core Closure — Shard 1: Compiled `v2AdAddInductiveSpec` Safety, `SfEnvLiveCore`
  Construction, & Post-Stage-5 Preservation (`SingleFile/UnivV2IndObsLiveCoreSafe`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Syntactic `Func.wp` → `v2AdAddInductiveSpec` Inversion (`v2AdAddInductiveSpec_of_funcWp`) &
   Compiled Base Safety Discharge (`v2AdAddInductiveSpec_of_safe_canon`):**
   - Inverts `Func.wp Γ lk_sf_v2_ad_add_inductive.body xs m Q False` directly into
     `v2AdAddInductiveSpec Γ xs m Q False` for any `EnvXFree Γ`.
   - Composes MR 185's `lk_sf_v2_ad_add_inductive_wired86_Γ1b_total_safe` (at `RoState.empty`) with
     `RoState.CodeExtends RoState.empty ro` and `v2Obs_preEnv_wired86_le_canon` to discharge
     `v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)` directly from
     `lkSfV2AdAddInductiveSpec rt pool` (**ZERO caller `hPreInd`!**).
2. **`SfEnvLiveCore` Construction from Two-Zone Table-Aligned State
   (`v2LiveCore_of_twoZone_aligned`):**
   - Derives hash-table completeness (`∀ nm ci, lkenv.find? nm = some ci → ...`) directly from
     `V2IndObsEnvTableAligned` + `v2ObsEnvSlotsMatch` + `sfSafeEnvInv` + `LkHeapWf`, and packs
     `LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆ F` directly into
     `∃ F_s, (SfEnvLiveCore rt H envRaw lkenv ⋆ F_s) m`.
3. **Post-Stage-5 Preservation (`v2LiveCore_checkRec_of_canon`,
   `v2LiveCore_cleanBitDelta_preserves`, `v2LiveCore_destroy_noRb_of_canon`):**
   - Stage 6 (`lk_v2_ind_check_rec`), clean-cache bit updates (`LkEnvCleanBitDelta`), and
     rollback-free teardown (`lk_v2_ind_destroy(st, 0#32)`) all preserve `V2IndObsEnvTableAligned`,
     `v2ObsEnvSlotsMatch`, `v2ObsEnvMetaMatch`, and `SfEnvLiveCore`.
-/

set_option autoImplicit false
set_option framecalc.check true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsLiveCoreSafe leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreSafe

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.ProofsEnvMut Env.AddDeclProofs
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivAddDeclCoreWpBase (LkEnvCleanBitDelta)
open UnivAddDeclOwned (SfEnvLiveCore LkEnvProbeWf LkDelStackIdleMem)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_free_buf)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundChecks UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeRecBase
open UnivV2SimpleIndSafeCheckRecBase UnivV2SimpleIndSafeCheckRec
open UnivV2SimpleIndSafeAddIndBase UnivV2SimpleIndSafeTop
open UnivV2CapstoneMemSafe
open UnivV2IndObsBase UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe
open UnivV2IndObsStage1 (v2Obs_envTableAligned_of_leOn)
open UnivV2IndObsFieldBridgeBase (v2ObsEnvSlotsMatch v2Obs_envSlotsMatch_mono)
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Elementary `loadVal` / `storeOk` → `cell` Splitting & `Func.wp` Inversion -/

private theorem lcs_loadBytes_len {m : Mem 64} {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : Mem.loadBytes m a n = some bs) : bs.length = n := by
  rw [mem_loadBytes_def] at h
  have go : ∀ (xs : List Nat) (ys : List UInt8),
      (xs.map (fun i => m.get? (a + BitVec.ofNat 64 i))).mapM id = some ys →
      ys.length = xs.length := by
    intro xs; induction xs with
    | nil => intro ys hy; simp at hy; subst hy; rfl
    | cons x xs ih =>
      intro ys hy; simp only [List.map_cons, List.mapM_cons, pure, bind, Option.bind, id_eq] at hy
      cases hx : m.get? (a + BitVec.ofNat 64 x) with
      | none => rw [hx] at hy; cases hy
      | some b =>
        rw [hx] at hy
        cases hrest : (xs.map (fun i => m.get? (a + BitVec.ofNat 64 i))).mapM id with
        | none => rw [hrest] at hy; cases hy
        | some rest =>
          rw [hrest] at hy; injection hy with hy; subst hy; simp [ih rest hrest]
  exact (go (List.range n) bs h).trans (List.length_range (n := n))

private theorem lcs_loadBytes_getElem {m : Mem 64} {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : Mem.loadBytes m a n = some bs) :
    ∀ (j : Nat) (hj : j < bs.length),
      m.get? (a + BitVec.ofNat 64 j) = some (bs[j]'hj) := by
  have hlen := lcs_loadBytes_len h
  rw [mem_loadBytes_def] at h
  have go : ∀ (xs : List Nat) (ys : List UInt8),
      (xs.map (fun i => m.get? (a + BitVec.ofNat 64 i))).mapM id = some ys →
      ∀ (j : Nat) (hj : j < ys.length) (hjx : j < xs.length),
        m.get? (a + BitVec.ofNat 64 (xs[j]'hjx)) = some (ys[j]'hj) := by
    intro xs; induction xs with
    | nil => intro ys _ j _ hjx; cases hjx
    | cons x xs ih =>
      intro ys hy j hj hjx
      simp only [List.map_cons, List.mapM_cons, pure, bind, Option.bind, id_eq] at hy
      cases hx : m.get? (a + BitVec.ofNat 64 x) with
      | none => rw [hx] at hy; cases hy
      | some b =>
        rw [hx] at hy
        cases hrest : (xs.map (fun i => m.get? (a + BitVec.ofNat 64 i))).mapM id with
        | none => rw [hrest] at hy; cases hy
        | some rest =>
          rw [hrest] at hy; injection hy with hy; subst hy
          cases j with
          | zero => exact hx
          | succ j' =>
            exact ih rest hrest j' (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hjx)
  intro j hj
  have hjr : j < (List.range n).length := by rw [List.length_range]; omega
  simpa [List.getElem_range] using go (List.range n) bs h j hj hjr

private theorem lcs_loadBytes_split {m : Mem 64} {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : Mem.loadBytes m a n = some bs) (hnb : n ≤ 2 ^ 64) :
    let m1 : Mem 64 := bs.At a
    let m2 : Mem 64 := m.filter (fun k _ => !m1.contains k)
    m1.union m2 = m ∧ m1.inter m2 = ∅ := by
  have hlen := lcs_loadBytes_len h
  intro m1 m2
  have hDisj : m1.inter m2 = ∅ := by
    rw [eq_empty_iff_forall_not_mem]
    intro k hk
    rw [inter_eq, mem_inter_iff] at hk
    have h1 := (mem_filter (m := m) (f := fun k _ => !m1.contains k)).mp hk.2
    obtain ⟨_, hfm⟩ := h1
    rw [getKey_eq] at hfm
    have hc : m1.contains k = true := contains_iff_mem.mpr hk.1
    rw [hc] at hfm; cases hfm
  have hEq : m1.union m2 = m := by
    apply ExtHashMap.ext_getElem?
    intro k
    rw [union_eq, getElem?_union]
    by_cases h1 : k ∈ m1
    · have hnone2 : m2[k]? = none := by
        rw [ExtHashMap.getElem?_eq_none]
        intro hk2
        have hno := eq_empty_iff_forall_not_mem.mp hDisj k
        rw [inter_eq, mem_inter_iff] at hno
        exact hno ⟨h1, hk2⟩
      rw [hnone2]
      obtain ⟨j, hj, rfl⟩ := (mem_At_iff bs a k).mp h1
      have hAt : m1[a + BitVec.ofNat 64 j]? = some (bs[j]'hj) := by
        rw [← get?_eq_getElem?]
        have h2 := get?_At_idx bs a j (by omega) (by omega)
        rwa [List.getElem?_eq_getElem hj] at h2
      rw [hAt, ← get?_eq_getElem?]
      exact (lcs_loadBytes_getElem h j hj).symm
    · have hnc : (!m1.contains k) = true := by
        have hf : m1.contains k = false := by
          cases hc : m1.contains k with
          | false => rfl
          | true => exact absurd (contains_iff_mem.mp hc) h1
        simp [hf]
      have hnone1 : m1[k]? = none := ExtHashMap.getElem?_eq_none h1
      have hm2 : m2[k]? = m[k]? := by
        dsimp only [m2]; rw [getElem?_filter]
        simp only [getKey_eq, hnc]
        cases m[k]? <;> rfl
      rw [hm2]
      cases hm : m[k]? <;> simp [hnone1]
  exact ⟨hEq, hDisj⟩

private theorem lcs_toBytes_ofBytes_eq {n : Nat} {bs : List UInt8} (hl : bs.length = n) :
    Int.toBytes n (BitVec.ofInt (8 * n) (Int.ofBytes bs)).toInt = bs := by
  rw [BitVec.toInt_ofInt]
  have h256 : (2 : Nat) ^ (8 * n) = 256 ^ n := by rw [Nat.pow_mul]
  rw [h256]
  exact Int.toBytes_bmod_ofBytes n bs hl

private theorem lcs_loadVal_i64_to_cell64 {m : Mem 64} {a v : BitVec 64}
    (h : loadVal m i64 a = some v) : ∃ R : Mem 64 → Prop, (cell64 a v ⋆ R) m := by
  unfold loadVal at h; rw [mem_loadInt_def] at h
  change ((Option.map Int.ofBytes (m.loadBytes a 8)).bind fun i =>
    some (BitVec.ofInt 64 i)) = some v at h
  cases hbs : Mem.loadBytes m a 8 with
  | none => rw [hbs] at h; cases h
  | some bs =>
    rw [hbs] at h; simp only [Option.map_some, Option.bind_some, Option.some.injEq] at h
    have hlen := lcs_loadBytes_len hbs
    have ⟨hu, hd⟩ := lcs_loadBytes_split hbs (by decide)
    refine ⟨Eq (m.filter (fun k _ => !(bs.At a).contains k)),
      sep_iff.mpr ⟨bs.At a, _, hu, hd, ?_, rfl⟩⟩
    have hv : Int.toBytes 8 v.toInt = bs := by
      rw [← h]; exact lcs_toBytes_ofBytes_eq hlen
    show (Int.toBytes 8 ((toBits i64 v).setWidth (8 * Ty.bytes i64)).toInt).At a = bs.At a
    have hsw : ((toBits i64 v).setWidth (8 * Ty.bytes i64)) = v := by
      change v.setWidth 64 = v; exact BitVec.setWidth_eq v
    rw [hsw, hv]

private theorem lcs_storeOk_to_cell64 {m : Mem 64} {a v : BitVec 64}
    (h : storeOk m i64 a) :
    ∃ (old : BitVec 64) (R : Mem 64 → Prop),
      (cell64 a old ⋆ R) m ∧ ∀ m', (cell64 a v ⋆ R) m' → m' = storeMem m i64 a v := by
  rcases h with ⟨iv, hload⟩; rw [mem_loadInt_def] at hload
  change Option.map Int.ofBytes (m.loadBytes a 8) = some iv at hload
  cases hbs : Mem.loadBytes m a 8 with
  | none => rw [hbs] at hload; cases hload
  | some bs =>
    have hlen := lcs_loadBytes_len hbs
    have ⟨hu, hd⟩ := lcs_loadBytes_split hbs (by decide)
    let old : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes bs)
    let m2 : Mem 64 := m.filter (fun k _ => !(bs.At a).contains k)
    have hCellOld : cell64 a old (bs.At a) := by
      show (Int.toBytes 8 ((toBits i64 old).setWidth 64).toInt).At a = bs.At a
      have hsw : ((toBits i64 old).setWidth 64) = old := BitVec.setWidth_eq old
      rw [hsw, lcs_toBytes_ofBytes_eq hlen]
    refine ⟨old, Eq m2, sep_iff.mpr ⟨bs.At a, m2, hu, hd, hCellOld, rfl⟩, fun m' hm' => ?_⟩
    obtain ⟨m1', m2', hu', _, hC', hm2'⟩ := sep_iff.mp hm'
    subst hm2'
    have hStore : (cell64 a v ⋆ Eq m2) (storeMem m i64 a v) :=
      (store_cell64 v (sep_iff.mpr ⟨bs.At a, m2, hu, hd, hCellOld, rfl⟩)).2
    obtain ⟨m1s, m2s, hus, _, hCs, hm2s⟩ := sep_iff.mp hStore
    subst hm2s
    have hEq1 : m1' = m1s := hC'.symm.trans hCs
    rw [← hu', hEq1, hus]

private theorem lcs_storeOk_to_cell32 {m : Mem 64} {a : BitVec 64} {v : BitVec 32}
    (h : storeOk m i32 a) :
    ∃ (old : BitVec 32) (R : Mem 64 → Prop),
      (cell (t := i32) a old ⋆ R) m ∧
      ∀ m', (cell (t := i32) a v ⋆ R) m' → m' = storeMem m i32 a v := by
  rcases h with ⟨iv, hload⟩; rw [mem_loadInt_def] at hload
  change Option.map Int.ofBytes (m.loadBytes a 4) = some iv at hload
  cases hbs : Mem.loadBytes m a 4 with
  | none => rw [hbs] at hload; cases hload
  | some bs =>
    have hlen := lcs_loadBytes_len hbs
    have ⟨hu, hd⟩ := lcs_loadBytes_split hbs (by decide)
    let old : BitVec 32 := BitVec.ofInt 32 (Int.ofBytes bs)
    let m2 : Mem 64 := m.filter (fun k _ => !(bs.At a).contains k)
    have hCellOld : cell (t := i32) a old (bs.At a) := by
      show (Int.toBytes 4 ((toBits i32 old).setWidth 32).toInt).At a = bs.At a
      have hsw : ((toBits i32 old).setWidth 32) = old := BitVec.setWidth_eq old
      rw [hsw, lcs_toBytes_ofBytes_eq hlen]
    refine ⟨old, Eq m2, sep_iff.mpr ⟨bs.At a, m2, hu, hd, hCellOld, rfl⟩, fun m' hm' => ?_⟩
    obtain ⟨m1', m2', hu', _, hC', hm2'⟩ := sep_iff.mp hm'
    subst hm2'
    have hStore : (cell (t := i32) a v ⋆ Eq m2) (storeMem m i32 a v) :=
      (store_cell (t := i32) v (by decide) (sep_iff.mpr ⟨bs.At a, m2, hu, hd, hCellOld, rfl⟩)).2
    obtain ⟨m1s, m2s, hus, _, hCs, hm2s⟩ := sep_iff.mp hStore
    subst hm2s
    have hEq1 : m1' = m1s := hC'.symm.trans hCs
    rw [← hu', hEq1, hus]

private theorem lcs_wp_to_v2Call {Γ : Env} (hxf : EnvXFree Γ) {as bs rs : List Ty}
    {hint : InlineHint} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    (h : wp Γ Q (fun _ _ _ _ => False) (.call f (hint := hint) args k) m) :
    v2Call Γ f as bs (vals args) (fun r m' => wp Γ Q (fun _ _ _ _ => False) (k r) m') m := by
  obtain ⟨P, _, hΓ, hk, _⟩ := h
  exact ⟨P, hxf _ _ _ _ _ _ _ _ hΓ, hk⟩

private theorem lcs_wp_to_v2Call1 {Γ : Env} (hxf : EnvXFree Γ) {as rs : List Ty} {b : Ty}
    {hint : InlineHint} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val [b] → Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    (h : wp Γ Q (fun _ _ _ _ => False) (.call f (hint := hint) args k) m) :
    v2Call1 Γ f as b (vals args) (fun r m' => wp Γ Q (fun _ _ _ _ => False) (k (r, ())) m') m :=
  v2Call_mono (lcs_wp_to_v2Call hxf h) fun ⟨_, ⟨⟩⟩ _ hk => hk

private theorem lcs_wp_to_v2Call0 {Γ : Env} (hxf : EnvXFree Γ) {as rs : List Ty}
    {hint : InlineHint} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val [] → Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    (h : wp Γ Q (fun _ _ _ _ => False) (.call f (hint := hint) args k) m) :
    v2Call0 Γ f as (vals args) (fun m' => wp Γ Q (fun _ _ _ _ => False) (k ()) m') m :=
  v2Call_mono (lcs_wp_to_v2Call hxf h) fun () _ hk => hk

private theorem lcs_wp_to_v2Rd64 {Γ : Env} {rs : List Ty} {a : Arg Val i64}
    {k : BitVec 64 → Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    (h : wp Γ Q (fun _ _ _ _ => False) (.load i64 a k) m) :
    v2Rd64 a.val (fun v m' => wp Γ Q (fun _ _ _ _ => False) (k v) m') m := by
  obtain ⟨v, hld, hk⟩ := h
  obtain ⟨R, hm⟩ := lcs_loadVal_i64_to_cell64 hld
  exact ⟨v, R, hm, hk⟩

private theorem lcs_wp_to_v2Rd64_off {Γ : Env} {rs : List Ty} {st off : BitVec 64}
    {k : BitVec 64 → Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    (h : wp Γ Q (fun _ _ _ _ => False) (v2Add (.var st) (.imm off) fun p => .load i64 (.var p.1) k)
      m) :
    v2Rd64 (st + off) (fun v m' => wp Γ Q (fun _ _ _ _ => False) (k v) m') m := by
  rw [wp_let_add_eq] at h; exact lcs_wp_to_v2Rd64 h

private theorem lcs_wp_to_v2Wr64 {Γ : Env} {rs : List Ty} {a v : Arg Val i64}
    {k : Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    (h : wp Γ Q (fun _ _ _ _ => False) (.store v a k) m) :
    v2Wr64 a.val v.val (wp Γ Q (fun _ _ _ _ => False) k) m := by
  obtain ⟨hok, hk⟩ := h
  obtain ⟨old, R, hm, hEq⟩ := lcs_storeOk_to_cell64 (v := v.val) hok
  exact ⟨old, R, hm, fun m' hm' => (hEq m' hm').symm ▸ hk⟩

private theorem lcs_wp_to_v2Wr64_off {Γ : Env} {rs : List Ty} {st off : BitVec 64}
    {v : Arg Val i64} {k : Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    (h : wp Γ Q (fun _ _ _ _ => False) (v2Add (.var st) (.imm off) fun p => .store v (.var p.1) k)
      m) :
    v2Wr64 (st + off) v.val (wp Γ Q (fun _ _ _ _ => False) k) m := by
  rw [wp_let_add_eq] at h; exact lcs_wp_to_v2Wr64 h

private theorem lcs_wp_to_v2Wr32 {Γ : Env} {rs : List Ty} {a : Arg Val i64} {v : Arg Val i32}
    {k : Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    (h : wp Γ Q (fun _ _ _ _ => False) (.store v a k) m) :
    v2Wr32 a.val v.val (wp Γ Q (fun _ _ _ _ => False) k) m := by
  obtain ⟨hok, hk⟩ := h
  obtain ⟨old, R, hm, hEq⟩ := lcs_storeOk_to_cell32 (v := v.val) hok
  exact ⟨old, R, hm, fun m' hm' => (hEq m' hm').symm ▸ hk⟩

private theorem lcs_wp_to_v2Wr32_off {Γ : Env} {rs : List Ty} {st off : BitVec 64}
    {v : Arg Val i32} {k : Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    (h : wp Γ Q (fun _ _ _ _ => False) (v2Add (.var st) (.imm off) fun p => .store v (.var p.1) k)
      m) :
    v2Wr32 (st + off) v.val (wp Γ Q (fun _ _ _ _ => False) k) m := by
  rw [wp_let_add_eq] at h; exact lcs_wp_to_v2Wr32 h

private theorem lcs_wp_group_acyc {Γ : Env} {rs ts : List Ty} {Q : Post rs} {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs} {k : Tup Cont [ts] → Expr Val Cont rs}
    (h : wp Γ Q (fun _ _ _ _ => False)
      (.group (sig := [ts]) (fun _ => Blocks.cons body Blocks.nil) k) m) :
    wp Γ Q (fun _ _ _ _ => False) (k (fun xs mx => wp Γ Q (fun _ _ _ _ => False) (body xs) mx, ()))
      m :=
  h (fun xs mx => wp Γ Q (fun _ _ _ _ => False) (body xs) mx, ()) ⟨fun _ _ hb => hb, trivial⟩

private theorem lcs_wp_cmp {Γ : Env} {rs : List Ty} {Q : Post rs} {m : Mem 64}
    {w : Nat} {o : CmpOp} {hm : Ty.bool = (Ty.bits w).mask}
    {a b : Arg Val (.bits w)} {e1 e2 : Expr Val Cont rs}
    (h : wp Γ Q (fun _ _ _ _ => False)
      (.let_ { sig := [.bits w, .bits w], code := .cmp o (.bits w) .bool hm, args := (a, b, ()) }
        fun p => .jnz (.var p.1) e1 e2) m) :
    (o.evalBits a.val b.val = true → wp Γ Q (fun _ _ _ _ => False) e1 m) ∧
    (o.evalBits a.val b.val = false → wp Γ Q (fun _ _ _ _ => False) e2 m) := by
  have h' : wp Γ Q (fun _ _ _ _ => False)
      (.let_ (Op.mk (.cmp o (.bits w) .bool hm) (a, b, ())) fun p => .jnz (.var p.1) e1 e2) m := h
  rw [wp_let_cmp_eq] at h'; simpa [liftCmp] using h'

private theorem lcs_wp_to_v2AdRetErr {Γ : Env} {Q : Post [i32]} {out_err : BitVec 64}
    {rc : BitVec 32} {m : Mem 64}
    (h : wp Γ Q (fun _ _ _ _ => False)
      (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .ret (.var rc, ())) Blocks.nil)
        fun J => v2Cmp .ne (.var out_err) (.imm 0#64)
          (.store (t := i32) (.var rc) (.var out_err) (.jump J.1 ())) (.jump J.1 ())) m) :
    v2AdRetErr out_err rc Q m := by
  have h1 := lcs_wp_cmp (lcs_wp_group_acyc h)
  unfold v2AdRetErr
  by_cases ho : out_err ≠ 0#64
  · rw [ite_eq_left ho]; exact lcs_wp_to_v2Wr32 (h1.1 (by simp [CmpOp.evalBits, ho]))
  · rw [ite_eq_right ho]; exact h1.2 (by simp [CmpOp.evalBits, Classical.not_not.mp ho])

private theorem lcs_wp_to_v2AdRetErrImm {Γ : Env} {Q : Post [i32]} {out_err : BitVec 64}
    {rc : BitVec 32} {m : Mem 64}
    (h : wp Γ Q (fun _ _ _ _ => False)
      (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .ret (.imm rc, ())) Blocks.nil)
        fun J => v2Cmp .ne (.var out_err) (.imm 0#64)
          (.store (t := i32) (.imm rc) (.var out_err) (.jump J.1 ())) (.jump J.1 ())) m) :
    v2AdRetErr out_err rc Q m := by
  have h1 := lcs_wp_cmp (lcs_wp_group_acyc h)
  unfold v2AdRetErr
  by_cases ho : out_err ≠ 0#64
  · rw [ite_eq_left ho]; exact lcs_wp_to_v2Wr32 (h1.1 (by simp [CmpOp.evalBits, ho]))
  · rw [ite_eq_right ho]; exact h1.2 (by simp [CmpOp.evalBits, Classical.not_not.mp ho])

private theorem lcs_wp_stage_step {Γ : Env} (hxf : EnvXFree Γ) {fn : Sym} {st : BitVec 64}
    {rc : BitVec 32} {Q : Post [i32]} {m : Mem 64}
    {next : Tup Val [i32] → Expr Val Cont [i32]} {K : BitVec 32 → Mem 64 → Prop}
    (hNext : ∀ r m', wp Γ Q (fun _ _ _ _ => False) (next (r, ())) m' → K r m')
    (h : wp Γ Q (fun _ _ _ _ => False)
      (.group (sig := [[i32]]) (fun _ => Blocks.cons next Blocks.nil) fun J =>
        v2Cmp .eq (.var rc) (.imm 0#32)
          (.call (as := [i64]) (bs := [i32]) fn (.var st, ()) fun r => .jump J.1 (.var r.1, ()))
          (.jump J.1 (.var rc, ()))) m) :
    (if rc = 0#32 then v2Call1 Γ fn [i64] i32 (st, ()) K m else K rc m) := by
  have h1 := lcs_wp_cmp (lcs_wp_group_acyc h)
  by_cases hr0 : rc = 0#32
  · rw [ite_eq_left hr0]
    exact v2Call1_mono (lcs_wp_to_v2Call1 hxf (h1.1 (by simp [CmpOp.evalBits, hr0]))) hNext
  · rw [ite_eq_right hr0]
    exact hNext rc m (h1.2 (by simp [CmpOp.evalBits, hr0]))

private theorem lcs_wp_fin_step {Γ : Env} (hxf : EnvXFree Γ) {st rt env out_err : BitVec 64}
    {rc : BitVec 32} {Q : Post [i32]} {m : Mem 64}
    (h : wp Γ Q (fun _ _ _ _ => False)
      (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .ret (.var rc, ())) Blocks.nil)
          fun J => v2Cmp .ne (.var out_err) (.imm 0#64)
            (.store (t := i32) (.var rc) (.var out_err) (.jump J.1 ())) (.jump J.1 ())) Blocks.nil)
        fun JDone =>
        v2Cmp .eq (.var rc) (.imm 0#32)
          (v2Add (.var st) (.imm 8#64) fun pp => .load i64 (.var pp.1) fun p1 =>
           v2Add (.var st) (.imm 1040#64) fun pa =>
           v2Add (.var st) (.imm 256#64) fun pn => .load i64 (.var pn.1) fun nadd =>
           .call (as := [i64, i64, i64, i64, i64]) (bs := [i32])
             "lk_env_update_clean_induct_block"
             (.var rt, .var p1, .var env, .var pa.1, .var nadd, ()) fun _ =>
           .call (as := [i64, i32]) (bs := []) "lk_v2_ind_destroy"
             (.var st, .imm 0#32, ()) fun _ => .jump JDone.1 ())
          (.call (as := [i64, i32]) (bs := []) "lk_v2_ind_destroy"
            (.var st, .imm 1#32, ()) fun _ => .jump JDone.1 ())) m) :
    v2AdFin Γ st rt env out_err Q rc m := by
  have hD := lcs_wp_cmp (lcs_wp_group_acyc h)
  unfold v2AdFin
  by_cases hr0 : rc = 0#32
  · rw [ite_eq_left hr0]
    have h1 := hD.1 (by simp [CmpOp.evalBits, hr0])
    refine v2Rd64_mono (lcs_wp_to_v2Rd64_off h1) fun _ _ h2 => ?_
    rw [wp_let_add_eq] at h2
    refine v2Rd64_mono (lcs_wp_to_v2Rd64_off h2) fun _ _ h3 =>
      v2Call_mono (lcs_wp_to_v2Call hxf h3) fun _ _ h4 =>
        v2Call_mono (lcs_wp_to_v2Call0 hxf h4) fun () _ h5 => ?_
    rw [← hr0]; exact lcs_wp_to_v2AdRetErr h5
  · rw [ite_eq_right hr0]
    exact v2Call_mono (lcs_wp_to_v2Call0 hxf (hD.2 (by simp [CmpOp.evalBits, hr0])))
      fun () _ h2 => lcs_wp_to_v2AdRetErr h2

private theorem lcs_wp_to_v2AdInitTail {Γ : Env} (hxf : EnvXFree Γ)
    {st tc_ctx rt pool env out_err : BitVec 64} {Q : Post [i32]} {m28 : Mem 64}
    {ePipe : Expr Val Cont [i32]}
    (hPipe : ∀ m43, wp Γ Q (fun _ _ _ _ => False) ePipe m43 →
      v2AdPipeline Γ st rt env out_err Q m43)
    (h : wp Γ Q (fun _ _ _ _ => False)
      (v2Add (.var st) (.imm 208#64) fun p => .store (t := i64) (.imm 0#64) (.var p.1) <|
       v2Add (.var st) (.imm 216#64) fun p => .store (t := i64) (.imm 0#64) (.var p.1) <|
       v2Add (.var st) (.imm 224#64) fun p => .store (t := i64) (.imm 0#64) (.var p.1) <|
       v2Add (.var st) (.imm 232#64) fun p => .store (t := i64) (.imm 0#64) (.var p.1) <|
       v2Add (.var st) (.imm 240#64) fun p => .store (t := i64) (.imm 0#64) (.var p.1) <|
       v2Add (.var st) (.imm 248#64) fun p => .store (t := i64) (.imm 0#64) (.var p.1) <|
       v2Add (.var st) (.imm 256#64) fun p => .store (t := i64) (.imm 0#64) (.var p.1) <|
       v2Add (.var st) (.imm 264#64) fun p => .store (t := i64) (.imm 0#64) (.var p.1) <|
       .load i64 (.var tc_ctx) fun pst2 =>
       v2Add (.var st) (.imm 4912#64) fun p => .store (t := i64) (.var pst2) (.var p.1) <|
       v2Add (.var st) (.imm 4920#64) fun p => .store (t := i64) (.imm 0#64) (.var p.1) <|
       v2Add (.var st) (.imm 4928#64) fun p => .store (t := i64) (.imm 64#64) (.var p.1) <|
       v2Add (.var st) (.imm 4936#64) fun p => .store (t := i64) (.imm 128#64) (.var p.1) <|
       v2Add (.var st) (.imm 4944#64) fun p => .store (t := i32) (.imm 0#32) (.var p.1) <|
       v2Add (.var st) (.imm 4948#64) fun p => .store (t := i32) (.imm 0#32) (.var p.1) <|
       v2Add (.var st) (.imm 168#64) fun pLc =>
       .call (as := [i64, i64]) (bs := []) "lk_lctx_init" (.var pLc.1, .var pool, ()) fun _ =>
       v2Add (.var st) (.imm 192#64) fun pNg =>
       .call (as := [i64, i64]) (bs := [i32]) "lk_ngen_init_kernel_fresh"
         (.var rt, .var pNg.1, ()) fun ok =>
       v2Cmp .eq (.var ok.1) (.imm 0#32)
         (v2Add (.var st) (.imm 168#64) fun pLc2 =>
          .call (as := [i64, i64]) (bs := []) "lk_lctx_destroy" (.var rt, .var pLc2.1, ()) fun _ =>
          .call (as := [i64, i64]) (bs := []) "c0_mheap_free" (.var rt, .var st, ()) fun _ =>
          .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .ret (.imm 15#32, ())) Blocks.nil)
            fun J => v2Cmp .ne (.var out_err) (.imm 0#64)
              (.store (t := i32) (.imm 15#32) (.var out_err) (.jump J.1 ())) (.jump J.1 ()))
         ePipe) m28) :
    v2AdInitTail Γ st tc_ctx rt pool env out_err Q m28 := by
  unfold v2AdInitTail
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Rd64_mono (lcs_wp_to_v2Rd64 h); intro _ _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr32_mono (lcs_wp_to_v2Wr32_off h); intro _ h
  apply v2Wr32_mono (lcs_wp_to_v2Wr32_off h); intro _ h
  rw [wp_let_add_eq] at h
  apply v2Call_mono (lcs_wp_to_v2Call0 hxf h); intro () _ h
  rw [wp_let_add_eq] at h
  apply v2Call1_mono (lcs_wp_to_v2Call1 hxf h); intro ok _ h
  have hok' := lcs_wp_cmp h
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok]
    have h1 := hok'.1 (by simp [CmpOp.evalBits, hok]); rw [wp_let_add_eq] at h1
    apply v2Call_mono (lcs_wp_to_v2Call0 hxf h1); intro () _ h2
    apply v2Call_mono (lcs_wp_to_v2Call0 hxf h2); intro () _ h3
    exact lcs_wp_to_v2AdRetErrImm h3
  · rw [ite_eq_right hok]
    exact hPipe _ (hok'.2 (by simp [CmpOp.evalBits, hok]))

private theorem lcs_wp_to_v2AdInitFields {Γ : Env} (hxf : EnvXFree Γ)
    {st tc_ctx rt pool env lps np it ct nc out_err : BitVec 64} {Q : Post [i32]} {m16 : Mem 64}
    {eTail : Expr Val Cont [i32]}
    (hTail : ∀ m28, wp Γ Q (fun _ _ _ _ => False) eTail m28 →
      v2AdInitTail Γ st tc_ctx rt pool env out_err Q m28)
    (h : wp Γ Q (fun _ _ _ _ => False)
      (.store (t := i64) (.var rt) (.var st) <|
       v2Add (.var st) (.imm 8#64) fun p => .store (t := i64) (.var pool) (.var p.1) <|
       v2Add (.var st) (.imm 16#64) fun p => .store (t := i64) (.var env) (.var p.1) <|
       .load i64 (.var tc_ctx) fun pst1 =>
       v2Add (.var st) (.imm 24#64) fun p => .store (t := i64) (.var pst1) (.var p.1) <|
       v2Add (.var tc_ctx) (.imm 8#64) fun phkA => .load i64 (.var phkA.1) fun phk =>
       v2Add (.var st) (.imm 32#64) fun p => .store (t := i64) (.var phk) (.var p.1) <|
       v2Add (.var st) (.imm 40#64) fun p => .store (t := i64) (.var lps) (.var p.1) <|
       v2Add (.var st) (.imm 48#64) fun p => .store (t := i64) (.var np) (.var p.1) <|
       v2Add (.var st) (.imm 56#64) fun p => .store (t := i64) (.var it) (.var p.1) <|
       .call (as := [i64]) (bs := [i64]) "lk_indtype_name" (.var it, ()) fun inm =>
       v2Add (.var st) (.imm 64#64) fun p => .store (t := i64) (.var inm.1) (.var p.1) <|
       .call (as := [i64]) (bs := [i64]) "lk_indtype_type" (.var it, ()) fun oty =>
       v2Add (.var st) (.imm 72#64) fun p => .store (t := i64) (.var oty.1) (.var p.1) <|
       v2Add (.var st) (.imm 80#64) fun p => .store (t := i64) (.var ct) (.var p.1) <|
       v2Add (.var st) (.imm 88#64) fun p => .store (t := i64) (.var nc) (.var p.1) <|
       v2Add (.var st) (.imm 96#64) fun p => .store (t := i64) (.imm 0#64) (.var p.1) <|
       v2Add (.var st) (.imm 104#64) fun p => .store (t := i64) (.imm 0#64) (.var p.1) <|
       v2Add (.var st) (.imm 112#64) fun p => .store (t := i64) (.imm 0#64) (.var p.1) <|
       v2Add (.var st) (.imm 120#64) fun p => .store (t := i64) (.imm 0#64) (.var p.1) <|
       v2Add (.var st) (.imm 128#64) fun p => .store (t := i64) (.imm 0#64) (.var p.1) <|
       v2Add (.var st) (.imm 136#64) fun p => .store (t := i32) (.imm 0#32) (.var p.1) <|
       v2Add (.var st) (.imm 140#64) fun p => .store (t := i32) (.imm 0#32) (.var p.1) <|
       v2Add (.var st) (.imm 144#64) fun p => .store (t := i32) (.imm 0#32) (.var p.1) <|
       v2Add (.var st) (.imm 148#64) fun p => .store (t := i32) (.imm 0#32) (.var p.1) <|
       v2Add (.var st) (.imm 152#64) fun p => .store (t := i32) (.imm 0#32) (.var p.1) <|
       v2Add (.var st) (.imm 156#64) fun p => .store (t := i32) (.imm 0#32) (.var p.1) <|
       v2Add (.var st) (.imm 160#64) fun p => .store (t := i32) (.imm 0#32) (.var p.1) <|
       v2Add (.var st) (.imm 164#64) fun p => .store (t := i32) (.imm 0#32) (.var p.1) <|
       eTail) m16) :
    v2AdInitFields Γ st tc_ctx rt pool env lps np it ct nc out_err Q m16 := by
  unfold v2AdInitFields
  apply v2Wr64_mono (lcs_wp_to_v2Wr64 h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Rd64_mono (lcs_wp_to_v2Rd64 h); intro _ _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Rd64_mono (lcs_wp_to_v2Rd64_off h); intro _ _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Call1_mono (lcs_wp_to_v2Call1 hxf h); intro _ _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Call1_mono (lcs_wp_to_v2Call1 hxf h); intro _ _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr64_mono (lcs_wp_to_v2Wr64_off h); intro _ h
  apply v2Wr32_mono (lcs_wp_to_v2Wr32_off h); intro _ h
  apply v2Wr32_mono (lcs_wp_to_v2Wr32_off h); intro _ h
  apply v2Wr32_mono (lcs_wp_to_v2Wr32_off h); intro _ h
  apply v2Wr32_mono (lcs_wp_to_v2Wr32_off h); intro _ h
  apply v2Wr32_mono (lcs_wp_to_v2Wr32_off h); intro _ h
  apply v2Wr32_mono (lcs_wp_to_v2Wr32_off h); intro _ h
  apply v2Wr32_mono (lcs_wp_to_v2Wr32_off h); intro _ h
  apply v2Wr32_mono (lcs_wp_to_v2Wr32_off h); intro _ h
  exact hTail _ h

public section

/-- **Pure Syntactic Inversion of `Func.wp` into `v2AdAddInductiveSpec`
(`v2AdAddInductiveSpec_of_funcWp`):**
inverts `Func.wp Γ lk_sf_v2_ad_add_inductive.body xs m Q False` directly into
`v2AdAddInductiveSpec Γ xs m Q False` for any exit-free environment `Γ` (`EnvXFree Γ`). -/
theorem v2AdAddInductiveSpec_of_funcWp {Γ : Env} (hxf : EnvXFree Γ) {xs m Q}
    (h : Func.wp Γ lk_sf_v2_ad_add_inductive.body xs m Q (fun _ _ _ _ => False)) :
    v2AdAddInductiveSpec Γ xs m Q (fun _ _ _ _ => False) := by
  rcases xs with ⟨tc_ctx, rt, pool, env, decl, out_err, ⟨⟩⟩
  dsimp [lk_sf_v2_ad_add_inductive] at h
  unfold Func.wp lk_sf_v2_ad_add_inductive_body at h
  dsimp only at h
  have h1 := lcs_wp_cmp (lcs_wp_group_acyc h)
  dsimp only [v2AdAddInductiveSpec]
  by_cases htc : tc_ctx = 0#64
  · rw [ite_eq_left (Or.inl htc)]
    exact lcs_wp_to_v2AdRetErrImm (h1.1 (by simp [CmpOp.evalBits, htc]))
  have h2 := lcs_wp_cmp (h1.2 (by simp [CmpOp.evalBits, htc]))
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left (Or.inr (Or.inl hrt))]
    exact lcs_wp_to_v2AdRetErrImm (h2.1 (by simp [CmpOp.evalBits, hrt]))
  have h3 := lcs_wp_cmp (h2.2 (by simp [CmpOp.evalBits, hrt]))
  by_cases henv : env = 0#64
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inl henv)))]
    exact lcs_wp_to_v2AdRetErrImm (h3.1 (by simp [CmpOp.evalBits, henv]))
  have h4 := lcs_wp_cmp (h3.2 (by simp [CmpOp.evalBits, henv]))
  by_cases hdecl : decl = 0#64
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr hdecl)))]
    exact lcs_wp_to_v2AdRetErrImm (h4.1 (by simp [CmpOp.evalBits, hdecl]))
  have hnn : ¬ (tc_ctx = 0#64 ∨ rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64) := by
    rintro (rfl | rfl | rfl | rfl) <;> contradiction
  rw [ite_eq_right hnn]
  have h5 := h4.2 (by simp [CmpOp.evalBits, hdecl])
  refine v2Call1_mono (lcs_wp_to_v2Call1 hxf h5) fun scD m1 hscD => ?_
  have hscD' := lcs_wp_cmp hscD
  by_cases hsc : scD ≠ 0#32
  · rw [ite_eq_left hsc]
    exact lcs_wp_to_v2AdRetErrImm (hscD'.1 (by simp [CmpOp.evalBits, hsc]))
  rw [ite_eq_right hsc]
  have hErr2 := lcs_wp_group_acyc (hscD'.2 (by simp [CmpOp.evalBits, Classical.not_not.mp hsc]))
  refine v2Call1_mono (lcs_wp_to_v2Call1 hxf hErr2) fun dk m2 hdk => ?_
  have hdk' := lcs_wp_cmp hdk
  by_cases hdk6 : dk ≠ 6#32
  · rw [ite_eq_left hdk6]
    exact lcs_wp_to_v2AdRetErrImm (hdk'.1 (by simp [CmpOp.evalBits, hdk6]))
  rw [ite_eq_right hdk6]
  have hdk0 := hdk'.2 (by simp [CmpOp.evalBits, Classical.not_not.mp hdk6])
  refine v2Call1_mono (lcs_wp_to_v2Call1 hxf hdk0) fun iu m3 hiu => ?_
  have hiu' := lcs_wp_cmp hiu
  by_cases hiu0 : iu ≠ 0#32
  · rw [ite_eq_left hiu0]
    exact lcs_wp_to_v2AdRetErrImm (hiu'.1 (by simp [CmpOp.evalBits, hiu0]))
  rw [ite_eq_right hiu0]
  have hiuZ := hiu'.2 (by simp [CmpOp.evalBits, Classical.not_not.mp hiu0])
  refine v2Call1_mono (lcs_wp_to_v2Call1 hxf hiuZ) fun npb m4 h4 =>
    v2Call1_mono (lcs_wp_to_v2Call1 hxf h4) fun scN m5 hscN => ?_
  have hscN' := lcs_wp_cmp hscN
  by_cases hscN0 : scN = 0#32
  · rw [ite_eq_left hscN0]
    exact lcs_wp_to_v2AdRetErrImm (hscN'.1 (by simp [CmpOp.evalBits, hscN0]))
  rw [ite_eq_right hscN0]
  have hLshr := (wp_let_lshr_eq i64 (.var npb, .imm 1#64, ()) _).mp
    (hscN'.2 (by simp [CmpOp.evalBits, hscN0]))
  dsimp only [lift2] at hLshr
  refine v2Call1_mono (lcs_wp_to_v2Call1 hxf hLshr) fun tys m6 h6 => ?_
  have hErr3 := lcs_wp_cmp (lcs_wp_group_acyc h6)
  by_cases hgt16 : (16#64 : BitVec 64).ult (npb >>> 1) = true
  · rw [ite_eq_left hgt16]
    exact lcs_wp_to_v2AdRetErrImm (hErr3.1 (by simpa [CmpOp.evalBits] using hgt16))
  rw [ite_eq_right hgt16]
  have hle16 := hErr3.2 (by
    have hf : (16#64 : BitVec 64).ult (npb >>> 1) = false := Bool.eq_false_iff.mpr hgt16
    simpa [CmpOp.evalBits] using hf)
  refine v2Call1_mono (lcs_wp_to_v2Call1 hxf hle16) fun scT m7 hscT => ?_
  have hscT' := lcs_wp_cmp hscT
  by_cases hscT0 : scT ≠ 0#32
  · rw [ite_eq_left hscT0]
    exact lcs_wp_to_v2AdRetErrImm (hscT'.1 (by simp [CmpOp.evalBits, hscT0]))
  rw [ite_eq_right hscT0]
  have hscTZ := hscT'.2 (by simp [CmpOp.evalBits, Classical.not_not.mp hscT0])
  refine v2Call1_mono (lcs_wp_to_v2Call1 hxf hscTZ) fun tl m8 h8 =>
    v2Call1_mono (lcs_wp_to_v2Call1 hxf h8) fun scTl m9 hscTl => ?_
  have hscTl' := lcs_wp_cmp hscTl
  by_cases hscTl0 : scTl = 0#32
  · rw [ite_eq_left hscTl0]
    exact lcs_wp_to_v2AdRetErrImm (hscTl'.1 (by simp [CmpOp.evalBits, hscTl0]))
  rw [ite_eq_right hscTl0]
  have hscTlN := hscTl'.2 (by simp [CmpOp.evalBits, hscTl0])
  refine v2Call1_mono (lcs_wp_to_v2Call1 hxf hscTlN) fun lps m10 h10 =>
    v2Call1_mono (lcs_wp_to_v2Call1 hxf h10) fun drc m11 hdrc => ?_
  have hdrc' := lcs_wp_cmp hdrc
  by_cases hdrc0 : drc ≠ 0#32
  · rw [ite_eq_left hdrc0]
    exact lcs_wp_to_v2AdRetErr (hdrc'.1 (by simp [CmpOp.evalBits, hdrc0]))
  rw [ite_eq_right hdrc0]
  have hdrcZ := hdrc'.2 (by simp [CmpOp.evalBits, Classical.not_not.mp hdrc0])
  refine v2Call1_mono (lcs_wp_to_v2Call1 hxf hdrcZ) fun it m12 h12 =>
    v2Call1_mono (lcs_wp_to_v2Call1 hxf h12) fun ct m13 h13 =>
    v2Call1_mono (lcs_wp_to_v2Call1 hxf h13) fun nc m14 h14 => ?_
  have h14' := lcs_wp_cmp h14
  by_cases hgt64 : (64#64 : BitVec 64).ult nc = true
  · rw [ite_eq_left hgt64]
    exact lcs_wp_to_v2AdRetErrImm (h14'.1 (by simpa [CmpOp.evalBits] using hgt64))
  rw [ite_eq_right hgt64]
  have hle64 := h14'.2 (by
    have hf : (64#64 : BitVec 64).ult nc = false := Bool.eq_false_iff.mpr hgt64
    simpa [CmpOp.evalBits] using hf)
  refine v2Rd64_mono (lcs_wp_to_v2Rd64 hle64) fun pst m15 h15 => ?_
  have h15' := lcs_wp_cmp h15
  by_cases hpst : pst = 0#64
  · rw [ite_eq_left hpst]
    exact lcs_wp_to_v2AdRetErrImm (h15'.1 (by simp [CmpOp.evalBits, hpst]))
  rw [ite_eq_right hpst]
  have hpstN := h15'.2 (by simp [CmpOp.evalBits, hpst])
  refine v2Call1_mono (lcs_wp_to_v2Call1 hxf hpstN) fun st m16 h16 => ?_
  have h16' := lcs_wp_cmp h16
  by_cases hst : st = 0#64
  · rw [ite_eq_left hst]
    exact lcs_wp_to_v2AdRetErrImm (h16'.1 (by simp [CmpOp.evalBits, hst]))
  rw [ite_eq_right hst]
  exact lcs_wp_to_v2AdInitFields hxf (fun _ hT =>
    lcs_wp_to_v2AdInitTail hxf (fun _ hP => by
      unfold v2AdPipeline
      refine v2Call1_mono (lcs_wp_to_v2Call1 hxf hP) fun _ _ h => ?_
      exact lcs_wp_stage_step hxf (fun _ _ h =>
        lcs_wp_stage_step hxf (fun _ _ h =>
          lcs_wp_stage_step hxf (fun _ _ h =>
            lcs_wp_stage_step hxf (fun _ _ h =>
              lcs_wp_stage_step hxf (fun _ _ h => lcs_wp_fin_step hxf h) h) h) h) h) h) hT)
    (h16'.2 (by simp [CmpOp.evalBits, hst]))

end

private theorem lcs_roEmpty_codeExtends (ro : RoState) :
    RoState.CodeExtends RoState.empty ro :=
  ⟨⟨fun _ _ h => by simp [RoState.empty] at h, fun _ _ h => by simp [RoState.empty] at h⟩,
   fun _ _ h => by simp [RoState.empty] at h⟩

private theorem lcs_foldFnEnv_roMono {ro : RoState} {Γ₁ Γ₂ : Env}
    (hle : Env.le Γ₁ Γ₂) (fs : List Fn) :
    Env.le (foldFnEnv RoState.empty sfBotCodeSpec Γ₁ fs)
      (foldFnEnv ro sfBotCodeSpec Γ₂ fs) := by
  induction fs generalizing Γ₁ Γ₂ with
  | nil => exact fun g a b xs m P _ h => hle g a b xs m P _ h
  | cons f fs ih =>
    exact ih (fun g a b xs m P E h => by
      dsimp only [extendFnEnv] at h ⊢
      by_cases hnm : g = f.name
      · rw [ite_eq_left hnm] at h ⊢
        obtain ⟨ha, hb, hwp⟩ := h
        exact ⟨ha, hb, wpRoInd_conseq (lcs_roEmpty_codeExtends ro) hle
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
      · rw [ite_eq_right hnm] at h ⊢
        exact hle g a b xs m P _ h)

private theorem lcs_sfCanonΓL1_roEmpty_le (ro : RoState) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) (sfCanonΓL1 lkSfRtLiveMod ro) := by
  unfold sfCanonΓL1
  generalize lkSfRtLiveMod.fns = fs
  exact lcs_foldFnEnv_roMono (fun _ _ _ _ _ _ _ h => False.elim h) fs

private theorem lcs_v2AdSpec_envSub {Γ₁ Γ₂ : Env} (hsub : Env.le Γ₁ Γ₂) {xs m Q X}
    (h : v2AdAddInductiveSpec Γ₁ xs m Q X) : v2AdAddInductiveSpec Γ₂ xs m Q X := by
  have hS : v2EnvSub Γ₁ Γ₂ := hsub
  have hC : ∀ {f as bs xs k m}, v2Call Γ₁ f as bs xs k m → v2Call Γ₂ f as bs xs k m :=
    fun hc => v2Call_envSub hS hc
  have hC1 : ∀ {f as b xs k m}, v2Call1 Γ₁ f as b xs k m → v2Call1 Γ₂ f as b xs k m :=
    fun hc => v2Call_envSub hS hc
  have hC0 : ∀ {f as xs k m}, v2Call0 Γ₁ f as xs k m → v2Call0 Γ₂ f as xs k m :=
    fun hc => v2Call_envSub hS hc
  have hFin : ∀ st rt env outErr rc mF, v2AdFin Γ₁ st rt env outErr Q rc mF →
      v2AdFin Γ₂ st rt env outErr Q rc mF := by
    intro st rt env outErr rc mF hf; unfold v2AdFin at hf ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hf ⊢
      exact v2Rd64_mono hf fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
        v2Call_mono (hC h2) fun _ _ h3 => hC0 h3
    · rw [ite_eq_right h0] at hf ⊢; exact hC0 hf
  have hS6 : ∀ st rt env outErr rc mF, v2AdStage6 Γ₁ st rt env outErr Q rc mF →
      v2AdStage6 Γ₂ st rt env outErr Q rc mF := fun st rt env outErr rc mF hs => by
    unfold v2AdStage6 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono (hC1 hs) (hFin st rt env outErr)
    · rw [ite_eq_right h0] at hs ⊢; exact hFin st rt env outErr rc mF hs
  have hS5 : ∀ st rt env outErr rc mF, v2AdStage5 Γ₁ st rt env outErr Q rc mF →
      v2AdStage5 Γ₂ st rt env outErr Q rc mF := fun st rt env outErr rc mF hs => by
    unfold v2AdStage5 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono (hC1 hs) (hS6 st rt env outErr)
    · rw [ite_eq_right h0] at hs ⊢; exact hS6 st rt env outErr rc mF hs
  have hS4 : ∀ st rt env outErr rc mF, v2AdStage4 Γ₁ st rt env outErr Q rc mF →
      v2AdStage4 Γ₂ st rt env outErr Q rc mF := fun st rt env outErr rc mF hs => by
    unfold v2AdStage4 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono (hC1 hs) (hS5 st rt env outErr)
    · rw [ite_eq_right h0] at hs ⊢; exact hS5 st rt env outErr rc mF hs
  have hS3 : ∀ st rt env outErr rc mF, v2AdStage3 Γ₁ st rt env outErr Q rc mF →
      v2AdStage3 Γ₂ st rt env outErr Q rc mF := fun st rt env outErr rc mF hs => by
    unfold v2AdStage3 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono (hC1 hs) (hS4 st rt env outErr)
    · rw [ite_eq_right h0] at hs ⊢; exact hS4 st rt env outErr rc mF hs
  have hS2 : ∀ st rt env outErr rc mF, v2AdStage2 Γ₁ st rt env outErr Q rc mF →
      v2AdStage2 Γ₂ st rt env outErr Q rc mF := fun st rt env outErr rc mF hs => by
    unfold v2AdStage2 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono (hC1 hs) (hS3 st rt env outErr)
    · rw [ite_eq_right h0] at hs ⊢; exact hS3 st rt env outErr rc mF hs
  have hTail : ∀ st tc rt pool env outErr mF, v2AdInitTail Γ₁ st tc rt pool env outErr Q mF →
      v2AdInitTail Γ₂ st tc rt pool env outErr Q mF := fun st tc rt pool env outErr mF ht => by
    unfold v2AdInitTail at ht ⊢
    refine v2Wr64_mono ht fun _ h => v2Wr64_mono h fun _ h => v2Wr64_mono h fun _ h =>
      v2Wr64_mono h fun _ h => v2Wr64_mono h fun _ h => v2Wr64_mono h fun _ h =>
      v2Wr64_mono h fun _ h => v2Wr64_mono h fun _ h => v2Rd64_mono h fun _ _ h =>
      v2Wr64_mono h fun _ h => v2Wr64_mono h fun _ h => v2Wr64_mono h fun _ h =>
      v2Wr64_mono h fun _ h => v2Wr32_mono h fun _ h => v2Wr32_mono h fun _ h =>
      v2Call_mono (hC0 h) fun () _ h => v2Call1_mono (hC1 h) fun ok _ h => ?_
    by_cases hok : ok = 0#32
    · rw [ite_eq_left hok] at h ⊢
      exact v2Call_mono (hC0 h) fun () _ h1 => hC0 h1
    · rw [ite_eq_right hok] at h ⊢
      unfold v2AdPipeline at h ⊢; exact v2Call1_mono (hC1 h) (hS2 st rt env outErr)
  have hInit : ∀ st tc rt pool env lps np it ct nc outErr mF,
      v2AdInitFields Γ₁ st tc rt pool env lps np it ct nc outErr Q mF →
      v2AdInitFields Γ₂ st tc rt pool env lps np it ct nc outErr Q mF :=
    fun st tc rt pool env lps np it ct nc outErr mF hi => by
      unfold v2AdInitFields at hi ⊢
      exact v2Wr64_mono hi fun _ h => v2Wr64_mono h fun _ h => v2Wr64_mono h fun _ h =>
        v2Rd64_mono h fun _ _ h => v2Wr64_mono h fun _ h => v2Rd64_mono h fun _ _ h =>
        v2Wr64_mono h fun _ h => v2Wr64_mono h fun _ h => v2Wr64_mono h fun _ h =>
        v2Wr64_mono h fun _ h => v2Call1_mono (hC1 h) fun _ _ h => v2Wr64_mono h fun _ h =>
        v2Call1_mono (hC1 h) fun _ _ h => v2Wr64_mono h fun _ h => v2Wr64_mono h fun _ h =>
        v2Wr64_mono h fun _ h => v2Wr64_mono h fun _ h => v2Wr64_mono h fun _ h =>
        v2Wr64_mono h fun _ h => v2Wr64_mono h fun _ h => v2Wr64_mono h fun _ h =>
        v2Wr32_mono h fun _ h => v2Wr32_mono h fun _ h => v2Wr32_mono h fun _ h =>
        v2Wr32_mono h fun _ h => v2Wr32_mono h fun _ h => v2Wr32_mono h fun _ h =>
        v2Wr32_mono h fun _ h => v2Wr32_mono h fun _ h =>
        hTail st tc rt pool env outErr _ h
  rcases xs with ⟨tc_ctx, rt, pool, env, decl, out_err, ⟨⟩⟩
  dsimp only [v2AdAddInductiveSpec] at h ⊢
  by_cases hnn : tc_ctx = 0#64 ∨ rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64
  · rw [ite_eq_left hnn] at h ⊢; exact h
  rw [ite_eq_right hnn] at h ⊢
  refine v2Call1_mono (hC1 h) fun scD _ h => ?_
  by_cases hsc : scD ≠ 0#32
  · rw [ite_eq_left hsc] at h ⊢; exact h
  rw [ite_eq_right hsc] at h ⊢
  refine v2Call1_mono (hC1 h) fun dk _ h => ?_
  by_cases hdk : dk ≠ 6#32
  · rw [ite_eq_left hdk] at h ⊢; exact h
  rw [ite_eq_right hdk] at h ⊢
  refine v2Call1_mono (hC1 h) fun iu _ h => ?_
  by_cases hiu : iu ≠ 0#32
  · rw [ite_eq_left hiu] at h ⊢; exact h
  rw [ite_eq_right hiu] at h ⊢
  refine v2Call1_mono (hC1 h) fun npb _ h => v2Call1_mono (hC1 h) fun scN _ h => ?_
  by_cases hscN : scN = 0#32
  · rw [ite_eq_left hscN] at h ⊢; exact h
  rw [ite_eq_right hscN] at h ⊢
  refine v2Call1_mono (hC1 h) fun tys _ h => ?_
  by_cases h16 : (16#64 : BitVec 64).ult (npb >>> 1) = true
  · rw [ite_eq_left h16] at h ⊢; exact h
  rw [ite_eq_right h16] at h ⊢
  refine v2Call1_mono (hC1 h) fun scT _ h => ?_
  by_cases hscT : scT ≠ 0#32
  · rw [ite_eq_left hscT] at h ⊢; exact h
  rw [ite_eq_right hscT] at h ⊢
  refine v2Call1_mono (hC1 h) fun tl _ h => v2Call1_mono (hC1 h) fun scTl _ h => ?_
  by_cases hscTl : scTl = 0#32
  · rw [ite_eq_left hscTl] at h ⊢; exact h
  rw [ite_eq_right hscTl] at h ⊢
  refine v2Call1_mono (hC1 h) fun lps _ h => v2Call1_mono (hC1 h) fun drc _ h => ?_
  by_cases hdrc : drc ≠ 0#32
  · rw [ite_eq_left hdrc] at h ⊢; exact h
  rw [ite_eq_right hdrc] at h ⊢
  refine v2Call1_mono (hC1 h) fun it _ h => v2Call1_mono (hC1 h) fun ct _ h =>
    v2Call1_mono (hC1 h) fun nc _ h => ?_
  by_cases h64 : (64#64 : BitVec 64).ult nc = true
  · rw [ite_eq_left h64] at h ⊢; exact h
  rw [ite_eq_right h64] at h ⊢
  refine v2Rd64_mono h fun pst _ h => ?_
  by_cases hpst : pst = 0#64
  · rw [ite_eq_left hpst] at h ⊢; exact h
  rw [ite_eq_right hpst] at h ⊢
  refine v2Call1_mono (hC1 h) fun st _ h => ?_
  by_cases hst : st = 0#64
  · rw [ite_eq_left hst] at h ⊢; exact h
  rw [ite_eq_right hst] at h ⊢
  exact hInit st tc_ctx rt pool env lps (npb >>> 1) it ct nc out_err _ h

public section

/-- **Compiled Base Safety Discharge of `v2AdAddInductiveSpec` on `sfV2IndCanonPreEnv`
(`v2AdAddInductiveSpec_of_safe_canon` — ZERO `hPreInd`!):**
discharges `v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) xs m Q False`
directly from `lkSfV2AdAddInductiveSpec rt pool xs m Q False` via MR 185's
`lk_sf_v2_ad_add_inductive_wired86_Γ1b_total_safe` + `v2AdAddInductiveSpec_of_funcWp`! -/
theorem v2AdAddInductiveSpec_of_safe_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {rt pool : BitVec 64} {xs m Q}
    (hSafe : lkSfV2AdAddInductiveSpec rt pool xs m Q (fun _ _ _ _ => False)) :
    v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) xs m Q
      (fun _ _ _ _ => False) := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB := hB128
  let Γ1bE := foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
    lkSfAccHookMod.fns
  let Γ2E := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2Plain Γ1bE
  have hTot := lk_sf_v2_ad_add_inductive_wired86_Γ1b_total_safe apiPlain RoState.empty
    sfBotCodeSpec sfBotCodeSpec rt pool hnd hB xs m Q (fun _ _ _ _ => False) hSafe
  unfold UnivV2SimpleIndSafeTop.sfV2SimpleIndEnv at hTot
  have hx2E : EnvXFree Γ2E := extendSemEnv_xFree _ _ _
  rw [sfV2Ind_split32_eq, foldFnEnv_append _ _ hx2E, foldFnEnv, foldFnEnv] at hTot
  dsimp only [extendFnEnv] at hTot
  have hnm : "lk_sf_v2_ad_add_inductive" = lk_sf_v2_ad_add_inductive.name := rfl
  rw [ite_eq_left hnm] at hTot
  obtain ⟨_, _, hwpRo⟩ := hTot
  have hwp : Func.wp (sfV2IndPreEnv RoState.empty sfBotCodeSpec Γ2E)
      lk_sf_v2_ad_add_inductive.body xs m Q (fun _ _ _ _ => False) :=
    (wp_iff_wpRoInd_empty _ m).mpr hwpRo
  have hxfE : EnvXFree (sfV2IndPreEnv RoState.empty sfBotCodeSpec Γ2E) := by
    unfold sfV2IndPreEnv
    exact foldFnEnv_xFree RoState.empty sfBotCodeSpec Γ2E sfV2IndPreFns
  have hSpecE := v2AdAddInductiveSpec_of_funcWp hxfE hwp
  let Γ1bR := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γ2R := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2Plain Γ1bR
  have h1bLe : Env.le Γ1bE Γ1bR :=
    lcs_foldFnEnv_roMono (lcs_sfCanonΓL1_roEmpty_le ro) lkSfAccHookMod.fns
  have h2Le : Env.le Γ2E Γ2R := fun g a b xs' m' P _ h => by
    dsimp only [Γ2E, Γ2R, extendSemEnv] at h ⊢
    by_cases hm : g ∈ lkSfTcEngineSccMod.fns.map Fn.name
    · rw [ite_eq_left hm] at h ⊢
      exact deps.hSemPlainMono _ _ h1bLe g a b xs' m' P _ h
    · rw [ite_eq_right hm] at h ⊢
      exact h1bLe g a b xs' m' P _ h
  have hPreLe : Env.le (sfV2IndPreEnv RoState.empty sfBotCodeSpec Γ2E)
      (sfV2IndPreEnv ro sfBotCodeSpec Γ2R) :=
    lcs_foldFnEnv_roMono h2Le sfV2IndPreFns
  have hCanLe := v2Obs_preEnv_wired86_le_canon deps hL2Sub ro hL1Le
  exact lcs_v2AdSpec_envSub (fun g a b xs' m' P E h =>
    hCanLe g a b xs' m' P E (hPreLe g a b xs' m' P E h)) hSpecE

/-! ## 2. `SfEnvLiveCore` Construction from Two-Zone Table-Aligned State -/

/-- **Unconditional `SfEnvLiveCore` Construction (`v2LiveCore_of_twoZone_aligned`):**
derives both hash-table soundness AND completeness directly from `V2IndObsEnvTableAligned` +
`v2ObsEnvSlotsMatch` + `v2ObsEnvMetaMatch` + `sfSafeEnvInv` + `v2HeapInv`, packing
`LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆ F` directly into
`∃ F_s, (SfEnvLiveCore rt H envRaw lkenv ⋆ F_s) m`! -/
theorem v2LiveCore_of_twoZone_aligned {rt envRaw : BitVec 64} {lkenv : LkEnv}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {R_bag : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed)
    (hInv : v2HeapInv H (bagAdd ed.bag R_bag))
    (hAl : V2IndObsEnvTableAligned m ed lkenv)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆ F) m) :
    ∃ F_s : Mem 64 → Prop, (SfEnvLiveCore rt H envRaw lkenv ⋆ F_s) m := by
  have hMemIff := (v2Obs_envTableAligned_iff_mem hEnv hInv hm).mp hAl
  have hSnd : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hu
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.2.1 h0).2.2.2.1] at hent; cases hent
    obtain ⟨nm, ci, hnm, hh, hci, hcn⟩ := (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 ent hent hu
    exact ⟨nm, ci, hnm, hh, hci, hcn, hSlot ent hent hu nm ci hnm hci⟩
  have hCmp : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci := by
    intro nm ci hfind
    obtain ⟨ent, hent, hu, hnm⟩ := (hMemIff nm).mpr (by rw [hfind]; rfl)
    obtain ⟨nm0, ci0, hnm0, hh0, hci0, _, hf0⟩ := hSnd ent hent hu
    have hEqN : nm0 = nm := liveNameIn_func hInv.1.1 hnm0 hnm
    subst hEqN
    rw [hfind] at hf0; injection hf0 with hEqC; subst hEqC
    exact ⟨ent, hent, hu, hnm0, hh0, hci0⟩
  obtain ⟨mZ, mRest, huZ, hdZ, ⟨_, hZ0⟩, hRest⟩ := sep_iff.mp (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (ed.mem (H, ext) envRaw ⋆ F)) m)
  have hPersEmp : LkPersistMem LkPersistMap.empty = emp := by
    funext mx; apply propext
    exact ⟨fun ⟨a, _, hdA, _, hE⟩ => by
        cases a with
        | nil => exact hE
        | cons p _ =>
          obtain ⟨o, ho⟩ := (hdA p).mpr List.mem_cons_self
          simp [LkPersistMap.empty] at ho,
      fun hm0 => ⟨[], List.nodup_nil, fun _ => by simp [LkPersistMap.empty],
        fun _ _ h => by simp [LkPersistMap.empty] at h, hm0⟩⟩
  rw [hPersEmp, sep_emp] at hZ0
  rcases hZ0 with ⟨regs, live, rm, addrsH, dsRest, dsCapBytes, hndH, _, _, hdomH, _, hdelLen,
    _, _, _, hcap0, hcapPos, hrawInLive, hobjWf, _, hmZ⟩
  have hSlLen : ed.slots.length = ed.cap.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.2.1 hes).1, (hEnv.2.1 hes).2.2.2.1]; rfl
    · exact (hEnv.2.2 hes).2.2.2.2.2.2.1
  have hCapEq0 : ed.cap = 0#64 → ed.es = 0#64 ∧ ed.len = 0#64 := fun hc0 => by
    by_cases hes : ed.es = 0#64
    · exact ⟨hes, (hEnv.2.1 hes).2.1⟩
    · have hpos := (hEnv.2.2 hes).1; rw [hc0] at hpos; exact absurd hpos (by decide)
  have hCapNe0 : ed.cap ≠ 0#64 → ed.es ≠ 0#64 ∧ (ed.cap &&& (ed.cap - 1#64)) = 0#64 ∧
      ed.cap.toNat < 2 ^ 59 ∧ ed.cap.toNat * 32 ≤ allocCap (ed.cap.toNat * 32) ∧
      allocCap (ed.cap.toNat * 32) ≤ 2 ^ 64 ∧
      live ed.es = some (allocCap (ed.cap.toNat * 32)) := by
    intro hne; have hes : ed.es ≠ 0#64 := fun h0 => hne (hEnv.2.1 h0).1
    have hE := hEnv.2.2 hes; have hTok := hE.2.2.2.2.2.1
    have hExtEs : ext ed.es = some (allocCap (ed.cap.toNat * 32)) := by
      obtain ⟨mE, _, _, _, hED, _⟩ := sep_iff.mp hRest
      unfold LkDecodeEnvData.mem at hED; rw [ite_eq_right hes, hTok] at hED; exact hED.2.1.1
    exact ⟨hes, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hrawInLive ed.es _ hExtEs⟩
  have hCntU : lkEnvCountUsed ed.slots = ed.len.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.2.1 hes).2.1, (hEnv.2.1 hes).2.2.2.1]; rfl
    · exact (hEnv.2.2 hes).2.2.2.2.2.2.2.1
  have hPwf : LkEnvProbeWf ed.slots := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.2.1 hes).2.2.2.1]; exact fun _ h => by simp at h
    · exact (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.1
  have hUnu : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64 := by
    intro ent hent hu
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.2.1 h0).2.2.2.1] at hent; cases hent
    exact (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.2.2.1 ent hent hu
  have hEnvPart : ∀ mE, ed.mem (H, ext) envRaw mE →
      (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
       (if ed.cap = 0#64 then emp
        else lkEnvSlots ed.es ed.slots ⋆
             region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
               (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32))) mE := by
    intro mE hmE; unfold LkDecodeEnvData.mem at hmE
    by_cases hc0 : ed.cap = 0#64
    · have hes : ed.es = 0#64 := (hCapEq0 hc0).1
      rw [ite_eq_left hes] at hmE; rw [ite_eq_left hc0, sep_emp, hes]; exact hmE.2.2
    · have hes : ed.es ≠ 0#64 := (hCapNe0 hc0).1
      have hTok := (hEnv.2.2 hes).2.2.2.2.2.1
      rw [ite_eq_right hes, hTok] at hmE; rw [ite_eq_right hc0]
      dsimp only [lkDecodeModel] at hmE
      unfold UnivDecodeBridgeWpBase.lkDecodeRawSlack at hmE; fperm hmE.2.2
  have hDelIdle :
      ∀ mx, lkDelStackMem rm [] dsRest dsCapBytes mx → LkDelStackIdleMem rm live mx := by
    intro mx hmx
    refine ⟨hdelLen, fun hc0 => ⟨(hcap0 hc0).1, by
      unfold lkDelStackMem at hmx; rwa [ite_eq_left hc0] at hmx⟩, fun hcp => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hcapPos hcp
    refine ⟨dsRest, dsCapBytes, h1, h2, h3, h4, by simpa using h5, ?_⟩
    unfold lkDelStackMem at hmx; rw [ite_eq_right (by omega)] at hmx
    simpa only [List.nil_append] using hmx
  have hFull0 : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      ed.mem (H, ext) envRaw ⋆ F) m := by
    have t := sep_iff.mpr ⟨mZ, mRest, huZ, hdZ, hmZ, hRest⟩; fperm t
  have hFull2 := sep_mono (P := ed.mem (H, ext) envRaw) hEnvPart (by fperm hFull0)
  refine ⟨lkHeapObjsMem LkHeapMap.empty [] ⋆ F, ?_⟩
  exact sep_mono
    (P := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆
      lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
      (if ed.cap = 0#64 then emp
       else lkEnvSlots ed.es ed.slots ⋆
            region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
              (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)))
    (P' := SfEnvLiveCore rt H envRaw lkenv)
    (fun _ hx => ⟨ed.es, ed.cap, ed.len, ed.tombs, ed.ver, ed.upGen, ed.qi, ed.tl, ed.slots,
      regs, live, rm, addrsH, hndH, hdomH, fun p o hp => by
        have hw := hobjWf p o (Or.inl hp)
        exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
          hInv.1.2.2.2.2.2.1 p o hp, hw.2.2.2.2.2.2⟩,
      hEnv.1, hQi, hTl, hSlLen, hCapEq0, hCapNe0, hCntU, hPwf, hSnd, hCmp, hUnu, by
        have h1 := sep_mono (P := lkDelStackMem rm [] dsRest dsCapBytes) hDelIdle (by fperm hx)
        fperm h1⟩)
    (by fperm hFull2)

/-! ## 3. Clean-Bit Delta, Stage-6 (`lk_v2_ind_check_rec`), & Rollback-Free Destroy Preservation -/

/-- `LkEnvCleanBitDelta` preserves `V2IndObsEnvTableAligned`, `v2ObsEnvSlotsMatch`, and
`v2ObsEnvMetaMatch` identically (only high clean-cache bits change; `state &&& 3`, `name`,
`hash`, `cinfo`, `qi`, and `tl` are unchanged!). -/
theorem v2LiveCore_cleanBitDelta_preserves {rt envRaw : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {ed : LkDecodeEnvData} {slots' : List LkEnvSlot} {R : Bag}
    {lkenv : LkEnv} {F1 F2 : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hDelta : LkEnvCleanBitDelta ed.slots slots')
    (hEnv1 : sfSafeEnvInv (H, ext) envRaw ed)
    (hEnv2 : sfSafeEnvInv (H, ext) envRaw { ed with slots := slots' })
    (hInv1 : v2HeapInv H (bagAdd ed.bag R))
    (hInv2 : v2HeapInv H (bagAdd ({ ed with slots := slots' } : LkDecodeEnvData).bag R))
    (hm1 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆ F1) m1)
    (hm2 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      ({ ed with slots := slots' } : LkDecodeEnvData).mem (H, ext) envRaw ⋆ F2) m2)
    (hAl1 : V2IndObsEnvTableAligned m1 ed lkenv)
    (hSlot1 : v2ObsEnvSlotsMatch H ed lkenv) :
    V2IndObsEnvTableAligned m2 { ed with slots := slots' } lkenv ∧
    v2ObsEnvSlotsMatch H { ed with slots := slots' } lkenv := by
  have hMem1 := (v2Obs_envTableAligned_iff_mem hEnv1 hInv1 hm1).mp hAl1
  have hBit : ∀ (s : LkEnvSlot),
      ((s.state ||| 0x0000000100000000#64) &&& 3#64) = (s.state &&& 3#64) := fun s => by
    apply BitVec.eq_of_getLsbD_eq; intro i
    have h0 : ((0x0000000100000000#64 : BitVec 64) &&& 3#64).getLsbD i = false := by
      rw [show (0x0000000100000000#64 &&& 3#64) = 0#64 by decide]; exact BitVec.getLsbD_zero
    rw [BitVec.getLsbD_and] at h0
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases h3 : (3#64 : BitVec 64).getLsbD i
    · simp
    · rw [h3, Bool.and_true] at h0; simp [h0]
  have hSlotIff : ∀ i (hi1 : i < ed.slots.length) (hi2 : i < slots'.length),
      ((slots'[i]'hi2).state &&& 3#64) = ((ed.slots[i]'hi1).state &&& 3#64) ∧
      (slots'[i]'hi2).name = (ed.slots[i]'hi1).name ∧
      (slots'[i]'hi2).cinfo = (ed.slots[i]'hi1).cinfo := by
    intro i hi1 hi2
    rcases hDelta.2 i hi1 hi2 with heq | ⟨_, heq⟩
    · rw [heq]; exact ⟨rfl, rfl, rfl⟩
    · rw [heq]; exact ⟨hBit _, rfl, rfl⟩
  have hAl2 : V2IndObsEnvTableAligned m2 { ed with slots := slots' } lkenv := by
    refine (v2Obs_envTableAligned_iff_mem hEnv2 hInv2 hm2).mpr fun nm => ?_
    rw [← hMem1 nm]
    constructor
    · rintro ⟨s, hs, hu, hnm⟩
      obtain ⟨i, hi2, rfl⟩ := List.getElem_of_mem hs
      have hi1 : i < ed.slots.length := by rw [← hDelta.1]; exact hi2
      obtain ⟨hSt, hNm, _⟩ := hSlotIff i hi1 hi2
      exact ⟨ed.slots[i]'hi1, List.getElem_mem hi1, hSt ▸ hu, hNm ▸ hnm⟩
    · rintro ⟨s, hs, hu, hnm⟩
      obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hs
      have hi2 : i < slots'.length := by rw [hDelta.1]; exact hi1
      obtain ⟨hSt, hNm, _⟩ := hSlotIff i hi1 hi2
      exact ⟨slots'[i]'hi2, List.getElem_mem hi2, hSt.symm ▸ hu, hNm.symm ▸ hnm⟩
  have hSlot2 : v2ObsEnvSlotsMatch H { ed with slots := slots' } lkenv := by
    intro s hs hu nm ci hnm hci
    obtain ⟨i, hi2, rfl⟩ := List.getElem_of_mem hs
    have hi1 : i < ed.slots.length := by rw [← hDelta.1]; exact hi2
    obtain ⟨hSt, hNm, hCi⟩ := hSlotIff i hi1 hi2
    exact hSlot1 (ed.slots[i]'hi1) (List.getElem_mem hi1) (hSt ▸ hu) nm ci
      (hNm ▸ hnm) (hCi ▸ hci)
  exact ⟨hAl2, hSlot2⟩

end

private theorem lcs_preEnv_has_checkRec_safe
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (rt pool : BitVec 64) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_check_rec"
      (lkV2IndCheckRecSpec rt pool) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let Γ2 := sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro
  have hx2 : EnvXFree Γ2 := by unfold Γ2 sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
  have h86 := v2Obs_canon_has_l12_wired86 deps apiPlain hL2Sub ro hL1Le hB128
  have hSafe := v2Obs_canon_has_safe_preFns deps apiPlain hL2Sub ro rt pool hL1Le hB128
  let p30 : List Fn :=
    [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc, lk_sf_v2_free_tc,
     lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name,
     lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams, lk_v2_ind_check_no_mvar_fvar,
     lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
     lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check,
     lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq,
     lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app,
     lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg,
     lk_v2_ind_destroy, lk_v2_ind_add_const,
     lk_v2_ind_check_type, lk_v2_ind_check_flags_and_elim,
     lk_v2_ind_check_ctors, lk_v2_ind_declare_ind_ctors,
     lk_v2_ind_build_minor, lk_v2_ind_build_rule,
     lk_v2_ind_declare_rec]
  have hSp : sfV2IndPreFns = p30 ++ [lk_v2_ind_check_rec] := rfl
  let G30 := foldFnEnv ro sfBotCodeSpec Γ2 p30
  have hAg : ∀ {g as bs} {S : Spec as bs}, g ≠ "lk_v2_ind_check_rec" → Γc.Has g S → G30.Has g S :=
    fun hne hG xs m Q X hs => by
      have h0 := hG xs m Q X hs
      unfold Γc sfV2IndCanonPreEnv sfV2IndPreEnv at h0
      rw [hSp, foldFnEnv_append _ _ hx2, foldFnEnv, foldFnEnv] at h0
      dsimp only [extendFnEnv] at h0
      have hnm : "lk_v2_ind_check_rec" = lk_v2_ind_check_rec.name := rfl
      rwa [ite_eq_right (hnm ▸ hne)] at h0
  have hMkAppN : G30.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec := by
    let p10 : List Fn :=
      [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc, lk_sf_v2_free_tc,
       lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name,
       lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams, lk_v2_ind_check_no_mvar_fvar]
    let s11 : List Fn :=
      [lk_v2_ind_has_occ, lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check,
       lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for,
       lk_v2_ind_is_valid_app, lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg,
       lk_v2_ind_destroy, lk_v2_ind_add_const, lk_v2_ind_check_type,
       lk_v2_ind_check_flags_and_elim, lk_v2_ind_check_ctors, lk_v2_ind_declare_ind_ctors,
       lk_v2_ind_build_minor, lk_v2_ind_build_rule, lk_v2_ind_declare_rec]
    have hSp11 : p30 = p10 ++ lk_v2_ind_mk_app_n :: s11 := rfl
    have hAg10 : ∀ {g as bs} {S : Spec as bs}, g ∉ (lk_v2_ind_mk_app_n :: s11).map Fn.name →
        G30.Has g S → (foldFnEnv ro sfBotCodeSpec Γ2 p10).Has g S := fun hnin hG xs m Q X hs => by
      have h0 := hG xs m Q X hs; unfold G30 at h0
      rw [hSp11, foldFnEnv_append _ _ hx2, foldFnEnv_eq_of_not_mem hnin] at h0; exact h0
    intro xs m Q X hs; unfold G30
    rw [hSp11, foldFnEnv_append _ _ hx2, foldFnEnv_cons,
      foldFnEnv_eq_of_not_mem (by decide : "lk_v2_ind_mk_app_n" ∉ s11.map Fn.name)]
    dsimp only [extendFnEnv]
    have hnm : "lk_v2_ind_mk_app_n" = lk_v2_ind_mk_app_n.name := rfl
    rw [ite_eq_left hnm]
    refine ⟨rfl, rfl, wpRoInd_conseq (lcs_roEmpty_codeExtends ro) (fun _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => False.elim h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ m
      ((wp_iff_wpRoInd_empty _ m).mp ?_)⟩
    rcases h86 with ⟨hRt, hEL, _, _⟩
    rcases hRt with ⟨_, _, _, _, _, hInc, _⟩
    rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMkApp, _⟩
    exact lk_v2_ind_mk_app_n_wp _ (hAg10 (by decide) (hAg (by decide) hInc))
      (hAg10 (by decide) (hAg (by decide) hMkApp)) xs m Q (fun _ _ _ _ => False) hs
  have hHasOcc : G30.Has "lk_v2_ind_has_occ" lkV2IndHasOccSpec := by
    let p11 : List Fn :=
      [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc, lk_sf_v2_free_tc,
       lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name,
       lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams, lk_v2_ind_check_no_mvar_fvar,
       lk_v2_ind_mk_app_n]
    let s12 : List Fn :=
      [lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check,
       lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for,
       lk_v2_ind_is_valid_app, lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg,
       lk_v2_ind_destroy, lk_v2_ind_add_const, lk_v2_ind_check_type,
       lk_v2_ind_check_flags_and_elim, lk_v2_ind_check_ctors, lk_v2_ind_declare_ind_ctors,
       lk_v2_ind_build_minor, lk_v2_ind_build_rule, lk_v2_ind_declare_rec]
    have hSp12 : p30 = p11 ++ lk_v2_ind_has_occ :: s12 := rfl
    have hAg11 : ∀ {g as bs} {S : Spec as bs}, g ∉ (lk_v2_ind_has_occ :: s12).map Fn.name →
        G30.Has g S → (foldFnEnv ro sfBotCodeSpec Γ2 p11).Has g S := fun hnin hG xs m Q X hs => by
      have h0 := hG xs m Q X hs; unfold G30 at h0
      rw [hSp12, foldFnEnv_append _ _ hx2, foldFnEnv_eq_of_not_mem hnin] at h0; exact h0
    intro xs m Q X hs; unfold G30
    rw [hSp12, foldFnEnv_append _ _ hx2, foldFnEnv_cons,
      foldFnEnv_eq_of_not_mem (by decide : "lk_v2_ind_has_occ" ∉ s12.map Fn.name)]
    dsimp only [extendFnEnv]
    have hnm : "lk_v2_ind_has_occ" = lk_v2_ind_has_occ.name := rfl
    rw [ite_eq_left hnm]
    refine ⟨rfl, rfl, wpRoInd_conseq (lcs_roEmpty_codeExtends ro) (fun _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => False.elim h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ m
      ((wp_iff_wpRoInd_empty _ m).mp ?_)⟩
    rcases h86 with ⟨hRt, _, _, _⟩
    rcases hRt with ⟨hMal, hFree, hSc, hTag, hGet, _, _, _, _, _, hNeq, _⟩
    exact lk_v2_ind_has_occ_wp _ (hAg11 (by decide) (hAg (by decide) hSc))
      (hAg11 (by decide) (hAg (by decide) hMal)) (hAg11 (by decide) (hAg (by decide) hFree))
      (hAg11 (by decide) (hAg (by decide) hTag)) (hAg11 (by decide) (hAg (by decide) hGet))
      (hAg11 (by decide) (hAg (by decide) hNeq)) xs m Q (fun _ _ _ _ => False) hs
  have hValApp : G30.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec := by
    let p18 : List Fn :=
      [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc, lk_sf_v2_free_tc,
       lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name,
       lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams, lk_v2_ind_check_no_mvar_fvar,
       lk_v2_ind_mk_app_n, lk_v2_ind_has_occ, lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer,
       lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq,
       lk_v2_ind_mk_local_for]
    let s19 : List Fn :=
      [lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg, lk_v2_ind_destroy, lk_v2_ind_add_const,
       lk_v2_ind_check_type, lk_v2_ind_check_flags_and_elim, lk_v2_ind_check_ctors,
       lk_v2_ind_declare_ind_ctors, lk_v2_ind_build_minor, lk_v2_ind_build_rule,
       lk_v2_ind_declare_rec]
    have hSp19 : p30 = p18 ++ lk_v2_ind_is_valid_app :: s19 := rfl
    have hAg18 : ∀ {g as bs} {S : Spec as bs}, g ∉ (lk_v2_ind_is_valid_app :: s19).map Fn.name →
        G30.Has g S → (foldFnEnv ro sfBotCodeSpec Γ2 p18).Has g S := fun hnin hG xs m Q X hs => by
      have h0 := hG xs m Q X hs; unfold G30 at h0
      rw [hSp19, foldFnEnv_append _ _ hx2, foldFnEnv_eq_of_not_mem hnin] at h0; exact h0
    intro xs m Q X hs; unfold G30
    rw [hSp19, foldFnEnv_append _ _ hx2, foldFnEnv_cons,
      foldFnEnv_eq_of_not_mem (by decide : "lk_v2_ind_is_valid_app" ∉ s19.map Fn.name)]
    dsimp only [extendFnEnv]
    have hnm : "lk_v2_ind_is_valid_app" = lk_v2_ind_is_valid_app.name := rfl
    rw [ite_eq_left hnm]
    refine ⟨rfl, rfl, wpRoInd_conseq (lcs_roEmpty_codeExtends ro) (fun _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => False.elim h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ m
      ((wp_iff_wpRoInd_empty _ m).mp ?_)⟩
    rcases h86 with ⟨hRt, hEL, _, _⟩
    rcases hRt with ⟨_, _, hSc, hTag, hGet, _⟩
    rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hEqv, _⟩
    exact lk_v2_ind_is_valid_app_wp _ (hAg18 (by decide) (hAg (by decide) hSc))
      (hAg18 (by decide) (hAg (by decide) hTag)) (hAg18 (by decide) (hAg (by decide) hGet))
      (hAg18 (by decide) (hAg (by decide) hEqv)) (hAg18 (by decide) hHasOcc)
      xs m Q hs
  rcases h86 with ⟨hRt, hEL, hDC, hET⟩
  rcases hRt with ⟨_, _, hScal, hTag, hGet, hInc, hDec, _⟩
  rcases hEL with ⟨_, _, hLp2L, _, _, _, _, _, _, _, _, hInst, _, _, _, hMkC, hMkApp, _⟩
  rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCnm, hCty, hCiLps, hCiTy, _⟩
  rcases hET with ⟨_, hFindRt, _⟩
  rcases hSafe with ⟨hDecArr, _, _, _, hWhnf, hInfer, hCheck, _, hDefEq, hMkLoc, _⟩
  intro xs m Q X hs
  unfold sfV2IndCanonPreEnv sfV2IndPreEnv
  rw [hSp, foldFnEnv_append _ _ hx2, foldFnEnv, foldFnEnv]
  dsimp only [extendFnEnv]
  have hnm : "lk_v2_ind_check_rec" = lk_v2_ind_check_rec.name := rfl
  rw [ite_eq_left hnm]
  refine ⟨rfl, rfl, wpRoInd_conseq (lcs_roEmpty_codeExtends ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => False.elim h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ m
    ((wp_iff_wpRoInd_empty _ m).mp ?_)⟩
  exact lk_v2_ind_check_rec_wp
    (hAg (by decide) hScal) (hAg (by decide) hTag) (hAg (by decide) hDec)
    (hAg (by decide) hInc) (hAg (by decide) hDecArr) hValApp hMkAppN
    (hAg (by decide) hMkC) (hAg (by decide) hMkApp) (hAg (by decide) hGet)
    (hAg (by decide) hCnm) (hAg (by decide) hCty) (hAg (by decide) hFindRt)
    (hAg (by decide) hCiLps) (hAg (by decide) hCiTy) (hAg (by decide) hLp2L)
    (hAg (by decide) hMkLoc) (hAg (by decide) hInst) (hAg (by decide) hCheck)
    (hAg (by decide) hInfer) (hAg (by decide) hWhnf) (hAg (by decide) hDefEq)
    xs m Q (fun _ _ _ _ => False)
      (show lkV2IndCheckRecSpec rt pool xs m Q (fun _ _ _ _ => False) from hs)

public section

/-- **Stage-6 (`lk_v2_ind_check_rec`) `SfEnvLiveCore` Preservation on `sfV2IndCanonPreEnv`
(`v2LiveCore_checkRec_of_canon`):**
read-only Stage 6 leaves `ed0` completely unchanged and satisfies
`LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag Rkeep))) H0 H'`, preserving
`V2IndObsEnvTableAligned`, `v2ObsEnvSlotsMatch`, and `v2ObsEnvMetaMatch`! -/
theorem v2LiveCore_checkRec_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {rt pool st envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      mC nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd : BitVec 64}
    {tmpErr0 isK hasLE : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 indices added rulesArr lctxNodes : List (BitVec 64)}
    {H0 : LkHeapMap} {ext0 : AllocMap} {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData}
    {rest : Bag} {indNm recNmV pfxNm mCFid : LkName} {indConstE : LkExpr}
    {lvlUs : List LkLevel} {ctorList : List LkConstructor} {lkenv5 : LkEnv}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hnMinLe : nMin.toNat ≤ 64) (hctLe : ctorList.length ≤ 64)
    (hparL : params.length = 16) (htaL : ta0.length = 32) (hminL : minors.length = 64)
    (htiL : ti0.length = 16) (huiL : ui0.length = 16) (hbuL : bu0.length = 64)
    (huvL : uv0.length = 64) (hvvL : vv0.length = 64) (hxsL : xs0.length = 32)
    (hidxL : indices.length = 16) (haddL : added.length = 68) (hrulL : rulesArr.length = 64)
    (hngB : ngIdx0.toNat + 5000 ≤ 0xFFFFFFFF)
    (hArOk : ∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hCtors : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      ctorList ctors)
    (hCtorsR : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      ctors)
    (hIndNm : LiveNameIn H0 indName indNm)
    (hIndNmR : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indName)
    (hIndC : LiveExprIn H0 indConst indConstE)
    (hIndCR : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indConst)
    (hRecNm : LiveNameIn H0 recNm recNmV)
    (hRecNmR : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      recNm)
    (hLv : LiveLevelsIn H0 levels lvlUs) (hLvDb : ∀ u ∈ lvlUs, u.DepthBounded)
    (hLvR : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      levels)
    (hMc : LiveExprIn H0 mC (.fvar mCFid))
    (hMcR : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      mC)
    (hPfx : LiveNameIn H0 ngPfx pfxNm)
    (hPar : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (params[k]'hkl))
    (hMin : ∀ k (_hk : k < nMin.toNat) (hkl : k < minors.length),
      ∃ fid, LiveExprIn H0 (minors[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (minors[k]'hkl))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr0 H0 ext0 ed0 td0 lctxNodes
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr F))) m)
    (hAl : V2IndObsEnvTableAligned m ed0 lkenv5)
    (hSlot : v2ObsEnvSlotsMatch H0 ed0 lkenv5) :
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_rec" [i64] [i32] (st, ()) m
      (fun _ m' => ∃ (te' : BitVec 32) (ng' : BitVec 64) (ta' ti' bu' : List (BitVec 64))
          (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData),
        ta'.length = 32 ∧ ti'.length = 16 ∧ bu'.length = 64 ∧
        ng'.toNat ≤ ngIdx0.toNat + 5000 ∧
        LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag Rkeep))) H0 H' ∧
        (∀ q c, (q = stRaw ∨ q = envRaw ∨
          ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
              (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0
                (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
                  indices added rulesArr F))) mX → q ∈ mX) →
          q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) ∧
        v2IndTcPre st rt pool envRaw stRaw lh ln te' H' ext' ed0 td' lctxNodes
          (bagAdd (v2BagOfOptPtr ngPfx) rest)
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta'
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti' ui0 bu' uv0 vv0 xs0
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
                indices added rulesArr F))) m' ∧
        V2IndObsEnvTableAligned m' ed0 lkenv5 ∧
        v2ObsEnvSlotsMatch H' ed0 lkenv5)
      (fun _ _ _ _ => False) := by
  have hCR := lcs_preEnv_has_checkRec_safe deps apiPlain hL2Sub ro hL1Le hB128 rt pool
  refine hCR (st, ()) m _ (fun _ _ _ _ => False) ?_
  refine ⟨envRaw, stRaw, lh, ln, nparams, indName, indConst, ngPfx, ngIdx0, nindices, levels,
    recNm, mC, nMin, tmpFv, lparams, origTy, ctors, elimLvl, nIdxInit, mMaj, nAdd,
    tmpErr0, isK, hasLE, params, ta0, minors, ti0, ui0, bu0, uv0, vv0, xs0, indices, added,
    rulesArr, lctxNodes, H0, ext0, ed0, td0, rest, indNm, recNmV, pfxNm, mCFid, indConstE,
    lvlUs, ctorList, F,
    hst192, hst2352, hnpLe, hniLe, hnMinLe, hctLe, hparL, htaL, hminL, htiL, huiL, hbuL, huvL,
    hvvL, hxsL, hidxL, haddL, hrulL, hngB, hArOk, hCtors, hCtorsR, hIndNm, hIndNmR, hIndC, hIndCR,
    hRecNm, hRecNmR, hLv, hLvDb, hLvR, hMc, hMcR, hPfx, hPar, hMin, hPre,
    fun _ te' ng' ta' ti' bu' H' ext' td' m' hta' hti' hbu' hng' hLe' hExt' hPre' => ?_⟩
  have hLeE : LkHeapLeOn (HeapReach H0 (rcSupp ed0.bag)) H0 H' :=
    hLe'.anti fun _ hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
  have hSw : ∀ (A B C : Bag), bagAdd A (bagAdd B C) = bagAdd B (bagAdd A C) := fun A B C => by
    funext q; simp only [bagAdd]; omega
  have hAl' : V2IndObsEnvTableAligned m' ed0 lkenv5 :=
    v2Obs_envTableAligned_of_leOn hPre.2.2.2.1 hLeE
      (hSw td0.bag ed0.bag _ ▸ hPre.2.2.2.2.2.2.2.2.1)
      (hSw td'.bag ed0.bag _ ▸ hPre'.2.2.2.2.2.2.2.2.1)
      (by have hm := hPre.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm)
      (by have hm := hPre'.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm) hAl
  have hSlot' : v2ObsEnvSlotsMatch H' ed0 lkenv5 :=
    v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      hPre.2.2.2.1 hPre'.2.2.2.2.2.2.2.2.1.1.1 hLe' hSlot
  exact ⟨te', ng', ta', ti', bu', H', ext', td', hta', hti', hbu', hng', hLe', hExt', hPre',
    hAl', hSlot'⟩

private theorem lcs_destroy_free_st_liveCore {G21 : Env}
    {st rt pool envRaw tcSt hooks lparams nparams indType indName origTy ctors nctors levels
      indConst resLvl elimLvl recNm : BitVec 64}
    {isNz isImp isK hasPrj hasEta hasLE isRec tmpErr : BitVec 32}
    {nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv : BitVec 64}
    {params' indices' minors' added seenCtors tmpArgs tmpIdxs uIdxs bU uVec vVec xs rulesArr :
      List (BitVec 64)}
    {stCap : Nat} {H H13 : LkHeapMap} {ext : AllocMap} {R Rst : Bag} {ed : LkDecodeEnvData}
    {lkenv5 : LkEnv} {F : Mem 64 → Prop} {m m13 : Mem 64}
    (hFree21 : G21.Has "c0_mheap_free" c0MheapFreeSpec)
    (hstNe : st ≠ 0#64) (hcap4952 : 4952 ≤ stCap) (hstFit : st.toNat + stCap < 2 ^ 64)
    (hextSt : ext st = some stCap)
    (hpL' : params'.length = 16) (hiL' : indices'.length = 16) (hmL' : minors'.length = 64)
    (haL : added.length = 68) (hsL : seenCtors.length = 64) (htaL : tmpArgs.length = 32)
    (htiL : tmpIdxs.length = 16) (huiL : uIdxs.length = 16) (hbL : bU.length = 64)
    (huL : uVec.length = 64) (hvL : vVec.length = 64) (hxL : xs.length = 32)
    (hrL : rulesArr.length = 64)
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed)
    (hInv : v2HeapInv H (bagAdd ed.bag (bagAdd Rst R)))
    (hInv13 : v2HeapInv H13 (bagAdd ed.bag R))
    (hleAll : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag R))) H H13)
    (hFrEr : ∀ q c, (AllocMap.erase ext st) q = some c →
      q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨ (∀ mF, F mF → q ∈ mF))
    (hmCellSt : (cell64 st rt ⋆ (ed.mem (H, ext) envRaw ⋆ (fun _ => True))) m)
    (hm0Env : ∃ F0 : Mem 64 → Prop,
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆ F0) m)
    (hm13 : (LkTwoZoneExtInv rt H13 LkPersistMap.empty ext ⋆
      ed.mem (H, ext) envRaw ⋆
      v2IndStHdrMem st rt pool envRaw tcSt hooks lparams nparams indType indName origTy ctors
        nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE
        isRec tmpErr ⋆
      v2IndStCtxMem st 1#64 0#64 pool 1#64 0#64 nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
      v2IndStArrsMem st params' indices' minors' added seenCtors tmpArgs tmpIdxs uIdxs bU uVec
        vVec xs rulesArr tcSt ⋆
      region (st + 4952#64) (stCap - 4952) ⋆ F) m13)
    (hAl : V2IndObsEnvTableAligned m ed lkenv5)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenv5)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv5.quotInit) (hTl : ed.tl.toNat = lkenv5.trustLevel) :
    v2Call0 G21 "c0_mheap_free" [i64, i64] (rt, st, ())
      (fun m' => ∃ (H' : LkHeapMap),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag R))) H H' ∧
        sfSafeEnvInv (H', AllocMap.erase ext st) envRaw ed ∧
        v2HeapInv H' (bagAdd ed.bag R) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.erase ext st) ⋆
         ed.mem (H', AllocMap.erase ext st) envRaw ⋆ F) m' ∧
        (∃ F_s : Mem 64 → Prop, (SfEnvLiveCore rt H' envRaw lkenv5 ⋆ F_s) m')) m13 := by
  have hCellBase : ∀ {a v : BitVec 64} {mx : Mem 64}, cell64 a v mx → a ∈ mx := by
    intro a v mx hC; rw [← hC]
    exact (mem_At_iff _ _ _).mpr ⟨0, by rw [Int.toBytes_length]; omega, by simp⟩
  have hEnvEsNeSt : ed.es ≠ 0#64 → ed.es ≠ st := by
    intro hne hEq; subst hEq
    obtain ⟨mA, mB, _, hd, hC, hRest⟩ := sep_iff.mp hmCellSt
    obtain ⟨mE, _, huE, _, hEm, _⟩ := sep_iff.mp hRest
    have hInA : ed.es ∈ mA := hCellBase hC
    have hInE : ed.es ∈ mE := by
      unfold LkDecodeEnvData.mem at hEm; rw [ite_eq_right hne] at hEm
      have hTok := (hEnv.2.2 hne).2.2.2.2.2.1; rw [hTok] at hEm
      have hPos : 0 < ed.cap.toNat := (hEnv.2.2 hne).1
      have hLen : ed.slots.length = ed.cap.toNat := (hEnv.2.2 hne).2.2.2.2.2.2.1
      cases hsl : ed.slots with
      | nil => rw [hsl] at hLen; simp at hLen; omega
      | cons s0 ss =>
        rw [hsl] at hEm
        obtain ⟨mS, _, huS, _, hSm, _⟩ := sep_iff.mp (by
          unfold lkEnvSlots LkEnvSlot.atPtr at hEm; fperm hEm.2.2 :
          (cell64 ed.es s0.name ⋆ _) mE)
        rw [← huS, union_eq, mem_union_iff]; exact Or.inl (hCellBase hSm)
    have hInB : ed.es ∈ mB := by rw [← huE, union_eq, mem_union_iff]; exact Or.inl hInE
    have hNo := eq_empty_iff_forall_not_mem.mp hd ed.es
    rw [inter_eq, mem_inter_iff] at hNo; exact hNo ⟨hInA, hInB⟩
  have hmReg4952 : (region st 4952 ⋆ (LkTwoZoneExtInv rt H13 LkPersistMap.empty ext ⋆
      ed.mem (H, ext) envRaw ⋆ region (st + 4952#64) (stCap - 4952) ⋆ F)) m13 :=
    v2_indSt_to_region4952 hpL' hiL' hmL' haL hsL htaL htiL huiL hbL huL hvL hxL hrL
      (by unfold v2IndStArrsMem at hm13; fperm hm13)
  have hmRegCap : ((region st 4952 ⋆ region (st + 4952#64) (stCap - 4952)) ⋆
      (LkTwoZoneExtInv rt H13 LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆ F)) m13 := by
    fperm hmReg4952
  rw [region_merge_eq (n := stCap) (by omega) (by omega)] at hmRegCap
  let ext' := AllocMap.erase ext st
  have hEnvMemMono : ∀ mx, ed.mem (H, ext) envRaw mx → ed.mem (H13, ext') envRaw mx := by
    intro mx hmx; unfold LkDecodeEnvData.mem at hmx ⊢
    by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hmx ⊢; exact hmx
    · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hmx ⊢
      refine ⟨hmx.1, ⟨?_, hmx.2.1.2⟩, hmx.2.2⟩
      simp only [ext', AllocMap.erase, hEnvEsNeSt hes, ↓reduceIte]; exact hmx.2.1.1
  have hmEnvUpd : (LkTwoZoneExtInv rt H13 LkPersistMap.empty ext ⋆ region st stCap ⋆
      (ed.mem (H13, ext') envRaw ⋆ F)) m13 := by
    have h1 := sep_mono (fun _ => hEnvMemMono _) (by fperm hmRegCap); fperm h1
  have hFrFinal : LkExtFramed ext' (ed.mem (H13, ext') envRaw ⋆ F) := by
    intro q c hq mx hmx
    rcases hFrEr q c hq with rfl | ⟨hne, rfl⟩ | hF
    · exact sep_mem_of_left (P := ed.mem (H13, ext') q) hmx fun my hmy => by
        unfold LkDecodeEnvData.mem at hmy
        by_cases hes : ed.es = 0#64
        · rw [ite_eq_left hes] at hmy
          obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by
            unfold lkEnvFullMem lkEnvStructMem at hmy; fperm hmy.2.2 : (cell64 q 0#64 ⋆ _) my)
          rw [← hu, union_eq, mem_union_iff]; exact Or.inl (hCellBase h1)
        · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hmy
          obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by
            unfold lkEnvFullMem lkEnvStructMem at hmy; fperm hmy.2.2 : (cell64 q ed.es ⋆ _) my)
          rw [← hu, union_eq, mem_union_iff]; exact Or.inl (hCellBase h1)
    · exact sep_mem_of_left (P := ed.mem (H13, ext') envRaw) hmx fun my hmy => by
        unfold LkDecodeEnvData.mem at hmy; rw [ite_eq_right hne, (hEnv.2.2 hne).2.2.2.2.2.1] at hmy
        have hPos : 0 < ed.cap.toNat := (hEnv.2.2 hne).1
        have hLen : ed.slots.length = ed.cap.toNat := (hEnv.2.2 hne).2.2.2.2.2.2.1
        cases hsl : ed.slots with
        | nil => rw [hsl] at hLen; simp at hLen; omega
        | cons s0 ss =>
          rw [hsl] at hmy
          obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by
            unfold lkEnvSlots LkEnvSlot.atPtr at hmy; fperm hmy.2.2 :
            (cell64 ed.es s0.name ⋆ _) my)
          rw [← hu, union_eq, mem_union_iff]; exact Or.inl (hCellBase h1)
    · exact sep_mem_of_left (P := F) (by fperm hmx) hF
  refine ⟨_, hFree21 (rt, st, ()) m13 _ _
    (lkTwoZoneExt_free_buf hstNe (by omega) hextSt hFrFinal hmEnvUpd fun m14 hm14 => ?_),
    fun _ _ h => h⟩
  have hEnv13 : sfSafeEnvInv (H13, ext') envRaw ed :=
    sfSafeEnvInv_preserve (KeepRaw := fun q => ed.es ≠ 0#64 ∧ q = ed.es) hEnv
      (lkDecodePreservesOn_of_heapLeOn
        (hleAll.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        fun q c ⟨hne, hqe⟩ hraw => by
          subst hqe; simp only [ext', AllocMap.erase, hEnvEsNeSt hne, ↓reduceIte]; exact hraw)
      hInv13.1.1
  obtain ⟨F0, hm0⟩ := hm0Env
  have hAl13 : V2IndObsEnvTableAligned m14 ed lkenv5 :=
    v2Obs_envTableAligned_of_leOn hEnv
      (hleAll.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
      hInv hInv13 hm0 (by fperm hm14) hAl
  have hSlot13 : v2ObsEnvSlotsMatch H13 ed lkenv5 :=
    v2Obs_envSlotsMatch_mono (R := R) hEnv hInv13.1.1 hleAll hSlot
  exact ⟨H13, hleAll, hEnv13, hInv13, by fperm hm14,
    v2LiveCore_of_twoZone_aligned hEnv13 hInv13 hAl13 hSlot13 hQi hTl (by fperm hm14)⟩

private theorem lcs_destroy_opt7_core {G21 : Env}
    {st rt pool lh ln ngPfx ngIdx mMaj mC recNm elimLvl resLvl indConst levels : BitVec 64}
    {H4 : LkHeapMap} {ext : AllocMap} {R13 : Bag} {P_rest : Mem 64 → Prop} {m4 : Mem 64}
    {k : Mem 64 → Prop}
    (hDec21 : G21.Has "lk_dec" lkDecExtCoreSpec)
    (hLctxD21 : G21.Has "lk_lctx_destroy" v2LctxDestroySpec)
    (hNgD21 : G21.Has "lk_ngen_destroy" v2NgenDestroySpec)
    (hInv4 : v2HeapInv H4 (bagAdd (v2BagOfOptPtr mC)
      (bagAdd (v2BagOfOptPtr mMaj) (bagAdd (v2BagOfOptPtr recNm)
        (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfOptPtr resLvl)
          (bagAdd (v2BagOfOptPtr indConst) (bagAdd (v2BagOfOptPtr levels)
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R13))))))))))
    (hFr4 : LkExtFramed ext (cell64 (st + 240#64) mC ⋆ cell64 (st + 232#64) mMaj ⋆
      cell64 (st + 128#64) recNm ⋆ cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 112#64) resLvl ⋆
      cell64 (st + 104#64) indConst ⋆ cell64 (st + 96#64) levels ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ P_rest))
    (hm4 : (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext ⋆
      cell64 (st + 240#64) mC ⋆ cell64 (st + 232#64) mMaj ⋆
      cell64 (st + 128#64) recNm ⋆ cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 112#64) resLvl ⋆
      cell64 (st + 104#64) indConst ⋆ cell64 (st + 96#64) levels ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ P_rest) m4)
    (hk : ∀ H13 m13,
      LkHeapLeOn (HeapReach H4 (rcSupp R13)) H4 H13 →
      v2HeapInv H13 R13 →
      (LkTwoZoneExtInv rt H13 LkPersistMap.empty ext ⋆
        cell64 (st + 240#64) mC ⋆ cell64 (st + 232#64) mMaj ⋆
        cell64 (st + 128#64) recNm ⋆ cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 112#64) resLvl ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 96#64) levels ⋆
        sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ sfNameGenMem (st + 192#64) 1#64 0#64 ⋆
        P_rest) m13 → k m13) :
    v2IndDecOptField G21 st rt 240#64
      (v2IndDecOptField G21 st rt 232#64
        (v2IndDecOptField G21 st rt 128#64
          (v2IndDecOptField G21 st rt 120#64
            (v2IndDecOptField G21 st rt 112#64
              (v2IndDecOptField G21 st rt 104#64
                (v2IndDecOptField G21 st rt 96#64
                  (v2Call0 G21 "lk_lctx_destroy" [i64, i64] (rt, st + 168#64, ())
                    (v2Call0 G21 "lk_ngen_destroy" [i64, i64] (rt, st + 192#64, ())
                      k)))))))) m4 := by
  have hDecOpt : ∀ {off v : BitVec 64} {Rrem : Bag} {HA : LkHeapMap} {Fopt : Mem 64 → Prop}
      {mA : Mem 64} {k0 : Mem 64 → Prop},
      v2HeapInv HA (bagAdd (v2BagOfOptPtr v) Rrem) →
      LkExtFramed ext (cell64 (st + off) v ⋆ Fopt) →
      (LkTwoZoneExtInv rt HA LkPersistMap.empty ext ⋆ cell64 (st + off) v ⋆ Fopt) mA →
      (∀ HB mB, LkHeapLeOn (HeapReach HA (rcSupp Rrem)) HA HB → v2HeapInv HB Rrem →
        (LkTwoZoneExtInv rt HB LkPersistMap.empty ext ⋆ cell64 (st + off) v ⋆ Fopt) mB → k0 mB) →
      v2IndDecOptField G21 st rt off k0 mA := by
    intro off v Rrem HA Fopt mA k0 hInvA hFrA hmA hk0
    unfold v2IndDecOptField; refine ⟨v, _, by fperm hmA, ?_⟩; dsimp only
    by_cases hv : v ≠ 0#64
    · rw [ite_eq_left hv]
      have hInvRc : v2HeapInv HA (rcAdd1 Rrem v) :=
        (show bagAdd (v2BagOfOptPtr v) Rrem = rcAdd1 Rrem v from by
          funext q; simp only [rcAdd1, v2BagOfOptPtr, ite_eq_right hv, bagAdd, bagSingle]
          split <;> omega) ▸ hInvA
      exact ⟨_, hDec21 (rt, v, ()) mA _ _
        (v2HeapInv_dec hFrA hInvRc (by fperm hmA) fun _ HB mB hle _ hInvB hmB =>
          hk0 HB mB hle hInvB (by fperm hmB)), fun _ _ h => h⟩
    · rw [ite_eq_right hv]
      have hv0 : v = 0#64 := Classical.not_not.mp hv
      have hInvB : v2HeapInv HA Rrem :=
        (show bagAdd (v2BagOfOptPtr v) Rrem = Rrem from by
          funext q; simp only [hv0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega) ▸ hInvA
      exact hk0 HA mA (LkHeapLeOn.refl _ HA) hInvB hmA
  let OptRest := sfLocalCtxMem (st + 168#64) lh ln pool ⋆
    sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ P_rest
  refine hDecOpt (Fopt := cell64 (st + 232#64) mMaj ⋆ cell64 (st + 128#64) recNm ⋆
      cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 112#64) resLvl ⋆ cell64 (st + 104#64) indConst ⋆
      cell64 (st + 96#64) levels ⋆ OptRest) hInv4
    (fun q c hq mx hmx => hFr4 q c hq mx (by dsimp only [OptRest] at hmx; fperm hmx))
    (by dsimp only [OptRest]; fperm hm4) fun H5 m5 hle45 hInv5 hm5 => ?_
  refine hDecOpt (Fopt := cell64 (st + 240#64) mC ⋆ cell64 (st + 128#64) recNm ⋆
      cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 112#64) resLvl ⋆ cell64 (st + 104#64) indConst ⋆
      cell64 (st + 96#64) levels ⋆ OptRest) hInv5
    (fun q c hq mx hmx => hFr4 q c hq mx (by dsimp only [OptRest] at hmx; fperm hmx))
    (by fperm hm5) fun H6 m6 hle56 hInv6 hm6 => ?_
  refine hDecOpt (Fopt := cell64 (st + 240#64) mC ⋆ cell64 (st + 232#64) mMaj ⋆
      cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 112#64) resLvl ⋆ cell64 (st + 104#64) indConst ⋆
      cell64 (st + 96#64) levels ⋆ OptRest) hInv6
    (fun q c hq mx hmx => hFr4 q c hq mx (by dsimp only [OptRest] at hmx; fperm hmx))
    (by fperm hm6) fun H7 m7 hle67 hInv7 hm7 => ?_
  refine hDecOpt (Fopt := cell64 (st + 240#64) mC ⋆ cell64 (st + 232#64) mMaj ⋆
      cell64 (st + 128#64) recNm ⋆ cell64 (st + 112#64) resLvl ⋆ cell64 (st + 104#64) indConst ⋆
      cell64 (st + 96#64) levels ⋆ OptRest) hInv7
    (fun q c hq mx hmx => hFr4 q c hq mx (by dsimp only [OptRest] at hmx; fperm hmx))
    (by fperm hm7) fun H8 m8 hle78 hInv8 hm8 => ?_
  refine hDecOpt (Fopt := cell64 (st + 240#64) mC ⋆ cell64 (st + 232#64) mMaj ⋆
      cell64 (st + 128#64) recNm ⋆ cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 104#64) indConst ⋆
      cell64 (st + 96#64) levels ⋆ OptRest) hInv8
    (fun q c hq mx hmx => hFr4 q c hq mx (by dsimp only [OptRest] at hmx; fperm hmx))
    (by fperm hm8) fun H9 m9 hle89 hInv9 hm9 => ?_
  refine hDecOpt (Fopt := cell64 (st + 240#64) mC ⋆ cell64 (st + 232#64) mMaj ⋆
      cell64 (st + 128#64) recNm ⋆ cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 112#64) resLvl ⋆
      cell64 (st + 96#64) levels ⋆ OptRest) hInv9
    (fun q c hq mx hmx => hFr4 q c hq mx (by dsimp only [OptRest] at hmx; fperm hmx))
    (by fperm hm9) fun H10 m10 hle910 hInv10 hm10 => ?_
  refine hDecOpt (Fopt := cell64 (st + 240#64) mC ⋆ cell64 (st + 232#64) mMaj ⋆
      cell64 (st + 128#64) recNm ⋆ cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 112#64) resLvl ⋆
      cell64 (st + 104#64) indConst ⋆ OptRest) hInv10
    (fun q c hq mx hmx => hFr4 q c hq mx (by dsimp only [OptRest] at hmx; fperm hmx))
    (by fperm hm10) fun H11 m11 hle1011 hInv11 hm11 => ?_
  let F_lctx := cell64 (st + 240#64) mC ⋆ cell64 (st + 232#64) mMaj ⋆
    cell64 (st + 128#64) recNm ⋆ cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 112#64) resLvl ⋆
    cell64 (st + 104#64) indConst ⋆ cell64 (st + 96#64) levels ⋆
    sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ P_rest
  have hFr11 : LkExtFramed ext (sfLocalCtxMem (st + 168#64) lh ln pool ⋆ F_lctx) :=
    fun q c hq mx hmx => hFr4 q c hq mx (by dsimp only [F_lctx] at hmx; fperm hmx)
  refine ⟨_, hLctxD21 (rt, st + 168#64, ()) m11 _ _
    ⟨lh, ln, pool, H11, ext, bagAdd (v2BagOfOptPtr ngPfx) R13, F_lctx, hInv11, hFr11,
      by dsimp only [OptRest] at hm11; dsimp only [F_lctx]; fperm hm11,
      fun H12 m12 hle1112 _ hInv12 hm12 => ?_⟩, fun _ _ h => h⟩
  have hFr12 : LkExtFramed ext (sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ F_lctx) := by
    have hA : LkExtFramed ext (cell64 (st + 168#64) lh ⋆
        (cell64 (st + 176#64) ln ⋆ cell64 (st + 184#64) pool ⋆ F_lctx)) :=
      fun q c hq mx hmx => hFr11 q c hq mx (by
        unfold sfLocalCtxMem; simp only [BitVec.add_assoc]; fperm hmx)
    have hB := v2_extFramed_cell64_upd (v2 := 1#64) hA
    have hC : LkExtFramed ext (cell64 (st + 176#64) ln ⋆
        (cell64 (st + 168#64) 1#64 ⋆ cell64 (st + 184#64) pool ⋆ F_lctx)) :=
      fun q c hq mx hmx => hB q c hq mx (by fperm hmx)
    have hD := v2_extFramed_cell64_upd (v2 := 0#64) hC
    exact fun q c hq mx hmx => hD q c hq mx (by
      unfold sfLocalCtxMem at hmx; simp only [BitVec.add_assoc] at hmx; fperm hmx)
  let F_ng := cell64 (st + 240#64) mC ⋆ cell64 (st + 232#64) mMaj ⋆
    cell64 (st + 128#64) recNm ⋆ cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 112#64) resLvl ⋆
    cell64 (st + 104#64) indConst ⋆ cell64 (st + 96#64) levels ⋆
    sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ P_rest
  have hFr12ng : LkExtFramed ext (sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F_ng) :=
    fun q c hq mx hmx => hFr12 q c hq mx (by dsimp only [F_lctx, F_ng] at hmx ⊢; fperm hmx)
  refine ⟨_, hNgD21 (rt, st + 192#64, ()) m12 _ _
    ⟨ngPfx, ngIdx, H12, ext, R13, F_ng, hInv12, hFr12ng,
      by dsimp only [F_lctx] at hm12; dsimp only [F_ng]; fperm hm12,
      fun H13 m13 hle1213 _ hInv13 hm13 => ?_⟩, fun _ _ h => h⟩
  have hLeR13 : ∀ {HA HB : LkHeapMap} {S : Bag}, (∀ q, R13 q ≤ S q) →
      LkHeapLeOn (HeapReach HA (rcSupp S)) HA HB →
      LkHeapLeOn (HeapReach HB (rcSupp R13)) HB H13 →
      LkHeapLeOn (HeapReach HA (rcSupp R13)) HA H13 := fun hsub h1 h2 =>
    lkHeapLeOn_reach_trans
      (h1.anti fun _ hp => heapReach_mono_roots
        (fun q hq => by have := hsub q; simp only [rcSupp] at hq ⊢; omega) hp) h2
  have hle4_13 : LkHeapLeOn (HeapReach H4 (rcSupp R13)) H4 H13 :=
    hLeR13 (fun q => by simp only [bagAdd]; omega) hle45
      (hLeR13 (fun q => by simp only [bagAdd]; omega) hle56
      (hLeR13 (fun q => by simp only [bagAdd]; omega) hle67
      (hLeR13 (fun q => by simp only [bagAdd]; omega) hle78
      (hLeR13 (fun q => by simp only [bagAdd]; omega) hle89
      (hLeR13 (fun q => by simp only [bagAdd]; omega) hle910
      (hLeR13 (fun q => by simp only [bagAdd]; omega) hle1011
      (hLeR13 (fun q => by simp only [bagAdd]; omega) hle1112 hle1213)))))))
  exact hk H13 m13 hle4_13 hInv13 (by dsimp only [F_ng] at hm13; fperm hm13)

private theorem lcs_hdrCtx_split_opt7
    {st rt pool envRaw tcSt hooks lparams nparams indType indName origTy ctors nctors levels
      indConst resLvl elimLvl recNm : BitVec 64}
    {isNz isImp isK hasPrj hasEta hasLE isRec tmpErr : BitVec 32}
    {lh ln ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv : BitVec 64}
    {X : Mem 64 → Prop} {mx : Mem 64} :
    (v2IndStHdrMem st rt pool envRaw tcSt hooks lparams nparams indType indName origTy ctors
        nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE isRec
        tmpErr ⋆
      v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
      X) mx ↔
    (cell64 (st + 240#64) mC ⋆ cell64 (st + 232#64) mMaj ⋆
      cell64 (st + 128#64) recNm ⋆ cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 112#64) resLvl ⋆
      cell64 (st + 104#64) indConst ⋆ cell64 (st + 96#64) levels ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
      (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
       cell64 (st + 24#64) tcSt ⋆ cell64 (st + 32#64) hooks ⋆ cell64 (st + 40#64) lparams ⋆
       cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆ cell64 (st + 64#64) indName ⋆
       cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
       cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) isImp ⋆
       cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
       cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
       cell (t := i32) (st + 160#64) isRec ⋆ cell (t := i32) (st + 164#64) tmpErr ⋆
       cell64 (st + 208#64) nPInit ⋆ cell64 (st + 216#64) nIdx ⋆ cell64 (st + 224#64) nIdxInit ⋆
       cell64 (st + 248#64) nMin ⋆ cell64 (st + 256#64) nAdd ⋆ cell64 (st + 264#64) tmpFv ⋆
       X)) mx := by
  unfold v2IndStHdrMem v2IndStCtxMem; constructor <;> intro h <;> fperm h

private theorem lcs_hdr_cell_rt
    {st rt pool envRaw tcSt hooks lparams nparams indType indName origTy ctors nctors levels
      indConst resLvl elimLvl recNm : BitVec 64}
    {isNz isImp isK hasPrj hasEta hasLE isRec tmpErr : BitVec 32}
    {E X : Mem 64 → Prop} {mx : Mem 64}
    (h : (v2IndStHdrMem st rt pool envRaw tcSt hooks lparams nparams indType indName origTy ctors
        nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE isRec
        tmpErr ⋆ (E ⋆ X)) mx) :
    (cell64 st rt ⋆ (E ⋆ (fun _ => True))) mx := by
  obtain ⟨mH, mR, huH, hdH, hH, hR⟩ := sep_iff.mp h
  unfold v2IndStHdrMem at hH
  obtain ⟨mC0, mHRest, huC, hdC, hC0, _⟩ := sep_iff.mp (by fperm hH : (cell64 st rt ⋆ _) mH)
  have hComb : (cell64 st rt ⋆ (E ⋆ (Eq mHRest ⋆ X))) mx := by
    have t : ((cell64 st rt ⋆ Eq mHRest) ⋆ (E ⋆ X)) mx :=
      sep_iff.mpr ⟨mH, mR, huH, hdH, sep_iff.mpr ⟨mC0, mHRest, huC, hdC, hC0, rfl⟩, hR⟩
    fperm t
  exact sep_mono_r (fun _ hx => sep_mono_r (fun _ _ => trivial) hx) hComb

private theorem lcs_canon_destroy_enter
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {st rt pool : BitVec 64} {m : Mem 64} {Q : Post []}
    (hBody : ∀ (G21 : Env),
      G21.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec →
      G21.Has "lk_dec" lkDecExtCoreSpec →
      G21.Has "lk_lctx_destroy" v2LctxDestroySpec →
      G21.Has "lk_ngen_destroy" v2NgenDestroySpec →
      G21.Has "c0_mheap_free" c0MheapFreeSpec →
      v2IndDestroySpec G21 (st, 0#32, ()) m Q (fun _ _ _ _ => False)) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_destroy" [i64, i32] []
      (st, 0#32, ()) m Q (fun _ _ _ _ => False) := by
  have h86 := v2Obs_canon_has_l12_wired86 deps apiPlain hL2Sub ro hL1Le hB128
  have hSafe := v2Obs_canon_has_safe_preFns deps apiPlain hL2Sub ro rt pool hL1Le hB128
  let Γ2 := sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro
  have hx2 : EnvXFree Γ2 := by unfold Γ2 sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
  let p21 := lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns
  let suf22 := [lk_v2_ind_add_const, lk_v2_ind_check_type, lk_v2_ind_check_flags_and_elim,
    lk_v2_ind_check_ctors, lk_v2_ind_declare_ind_ctors] ++ lkSfV2IndBuildSrc_fns ++
    [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSp22 : sfV2IndPreFns = p21 ++ lk_v2_ind_destroy :: suf22 := rfl
  let G21 := foldFnEnv ro sfBotCodeSpec Γ2 p21
  have hAg : ∀ g as bs xs' m' Q' X',
      g ∈ ["lk_v2_ind_dec_arr", "lk_dec", "lk_lctx_destroy", "lk_ngen_destroy",
           "c0_mheap_free"] →
      sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro g as bs xs' m' Q' X' →
      G21 g as bs xs' m' Q' X' := by
    intro g as bs xs' m' Q' X' hmem hg
    have hnin : g ∉ (lk_v2_ind_destroy :: suf22).map Fn.name := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;> decide
    unfold sfV2IndCanonPreEnv sfV2IndPreEnv at hg
    rw [hSp22, foldFnEnv_append _ _ hx2, foldFnEnv_eq_of_not_mem hnin] at hg
    exact hg
  rcases h86 with ⟨hRt, hEL, _, _⟩
  rcases hRt with ⟨_, hFreeC, _, _, _, _, hDecC, _⟩
  rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLctxDC, _, _, _, _, _, _,
    _, hNgDC⟩
  unfold sfV2IndCanonPreEnv sfV2IndPreEnv
  rw [hSp22, foldFnEnv_append _ _ hx2, foldFnEnv_cons,
    foldFnEnv_eq_of_not_mem (by decide : "lk_v2_ind_destroy" ∉ suf22.map Fn.name)]
  dsimp only [extendFnEnv]
  have hnm : "lk_v2_ind_destroy" = lk_v2_ind_destroy.name := rfl
  rw [ite_eq_left hnm]
  refine ⟨rfl, rfl, wpRoInd_conseq (lcs_roEmpty_codeExtends ro)
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => False.elim h)
    (fun _ _ h => h) (fun _ _ _ _ h => h) _ m ((wp_iff_wpRoInd_empty _ m).mp ?_)⟩
  exact UnivV2SimpleIndSoundChecks.lk_v2_ind_destroy_wp (v2EnvSub_refl G21) (st, 0#32, ()) m Q
    (fun _ _ _ _ => False) (hBody G21
      (fun xs' m' Q' X' hs' => hAg _ _ _ _ _ _ _ (by simp) (hSafe.1 xs' m' Q' X' hs'))
      (fun xs' m' Q' X' hs' => hAg _ _ _ _ _ _ _ (by simp) (hDecC xs' m' Q' X' hs'))
      (fun xs' m' Q' X' hs' => hAg _ _ _ _ _ _ _ (by simp) (hLctxDC xs' m' Q' X' hs'))
      (fun xs' m' Q' X' hs' => hAg _ _ _ _ _ _ _ (by simp) (hNgDC xs' m' Q' X' hs'))
      (fun xs' m' Q' X' hs' => hAg _ _ _ _ _ _ _ (by simp) (hFreeC xs' m' Q' X' hs')))

private theorem lcs_arrs_split3 {st tcSt : BitVec 64}
    {params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec vVec xs rulesArr :
      List (BitVec 64)} {X : Mem 64 → Prop} {mx : Mem 64} :
    (v2IndStArrsMem st params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec vVec
        xs rulesArr tcSt ⋆ X) mx ↔
    (array64 (st + 272#64) params ⋆ array64 (st + 400#64) indices ⋆
      array64 (st + 528#64) minors ⋆
      (array64 (st + 1040#64) added ⋆ array64 (st + 1584#64) seenCtors ⋆
       array64 (st + 2096#64) tmpArgs ⋆ array64 (st + 2352#64) tmpIdxs ⋆
       array64 (st + 2480#64) uIdxs ⋆ array64 (st + 2608#64) bU ⋆
       array64 (st + 3120#64) uVec ⋆ array64 (st + 3632#64) vVec ⋆
       array64 (st + 4144#64) xs ⋆ array64 (st + 4400#64) rulesArr ⋆
       sfCtxMem (st + 4912#64) tcSt 0#64 64#64 128#64 0#32 0#32 ⋆ X)) mx := by
  unfold v2IndStArrsMem; constructor <;> intro h <;> fperm h

private theorem lcs_destroy_dec3_core {G21 : Env}
    {st rt pool lh ln ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv : BitVec 64}
    {params indices minors : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {R4 : Bag} {P_rest : Mem 64 → Prop} {m : Mem 64}
    {k : Mem 64 → Prop}
    (hDecArr21 : G21.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hpL : params.length = 16) (hiL : indices.length = 16) (hmL : minors.length = 64)
    (hnMin : nMin.toNat ≤ 64) (hnIdx : nIdxInit.toNat ≤ 16) (hnP : nPInit.toNat ≤ 16)
    (hInv : v2HeapInv H (bagAdd (v2BagOfArrPrefix nMin.toNat minors)
      (bagAdd (v2BagOfArrPrefix nIdxInit.toNat indices)
        (bagAdd (v2BagOfArrPrefix nPInit.toNat params) R4))))
    (hFr : LkExtFramed ext (v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC
      nMin nAdd tmpFv ⋆ array64 (st + 272#64) params ⋆ array64 (st + 400#64) indices ⋆
      array64 (st + 528#64) minors ⋆ P_rest))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
      array64 (st + 272#64) params ⋆ array64 (st + 400#64) indices ⋆
      array64 (st + 528#64) minors ⋆ P_rest) m)
    (hk : ∀ H4 m4,
      let params' := List.replicate nPInit.toNat 0#64 ++ params.drop nPInit.toNat
      let indices' := List.replicate nIdxInit.toNat 0#64 ++ indices.drop nIdxInit.toNat
      let minors' := List.replicate nMin.toNat 0#64 ++ minors.drop nMin.toNat
      LkHeapLeOn (HeapReach H (rcSupp R4)) H H4 →
      v2HeapInv H4 R4 →
      LkExtFramed ext (v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC
        nMin nAdd tmpFv ⋆ array64 (st + 272#64) params' ⋆ array64 (st + 400#64) indices' ⋆
        array64 (st + 528#64) minors' ⋆ P_rest) →
      (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext ⋆
        v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
        array64 (st + 272#64) params' ⋆ array64 (st + 400#64) indices' ⋆
        array64 (st + 528#64) minors' ⋆ P_rest) m4 → k m4) :
    v2Rd64 (st + 248#64) (fun nmin =>
      v2Call0 G21 "lk_v2_ind_dec_arr" [i64, i64, i64] (rt, st + 528#64, nmin, ()) fun m1 =>
        v2Rd64 (st + 224#64) (fun nidx =>
          v2Call0 G21 "lk_v2_ind_dec_arr" [i64, i64, i64] (rt, st + 400#64, nidx, ()) fun m2 =>
            v2Rd64 (st + 208#64) (fun npi =>
              v2Call0 G21 "lk_v2_ind_dec_arr" [i64, i64, i64] (rt, st + 272#64, npi, ()) k) m2)
          m1) m := by
  let Ctx := v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv
  let R3 := bagAdd (v2BagOfArrPrefix nPInit.toNat params) R4
  let R2 := bagAdd (v2BagOfArrPrefix nIdxInit.toNat indices) R3
  have hLeCons : ∀ {HA HB HC : LkHeapMap} {A B : Bag},
      LkHeapLeOn (HeapReach HA (rcSupp (bagAdd A B))) HA HB →
      LkHeapLeOn (HeapReach HB (rcSupp B)) HB HC →
      LkHeapLeOn (HeapReach HA (rcSupp B)) HA HC := fun h1 h2 =>
    lkHeapLeOn_reach_trans
      (h1.anti fun _ hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) h2
  refine ⟨nMin, _, by unfold v2IndStCtxMem at hm; fperm hm, ?_⟩
  let F_min := Ctx ⋆ array64 (st + 272#64) params ⋆ array64 (st + 400#64) indices ⋆ P_rest
  have hFrMin : LkExtFramed ext (array64 (st + 528#64) minors ⋆ F_min) :=
    fun q c hq mx hmx => hFr q c hq mx (by dsimp only [F_min, Ctx] at hmx; fperm hmx)
  refine ⟨_, hDecArr21 (rt, st + 528#64, nMin, ()) m _ _
    ⟨H, ext, R2, minors, F_min, by omega, by rw [hmL]; decide, hInv, hFrMin,
      by dsimp only [F_min, Ctx]; fperm hm, fun H2 m2 hle12 _ hInv2 hm2 => ?_⟩, fun _ _ h => h⟩
  let minors' := List.replicate nMin.toNat 0#64 ++ minors.drop nMin.toNat
  have hmL' : minors'.length = 64 := by simp [minors']; omega
  have hFr2A := v2_extFramed_array64_len (hmL.trans hmL'.symm) hFrMin
  refine ⟨nIdxInit, _,
    by dsimp only [F_min, Ctx] at hm2; unfold v2IndStCtxMem at hm2; fperm hm2, ?_⟩
  let F_idx := Ctx ⋆ array64 (st + 272#64) params ⋆ array64 (st + 528#64) minors' ⋆ P_rest
  have hFrIdx : LkExtFramed ext (array64 (st + 400#64) indices ⋆ F_idx) :=
    fun q c hq mx hmx => hFr2A q c hq mx (by dsimp only [F_idx, F_min] at hmx ⊢; fperm hmx)
  refine ⟨_, hDecArr21 (rt, st + 400#64, nIdxInit, ()) m2 _ _
    ⟨H2, ext, R3, indices, F_idx, by omega, by rw [hiL]; decide, hInv2, hFrIdx,
      by dsimp only [F_min] at hm2; dsimp only [F_idx]; fperm hm2,
      fun H3 m3 hle23 _ hInv3 hm3 => ?_⟩, fun _ _ h => h⟩
  let indices' := List.replicate nIdxInit.toNat 0#64 ++ indices.drop nIdxInit.toNat
  have hiL' : indices'.length = 16 := by simp [indices']; omega
  have hFr3A := v2_extFramed_array64_len (hiL.trans hiL'.symm) hFrIdx
  refine ⟨nPInit, _, by dsimp only [F_idx, Ctx] at hm3; unfold v2IndStCtxMem at hm3; fperm hm3, ?_⟩
  let F_par := Ctx ⋆ array64 (st + 400#64) indices' ⋆ array64 (st + 528#64) minors' ⋆ P_rest
  have hFrPar : LkExtFramed ext (array64 (st + 272#64) params ⋆ F_par) :=
    fun q c hq mx hmx => hFr3A q c hq mx (by dsimp only [F_par, F_idx] at hmx ⊢; fperm hmx)
  refine ⟨_, hDecArr21 (rt, st + 272#64, nPInit, ()) m3 _ _
    ⟨H3, ext, R4, params, F_par, by omega, by rw [hpL]; decide, hInv3, hFrPar,
      by dsimp only [F_idx] at hm3; dsimp only [F_par]; fperm hm3,
      fun H4 m4 hle34 _ hInv4 hm4 => ?_⟩, fun _ _ h => h⟩
  let params' := List.replicate nPInit.toNat 0#64 ++ params.drop nPInit.toNat
  have hpL' : params'.length = 16 := by simp [params']; omega
  have hFr4A := v2_extFramed_array64_len (hpL.trans hpL'.symm) hFrPar
  exact hk H4 m4
    (lkHeapLeOn_reach_trans
      (hle12.anti fun _ hp => heapReach_mono_roots
        (fun q hq => by simp only [R2, R3, rcSupp, bagAdd] at hq ⊢; omega) hp)
      (hLeCons hle23 hle34)) hInv4
    (fun q c hq mx hmx => hFr4A q c hq mx (by dsimp only [F_par, Ctx]; fperm hmx))
    (by dsimp only [F_par, Ctx] at hm4; fperm hm4)

/-- **Rollback-Free `lk_v2_ind_destroy(st, 0#32)` `SfEnvLiveCore` Preservation
(`v2LiveCore_destroy_noRb_of_canon`):**
steps `lk_v2_ind_destroy(st, 0#32)` directly via `v2IndDestroySpec` (`doRb = 0#32` skips the
rollback loop completely, leaving `ed` untouched and freeing `st`), preserving
`V2IndObsEnvTableAligned`, `v2ObsEnvSlotsMatch`, and `v2ObsEnvMetaMatch`, and producing
`∃ F_s, (SfEnvLiveCore rt H' envRaw lkenv5 ⋆ F_s) m'`! -/
theorem v2LiveCore_destroy_noRb_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {st rt pool envRaw tcSt hooks lparams nparams indType indName origTy ctors nctors levels
      indConst resLvl elimLvl recNm : BitVec 64}
    {isNz isImp isK hasPrj hasEta hasLE isRec tmpErr : BitVec 32}
    {lh ln ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv : BitVec 64}
    {params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec vVec xs rulesArr :
      List (BitVec 64)}
    {stCap : Nat} {H : LkHeapMap} {ext : AllocMap} {R : Bag} {ed : LkDecodeEnvData}
    {lkenv5 : LkEnv} {F : Mem 64 → Prop} {m : Mem 64}
    (hstNe : st ≠ 0#64) (hcap4952 : 4952 ≤ stCap) (hstFit : st.toNat + stCap < 2 ^ 64)
    (hextSt : ext st = some stCap)
    (hpL : params.length = 16) (hiL : indices.length = 16) (hmL : minors.length = 64)
    (haL : added.length = 68) (hsL : seenCtors.length = 64) (htaL : tmpArgs.length = 32)
    (htiL : tmpIdxs.length = 16) (huiL : uIdxs.length = 16) (hbL : bU.length = 64)
    (huL : uVec.length = 64) (hvL : vVec.length = 64) (hxL : xs.length = 32)
    (hrL : rulesArr.length = 64)
    (hnMin : nMin.toNat ≤ 64) (hnIdx : nIdxInit.toNat ≤ 16) (hnP : nPInit.toNat ≤ 16)
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed)
    (hInv : v2HeapInv H (bagAdd ed.bag
      (bagAdd (v2IndStBag minors indices params nMin nIdxInit nPInit mC mMaj recNm elimLvl
        resLvl indConst levels lh ngPfx) R)))
    (hFr : LkExtFramed ext (ed.mem (H, ext) envRaw ⋆
      (v2IndStHdrMem st rt pool envRaw tcSt hooks lparams nparams indType indName origTy ctors
        nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE
        isRec tmpErr ⋆
       v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
       v2IndStArrsMem st params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec
        vVec xs rulesArr tcSt ⋆
       region (st + 4952#64) (stCap - 4952)) ⋆ F))
    (hFrEr : ∀ q c, (AllocMap.erase ext st) q = some c →
      q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨ (∀ mF, F mF → q ∈ mF))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆
      (v2IndStHdrMem st rt pool envRaw tcSt hooks lparams nparams indType indName origTy ctors
        nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE
        isRec tmpErr ⋆
       v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
       v2IndStArrsMem st params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec
        vVec xs rulesArr tcSt ⋆
       region (st + 4952#64) (stCap - 4952)) ⋆ F) m)
    (hAl : V2IndObsEnvTableAligned m ed lkenv5)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenv5)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv5.quotInit) (hTl : ed.tl.toNat = lkenv5.trustLevel) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_destroy" [i64, i32] []
      (st, 0#32, ()) m
      (fun _ m' => ∃ (H' : LkHeapMap),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag R))) H H' ∧
        sfSafeEnvInv (H', AllocMap.erase ext st) envRaw ed ∧
        v2HeapInv H' (bagAdd ed.bag R) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.erase ext st) ⋆
         ed.mem (H', AllocMap.erase ext st) envRaw ⋆ F) m' ∧
        (∃ F_s : Mem 64 → Prop, (SfEnvLiveCore rt H' envRaw lkenv5 ⋆ F_s) m'))
      (fun _ _ _ _ => False) := by
  refine lcs_canon_destroy_enter deps apiPlain hL2Sub ro hL1Le hB128 (rt := rt) (pool := pool)
    fun G21 hDecArr21 hDec21 hLctxD21 hNgD21 hFree21 => ?_
  dsimp only [v2IndDestroySpec]
  have hHdrRt : (cell64 st rt ⋆ (ed.mem (H, ext) envRaw ⋆ (fun _ => True))) m :=
    lcs_hdr_cell_rt (by fperm hm)
  refine ⟨rt, _, hHdrRt, ?_⟩
  dsimp only
  rw [ite_eq_right (by decide : ¬ (0#32 ≠ 0#32))]
  unfold v2IndDestroyAfterRb
  let R13 := bagAdd ed.bag R
  let R4 := bagAdd (v2BagOfOptPtr mC) (bagAdd (v2BagOfOptPtr mMaj) (bagAdd (v2BagOfOptPtr recNm)
    (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
      (bagAdd (v2BagOfOptPtr levels) (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) R13))))))))
  let Hdr := v2IndStHdrMem st rt pool envRaw tcSt hooks lparams nparams indType indName origTy
    ctors nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE isRec
    tmpErr
  let Ctx := v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv
  let ArrTail := array64 (st + 1040#64) added ⋆ array64 (st + 1584#64) seenCtors ⋆
    array64 (st + 2096#64) tmpArgs ⋆ array64 (st + 2352#64) tmpIdxs ⋆
    array64 (st + 2480#64) uIdxs ⋆ array64 (st + 2608#64) bU ⋆
    array64 (st + 3120#64) uVec ⋆ array64 (st + 3632#64) vVec ⋆
    array64 (st + 4144#64) xs ⋆ array64 (st + 4400#64) rulesArr ⋆
    sfCtxMem (st + 4912#64) tcSt 0#64 64#64 128#64 0#32 0#32 ⋆ region (st + 4952#64) (stCap - 4952)
  have hInvMin : v2HeapInv H (bagAdd (v2BagOfArrPrefix nMin.toNat minors)
      (bagAdd (v2BagOfArrPrefix nIdxInit.toNat indices)
        (bagAdd (v2BagOfArrPrefix nPInit.toNat params) R4))) :=
    (show bagAdd ed.bag (bagAdd (v2IndStBag minors indices params nMin nIdxInit nPInit mC mMaj
        recNm elimLvl resLvl indConst levels lh ngPfx) R) =
      bagAdd (v2BagOfArrPrefix nMin.toNat minors)
        (bagAdd (v2BagOfArrPrefix nIdxInit.toNat indices)
          (bagAdd (v2BagOfArrPrefix nPInit.toNat params) R4)) from by
      funext q; unfold v2IndStBag R4 R13 bagAdd; omega) ▸ hInv
  let P3 := ed.mem (H, ext) envRaw ⋆ Hdr ⋆ ArrTail ⋆ F
  have hArrSp : ∀ (ps is ms : List (BitVec 64)) (X : Mem 64 → Prop) (mx : Mem 64),
      (v2IndStArrsMem st ps is ms added seenCtors tmpArgs tmpIdxs uIdxs bU uVec vVec xs rulesArr
          tcSt ⋆ region (st + 4952#64) (stCap - 4952) ⋆ X) mx ↔
      (array64 (st + 272#64) ps ⋆ array64 (st + 400#64) is ⋆ array64 (st + 528#64) ms ⋆
        (ArrTail ⋆ X)) mx := fun ps is ms X mx => by
    have h := lcs_arrs_split3 (st := st) (tcSt := tcSt) (params := ps) (indices := is)
      (minors := ms) (added := added) (seenCtors := seenCtors) (tmpArgs := tmpArgs)
      (tmpIdxs := tmpIdxs) (uIdxs := uIdxs) (bU := bU) (uVec := uVec) (vVec := vVec)
      (xs := xs) (rulesArr := rulesArr) (X := region (st + 4952#64) (stCap - 4952) ⋆ X) (mx := mx)
    exact ⟨fun hx => by have h1 := h.mp (by fperm hx); dsimp only [ArrTail]; fperm h1,
      fun hx => by
        have h1 := h.mpr (by dsimp only [ArrTail] at hx; fperm hx); fperm h1⟩
  have hmDec3 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      Ctx ⋆ array64 (st + 272#64) params ⋆ array64 (st + 400#64) indices ⋆
      array64 (st + 528#64) minors ⋆ P3) m := by
    have h0 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        (v2IndStArrsMem st params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec
          vVec xs rulesArr tcSt ⋆ region (st + 4952#64) (stCap - 4952) ⋆
          (ed.mem (H, ext) envRaw ⋆ Hdr ⋆ Ctx ⋆ F))) m := by
      dsimp only [Hdr, Ctx]; fperm hm
    have h1 := sep_mono_r (fun mx hmx =>
      (hArrSp params indices minors (ed.mem (H, ext) envRaw ⋆ Hdr ⋆ Ctx ⋆ F) mx).mp hmx) h0
    dsimp only [P3]; fperm h1
  refine lcs_destroy_dec3_core (P_rest := P3) hDecArr21 hpL hiL hmL hnMin hnIdx hnP hInvMin
    (fun q c hq mx hmx => hFr q c hq mx (by
      have h1 := (hArrSp params indices minors (ed.mem (H, ext) envRaw ⋆ Hdr ⋆ Ctx ⋆ F) mx).mpr
        (by dsimp only [P3, Ctx] at hmx; fperm hmx)
      dsimp only [Hdr, Ctx] at h1; fperm h1))
    hmDec3
    fun H4 m4 hle04 hInv4 hFr4 hm4 => ?_
  let params' := List.replicate nPInit.toNat 0#64 ++ params.drop nPInit.toNat
  let indices' := List.replicate nIdxInit.toNat 0#64 ++ indices.drop nIdxInit.toNat
  let minors' := List.replicate nMin.toNat 0#64 ++ minors.drop nMin.toNat
  have hpL' : params'.length = 16 := by simp [params']; omega
  have hiL' : indices'.length = 16 := by simp [indices']; omega
  have hmL' : minors'.length = 64 := by simp [minors']; omega
  let X4 := ed.mem (H, ext) envRaw ⋆ array64 (st + 272#64) params' ⋆
    array64 (st + 400#64) indices' ⋆ array64 (st + 528#64) minors' ⋆ ArrTail ⋆ F
  have hSplit4 : ∀ mx, (Hdr ⋆ Ctx ⋆ X4) mx ↔ _ := fun mx =>
    lcs_hdrCtx_split_opt7 (st := st) (rt := rt) (pool := pool) (envRaw := envRaw) (tcSt := tcSt)
      (hooks := hooks) (lparams := lparams) (nparams := nparams) (indType := indType)
      (indName := indName) (origTy := origTy) (ctors := ctors) (nctors := nctors) (levels := levels)
      (indConst := indConst) (resLvl := resLvl) (elimLvl := elimLvl) (recNm := recNm) (isNz := isNz)
      (isImp := isImp) (isK := isK) (hasPrj := hasPrj) (hasEta := hasEta) (hasLE := hasLE)
      (isRec := isRec) (tmpErr := tmpErr) (lh := lh) (ln := ln) (ngPfx := ngPfx) (ngIdx := ngIdx)
      (nPInit := nPInit) (nIdx := nIdx) (nIdxInit := nIdxInit) (mMaj := mMaj) (mC := mC)
      (nMin := nMin) (nAdd := nAdd) (tmpFv := tmpFv) (X := X4) (mx := mx)
  have hm4' : (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext ⋆ (Hdr ⋆ Ctx ⋆ X4)) m4 := by
    dsimp only [P3, X4, Ctx] at hm4 ⊢; fperm hm4
  let P4_rest := cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
    cell64 (st + 24#64) tcSt ⋆ cell64 (st + 32#64) hooks ⋆ cell64 (st + 40#64) lparams ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
    cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) isImp ⋆
    cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
    cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
    cell (t := i32) (st + 160#64) isRec ⋆ cell (t := i32) (st + 164#64) tmpErr ⋆
    cell64 (st + 208#64) nPInit ⋆ cell64 (st + 216#64) nIdx ⋆ cell64 (st + 224#64) nIdxInit ⋆
    cell64 (st + 248#64) nMin ⋆ cell64 (st + 256#64) nAdd ⋆ cell64 (st + 264#64) tmpFv ⋆ X4
  refine lcs_destroy_opt7_core (P_rest := P4_rest) hDec21 hLctxD21 hNgD21 hInv4
    (fun q c hq mx hmx => hFr4 q c hq mx (by
      have h1 := (hSplit4 mx).mpr hmx
      dsimp only [P3, X4, Ctx] at h1 ⊢; fperm h1))
    (by have h := sep_mono_r (fun mx hmx => (hSplit4 mx).mp hmx) hm4'; fperm h)
    fun H13 m13 hle4_13 hInv13 hm13 => ?_
  have hleAll : LkHeapLeOn (HeapReach H (rcSupp R13)) H H13 :=
    lkHeapLeOn_reach_trans
      (hle04.anti fun _ hp => heapReach_mono_roots
        (fun q hq => by simp only [R4, rcSupp, bagAdd] at hq ⊢; omega) hp) hle4_13
  have hm13_r : (LkTwoZoneExtInv rt H13 LkPersistMap.empty ext ⋆
      (cell64 (st + 240#64) mC ⋆ cell64 (st + 232#64) mMaj ⋆
       cell64 (st + 128#64) recNm ⋆ cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 112#64) resLvl ⋆
       cell64 (st + 104#64) indConst ⋆ cell64 (st + 96#64) levels ⋆
       sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ sfNameGenMem (st + 192#64) 1#64 0#64 ⋆
       P4_rest)) m13 := by fperm hm13
  have hm13' : (LkTwoZoneExtInv rt H13 LkPersistMap.empty ext ⋆
      (Hdr ⋆ v2IndStCtxMem st 1#64 0#64 pool 1#64 0#64 nPInit nIdx nIdxInit mMaj mC nMin
        nAdd tmpFv ⋆
       X4)) m13 :=
    sep_mono_r (fun mx hmx => (lcs_hdrCtx_split_opt7 (X := X4) (mx := mx)).mpr hmx) hm13_r
  have hm13_a : (LkTwoZoneExtInv rt H13 LkPersistMap.empty ext ⋆
      (array64 (st + 272#64) params' ⋆ array64 (st + 400#64) indices' ⋆
       array64 (st + 528#64) minors' ⋆ (ArrTail ⋆
       (ed.mem (H, ext) envRaw ⋆ Hdr ⋆
        v2IndStCtxMem st 1#64 0#64 pool 1#64 0#64 nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
        F)))) m13 := by dsimp only [X4] at hm13'; fperm hm13'
  have hm13_f := sep_mono_r (fun mx hmx =>
    (hArrSp params' indices' minors' (ed.mem (H, ext) envRaw ⋆ Hdr ⋆
      v2IndStCtxMem st 1#64 0#64 pool 1#64 0#64 nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
      F) mx).mpr hmx) hm13_a
  exact lcs_destroy_free_st_liveCore hFree21 hstNe hcap4952 hstFit hextSt hpL' hiL' hmL' haL hsL
    htaL htiL huiL hbL huL hvL hxL hrL hEnv hInv hInv13 hleAll hFrEr hHdrRt ⟨_, by fperm hm⟩
    (by dsimp only [Hdr] at hm13_f; fperm hm13_f) hAl hSlot hQi hTl

end

#assert_std3 v2AdAddInductiveSpec_of_funcWp
#assert_std3 v2AdAddInductiveSpec_of_safe_canon
#assert_std3 v2LiveCore_of_twoZone_aligned
#assert_std3 v2LiveCore_cleanBitDelta_preserves
#assert_std3 v2LiveCore_checkRec_of_canon
#assert_std3 v2LiveCore_destroy_noRb_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreSafe
