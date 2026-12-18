/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileModeVWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Universal Arena Total Safety Foundation: Safe Mode-V Domain & Arbitrary-State Teardown
(`SingleFile/UnivArenaTotalSafetyWpBase`)

100% architecture-free (`0` ISA imports, `XPost := False`, `0` `sorry`, `0` `axiom`, `0` `unsafe`,
`0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`) Wave-E Track `SF-E2b` foundation:

1. **Decidable Safe Mode-V Arena Domain (`sfModeVBlobHeaderSafe`, `sfUnivModeVArenaDomSafe`):**
   - Tightens `sfUnivModeVArenaDom` with the decidable 8-byte Mode-V self-length guard required by
     `univDecodeModeVBlobSpec` (`8 ≤ mv.length` and `32 ≤ tl ≤ 16777216 → tl ≤ mv.length`).
   - Proves `sfUnivModeVArenaDomSafe #[bs_kissat, mv_kissat] = true`, plus `decide` checks on
     `#[nvEmptyLksfBytes, nvValidLkmvBlob]` and `#[FullWpPlain.sfStreamDefP0, nvValidLkmvBlob]`.
2. **Footprint-Scoped `lkDecodeModel` Preservation & Universal `lkRtDestroySpec`:**
   - `LkDecodePreservesOn` (preserving roots + outer raw blocks across internal frees/rehashes),
   - `lkDecodeInv_rt_destroy_frame` (preserving arbitrary frame `F`, e.g., `cell64 hitsPtr hits`),
   - `lkDecodeInv_erase_raw_direct` and `lkDecodeRawLive_to_sfScratchOwn`.
3. **Universal Arbitrary-State `LkEnv` Teardown (`lkEnvDestroyExt_decode_any`):**
   - Discharges `lkEnvDestroyExtSpec` for ANY local `LkEnv` (`es = 0#64` OR arbitrarily populated
     `es ≠ 0#64` with any mix of empty, tombstone, and occupied `(name, cinfo)` slots!) over
     `lkDecodeModel.inv` via `Or.inr (lkDecObjSpec lkDecodeModel)`.
4. **Universal Arbitrary-State `LkTcState` Teardown (`lkTcStateDestroyExt_decode_any`):**
   - Discharges `lkExprMapDestroyExtSpec`, `lkExprPsetDestroyExtSpec`, and `lkTcStateDestroyExtSpec`
     for ANY initialized or arbitrarily cache-populated `LkTcState` over `lkDecodeModel.inv`,
     returning `region st 216` while preserving all outer roots and separated raw allocations! -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.ExprMap Core.ProofsTwoZone Core.ProofsNameLevel Core.ProofsNameLevelCtors
open Env.Spec Env.ProofsEnv Env.ProofsDeclCtors
open UnivHeapDen hiding LkHeapDen
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.EngineWpState
open Decode Kernel Wp Wp2 ByteSemBridge ConcreteWitnesses
open FullWpBadHdr FullWpL1Check FullWpPlain KissatWitness
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp2 UnivDecodeHelpersWp6
open UnivDecodeHelpersWp7 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWp
open UnivAddDeclIndWp UnivSingleFileTopWp UnivSingleFileModeVWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaTotalSafetyWpBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Decidable Safe Mode-V Arena Domain (`sfUnivModeVArenaDomSafe`) -/

/-- Decidable 8-byte Mode-V blob header-length guard ensuring `lk_sf_decode_mode_v_blob` never
reads past `mv.length` (`8 ≤ mv.length` and `32 ≤ totalLen ≤ 16777216 → totalLen ≤ mv.length`). -/
@[expose] def sfModeVBlobHeaderSafe (mv : List UInt8) : Bool :=
  match univDecU64 mv with
  | none => false
  | some (totalLen, _) =>
    !(decide (32 ≤ totalLen) && decide (totalLen ≤ 16777216)) || decide (totalLen ≤ mv.length)

theorem sfModeVBlobHeaderSafe_sound {mv : List UInt8} (h : sfModeVBlobHeaderSafe mv = true) :
    8 ≤ mv.length ∧
    ∀ tl rest, univDecU64 mv = some (tl, rest) → 32 ≤ tl → tl ≤ 16777216 → tl ≤ mv.length := by
  unfold sfModeVBlobHeaderSafe at h
  cases hu : univDecU64 mv with
  | none => rw [hu] at h; cases h
  | some p =>
    rcases p with ⟨tl0, rest0⟩
    rw [hu] at h
    have h8 : 8 ≤ mv.length := by
      rcases mv with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩
      all_goals try (simp [univDecU64] at hu)
      simp
    refine ⟨h8, fun tl rest hu' h32 hmax => ?_⟩
    rcases Prod.mk.inj (Option.some.inj hu') with ⟨rfl, rfl⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, decide_eq_true_eq] at h
    rcases h with (h1 | h2) | h3
    · exact absurd h32 h1
    · exact absurd hmax h2
    · exact h3

theorem sfModeVBlobHeaderSafe_of_parts {mv : List UInt8}
    (h8 : 8 ≤ mv.length)
    (hTl : ∀ tl rest, univDecU64 mv = some (tl, rest) → 32 ≤ tl → tl ≤ 16777216 →
      tl ≤ mv.length) :
    sfModeVBlobHeaderSafe mv = true := by
  unfold sfModeVBlobHeaderSafe
  cases hu : univDecU64 mv with
  | none =>
    rcases mv with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at h8)
    simp [univDecU64] at hu
  | some p =>
    rcases p with ⟨tl, rest⟩
    by_cases h32 : 32 ≤ tl
    · by_cases hmax : tl ≤ 16777216
      · simp [h32, hmax, hTl tl rest hu h32 hmax]
      · simp [h32, hmax]
    · simp [h32]

/-- **Decidable Safe Universal Mode-V Arena Domain (`sfUnivModeVArenaDomSafe`)**:
accepts every `(bs, mv)` pair within `maxNativeArenaBytes` whose `mv` satisfies the decidable
8-byte `LKMV` self-length bound `sfModeVBlobHeaderSafe mv = true`! -/
@[expose] def sfUnivModeVArenaDomSafe : NativeDom :=
  lkSfArenaDom (lkSfArenaAbiModeV sfSlabLen) sfSlabLen fun ins =>
    decide (ins.size = 2) &&
      match ins[1]? with
      | some mv => sfModeVBlobHeaderSafe mv
      | none => false

theorem sfUnivModeVArenaDomSafe_implies_modeVArenaDom {ins : NativeInputs}
    (h : sfUnivModeVArenaDomSafe ins = true) :
    sfUnivModeVArenaDom ins = true := by
  unfold sfUnivModeVArenaDomSafe lkSfArenaDom at h
  unfold sfUnivModeVArenaDom lkSfArenaDom
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1⟩

theorem sfUnivModeVArenaDomSafe_implies_arenaDom {ins : NativeInputs}
    (h : sfUnivModeVArenaDomSafe ins = true) :
    nativeArenaDom (lkSfArenaAbiModeV sfSlabLen) maxNativeArenaBytes ins = true :=
  sfUnivModeVArenaDom_implies_arenaDom ins (sfUnivModeVArenaDomSafe_implies_modeVArenaDom h)

theorem sfUnivModeVArenaDomSafe_mv_safe {ins : NativeInputs}
    (h : sfUnivModeVArenaDomSafe ins = true) :
    ins.size = 2 ∧ sfModeVBlobHeaderSafe ins[1]! = true := by
  unfold sfUnivModeVArenaDomSafe lkSfArenaDom at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hsz : ins.size = 2 := h.2.1
  have h1 : ins[1]? = some ins[1]! := by
    rw [Array.getElem?_eq_getElem (by omega), getElem!_pos ins 1 (by omega)]
  have hmv := h.2.2
  rw [h1] at hmv
  exact ⟨hsz, hmv⟩

theorem sfUnivModeVArenaDomSafe_of_lens_and_safe {bs mv : List UInt8}
    (hlen : bs.length + mv.length + sfSlabLen + 8 ≤ maxNativeArenaBytes)
    (hsafe : sfModeVBlobHeaderSafe mv = true) :
    sfUnivModeVArenaDomSafe #[bs, mv] = true := by
  have hbase := sfUnivModeVArenaDom_of_lens hlen
  unfold sfUnivModeVArenaDom lkSfArenaDom at hbase
  unfold sfUnivModeVArenaDomSafe lkSfArenaDom
  simp only [Bool.and_eq_true] at hbase ⊢
  exact ⟨hbase.1, rfl, hsafe⟩

private theorem univDecU64_eq_cwSfDecU64 (bs : List UInt8) :
    univDecU64 bs = ConcreteWitnesses.sfDecU64 bs := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> rfl

theorem sfModeVBlobHeaderSafe_kwEncLkmvBlob (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List KwExprEnc) (mv : SfModeVEnc)
    (hfit : (kwEncLkmvBlob names levels exprs mv).length < 2 ^ 64) :
    sfModeVBlobHeaderSafe (kwEncLkmvBlob names levels exprs mv) = true := by
  unfold kwEncLkmvBlob at hfit ⊢; dsimp only at hfit ⊢
  generalize hbody :
    (sfPu32 lkMvMagic ++ sfPu32 names.length ++ sfPu32 levels.length ++
      sfPu32 exprs.length ++ sfPu32 mv.pins.length ++ sfPu32 0 ++
      names.flatMap sfEncName ++ levels.flatMap sfEncLevel ++ exprs.flatMap kwEncExpr ++
      sfPu32 mv.rslWpName ++ sfPu32 mv.evalWpName ++ sfPu32 mv.resOkHead ++
      sfPu32 mv.prodMkHead ++ sfPu32 mv.csWithinHead ++ sfPu32 mv.csHead ++
      mv.pins.flatMap sfEncPin) = body at hfit ⊢
  have hlen : (sfPu64 (body.length + 8) ++ body).length = body.length + 8 := by
    simp only [List.length_append, sfPu64, sfPu32, List.length_cons, List.length_nil]; omega
  rw [hlen] at hfit
  have hu : univDecU64 (sfPu64 (body.length + 8) ++ body) = some (body.length + 8, body) := by
    rw [univDecU64_eq_cwSfDecU64]; exact sfDecU64_pu64 (body.length + 8) hfit body
  unfold sfModeVBlobHeaderSafe
  rw [hu, hlen]
  simp

theorem sfModeVBlobHeaderSafe_mv_kissat : sfModeVBlobHeaderSafe mv_kissat = true := by
  have hfit : mv_kissat.length < 2 ^ 64 := by
    have h := bs_kissat_mv_kissat_arena_fits
    unfold sfSlabLen maxNativeArenaBytes at h; omega
  unfold mv_kissat at hfit ⊢
  exact sfModeVBlobHeaderSafe_kwEncLkmvBlob _ _ _ _ hfit

/-- Verified membership of `#[bs_kissat, mv_kissat]` in decidable `sfUnivModeVArenaDomSafe`! -/
theorem sfUnivModeVArenaDomSafe_bs_mv_kissat :
    sfUnivModeVArenaDomSafe #[bs_kissat, mv_kissat] = true :=
  sfUnivModeVArenaDomSafe_of_lens_and_safe bs_kissat_mv_kissat_arena_fits
    sfModeVBlobHeaderSafe_mv_kissat

theorem sfUnivModeVArenaDomSafe_empty_valid :
    sfUnivModeVArenaDomSafe #[nvEmptyLksfBytes, nvValidLkmvBlob] = true := by decide

theorem sfUnivModeVArenaDomSafe_defP0_valid :
    sfUnivModeVArenaDomSafe #[FullWpPlain.sfStreamDefP0, nvValidLkmvBlob] = true := by decide

/-! ## 2. Footprint-Scoped `lkDecodeModel` Preservation & Runtime Teardown Helpers -/

/-- Footprint-scoped preservation of `lkDecodeModel`: preserves denotations for every pointer
rooted in `roots` AND preserves `rawLive` for every raw pointer in `KeepRaw` (permitting internal
allocation/freeing/rehashing of raw buffers outside `KeepRaw`, such as `LkEnv` or cache arrays!). -/
@[expose] def LkDecodePreservesOn (st st' : DecodeSt) (roots : Bag)
    (KeepRaw : BitVec 64 → Prop) : Prop :=
  (∀ q v, 0 < roots q → lkDecodeModel.den st q v → lkDecodeModel.den st' q v) ∧
  (∀ ptr sz tok, KeepRaw ptr → lkDecodeModel.rawLive st ptr sz tok →
    lkDecodeModel.rawLive st' ptr sz tok)

theorem LkDecodePreservesOn.refl (st : DecodeSt) (roots : Bag) (KeepRaw : BitVec 64 → Prop) :
    LkDecodePreservesOn st st roots KeepRaw :=
  ⟨fun _ _ _ h => h, fun _ _ _ _ h => h⟩

theorem LkDecodePreservesOn.trans {st1 st2 st3 : DecodeSt} {roots : Bag}
    {KeepRaw : BitVec 64 → Prop}
    (h12 : LkDecodePreservesOn st1 st2 roots KeepRaw)
    (h23 : LkDecodePreservesOn st2 st3 roots KeepRaw) :
    LkDecodePreservesOn st1 st3 roots KeepRaw :=
  ⟨fun q v hq hd => h23.1 q v hq (h12.1 q v hq hd),
   fun p sz tk hk hl => h23.2 p sz tk hk (h12.2 p sz tk hk hl)⟩

theorem LkDecodePreservesOn.mono {st st' : DecodeSt} {r1 r2 : Bag} {K1 K2 : BitVec 64 → Prop}
    (h : LkDecodePreservesOn st st' r2 K2)
    (hSubR : ∀ q, 0 < r1 q → 0 < r2 q) (hSubK : ∀ p, K1 p → K2 p) :
    LkDecodePreservesOn st st' r1 K1 :=
  ⟨fun q v hq hd => h.1 q v (hSubR q hq) hd, fun p sz tk hk hl => h.2 p sz tk (hSubK p hk) hl⟩

theorem LkDecodePreservesOn.of_preservesRoots {st st' : DecodeSt} {roots : Bag}
    {KeepRaw : BitVec 64 → Prop} (h : lkDecodeModel.PreservesRoots st st' roots) :
    LkDecodePreservesOn st st' roots KeepRaw :=
  ⟨h.1, fun p sz tk _ hl => h.2 p sz tk hl⟩

theorem LkDecodePreservesOn.of_preservesRootsExcept {st st' : DecodeSt} {roots : Bag}
    {freed : BitVec 64} {KeepRaw : BitVec 64 → Prop}
    (h : lkDecodeModel.PreservesRootsExcept st st' roots freed) (hnot : ¬ KeepRaw freed) :
    LkDecodePreservesOn st st' roots KeepRaw :=
  ⟨h.1, fun p sz tk hk hl => h.2 p sz tk (fun heq => hnot (heq ▸ hk)) hl⟩

theorem LkDecodePreservesOn.to_preservesRootsExcept {st st' : DecodeSt} {roots : Bag}
    {freed : BitVec 64} (h : LkDecodePreservesOn st st' roots (fun q => q ≠ freed)) :
    lkDecodeModel.PreservesRootsExcept st st' roots freed :=
  ⟨h.1, fun p sz tk hne hl => h.2 p sz tk hne hl⟩

/-- Any live raw block `p` (`16 ≤ cap`) owns `p` in `(region p sz ⋆ rawSlack p sz cap)`. -/
theorem lkDecodeRawLive_region_mem_base {st : DecodeSt} {p : BitVec 64} {sz cap : Nat} {m : Mem 64}
    (hlive : lkDecodeModel.rawLive st p sz cap)
    (hm : (region p sz ⋆ lkDecodeModel.rawSlack p sz cap) m) : p ∈ m := by
  obtain ⟨_, _, hle, h16, hnw⟩ := hlive
  have hmg := region_merge_eq (a := p) (n1 := sz) (n2 := cap - sz) (n := cap) (by omega) (by omega)
  dsimp only [lkDecodeModel, lkDecodeRawSlack] at hm
  rw [hmg] at hm
  exact region_mem_base (by omega) hm

/-- Extract `sfScratchOwn rt sz p` from `lkDecodeModel.inv` + `rawLive` (`cap = allocCap sz`). -/
theorem lkDecodeRawLive_to_sfScratchOwn {rt sz p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlive : lkDecodeModel.rawLive st p sz.toNat (allocCap sz.toNat))
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) :
    sfScratchOwn rt sz p m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, hwmem⟩, hR⟩ := sep_iff.mp hm
  have ht : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
  unfold LkDecodeZoneData.mem at ht
  exact ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R, by fperm ht,
    w.rawInLive p (allocCap sz.toNat) hlive.1⟩

/-- Direct raw-block erasure step on `LkDecodeZoneData` (reusable by `lkEnvDestroyExtSpec` where
`c0_mheap_free` is already folded into the spec's continuation!). -/
theorem lkDecodeInv_erase_raw_direct {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {cap : Nat} {regs' : List RegionEntry} {F : Mem 64 → Prop} {m' : Mem 64}
    (w : LkDecodeZoneData rt st.1 LkHeapMap.empty [] st.2 0 AllocMap.empty)
    (hrl : ∀ q, 0 < roots q → LkDecodeLiveAt st.1 q)
    (hnd : LkDecodeNoDangling st.1)
    (hrc : LkDecodeRcCons st.1 w.addrs roots)
    (hrawp : st.2 p = some cap)
    (hm' : (MultiHeapInv rt regs' (AllocMap.erase w.live p) ⋆
      lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F) m') :
    lkDecodeModel.PreservesRootsExcept st (st.1, AllocMap.erase st.2 p) roots p ∧
    (lkDecodeModel.inv rt (st.1, AllocMap.erase st.2 p) roots ⋆ F) m' := by
  have ⟨hp_H, _, hp_neDS, hp_notMpz⟩ := w.rawDisj p cap hrawp
  have hp_notA : p ∉ w.addrs := fun h => by
    obtain ⟨o, ho⟩ := (w.domH p).mpr h; rw [hp_H] at ho; cases ho
  let raw' : RawMap := AllocMap.erase st.2 p
  let w' : LkDecodeZoneData rt st.1 LkHeapMap.empty [] raw' 0 AllocMap.empty :=
    { w with
      regs := regs', live := AllocMap.erase w.live p,
      capPos := fun hp =>
        have ⟨a, b, c, d, e⟩ := w.capPos hp
        ⟨a, by rw [AllocMap.erase_ne _ (Ne.symm (hp_neDS hp))]; exact b, c, d, e⟩,
      rawInLive := fun q c hqc => by
        dsimp only [raw'] at hqc
        by_cases hqp : q = p
        · subst hqp; simp [AllocMap.erase] at hqc
        · rw [AllocMap.erase_ne _ hqp] at hqc ⊢; exact w.rawInLive q c hqc,
      popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
      rawDisj := fun q c hqc => by
        dsimp only [raw'] at hqc
        by_cases hqp : q = p
        · subst hqp; simp [AllocMap.erase] at hqc
        · rw [AllocMap.erase_ne _ hqp] at hqc; exact w.rawDisj q c hqc,
      rawDisjPop := fun _ _ _ => rfl,
      objWf := fun q o hqo => by
        have hwf := w.objWf q o hqo
        have hqp : q ≠ p := fun heq => by
          subst heq; rcases hqo with h1 | h2
          · rw [hp_H] at h1; cases h1
          · simp [LkHeapMap.empty] at h2
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
          by rw [AllocMap.erase_ne _ hqp]; exact hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, fun d l hdl => ?_⟩
        have hd_ne : d ≠ p := fun heq => hp_notMpz q o l hqo (heq ▸ hdl)
        have ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2.2 d l hdl
        exact ⟨a, b, by rw [AllocMap.erase_ne _ hd_ne]; exact hl⟩,
      liveDom := fun q => by
        by_cases hqp : q = p
        · subst hqp
          refine ⟨fun ⟨_, h⟩ => by simp [AllocMap.erase] at h, fun h => False.elim ?_⟩
          rcases h with h1 | h2 | ⟨hp, h3⟩ | ⟨_, h4⟩ | ⟨_, h5⟩ | ⟨r, o, lc, hro, hmb⟩
          · exact hp_notA h1
          · cases h2
          · exact hp_neDS hp h3
          · dsimp only [raw'] at h4; simp [AllocMap.erase] at h4
          · simp [AllocMap.empty] at h5
          · exact hp_notMpz r o lc hro hmb
        · simp only [raw', AllocMap.erase_ne _ hqp, w.liveDom q] }
  refine ⟨⟨fun _ _ _ h => h, fun q szq tk hne hq =>
      ⟨by dsimp only [raw']; rw [AllocMap.erase_ne _ hne]; exact hq.1, hq.2⟩⟩, ?_⟩
  have hm1' : (w'.mem ⋆ F) m' := by dsimp only [LkDecodeZoneData.mem, w']; fperm hm'
  exact sep_mono (fun _ hx => ⟨w', hrl, hnd, hrc, hx⟩) hm1'

/-- **Frame-Preserving `lkRtDestroySpec` Discharge** from ANY `lkDecodeModel.inv rt st roots ⋆ F`:
exposes `cell64 (rt + 1576#64) leaked` AND preserves arbitrary frame `F` across `lk_rt_destroy`
(including `cell64 hitsPtr hits` for ANY `hits : BitVec 64`)! -/
theorem lkDecodeInv_rt_destroy_frame {rt : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {mR : Mem 64}
    (hmR : (lkDecodeModel.inv rt st roots ⋆ F) mR) :
    ∃ leaked Rl, (cell64 (rt + 1576#64) leaked ⋆ Rl) mR ∧
      lkRtDestroySpec (rt, ()) mR (fun () m5 => ∃ R5, (F ⋆ R5) m5) (fun _ _ _ _ => False) := by
  obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, hwmem⟩, hF⟩ := sep_iff.mp hmR
  have ht : (w.mem ⋆ F) mR := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hF⟩
  obtain ⟨Rl, hmL⟩ : ∃ Rl, (cell64 (rt + 1576#64) (BitVec.ofNat 64 w.rm.liveObjs) ⋆ Rl) mR := by
    unfold LkDecodeZoneData.mem lkRtMetaMem at ht; exact ⟨_, by fperm ht⟩
  refine ⟨BitVec.ofNat 64 w.rm.liveObjs, Rl, hmL, ?_⟩
  have hmAll : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      (lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) mR := by
    unfold LkDecodeZoneData.mem at ht; fperm ht
  by_cases hds0 : w.rm.delStack = 0#64
  · refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F, ?_⟩
    rw [ite_eq_left hds0]
    exact ⟨by fperm hmAll, fun m5 hm5 => ⟨_, (by fperm hm5 : (F ⋆
      (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem st.1 w.addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [])) m5)⟩⟩
  · have hcapPos : 0 < w.rm.delCap := by
      cases hc : w.rm.delCap with | zero => exact absurd (w.cap0 hc).1 hds0 | succ _ => omega
    obtain ⟨_, hlvDs, hleDs, hfitDs, hlenDs⟩ := w.capPos hcapPos
    unfold lkDelStackMem at hmAll; rw [ite_eq_right (by omega : w.rm.delCap ≠ 0)] at hmAll
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at hmAll hlenDs
    have ha := sep_mono (P := array64 w.rm.delStack w.dsRest) (fun _ ha => by
        have h := sf_array64_to_region (vs := w.dsRest) (m := _) (R := emp)
          (by rw [hlenDs]; omega) (by rw [sep_emp]; exact ha)
        rw [hlenDs, sep_emp] at h; exact h)
      (by fperm hmAll : (array64 w.rm.delStack w.dsRest ⋆
        (region (w.rm.delStack + BitVec.ofNat 64 (w.rm.delCap * 8)) (w.dsCapBytes - w.rm.delCap * 8)
         ⋆ MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
         lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) mR)
    have hmg := sf_region_merge (a := w.rm.delStack) (n₁ := w.rm.delCap * 8)
      (n₂ := w.dsCapBytes - w.rm.delCap * 8) (by omega) (m := mR) (by framecalc using ha)
    rw [show w.rm.delCap * 8 + (w.dsCapBytes - w.rm.delCap * 8) = w.dsCapBytes by omega] at hmg
    refine ⟨w.regs, w.live, w.rm, lkHeapObjsMem st.1 w.addrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ F, ?_⟩
    rw [ite_eq_right hds0]
    exact ⟨w.dsCapBytes, hlvDs, by fperm hmg, fun _ m5 _ hm5 => ⟨_, (by fperm hm5 :
      (F ⋆ (MultiHeapInv rt _ _ ⋆ lkRtMetaMem rt _ ⋆
       lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [])) m5)⟩⟩

/-! ## 3. Universal Arbitrary-State `LkEnv` Model & `lkEnvDestroyExtSpec` Teardown -/

/-- Root-handle bag owned by occupied slots (`(s.state &&& 3#64) = 1#64`) in a local `LkEnv`. -/
@[expose] def bagOfEnvSlots : List LkEnvSlot → Bag
  | [] => bagEmpty
  | s :: ss =>
    if (s.state &&& 3#64) = 1#64 then
      bagAdd (bagSingle s.name) (bagAdd (bagSingle s.cinfo) (bagOfEnvSlots ss))
    else bagOfEnvSlots ss

/-- Arbitrary mutable state descriptor of a strictly-local `LkEnv` (`upstream_env = 0#64`):
covers BOTH freshly initialized (`es = 0#64`) AND arbitrarily populated/rehashed tables! -/
structure LkDecodeEnvData where
  es    : BitVec 64
  cap   : BitVec 64
  len   : BitVec 64
  tombs : BitVec 64
  qi    : BitVec 32
  tl    : BitVec 32
  ver   : BitVec 64
  upGen : BitVec 64
  slots : List LkEnvSlot
  tokEs : Option Nat

@[expose] def LkDecodeEnvData.empty : LkDecodeEnvData :=
  { es := 0#64, cap := 0#64, len := 0#64, tombs := 0#64
  , qi := 256#32, tl := 0#32, ver := 0#64, upGen := 0#64, slots := [], tokEs := none }

@[expose] def LkDecodeEnvData.bag (d : LkDecodeEnvData) : Bag :=
  bagOfEnvSlots d.slots

/-- Spatial footprint of an arbitrary local `LkEnv` (`upstream_env = 0#64`) at `envRaw`. -/
@[expose] def LkDecodeEnvData.mem (d : LkDecodeEnvData) (st : DecodeSt) (envRaw : BitVec 64) :
    Mem 64 → Prop :=
  if d.es = 0#64 then
    fun m => d.slots = [] ∧ d.tokEs = none ∧
      lkEnvFullMem envRaw 0#64 d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen m
  else
    match d.tokEs with
    | some allocSz => fun m =>
        d.slots.length = d.cap.toNat ∧
        lkDecodeModel.rawLive st d.es (d.cap.toNat * 32) allocSz ∧
        (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
         lkEnvSlots d.es d.slots ⋆
         lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) m
    | none => fun _ => False

theorem LkDecodeEnvData.empty_mem (st : DecodeSt) {envRaw : BitVec 64} {m : Mem 64}
    (hm : lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 m) :
    LkDecodeEnvData.empty.mem st envRaw m := by
  unfold LkDecodeEnvData.mem LkDecodeEnvData.empty
  simp only [↓reduceIte]; exact ⟨trivial, trivial, hm⟩

theorem LkDecodeEnvData.upEnv_zero {d : LkDecodeEnvData} {st : DecodeSt} {envRaw : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (d.mem st envRaw ⋆ R) m) :
    ∃ R0, (cell64 (envRaw + 48#64) 0#64 ⋆ R0) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  unfold LkDecodeEnvData.mem at h1
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at h1
    have hcomb : (lkEnvFullMem envRaw 0#64 d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆ R)
        m := sep_iff.mpr ⟨m1, m2, hu, hd, h1.2.2, h2⟩
    unfold lkEnvFullMem at hcomb; exact ⟨_, by fperm hcomb⟩
  · rw [ite_eq_right hes] at h1
    cases htok : d.tokEs with
    | none => rw [htok] at h1; exact False.elim h1
    | some allocSz =>
      rw [htok] at h1
      have hcomb : ((lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
          lkEnvSlots d.es d.slots ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) ⋆ R)
          m := sep_iff.mpr ⟨m1, m2, hu, hd, h1.2.2, h2⟩
      unfold lkEnvFullMem at hcomb; exact ⟨_, by fperm hcomb⟩

theorem LkDecodeEnvData.ver_cell {d : LkDecodeEnvData} {st : DecodeSt} {envRaw : BitVec 64}
    {m : Mem 64} (hm : d.mem st envRaw m) :
    ∃ R0, (cell64 (envRaw + 40#64) d.ver ⋆ R0) m := by
  unfold LkDecodeEnvData.mem at hm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm
    have hv := hm.2.2; unfold lkEnvFullMem at hv; exact ⟨_, by fperm hv⟩
  · rw [ite_eq_right hes] at hm
    cases htok : d.tokEs with
    | none => rw [htok] at hm; exact False.elim hm
    | some allocSz =>
      rw [htok] at hm; have hv := hm.2.2; unfold lkEnvFullMem at hv; exact ⟨_, by fperm hv⟩

theorem LkDecodeEnvData.ver_eq {d : LkDecodeEnvData} {st : DecodeSt} {envRaw : BitVec 64} :
    ∃ F', d.mem st envRaw = (cell64 (envRaw + 40#64) d.ver ⋆ F') := by
  by_cases hes : d.es = 0#64
  · refine ⟨fun m => d.slots = [] ∧ d.tokEs = none ∧
      (lkEnvStructMem envRaw 0#64 d.cap d.len d.tombs d.qi d.tl ⋆
       cell64 (envRaw + 48#64) 0#64 ⋆ cell64 (envRaw + 56#64) d.upGen) m, ?_⟩
    funext m; apply propext; unfold LkDecodeEnvData.mem; rw [ite_eq_left hes]
    constructor
    · rintro ⟨h1, h2, h3⟩; unfold lkEnvFullMem at h3
      have t : (cell64 (envRaw + 40#64) d.ver ⋆
          (lkEnvStructMem envRaw 0#64 d.cap d.len d.tombs d.qi d.tl ⋆
           cell64 (envRaw + 48#64) 0#64 ⋆ cell64 (envRaw + 56#64) d.upGen)) m := by fperm h3
      exact sep_mono_r (fun _ hx => ⟨h1, h2, hx⟩) t
    · intro h
      obtain ⟨m1, m2, hu, hd, hc, ⟨h1, h2, h3⟩⟩ := sep_iff.mp h
      refine ⟨h1, h2, ?_⟩; unfold lkEnvFullMem
      have t := sep_iff.mpr ⟨m1, m2, hu, hd, hc, h3⟩; fperm t
  · cases htok : d.tokEs with
    | none =>
      refine ⟨fun _ => False, ?_⟩
      funext m; apply propext; unfold LkDecodeEnvData.mem; rw [ite_eq_right hes, htok]
      exact ⟨fun h => False.elim h, fun h => by
        obtain ⟨_, _, _, _, _, hf⟩ := sep_iff.mp h; exact hf⟩
    | some allocSz =>
      refine ⟨fun m => d.slots.length = d.cap.toNat ∧
        lkDecodeModel.rawLive st d.es (d.cap.toNat * 32) allocSz ∧
        (lkEnvStructMem envRaw d.es d.cap d.len d.tombs d.qi d.tl ⋆
         cell64 (envRaw + 48#64) 0#64 ⋆ cell64 (envRaw + 56#64) d.upGen ⋆
         lkEnvSlots d.es d.slots ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) m, ?_⟩
      funext m; apply propext; unfold LkDecodeEnvData.mem; rw [ite_eq_right hes, htok]
      constructor
      · rintro ⟨h1, h2, h3⟩; unfold lkEnvFullMem at h3
        have t : (cell64 (envRaw + 40#64) d.ver ⋆
            (lkEnvStructMem envRaw d.es d.cap d.len d.tombs d.qi d.tl ⋆
             cell64 (envRaw + 48#64) 0#64 ⋆ cell64 (envRaw + 56#64) d.upGen ⋆
             lkEnvSlots d.es d.slots ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz))
            m := by fperm h3
        exact sep_mono_r (fun _ hx => ⟨h1, h2, hx⟩) t
      · intro h
        obtain ⟨m1, m2, hu, hd, hc, ⟨h1, h2, h3⟩⟩ := sep_iff.mp h
        refine ⟨h1, h2, ?_⟩; unfold lkEnvFullMem
        have t := sep_iff.mpr ⟨m1, m2, hu, hd, hc, h3⟩; fperm t

theorem LkDecodeEnvData.preserve {d : LkDecodeEnvData} {st st' : DecodeSt} {envRaw : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hraw : ∀ sz tk, d.es ≠ 0#64 → lkDecodeModel.rawLive st d.es sz tk →
      lkDecodeModel.rawLive st' d.es sz tk)
    (hm : (d.mem st envRaw ⋆ R) m) : (d.mem st' envRaw ⋆ R) m := by
  refine sep_mono (fun _ h => ?_) hm
  unfold LkDecodeEnvData.mem at h ⊢
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at h ⊢; exact h
  · rw [ite_eq_right hes] at h ⊢
    cases htok : d.tokEs with
    | none => rw [htok] at h; exact h
    | some allocSz => rw [htok] at h; exact ⟨h.1, hraw _ _ hes h.2.1, h.2.2⟩

private theorem lkEnvDestroySlotsExt_decode_aux {rt : BitVec 64} {Keep F : Mem 64 → Prop}
    (hKeep : ∀ st' rts' m', (lkDecodeModel.inv rt st' rts' ⋆ F) m' → Keep m') :
    ∀ (ss : List LkEnvSlot) (st : DecodeSt) (rest : Bag) (m : Mem 64) (K : Mem 64 → Prop),
      (lkDecodeModel.inv rt st (bagAdd (bagOfEnvSlots ss) rest) ⋆ F) m →
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' rest →
        (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆ F) m' → K m') →
      lkEnvDestroySlotsExtSpec rt Keep ss m K
  | [], st, rest, m, K, hm, hK => by
    dsimp only [bagOfEnvSlots] at hm; rw [bagAdd_empty_left] at hm
    exact ⟨hKeep st rest m hm,
      hK st bagEmpty m (DecodeModel.PreservesRoots.refl (M := lkDecodeModel) st rest)
        (by rw [bagAdd_empty_left]; exact hm)⟩
  | s :: ss, st, rest, m, K, hm, hK => by
    refine ⟨hKeep st _ m hm, ?_⟩
    by_cases h1 : (s.state &&& 3#64) = 1#64
    · rw [ite_eq_left h1]
      dsimp only [bagOfEnvSlots] at hm; rw [ite_eq_left h1] at hm
      rw [bagAdd_assoc, bagAdd_assoc] at hm
      refine Or.inr ⟨st, bagAdd (bagSingle s.cinfo) (bagAdd (bagOfEnvSlots ss) rest), F, hm,
        fun _ st1 ex1 m1 hp1 hm1 => ?_⟩
      have hbag1 : bagAdd ex1 (bagAdd (bagSingle s.cinfo) (bagAdd (bagOfEnvSlots ss) rest)) =
          bagAdd (bagSingle s.cinfo) (bagAdd (bagOfEnvSlots ss) (bagAdd ex1 rest)) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hbag1] at hm1
      refine ⟨hKeep st1 _ m1 hm1, Or.inr ⟨st1, bagAdd (bagOfEnvSlots ss) (bagAdd ex1 rest), F,
        hm1, fun _ st2 ex2 m2 hp2 hm2 => ?_⟩⟩
      have hbag2 : bagAdd ex2 (bagAdd (bagOfEnvSlots ss) (bagAdd ex1 rest)) =
          bagAdd (bagOfEnvSlots ss) (bagAdd (bagAdd ex2 ex1) rest) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hbag2] at hm2
      exact lkEnvDestroySlotsExt_decode_aux hKeep ss st2 (bagAdd (bagAdd ex2 ex1) rest) m2 K hm2
        fun st3 ex3 m3 hp3 hm3 => by
          have hp12 : lkDecodeModel.PreservesRoots st st2 rest :=
            (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)).trans
              (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
          have hp13 : lkDecodeModel.PreservesRoots st st3 rest :=
            hp12.trans (hp3.mono fun _ hq => bagAdd_pos_right hq)
          have hbag3 : bagAdd ex3 (bagAdd (bagAdd ex2 ex1) rest) =
              bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) rest := by
            funext q; dsimp only [bagAdd]; omega
          rw [hbag3] at hm3
          exact hK st3 (bagAdd ex3 (bagAdd ex2 ex1)) m3 hp13 hm3
    · rw [ite_eq_right h1]
      dsimp only [bagOfEnvSlots] at hm; rw [ite_eq_right h1] at hm
      exact lkEnvDestroySlotsExt_decode_aux hKeep ss st rest m K hm hK

/-- **Universal Arbitrary-State `lkEnvDestroyExtSpec` Teardown (`lkEnvDestroyExt_decode_any`)**:
tears down ANY strictly-local `LkEnv` (`es = 0#64` OR arbitrarily populated `es ≠ 0#64`!) over
`lkDecodeModel.inv`, freeing all occupied `(name, cinfo)` objects and the slot array `es` while
preserving all remaining `rest` roots and EVERY outer raw block `q` in `region envRaw 64 ⋆ F`! -/
theorem lkEnvDestroyExt_decode_any {rt envRaw : BitVec 64} {d : LkDecodeEnvData}
    {st0 : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hm : (lkDecodeModel.inv rt st0 (bagAdd d.bag rest) ⋆ d.mem st0 envRaw ⋆ F) m)
    (hQ : ∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      LkDecodePreservesOn st0 st' rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      (lkDecodeModel.inv rt st' (bagAdd extra rest) ⋆ region envRaw 64 ⋆ F) m' → Q () m') :
    lkEnvDestroyExtSpec (rt, envRaw, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨m1, m2, hu, hd, hInv0, hmEF⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModel.inv rt st0 (bagAdd d.bag rest) ⋆ (d.mem st0 envRaw ⋆ F)) m)
  obtain ⟨mE, mF, hu2, hd2, hEm, hFm⟩ := sep_iff.mp hmEF
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    rcases hEm with ⟨hsl, _, hEnvM⟩
    have hbag0 : d.bag = bagEmpty := by unfold LkDecodeEnvData.bag; rw [hsl]; rfl
    rw [hbag0, bagAdd_empty_left] at hInv0
    have hm0 : (lkEnvFullMem envRaw 0#64 d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        (lkDecodeModel.inv rt st0 rest ⋆ F)) m := by
      have t := sep_iff.mpr ⟨m1, m2, hu, hd, hInv0, sep_iff.mpr ⟨mE, mF, hu2, hd2, hEnvM, hFm⟩⟩
      fperm t
    refine ⟨0#64, d.cap, d.len, d.tombs, d.qi, d.tl, d.ver, 0#64, d.upGen,
      lkDecodeModel.inv rt st0 rest ⋆ F, ?_⟩
    simp only [↓reduceIte]
    refine ⟨hm0, fun m' hm' => ?_⟩
    have hreg := sep_mono (fun _ h => lkEnvFullMem_to_region64_d2 h) hm'
    exact hQ st0 bagEmpty m' (LkDecodePreservesOn.refl _ _ _)
      (by rw [bagAdd_empty_left]; fperm hreg)
  · rw [ite_eq_right hes] at hEm
    cases htok : d.tokEs with
    | none => rw [htok] at hEm; exact False.elim hEm
    | some allocSz =>
      rw [htok] at hEm
      rcases hEm with ⟨hslen, hliveEs, hEnvSlots⟩
      have hleEs : d.cap.toNat * 32 ≤ allocSz := hliveEs.2.2.1
      have h16Es : 16 ≤ allocSz := hliveEs.2.2.2.1
      have hfitEs : allocSz ≤ 2 ^ 64 := Nat.le_of_lt (by have := hliveEs.2.2.2.2; omega)
      have hEsMem : ∀ mS, (lkEnvSlots d.es d.slots ⋆
          lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) mS → d.es ∈ mS := fun mS hS => by
        have hreg := sep_mono (P := lkEnvSlots d.es d.slots)
          (fun _ hs => by
            have hr := lkEnvSlots_to_region d.es d.slots (by omega) hs
            rwa [hslen] at hr) hS
        exact lkDecodeRawLive_region_mem_base hliveEs hreg
      have hEsNe : ∀ q, (q = envRaw ∨ ∀ mF0, F mF0 → q ∈ mF0) → q ≠ d.es := by
        intro q hq; symm
        have hsep : ((lkEnvSlots d.es d.slots ⋆
            lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) ⋆
            (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆ F))
            m2 := by
          have t := sep_iff.mpr ⟨mE, mF, hu2, hd2, hEnvSlots, hFm⟩; fperm t
        refine sep_disjoint_mem_ne hsep hEsMem fun mQ hQ0 => ?_
        rcases hq with rfl | hqF
        · exact sep_mem_of_left hQ0 fun _ he =>
            region_mem_base (by decide) (lkEnvFullMem_to_region64_d2 he)
        · exact sep_mem_of_left (sep_cast hQ0 (sep_comm _ _)) hqF
      let Fslot := lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆ F
      have hmStart :
          (lkDecodeModel.inv rt st0 (bagAdd (bagOfEnvSlots d.slots) rest) ⋆ Fslot) m := by
        have t := sep_iff.mpr ⟨m1, m2, hu, hd, hInv0,
          sep_iff.mpr ⟨mE, mF, hu2, hd2, hEnvSlots, hFm⟩⟩
        unfold LkDecodeEnvData.bag at t; dsimp only [Fslot]; fperm t
      refine ⟨d.es, d.cap, d.len, d.tombs, d.qi, d.tl, d.ver, 0#64, d.upGen, emp, ?_⟩
      rw [ite_eq_right hes]
      refine ⟨d.slots, allocSz, hslen, hleEs, hfitEs, ?_⟩
      refine lkEnvDestroySlotsExt_decode_aux (F := Fslot)
        (fun st' rts' m' hm' => ⟨lkDecodeModel.inv rt st' rts' ⋆ F, by
          dsimp only [Fslot, lkDecodeModel, lkDecodeRawSlack] at hm' ⊢; fperm hm'⟩)
        d.slots st0 rest m _ hmStart fun st1 ex1 m1 hp1 hm1 => ?_
      have hliveEs1 := hp1.2 d.es (d.cap.toNat * 32) allocSz hliveEs
      obtain ⟨mI1, mS1, huI1, hdI1, ⟨w1, hrl1, hnd1, hrc1, hwmem1⟩, hFS1⟩ := sep_iff.mp hm1
      have hcomb1 : (w1.mem ⋆ Fslot) m1 := sep_iff.mpr ⟨mI1, mS1, huI1, hdI1, hwmem1, hFS1⟩
      unfold LkDecodeZoneData.mem at hcomb1
      let R1 := lkRtMetaMem rt w1.rm ⋆ lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
        lkHeapObjsMem st1.1 w1.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F
      refine ⟨w1.regs, w1.live, R1, w1.rawInLive d.es allocSz hliveEs1.1,
        by dsimp only [Fslot, R1, lkDecodeModel, lkDecodeRawSlack] at hcomb1 ⊢; fperm hcomb1,
        fun regs' m2 _ hm2 => ?_⟩
      have ⟨hpEr, hInv2⟩ := lkDecodeInv_erase_raw_direct (rt := rt) (p := d.es)
        (st := st1) (roots := bagAdd ex1 rest) (cap := allocSz) (regs' := regs') (m' := m2)
        (F := lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 0#32 d.tl (d.ver + 1#64) 0#64 0#64 ⋆ F)
        w1 hrl1 hnd1 hrc1 hliveEs1.1 (by dsimp only [R1] at hm2; fperm hm2)
      have hreg2 : (lkDecodeModel.inv rt (st1.1, AllocMap.erase st1.2 d.es) (bagAdd ex1 rest) ⋆
          region envRaw 64 ⋆ F) m2 := by
        have h0 := sep_mono (P := lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 0#32 d.tl
          (d.ver + 1#64) 0#64 0#64) (fun _ h => lkEnvFullMem_to_region64_d2 h) (by fperm hInv2)
        fperm h0
      have hpAll : LkDecodePreservesOn st0 (st1.1, AllocMap.erase st1.2 d.es) rest
          (fun q => q = envRaw ∨ ∀ mF0, F mF0 → q ∈ mF0) :=
        (LkDecodePreservesOn.of_preservesRoots hp1).trans
          (LkDecodePreservesOn.of_preservesRootsExcept
            (hpEr.mono fun _ hq => bagAdd_pos_right hq)
            (fun hmem => hEsNe d.es hmem rfl))
      exact hQ (st1.1, AllocMap.erase st1.2 d.es) ex1 m2 hpAll hreg2

/-! ## 4. Universal Arbitrary-State `LkExprMap`, `LkExprPset`, & `LkTcState` Teardown -/

/-- Root-handle bag owned by occupied slots (`s.st = 1#32`) in an `LkExprMap`. -/
@[expose] def bagOfExprMapSlots : List LkExprMapSlot → Bag
  | [] => bagEmpty
  | s :: ss =>
    if s.st = 1#32 then
      bagAdd (bagSingle s.key) (bagAdd (bagSingle s.val) (bagOfExprMapSlots ss))
    else bagOfExprMapSlots ss

/-- Contiguous `24`-byte `LkExprMapSlot` array starting at `base`. -/
@[expose] def lkExprMapSlotsMem (base : BitVec 64) : List LkExprMapSlot → Mem 64 → Prop
  | [] => emp
  | s :: ss => s.atPtr base ⋆ lkExprMapSlotsMem (base + 24#64) ss

/-- Arbitrary state descriptor for one `LkExprMap` (empty `es = 0#64` OR live table `es ≠ 0#64`). -/
structure LkDecodeExprMapData where
  es    : BitVec 64
  cap   : BitVec 64
  len   : BitVec 64
  slots : List LkExprMapSlot
  tokEs : Option Nat

@[expose] def LkDecodeExprMapData.empty : LkDecodeExprMapData :=
  { es := 0#64, cap := 0#64, len := 0#64, slots := [], tokEs := none }

@[expose] def LkDecodeExprMapData.bag (d : LkDecodeExprMapData) : Bag :=
  bagOfExprMapSlots d.slots

@[expose] def LkDecodeExprMapData.mem (d : LkDecodeExprMapData) (st : DecodeSt) (mp : BitVec 64) :
    Mem 64 → Prop :=
  if d.es = 0#64 then
    fun m => d.slots = [] ∧ d.tokEs = none ∧ lkExprMapMem mp 0#64 d.cap d.len m
  else
    match d.tokEs with
    | some allocSz => fun m =>
        d.slots.length = d.cap.toNat ∧ d.cap.toNat * 24 < 2 ^ 64 ∧
        lkDecodeModel.rawLive st d.es (d.cap.toNat * 24) allocSz ∧
        (lkExprMapMem mp d.es d.cap d.len ⋆ lkExprMapSlotsMem d.es d.slots ⋆
         lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) allocSz) m
    | none => fun _ => False

theorem LkDecodeExprMapData.empty_mem (st : DecodeSt) {mp : BitVec 64} {m : Mem 64}
    (hm : lkExprMapMem mp 0#64 0#64 0#64 m) : LkDecodeExprMapData.empty.mem st mp m := by
  unfold LkDecodeExprMapData.mem LkDecodeExprMapData.empty
  simp only [↓reduceIte]; exact ⟨trivial, trivial, hm⟩

theorem LkDecodeExprMapData.preserve {d : LkDecodeExprMapData} {st st' : DecodeSt} {mp : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hraw : ∀ sz tk, d.es ≠ 0#64 → lkDecodeModel.rawLive st d.es sz tk →
      lkDecodeModel.rawLive st' d.es sz tk)
    (hm : (d.mem st mp ⋆ R) m) : (d.mem st' mp ⋆ R) m := by
  refine sep_mono (fun _ h => ?_) hm
  unfold LkDecodeExprMapData.mem at h ⊢
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at h ⊢; exact h
  · rw [ite_eq_right hes] at h ⊢
    cases htok : d.tokEs with
    | none => rw [htok] at h; exact h
    | some allocSz => rw [htok] at h; exact ⟨h.1, h.2.1, hraw _ _ hes h.2.2.1, h.2.2.2⟩

private theorem lkExprMapSlot_to_region24 {q : BitVec 64} {s : LkExprMapSlot} {m : Mem 64}
    (h : s.atPtr q m) : region q 24 m := by
  unfold LkExprMapSlot.atPtr at h
  have a0 := sep_mono (P := cell64 q s.key) (fun _ hx => cell_to_region (b := 8) hx)
    (by fperm h : (cell64 q s.key ⋆ (cell64 (q + 8#64) s.val ⋆
      cell (t := i32) (q + 16#64) s.kh ⋆ cell (t := i32) (q + 20#64) s.st)) m)
  have a1 := sep_mono (P := cell64 (q + 8#64) s.val) (fun _ hx => cell_to_region (b := 8) hx)
    (by fperm a0 : (cell64 (q + 8#64) s.val ⋆ (region q 8 ⋆
      cell (t := i32) (q + 16#64) s.kh ⋆ cell (t := i32) (q + 20#64) s.st)) m)
  have a2 := sep_mono (P := cell (t := i32) (q + 16#64) s.kh)
    (fun _ hx => cell_to_region (b := 4) hx)
    (by fperm a1 : (cell (t := i32) (q + 16#64) s.kh ⋆ (region q 8 ⋆ region (q + 8#64) 8 ⋆
      cell (t := i32) (q + 20#64) s.st)) m)
  have a3 := sep_mono (P := cell (t := i32) (q + 20#64) s.st)
    (fun _ hx => cell_to_region (b := 4) hx)
    (by fperm a2 : (cell (t := i32) (q + 20#64) s.st ⋆ (region q 8 ⋆ region (q + 8#64) 8 ⋆
      region (q + 16#64) 4)) m)
  have m16 := sf_region_merge (a := q) (n₁ := 8) (n₂ := 8) (by decide)
    (by fperm a3 : (region q 8 ⋆ region (q + 8#64) 8 ⋆ (region (q + 16#64) 4 ⋆
      region (q + 20#64) 4)) m)
  have m20 := sf_region_merge (a := q) (n₁ := 16) (n₂ := 4) (by decide)
    (by fperm m16 : (region q 16 ⋆ region (q + 16#64) 4 ⋆ region (q + 20#64) 4) m)
  have m24 := sf_region_merge (a := q) (n₁ := 20) (n₂ := 4) (by decide)
    (by rw [← sep_emp (p := region (q + 20#64) 4)]; fperm m20)
  rwa [sep_emp] at m24

private theorem lkExprMapSlotsMem_to_region {base : BitVec 64} :
    ∀ (xs : List LkExprMapSlot) {m : Mem 64},
      xs.length * 24 ≤ 2 ^ 64 → lkExprMapSlotsMem base xs m → region base (xs.length * 24) m
  | [], _, _, h => by simpa [lkExprMapSlotsMem, region_zero] using h
  | x :: xs, m, hfit, h => by
    simp only [lkExprMapSlotsMem, List.length_cons] at h hfit ⊢
    have h1 := sep_mono (fun _ hx => lkExprMapSlot_to_region24 hx) h
    have h2 := sep_mono_r (fun _ hxs => lkExprMapSlotsMem_to_region xs (by omega) hxs) h1
    have hmg := region_merge_eq (a := base) (n1 := 24) (n2 := xs.length * 24)
      (n := (xs.length + 1) * 24) (by omega) hfit
    rwa [← hmg]

private theorem lkExprMapClearExtLoop_decode_aux {rt es : BitVec 64} {F : Mem 64 → Prop} :
    ∀ (i : Nat) (rem : List LkExprMapSlot) (st : DecodeSt) (rest : Bag) (m : Mem 64)
      (K : Mem 64 → Prop),
      (i + rem.length) * 24 < 2 ^ 64 →
      (lkDecodeModel.inv rt st (bagAdd (bagOfExprMapSlots rem) rest) ⋆
       region es (i * 24) ⋆ lkExprMapSlotsMem (es + BitVec.ofNat 64 (i * 24)) rem ⋆ F) m →
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' rest →
        (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆
         region es ((i + rem.length) * 24) ⋆ F) m' → K m') →
      lkExprMapClearExtLoop rt es i rem K m
  | i, [], st, rest, m, K, _, hm, hK => by
    dsimp only [lkExprMapClearExtLoop, bagOfExprMapSlots, lkExprMapSlotsMem] at hm ⊢
    rw [bagAdd_empty_left] at hm
    simp only [List.length_nil, Nat.add_zero] at hK
    exact hK st bagEmpty m (DecodeModel.PreservesRoots.refl (M := lkDecodeModel) st rest)
      (by rw [bagAdd_empty_left]; fperm hm)
  | i, s :: rem, st, rest, m, K, hfit, hm, hK => by
    dsimp only [lkExprMapSlotsMem] at hm
    have h24 : (i + 1) * 24 < 2 ^ 64 := by simp at hfit; omega
    have haStep : es + BitVec.ofNat 64 (i * 24) + 24#64 = es + BitVec.ofNat 64 ((i + 1) * 24) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (24#64 : BitVec 64).toNat = 24 from rfl]
      rw [Nat.mod_eq_of_lt (by omega : i * 24 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i * 24 + 24 < 2 ^ 64),
        Nat.mod_eq_of_lt h24]
      omega
    rw [haStep] at hm
    have hmergeStep : ∀ {mX : Mem 64} {sX : LkExprMapSlot} {FX : Mem 64 → Prop},
        (sX.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ region es (i * 24) ⋆ FX) mX →
        (region es ((i + 1) * 24) ⋆ FX) mX := fun {mX sX FX} hX => by
      have h1 := sep_mono (P := sX.atPtr (es + BitVec.ofNat 64 (i * 24)))
        (fun _ hs => lkExprMapSlot_to_region24 hs)
        (by fperm hX : (sX.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ (region es (i * 24) ⋆ FX)) mX)
      have hmg := sf_region_merge (a := es) (n₁ := i * 24) (n₂ := 24) (by omega)
        (by fperm h1 : (region es (i * 24) ⋆ region (es + BitVec.ofNat 64 (i * 24)) 24 ⋆ FX) mX)
      rwa [show i * 24 + 24 = (i + 1) * 24 by omega] at hmg
    have hfit' : (i + 1 + rem.length) * 24 < 2 ^ 64 := by simp at hfit; omega
    have hlenEq : i + 1 + rem.length = i + (s :: rem).length := by simp; omega
    dsimp only [lkExprMapClearExtLoop]
    refine ⟨⟨_, by fperm hm⟩, ?_⟩
    by_cases h1 : s.st = 1#32
    · rw [ite_eq_left h1]
      dsimp only [bagOfExprMapSlots] at hm; rw [ite_eq_left h1, bagAdd_assoc, bagAdd_assoc] at hm
      refine Or.inr ⟨st, bagAdd (bagSingle s.val) (bagAdd (bagOfExprMapSlots rem) rest), _,
        by fperm hm, fun _ st1 ex1 m1 hp1 hm1 => ?_⟩
      have hbag1 : bagAdd ex1 (bagAdd (bagSingle s.val) (bagAdd (bagOfExprMapSlots rem) rest)) =
          bagAdd (bagSingle s.val) (bagAdd (bagOfExprMapSlots rem) (bagAdd ex1 rest)) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hbag1] at hm1
      refine ⟨⟨_, by fperm hm1⟩, Or.inr ⟨st1, bagAdd (bagOfExprMapSlots rem) (bagAdd ex1 rest),
        _, hm1, fun _ st2 ex2 m2 hp2 hm2 => ?_⟩⟩
      have hbag2 : bagAdd ex2 (bagAdd (bagOfExprMapSlots rem) (bagAdd ex1 rest)) =
          bagAdd (bagOfExprMapSlots rem) (bagAdd (bagAdd ex2 ex1) rest) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hbag2] at hm2
      refine ⟨_, by fperm hm2, fun m3 hm3 => ?_⟩
      have hm3' : (lkDecodeModel.inv rt st2 (bagAdd (bagOfExprMapSlots rem)
          (bagAdd (bagAdd ex2 ex1) rest)) ⋆ region es ((i + 1) * 24) ⋆
          lkExprMapSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 24)) rem ⋆ F) m3 := by
        have hm3m := hmergeStep (by fperm hm3 :
          (LkExprMapSlot.empty.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ region es (i * 24) ⋆
           (lkDecodeModel.inv rt st2 _ ⋆
            lkExprMapSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 24)) rem ⋆ F)) m3)
        fperm hm3m
      exact lkExprMapClearExtLoop_decode_aux (i + 1) rem st2 (bagAdd (bagAdd ex2 ex1) rest) m3 K
        hfit' hm3' fun st3 ex3 m4 hp3 hm4 => by
          have hp12 : lkDecodeModel.PreservesRoots st st2 rest :=
            (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)).trans
              (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
          have hp13 : lkDecodeModel.PreservesRoots st st3 rest :=
            hp12.trans (hp3.mono fun _ hq => bagAdd_pos_right hq)
          have hbag3 : bagAdd ex3 (bagAdd (bagAdd ex2 ex1) rest) =
              bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) rest := by
            funext q; dsimp only [bagAdd]; omega
          rw [hbag3, hlenEq] at hm4
          exact hK st3 (bagAdd ex3 (bagAdd ex2 ex1)) m4 hp13 hm4
    · rw [ite_eq_right h1]
      dsimp only [bagOfExprMapSlots] at hm; rw [ite_eq_right h1] at hm
      have hm' : (lkDecodeModel.inv rt st (bagAdd (bagOfExprMapSlots rem) rest) ⋆
          region es ((i + 1) * 24) ⋆
          lkExprMapSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 24)) rem ⋆ F) m := by
        have hm0 := hmergeStep (by fperm hm :
          (s.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ region es (i * 24) ⋆
           (lkDecodeModel.inv rt st _ ⋆
            lkExprMapSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 24)) rem ⋆ F)) m)
        fperm hm0
      exact lkExprMapClearExtLoop_decode_aux (i + 1) rem st rest m K hfit' hm'
        fun st3 ex3 m4 hp3 hm4 => hK st3 ex3 m4 hp3 (hlenEq ▸ hm4)

/-- **Universal Arbitrary-State `lkExprMapDestroyExtSpec` Teardown**:
tears down ANY `LkExprMap` (empty OR arbitrarily populated!) over `lkDecodeModel.inv`, preserving
all outer `rest` roots and every raw block `q` owned by `F`! -/
theorem lkExprMapDestroyExt_decode_any {rt mp : BitVec 64} {d : LkDecodeExprMapData}
    {st0 : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hm : (lkDecodeModel.inv rt st0 (bagAdd d.bag rest) ⋆ d.mem st0 mp ⋆ F) m)
    (hQ : ∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      LkDecodePreservesOn st0 st' rest (fun q => ∀ mF, F mF → q ∈ mF) →
      (lkDecodeModel.inv rt st' (bagAdd extra rest) ⋆ lkExprMapMem mp 0#64 0#64 0#64 ⋆ F) m' →
      Q () m') :
    lkExprMapDestroyExtSpec (rt, mp, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨m1, m2, hu, hd, hInv0, hmMF⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModel.inv rt st0 (bagAdd d.bag rest) ⋆ (d.mem st0 mp ⋆ F)) m)
  obtain ⟨mM, mF, hu2, hd2, hMm, hFm⟩ := sep_iff.mp hmMF
  unfold LkDecodeExprMapData.mem at hMm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hMm
    rcases hMm with ⟨hsl, _, hMapM⟩
    have hbag0 : d.bag = bagEmpty := by unfold LkDecodeExprMapData.bag; rw [hsl]; rfl
    rw [hbag0, bagAdd_empty_left] at hInv0
    have hm0 : (lkExprMapMem mp 0#64 d.cap d.len ⋆ (lkDecodeModel.inv rt st0 rest ⋆ F)) m := by
      have t := sep_iff.mpr ⟨m1, m2, hu, hd, hInv0, sep_iff.mpr ⟨mM, mF, hu2, hd2, hMapM, hFm⟩⟩
      fperm t
    refine ⟨0#64, d.cap, d.len, lkDecodeModel.inv rt st0 rest ⋆ F, hm0, ?_⟩
    simp only [↓reduceIte]
    intro m1 hm1
    refine ⟨0#64, d.cap, 0#64, lkDecodeModel.inv rt st0 rest ⋆ F, hm1, ?_⟩
    simp only [↓reduceIte]
    intro m2 hm2
    exact hQ st0 bagEmpty m2 (LkDecodePreservesOn.refl _ _ _)
      (by rw [bagAdd_empty_left]; fperm hm2)
  · rw [ite_eq_right hes] at hMm
    cases htok : d.tokEs with
    | none => rw [htok] at hMm; exact False.elim hMm
    | some allocSz =>
      rw [htok] at hMm
      rcases hMm with ⟨hslen, hfit24, hliveEs, hMapSlots⟩
      have hEsMem : ∀ mS, (lkExprMapSlotsMem d.es d.slots ⋆
          lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) allocSz) mS → d.es ∈ mS := fun mS hS => by
        have hreg := sep_mono (P := lkExprMapSlotsMem d.es d.slots)
          (fun _ hs => by
            have hr := lkExprMapSlotsMem_to_region d.slots (by omega) hs
            rwa [hslen] at hr) hS
        exact lkDecodeRawLive_region_mem_base hliveEs hreg
      have hEsNeF : ∀ q, (∀ mF0, F mF0 → q ∈ mF0) → q ≠ d.es := fun q hqF => by
        symm
        have hsep : ((lkExprMapSlotsMem d.es d.slots ⋆
            lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) allocSz) ⋆
            (F ⋆ lkExprMapMem mp d.es d.cap d.len)) m2 := by
          have t := sep_iff.mpr ⟨mM, mF, hu2, hd2, hMapSlots, hFm⟩; fperm t
        exact sep_disjoint_mem_ne hsep hEsMem fun _ hQ0 => sep_mem_of_left hQ0 hqF
      have hmAll : (lkDecodeModel.inv rt st0 (bagAdd (bagOfExprMapSlots d.slots) rest) ⋆
          region d.es (0 * 24) ⋆ lkExprMapSlotsMem (d.es + BitVec.ofNat 64 (0 * 24)) d.slots ⋆
          (lkExprMapMem mp d.es d.cap d.len ⋆
           lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) allocSz ⋆ F)) m := by
        simp only [Nat.zero_mul, region_zero, BitVec.add_zero]
        have t := sep_iff.mpr ⟨m1, m2, hu, hd, hInv0,
          sep_iff.mpr ⟨mM, mF, hu2, hd2, hMapSlots, hFm⟩⟩
        unfold LkDecodeExprMapData.bag at t; fperm t
      refine ⟨d.es, d.cap, d.len, _, by fperm hmAll, ?_⟩
      rw [ite_eq_right hes]
      refine ⟨d.slots, hslen, hfit24, ?_⟩
      refine lkExprMapClearExtLoop_decode_aux 0 d.slots st0 rest m _ (by omega) hmAll
        fun st1 ex1 m1 hp1 hm1 => ?_
      rw [Nat.zero_add, hslen] at hm1
      refine ⟨d.len, _, by unfold lkExprMapMem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
      refine ⟨d.es, d.cap, 0#64, _, by unfold lkExprMapMem; fperm hm2, ?_⟩
      rw [ite_eq_right hes]
      refine lkDecodeInv_mheap_free ⟨st1, bagAdd ex1 rest, d.cap.toNat * 24, allocSz,
        lkExprMapMem mp d.es d.cap 0#64 ⋆ F,
        hp1.2 d.es (d.cap.toNat * 24) allocSz hliveEs,
        by unfold lkExprMapMem; fperm hm2, fun st2 m3 hp2 hm3 => ?_⟩
      refine ⟨d.es, d.cap, 0#64, lkDecodeModel.inv rt st2 (bagAdd ex1 rest) ⋆ F,
        by fperm hm3, fun m4 hm4 => ?_⟩
      have hpAll : LkDecodePreservesOn st0 st2 rest (fun q => ∀ mF0, F mF0 → q ∈ mF0) :=
        (LkDecodePreservesOn.of_preservesRoots hp1).trans
          (LkDecodePreservesOn.of_preservesRootsExcept
            (hp2.mono fun _ hq => bagAdd_pos_right hq)
            (fun hmem => hEsNeF d.es hmem rfl))
      exact hQ st2 ex1 m4 hpAll (by fperm hm4)

/-- Root-handle bag owned by occupied slots (`s.st = 1#64`) in an `LkExprPairSet`. -/
@[expose] def bagOfExprPsetSlots : List LkExprPsetSlot → Bag
  | [] => bagEmpty
  | s :: ss =>
    if s.st = 1#64 then
      bagAdd (bagSingle s.a) (bagAdd (bagSingle s.b) (bagOfExprPsetSlots ss))
    else bagOfExprPsetSlots ss

/-- Contiguous `32`-byte `LkExprPsetSlot` array starting at `base`. -/
@[expose] def lkExprPsetSlotsMem (base : BitVec 64) : List LkExprPsetSlot → Mem 64 → Prop
  | [] => emp
  | s :: ss => s.atPtr base ⋆ lkExprPsetSlotsMem (base + 32#64) ss

/-- Arbitrary state descriptor for one `LkExprPairSet` (`es = 0#64` OR live table `es ≠ 0#64`). -/
structure LkDecodeExprPsetData where
  es    : BitVec 64
  cap   : BitVec 64
  len   : BitVec 64
  slots : List LkExprPsetSlot
  tokEs : Option Nat

@[expose] def LkDecodeExprPsetData.empty : LkDecodeExprPsetData :=
  { es := 0#64, cap := 0#64, len := 0#64, slots := [], tokEs := none }

@[expose] def LkDecodeExprPsetData.bag (d : LkDecodeExprPsetData) : Bag :=
  bagOfExprPsetSlots d.slots

@[expose] def LkDecodeExprPsetData.mem (d : LkDecodeExprPsetData) (st : DecodeSt) (sp : BitVec 64) :
    Mem 64 → Prop :=
  if d.es = 0#64 then
    fun m => d.slots = [] ∧ d.tokEs = none ∧ lkExprPsetMem sp 0#64 d.cap d.len m
  else
    match d.tokEs with
    | some allocSz => fun m =>
        d.slots.length = d.cap.toNat ∧ d.cap.toNat * 32 < 2 ^ 64 ∧
        lkDecodeModel.rawLive st d.es (d.cap.toNat * 32) allocSz ∧
        (lkExprPsetMem sp d.es d.cap d.len ⋆ lkExprPsetSlotsMem d.es d.slots ⋆
         lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) m
    | none => fun _ => False

theorem LkDecodeExprPsetData.empty_mem (st : DecodeSt) {sp : BitVec 64} {m : Mem 64}
    (hm : lkExprPsetMem sp 0#64 0#64 0#64 m) : LkDecodeExprPsetData.empty.mem st sp m := by
  unfold LkDecodeExprPsetData.mem LkDecodeExprPsetData.empty
  simp only [↓reduceIte]; exact ⟨trivial, trivial, hm⟩

theorem LkDecodeExprPsetData.preserve {d : LkDecodeExprPsetData} {st st' : DecodeSt}
    {sp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hraw : ∀ sz tk, d.es ≠ 0#64 → lkDecodeModel.rawLive st d.es sz tk →
      lkDecodeModel.rawLive st' d.es sz tk)
    (hm : (d.mem st sp ⋆ R) m) : (d.mem st' sp ⋆ R) m := by
  refine sep_mono (fun _ h => ?_) hm
  unfold LkDecodeExprPsetData.mem at h ⊢
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at h ⊢; exact h
  · rw [ite_eq_right hes] at h ⊢
    cases htok : d.tokEs with
    | none => rw [htok] at h; exact h
    | some allocSz => rw [htok] at h; exact ⟨h.1, h.2.1, hraw _ _ hes h.2.2.1, h.2.2.2⟩

private theorem lkExprPsetSlot_to_region32 {q : BitVec 64} {s : LkExprPsetSlot} {m : Mem 64}
    (h : s.atPtr q m) : region q 32 m := by
  unfold LkExprPsetSlot.atPtr at h
  have a0 := sep_mono (P := cell64 q s.a) (fun _ hx => cell_to_region (b := 8) hx)
    (by fperm h : (cell64 q s.a ⋆ (cell64 (q + 8#64) s.b ⋆
      cell (t := i32) (q + 16#64) s.ha ⋆ cell (t := i32) (q + 20#64) s.hb ⋆
      cell64 (q + 24#64) s.st)) m)
  have a1 := sep_mono (P := cell64 (q + 8#64) s.b) (fun _ hx => cell_to_region (b := 8) hx)
    (by fperm a0 : (cell64 (q + 8#64) s.b ⋆ (region q 8 ⋆
      cell (t := i32) (q + 16#64) s.ha ⋆ cell (t := i32) (q + 20#64) s.hb ⋆
      cell64 (q + 24#64) s.st)) m)
  have a2 := sep_mono (P := cell (t := i32) (q + 16#64) s.ha)
    (fun _ hx => cell_to_region (b := 4) hx)
    (by fperm a1 : (cell (t := i32) (q + 16#64) s.ha ⋆ (region q 8 ⋆ region (q + 8#64) 8 ⋆
      cell (t := i32) (q + 20#64) s.hb ⋆ cell64 (q + 24#64) s.st)) m)
  have a3 := sep_mono (P := cell (t := i32) (q + 20#64) s.hb)
    (fun _ hx => cell_to_region (b := 4) hx)
    (by fperm a2 : (cell (t := i32) (q + 20#64) s.hb ⋆ (region q 8 ⋆ region (q + 8#64) 8 ⋆
      region (q + 16#64) 4 ⋆ cell64 (q + 24#64) s.st)) m)
  have a4 := sep_mono (P := cell64 (q + 24#64) s.st) (fun _ hx => cell_to_region (b := 8) hx)
    (by fperm a3 : (cell64 (q + 24#64) s.st ⋆ (region q 8 ⋆ region (q + 8#64) 8 ⋆
      region (q + 16#64) 4 ⋆ region (q + 20#64) 4)) m)
  have m16 := sf_region_merge (a := q) (n₁ := 8) (n₂ := 8) (by decide)
    (by fperm a4 : (region q 8 ⋆ region (q + 8#64) 8 ⋆ (region (q + 16#64) 4 ⋆
      region (q + 20#64) 4 ⋆ region (q + 24#64) 8)) m)
  have m20 := sf_region_merge (a := q) (n₁ := 16) (n₂ := 4) (by decide)
    (by fperm m16 : (region q 16 ⋆ region (q + 16#64) 4 ⋆ (region (q + 20#64) 4 ⋆
      region (q + 24#64) 8)) m)
  have m24 := sf_region_merge (a := q) (n₁ := 20) (n₂ := 4) (by decide)
    (by fperm m20 : (region q 20 ⋆ region (q + 20#64) 4 ⋆ region (q + 24#64) 8) m)
  have m32 := sf_region_merge (a := q) (n₁ := 24) (n₂ := 8) (by decide)
    (by rw [← sep_emp (p := region (q + 24#64) 8)]; fperm m24)
  rwa [sep_emp] at m32

private theorem lkExprPsetSlotsMem_to_region {base : BitVec 64} :
    ∀ (xs : List LkExprPsetSlot) {m : Mem 64},
      xs.length * 32 ≤ 2 ^ 64 → lkExprPsetSlotsMem base xs m → region base (xs.length * 32) m
  | [], _, _, h => by simpa [lkExprPsetSlotsMem, region_zero] using h
  | x :: xs, m, hfit, h => by
    simp only [lkExprPsetSlotsMem, List.length_cons] at h hfit ⊢
    have h1 := sep_mono (fun _ hx => lkExprPsetSlot_to_region32 hx) h
    have h2 := sep_mono_r (fun _ hxs => lkExprPsetSlotsMem_to_region xs (by omega) hxs) h1
    have hmg := region_merge_eq (a := base) (n1 := 32) (n2 := xs.length * 32)
      (n := (xs.length + 1) * 32) (by omega) hfit
    rwa [← hmg]

private theorem lkExprPsetClearExtLoop_decode_aux {rt es : BitVec 64} {F : Mem 64 → Prop} :
    ∀ (i : Nat) (rem : List LkExprPsetSlot) (st : DecodeSt) (rest : Bag) (m : Mem 64)
      (K : Mem 64 → Prop),
      (i + rem.length) * 32 < 2 ^ 64 →
      (lkDecodeModel.inv rt st (bagAdd (bagOfExprPsetSlots rem) rest) ⋆
       region es (i * 32) ⋆ lkExprPsetSlotsMem (es + BitVec.ofNat 64 (i * 32)) rem ⋆ F) m →
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' rest →
        (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆
         region es ((i + rem.length) * 32) ⋆ F) m' → K m') →
      lkExprPsetClearExtLoop rt es i rem K m
  | i, [], st, rest, m, K, _, hm, hK => by
    dsimp only [lkExprPsetClearExtLoop, bagOfExprPsetSlots, lkExprPsetSlotsMem] at hm ⊢
    rw [bagAdd_empty_left] at hm
    simp only [List.length_nil, Nat.add_zero] at hK
    exact hK st bagEmpty m (DecodeModel.PreservesRoots.refl (M := lkDecodeModel) st rest)
      (by rw [bagAdd_empty_left]; fperm hm)
  | i, s :: rem, st, rest, m, K, hfit, hm, hK => by
    dsimp only [lkExprPsetSlotsMem] at hm
    have h32 : (i + 1) * 32 < 2 ^ 64 := by simp at hfit; omega
    have haStep : es + BitVec.ofNat 64 (i * 32) + 32#64 = es + BitVec.ofNat 64 ((i + 1) * 32) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (32#64 : BitVec 64).toNat = 32 from rfl]
      rw [Nat.mod_eq_of_lt (by omega : i * 32 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i * 32 + 32 < 2 ^ 64),
        Nat.mod_eq_of_lt h32]
      omega
    rw [haStep] at hm
    have hmergeStep : ∀ {mX : Mem 64} {sX : LkExprPsetSlot} {FX : Mem 64 → Prop},
        (sX.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ region es (i * 32) ⋆ FX) mX →
        (region es ((i + 1) * 32) ⋆ FX) mX := fun {mX sX FX} hX => by
      have h1 := sep_mono (P := sX.atPtr (es + BitVec.ofNat 64 (i * 32)))
        (fun _ hs => lkExprPsetSlot_to_region32 hs)
        (by fperm hX : (sX.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ (region es (i * 32) ⋆ FX)) mX)
      have hmg := sf_region_merge (a := es) (n₁ := i * 32) (n₂ := 32) (by omega)
        (by fperm h1 : (region es (i * 32) ⋆ region (es + BitVec.ofNat 64 (i * 32)) 32 ⋆ FX) mX)
      rwa [show i * 32 + 32 = (i + 1) * 32 by omega] at hmg
    have hfit' : (i + 1 + rem.length) * 32 < 2 ^ 64 := by simp at hfit; omega
    have hlenEq : i + 1 + rem.length = i + (s :: rem).length := by simp; omega
    dsimp only [lkExprPsetClearExtLoop]
    refine ⟨⟨_, by fperm hm⟩, ?_⟩
    by_cases h1 : s.st = 1#64
    · rw [ite_eq_left h1]
      dsimp only [bagOfExprPsetSlots] at hm; rw [ite_eq_left h1, bagAdd_assoc, bagAdd_assoc] at hm
      refine Or.inr ⟨st, bagAdd (bagSingle s.b) (bagAdd (bagOfExprPsetSlots rem) rest), _,
        by fperm hm, fun _ st1 ex1 m1 hp1 hm1 => ?_⟩
      have hbag1 : bagAdd ex1 (bagAdd (bagSingle s.b) (bagAdd (bagOfExprPsetSlots rem) rest)) =
          bagAdd (bagSingle s.b) (bagAdd (bagOfExprPsetSlots rem) (bagAdd ex1 rest)) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hbag1] at hm1
      refine ⟨⟨_, by fperm hm1⟩, Or.inr ⟨st1, bagAdd (bagOfExprPsetSlots rem) (bagAdd ex1 rest),
        _, hm1, fun _ st2 ex2 m2 hp2 hm2 => ?_⟩⟩
      have hbag2 : bagAdd ex2 (bagAdd (bagOfExprPsetSlots rem) (bagAdd ex1 rest)) =
          bagAdd (bagOfExprPsetSlots rem) (bagAdd (bagAdd ex2 ex1) rest) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hbag2] at hm2
      refine ⟨_, by fperm hm2, fun m3 hm3 => ?_⟩
      have hm3' : (lkDecodeModel.inv rt st2 (bagAdd (bagOfExprPsetSlots rem)
          (bagAdd (bagAdd ex2 ex1) rest)) ⋆ region es ((i + 1) * 32) ⋆
          lkExprPsetSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 32)) rem ⋆ F) m3 := by
        have hm3m := hmergeStep (by fperm hm3 :
          (LkExprPsetSlot.empty.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ region es (i * 32) ⋆
           (lkDecodeModel.inv rt st2 _ ⋆
            lkExprPsetSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 32)) rem ⋆ F)) m3)
        fperm hm3m
      exact lkExprPsetClearExtLoop_decode_aux (i + 1) rem st2 (bagAdd (bagAdd ex2 ex1) rest) m3 K
        hfit' hm3' fun st3 ex3 m4 hp3 hm4 => by
          have hp12 : lkDecodeModel.PreservesRoots st st2 rest :=
            (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)).trans
              (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
          have hp13 : lkDecodeModel.PreservesRoots st st3 rest :=
            hp12.trans (hp3.mono fun _ hq => bagAdd_pos_right hq)
          have hbag3 : bagAdd ex3 (bagAdd (bagAdd ex2 ex1) rest) =
              bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) rest := by
            funext q; dsimp only [bagAdd]; omega
          rw [hbag3, hlenEq] at hm4
          exact hK st3 (bagAdd ex3 (bagAdd ex2 ex1)) m4 hp13 hm4
    · rw [ite_eq_right h1]
      dsimp only [bagOfExprPsetSlots] at hm; rw [ite_eq_right h1] at hm
      have hm' : (lkDecodeModel.inv rt st (bagAdd (bagOfExprPsetSlots rem) rest) ⋆
          region es ((i + 1) * 32) ⋆
          lkExprPsetSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 32)) rem ⋆ F) m := by
        have hm0 := hmergeStep (by fperm hm :
          (s.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ region es (i * 32) ⋆
           (lkDecodeModel.inv rt st _ ⋆
            lkExprPsetSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 32)) rem ⋆ F)) m)
        fperm hm0
      exact lkExprPsetClearExtLoop_decode_aux (i + 1) rem st rest m K hfit' hm'
        fun st3 ex3 m4 hp3 hm4 => hK st3 ex3 m4 hp3 (hlenEq ▸ hm4)

/-- **Universal Arbitrary-State `lkExprPsetDestroyExtSpec` Teardown**:
tears down ANY `LkExprPairSet` (empty OR arbitrarily populated!) over `lkDecodeModel.inv`! -/
theorem lkExprPsetDestroyExt_decode_any {rt sp : BitVec 64} {d : LkDecodeExprPsetData}
    {st0 : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hm : (lkDecodeModel.inv rt st0 (bagAdd d.bag rest) ⋆ d.mem st0 sp ⋆ F) m)
    (hQ : ∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      LkDecodePreservesOn st0 st' rest (fun q => ∀ mF, F mF → q ∈ mF) →
      (lkDecodeModel.inv rt st' (bagAdd extra rest) ⋆ lkExprPsetMem sp 0#64 0#64 0#64 ⋆ F) m' →
      Q () m') :
    lkExprPsetDestroyExtSpec (rt, sp, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨m1, m2, hu, hd, hInv0, hmMF⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModel.inv rt st0 (bagAdd d.bag rest) ⋆ (d.mem st0 sp ⋆ F)) m)
  obtain ⟨mM, mF, hu2, hd2, hMm, hFm⟩ := sep_iff.mp hmMF
  unfold LkDecodeExprPsetData.mem at hMm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hMm
    rcases hMm with ⟨hsl, _, hSetM⟩
    have hbag0 : d.bag = bagEmpty := by unfold LkDecodeExprPsetData.bag; rw [hsl]; rfl
    rw [hbag0, bagAdd_empty_left] at hInv0
    have hm0 : (lkExprPsetMem sp 0#64 d.cap d.len ⋆ (lkDecodeModel.inv rt st0 rest ⋆ F)) m := by
      have t := sep_iff.mpr ⟨m1, m2, hu, hd, hInv0, sep_iff.mpr ⟨mM, mF, hu2, hd2, hSetM, hFm⟩⟩
      fperm t
    refine ⟨0#64, d.cap, d.len, lkDecodeModel.inv rt st0 rest ⋆ F, hm0, ?_⟩
    simp only [↓reduceIte]; intro m1 hm1
    refine ⟨0#64, d.cap, 0#64, lkDecodeModel.inv rt st0 rest ⋆ F, hm1, ?_⟩
    simp only [↓reduceIte]; intro m2 hm2
    exact hQ st0 bagEmpty m2 (LkDecodePreservesOn.refl _ _ _)
      (by rw [bagAdd_empty_left]; fperm hm2)
  · rw [ite_eq_right hes] at hMm
    cases htok : d.tokEs with
    | none => rw [htok] at hMm; exact False.elim hMm
    | some allocSz =>
      rw [htok] at hMm
      rcases hMm with ⟨hslen, hfit32, hliveEs, hSetSlots⟩
      have hEsMem : ∀ mS, (lkExprPsetSlotsMem d.es d.slots ⋆
          lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) mS → d.es ∈ mS := fun mS hS => by
        have hreg := sep_mono (P := lkExprPsetSlotsMem d.es d.slots)
          (fun _ hs => by
            have hr := lkExprPsetSlotsMem_to_region d.slots (by omega) hs
            rwa [hslen] at hr) hS
        exact lkDecodeRawLive_region_mem_base hliveEs hreg
      have hEsNeF : ∀ q, (∀ mF0, F mF0 → q ∈ mF0) → q ≠ d.es := fun q hqF => by
        symm
        have hsep : ((lkExprPsetSlotsMem d.es d.slots ⋆
            lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) ⋆
            (F ⋆ lkExprPsetMem sp d.es d.cap d.len)) m2 := by
          have t := sep_iff.mpr ⟨mM, mF, hu2, hd2, hSetSlots, hFm⟩; fperm t
        exact sep_disjoint_mem_ne hsep hEsMem fun _ hQ0 => sep_mem_of_left hQ0 hqF
      have hmAll : (lkDecodeModel.inv rt st0 (bagAdd (bagOfExprPsetSlots d.slots) rest) ⋆
          region d.es (0 * 32) ⋆ lkExprPsetSlotsMem (d.es + BitVec.ofNat 64 (0 * 32)) d.slots ⋆
          (lkExprPsetMem sp d.es d.cap d.len ⋆
           lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆ F)) m := by
        simp only [Nat.zero_mul, region_zero, BitVec.add_zero]
        have t := sep_iff.mpr ⟨m1, m2, hu, hd, hInv0,
          sep_iff.mpr ⟨mM, mF, hu2, hd2, hSetSlots, hFm⟩⟩
        unfold LkDecodeExprPsetData.bag at t; fperm t
      refine ⟨d.es, d.cap, d.len, _, by fperm hmAll, ?_⟩
      rw [ite_eq_right hes]
      refine ⟨d.slots, hslen, hfit32, ?_⟩
      refine lkExprPsetClearExtLoop_decode_aux 0 d.slots st0 rest m _ (by omega) hmAll
        fun st1 ex1 m1 hp1 hm1 => ?_
      rw [Nat.zero_add, hslen] at hm1
      refine ⟨d.len, _, by unfold lkExprPsetMem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
      refine ⟨d.es, d.cap, 0#64, _, by unfold lkExprPsetMem; fperm hm2, ?_⟩
      rw [ite_eq_right hes]
      refine lkDecodeInv_mheap_free ⟨st1, bagAdd ex1 rest, d.cap.toNat * 32, allocSz,
        lkExprPsetMem sp d.es d.cap 0#64 ⋆ F,
        hp1.2 d.es (d.cap.toNat * 32) allocSz hliveEs,
        by unfold lkExprPsetMem; fperm hm2, fun st2 m3 hp2 hm3 => ?_⟩
      refine ⟨d.es, d.cap, 0#64, lkDecodeModel.inv rt st2 (bagAdd ex1 rest) ⋆ F,
        by fperm hm3, fun m4 hm4 => ?_⟩
      have hpAll : LkDecodePreservesOn st0 st2 rest (fun q => ∀ mF0, F mF0 → q ∈ mF0) :=
        (LkDecodePreservesOn.of_preservesRoots hp1).trans
          (LkDecodePreservesOn.of_preservesRootsExcept
            (hp2.mono fun _ hq => bagAdd_pos_right hq)
            (fun hmem => hEsNeF d.es hmem rfl))
      exact hQ st2 ex1 m4 hpAll (by fperm hm4)

/-- Arbitrary mutable state descriptor of an initialized `LkTcState` (`ngen` + 5 `LkExprMap`s +
2 `LkExprPairSet`s + `envVer`) over `lkDecodeModel`. -/
structure LkDecodeTcStateData where
  ngPfx  : BitVec 64
  ngIdx  : BitVec 64
  c0     : LkDecodeExprMapData
  c1     : LkDecodeExprMapData
  c2     : LkDecodeExprMapData
  c3     : LkDecodeExprMapData
  c4     : LkDecodeExprMapData
  s0     : LkDecodeExprPsetData
  s1     : LkDecodeExprPsetData
  envVer : BitVec 64

@[expose] def LkDecodeTcStateData.init (ngPfx envVer : BitVec 64) : LkDecodeTcStateData :=
  { ngPfx := ngPfx, ngIdx := 0#64
  , c0 := .empty, c1 := .empty, c2 := .empty, c3 := .empty, c4 := .empty
  , s0 := .empty, s1 := .empty, envVer := envVer }

@[expose] def LkDecodeTcStateData.bag (d : LkDecodeTcStateData) : Bag :=
  bagAdd (bagSingle d.ngPfx)
    (bagAdd d.c0.bag (bagAdd d.c1.bag (bagAdd d.c2.bag
      (bagAdd d.c3.bag (bagAdd d.c4.bag (bagAdd d.s0.bag d.s1.bag))))))

@[expose] def LkDecodeTcStateData.mem (d : LkDecodeTcStateData) (st : DecodeSt)
    (stPtr rt pool envPtr : BitVec 64) : Mem 64 → Prop :=
  cell64 stPtr rt ⋆ cell64 (stPtr + 8#64) pool ⋆ cell64 (stPtr + 16#64) envPtr ⋆
  lkNameGenMem (stPtr + 24#64) d.ngPfx d.ngIdx ⋆
  d.c0.mem st (stPtr + 40#64) ⋆ d.c1.mem st (stPtr + 64#64) ⋆
  d.c2.mem st (stPtr + 88#64) ⋆ d.c3.mem st (stPtr + 112#64) ⋆
  d.c4.mem st (stPtr + 136#64) ⋆ d.s0.mem st (stPtr + 160#64) ⋆
  d.s1.mem st (stPtr + 184#64) ⋆ cell64 (stPtr + 208#64) d.envVer

theorem LkDecodeTcStateData.init_bag (ngPfx envVer : BitVec 64) :
    (LkDecodeTcStateData.init ngPfx envVer).bag = bagSingle ngPfx := by
  funext q
  simp [LkDecodeTcStateData.init, LkDecodeTcStateData.bag, LkDecodeExprMapData.bag,
    LkDecodeExprMapData.empty, LkDecodeExprPsetData.bag, LkDecodeExprPsetData.empty,
    bagOfExprMapSlots, bagOfExprPsetSlots, bagAdd, bagEmpty]

theorem LkDecodeTcStateData.init_mem (st : DecodeSt) {stPtr rt pool envPtr ngPfx envVer : BitVec 64}
    {m : Mem 64}
    (hm : lkTcStateMem stPtr rt pool envPtr ngPfx 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 envVer m) :
    (LkDecodeTcStateData.init ngPfx envVer).mem st stPtr rt pool envPtr m := by
  unfold lkTcStateMem at hm
  unfold LkDecodeTcStateData.mem LkDecodeTcStateData.init
  have h0 := sep_mono (P := lkExprMapMem (stPtr + 40#64) 0#64 0#64 0#64)
    (fun _ h => LkDecodeExprMapData.empty_mem st h) (by fperm hm)
  have h1 := sep_mono (P := lkExprMapMem (stPtr + 64#64) 0#64 0#64 0#64)
    (fun _ h => LkDecodeExprMapData.empty_mem st h) (by fperm h0)
  have h2 := sep_mono (P := lkExprMapMem (stPtr + 88#64) 0#64 0#64 0#64)
    (fun _ h => LkDecodeExprMapData.empty_mem st h) (by fperm h1)
  have h3 := sep_mono (P := lkExprMapMem (stPtr + 112#64) 0#64 0#64 0#64)
    (fun _ h => LkDecodeExprMapData.empty_mem st h) (by fperm h2)
  have h4 := sep_mono (P := lkExprMapMem (stPtr + 136#64) 0#64 0#64 0#64)
    (fun _ h => LkDecodeExprMapData.empty_mem st h) (by fperm h3)
  have h5 := sep_mono (P := lkExprPsetMem (stPtr + 160#64) 0#64 0#64 0#64)
    (fun _ h => LkDecodeExprPsetData.empty_mem st h) (by fperm h4)
  have h6 := sep_mono (P := lkExprPsetMem (stPtr + 184#64) 0#64 0#64 0#64)
    (fun _ h => LkDecodeExprPsetData.empty_mem st h) (by fperm h5)
  fperm h6

theorem LkDecodeTcStateData.header {d : LkDecodeTcStateData} {st : DecodeSt}
    {stPtr rt pool envPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (d.mem st stPtr rt pool envPtr ⋆ R) m) :
    ∃ Rh, (cell64 stPtr rt ⋆ cell64 (stPtr + 8#64) pool ⋆
      cell64 (stPtr + 16#64) envPtr ⋆ Rh) m := by
  unfold LkDecodeTcStateData.mem at hm; exact ⟨_, by fperm hm⟩

theorem LkDecodeTcStateData.mem_base {d : LkDecodeTcStateData} {st : DecodeSt}
    {stPtr rt pool envPtr : BitVec 64} {m : Mem 64}
    (hm : d.mem st stPtr rt pool envPtr m) : stPtr ∈ m := by
  unfold LkDecodeTcStateData.mem at hm
  exact sep_mem_of_left (by fperm hm : (cell64 stPtr rt ⋆ _) m) fun _ => cell64_mem_base

private theorem lkTcStateMem_emptyCaches_to_region216_b {st rt pool env ngP ngI ev : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkTcStateMem st rt pool env ngP ngI 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ev ⋆ R) m) :
    (region st 216 ⋆ R) m := by
  have h27 : (array64 st [rt, pool, env, ngP, ngI, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
      0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
      0#64, ev] ⋆ R) m := by
    unfold lkTcStateMem lkNameGenMem lkExprMapMem lkExprPsetMem at hm
    simp only [array64, BitVec.add_assoc] at hm ⊢; framecalc using hm
  exact sf_array64_to_region (by simp) h27

private theorem lkDecodeExprMapData_mem_es_of_ne {d : LkDecodeExprMapData} {st : DecodeSt}
    {mp : BitVec 64} {m : Mem 64} (hne : d.es ≠ 0#64) (hm : d.mem st mp m) : d.es ∈ m := by
  unfold LkDecodeExprMapData.mem at hm; rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => rw [htok] at hm; exact False.elim hm
  | some allocSz =>
    rw [htok] at hm
    rcases hm with ⟨hslen, hfit24, hlive, hsp⟩
    refine sep_mem_of_left (by fperm hsp :
      ((lkExprMapSlotsMem d.es d.slots ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) allocSz) ⋆
       lkExprMapMem mp d.es d.cap d.len) m) fun _ hS => ?_
    have hreg := sep_mono (P := lkExprMapSlotsMem d.es d.slots)
      (fun _ hs => by
        have hr := lkExprMapSlotsMem_to_region d.slots (by omega) hs
        rwa [hslen] at hr) hS
    exact lkDecodeRawLive_region_mem_base hlive hreg

private theorem lkDecodeExprPsetData_mem_es_of_ne {d : LkDecodeExprPsetData} {st : DecodeSt}
    {sp : BitVec 64} {m : Mem 64} (hne : d.es ≠ 0#64) (hm : d.mem st sp m) : d.es ∈ m := by
  unfold LkDecodeExprPsetData.mem at hm; rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => rw [htok] at hm; exact False.elim hm
  | some allocSz =>
    rw [htok] at hm
    rcases hm with ⟨hslen, hfit32, hlive, hsp⟩
    refine sep_mem_of_left (by fperm hsp :
      ((lkExprPsetSlotsMem d.es d.slots ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) ⋆
       lkExprPsetMem sp d.es d.cap d.len) m) fun _ hS => ?_
    have hreg := sep_mono (P := lkExprPsetSlotsMem d.es d.slots)
      (fun _ hs => by
        have hr := lkExprPsetSlotsMem_to_region d.slots (by omega) hs
        rwa [hslen] at hr) hS
    exact lkDecodeRawLive_region_mem_base hlive hreg

/-- **Universal Arbitrary-State `lkTcStateDestroyExtSpec` Teardown**:
tears down ANY initialized or arbitrarily cache-populated `LkTcState` (`ngen` + all 5 `LkExprMap`s +
both `LkExprPairSet`s) over `lkDecodeModel.inv`, returning `region stPtr 216` while preserving
all outer `rest` roots and EVERY raw block `q` with `q = stPtr ∨ ∀ mF, F mF → q ∈ mF`! -/
theorem lkTcStateDestroyExt_decode_any {rt stPtr pool envPtr : BitVec 64}
    {d : LkDecodeTcStateData} {st0 : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []}
    (hm : (lkDecodeModel.inv rt st0 (bagAdd d.bag rest) ⋆
      d.mem st0 stPtr rt pool envPtr ⋆ F) m)
    (hQ : ∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      LkDecodePreservesOn st0 st' rest (fun q => q = stPtr ∨ ∀ mF, F mF → q ∈ mF) →
      (lkDecodeModel.inv rt st' (bagAdd extra rest) ⋆ region stPtr 216 ⋆ F) m' → Q () m') :
    lkTcStateDestroyExtSpec (stPtr, ()) m Q (fun _ _ _ _ => False) := by
  let KeepOuter : BitVec 64 → Prop := fun q => q = stPtr ∨ ∀ mF, F mF → q ∈ mF
  let Hdr := cell64 stPtr rt ⋆ cell64 (stPtr + 8#64) pool ⋆ cell64 (stPtr + 16#64) envPtr ⋆
    lkNameGenMem (stPtr + 24#64) 1#64 0#64 ⋆ cell64 (stPtr + 208#64) d.envVer
  have hHdrMem : ∀ mH, Hdr mH → stPtr ∈ mH := fun _ hh =>
    sep_mem_of_left (by
      dsimp only [Hdr] at hh
      fperm hh : (cell64 stPtr rt ⋆ (cell64 (stPtr + 8#64) pool ⋆ cell64 (stPtr + 16#64) envPtr ⋆
        lkNameGenMem (stPtr + 24#64) 1#64 0#64 ⋆ cell64 (stPtr + 208#64) d.envVer)) _)
      fun _ => cell64_mem_base
  have hKeepIn : ∀ {FA : Mem 64 → Prop} (P : Mem 64 → Prop),
      (∀ mX, FA mX → (Hdr ⋆ F ⋆ P) mX) →
      ∀ q, KeepOuter q → ∀ mX, FA mX → q ∈ mX := fun P hP q hq mX hmX => by
    have hm' := hP mX hmX
    rcases hq with rfl | hqF
    · exact sep_mem_of_left (by fperm hm' : (Hdr ⋆ (F ⋆ P)) mX) hHdrMem
    · exact sep_mem_of_left (by fperm hm' : (F ⋆ (Hdr ⋆ P)) mX) hqF
  let b6 := bagAdd d.s0.bag (bagAdd d.s1.bag rest)
  let b5 := bagAdd d.c4.bag b6
  let b4 := bagAdd d.c3.bag b5
  let b3 := bagAdd d.c2.bag b4
  let b2 := bagAdd d.c1.bag b3
  let b1 := bagAdd d.c0.bag b2
  have hbag0 : bagAdd d.bag rest = bagAdd (bagSingle d.ngPfx) b1 := by
    funext q; dsimp only [LkDecodeTcStateData.bag, b1, b2, b3, b4, b5, b6, bagAdd]; omega
  rw [hbag0] at hm
  unfold LkDecodeTcStateData.mem at hm
  refine ⟨rt, _, by fperm hm, d.ngPfx, d.ngIdx, _, by fperm hm, fun m1 hm1 => ?_⟩
  refine Or.inr ⟨st0, b1, _, by fperm hm1, fun _ st1 ex1 m2 hp1 hm2 => ?_⟩
  have hPr01 : LkDecodePreservesOn st0 st1 rest KeepOuter :=
    LkDecodePreservesOn.of_preservesRoots
      (hp1.mono fun _ hq => by dsimp only [b1, b2, b3, b4, b5, b6, bagAdd] at *; omega)
  have hPresMap : ∀ {stA stB : DecodeSt} {rb : Bag} {FA Rrest Rcur : Mem 64 → Prop}
      (dM : LkDecodeExprMapData) (mp : BitVec 64) {mX : Mem 64},
      LkDecodePreservesOn stA stB rb (fun q => ∀ mF, FA mF → q ∈ mF) →
      (∀ mF, FA mF → (dM.mem stA mp ⋆ Rrest) mF) →
      (dM.mem stA mp ⋆ Rcur) mX → (dM.mem stB mp ⋆ Rcur) mX := by
    intro stA stB rb FA Rrest Rcur dM mp mX hp hIn hX
    refine dM.preserve (fun sz tk hne hl => hp.2 dM.es sz tk (fun mF hmF =>
      sep_mem_of_left (hIn mF hmF) (fun _ hdM => lkDecodeExprMapData_mem_es_of_ne hne hdM)) hl) hX
  have hPresSet : ∀ {stA stB : DecodeSt} {rb : Bag} {FA Rrest Rcur : Mem 64 → Prop}
      (dS : LkDecodeExprPsetData) (sp : BitVec 64) {mX : Mem 64},
      LkDecodePreservesOn stA stB rb (fun q => ∀ mF, FA mF → q ∈ mF) →
      (∀ mF, FA mF → (dS.mem stA sp ⋆ Rrest) mF) →
      (dS.mem stA sp ⋆ Rcur) mX → (dS.mem stB sp ⋆ Rcur) mX := by
    intro stA stB rb FA Rrest Rcur dS sp mX hp hIn hX
    refine dS.preserve (fun sz tk hne hl => hp.2 dS.es sz tk (fun mF hmF =>
      sep_mem_of_left (hIn mF hmF) (fun _ hdS => lkDecodeExprPsetData_mem_es_of_ne hne hdS)) hl) hX
  have hPres1 : ∀ {dM : LkDecodeExprMapData} {mp : BitVec 64} {P : Mem 64 → Prop} {mX : Mem 64},
      (dM.mem st0 mp ⋆ P) mX → (dM.mem st1 mp ⋆ P) mX :=
    fun {dM _ _ _} h => dM.preserve (fun sz tk _ hl => hp1.2 _ sz tk hl) h
  have hPres1s : ∀ {dS : LkDecodeExprPsetData} {sp : BitVec 64} {P : Mem 64 → Prop} {mX : Mem 64},
      (dS.mem st0 sp ⋆ P) mX → (dS.mem st1 sp ⋆ P) mX :=
    fun {dS _ _ _} h => dS.preserve (fun sz tk _ hl => hp1.2 _ sz tk hl) h
  have hm2' : (lkDecodeModel.inv rt st1 (bagAdd d.c0.bag (bagAdd ex1 b2)) ⋆
      d.c0.mem st1 (stPtr + 40#64) ⋆
      (Hdr ⋆ F ⋆ d.c1.mem st1 (stPtr + 64#64) ⋆ d.c2.mem st1 (stPtr + 88#64) ⋆
       d.c3.mem st1 (stPtr + 112#64) ⋆ d.c4.mem st1 (stPtr + 136#64) ⋆
       d.s0.mem st1 (stPtr + 160#64) ⋆ d.s1.mem st1 (stPtr + 184#64))) m2 := by
    rw [show bagAdd ex1 b1 = bagAdd d.c0.bag (bagAdd ex1 b2) by
      funext q; dsimp only [b1, bagAdd]; omega] at hm2
    have h0 := hPres1 (by fperm hm2 : (d.c0.mem st0 (stPtr + 40#64) ⋆ _) m2)
    have h1 := hPres1 (by fperm h0 : (d.c1.mem st0 (stPtr + 64#64) ⋆ _) m2)
    have h2 := hPres1 (by fperm h1 : (d.c2.mem st0 (stPtr + 88#64) ⋆ _) m2)
    have h3 := hPres1 (by fperm h2 : (d.c3.mem st0 (stPtr + 112#64) ⋆ _) m2)
    have h4 := hPres1 (by fperm h3 : (d.c4.mem st0 (stPtr + 136#64) ⋆ _) m2)
    have h5 := hPres1s (by fperm h4 : (d.s0.mem st0 (stPtr + 160#64) ⋆ _) m2)
    have h6 := hPres1s (by fperm h5 : (d.s1.mem st0 (stPtr + 184#64) ⋆ _) m2)
    dsimp only [Hdr]; fperm h6
  -- Step 1: c0
  refine lkExprMapDestroyExt_decode_any hm2' fun st2 ex2 m3 hp2 hm3 => ?_
  have hPr02 : LkDecodePreservesOn st0 st2 rest KeepOuter :=
    hPr01.trans (hp2.mono
      (fun _ hq => by dsimp only [b2, b3, b4, b5, b6, bagAdd]; omega)
      (hKeepIn (d.c1.mem st1 (stPtr + 64#64) ⋆ d.c2.mem st1 (stPtr + 88#64) ⋆
        d.c3.mem st1 (stPtr + 112#64) ⋆ d.c4.mem st1 (stPtr + 136#64) ⋆
        d.s0.mem st1 (stPtr + 160#64) ⋆ d.s1.mem st1 (stPtr + 184#64)) fun _ h => by fperm h))
  let M0 := lkExprMapMem (stPtr + 40#64) 0#64 0#64 0#64
  have hm3' : (lkDecodeModel.inv rt st2 (bagAdd d.c1.bag (bagAdd (bagAdd ex2 ex1) b3)) ⋆
      d.c1.mem st2 (stPtr + 64#64) ⋆
      (Hdr ⋆ F ⋆ M0 ⋆ d.c2.mem st2 (stPtr + 88#64) ⋆ d.c3.mem st2 (stPtr + 112#64) ⋆
       d.c4.mem st2 (stPtr + 136#64) ⋆ d.s0.mem st2 (stPtr + 160#64) ⋆
       d.s1.mem st2 (stPtr + 184#64))) m3 := by
    rw [show bagAdd ex2 (bagAdd ex1 b2) = bagAdd d.c1.bag (bagAdd (bagAdd ex2 ex1) b3) by
      funext q; dsimp only [b2, bagAdd]; omega] at hm3
    have h1 := hPresMap d.c1 (stPtr + 64#64) hp2 (Rrest := Hdr ⋆ F ⋆ d.c2.mem st1 (stPtr + 88#64) ⋆
      d.c3.mem st1 (stPtr + 112#64) ⋆ d.c4.mem st1 (stPtr + 136#64) ⋆
      d.s0.mem st1 (stPtr + 160#64) ⋆ d.s1.mem st1 (stPtr + 184#64))
      (fun _ h => by fperm h) (Rcur := lkDecodeModel.inv rt st2 _ ⋆ M0 ⋆ Hdr ⋆ F ⋆
      d.c2.mem st1 (stPtr + 88#64) ⋆ d.c3.mem st1 (stPtr + 112#64) ⋆ d.c4.mem st1 (stPtr + 136#64) ⋆
      d.s0.mem st1 (stPtr + 160#64) ⋆ d.s1.mem st1 (stPtr + 184#64)) (by dsimp only [M0]; fperm hm3)
    have h2 := hPresMap d.c2 (stPtr + 88#64) hp2 (Rrest := Hdr ⋆ F ⋆ d.c1.mem st1 (stPtr + 64#64) ⋆
      d.c3.mem st1 (stPtr + 112#64) ⋆ d.c4.mem st1 (stPtr + 136#64) ⋆
      d.s0.mem st1 (stPtr + 160#64) ⋆ d.s1.mem st1 (stPtr + 184#64))
      (fun _ h => by fperm h) (Rcur := lkDecodeModel.inv rt st2 _ ⋆ M0 ⋆ Hdr ⋆ F ⋆
      d.c1.mem st2 (stPtr + 64#64) ⋆ d.c3.mem st1 (stPtr + 112#64) ⋆ d.c4.mem st1 (stPtr + 136#64) ⋆
      d.s0.mem st1 (stPtr + 160#64) ⋆ d.s1.mem st1 (stPtr + 184#64)) (by fperm h1)
    have h3 := hPresMap d.c3 (stPtr + 112#64) hp2 (Rrest := Hdr ⋆ F ⋆ d.c1.mem st1 (stPtr + 64#64) ⋆
      d.c2.mem st1 (stPtr + 88#64) ⋆ d.c4.mem st1 (stPtr + 136#64) ⋆
      d.s0.mem st1 (stPtr + 160#64) ⋆ d.s1.mem st1 (stPtr + 184#64))
      (fun _ h => by fperm h) (Rcur := lkDecodeModel.inv rt st2 _ ⋆ M0 ⋆ Hdr ⋆ F ⋆
      d.c1.mem st2 (stPtr + 64#64) ⋆ d.c2.mem st2 (stPtr + 88#64) ⋆ d.c4.mem st1 (stPtr + 136#64) ⋆
      d.s0.mem st1 (stPtr + 160#64) ⋆ d.s1.mem st1 (stPtr + 184#64)) (by fperm h2)
    have h4 := hPresMap d.c4 (stPtr + 136#64) hp2 (Rrest := Hdr ⋆ F ⋆ d.c1.mem st1 (stPtr + 64#64) ⋆
      d.c2.mem st1 (stPtr + 88#64) ⋆ d.c3.mem st1 (stPtr + 112#64) ⋆
      d.s0.mem st1 (stPtr + 160#64) ⋆ d.s1.mem st1 (stPtr + 184#64))
      (fun _ h => by fperm h) (Rcur := lkDecodeModel.inv rt st2 _ ⋆ M0 ⋆ Hdr ⋆ F ⋆
      d.c1.mem st2 (stPtr + 64#64) ⋆ d.c2.mem st2 (stPtr + 88#64) ⋆ d.c3.mem st2 (stPtr + 112#64) ⋆
      d.s0.mem st1 (stPtr + 160#64) ⋆ d.s1.mem st1 (stPtr + 184#64)) (by fperm h3)
    have h5 := hPresSet d.s0 (stPtr + 160#64) hp2 (Rrest := Hdr ⋆ F ⋆ d.c1.mem st1 (stPtr + 64#64) ⋆
      d.c2.mem st1 (stPtr + 88#64) ⋆ d.c3.mem st1 (stPtr + 112#64) ⋆
      d.c4.mem st1 (stPtr + 136#64) ⋆ d.s1.mem st1 (stPtr + 184#64))
      (fun _ h => by fperm h) (Rcur := lkDecodeModel.inv rt st2 _ ⋆ M0 ⋆ Hdr ⋆ F ⋆
      d.c1.mem st2 (stPtr + 64#64) ⋆ d.c2.mem st2 (stPtr + 88#64) ⋆ d.c3.mem st2 (stPtr + 112#64) ⋆
      d.c4.mem st2 (stPtr + 136#64) ⋆ d.s1.mem st1 (stPtr + 184#64)) (by fperm h4)
    have h6 := hPresSet d.s1 (stPtr + 184#64) hp2 (Rrest := Hdr ⋆ F ⋆ d.c1.mem st1 (stPtr + 64#64) ⋆
      d.c2.mem st1 (stPtr + 88#64) ⋆ d.c3.mem st1 (stPtr + 112#64) ⋆
      d.c4.mem st1 (stPtr + 136#64) ⋆ d.s0.mem st1 (stPtr + 160#64))
      (fun _ h => by fperm h) (Rcur := lkDecodeModel.inv rt st2 _ ⋆ M0 ⋆ Hdr ⋆ F ⋆
      d.c1.mem st2 (stPtr + 64#64) ⋆ d.c2.mem st2 (stPtr + 88#64) ⋆ d.c3.mem st2 (stPtr + 112#64) ⋆
      d.c4.mem st2 (stPtr + 136#64) ⋆ d.s0.mem st2 (stPtr + 160#64)) (by fperm h5)
    fperm h6
  -- Step 2: c1
  refine lkExprMapDestroyExt_decode_any hm3' fun st3 ex3 m4 hp3 hm4 => ?_
  have hPr03 : LkDecodePreservesOn st0 st3 rest KeepOuter :=
    hPr02.trans (hp3.mono
      (fun _ hq => by dsimp only [b3, b4, b5, b6, bagAdd]; omega)
      (hKeepIn (M0 ⋆ d.c2.mem st2 (stPtr + 88#64) ⋆ d.c3.mem st2 (stPtr + 112#64) ⋆
        d.c4.mem st2 (stPtr + 136#64) ⋆ d.s0.mem st2 (stPtr + 160#64) ⋆
        d.s1.mem st2 (stPtr + 184#64)) fun _ h => by fperm h))
  let M1 := lkExprMapMem (stPtr + 64#64) 0#64 0#64 0#64
  have hm4' : (lkDecodeModel.inv rt st3
      (bagAdd d.c2.bag (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) b4)) ⋆
      d.c2.mem st3 (stPtr + 88#64) ⋆
      (Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆ d.c3.mem st3 (stPtr + 112#64) ⋆ d.c4.mem st3 (stPtr + 136#64) ⋆
       d.s0.mem st3 (stPtr + 160#64) ⋆ d.s1.mem st3 (stPtr + 184#64))) m4 := by
    rw [show bagAdd ex3 (bagAdd (bagAdd ex2 ex1) b3) =
        bagAdd d.c2.bag (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) b4) by
      funext q; dsimp only [b3, bagAdd]; omega] at hm4
    have h2 := hPresMap d.c2 (stPtr + 88#64) hp3 (Rrest := Hdr ⋆ F ⋆ M0 ⋆
      d.c3.mem st2 (stPtr + 112#64) ⋆ d.c4.mem st2 (stPtr + 136#64) ⋆
      d.s0.mem st2 (stPtr + 160#64) ⋆ d.s1.mem st2 (stPtr + 184#64))
      (fun _ h => by fperm h) (Rcur := lkDecodeModel.inv rt st3 _ ⋆ M1 ⋆ Hdr ⋆ F ⋆ M0 ⋆
      d.c3.mem st2 (stPtr + 112#64) ⋆ d.c4.mem st2 (stPtr + 136#64) ⋆
      d.s0.mem st2 (stPtr + 160#64) ⋆ d.s1.mem st2 (stPtr + 184#64)) (by dsimp only [M1]; fperm hm4)
    have h3 := hPresMap d.c3 (stPtr + 112#64) hp3 (Rrest := Hdr ⋆ F ⋆ M0 ⋆
      d.c2.mem st2 (stPtr + 88#64) ⋆ d.c4.mem st2 (stPtr + 136#64) ⋆
      d.s0.mem st2 (stPtr + 160#64) ⋆ d.s1.mem st2 (stPtr + 184#64))
      (fun _ h => by fperm h) (Rcur := lkDecodeModel.inv rt st3 _ ⋆ M1 ⋆ Hdr ⋆ F ⋆ M0 ⋆
      d.c2.mem st3 (stPtr + 88#64) ⋆ d.c4.mem st2 (stPtr + 136#64) ⋆
      d.s0.mem st2 (stPtr + 160#64) ⋆ d.s1.mem st2 (stPtr + 184#64)) (by fperm h2)
    have h4 := hPresMap d.c4 (stPtr + 136#64) hp3 (Rrest := Hdr ⋆ F ⋆ M0 ⋆
      d.c2.mem st2 (stPtr + 88#64) ⋆ d.c3.mem st2 (stPtr + 112#64) ⋆
      d.s0.mem st2 (stPtr + 160#64) ⋆ d.s1.mem st2 (stPtr + 184#64))
      (fun _ h => by fperm h) (Rcur := lkDecodeModel.inv rt st3 _ ⋆ M1 ⋆ Hdr ⋆ F ⋆ M0 ⋆
      d.c2.mem st3 (stPtr + 88#64) ⋆ d.c3.mem st3 (stPtr + 112#64) ⋆
      d.s0.mem st2 (stPtr + 160#64) ⋆ d.s1.mem st2 (stPtr + 184#64)) (by fperm h3)
    have h5 := hPresSet d.s0 (stPtr + 160#64) hp3 (Rrest := Hdr ⋆ F ⋆ M0 ⋆
      d.c2.mem st2 (stPtr + 88#64) ⋆ d.c3.mem st2 (stPtr + 112#64) ⋆
      d.c4.mem st2 (stPtr + 136#64) ⋆ d.s1.mem st2 (stPtr + 184#64))
      (fun _ h => by fperm h) (Rcur := lkDecodeModel.inv rt st3 _ ⋆ M1 ⋆ Hdr ⋆ F ⋆ M0 ⋆
      d.c2.mem st3 (stPtr + 88#64) ⋆ d.c3.mem st3 (stPtr + 112#64) ⋆
      d.c4.mem st3 (stPtr + 136#64) ⋆ d.s1.mem st2 (stPtr + 184#64)) (by fperm h4)
    have h6 := hPresSet d.s1 (stPtr + 184#64) hp3 (Rrest := Hdr ⋆ F ⋆ M0 ⋆
      d.c2.mem st2 (stPtr + 88#64) ⋆ d.c3.mem st2 (stPtr + 112#64) ⋆
      d.c4.mem st2 (stPtr + 136#64) ⋆ d.s0.mem st2 (stPtr + 160#64))
      (fun _ h => by fperm h) (Rcur := lkDecodeModel.inv rt st3 _ ⋆ M1 ⋆ Hdr ⋆ F ⋆ M0 ⋆
      d.c2.mem st3 (stPtr + 88#64) ⋆ d.c3.mem st3 (stPtr + 112#64) ⋆
      d.c4.mem st3 (stPtr + 136#64) ⋆ d.s0.mem st3 (stPtr + 160#64)) (by fperm h5)
    fperm h6
  -- Step 3: c2
  refine lkExprMapDestroyExt_decode_any hm4' fun st4 ex4 m5 hp4 hm5 => ?_
  have hPr04 : LkDecodePreservesOn st0 st4 rest KeepOuter :=
    hPr03.trans (hp4.mono
      (fun _ hq => by dsimp only [b4, b5, b6, bagAdd]; omega)
      (hKeepIn (M0 ⋆ M1 ⋆ d.c3.mem st3 (stPtr + 112#64) ⋆ d.c4.mem st3 (stPtr + 136#64) ⋆
        d.s0.mem st3 (stPtr + 160#64) ⋆ d.s1.mem st3 (stPtr + 184#64)) fun _ h => by fperm h))
  let M2 := lkExprMapMem (stPtr + 88#64) 0#64 0#64 0#64
  let exA := bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1))
  have hm5' : (lkDecodeModel.inv rt st4 (bagAdd d.c3.bag (bagAdd exA b5)) ⋆
      d.c3.mem st4 (stPtr + 112#64) ⋆
      (Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆ M2 ⋆ d.c4.mem st4 (stPtr + 136#64) ⋆
       d.s0.mem st4 (stPtr + 160#64) ⋆ d.s1.mem st4 (stPtr + 184#64))) m5 := by
    rw [show bagAdd ex4 (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) b4) =
        bagAdd d.c3.bag (bagAdd exA b5) by
      funext q; dsimp only [b4, exA, bagAdd]; omega] at hm5
    have h3 := hPresMap d.c3 (stPtr + 112#64) hp4 (Rrest := Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆
      d.c4.mem st3 (stPtr + 136#64) ⋆ d.s0.mem st3 (stPtr + 160#64) ⋆
      d.s1.mem st3 (stPtr + 184#64))
      (fun _ h => by fperm h) (Rcur := lkDecodeModel.inv rt st4 _ ⋆ M2 ⋆ Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆
      d.c4.mem st3 (stPtr + 136#64) ⋆ d.s0.mem st3 (stPtr + 160#64) ⋆
      d.s1.mem st3 (stPtr + 184#64)) (by dsimp only [M2]; fperm hm5)
    have h4 := hPresMap d.c4 (stPtr + 136#64) hp4 (Rrest := Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆
      d.c3.mem st3 (stPtr + 112#64) ⋆ d.s0.mem st3 (stPtr + 160#64) ⋆
      d.s1.mem st3 (stPtr + 184#64))
      (fun _ h => by fperm h) (Rcur := lkDecodeModel.inv rt st4 _ ⋆ M2 ⋆ Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆
      d.c3.mem st4 (stPtr + 112#64) ⋆ d.s0.mem st3 (stPtr + 160#64) ⋆
      d.s1.mem st3 (stPtr + 184#64)) (by fperm h3)
    have h5 := hPresSet d.s0 (stPtr + 160#64) hp4 (Rrest := Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆
      d.c3.mem st3 (stPtr + 112#64) ⋆ d.c4.mem st3 (stPtr + 136#64) ⋆
      d.s1.mem st3 (stPtr + 184#64))
      (fun _ h => by fperm h) (Rcur := lkDecodeModel.inv rt st4 _ ⋆ M2 ⋆ Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆
      d.c3.mem st4 (stPtr + 112#64) ⋆ d.c4.mem st4 (stPtr + 136#64) ⋆
      d.s1.mem st3 (stPtr + 184#64)) (by fperm h4)
    have h6 := hPresSet d.s1 (stPtr + 184#64) hp4 (Rrest := Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆
      d.c3.mem st3 (stPtr + 112#64) ⋆ d.c4.mem st3 (stPtr + 136#64) ⋆
      d.s0.mem st3 (stPtr + 160#64))
      (fun _ h => by fperm h) (Rcur := lkDecodeModel.inv rt st4 _ ⋆ M2 ⋆ Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆
      d.c3.mem st4 (stPtr + 112#64) ⋆ d.c4.mem st4 (stPtr + 136#64) ⋆
      d.s0.mem st4 (stPtr + 160#64)) (by fperm h5)
    fperm h6
  -- Step 4: c3
  refine lkExprMapDestroyExt_decode_any hm5' fun st5 ex5 m6 hp5 hm6 => ?_
  have hPr05 : LkDecodePreservesOn st0 st5 rest KeepOuter :=
    hPr04.trans (hp5.mono
      (fun _ hq => by dsimp only [b5, b6, bagAdd]; omega)
      (hKeepIn (M0 ⋆ M1 ⋆ M2 ⋆ d.c4.mem st4 (stPtr + 136#64) ⋆
        d.s0.mem st4 (stPtr + 160#64) ⋆ d.s1.mem st4 (stPtr + 184#64)) fun _ h => by fperm h))
  let M3 := lkExprMapMem (stPtr + 112#64) 0#64 0#64 0#64
  have hm6' : (lkDecodeModel.inv rt st5 (bagAdd d.c4.bag (bagAdd (bagAdd ex5 exA) b6)) ⋆
      d.c4.mem st5 (stPtr + 136#64) ⋆
      (Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ d.s0.mem st5 (stPtr + 160#64) ⋆
       d.s1.mem st5 (stPtr + 184#64))) m6 := by
    rw [show bagAdd ex5 (bagAdd exA b5) = bagAdd d.c4.bag (bagAdd (bagAdd ex5 exA) b6) by
      funext q; dsimp only [b5, bagAdd]; omega] at hm6
    have h4 := hPresMap d.c4 (stPtr + 136#64) hp5 (Rrest := Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆ M2 ⋆
      d.s0.mem st4 (stPtr + 160#64) ⋆ d.s1.mem st4 (stPtr + 184#64))
      (fun _ h => by fperm h) (Rcur := lkDecodeModel.inv rt st5 _ ⋆ M3 ⋆ Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆ M2 ⋆
      d.s0.mem st4 (stPtr + 160#64) ⋆ d.s1.mem st4 (stPtr + 184#64)) (by dsimp only [M3]; fperm hm6)
    have h5 := hPresSet d.s0 (stPtr + 160#64) hp5 (Rrest := Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆ M2 ⋆
      d.c4.mem st4 (stPtr + 136#64) ⋆ d.s1.mem st4 (stPtr + 184#64))
      (fun _ h => by fperm h) (Rcur := lkDecodeModel.inv rt st5 _ ⋆ M3 ⋆ Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆ M2 ⋆
      d.c4.mem st5 (stPtr + 136#64) ⋆ d.s1.mem st4 (stPtr + 184#64)) (by fperm h4)
    have h6 := hPresSet d.s1 (stPtr + 184#64) hp5 (Rrest := Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆ M2 ⋆
      d.c4.mem st4 (stPtr + 136#64) ⋆ d.s0.mem st4 (stPtr + 160#64))
      (fun _ h => by fperm h) (Rcur := lkDecodeModel.inv rt st5 _ ⋆ M3 ⋆ Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆ M2 ⋆
      d.c4.mem st5 (stPtr + 136#64) ⋆ d.s0.mem st5 (stPtr + 160#64)) (by fperm h5)
    fperm h6
  -- Step 5: c4
  refine lkExprMapDestroyExt_decode_any hm6' fun st6 ex6 m7 hp6 hm7 => ?_
  have hPr06 : LkDecodePreservesOn st0 st6 rest KeepOuter :=
    hPr05.trans (hp6.mono
      (fun _ hq => by dsimp only [b6, bagAdd]; omega)
      (hKeepIn (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ d.s0.mem st5 (stPtr + 160#64) ⋆
        d.s1.mem st5 (stPtr + 184#64)) fun _ h => by fperm h))
  let M4 := lkExprMapMem (stPtr + 136#64) 0#64 0#64 0#64
  have hm7' : (lkDecodeModel.inv rt st6
      (bagAdd d.s0.bag (bagAdd (bagAdd ex6 (bagAdd ex5 exA)) (bagAdd d.s1.bag rest))) ⋆
      d.s0.mem st6 (stPtr + 160#64) ⋆
      (Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ d.s1.mem st6 (stPtr + 184#64))) m7 := by
    rw [show bagAdd ex6 (bagAdd (bagAdd ex5 exA) b6) =
        bagAdd d.s0.bag (bagAdd (bagAdd ex6 (bagAdd ex5 exA)) (bagAdd d.s1.bag rest)) by
      funext q; dsimp only [b6, bagAdd]; omega] at hm7
    have h5 := hPresSet d.s0 (stPtr + 160#64) hp6 (Rrest := Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆
      d.s1.mem st5 (stPtr + 184#64)) (fun _ h => by fperm h)
      (Rcur := lkDecodeModel.inv rt st6 _ ⋆ M4 ⋆ Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆
        d.s1.mem st5 (stPtr + 184#64)) (by dsimp only [M4]; fperm hm7)
    have h6 := hPresSet d.s1 (stPtr + 184#64) hp6 (Rrest := Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆
      d.s0.mem st5 (stPtr + 160#64)) (fun _ h => by fperm h)
      (Rcur := lkDecodeModel.inv rt st6 _ ⋆ M4 ⋆ Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆
        d.s0.mem st6 (stPtr + 160#64)) (by fperm h5)
    fperm h6
  -- Step 6: s0
  refine lkExprPsetDestroyExt_decode_any hm7' fun st7 ex7 m8 hp7 hm8 => ?_
  have hPr07 : LkDecodePreservesOn st0 st7 rest KeepOuter :=
    hPr06.trans (hp7.mono
      (fun _ hq => by dsimp only [bagAdd]; omega)
      (hKeepIn (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ d.s1.mem st6 (stPtr + 184#64)) fun _ h => by fperm h))
  let S0 := lkExprPsetMem (stPtr + 160#64) 0#64 0#64 0#64
  let exB := bagAdd ex7 (bagAdd ex6 (bagAdd ex5 exA))
  have hm8' : (lkDecodeModel.inv rt st7 (bagAdd d.s1.bag (bagAdd exB rest)) ⋆
      d.s1.mem st7 (stPtr + 184#64) ⋆ (Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0)) m8 := by
    rw [show bagAdd ex7 (bagAdd (bagAdd ex6 (bagAdd ex5 exA)) (bagAdd d.s1.bag rest)) =
        bagAdd d.s1.bag (bagAdd exB rest) by
      funext q; dsimp only [exB, bagAdd]; omega] at hm8
    have h6 := hPresSet d.s1 (stPtr + 184#64) hp7 (Rrest := Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4)
      (fun _ h => by fperm h) (Rcur := lkDecodeModel.inv rt st7 _ ⋆ S0 ⋆ Hdr ⋆ F ⋆ M0 ⋆ M1 ⋆
        M2 ⋆ M3 ⋆ M4) (by dsimp only [S0]; fperm hm8)
    fperm h6
  -- Step 7: s1 & zero env/envVer
  refine lkExprPsetDestroyExt_decode_any hm8' fun st8 ex8 m9 hp8 hm9 => ?_
  have hPr08 : LkDecodePreservesOn st0 st8 rest KeepOuter :=
    hPr07.trans (hp8.mono
      (fun _ hq => by dsimp only [bagAdd]; omega)
      (hKeepIn (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0) fun _ h => by fperm h))
  let S1 := lkExprPsetMem (stPtr + 184#64) 0#64 0#64 0#64
  refine ⟨envPtr, d.envVer,
    cell64 stPtr rt ⋆ cell64 (stPtr + 8#64) pool ⋆ lkNameGenMem (stPtr + 24#64) 1#64 0#64 ⋆
    M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆
    lkDecodeModel.inv rt st8 (bagAdd (bagAdd ex8 exB) rest) ⋆ F,
    by rw [← bagAdd_assoc] at hm9; dsimp only [Hdr, S1] at hm9 ⊢; fperm hm9, fun m10 hm10 => ?_⟩
  have hreg := lkTcStateMem_emptyCaches_to_region216_b (st := stPtr) (m := m10)
    (R := lkDecodeModel.inv rt st8 (bagAdd (bagAdd ex8 exB) rest) ⋆ F)
    (by unfold lkTcStateMem; dsimp only [M0, M1, M2, M3, M4, S0, S1] at hm10; fperm hm10)
  exact hQ st8 (bagAdd ex8 exB) m10 hPr08 (by fperm hreg)

private theorem lkKernelFresh_strObj_atPtr_b {s : BitVec 64} {cap1 : Nat} (h46 : 46 ≤ cap1)
    (hfit : cap1 ≤ 2 ^ 64) :
    let sObj : LkHeapObj :=
      { hdr := lkStrHdr, cap := cap1, pay := .string 14 14 13 lkKernelFreshBytes }
    sObj.pay.Wf sObj.hdr sObj.cap ∧ LkObjCsSzWf sObj ∧
    sObj.atPtr s =
      (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
       cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
       bytes (s + 32#64) lkKernelFreshBytes ⋆ region (s + 46#64) (cap1 - 46)) := by
  intro sObj
  have hlen : lkKernelFreshBytes.length = 14 := rfl
  refine ⟨⟨by simp [sObj, lkStrHdr, lkTagString], by decide, by decide, hlen, by omega, hfit⟩,
    (fun _ _ hc => by cases hc), ?_⟩
  dsimp only [sObj, LkHeapObj.atPtr, LkObjPayload.atPtr]; simp only [hlen]
  change (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
      (cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
       bytes (s + 32#64) lkKernelFreshBytes ⋆ region (s + 46#64) (cap1 - 46))) = _
  ac_rfl

private theorem lkNameMkStr_ctorObj_atPtr_b {p pre s hash : BitVec 64} {cap2 : Nat}
    (h32 : 32 ≤ cap2) (hfit : cap2 ≤ 2 ^ 64) :
    let nmObj : LkHeapObj :=
      { hdr := lkMkCtorHdr 1 2 8, cap := cap2, pay := .ctor [pre, s] (scalarToBytes i64 hash) }
    nmObj.pay.Wf nmObj.hdr nmObj.cap ∧ LkObjCsSzWf nmObj ∧
    nmObj.atPtr p =
      (LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
       cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s ⋆
       cell64 (p + 24#64) hash ⋆ region (p + 32#64) (cap2 - 32)) := by
  intro nmObj
  have hscLen : (scalarToBytes i64 hash).length = 8 := scalarToBytes_length i64 hash
  have hwf : nmObj.pay.Wf nmObj.hdr nmObj.cap :=
    ⟨by simp [nmObj, lkMkCtorHdr, lkMaxCtorTag], by simp [nmObj, lkMkCtorHdr],
     by simp [lkMaxCtorNumObjs], by simp [hscLen]; omega, hfit⟩
  have hcs : LkObjCsSzWf nmObj :=
    lkObjCsSzWf_mkCtor (tag := 1) (objs := [pre, s]) (sc := scalarToBytes i64 hash) (cap := cap2)
      (by unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; simp [hscLen])
      (by unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; simp [hscLen]; omega)
  refine ⟨hwf, hcs, ?_⟩
  dsimp only [nmObj, LkHeapObj.atPtr, LkObjPayload.atPtr]
  rw [array64_cons, array64_cons, array64_nil, sep_emp, hscLen]
  simp only [List.length_cons, List.length_nil]
  have ha16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hcell24 : bytes (p + BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8)) (scalarToBytes i64 hash) =
      cell64 (p + 24#64) hash := rfl
  rw [ha16, hcell24]
  change (LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
      ((cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s) ⋆
       cell64 (p + 24#64) hash ⋆ region (p + 32#64) (cap2 - 32))) = _
  ac_rfl

/-- Canonical `_kernel_fresh` prefix name allocated by `lk_ngen_init_kernel_fresh`. -/
@[expose] def lkKernelFreshName : LkName :=
  .str .anonymous (lkKernelFreshBytes.take 13)

/-- Enriched `lkTcStateInitExtSpec` witness over `lkDecodeModel.inv`:
exposes BOTH exact `lkTcEnvVerTag envPtr ver0` (matching the live `envPtr + 40#64 ↦ ver0` cell)
AND `lkDecodeModel.denName st2 nm lkKernelFreshName` (guaranteeing `nm ≠ 0#64` and real
`_kernel_fresh` `LkName` realization at loop entry for `TcInv` / `MvTcInv`)! -/
theorem lkTcStateInitExt_decode_witness_rich {rt stRaw pool envPtr ver0 : BitVec 64}
    {st0 : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hEnv : (envPtr = 0#64 ∧ ver0 = 0#64) ∨ ∃ F', F = (cell64 (envPtr + 40#64) ver0 ⋆ F'))
    (hm0 : (lkDecodeModel.inv rt st0 roots ⋆ region stRaw 216 ⋆ F) m0)
    (hOom : ∀ (st' : DecodeSt) (extra : Bag) (m1 : Mem 64),
      lkDecodeModel.PreservesRoots st0 st' roots →
      (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆ region stRaw 216 ⋆ F) m1 → Q (0#32, ()) m1)
    (hOk : ∀ (nm : BitVec 64) (st2 : DecodeSt) (m1 : Mem 64),
      lkDecodeModel.PreservesRoots st0 st2 roots →
      lkDecodeModel.denName st2 nm lkKernelFreshName →
      (lkDecodeModel.inv rt st2 (bagAdd (bagSingle nm) roots) ⋆
       lkTcStateMem stRaw rt pool envPtr nm 0#64
         0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
         0#64 0#64 0#64 0#64 0#64 0#64 (lkTcEnvVerTag envPtr ver0) ⋆ F) m1 →
      Q (1#32, ()) m1) :
    lkTcStateInitExtSpec (stRaw, rt, pool, envPtr, ()) m0 Q (fun _ _ _ _ => False) := by
  have hStrMemAt : ∀ {s : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64},
      (cell64 (s + 8#64) 14#64 ⋆ bytes (s + 32#64) lkKernelFreshBytes ⋆ R) m →
      lkStringMemAt s (lkKernelFreshBytes.take 13) m := fun {s R m} hm => by
    have hsp : bytes (s + 32#64) lkKernelFreshBytes =
        (bytes (s + 32#64) (lkKernelFreshBytes.take 13) ⋆
         bytes (s + 32#64 + BitVec.ofNat 64 (lkKernelFreshBytes.take 13).length) [0]) := by
      have hlen : lkKernelFreshBytes = lkKernelFreshBytes.take 13 ++ [0] := by decide
      rw [hlen]; unfold bytes; exact Mem.At_append_sep _ _ _ (by decide)
    rw [hsp] at hm
    refine ⟨by decide,
      bytes (s + 32#64 + BitVec.ofNat 64 (lkKernelFreshBytes.take 13).length) [0] ⋆ R, ?_⟩
    rw [show BitVec.ofNat 64 ((lkKernelFreshBytes.take 13).length + 1) = 14#64 by decide]; fperm hm
  have hAfterPre : ∀ (m1 : Mem 64),
      (lkDecodeModel.inv rt st0 roots ⋆
       lkTcStateInitPreNgen stRaw rt pool envPtr (lkTcEnvVerTag envPtr ver0) ⋆ F) m1 →
      lkCps lkNgenInitKernelFreshExtSpec (rt, stRaw + 24#64, ()) (fun (ok, ()) m2 =>
        Q (if ok = 0#32 then 0#32 else 1#32, ()) m2) m1 := by
    intro m1 hm1
    let stNoNg : Mem 64 → Prop :=
      cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
      lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
      lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆ lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
      lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
      cell64 (stRaw + 208#64) (lkTcEnvVerTag envPtr ver0)
    have hPreEq : lkTcStateInitPreNgen stRaw rt pool envPtr (lkTcEnvVerTag envPtr ver0) =
        (region (stRaw + 24#64) 16 ⋆ stNoNg) := by
      funext x; apply propext; unfold lkTcStateInitPreNgen; dsimp only [stNoNg]
      constructor <;> intro hx <;> fperm hx
    rw [hPreEq] at hm1
    obtain ⟨mI, mR, huI, hdI, ⟨w0, hrl0, hnd0, hrc0, hwmem0⟩, hmR⟩ := sep_iff.mp (by fperm hm1 :
      (lkDecodeModel.inv rt st0 roots ⋆ (region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ F)) m1)
    let Rw0 := lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
      lkHeapObjsMem st0.1 w0.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []
    have hm1Flat : (MultiHeapInv rt w0.regs w0.live ⋆ lkRtMetaMem rt w0.rm ⋆
        region (stRaw + 24#64) 16 ⋆ (Rw0 ⋆ stNoNg ⋆ F)) m1 := by
      have t := sep_iff.mpr ⟨mI, mR, huI, hdI, hwmem0, hmR⟩
      unfold LkDecodeZoneData.mem at t; dsimp only [Rw0]; fperm t
    refine ⟨w0.regs, w0.live, w0.rm, Rw0 ⋆ stNoNg ⋆ F, hm1Flat,
      fun mOom _ hmOom => ?_, fun s m2 hs => ?_⟩
    · simp only [↓reduceIte]
      have hInvOom : (lkDecodeModel.inv rt st0 (bagAdd bagEmpty roots) ⋆
          (lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ stNoNg ⋆ F)) mOom := by
        rw [bagAdd_empty_left]
        have t : (w0.mem ⋆ (lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ stNoNg ⋆ F)) mOom := by
          unfold LkDecodeZoneData.mem; dsimp only [Rw0] at hmOom; fperm hmOom
        exact sep_mono (fun _ hw => ⟨w0, hrl0, hnd0, hrc0, hw⟩) t
      have hRegOom := lkTcStateMem_emptyCaches_to_region216_b (st := stRaw) (m := mOom)
        (R := lkDecodeModel.inv rt st0 (bagAdd bagEmpty roots) ⋆ F)
        (by unfold lkTcStateMem; dsimp only [stNoNg] at hInvOom; fperm hInvOom)
      exact hOom st0 bagEmpty mOom ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩ (by fperm hRegOom)
    · rcases hs with ⟨regs1, cap1, _, hsNe, hsAl, hsNs, h46, hcap1, hlvNoneS, hm2⟩
      have hcap1Fit : cap1 ≤ 2 ^ 64 := by rw [hcap1]; decide
      obtain ⟨hSWf, hSCs, hSAtEq⟩ := lkKernelFresh_strObj_atPtr_b (s := s) h46 hcap1Fit
      let sObj : LkHeapObj :=
        { hdr := lkStrHdr, cap := cap1, pay := .string 14 14 13 lkKernelFreshBytes }
      have hSMem : lkStringMemAt s (lkKernelFreshBytes.take 13) m2 := hStrMemAt (by fperm hm2)
      have hBagNil : bagAdd (bagOfPtrList []) roots = roots := by
        funext q; simp [bagOfPtrList, bagAdd, bagEmpty]
      have hIns1 := lkDecodeInv_insert_fresh (consumed := []) (rest := roots)
        (eo := sObj) (extraLive := AllocMap.insert w0.live s cap1) (liveMpz' := w0.rm.liveMpzLimbs)
        w0 (by rw [hBagNil]; exact hrl0) hnd0 (by rw [hBagNil]; exact hrc0)
        hsNe hsNs hsAl rfl hSWf hSCs (fun _ _ _ _ _ h => by cases h) hlvNoneS
        (fun _ _ _ => rfl) (fun _ h => by cases h) (Or.inl ⟨rfl, rfl⟩)
        (by dsimp only [Rw0] at hm2; rw [hSAtEq]; fperm hm2)
      obtain ⟨_, hLe01, hm2Inv⟩ := hIns1
      let st1 : DecodeSt := (st0.1.insert s sObj, st0.2)
      have hp01 : lkDecodeModel.PreservesRoots st0 st1 roots :=
        ⟨fun _ _ _ hd => lkDecodeDenNz_mono hLe01 hd, fun _ _ _ hl => hl⟩
      obtain ⟨mI1, mR1, huI1, hdI1, ⟨w1, hrl1, hnd1, hrc1, hwmem1⟩, hmR1⟩ := sep_iff.mp hm2Inv
      let Rw1 := lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
        lkHeapObjsMem st1.1 w1.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []
      have hm2Flat : (MultiHeapInv rt w1.regs w1.live ⋆ lkRtMetaMem rt w1.rm ⋆
          (Rw1 ⋆ region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ F)) m2 := by
        have t := sep_iff.mpr ⟨mI1, mR1, huI1, hdI1, hwmem1, hmR1⟩
        unfold LkDecodeZoneData.mem at t; dsimp only [Rw1]; fperm t
      refine ⟨1723#64, lkKernelFreshBytes.take 13, w1.regs, w1.live, w1.rm,
        Rw1 ⋆ region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ F,
        by simp [lkNameHashAt, isTaggedScalar], hSMem, hm2Flat,
        fun mOom _ hmOom => ?_, fun nm m3 hnm => ?_⟩
      · have hmOomInv : (lkDecodeModel.inv rt st1 (bagAdd (bagSingle s) roots) ⋆
            (region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ F)) mOom := by
          have t : (w1.mem ⋆ (region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ F)) mOom := by
            unfold LkDecodeZoneData.mem; dsimp only [Rw1] at hmOom; fperm hmOom
          exact sep_mono (fun _ hw => ⟨w1, hrl1, hnd1, hrc1, hw⟩) t
        obtain ⟨st1a, hp1a, _, hm1a⟩ := lkDecodeModel.scalar_intro rt st1
          (bagAdd (bagSingle s) roots) 1#64 (.name .anonymous)
          (region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ F) mOom .nameAnon hmOomInv
        refine Or.inr ⟨st1a, bagAdd (bagSingle s) roots, region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ F,
          hm1a, fun _ st2a ex2a m2a hp2a hm2a => ?_⟩
        have hBagSw : bagAdd ex2a (bagAdd (bagSingle s) roots) =
            bagAdd (bagSingle s) (bagAdd ex2a roots) := by
          funext q; dsimp only [bagAdd]; omega
        rw [hBagSw] at hm2a
        refine Or.inr ⟨st2a, bagAdd ex2a roots, region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ F,
          hm2a, fun _ st3a ex3a m3a hp3a hm3a => ?_⟩
        refine ⟨lkDecodeModel.inv rt st3a (bagAdd ex3a (bagAdd ex2a roots)) ⋆ stNoNg ⋆ F,
          by fperm hm3a, ?_⟩
        rw [ite_eq_left rfl]; intro m4a hm4a; simp only [↓reduceIte]
        have hReg4 := lkTcStateMem_emptyCaches_to_region216_b (st := stRaw) (m := m4a)
          (R := lkDecodeModel.inv rt st3a (bagAdd (bagAdd ex3a ex2a) roots) ⋆ F)
          (by rw [bagAdd_assoc]; unfold lkTcStateMem; dsimp only [stNoNg] at hm4a; fperm hm4a)
        have hp1a' : lkDecodeModel.PreservesRoots st1 st1a roots :=
          ⟨fun q v hq hd => hp1a.1 q v (bagAdd_pos_right hq) hd, hp1a.2⟩
        have hpAll : lkDecodeModel.PreservesRoots st0 st3a roots :=
          hp01.trans (hp1a'.trans
            ((hp2a.mono fun _ hq => bagAdd_pos_right hq).trans
              (hp3a.mono fun _ hq => bagAdd_pos_right hq)))
        exact hOom st3a (bagAdd ex3a ex2a) m4a hpAll (by fperm hReg4)
      · rcases hnm with ⟨regs2, cap2, _, hnmNe, hnmAl, hnmNs, h32, hcap2, hlvNoneNm, hm3⟩
        have hcap2Fit : cap2 ≤ 2 ^ 64 := by rw [hcap2]; decide
        let hashV := lkMixHash 1723#64 (lkHashStrBytes (lkKernelFreshBytes.take 13) 11#64)
        obtain ⟨hNWf, hNCs, hNAtEq⟩ := lkNameMkStr_ctorObj_atPtr_b
          (p := nm) (pre := 1#64) (s := s) (hash := hashV) h32 hcap2Fit
        let nmObj : LkHeapObj :=
          { hdr := lkMkCtorHdr 1 2 8, cap := cap2
          , pay := .ctor [1#64, s] (scalarToBytes i64 hashV) }
        have hBagS : bagAdd (bagOfPtrList [s]) roots = bagAdd (bagSingle s) roots := by
          funext q; simp [bagOfPtrList, bagAdd, bagEmpty]
        have hIns2 := lkDecodeInv_insert_fresh (consumed := [s]) (rest := roots)
          (eo := nmObj) (extraLive := AllocMap.insert w1.live nm cap2)
          (liveMpz' := w1.rm.liveMpzLimbs)
          w1 (by rw [hBagS]; exact hrl1) hnd1 (by rw [hBagS]; exact hrc1)
          hnmNe hnmNs hnmAl rfl hNWf hNCs (fun _ _ _ _ _ h => by cases h) hlvNoneNm
          (fun q _ hns => by
            have hq1 : q ≠ 1#64 := fun h => by rw [h] at hns; cases hns
            simp [nmObj, LkObjPayload.children, countPtr]; exact hq1.symm)
          (fun c hc => by
            simp only [nmObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
              or_false] at hc
            rcases hc with rfl | rfl
            · exact Or.inr (Or.inl (by decide))
            · exact Or.inr (Or.inr ⟨sObj, lkHeapMap_insert_self _ _ _⟩))
          (Or.inl ⟨rfl, rfl⟩)
          (by dsimp only [Rw1] at hm3; rw [hNAtEq]; fperm hm3)
        obtain ⟨_, hLe12, hm3Inv⟩ := hIns2
        let st2 : DecodeSt := (st1.1.insert nm nmObj, st0.2)
        have hp02 : lkDecodeModel.PreservesRoots st0 st2 roots :=
          hp01.trans ⟨fun _ _ _ hd => lkDecodeDenNz_mono hLe12 hd, fun _ _ _ hl => hl⟩
        have hNmDen : lkDecodeModel.denName st2 nm lkKernelFreshName := by
          obtain ⟨sObj', hSt2S, hPay, hTag, _, _⟩ :=
            hLe12 s sObj trivial (lkHeapMap_insert_self _ _ _)
          have hSt2Nm : st2.1 nm = some nmObj := lkHeapMap_insert_self _ _ _
          have hStr : LkStringRealizes st2.1 LkPersistMap.empty s (lkKernelFreshBytes.take 13) :=
            ⟨hsNe, hsNs, by decide,
              Or.inl ⟨sObj', 14, 14, 13, hSt2S, by rw [hTag]; simp [sObj, lkStrHdr, lkTagString],
                by rw [hPay]; dsimp only [sObj]; congr 1, by decide⟩⟩
          have hCtor : LkTwoZoneCtor st2.1 LkPersistMap.empty nm 1 [1#64, s]
              (scalarToBytes i64 lkKernelFreshName.hash) :=
            ⟨hnmNe, hnmNs,
              Or.inl ⟨nmObj, hSt2Nm, by simp [nmObj, lkMkCtorHdr],
                by simp [nmObj, lkMkCtorHdr], rfl⟩⟩
          exact ⟨hnmNe, ⟨1#64, s, hCtor, rfl, hStr⟩⟩
        refine ⟨lkDecodeModel.inv rt st2 (bagAdd (bagSingle nm) roots) ⋆ stNoNg ⋆ F,
          by change (lkDecodeModel.inv rt st2 (bagAdd (bagSingle nm) roots) ⋆ _) m3 at hm3Inv
             fperm hm3Inv, ?_⟩
        rw [ite_eq_right hnmNe]; intro m4 hm4
        simp only [show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
        exact hOk nm st2 m4 hp02 hNmDen
          (by unfold lkTcStateMem; dsimp only [stNoNg] at hm4; fperm hm4)
  rcases hEnv with ⟨rfl, rfl⟩ | ⟨F', rfl⟩
  · refine ⟨0#64, lkDecodeModel.inv rt st0 roots ⋆ F,
      by simp only [↓reduceIte]; exact ⟨trivial, by fperm hm0⟩, fun m1 hm1 => ?_⟩
    simp only [↓reduceIte] at hm1
    exact hAfterPre m1 (by rw [lkTcEnvVerTag, ite_eq_left rfl]; fperm hm1)
  · by_cases he : envPtr = 0#64
    · subst he
      refine ⟨0#64, lkDecodeModel.inv rt st0 roots ⋆ cell64 (0#64 + 40#64) ver0 ⋆ F',
        by simp only [↓reduceIte]; exact ⟨trivial, by fperm hm0⟩, fun m1 hm1 => ?_⟩
      simp only [↓reduceIte] at hm1
      exact hAfterPre m1 (by rw [lkTcEnvVerTag, ite_eq_left rfl]; fperm hm1)
    · refine ⟨ver0, lkDecodeModel.inv rt st0 roots ⋆ F',
        by rw [ite_eq_right he]; fperm hm0, fun m1 hm1 => ?_⟩
      rw [ite_eq_right he] at hm1
      exact hAfterPre m1 (by fperm hm1)

end

/-! ## 5. Direct `#assert_std3` Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfModeVBlobHeaderSafe
#assert_std3 sfModeVBlobHeaderSafe_sound
#assert_std3 sfModeVBlobHeaderSafe_of_parts
#assert_std3 sfUnivModeVArenaDomSafe
#assert_std3 sfUnivModeVArenaDomSafe_implies_modeVArenaDom
#assert_std3 sfUnivModeVArenaDomSafe_implies_arenaDom
#assert_std3 sfUnivModeVArenaDomSafe_mv_safe
#assert_std3 sfUnivModeVArenaDomSafe_of_lens_and_safe
#assert_std3 sfModeVBlobHeaderSafe_kwEncLkmvBlob
#assert_std3 sfModeVBlobHeaderSafe_mv_kissat
#assert_std3 sfUnivModeVArenaDomSafe_bs_mv_kissat
#assert_std3 sfUnivModeVArenaDomSafe_empty_valid
#assert_std3 sfUnivModeVArenaDomSafe_defP0_valid
#assert_std3 LkDecodePreservesOn
#assert_std3 LkDecodePreservesOn.refl
#assert_std3 LkDecodePreservesOn.trans
#assert_std3 LkDecodePreservesOn.mono
#assert_std3 LkDecodePreservesOn.of_preservesRoots
#assert_std3 LkDecodePreservesOn.of_preservesRootsExcept
#assert_std3 LkDecodePreservesOn.to_preservesRootsExcept
#assert_std3 lkDecodeRawLive_region_mem_base
#assert_std3 lkDecodeRawLive_to_sfScratchOwn
#assert_std3 lkDecodeInv_erase_raw_direct
#assert_std3 lkDecodeInv_rt_destroy_frame
#assert_std3 bagOfEnvSlots
#assert_std3 LkDecodeEnvData
#assert_std3 LkDecodeEnvData.empty
#assert_std3 LkDecodeEnvData.bag
#assert_std3 LkDecodeEnvData.mem
#assert_std3 LkDecodeEnvData.empty_mem
#assert_std3 LkDecodeEnvData.upEnv_zero
#assert_std3 LkDecodeEnvData.ver_cell
#assert_std3 LkDecodeEnvData.ver_eq
#assert_std3 LkDecodeEnvData.preserve
#assert_std3 lkEnvDestroyExt_decode_any
#assert_std3 bagOfExprMapSlots
#assert_std3 lkExprMapSlotsMem
#assert_std3 LkDecodeExprMapData
#assert_std3 LkDecodeExprMapData.empty
#assert_std3 LkDecodeExprMapData.bag
#assert_std3 LkDecodeExprMapData.mem
#assert_std3 LkDecodeExprMapData.empty_mem
#assert_std3 LkDecodeExprMapData.preserve
#assert_std3 lkExprMapDestroyExt_decode_any
#assert_std3 bagOfExprPsetSlots
#assert_std3 lkExprPsetSlotsMem
#assert_std3 LkDecodeExprPsetData
#assert_std3 LkDecodeExprPsetData.empty
#assert_std3 LkDecodeExprPsetData.bag
#assert_std3 LkDecodeExprPsetData.mem
#assert_std3 LkDecodeExprPsetData.empty_mem
#assert_std3 LkDecodeExprPsetData.preserve
#assert_std3 lkExprPsetDestroyExt_decode_any
#assert_std3 LkDecodeTcStateData
#assert_std3 LkDecodeTcStateData.init
#assert_std3 LkDecodeTcStateData.bag
#assert_std3 LkDecodeTcStateData.mem
#assert_std3 LkDecodeTcStateData.init_bag
#assert_std3 LkDecodeTcStateData.init_mem
#assert_std3 LkDecodeTcStateData.header
#assert_std3 LkDecodeTcStateData.mem_base
#assert_std3 lkTcStateDestroyExt_decode_any
#assert_std3 lkKernelFreshName
#assert_std3 lkTcStateInitExt_decode_witness_rich

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpBase
