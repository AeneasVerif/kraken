/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinRoDecode
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Compiled-C0 `lk_sf_verify_env_pinned == 1` → `lkenv` Pin-Match & `.rodata` Bridge
(`SingleFile/UnivV2PinRoDecodeTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev`):

1. **Part B — Compiled `lk_sf_verify_env_pinned == 1` → Exact `LkEnvPinsMatch lkenv mvPins`:**
   - `sfEnvDataReflectsLkEnv` & `sfEnvPinsCacheSound`: sound reflection of `LkDecodeEnvData`
     slots into `lkenv : LkEnv` and monotonic pin-cache soundness across `lk_env_pins_cache_hit` /
     `lk_env_pins_cache_set`.
   - `lk_sf_verify_env_pinned_sound_pin_match`: executes REAL compiled `lkSfVerifyEnvPinnedRealSpec`
     over `lkDecodeModel.inv ⋆ envData.mem ⋆ univPinArrayMem ⋆ F`, preserving all spatial
     invariants + `sfEnvPinsCacheSound` and proving: whenever `ok ≠ 0#32`, `ok = 1#32` AND
     EVERY pin `p ∈ mvPins` matches in `lkenv` (`LkEnvPinsMatch lkenv mvPins`)!
   - `lk_sf_verify_env_pinned_enforces_lkenv_pins` &
     `sfCanonΓL1_verify_env_pinned_enforces_lkenv_pins`: direct compiled `Γ.Has` & `sfCanonΓL1`
     bridge, plus `lk_sf_verify_env_pinned_enforces_blob_pins` for `decodeLkmvBlob bs = some blob`.
2. **Part C — End-to-End `.rodata` → `lk_sf_decode_mode_v_blob` → `lk_sf_verify_env_pinned == 1`
   → `V2Nb5` Pin-Match + Null Tier-1/Tier-3 Heads Bridge & `0`-Hypothesis Witness:**
   - `lk_sf_v2_rodata_decode_verify_mv_kissat_bridge`: connects `.rodata` extraction
     (`rodataMemAt_extract_v2_bvSolveTable`)
     → compiled `lk_sf_decode_mode_v_blob` → compiled `lk_sf_verify_env_pinned` → exact 12-pin
     `LkEnvPinsMatch` (including `∃ ci, lkenv.find? lkV2BaMkName = some ci`) + null Tier-1/Tier-3
     heads (`rsl = roH = pm = cw = 0#64`) + unconditional Tier-1/Tier-3 miss!
   - `lk_sf_v2_pin_ro_decode_zero_hyp_witness`: compile-time `#eval`-verified `0`-hypothesis
     (`isForall = false` raw & `Meta.whnf`!) concrete witness executing the full `.rodata` →
     decode → verify → Tier-1/Tier-3 miss chain in `sfCanonΓL1 lkSfRtLiveMod v2WitRo`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinRoDecodeTop

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Core.Spec Env.Spec Env.ProofsEnv Env.ProofsUpstreamBase Env.Std3CleanCacheWp
open TypeChecker.EngineWpState
open Accel.Hook.Spec
open SingleFile.Decode SingleFile.Kernel SingleFile.KernelV2 SingleFile.Wp SingleFile.Wp2
open SingleFile.WpDecode SingleFile.ConcreteWitnesses SingleFile.KissatWitness
open SingleFile.NativeBinCb SingleFile.NativeBinMulti SingleFile.NativeBinWpCore
open SingleFile.FullWpCanon SingleFile.FullWpDecode
open SingleFile.UnivCanonAxiomsWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp7
open SingleFile.UnivDecodeHelpersWp8 SingleFile.UnivDecodeHelpersWp9
open SingleFile.UnivDecodeBridgeWpBase SingleFile.UnivDecodeBridgeWpSpecs
open SingleFile.UnivArenaDriverWpBase SingleFile.UnivArenaDriverWpExt
open SingleFile.UnivArenaDriverWpModeV
open SingleFile.UnivArenaTotalSafetyWpBase SingleFile.UnivArenaTotalSafetyWpLoop
open SingleFile.UnivModeVTotalSafeBase SingleFile.UnivModeVTotalSafeRo
open SingleFile.UnivModeVTotalSafeGates
open SingleFile.UnivV2DriverWpRo SingleFile.UnivV2DriverWpWitness
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5
open SingleFile.UnivV2AccelSoundModeVWp
open SingleFile.UnivV2PinRoDecode
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2PinRoDecodeTop leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1

/-! ## 0. Compact Private Spatial & Linear-Probe Helpers -/

private theorem prt_region_split {a : BitVec 64} {n₁ n₂ : Nat} (h : n₁ + n₂ ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region a (n₁ + n₂) ⋆ R) m) :
    (region a n₁ ⋆ region (a + BitVec.ofNat 64 n₁) n₂ ⋆ R) m := by
  rw [region_split h] at hm; fperm hm

private theorem prt_region_merge {a : BitVec 64} {n₁ n₂ : Nat} (h : n₁ + n₂ ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n₁ ⋆ region (a + BitVec.ofNat 64 n₁) n₂ ⋆ R) m) :
    (region a (n₁ + n₂) ⋆ R) m := by
  rw [region_split h]; fperm hm

private theorem prt_region_split_u64s {base : BitVec 64} {n : Nat} (hfit : n * 8 ≤ 2 ^ 64)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (region base (n * 8) ⋆ F) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (array64 base ws ⋆ F) m := by
  induction n generalizing base F with
  | zero => exact ⟨[], rfl, by simp only [Nat.zero_mul, region_zero, array64] at hm ⊢; exact hm⟩
  | succ k ih =>
    have hsp := prt_region_split (a := base) (n₁ := 8) (n₂ := k * 8) (by omega)
      (by rwa [show 8 + k * 8 = (k + 1) * 8 by omega])
    obtain ⟨m1, m2, hu, hd, hr1, hr2⟩ := sep_iff.mp (by fperm hsp :
      (region base 8 ⋆ (region (base + 8#64) (k * 8) ⋆ F)) m)
    obtain ⟨v0, hv0⟩ := region_to_cell_bits (b := 8) hr1
    have hcell : (cell64 base v0 ⋆ (region (base + 8#64) (k * 8) ⋆ F)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hv0, hr2⟩
    obtain ⟨ws, hlen, hmw⟩ := ih (base := base + 8#64) (by omega) (F := cell64 base v0 ⋆ F)
      (by fperm hcell)
    exact ⟨v0 :: ws, by simp [hlen], by unfold array64; fperm hmw⟩

private theorem prt_array64_to_region {a : BitVec 64} {vs : List (BitVec 64)}
    (hfit : vs.length * 8 ≤ 2 ^ 64) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 a vs ⋆ F) m) : (region a (vs.length * 8) ⋆ F) m := by
  induction vs generalizing a F with
  | nil => unfold array64 at hm; simp only [List.length_nil, Nat.zero_mul, region_zero]; exact hm
  | cons v vt ih =>
    unfold array64 at hm
    have htl := ih (a := a + 8#64) (by simp only [List.length_cons] at hfit; omega)
      (F := cell64 a v ⋆ F) (by fperm hm)
    have hhd : (region a 8 ⋆ (region (a + 8#64) (vt.length * 8) ⋆ F)) m :=
      sep_mono (P := cell64 a v)
        (fun _ hc => ⟨Int.toBytes 8 v.toInt, by rw [Int.toBytes_length], hc.symm⟩) (by fperm htl)
    have hmg := prt_region_merge (a := a) (n₁ := 8) (n₂ := vt.length * 8)
      (by simp only [List.length_cons] at hfit; omega) (by fperm hhd)
    have hlen : 8 + vt.length * 8 = (v :: vt).length * 8 := by simp only [List.length_cons]; omega
    rw [hlen] at hmg; exact hmg

private theorem prt_allocMap_erase_insert (live : AllocMap) (p : BitVec 64) (cap : Nat)
    (hnone : live p = none) : AllocMap.erase (AllocMap.insert live p cap) p = live := by
  funext q; by_cases hq : q = p
  · subst hq; simp [AllocMap.erase, hnone]
  · simp [AllocMap.erase, AllocMap.insert, hq]

private theorem prt_mheap_malloc_free_le64 {rt sz : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hm : (MultiHeapInv rt regs live ⋆ F) m)
    (hOom : ∀ regs' m', (MultiHeapInv rt regs' live ⋆ F) m' → Q (0#64, ()) m')
    (hOk : ∀ p cap regs' m', p ≠ 0#64 → live p = none → sz.toNat ≤ cap →
      cap ≤ 2 ^ 64 →
      (MultiHeapInv rt regs' (live.insert p cap) ⋆ region p sz.toNat ⋆
       region (p + BitVec.ofNat 64 sz.toNat) (cap - sz.toNat) ⋆ F) m' →
      (∀ (K : Post []) (mF : Mem 64) (F' : Mem 64 → Prop),
        (MultiHeapInv rt regs' (live.insert p cap) ⋆ region p sz.toNat ⋆
         region (p + BitVec.ofNat 64 sz.toNat) (cap - sz.toNat) ⋆ F') mF →
        (∀ regs'' m'', (MultiHeapInv rt regs'' live ⋆ F') m'' → K () m'') →
        lkCps c0MheapFreeSpec (rt, p, ()) K mF) →
      Q (p, ()) m') :
    lkCps c0MheapMallocSpec (rt, sz, ()) Q m := by
  refine ⟨regs, live, F, hm, ?_⟩
  rintro p m1 (⟨rfl, _, hm1⟩ | ⟨regs', cap, _, hp0, _, hszLe, _, _, _, hfit, hnone, hm1⟩)
  · exact hOom regs m1 hm1
  · have hcap64 : cap ≤ 2 ^ 64 := by omega
    have hsp := prt_region_split (a := p) (n₁ := sz.toNat) (n₂ := cap - sz.toNat)
      (by omega) (by rw [Nat.add_sub_of_le hszLe]; fperm hm1)
    refine hOk p cap regs' m1 hp0 hnone hszLe hcap64 (by framecalc using hsp)
      fun K mF F' hmF hK => ?_
    have hmg := prt_region_merge (a := p) (n₁ := sz.toNat) (n₂ := cap - sz.toNat) (by omega)
      (by fperm hmF)
    rw [Nat.add_sub_of_le hszLe] at hmg
    refine ⟨regs', live.insert p cap, F', ?_⟩
    rw [ite_eq_right hp0]
    refine ⟨cap, AllocMap.insert_self live p cap, by framecalc using hmg,
      fun regs'' m'' _ hm'' => ?_⟩
    rw [prt_allocMap_erase_insert live p cap hnone] at hm''
    exact hK regs'' m'' hm''

private theorem prt_pinEntriesAt_of_univPinArray {pins : BitVec 64} {pes : List PinEntryTuple}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (univPinArrayMem pins pes ⋆ F) m) :
    lkSfPinEntriesAt pins 0 (pes.map fun e => (e.1, e.2.1, e.2.2.1)) m := by
  have haux : ∀ (idx : Nat) (ps : List PinEntryTuple) (F0 : Mem 64 → Prop),
      (univPinArrayMem (pins + BitVec.ofNat 64 (idx * 32)) ps ⋆ F0) m →
      lkSfPinEntriesAt pins idx (ps.map fun e => (e.1, e.2.1, e.2.2.1)) m := by
    intro idx ps; induction ps generalizing idx with
    | nil => intro _ _; trivial
    | cons e rest ih =>
      intro F0 hmp; unfold univPinArrayMem univPinEntryMem at hmp
      refine ⟨⟨_, by framecalc using hmp⟩, ?_⟩
      have hnext : pins + BitVec.ofNat 64 (idx * 32) + 32#64 =
          pins + BitVec.ofNat 64 ((idx + 1) * 32) := by
        rw [BitVec.add_assoc]; congr 1
        rw [show (idx + 1) * 32 = idx * 32 + 32 by omega, BitVec.ofNat_add]
      rw [hnext] at hmp; exact ih (idx + 1) _ (by framecalc using hmp)
  exact haux 0 pes F (by rwa [show BitVec.ofNat 64 (0 * 32) = 0#64 from rfl, BitVec.add_zero])

private theorem prt_envData_split_cells {d : LkDecodeEnvData} {st : DecodeSt} {env : BitVec 64}
    {R_x : Mem 64 → Prop} {mX : Mem 64} (hmX : (d.mem st env ⋆ R_x) mX) :
    ∃ Rem : Mem 64 → Prop,
      (cell64 env d.es ⋆ cell64 (env + 8#64) d.cap ⋆ cell (t := i32) (env + 32#64) d.qi ⋆
       cell64 (env + 48#64) 0#64 ⋆ cell64 (env + 56#64) d.upGen ⋆ Rem) mX ∧
      ∀ (qi' : BitVec 32) (upGen' : BitVec 64) (mY : Mem 64),
        (cell64 env d.es ⋆ cell64 (env + 8#64) d.cap ⋆ cell (t := i32) (env + 32#64) qi' ⋆
         cell64 (env + 48#64) 0#64 ⋆ cell64 (env + 56#64) upGen' ⋆ Rem) mY →
        ({ d with qi := qi', upGen := upGen' }.mem st env ⋆ R_x) mY := by
  obtain ⟨mE, mR, huE, hdE, hE, hR⟩ := sep_iff.mp hmX
  unfold LkDecodeEnvData.mem at hE
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hE; rcases hE with ⟨hsl, htk, hfull⟩
    unfold lkEnvFullMem lkEnvStructMem at hfull
    have hm1 := sep_iff.mpr ⟨mE, mR, huE, hdE, hfull, hR⟩
    refine ⟨cell64 (env + 16#64) d.len ⋆ cell64 (env + 24#64) d.tombs ⋆
      cell (t := i32) (env + 36#64) d.tl ⋆ cell64 (env + 40#64) d.ver ⋆ R_x,
      by rw [hes]; framecalc using hm1, fun qi' upGen' mY hmY => ?_⟩
    have hm2 : (lkEnvFullMem env 0#64 d.cap d.len d.tombs qi' d.tl d.ver 0#64 upGen' ⋆ R_x) mY := by
      unfold lkEnvFullMem lkEnvStructMem; rw [hes] at hmY; framecalc using hmY
    exact sep_mono (fun _ h => by
      unfold LkDecodeEnvData.mem; dsimp only; rw [ite_eq_left hes]; exact ⟨hsl, htk, h⟩) hm2
  · rw [ite_eq_right hes] at hE
    cases htok : d.tokEs with
    | none => rw [htok] at hE; exact False.elim hE
    | some allocSz =>
      rw [htok] at hE; rcases hE with ⟨hsl, hrl, hfull⟩
      unfold lkEnvFullMem lkEnvStructMem at hfull
      have hm1 := sep_iff.mpr ⟨mE, mR, huE, hdE, hfull, hR⟩
      refine ⟨cell64 (env + 16#64) d.len ⋆ cell64 (env + 24#64) d.tombs ⋆
        cell (t := i32) (env + 36#64) d.tl ⋆ cell64 (env + 40#64) d.ver ⋆
        lkEnvSlots d.es d.slots ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆ R_x,
        by framecalc using hm1, fun qi' upGen' mY hmY => ?_⟩
      have hm2 : ((lkEnvFullMem env d.es d.cap d.len d.tombs qi' d.tl d.ver 0#64 upGen' ⋆
          lkEnvSlots d.es d.slots ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) ⋆
          R_x) mY := by unfold lkEnvFullMem lkEnvStructMem; framecalc using hmY
      exact sep_mono (fun _ h => by
        unfold LkDecodeEnvData.mem; dsimp only; rw [ite_eq_right hes]
        simpa [htok] using And.intro hsl (And.intro hrl h)) hm2

private theorem prt_envFindSlot_some_props {slots : List LkEnvSlot} {kns : Nat → Option LkName}
    {h mask pos : BitVec 64} {qnm : LkName} {fuel j : Nat}
    (hfs : lkEnvFindSlot slots kns h qnm mask pos fuel = some j) :
    ∃ hj : j < slots.length,
      ((slots[j]'hj).state &&& 3#64) = 1#64 ∧ kns j = some qnm := by
  induction fuel generalizing pos with
  | zero => simp [lkEnvFindSlot] at hfs
  | succ f ihf =>
    unfold lkEnvFindSlot at hfs
    cases hget : slots[pos.toNat]? with
    | none => rw [hget] at hfs; cases hfs
    | some ent =>
      rw [hget] at hfs; dsimp only at hfs
      have hltP : pos.toNat < slots.length := Classical.byContradiction fun hge => by
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
      have hent : slots[pos.toNat]'hltP = ent := by
        rw [List.getElem?_eq_getElem hltP] at hget; exact Option.some.inj hget
      by_cases hst0 : (ent.state &&& 3#64) = 0#64
      · rw [ite_eq_left hst0] at hfs; cases hfs
      · rw [ite_eq_right hst0] at hfs
        by_cases hm1 : (ent.state &&& 3#64) = 1#64 ∧ ent.hash = h ∧ kns pos.toNat = some qnm
        · rw [ite_eq_left hm1] at hfs; injection hfs with hjp; subst hjp
          exact ⟨hltP, hent ▸ hm1.1, hm1.2.2⟩
        · rw [ite_eq_right hm1] at hfs; exact ihf hfs

private theorem prt_denCinfo_induct_not_refl {st : DecodeSt} {p : BitVec 64} {ci : LkConstInfo}
    (h : lkDecodeModel.den st p (.cinfo ci)) :
    ∀ iv, ci = .inductInfo iv → iv.isReflexive = false := by
  intro iv hci; subst hci
  rcases h.2 with ⟨_, _, hiv⟩
  exact hiv.1

public section

/-! ## 1. Part B — Compiled `lk_sf_verify_env_pinned == 1` → Exact `lkenv` Pin Match -/

/-- Exact reflection predicate linking occupied `LkDecodeEnvData` hash-table slots to pure
`lkenv : LkEnv`: every occupied slot's denoted `(nm, ci)` satisfies `lkenv.find? nm = some ci`. -/
@[expose] def sfEnvDataReflectsLkEnv (st : DecodeSt) (d : LkDecodeEnvData) (lkenv : LkEnv) :
    Prop :=
  ∀ s ∈ d.slots, (s.state &&& 3#64) = 1#64 →
    ∀ (nm : LkName) (ci : LkConstInfo),
      lkDecodeModel.denName st s.name nm →
      lkDecodeModel.den st s.cinfo (.cinfo ci) →
      lkenv.find? nm = some ci

/-- Empty `LkDecodeEnvData.empty` trivially reflects any `lkenv`. -/
theorem sfEnvDataReflectsLkEnv_empty (st : DecodeSt) (lkenv : LkEnv) :
    sfEnvDataReflectsLkEnv st LkDecodeEnvData.empty lkenv := fun _ hs => nomatch hs

/-- Updating only `(qi, upGen)` (`lk_env_pins_cache_set`) preserves `sfEnvDataReflectsLkEnv`. -/
theorem sfEnvDataReflectsLkEnv_upd_cache {st : DecodeSt} {d : LkDecodeEnvData} {lkenv : LkEnv}
    (h : sfEnvDataReflectsLkEnv st d lkenv) (fl' : BitVec 32) (pk' : BitVec 64) :
    sfEnvDataReflectsLkEnv st { d with qi := fl', upGen := pk' } lkenv := h

/-- Monotonic `lkenv` extension preserves `sfEnvDataReflectsLkEnv`. -/
theorem sfEnvDataReflectsLkEnv_mono {st : DecodeSt} {d : LkDecodeEnvData} {lkenv lkenv' : LkEnv}
    (hmono : ∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci)
    (h : sfEnvDataReflectsLkEnv st d lkenv) :
    sfEnvDataReflectsLkEnv st d lkenv' := fun s hs hst nm ci hnm hci =>
  hmono nm ci (h s hs hst nm ci hnm hci)

/-- Soundness invariant of `LkEnv`'s content-hashed pin cache (`lk_env_pins_cache_{hit,set}`):
whenever `envData`'s cache bits (`0x100`, `0x200`, upper 16-bit pin count `= np`, and `upGen =
lkSfPinsDigest pins ps`) match `(pins, np, pes)`, every pin `p ∈ mvPins` is already matched in
`lkenv` (`LkEnvPinsMatch lkenv mvPins`). -/
@[expose] def sfEnvPinsCacheSound (lkenv : LkEnv) (d : LkDecodeEnvData)
    (pins np : BitVec 64) (pes : List PinEntryTuple) (mvPins : List UnivPinSpec) : Prop :=
  ((d.qi &&& 0x100#32) ≠ 0#32 ∧ (d.qi &&& 0x200#32) ≠ 0#32 ∧
    (d.qi >>> 16#32).zeroExtend 64 = np ∧
    d.upGen = lkSfPinsDigest pins (pes.map fun e => (e.1, e.2.1, e.2.2.1))) →
  LkEnvPinsMatch lkenv mvPins

/-- Fresh or invalidated `LkDecodeEnvData` (`(d.qi &&& 0x200#32) = 0#32`, including
`LkDecodeEnvData.empty`) trivially satisfies `sfEnvPinsCacheSound`. -/
theorem sfEnvPinsCacheSound_of_uncached {lkenv : LkEnv} {d : LkDecodeEnvData}
    {pins np : BitVec 64} {pes : List PinEntryTuple} {mvPins : List UnivPinSpec}
    (h0 : (d.qi &&& 0x200#32) = 0#32) :
    sfEnvPinsCacheSound lkenv d pins np pes mvPins :=
  fun h => absurd h0 h.2.1

/-- Monotonic `lkenv` extension preserves `sfEnvPinsCacheSound`. -/
theorem sfEnvPinsCacheSound_mono {lkenv lkenv' : LkEnv} {d : LkDecodeEnvData}
    {pins np : BitVec 64} {pes : List PinEntryTuple} {mvPins : List UnivPinSpec}
    (hmono : ∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci)
    (h : sfEnvPinsCacheSound lkenv d pins np pes mvPins) :
    sfEnvPinsCacheSound lkenv' d pins np pes mvPins :=
  fun hhit => lkEnvPinsMatch_mono hmono (h hhit)

/-- **Flagship Part B Compiled-C0 Soundness Theorem (`lk_sf_verify_env_pinned_sound_pin_match`):**
executes REAL compiled `lkSfVerifyEnvPinnedRealSpec (rt, env, pins, np, ())` over
`lkDecodeModel.inv ⋆ envData.mem ⋆ univPinArrayMem ⋆ F`, proving:
1. Total safety (`XPost := False`, `0` leaks, preserving `lkDecodeModel.inv`, `univPinArrayMem`,
   `sfSafeEnvInv`, `sfEnvDataReflectsLkEnv`, and `sfEnvPinsCacheSound`), AND
2. **Whenever `lk_sf_verify_env_pinned` returns `ok ≠ 0#32` (`ok = 1#32`), EVERY pin `p ∈ mvPins`
   is present in `lkenv` with matching constant declaration (`LkEnvPinsMatch lkenv mvPins`)!** -/
theorem lk_sf_verify_env_pinned_sound_pin_match
    {rt env pins np : BitVec 64} {pes : List PinEntryTuple} {mvPins : List UnivPinSpec}
    {envData : LkDecodeEnvData} {lkenv : LkEnv} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hnpLe : np.toNat ≤ 256) (hpesLen : pes.length = np.toNat)
    (hPinsDen : PinsDen lkDecodeModel st pes mvPins)
    (hNoMd : ∀ p ∈ mvPins, LkConstInfoNoMData p.expected)
    (hEnvMv : UnivModeVTotalSafeBase.sfSafeEnvInv st env envData)
    (hRefl : sfEnvDataReflectsLkEnv st envData lkenv)
    (hCache : sfEnvPinsCacheSound lkenv envData pins np pes mvPins)
    (hm : (lkDecodeModel.inv rt st roots ⋆ envData.mem st env ⋆
           univPinArrayMem pins pes ⋆ F) m)
    (hOut : ∀ (ok : BitVec 32) (envData' : LkDecodeEnvData) (m' : Mem 64),
      (envData' = envData ∨ ∃ fl' pk', envData' = { envData with qi := fl', upGen := pk' }) →
      UnivModeVTotalSafeBase.sfSafeEnvInv st env envData' →
      sfEnvDataReflectsLkEnv st envData' lkenv →
      sfEnvPinsCacheSound lkenv envData' pins np pes mvPins →
      (ok ≠ 0#32 → ok = 1#32 ∧ LkEnvPinsMatch lkenv mvPins) →
      (lkDecodeModel.inv rt st roots ⋆ envData'.mem st env ⋆
       univPinArrayMem pins pes ⋆ F) m' →
      Q (ok, ()) m') :
    lkCps lkSfVerifyEnvPinnedRealSpec (rt, env, pins, np, ()) Q m := by
  dsimp only [lkSfVerifyEnvPinnedRealSpec, lkSfVerifyEnvPinnedSpec, lkCps]
  by_cases h0 : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left h0]
    exact hOut 0#32 envData m (Or.inl rfl) hEnvMv hRefl hCache (fun h => absurd rfl h) hm
  rw [ite_eq_right h0]; have ⟨_, henv0⟩ := not_or.mp h0
  obtain ⟨R0, hmUp0⟩ := envData.upEnv_zero (m := m) (R := lkDecodeModel.inv rt st roots ⋆
    univPinArrayMem pins pes ⋆ F) (by framecalc using hm)
  refine ⟨0#64, R0, hmUp0, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  by_cases hpn : pins = 0#64 ∨ np = 0#64
  · rw [ite_eq_left hpn]
    exact hOut 0#32 envData m (Or.inl rfl) hEnvMv hRefl hCache (fun h => absurd rfl h) hm
  rw [ite_eq_right hpn]; have ⟨_, hnp0⟩ := not_or.mp hpn
  have hnpLe65 : (65535#64 : BitVec 64).ult np = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not]
    rw [show (65535#64 : BitVec 64).toNat = 65535 from rfl]; omega
  have hSlow : ∀ (pinKey : BitVec 64),
      lkSfVerifyEnvPinnedSlow lkEnvPinsCacheSetSpec c0MheapMallocSpec c0MheapFreeSpec
        lkSfEnvFindLocalSpec lkRoCheckPinEntrySpec rt env pins np pinKey m Q := by
    intro pinKey
    obtain ⟨w, mObj, hRo, _, _, _, hmSp, hRepack⟩ := lkDecodeInv_split_mObj (by fperm hm :
      (lkDecodeModel.inv rt st roots ⋆ (envData.mem st env ⋆ univPinArrayMem pins pes ⋆ F)) m)
    refine prt_mheap_malloc_free_le64 (by framecalc using hmSp)
      (fun regs' m1 hm1 => by
        dsimp only; rw [ite_eq_left rfl]
        exact hOut 0#32 envData m1 (Or.inl rfl) hEnvMv hRefl hCache (fun h => absurd rfl h)
          (by have h := hRepack regs' (envData.mem st env ⋆ univPinArrayMem pins pes ⋆ F) m1
                (by framecalc using hm1); fperm h))
      fun raw cap regs' m1 hraw0 _ h2072 _ hm1 hFree => ?_
    dsimp only; rw [ite_eq_right hraw0]
    have hsp24 := prt_region_split (a := raw) (n₁ := 24) (n₂ := 2048) (by decide)
      (by fperm hm1 : (region raw (24 + 2048) ⋆ _) m1)
    obtain ⟨wsHdr, hwsHL, hm1a⟩ := prt_region_split_u64s (m := m1) (base := raw) (n := 3)
      (by decide) (by framecalc using hsp24)
    rcases wsHdr with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try (simp at hwsHL)
    simp only [array64, sep_emp, BitVec.add_assoc] at hm1a
    refine ⟨w0, w1, w2, _, by unfold lkSfWorklistMem; framecalc using hm1a, fun m2 hm2 => ?_⟩
    obtain ⟨wsP, hwsPL, hm2p⟩ := prt_region_split_u64s (m := m2) (base := raw + 24#64) (n := 256)
      (by decide) (by framecalc using hm2)
    have hm2w : (worklistMem raw (raw + 24#64) 128#64 65536#64 wsP ⋆
        MultiHeapInv rt regs' (w.live.insert raw cap) ⋆ lkRtMetaMem rt w.rm ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        Eq mObj ⋆ region (raw + 2072#64) (cap - 2072) ⋆
        envData.mem st env ⋆ univPinArrayMem pins pes ⋆ F) m2 := by
      unfold lkSfWorklistMem at hm2p; unfold worklistMem; framecalc using hm2p
    let psTriples := pes.map fun e => (e.1, e.2.1, e.2.2.1)
    refine ⟨psTriples, by simp [psTriples, hpesLen], by omega, ?_⟩
    have hAfterLoop : ∀ (ok : BitVec 32) (ws' : List (BitVec 64)) (m3 : Mem 64),
        ws'.length = 256 →
        (ok ≠ 0#32 → ok = 1#32 ∧ LkEnvPinsMatch lkenv mvPins) →
        (worklistMem raw (raw + 24#64) 128#64 65536#64 ws' ⋆
         MultiHeapInv rt regs' (w.live.insert raw cap) ⋆ lkRtMetaMem rt w.rm ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         Eq mObj ⋆ region (raw + 2072#64) (cap - 2072) ⋆
         envData.mem st env ⋆ univPinArrayMem pins pes ⋆ F) m3 →
        lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m4 =>
          if ok ≠ 0#32 ∧ pinKey ≠ 0#64 then
            lkCps lkEnvPinsCacheSetSpec (env, pinKey, np, ()) (fun () m5 => Q (ok, ()) m5) m4
          else Q (ok, ()) m4) m3 := by
      intro ok ws' m3 hwsL' hOkMatch hm3
      unfold worklistMem at hm3
      have hreg24 : (region raw 24 ⋆ _) m3 := prt_array64_to_region (by simp)
        (show (array64 raw [raw + 24#64, 128#64, 65536#64] ⋆ _) m3 by
          simp only [array64, sep_emp, BitVec.add_assoc]; framecalc using hm3)
      have hreg2048 := prt_array64_to_region (m := m3) (a := raw + 24#64) (vs := ws') (by omega)
        (by framecalc using hreg24)
      rw [hwsL'] at hreg2048
      have hreg2072 := prt_region_merge (a := raw) (n₁ := 24) (n₂ := 2048) (by decide)
        (by fperm hreg2048)
      refine hFree _ m3 (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mObj ⋆ envData.mem st env ⋆
          univPinArrayMem pins pes ⋆ F) (by framecalc using hreg2072) fun regs'' m4 hm4 => ?_
      have hm4' : (lkDecodeModel.inv rt st roots ⋆ envData.mem st env ⋆
          univPinArrayMem pins pes ⋆ F) m4 := by
        have h := hRepack regs'' (envData.mem st env ⋆ univPinArrayMem pins pes ⋆ F) m4
          (by framecalc using hm4); fperm h
      by_cases hset : ok ≠ 0#32 ∧ pinKey ≠ 0#64
      · rw [ite_eq_left hset]; dsimp only [lkEnvPinsCacheSetSpec, lkCps]; rw [ite_eq_right henv0]
        obtain ⟨Rem, hmES, hReE⟩ := prt_envData_split_cells (by framecalc using hm4' :
          (envData.mem st env ⋆ _) m4)
        refine ⟨0#64, _, by framecalc using hmES, ?_⟩
        rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
        rw [ite_eq_right (by intro h; rcases h with h | h | h; exact hset.2 h; exact hnp0 h
                             exact absurd h (by rw [hnpLe65]; decide))]
        refine ⟨envData.qi, envData.upGen, _, by framecalc using hmES, ?_⟩
        by_cases hcv0 : (envData.qi &&& 0x100#32) = 0#32
        · rw [ite_eq_left hcv0]
          exact hOut ok envData m4 (Or.inl rfl) hEnvMv hRefl hCache hOkMatch hm4'
        · rw [ite_eq_right hcv0]; intro m5 hm5
          let fl' := ((envData.qi &&& 0xFFFF#32) ||| 0x200#32) ||| (np.setWidth 32 <<< 16#32)
          have hAllM : LkEnvPinsMatch lkenv mvPins := (hOkMatch hset.1).2
          exact hOut ok { envData with qi := fl', upGen := pinKey } m5
            (Or.inr ⟨fl', pinKey, rfl⟩) hEnvMv (sfEnvDataReflectsLkEnv_upd_cache hRefl fl' pinKey)
            (fun _ => hAllM) hOkMatch
            (by have h := hReE fl' pinKey m5 (by framecalc using hm5); framecalc using h)
      · rw [ite_eq_right hset]
        exact hOut ok envData m4 (Or.inl rfl) hEnvMv hRefl hCache hOkMatch hm4'
    have hfuel : ∀ (n idx : Nat), pes.length - idx ≤ n →
        ∀ wsCur mCur, idx ≤ pes.length → wsCur.length = 256 →
        (∀ k (hk : k < idx), ∃ (hkm : k < mvPins.length) (got : LkConstInfo),
          lkenv.find? (mvPins[k]'hkm).name = some got ∧
          LkPinConstMatch got (mvPins[k]'hkm).expected (mvPins[k]'hkm).pinKind ∧
          (∀ iv, got = .inductInfo iv → iv.isReflexive = false)) →
        (worklistMem raw (raw + 24#64) 128#64 65536#64 wsCur ⋆
         MultiHeapInv rt regs' (w.live.insert raw cap) ⋆ lkRtMetaMem rt w.rm ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         Eq mObj ⋆ region (raw + 2072#64) (cap - 2072) ⋆
         envData.mem st env ⋆ univPinArrayMem pins pes ⋆ F) mCur →
        lkSfPinLoopSpec lkSfEnvFindLocalSpec lkRoCheckPinEntrySpec env pins raw idx
          (psTriples.drop idx) mCur (fun (ok, ()) m3 =>
            lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m4 =>
              if ok ≠ 0#32 ∧ pinKey ≠ 0#64 then
                lkCps lkEnvPinsCacheSetSpec (env, pinKey, np, ()) (fun () m5 => Q (ok, ()) m5) m4
              else Q (ok, ()) m4) m3) := by
      intro n; induction n with
      | zero =>
        intro idx hidx wsCur mCur hle hwsL hDone hmC
        have hEqIdx : idx = mvPins.length := by have := hPinsDen.1; omega
        rw [List.drop_eq_nil_of_le (by simp [psTriples]; omega)]
        refine hAfterLoop 1#32 wsCur mCur hwsL (fun _ => ⟨rfl, fun p hp => ?_⟩) hmC
        rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
        obtain ⟨_, got, hfind, hmatch, hrefl⟩ := hDone k (by omega)
        exact ⟨got, hfind, hmatch, hrefl⟩
      | succ k ih =>
        intro idx hidx wsCur mCur hle hwsL hDone hmC
        by_cases hlt : idx < pes.length
        · have hltT : idx < psTriples.length := by simpa [psTriples] using hlt
          rw [List.drop_eq_getElem_cons hltT]
          have hpeAt := prt_pinEntriesAt_of_univPinArray (m := mCur) (pins := pins) (pes := pes)
            (by framecalc using hmC)
          have hgetP : ∀ (base i : Nat) (ps : List (BitVec 64 × BitVec 64 × BitVec 32)),
              lkSfPinEntriesAt pins base ps mCur → (hi : i < ps.length) →
              ∃ Rp, (cell64 (pins + BitVec.ofNat 64 ((base + i) * 32)) (ps[i]'hi).1 ⋆
                cell64 (pins + BitVec.ofNat 64 ((base + i) * 32) + 8#64) (ps[i]'hi).2.1 ⋆
                cell (t := i32) (pins + BitVec.ofNat 64 ((base + i) * 32) + 16#64)
                  (ps[i]'hi).2.2 ⋆ Rp) mCur := by
            intro base i ps; induction ps generalizing base i with
            | nil => intro _ hi; simp at hi
            | cons hd tl ihp =>
              intro hpa hi; cases i with
              | zero => simpa using hpa.1
              | succ j =>
                have := ihp (base + 1) j hpa.2 (by simpa using hi)
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
          obtain ⟨Rp, hmPin⟩ := hgetP 0 idx psTriples hpeAt hltT
          simp only [Nat.zero_add] at hmPin
          have hElemEq : psTriples[idx]'hltT =
              ((pes[idx]'hlt).1, (pes[idx]'hlt).2.1, (pes[idx]'hlt).2.2.1) := by simp [psTriples]
          rw [hElemEq] at hmPin ⊢
          dsimp only [lkSfPinLoopSpec]
          refine ⟨⟨_, by framecalc using hmPin⟩, ?_⟩
          have hpesEq : pes.length = mvPins.length := hPinsDen.1
          have hltM : idx < mvPins.length := by omega
          obtain ⟨hnmNe, _, _, _, hnmDen, hciExpDen, hpkEq⟩ := hPinsDen.2 idx hlt hltM
          dsimp only [lkSfEnvFindLocalSpec, lkCps]
          rw [ite_eq_right (fun h => h.elim henv0 hnmNe)]
          obtain ⟨Rem, hmES, _⟩ := prt_envData_split_cells (by framecalc using hmC :
            (envData.mem st env ⋆ _) mCur)
          refine ⟨envData.es, envData.cap, _, by framecalc using hmES, ?_⟩
          by_cases hloc : envData.cap ≠ 0#64 ∧ envData.es ≠ 0#64
          · rw [ite_eq_left hloc]
            obtain ⟨_, hpow, hcapLt, hslLen, ⟨_, htok, _⟩, hSlotsOk⟩ := hEnvMv.2.2 hloc.2
            have hmObjC : (Eq mObj ⋆ (worklistMem raw (raw + 24#64) 128#64 65536#64 wsCur ⋆
                MultiHeapInv rt regs' (w.live.insert raw cap) ⋆ lkRtMetaMem rt w.rm ⋆
                lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
                region (raw + 2072#64) (cap - 2072) ⋆ envData.mem st env ⋆
                univPinArrayMem pins pes ⋆ F)) mCur := by framecalc using hmC
            have hmSl : ∃ Rs, (lkEnvSlots envData.es envData.slots ⋆ Rs) mCur := by
              obtain ⟨mE, mR, huE, hdE, hE, hR⟩ := sep_iff.mp (by fperm hmC :
                (envData.mem st env ⋆ _) mCur)
              unfold LkDecodeEnvData.mem at hE; rw [ite_eq_right hloc.2, htok] at hE
              have h1 := sep_iff.mpr ⟨mE, mR, huE, hdE, hE.2.2, hR⟩
              exact ⟨_, by framecalc using h1⟩
            obtain ⟨Rs, hmSl⟩ := hmSl
            let kns : Nat → Option LkName := fun j =>
              if hj : j < envData.slots.length then
                if hst : ((envData.slots[j]'hj).state &&& 3#64) = 1#64 then
                  some (hSlotsOk (envData.slots[j]'hj) (List.getElem_mem hj) hst).1.choose
                else none
              else none
            have hMeta : LkEnvSlotsMeta mCur envData.slots kns := fun j hj hst => by
              have hsp := (hSlotsOk (envData.slots[j]'hj) (List.getElem_mem hj) hst).1.choose_spec
              exact ⟨_, by simp [kns, hj, hst], hsp.1,
                lkDecodeLiveName_to_upNameAt hRo hmObjC hsp.2⟩
            refine ⟨envData.slots, kns, (mvPins[idx]'hltM).name, Rs, hpow, hcapLt, hslLen,
              hmSl, lkDecodeLiveName_to_upNameAt hRo hmObjC hnmDen.2, hMeta, ?_⟩
            cases hfs : lkEnvFindSlot envData.slots kns (mvPins[idx]'hltM).name.hash
                (mvPins[idx]'hltM).name (envData.cap - 1#64)
                ((mvPins[idx]'hltM).name.hash &&& (envData.cap - 1#64)) envData.cap.toNat with
            | none =>
              dsimp only; rw [ite_eq_left rfl]
              exact hAfterLoop 0#32 wsCur mCur hwsL (fun h => absurd rfl h) hmC
            | some j =>
              dsimp only
              obtain ⟨hjLt, hjSt, hjNm⟩ := prt_envFindSlot_some_props hfs
              have hgetEq : envData.slots[j]! = envData.slots[j]'hjLt := by
                rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjLt]; rfl
              rw [hgetEq]
              have hSlotNmEq : (hSlotsOk (envData.slots[j]'hjLt) (List.getElem_mem hjLt)
                  hjSt).1.choose = (mvPins[idx]'hltM).name := by
                simp only [kns, hjLt, hjSt, ↓reduceDIte, Option.some.injEq] at hjNm; exact hjNm
              have hSlotNmDen : lkDecodeModel.denName st (envData.slots[j]'hjLt).name
                  (mvPins[idx]'hltM).name :=
                hSlotNmEq ▸ (hSlotsOk (envData.slots[j]'hjLt) (List.getElem_mem hjLt)
                  hjSt).1.choose_spec
              obtain ⟨gotCiVal, hGotDen, _⟩ :=
                (hSlotsOk (envData.slots[j]'hjLt) (List.getElem_mem hjLt) hjSt).2
              have hFindGot : lkenv.find? (mvPins[idx]'hltM).name = some gotCiVal :=
                hRefl (envData.slots[j]'hjLt) (List.getElem_mem hjLt) hjSt _ _ hSlotNmDen hGotDen
              rw [ite_eq_right hGotDen.1]
              refine ⟨⟨_, by framecalc using hmPin⟩, ?_⟩
              refine ⟨mObj, lkConstInfoToRo gotCiVal,
                lkConstInfoToRo (mvPins[idx]'hltM).expected,
                raw + 24#64, 128#64, 65536#64, wsCur, _,
                lkDecodeObjsRo_roConstInfo hRo hGotDen.2,
                lkDecodeObjsRo_roConstInfo hRo hciExpDen.2,
                hraw0, by rw [hwsL]; decide, by decide, by framecalc using hmC,
                fun pok ws' m2 hwsL' hPokTrue hPok01 hm2 => ?_⟩
              dsimp only
              by_cases hpok : pok = 0#32
              · rw [ite_eq_left hpok]
                exact hAfterLoop 0#32 ws' m2 (by omega) (fun h => absurd rfl h)
                  (by framecalc using hm2)
              · rw [ite_eq_right hpok]
                have hpok1 : pok = 1#32 := hPok01.resolve_left hpok
                have hRoTrue := hPokTrue hpok1
                have hPkBv : (pes[idx]'hlt).2.2.1 = BitVec.ofNat 32 (mvPins[idx]'hltM).pinKind := by
                  apply BitVec.eq_of_toNat_eq
                  rw [hpkEq, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by rw [← hpkEq]; exact (pes[idx]'hlt).2.2.1.isLt)]
                rw [hPkBv] at hRoTrue
                have hMatchIdx : LkPinConstMatch gotCiVal (mvPins[idx]'hltM).expected
                    (mvPins[idx]'hltM).pinKind :=
                  roCheckPinEntryPure_lkConstInfo_sound
                    (by rw [← hpkEq]; exact (pes[idx]'hlt).2.2.1.isLt)
                    (hNoMd _ (List.getElem_mem hltM)) hRoTrue
                refine ih (idx + 1) (by omega) ws' m2 (by omega) (by omega) (fun k0 hk0 => ?_)
                  (by framecalc using hm2)
                by_cases hkEq : k0 = idx
                · subst hkEq
                  exact ⟨hltM, gotCiVal, hFindGot, hMatchIdx,
                    prt_denCinfo_induct_not_refl hGotDen⟩
                · exact hDone k0 (by omega)
          · rw [ite_eq_right hloc]; rw [ite_eq_left rfl]
            exact hAfterLoop 0#32 wsCur mCur hwsL (fun h => absurd rfl h) hmC
        · have hEqIdx : idx = mvPins.length := by have := hPinsDen.1; omega
          rw [List.drop_eq_nil_of_le (by simp [psTriples]; omega)]
          refine hAfterLoop 1#32 wsCur mCur hwsL (fun _ => ⟨rfl, fun p hp => ?_⟩) hmC
          rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
          obtain ⟨_, got, hfind, hmatch, hrefl⟩ := hDone k (by omega)
          exact ⟨got, hfind, hmatch, hrefl⟩
    exact hfuel pes.length 0 (by omega) wsP m2 (Nat.zero_le _) hwsPL (fun _ hk => nomatch hk) hm2w
  obtain ⟨Rem, hmES, _⟩ :=
    prt_envData_split_cells (by framecalc using hm : (envData.mem st env ⋆ _) m)
  dsimp only [lkEnvCleanValidSpec]; rw [ite_eq_right henv0]
  refine ⟨0#64, _, by framecalc using hmES, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  refine ⟨envData.qi, _, by framecalc using hmES, ?_⟩
  by_cases hcv : (if (envData.qi &&& 0x100#32) ≠ 0#32 then 1#32 else 0#32) ≠ 0#32 ∧
      np.ule 65535#64 = true
  · rw [ite_eq_left hcv]
    refine ⟨pes.map fun e => (e.1, e.2.1, e.2.2.1), by simp [hpesLen],
      prt_pinEntriesAt_of_univPinArray (by framecalc using hm), ?_⟩
    dsimp only [lkEnvPinsCacheHitSpec]; rw [ite_eq_right henv0]
    refine ⟨0#64, _, by framecalc using hmES, ?_⟩
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    have hpkNe : lkSfPinsDigest pins (pes.map fun e => (e.1, e.2.1, e.2.2.1)) ≠ 0#64 := by
      intro hz; unfold lkSfPinsDigest at hz
      have hb := congrArg (fun x : BitVec 64 => x.getLsbD 0) hz; simp at hb
    rw [ite_eq_right (by intro h; rcases h with h | h | h; exact hpkNe h; exact hnp0 h
                         exact absurd h (by rw [hnpLe65]; decide))]
    refine ⟨envData.qi, _, by framecalc using hmES, ?_⟩
    by_cases hfl : (envData.qi &&& 0x100#32) = 0#32 ∨ (envData.qi &&& 0x200#32) = 0#32
    · rw [ite_eq_left hfl]; rw [ite_eq_right (by decide)]; exact hSlow _
    rw [ite_eq_right hfl]
    have ⟨h100, h200⟩ := not_or.mp hfl
    by_cases hcnt : (envData.qi >>> 16#32).zeroExtend 64 ≠ np
    · rw [ite_eq_left hcnt]; rw [ite_eq_right (by decide)]; exact hSlow _
    rw [ite_eq_right hcnt]
    have hcntEq : (envData.qi >>> 16#32).zeroExtend 64 = np := Classical.not_not.mp hcnt
    refine ⟨envData.upGen, _, by framecalc using hmES, ?_⟩
    by_cases hhit : envData.upGen = lkSfPinsDigest pins (pes.map fun e => (e.1, e.2.1, e.2.2.1))
    · rw [ite_eq_left hhit]; rw [ite_eq_left (by decide)]
      exact hOut 1#32 envData m (Or.inl rfl) hEnvMv hRefl hCache
        (fun _ => ⟨rfl, hCache ⟨h100, h200, hcntEq, hhit⟩⟩) hm
    · rw [ite_eq_right hhit]; rw [ite_eq_right (by decide)]; exact hSlow _
  · rw [ite_eq_right hcv]; exact hSlow 0#64

/-- Direct compiled `Γ` corollary of `lk_sf_verify_env_pinned_sound_pin_match` for any `Γ`
exposing `lkSfVerifyEnvPinnedRealSpec`. -/
theorem lk_sf_verify_env_pinned_enforces_lkenv_pins {Γ : Env}
    (hHas : Γ.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    {rt env pins np : BitVec 64} {pes : List PinEntryTuple} {mvPins : List UnivPinSpec}
    {envData : LkDecodeEnvData} {lkenv : LkEnv} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hnpLe : np.toNat ≤ 256) (hpesLen : pes.length = np.toNat)
    (hPinsDen : PinsDen lkDecodeModel st pes mvPins)
    (hNoMd : ∀ p ∈ mvPins, LkConstInfoNoMData p.expected)
    (hEnvMv : UnivModeVTotalSafeBase.sfSafeEnvInv st env envData)
    (hRefl : sfEnvDataReflectsLkEnv st envData lkenv)
    (hCache : sfEnvPinsCacheSound lkenv envData pins np pes mvPins)
    (hm : (lkDecodeModel.inv rt st roots ⋆ envData.mem st env ⋆
           univPinArrayMem pins pes ⋆ F) m)
    (hOut : ∀ (ok : BitVec 32) (envData' : LkDecodeEnvData) (m' : Mem 64),
      (envData' = envData ∨ ∃ fl' pk', envData' = { envData with qi := fl', upGen := pk' }) →
      UnivModeVTotalSafeBase.sfSafeEnvInv st env envData' →
      sfEnvDataReflectsLkEnv st envData' lkenv →
      sfEnvPinsCacheSound lkenv envData' pins np pes mvPins →
      (ok ≠ 0#32 → ok = 1#32 ∧ LkEnvPinsMatch lkenv mvPins) →
      (lkDecodeModel.inv rt st roots ⋆ envData'.mem st env ⋆
       univPinArrayMem pins pes ⋆ F) m' →
      Q (ok, ()) m') :
    Γ "lk_sf_verify_env_pinned" [i64, i64, i64, i64] [i32] (rt, env, pins, np, ()) m Q X :=
  hHas _ _ _ _ (lkSfVerifyEnvPinnedRealSpec_mono _ _ _ _ (fun _ _ _ _ => False) X
    (lk_sf_verify_env_pinned_sound_pin_match hnpLe hpesLen hPinsDen hNoMd hEnvMv hRefl hCache hm
      hOut)
    fun _ _ hq => hq)

/-- Direct `sfCanonΓL1 lkSfRtLiveMod ro` specialization of
`lk_sf_verify_env_pinned_enforces_lkenv_pins` (`0` mock specs!). -/
theorem sfCanonΓL1_verify_env_pinned_enforces_lkenv_pins (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt env pins np : BitVec 64} {pes : List PinEntryTuple} {mvPins : List UnivPinSpec}
    {envData : LkDecodeEnvData} {lkenv : LkEnv} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hnpLe : np.toNat ≤ 256) (hpesLen : pes.length = np.toNat)
    (hPinsDen : PinsDen lkDecodeModel st pes mvPins)
    (hNoMd : ∀ p ∈ mvPins, LkConstInfoNoMData p.expected)
    (hEnvMv : UnivModeVTotalSafeBase.sfSafeEnvInv st env envData)
    (hRefl : sfEnvDataReflectsLkEnv st envData lkenv)
    (hCache : sfEnvPinsCacheSound lkenv envData pins np pes mvPins)
    (hm : (lkDecodeModel.inv rt st roots ⋆ envData.mem st env ⋆
           univPinArrayMem pins pes ⋆ F) m)
    (hOut : ∀ (ok : BitVec 32) (envData' : LkDecodeEnvData) (m' : Mem 64),
      (envData' = envData ∨ ∃ fl' pk', envData' = { envData with qi := fl', upGen := pk' }) →
      UnivModeVTotalSafeBase.sfSafeEnvInv st env envData' →
      sfEnvDataReflectsLkEnv st envData' lkenv →
      sfEnvPinsCacheSound lkenv envData' pins np pes mvPins →
      (ok ≠ 0#32 → ok = 1#32 ∧ LkEnvPinsMatch lkenv mvPins) →
      (lkDecodeModel.inv rt st roots ⋆ envData'.mem st env ⋆
       univPinArrayMem pins pes ⋆ F) m' →
      Q (ok, ()) m') :
    sfCanonΓL1 lkSfRtLiveMod ro "lk_sf_verify_env_pinned" [i64, i64, i64, i64] [i32]
      (rt, env, pins, np, ()) m Q X :=
  lk_sf_verify_env_pinned_enforces_lkenv_pins (sfCanonΓL1_has_verify_env_pinned ro hnd)
    hnpLe hpesLen hPinsDen hNoMd hEnvMv hRefl hCache hm hOut

/-- Blob-level corollary: whenever `pes` denotes `blob.pins` (`LkConstInfoNoMData` on each pin),
compiled `lk_sf_verify_env_pinned == 1` enforces `LkEnvBlobPinsMatch lkenv blob` (every pin of
`blob` present and matching in `lkenv`)! -/
theorem lk_sf_verify_env_pinned_enforces_blob_pins {Γ : Env}
    (hHas : Γ.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    {rt env pins np : BitVec 64} {pes : List PinEntryTuple} {blob : LkSfModeVBlob}
    {envData : LkDecodeEnvData} {lkenv : LkEnv} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hnpLe : np.toNat ≤ 256) (hpesLen : pes.length = np.toNat)
    (hPinsDen : PinsDen lkDecodeModel st pes
      (blob.pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hNoMd : ∀ p ∈ blob.pins, LkConstInfoNoMData p.expected)
    (hEnvMv : UnivModeVTotalSafeBase.sfSafeEnvInv st env envData)
    (hRefl : sfEnvDataReflectsLkEnv st envData lkenv)
    (hCache : sfEnvPinsCacheSound lkenv envData pins np pes
      (blob.pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hm : (lkDecodeModel.inv rt st roots ⋆ envData.mem st env ⋆
           univPinArrayMem pins pes ⋆ F) m)
    (hOut : ∀ (ok : BitVec 32) (envData' : LkDecodeEnvData) (m' : Mem 64),
      (envData' = envData ∨ ∃ fl' pk', envData' = { envData with qi := fl', upGen := pk' }) →
      UnivModeVTotalSafeBase.sfSafeEnvInv st env envData' →
      sfEnvDataReflectsLkEnv st envData' lkenv →
      sfEnvPinsCacheSound lkenv envData' pins np pes
        (blob.pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩) →
      (ok ≠ 0#32 → ok = 1#32 ∧ LkEnvBlobPinsMatch lkenv blob) →
      (lkDecodeModel.inv rt st roots ⋆ envData'.mem st env ⋆
       univPinArrayMem pins pes ⋆ F) m' →
      Q (ok, ()) m') :
    Γ "lk_sf_verify_env_pinned" [i64, i64, i64, i64] [i32] (rt, env, pins, np, ()) m Q X :=
  lk_sf_verify_env_pinned_enforces_lkenv_pins hHas hnpLe hpesLen hPinsDen
    (fun p hp => by rcases List.mem_map.mp hp with ⟨bp, hbp, rfl⟩; exact hNoMd bp hbp)
    hEnvMv hRefl hCache hm
    (fun ok envData' m' hupd hSafe' hRefl' hCache' hOk hm' =>
      hOut ok envData' m' hupd hSafe' hRefl' hCache'
        (fun hne => let ⟨h1, hmM⟩ := hOk hne; ⟨h1, lkEnvPinsMatch_iff_blob.mp hmM⟩) hm')

/-! ## 2. Part C — End-to-End `.rodata` → Decode → Verify → `V2Nb5` Bridge -/

/-- Exact list of the `12` pinned constant names in baked-in `.rodata` `mv_kissat`. -/
@[expose] def mvKissat12PinNames : List LkName :=
  [ lkStrName1 "Nat", lkStrName2 "Nat" "zero", lkStrName2 "Nat" "succ"
  , lkStrName1 "String", lkStrName2 "String" "mk", lkStrName1 "UInt64"
  , lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk", lkStrName1 "NativeBinWp"
  , lkStrName2 "NativeBinWp" "mk_bv_unsat", lkStrName1 "evalNativeBinRc"
  , lkStrName1 "bvSolveRc" ]

/-- **End-to-End Compiled-C0 `.rodata` → `lk_sf_decode_mode_v_blob` →
`lk_sf_verify_env_pinned == 1` → 12-Pin `lkenv` Match + Null Tier-1/Tier-3 Heads Bridge:**
from any conforming `.rodata` containing baked-in `mv_kissat` (`mkLkSfV2BuiltinMvRodataDefs
mv_kissat`), runs compiled `lk_sf_decode_mode_v_blob`, then chains directly into compiled
`lk_sf_verify_env_pinned` on any `envData` reflecting `lkenv`, yielding:
- Null Tier-1/Tier-3 heads (`rsl = 0#64`, `roH = 0#64`, `pm = 0#64`, `cw = 0#64`),
- Exact `ev = "evalNativeBinRc"`, `cs = .const "NativeBinWp" []`, `np = 12#64`,
- Whenever `lk_sf_verify_env_pinned` returns `ok ≠ 0#32`: `ok = 1#32`, full 12-pin
  `LkEnvPinsMatch lkenv mvM.pins`, `∃ ci, lkenv.find? lkV2BaMkName = some ci`, AND every name
  in `mvKissat12PinNames` present in `lkenv`! -/
theorem lk_sf_v2_rodata_decode_verify_mv_kissat_bridge
    {Γ : Env} {ro : RoState} {ds : List RodataDef} {R0 Rmut : Mem 64 → Prop}
    {rt pMv outMv : BitVec 64} {st : DecodeSt} {roots : Bag} {mvPad : BitVec 32}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hDecHas : Γ.Has "lk_sf_decode_mode_v_blob" (univDecodeModeVBlobSpec lkDecodeModel))
    (hPinHas : Γ.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hrt : rt ≠ 0#64) (hpMv : pMv ≠ 0#64) (hout : outMv ≠ 0#64) (hdisj : m.inter ro.mem = ∅)
    (hsub : ∀ d ∈ mkLkSfV2BuiltinMvRodataDefs mv_kissat, d ∈ ds)
    (hro : (rodataMemAt ro.addr ro.codeAddr ds ⋆ R0) ro.mem)
    (haMv : ro.addr "lk_sf_v2_builtin_mv_bytes" = some pMv)
    (hm : (lkDecodeModel.inv rt st roots ⋆
      sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m)
    (hErr : ∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      rc ≠ 0#32 → lkDecodeModel.PreservesRoots st st' roots →
      (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆
        sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m' →
      Q (rc, ()) m')
    (hAfterDecode : ∀ (st' : DecodeSt) (extra : Bag) (ev cs pins : BitVec 64)
      (pes : List PinEntryTuple) (tokP : lkDecodeModel.RawTok) (mvM : UnivModeVBlob)
      (m' : Mem 64),
      let roots' := bagAdd extra (bagAdd (sfModeVRootsBag 0#64 ev 0#64 0#64 0#64 cs pes) roots)
      lkDecodeModel.PreservesRoots st st' roots →
      univDecodeModeVBlobPure mv_kissat = some mvM →
      pins ≠ 0#64 ∧ pes.length = 12 ∧
      lkDecodeModel.rawLive st' pins (12 * 32) tokP ∧
      ev ≠ 0#64 ∧ lkDecodeModel.den st' ev (.name (lkStrName1 "evalNativeBinRc")) ∧
      cs ≠ 0#64 ∧ lkDecodeModel.den st' cs (.expr (.const (lkStrName1 "NativeBinWp") [])) ∧
      ModeVBlobDen lkDecodeModel st' 0#64 ev 0#64 0#64 0#64 cs pes mvM ∧
      SfModeVRootsIn 0#64 ev 0#64 0#64 0#64 cs pes roots' ∧
      (∀ (env : BitVec 64) (envData : LkDecodeEnvData) (lkenv : LkEnv)
        (Fenv : Mem 64 → Prop) (mE : Mem 64) (Qpin : Post [i32]) (Xpin : XPost),
        UnivModeVTotalSafeBase.sfSafeEnvInv st' env envData →
        sfEnvDataReflectsLkEnv st' envData lkenv →
        sfEnvPinsCacheSound lkenv envData pins 12#64 pes mvM.pins →
        (lkDecodeModel.inv rt st' roots' ⋆ envData.mem st' env ⋆
          univPinArrayMem pins pes ⋆ Fenv) mE →
        (∀ (ok : BitVec 32) (envData' : LkDecodeEnvData) (mP : Mem 64),
          (envData' = envData ∨ ∃ fl' pk', envData' = { envData with qi := fl', upGen := pk' }) →
          UnivModeVTotalSafeBase.sfSafeEnvInv st' env envData' →
          sfEnvDataReflectsLkEnv st' envData' lkenv →
          sfEnvPinsCacheSound lkenv envData' pins 12#64 pes mvM.pins →
          (ok ≠ 0#32 → ok = 1#32 ∧ LkEnvPinsMatch lkenv mvM.pins ∧
            (∃ ci : LkConstInfo, lkenv.find? lkV2BaMkName = some ci) ∧
            (∀ nm ∈ mvKissat12PinNames, ∃ ci : LkConstInfo, lkenv.find? nm = some ci)) →
          (lkDecodeModel.inv rt st' roots' ⋆ envData'.mem st' env ⋆
            univPinArrayMem pins pes ⋆ Fenv) mP →
          Qpin (ok, ()) mP) →
        Γ "lk_sf_verify_env_pinned" [i64, i64, i64, i64] [i32] (rt, env, pins, 12#64, ())
          mE Qpin Xpin) →
      (lkDecodeModel.inv rt st' roots' ⋆
        sfModeVSpecMem outMv 0#64 ev 0#64 0#64 0#64 cs pins 12#64 1#32 mvPad ⋆
        univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack pins (12 * 32) tokP ⋆ Rmut) m' →
      Q (0#32, ()) m') :
    Γ "lk_sf_decode_mode_v_blob" [i64, i64, i64] [i32] (rt, pMv, outMv, ())
      (m.union ro.mem) (fun rets m' => (Q rets ⋆ Eq ro.mem) m') X := by
  have hneMv : mv_kissat.isEmpty = false :=
    (fun (n : Nat) (rest : List UInt8) => (rfl : (sfPu64 n ++ rest).isEmpty = false)) _ _
  obtain ⟨pMv', _, Rmv, _, haMv', _, hmMv, _, _⟩ := rodataMemAt_extract_builtinMv hneMv hsub hro
  have hpEq : pMv' = pMv := Option.some.inj (haMv'.symm.trans haMv)
  subst hpEq
  have h8 : 8 ≤ mv_kissat.length := by rw [mv_kissat_length_eq]; decide
  have hfit : mv_kissat.length < 2 ^ 64 := by rw [mv_kissat_length_eq]; decide
  have htl := (sfModeVBlobHeaderSafe_sound sfModeVBlobHeaderSafe_mv_kissat).2
  obtain ⟨mvK, hdecK, hrslK, hroK, hpmK, hcwK, hevK, hcsK, hplenK, hNoMdK, hBaK⟩ :=
    mv_kissat_pins_noMData_and_tier13_null
  obtain ⟨mvK2, hdecK2, _, _, _, _, _, _, _, hNamesK2, _, _, _⟩ := univDecodeModeVBlobPure_mv_kissat
  have hmvK2Eq : mvK2 = mvK := Option.some.inj (hdecK2.symm.trans hdecK)
  subst mvK2
  apply hDecHas
  refine univDecodeModeVBlobSpec_mono lkDecodeModel _ _ _ _ (fun _ _ _ _ => False) X ?_
    (fun _ _ hq => hq)
  refine univDecodeModeVBlobRoSpec_to_framed ro lkDecodeModel _ m Q (fun _ _ _ _ => False) hdisj
    (Or.inr ⟨hrt, hpMv, hout, hdisj, mv_kissat, st, roots, mvPad, Rmut, Rmv,
      h8, hfit, htl, hmMv, hm, hErr, ?_⟩)
  intro st' extra rsl ev roH pm cw cs pins np pes tokP mvM m' hpr hdec hmeta hm'
  have hmvEq : mvM = mvK := Option.some.inj (hdec.symm.trans hdecK)
  subst mvM
  rcases hmeta with ⟨_, _, hpinsNe, hpesLen, hrawL, hDen⟩
  have hrsl0 : rsl = 0#64 := by have h := hDen.1; rw [hrslK] at h; exact h
  have hro0 : roH = 0#64 := by have h := hDen.2.2.1; rw [hroK] at h; exact h
  have hpm0 : pm = 0#64 := by have h := hDen.2.2.2.1; rw [hpmK] at h; exact h
  have hcw0 : cw = 0#64 := by have h := hDen.2.2.2.2.1; rw [hcwK] at h; exact h
  have ⟨hevNe, hevDen⟩ :
      ev ≠ 0#64 ∧ lkDecodeModel.den st' ev (.name (lkStrName1 "evalNativeBinRc")) := by
    have h := hDen.2.1; rw [hevK] at h; exact h
  have ⟨hcsNe, hcsDen⟩ :
      cs ≠ 0#64 ∧ lkDecodeModel.den st' cs (.expr (.const (lkStrName1 "NativeBinWp") [])) := by
    have h := hDen.2.2.2.2.2.1; rw [hcsK] at h; exact h
  subst hrsl0; subst hro0; subst hpm0; subst hcw0
  have hPins := hDen.2.2.2.2.2.2
  have hpes12 : pes.length = 12 := hPins.1.trans hplenK
  have hnp12 : np = 12#64 := BitVec.eq_of_toNat_eq (by simpa using hpesLen.symm.trans hpes12)
  subst hnp12
  have hRootsEq :
      bagAdd extra (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt ev)
        (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64)
          (bagAdd (bagOfOpt cs) (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1))) roots))))))) =
      bagAdd extra (bagAdd (sfModeVRootsBag 0#64 ev 0#64 0#64 0#64 cs pes) roots) := by
    funext q; simp only [sfModeVRootsBag, bagAdd, bagOfOpt, ite_true]; omega
  have hRootsIn : SfModeVRootsIn 0#64 ev 0#64 0#64 0#64 cs pes
      (bagAdd extra (bagAdd (sfModeVRootsBag 0#64 ev 0#64 0#64 0#64 cs pes) roots)) := by
    intro q _; simp only [bagAdd]; omega
  rw [hRootsEq] at hm'
  refine hAfterDecode st' extra ev cs pins pes tokP mvK m' hpr hdecK
    ⟨hpinsNe, hpes12, hrawL, hevNe, hevDen, hcsNe, hcsDen, hDen, hRootsIn, ?_⟩ hm'
  intro env envData lkenv Fenv mE Qpin Xpin hSafeE hReflE hCacheE hmE hOutE
  refine lk_sf_verify_env_pinned_enforces_lkenv_pins hPinHas (by decide) hpes12 hPins
    (fun p hp => (hNoMdK p hp).1) hSafeE hReflE hCacheE hmE
    fun ok envData' mP hupd hSafe' hRefl' hCache' hOk hmP =>
      hOutE ok envData' mP hupd hSafe' hRefl' hCache' (fun hne => ?_) hmP
  obtain ⟨hok1, hPinM⟩ := hOk hne
  refine ⟨hok1, hPinM, lkEnvPinsMatch_find_of_mem hPinM hBaK, fun nm hnm => ?_⟩
  have hInMap : nm ∈ mvK.pins.map UnivPinSpec.name := by rw [hNamesK2]; exact hnm
  rcases List.mem_map.mp hInMap with ⟨p, hp, rfl⟩
  rcases hPinM p hp with ⟨got, hfind, _, _⟩
  exact ⟨got, hfind⟩

/-! ## 3. Concrete `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) Witness -/

private theorem prt_zero_cell64 (p : BitVec 64) :
    cell64 p 0#64 ((List.replicate 8 (0 : UInt8)).At p) := by
  change (Int.toBytes 8 (0#64 : BitVec 64).toInt).At p = (List.replicate 8 (0 : UInt8)).At p
  rw [show Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 (0 : UInt8) by decide]

private theorem prt_zero_cell32 (p : BitVec 64) :
    cell (t := i32) p 0#32 ((List.replicate 4 (0 : UInt8)).At p) := by
  change (Int.toBytes 4 (0#32 : BitVec 32).toInt).At p = (List.replicate 4 (0 : UInt8)).At p
  rw [show Int.toBytes 4 (0#32 : BitVec 32).toInt = List.replicate 4 (0 : UInt8) by decide]

private theorem prt_replicate_add {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem prt_zero_split {a b : Nat} {p : BitVec 64} {P Q : Mem 64 → Prop}
    (hfit : a + b ≤ 2 ^ 64)
    (hP : P ((List.replicate a (0 : UInt8)).At p))
    (hQ : Q ((List.replicate b (0 : UInt8)).At (p + BitVec.ofNat 64 a))) :
    (P ⋆ Q) ((List.replicate (a + b) (0 : UInt8)).At p) := by
  have heq : Eq ((List.replicate (a + b) (0 : UInt8)).At p) =
      (Eq ((List.replicate a (0 : UInt8)).At p) ⋆
       Eq ((List.replicate b (0 : UInt8)).At (p + BitVec.ofNat 64 a))) := by
    rw [prt_replicate_add]
    simpa [List.length_replicate] using
      eq_append_At p (List.replicate a 0) (List.replicate b 0) (by simp [hfit])
  have h1 : (Eq ((List.replicate a (0 : UInt8)).At p) ⋆
      Eq ((List.replicate b (0 : UInt8)).At (p + BitVec.ofNat 64 a)))
      ((List.replicate (a + b) (0 : UInt8)).At p) := heq ▸ rfl
  exact sep_mono (fun _ h => h ▸ hP) (sep_mono_r (fun _ h => h ▸ hQ) h1)

private theorem prt_zero_array64 : ∀ (n : Nat) (p : BitVec 64), n * 8 ≤ 2 ^ 64 →
    array64 p (List.replicate n 0#64) ((List.replicate (n * 8) (0 : UInt8)).At p)
  | 0, p, _ => by
      rw [Nat.zero_mul, List.replicate_zero, List.replicate_zero, array64_nil]
      exact (eq_nil_At p).symm ▸ rfl
  | n + 1, p, hfit => by
      rw [List.replicate_succ, array64_cons, show (n + 1) * 8 = 8 + n * 8 by omega]
      exact prt_zero_split (by omega) (prt_zero_cell64 p)
        (prt_zero_array64 n (p + 8#64) (by omega))

private theorem prt_zero_mheapInv (p : BitVec 64) :
    MultiHeapInv p [] AllocMap.empty ((List.replicate 1552 (0 : UInt8)).At p) := by
  let st0 : MultiHeapState :=
    { active := 0, heaps := List.replicate 64 0#64, bases := List.replicate 64 0#64
    , ends := List.replicate 64 0#64, regs := [] }
  refine ⟨st0, ?_, rfl, rfl, ?_⟩
  · refine ⟨by decide, by simp [st0, mheapMaxRegions], by simp [st0, mheapMaxRegions],
      by simp [st0, mheapMaxRegions], fun _ => rfl, fun h => absurd h (Nat.lt_irrefl 0),
      fun _ _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  · have h512 : ∀ q, array64 q (List.replicate 64 0#64)
        ((List.replicate 512 (0 : UInt8)).At q) :=
      fun q => prt_zero_array64 64 q (by decide)
    have h4 : (array64 (p + 528#64) (List.replicate 64 0#64) ⋆
        array64 (p + 1040#64) (List.replicate 64 0#64))
        ((List.replicate (512 + 512) (0 : UInt8)).At (p + 528#64)) := by
      have h512b : array64 (p + 1040#64) (List.replicate 64 0#64)
          ((List.replicate 512 (0 : UInt8)).At (p + 528#64 + BitVec.ofNat 64 512)) := by
        rw [show p + 528#64 + BitVec.ofNat 64 512 = p + 1040#64 by
          rw [BitVec.add_assoc]; rfl]
        exact h512 (p + 1040#64)
      exact prt_zero_split (a := 512) (b := 512) (p := p + 528#64) (by decide)
        (h512 (p + 528#64)) h512b
    have h3 : (array64 (p + 16#64) (List.replicate 64 0#64) ⋆
        array64 (p + 528#64) (List.replicate 64 0#64) ⋆
        array64 (p + 1040#64) (List.replicate 64 0#64))
        ((List.replicate (512 + (512 + 512)) (0 : UInt8)).At (p + 16#64)) := by
      have h4b : (array64 (p + 528#64) (List.replicate 64 0#64) ⋆
          array64 (p + 1040#64) (List.replicate 64 0#64))
          ((List.replicate (512 + 512) (0 : UInt8)).At (p + 16#64 + BitVec.ofNat 64 512)) := by
        rw [show p + 16#64 + BitVec.ofNat 64 512 = p + 528#64 by rw [BitVec.add_assoc]; rfl]
        exact h4
      have t := prt_zero_split (a := 512) (b := 512 + 512) (p := p + 16#64) (by decide)
        (h512 (p + 16#64)) h4b
      fperm t
    have h2 : (cell64 (p + 8#64) 0#64 ⋆ array64 (p + 16#64) (List.replicate 64 0#64) ⋆
        array64 (p + 528#64) (List.replicate 64 0#64) ⋆
        array64 (p + 1040#64) (List.replicate 64 0#64))
        ((List.replicate (8 + (512 + (512 + 512))) (0 : UInt8)).At (p + 8#64)) := by
      have h3b : (array64 (p + 16#64) (List.replicate 64 0#64) ⋆
          array64 (p + 528#64) (List.replicate 64 0#64) ⋆
          array64 (p + 1040#64) (List.replicate 64 0#64))
          ((List.replicate (512 + (512 + 512)) (0 : UInt8)).At
            (p + 8#64 + BitVec.ofNat 64 8)) := by
        rw [show p + 8#64 + BitVec.ofNat 64 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
        exact h3
      have t := prt_zero_split (a := 8) (b := 512 + (512 + 512)) (p := p + 8#64) (by decide)
        (prt_zero_cell64 (p + 8#64)) h3b
      fperm t
    have h1 := prt_zero_split (a := 8) (b := 8 + (512 + (512 + 512))) (p := p) (by decide)
      (prt_zero_cell64 p) h2
    unfold mheapMem; dsimp only [st0, regionsMem]; rw [sep_emp]; fperm h1

private theorem prt_zero_rtMeta (p : BitVec 64) :
    lkRtMetaMem p
      { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0
      , liveMpzLimbs := 0, oomDrops := 0 }
      ((List.replicate 48 (0 : UInt8)).At (p + 1552#64)) := by
  have h : array64 (p + 1552#64) [0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
      ((List.replicate 48 (0 : UInt8)).At (p + 1552#64)) :=
    prt_zero_array64 6 (p + 1552#64) (by decide)
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h
  unfold lkRtMetaMem; fperm h

private theorem prt_zero_decodeInv (rt : BitVec 64) :
    lkDecodeModel.inv rt (LkHeapMap.empty, AllocMap.empty) bagEmpty
      ((List.replicate 1600 (0 : UInt8)).At rt) := by
  have hm := prt_zero_split (a := 1552) (b := 48) (p := rt) (by decide)
    (prt_zero_mheapInv rt) (prt_zero_rtMeta rt)
  let rm0 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0
    , liveMpzLimbs := 0, oomDrops := 0 }
  let w : LkDecodeZoneData rt LkHeapMap.empty LkHeapMap.empty [] AllocMap.empty 0 AllocMap.empty :=
    { regs := [], live := AllocMap.empty, rm := rm0, addrs := [], dsRest := [], dsCapBytes := 0
    , nd := List.nodup_nil, qnd := List.nodup_nil
    , disjHQ := fun _ => Or.inl rfl
    , domH := fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by cases h)⟩
    , domQ := fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by cases h)⟩
    , delLen := rfl, delLe := Nat.le_refl 0, liveObjs := rfl
    , cap0 := fun _ => ⟨rfl, rfl, rfl⟩, capPos := fun h => absurd h (Nat.lt_irrefl 0)
    , rawInLive := fun _ _ h => (by cases h)
    , popInLive := fun _ _ h => (by cases h)
    , rawDisj := fun _ _ h => (by cases h)
    , rawDisjPop := fun _ _ h => (by cases h)
    , objWf := fun _ _ h => h.elim (fun h1 => by cases h1) (fun h2 => by cases h2)
    , mpzWf := fun _ _ _ _ _ _ _ h => h.elim (fun h1 => by cases h1) (fun h2 => by cases h2)
    , liveDom := fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by
        rcases h with h | h | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩
        · cases h
        · cases h
        · exact absurd h (Nat.lt_irrefl 0)
        · cases h
        · cases h
        · exact h.elim (fun h1 => by cases h1) (fun h2 => by cases h2))⟩ }
  refine ⟨w, (fun _ h => by simp [bagEmpty] at h), (fun _ _ h => by cases h),
    (fun _ _ h => by cases h), ?_⟩
  dsimp only [LkDecodeZoneData.mem, w, rm0, lkDelStackMem, lkHeapObjsMem]
  simp only [↓reduceIte, sep_emp]; exact hm

private theorem prt_zero_modeVSpec (p : BitVec 64) :
    FullWpDecode.sfModeVSpecMem p 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32
      ((List.replicate 72 (0 : UInt8)).At p) := by
  have h8 : array64 p [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
      ((List.replicate 64 (0 : UInt8)).At p) :=
    prt_zero_array64 8 p (by decide)
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h8
  have hTail : (cell (t := i32) (p + 64#64) 0#32 ⋆ cell (t := i32) (p + 68#64) 0#32)
      ((List.replicate (4 + 4) (0 : UInt8)).At (p + 64#64)) := by
    have hc2 : cell (t := i32) (p + 68#64) 0#32
        ((List.replicate 4 (0 : UInt8)).At (p + 64#64 + BitVec.ofNat 64 4)) := by
      rw [show p + 64#64 + BitVec.ofNat 64 4 = p + 68#64 by rw [BitVec.add_assoc]; rfl]
      exact prt_zero_cell32 (p + 68#64)
    exact prt_zero_split (a := 4) (b := 4) (p := p + 64#64) (by decide)
      (prt_zero_cell32 (p + 64#64)) hc2
  have hAll := prt_zero_split (a := 64) (b := 8) (p := p) (by decide) h8 hTail
  unfold FullWpDecode.sfModeVSpecMem; fperm hAll

private theorem prt_zero_envMem (env : BitVec 64) (st : DecodeSt) :
    ({ LkDecodeEnvData.empty with qi := 0#32 }.mem st env)
      ((List.replicate 64 (0 : UInt8)).At env) := by
  unfold LkDecodeEnvData.mem LkDecodeEnvData.empty
  simp only [↓reduceIte]
  refine ⟨trivial, trivial, ?_⟩
  have h0 : array64 env [0#64, 0#64, 0#64, 0#64] ((List.replicate 32 (0 : UInt8)).At env) :=
    prt_zero_array64 4 env (by decide)
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h0
  have hmid : (cell (t := i32) (env + 32#64) 0#32 ⋆ cell (t := i32) (env + 36#64) 0#32)
      ((List.replicate (4 + 4) (0 : UInt8)).At (env + 32#64)) := by
    have hc2 : cell (t := i32) (env + 36#64) 0#32
        ((List.replicate 4 (0 : UInt8)).At (env + 32#64 + BitVec.ofNat 64 4)) := by
      rw [show env + 32#64 + BitVec.ofNat 64 4 = env + 36#64 by rw [BitVec.add_assoc]; rfl]
      exact prt_zero_cell32 (env + 36#64)
    exact prt_zero_split (a := 4) (b := 4) (p := env + 32#64) (by decide)
      (prt_zero_cell32 (env + 32#64)) hc2
  have htail : array64 (env + 40#64) [0#64, 0#64, 0#64]
      ((List.replicate 24 (0 : UInt8)).At (env + 40#64)) :=
    prt_zero_array64 3 (env + 40#64) (by decide)
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at htail
  have h32b : ((cell (t := i32) (env + 32#64) 0#32 ⋆ cell (t := i32) (env + 36#64) 0#32) ⋆
      (cell64 (env + 40#64) 0#64 ⋆ cell64 (env + 48#64) 0#64 ⋆ cell64 (env + 56#64) 0#64))
      ((List.replicate (8 + 24) (0 : UInt8)).At (env + 32#64)) := by
    have ht' : (cell64 (env + 40#64) 0#64 ⋆ cell64 (env + 48#64) 0#64 ⋆
        cell64 (env + 56#64) 0#64)
        ((List.replicate 24 (0 : UInt8)).At (env + 32#64 + BitVec.ofNat 64 8)) := by
      rw [show env + 32#64 + BitVec.ofNat 64 8 = env + 40#64 by rw [BitVec.add_assoc]; rfl]
      fperm htail
    exact prt_zero_split (a := 8) (b := 24) (p := env + 32#64) (by decide) hmid ht'
  have h64 := prt_zero_split (a := 32) (b := 32) (p := env) (by decide) h0 h32b
  unfold lkEnvFullMem lkEnvStructMem; fperm h64

private theorem prt_mem_At_range {base a : BitVec 64} {bs : List UInt8}
    (hnw : base.toNat + bs.length < 2 ^ 64) (hm : a ∈ bs.At base) :
    base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + bs.length := by
  obtain ⟨i, hi, heq⟩ := (mem_At_iff _ _ _).mp hm
  have hTo : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [heq, hTo]; omega

private theorem prt_inter_empty {m1 m2 : Mem 64} (h : ∀ a, a ∈ m1 → a ∉ m2) :
    m1.inter m2 = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  rw [Std.ExtHashMap.getElem?_empty]
  refine Std.ExtHashMap.getElem?_eq_none fun hm => ?_
  have ⟨h1, h2⟩ := Std.ExtHashMap.mem_inter_iff.mp hm
  exact h k h1 h2

private theorem prt_v2WitRo_disj_hi {m : Mem 64} (h : ∀ a ∈ m, 0x300000 ≤ a.toNat) :
    m.inter v2WitRo.mem = ∅ := by
  refine prt_inter_empty fun a ha hr => ?_
  have hlo : 0x300000 ≤ a.toNat := h a ha
  dsimp only [v2WitRo] at hr
  simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hr
  rcases hr with h | h | h | h | h
  · have r := prt_mem_At_range (by decide) h
    have hl : v2WitTrigBs.length = 49 := by decide
    simp only [v2WitTrigPtr, hl, BitVec.toNat_ofNat] at r; omega
  · have r := prt_mem_At_range (by decide) h
    have hl : v2WitTblBs.length = 40 := by decide
    simp only [v2WitTblPtr, hl, BitVec.toNat_ofNat] at r; omega
  · have r := prt_mem_At_range (by decide) h
    have hl : v2WitCntBs.length = 8 := by decide
    simp only [v2WitCntPtr, hl, BitVec.toNat_ofNat] at r; omega
  · have r := prt_mem_At_range (by rw [mv_kissat_length_eq]; decide) h
    rw [mv_kissat_length_eq] at r
    simp only [v2WitMvPtr, BitVec.toNat_ofNat] at r; omega
  · have r := prt_mem_At_range (by decide) h
    have hl : v2WitMvLenBs.length = 8 := by decide
    simp only [v2WitMvLenPtr, hl, BitVec.toNat_ofNat] at r; omega

/-- Concrete mutable witness heap combining `rt` (`1600` B), `outMv` (`72` B), and an empty
`LkEnv` struct (`64` B) at `0x400000`..`0x4006C8`. -/
@[expose] def prtWitMemDecEnv : Mem 64 :=
  (List.replicate 1736 (0 : UInt8)).At v2WitRt

/-- Concrete empty-env address `v2WitRt + 1672#64` inside `prtWitMemDecEnv`. -/
@[expose] def prtWitEnvPtr : BitVec 64 := v2WitRt + 1672#64

/-- Concrete Tier-1/Tier-3 null-head miss witness heap (`wctx`, `env`, `nctx`, `mctx` all zeroed
with valid non-null `wctx->env = prtWitEnvPtr` and null `roH = pm = cw = 0#64`). -/
@[expose] def prtWitMemMiss : Mem 64 :=
  ((Int.toBytes 8 prtWitEnvPtr.toInt).At 0x500000#64).union
    (((List.replicate 64 (0 : UInt8)).At prtWitEnvPtr).union
      (((List.replicate 104 (0 : UInt8)).At 0x500100#64).union
        ((List.replicate 104 (0 : UInt8)).At 0x500200#64)))

/-- **Zero-Hypothesis (`isForall = false` Raw & `Meta.whnf`!) Compiled-C0 `.rodata` → Decode →
Verify → Tier-1/Tier-3 Miss Witness:**
exercises on concrete `v2WitRo`, `prtWitMemDecEnv`, and `prtWitMemMiss` in
`sfCanonΓL1 lkSfRtLiveMod v2WitRo`:
1. Conforming `.rodata` (`RoConformsAt v2WitMod v2WitRo`) containing baked-in `mv_kissat` (`2018` B)
   + `SfNativeBinTableMem` (`[bvSolveVerifiedBin]`),
2. Compiled `lk_sf_decode_mode_v_blob` reading `mv_kissat` from `v2WitRo.mem`, decoding null
   Tier-1/Tier-3 heads (`rsl = roH = pm = cw = 0#64`), `evalNativeBinRc`, `NativeBinWp`, and all
   12 pins, chained directly into compiled `lk_sf_verify_env_pinned` on `prtWitEnvPtr` enforcing
   `ok ≠ 0#32 → ok = 1#32 ∧ LkEnvPinsMatch {} mvM.pins ∧ (∃ ci, ({} : LkEnv).find? lkV2BaMkName =
   some ci) ∧ ∀ nm ∈ mvKissat12PinNames, ∃ ci, ({} : LkEnv).find? nm = some ci`,
3. Unconditional Tier-1 (`lk_sf_v2_native_bin_cb`) and Tier-3 (`lk_sf_v2_mode_v_cb`) miss
   (`return 0#64`) on `prtWitMemMiss`! -/
theorem lk_sf_v2_pin_ro_decode_zero_hyp_witness :
    RoConformsAt v2WitMod v2WitRo ∧
    sfCanonΓL1 lkSfRtLiveMod v2WitRo "lk_sf_decode_mode_v_blob" [i64, i64, i64] [i32]
      (v2WitRt, v2WitMvPtr, v2WitOutMv, ()) (prtWitMemDecEnv.union v2WitRo.mem)
      (fun (rc, ()) m' =>
        ((fun _ => rc ≠ 0#32 ∨
          ∃ (st' : DecodeSt) (ev cs pins : BitVec 64) (pes : List PinEntryTuple)
            (mvM : UnivModeVBlob) (mDec : Mem 64),
            univDecodeModeVBlobPure mv_kissat = some mvM ∧
            pins ≠ 0#64 ∧ pes.length = 12 ∧
            lkDecodeModel.den st' ev (.name (lkStrName1 "evalNativeBinRc")) ∧
            lkDecodeModel.den st' cs (.expr (.const (lkStrName1 "NativeBinWp") [])) ∧
            sfCanonΓL1 lkSfRtLiveMod v2WitRo "lk_sf_verify_env_pinned" [i64, i64, i64, i64] [i32]
              (v2WitRt, prtWitEnvPtr, pins, 12#64, ()) mDec
              (fun (ok, ()) _ =>
                ok ≠ 0#32 → ok = 1#32 ∧ LkEnvPinsMatch {} mvM.pins ∧
                  (∃ ci : LkConstInfo, ({} : LkEnv).find? lkV2BaMkName = some ci) ∧
                  (∀ nm ∈ mvKissat12PinNames, ∃ ci : LkConstInfo, ({} : LkEnv).find? nm = some ci))
              (fun _ _ _ _ => False)) ⋆ Eq v2WitRo.mem) m')
      (fun _ _ _ _ => False) ∧
    Func.wpRoInd v2WitRo v2WitEmptyEnv v2WitPsi lk_sf_v2_native_bin_cb.body
      (v2WitRt, 0x500000#64, 1#64, 0x500100#64, ()) prtWitMemMiss
      (fun (r, ()) m' => r = 0#64 ∧ m' = prtWitMemMiss) (fun _ _ _ _ => False) ∧
    Func.wpRoInd v2WitRo v2WitEmptyEnv v2WitPsi lk_sf_v2_mode_v_cb.body
      (v2WitRt, 0x500000#64, 1#64, 0x500200#64, ()) prtWitMemMiss
      (fun (r, ()) m' => r = 0#64 ∧ m' = prtWitMemMiss) (fun _ _ _ _ => False) := by
  have hconf := v2WitRo_conforms
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  obtain ⟨_, Rro0, hro0⟩ := hconf
  have hMvSub : ∀ d ∈ mkLkSfV2BuiltinMvRodataDefs mv_kissat, d ∈ v2WitMod.rodata := fun d hd => by
    dsimp only [v2WitMod, lkSfV2FullModWithRodata, mkLkSfV2NativeBinRodataDefs]
    exact List.mem_append_right _ hd
  have hDisj : prtWitMemDecEnv.inter v2WitRo.mem = ∅ := prt_v2WitRo_disj_hi fun a hm => by
    have r := prt_mem_At_range (by rw [List.length_replicate]; decide) hm
    simp only [v2WitRt, BitVec.toNat_ofNat] at r; omega
  have hmDec : (lkDecodeModel.inv v2WitRt (LkHeapMap.empty, AllocMap.empty) bagEmpty ⋆
      sfModeVSpecMem v2WitOutMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
      Eq ((List.replicate 64 (0 : UInt8)).At prtWitEnvPtr)) prtWitMemDecEnv := by
    have h1 : (1736 : Nat) = 1600 + (72 + 64) := rfl
    dsimp only [prtWitMemDecEnv]; rw [h1]
    have h72_64 : (sfModeVSpecMem v2WitOutMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
        Eq ((List.replicate 64 (0 : UInt8)).At prtWitEnvPtr))
        ((List.replicate (72 + 64) (0 : UInt8)).At (v2WitRt + BitVec.ofNat 64 1600)) := by
      rw [show v2WitRt + BitVec.ofNat 64 1600 = v2WitOutMv by decide]
      refine prt_zero_split (a := 72) (b := 64) (p := v2WitOutMv) (by decide)
        (prt_zero_modeVSpec v2WitOutMv) ?_
      rw [show v2WitOutMv + BitVec.ofNat 64 72 = prtWitEnvPtr by decide]
    have hSp := prt_zero_split (a := 1600) (b := 72 + 64) (p := v2WitRt) (by decide)
      (prt_zero_decodeInv v2WitRt) h72_64
    fperm hSp
  let envEmpty0 : LkDecodeEnvData := { LkDecodeEnvData.empty with qi := 0#32 }
  have hBridge := lk_sf_v2_rodata_decode_verify_mv_kissat_bridge
    (Γ := sfCanonΓL1 lkSfRtLiveMod v2WitRo) (ro := v2WitRo) (ds := v2WitMod.rodata) (R0 := Rro0)
    (Rmut := Eq ((List.replicate 64 (0 : UInt8)).At prtWitEnvPtr)) (pMv := v2WitMvPtr)
    (Q := fun (rc, ()) _ => rc ≠ 0#32 ∨
      ∃ (st' : DecodeSt) (ev cs pins : BitVec 64) (pes : List PinEntryTuple)
        (mvM : UnivModeVBlob) (mDec : Mem 64),
        univDecodeModeVBlobPure mv_kissat = some mvM ∧
        pins ≠ 0#64 ∧ pes.length = 12 ∧
        lkDecodeModel.den st' ev (.name (lkStrName1 "evalNativeBinRc")) ∧
        lkDecodeModel.den st' cs (.expr (.const (lkStrName1 "NativeBinWp") [])) ∧
        sfCanonΓL1 lkSfRtLiveMod v2WitRo "lk_sf_verify_env_pinned" [i64, i64, i64, i64] [i32]
          (v2WitRt, prtWitEnvPtr, pins, 12#64, ()) mDec
          (fun (ok, ()) _ =>
            ok ≠ 0#32 → ok = 1#32 ∧ LkEnvPinsMatch {} mvM.pins ∧
              (∃ ci : LkConstInfo, ({} : LkEnv).find? lkV2BaMkName = some ci) ∧
              (∀ nm ∈ mvKissat12PinNames, ∃ ci : LkConstInfo, ({} : LkEnv).find? nm = some ci))
          (fun _ _ _ _ => False))
    (X := fun _ _ _ _ => False)
    (sfCanonΓL1_has_decode_mode_v_blob_live v2WitRo hnd)
    (sfCanonΓL1_has_verify_env_pinned v2WitRo hnd)
    (by decide) (by decide) (by decide) hDisj hMvSub hro0
    (by simp [v2WitRo, v2WitMvPtr]) hmDec
    (hErr := fun _ _ _ _ hne _ _ => Or.inl hne)
    (hAfterDecode := fun st' extra ev cs pins pes tokP mvM m' _ hPure hPr hm' => by
      rcases hPr with ⟨hpinsNe, hpes12, _, _, hevDen, _, hcsDen, _, _, hVer⟩
      have hmEnv : (lkDecodeModel.inv v2WitRt st'
          (bagAdd extra (bagAdd (sfModeVRootsBag 0#64 ev 0#64 0#64 0#64 cs pes) bagEmpty)) ⋆
          envEmpty0.mem st' prtWitEnvPtr ⋆ univPinArrayMem pins pes ⋆
          (sfModeVSpecMem v2WitOutMv 0#64 ev 0#64 0#64 0#64 cs pins 12#64 1#32 0#32 ⋆
            lkDecodeModel.rawSlack pins (12 * 32) tokP)) m' := by
        have hEqM := sep_mono (P := Eq ((List.replicate 64 (0 : UInt8)).At prtWitEnvPtr))
          (fun _ he => he ▸ prt_zero_envMem prtWitEnvPtr st') (by fperm hm')
        fperm hEqM
      have hPinCall := hVer prtWitEnvPtr envEmpty0 {} _ m'
        (fun (ok, ()) _ =>
          ok ≠ 0#32 → ok = 1#32 ∧ LkEnvPinsMatch {} mvM.pins ∧
            (∃ ci : LkConstInfo, ({} : LkEnv).find? lkV2BaMkName = some ci) ∧
            (∀ nm ∈ mvKissat12PinNames, ∃ ci : LkConstInfo, ({} : LkEnv).find? nm = some ci))
        (fun _ _ _ _ => False)
        ⟨by decide, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
        (fun _ hs => nomatch hs)
        (sfEnvPinsCacheSound_of_uncached (by decide))
        hmEnv (fun _ _ _ _ _ _ _ hOk _ => hOk)
      exact Or.inr ⟨st', ev, cs, pins, pes, mvM, m', hPure, hpinsNe, hpes12, hevDen, hcsDen,
        hPinCall⟩)
  -- Concrete Tier-1 & Tier-3 unconditional miss on `prtWitMemMiss`:
  have hAtDisj : ∀ (p1 p2 : BitVec 64) (b1 b2 : List UInt8),
      p1.toNat + b1.length < 2 ^ 64 → p2.toNat + b2.length < 2 ^ 64 →
      (p1.toNat + b1.length ≤ p2.toNat ∨ p2.toNat + b2.length ≤ p1.toNat) →
      (b1.At p1).inter (b2.At p2) = ∅ := fun p1 p2 b1 b2 h1 h2 hs =>
    prt_inter_empty fun _ ha hb => by
      have r1 := prt_mem_At_range h1 ha; have r2 := prt_mem_At_range h2 hb; omega
  have hEnvNat : prtWitEnvPtr.toNat = v2WitRt.toNat + 1672 := by decide
  have hRtNat : v2WitRt.toNat = 0x1000000 := by decide
  have hMissSplit : (cell64 0x500000#64 prtWitEnvPtr ⋆
      envEmpty0.mem (LkHeapMap.empty, AllocMap.empty) prtWitEnvPtr ⋆
      lkSfNativeBinCtxMem 0x500100#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#64 ⋆
      lkSfModeVCtxMem 0x500200#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#64) prtWitMemMiss := by
    have h104 : ∀ (p : BitVec 64),
        (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
         cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) 0#64 ⋆ cell64 (p + 40#64) 0#64 ⋆
         cell64 (p + 48#64) 0#64 ⋆ cell64 (p + 56#64) 0#64 ⋆ cell64 (p + 64#64) 0#64 ⋆
         cell64 (p + 72#64) 0#64 ⋆ cell64 (p + 80#64) 0#64 ⋆ cell64 (p + 88#64) 0#64 ⋆
         cell64 (p + 96#64) 0#64) ((List.replicate 104 (0 : UInt8)).At p) := by
      intro p
      have h : array64 p [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
          0#64, 0#64] ((List.replicate 104 (0 : UInt8)).At p) :=
        prt_zero_array64 13 p (by decide)
      simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at h
      fperm h
    have h34 : (lkSfNativeBinCtxMem 0x500100#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#64 0#64 0#64 ⋆
        lkSfModeVCtxMem 0x500200#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#64) (((List.replicate 104 (0 : UInt8)).At 0x500100#64).union
          ((List.replicate 104 (0 : UInt8)).At 0x500200#64)) :=
      sep_iff.mpr ⟨_, _, rfl,
        hAtDisj 0x500100#64 0x500200#64 _ _ (by rw [List.length_replicate]; decide)
          (by rw [List.length_replicate]; decide) (Or.inl (by rw [List.length_replicate]; decide)),
        h104 0x500100#64, h104 0x500200#64⟩
    have h234 : (envEmpty0.mem (LkHeapMap.empty, AllocMap.empty) prtWitEnvPtr ⋆
        (lkSfNativeBinCtxMem 0x500100#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
          0#64 0#64 ⋆
         lkSfModeVCtxMem 0x500200#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
          0#64)) (((List.replicate 64 (0 : UInt8)).At prtWitEnvPtr).union
            (((List.replicate 104 (0 : UInt8)).At 0x500100#64).union
              ((List.replicate 104 (0 : UInt8)).At 0x500200#64))) :=
      sep_iff.mpr ⟨_, _, rfl, prt_inter_empty fun a ha hb => by
        have r1 := prt_mem_At_range (by rw [List.length_replicate]; decide) ha
        rw [List.length_replicate, hEnvNat, hRtNat] at r1
        simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hb
        rcases hb with h | h
        · have r2 := prt_mem_At_range (by rw [List.length_replicate]; decide) h
          rw [List.length_replicate] at r2
          have : (0x500100#64 : BitVec 64).toNat = 0x500100 := rfl; omega
        · have r2 := prt_mem_At_range (by rw [List.length_replicate]; decide) h
          rw [List.length_replicate] at r2
          have : (0x500200#64 : BitVec 64).toNat = 0x500200 := rfl; omega,
        prt_zero_envMem prtWitEnvPtr _, h34⟩
    have h1234 : (cell64 0x500000#64 prtWitEnvPtr ⋆
        (envEmpty0.mem (LkHeapMap.empty, AllocMap.empty) prtWitEnvPtr ⋆
         (lkSfNativeBinCtxMem 0x500100#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
           0#64 0#64 ⋆
          lkSfModeVCtxMem 0x500200#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
           0#64))) prtWitMemMiss :=
      sep_iff.mpr ⟨_, _, rfl, prt_inter_empty fun a ha hb => by
        have r1 := prt_mem_At_range (by rw [Int.toBytes_length]; decide) ha
        rw [Int.toBytes_length] at r1
        have h00 : (0x500000#64 : BitVec 64).toNat = 0x500000 := rfl
        simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hb
        rcases hb with h | h | h
        · have r2 := prt_mem_At_range (by rw [List.length_replicate]; decide) h
          rw [List.length_replicate, hEnvNat, hRtNat] at r2; omega
        · have r2 := prt_mem_At_range (by rw [List.length_replicate]; decide) h
          rw [List.length_replicate] at r2
          have : (0x500100#64 : BitVec 64).toNat = 0x500100 := rfl; omega
        · have r2 := prt_mem_At_range (by rw [List.length_replicate]; decide) h
          rw [List.length_replicate] at r2
          have : (0x500200#64 : BitVec 64).toNat = 0x500200 := rfl; omega,
        rfl, h234⟩
    fperm h1234
  have hmW0 : (cell64 0x500000#64 prtWitEnvPtr ⋆ cell64 (prtWitEnvPtr + 48#64) 0#64 ⋆
      (cell64 prtWitEnvPtr 0#64 ⋆ cell64 (prtWitEnvPtr + 8#64) 0#64 ⋆
       cell64 (prtWitEnvPtr + 16#64) 0#64 ⋆ cell64 (prtWitEnvPtr + 24#64) 0#64 ⋆
       cell (t := i32) (prtWitEnvPtr + 32#64) 0#32 ⋆ cell (t := i32) (prtWitEnvPtr + 36#64) 0#32 ⋆
       cell64 (prtWitEnvPtr + 40#64) 0#64 ⋆ cell64 (prtWitEnvPtr + 56#64) 0#64 ⋆
       lkSfNativeBinCtxMem 0x500100#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
         0#64 ⋆
       lkSfModeVCtxMem 0x500200#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
         0#64)) prtWitMemMiss := by
    have hE : (cell64 0x500000#64 prtWitEnvPtr ⋆
        (lkEnvFullMem prtWitEnvPtr 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64) ⋆
        lkSfNativeBinCtxMem 0x500100#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
          0#64 ⋆
        lkSfModeVCtxMem 0x500200#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
          0#64) prtWitMemMiss := by
      have h := sep_mono (P := envEmpty0.mem (LkHeapMap.empty, AllocMap.empty) prtWitEnvPtr)
        (fun _ he => by
          dsimp only [envEmpty0, LkDecodeEnvData.mem, LkDecodeEnvData.empty] at he; exact he.2.2)
        (by fperm hMissSplit)
      fperm h
    unfold lkEnvFullMem lkEnvStructMem at hE; framecalc using hE
  have hMiss1 := lk_sf_v2_native_bin_cb_miss_of_null_heads v2WitRo v2WitEmptyEnv v2WitPsi
    (rt := v2WitRt) (wctx := 0x500000#64) (e := 1#64) (cbCtx := 0x500100#64) (env := prtWitEnvPtr)
    (Q := fun (r, ()) m' => r = 0#64 ∧ m' = prtWitMemMiss) (X := fun _ _ _ _ => False)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hmW0 (by fperm hMissSplit) ⟨rfl, rfl⟩
  have hMiss3 := lk_sf_v2_mode_v_cb_miss_of_null_heads v2WitRo v2WitEmptyEnv v2WitPsi
    (rt := v2WitRt) (wctx := 0x500000#64) (e := 1#64) (cbCtx := 0x500200#64) (env := prtWitEnvPtr)
    (Q := fun (r, ()) m' => r = 0#64 ∧ m' = prtWitMemMiss) (X := fun _ _ _ _ => False)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hmW0 (by fperm hMissSplit) ⟨rfl, rfl⟩
  exact ⟨v2WitRo_conforms, hBridge, hMiss1, hMiss3⟩

end

/-! ## 4. Compile-Time `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) & `#assert_std3` -/

#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lk_sf_v2_pin_ro_decode_zero_hyp_witness
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis raw (isForall = false), got: {info.type}"
  let whnfTy ← Lean.Meta.whnf info.type
  if whnfTy.isForall then
    throwError "{nm} must be 0-hypothesis after whnf (isForall = false), got: {whnfTy}"

#assert_std3 sfEnvDataReflectsLkEnv
#assert_std3 sfEnvDataReflectsLkEnv_empty
#assert_std3 sfEnvDataReflectsLkEnv_upd_cache
#assert_std3 sfEnvDataReflectsLkEnv_mono
#assert_std3 sfEnvPinsCacheSound
#assert_std3 sfEnvPinsCacheSound_of_uncached
#assert_std3 sfEnvPinsCacheSound_mono
#assert_std3 lk_sf_verify_env_pinned_sound_pin_match
#assert_std3 lk_sf_verify_env_pinned_enforces_lkenv_pins
#assert_std3 sfCanonΓL1_verify_env_pinned_enforces_lkenv_pins
#assert_std3 lk_sf_verify_env_pinned_enforces_blob_pins
#assert_std3 mvKissat12PinNames
#assert_std3 lk_sf_v2_rodata_decode_verify_mv_kissat_bridge
#assert_std3 prtWitMemDecEnv
#assert_std3 prtWitEnvPtr
#assert_std3 prtWitMemMiss
#assert_std3 lk_sf_v2_pin_ro_decode_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinRoDecodeTop
