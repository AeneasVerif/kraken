/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Exact-State Gate 2 (`lkSfVerifyEnvPinned_snapEnv_total_safe`)
(`SingleFile/UnivModeVRootedCbSafeGate2`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) exact-state Gate-2 safety
theorem `lkSfVerifyEnvPinned_snapEnv_total_safe` exposing
`envData' = envData ∨ ∃ fl' pk', envData' = { envData with qi := fl', upGen := pk' }`, preserving
`UnivDeclStepTotalSafeBase.sfSafeEnvInv`, `UnivModeVTotalSafeBase.sfSafeEnvInv`, and
`sfEnvDepthOk` simultaneously!
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate2

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.ProofsUpstreamBase Env.Std3CleanCacheWp
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Hook.Spec Accel.Hook.ProofGateSpec
open Decode Kernel Wp WpDecode
open UnivCanonAxiomsWpBase
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpSpecs UnivDecodeBridgeWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivModeVTotalSafeBase UnivModeVTotalSafeRo UnivModeVTotalSafeGates
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVRootedCbSafeGate2 leaked arch imports: {arch.toList}"

private theorem g2_region_split {a : BitVec 64} {n₁ n₂ : Nat} (h : n₁ + n₂ ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region a (n₁ + n₂) ⋆ R) m) :
    (region a n₁ ⋆ region (a + BitVec.ofNat 64 n₁) n₂ ⋆ R) m := by
  rw [region_split h] at hm; fperm hm

private theorem g2_region_merge {a : BitVec 64} {n₁ n₂ : Nat} (h : n₁ + n₂ ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n₁ ⋆ region (a + BitVec.ofNat 64 n₁) n₂ ⋆ R) m) :
    (region a (n₁ + n₂) ⋆ R) m := by
  rw [region_split h]; fperm hm

private theorem g2_region_split_u64s {base : BitVec 64} {n : Nat} (hfit : n * 8 ≤ 2 ^ 64)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (region base (n * 8) ⋆ F) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (array64 base ws ⋆ F) m := by
  induction n generalizing base F with
  | zero => exact ⟨[], rfl, by simp only [Nat.zero_mul, region_zero, array64] at hm ⊢; exact hm⟩
  | succ k ih =>
    have hsp := g2_region_split (a := base) (n₁ := 8) (n₂ := k * 8) (by omega)
      (by rwa [show 8 + k * 8 = (k + 1) * 8 by omega])
    obtain ⟨m1, m2, hu, hd, hr1, hr2⟩ := sep_iff.mp (by fperm hsp :
      (region base 8 ⋆ (region (base + 8#64) (k * 8) ⋆ F)) m)
    obtain ⟨v0, hv0⟩ := region_to_cell_bits (b := 8) hr1
    have hcell : (cell64 base v0 ⋆ (region (base + 8#64) (k * 8) ⋆ F)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hv0, hr2⟩
    obtain ⟨ws, hlen, hmw⟩ := ih (base := base + 8#64) (by omega) (F := cell64 base v0 ⋆ F)
      (by fperm hcell)
    exact ⟨v0 :: ws, by simp [hlen], by unfold array64; fperm hmw⟩

private theorem g2_array64_to_region {a : BitVec 64} {vs : List (BitVec 64)}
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
    have hmg := g2_region_merge (a := a) (n₁ := 8) (n₂ := vt.length * 8)
      (by simp only [List.length_cons] at hfit; omega) (by fperm hhd)
    have hlen : 8 + vt.length * 8 = (v :: vt).length * 8 := by simp only [List.length_cons]; omega
    rw [hlen] at hmg; exact hmg

private theorem g2_allocMap_erase_insert (live : AllocMap) (p : BitVec 64) (cap : Nat)
    (hnone : live p = none) : AllocMap.erase (AllocMap.insert live p cap) p = live := by
  funext q; by_cases hq : q = p
  · subst hq; simp [AllocMap.erase, hnone]
  · simp [AllocMap.erase, AllocMap.insert, hq]

private theorem g2_mheap_malloc_free_le64 {rt sz : BitVec 64} {regs : List RegionEntry}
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
    have hsp := g2_region_split (a := p) (n₁ := sz.toNat) (n₂ := cap - sz.toNat)
      (by omega) (by rw [Nat.add_sub_of_le hszLe]; fperm hm1)
    refine hOk p cap regs' m1 hp0 hnone hszLe hcap64 (by framecalc using hsp)
      fun K mF F' hmF hK => ?_
    have hmg := g2_region_merge (a := p) (n₁ := sz.toNat) (n₂ := cap - sz.toNat) (by omega)
      (by fperm hmF)
    rw [Nat.add_sub_of_le hszLe] at hmg
    refine ⟨regs', live.insert p cap, F', ?_⟩
    rw [ite_eq_right hp0]
    refine ⟨cap, AllocMap.insert_self live p cap, by framecalc using hmg,
      fun regs'' m'' _ hm'' => ?_⟩
    rw [g2_allocMap_erase_insert live p cap hnone] at hm''
    exact hK regs'' m'' hm''

private theorem g2_pinEntriesAt_of_univPinArray {pins : BitVec 64} {pes : List PinEntryTuple}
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

private theorem g2_envData_split_cells {d : LkDecodeEnvData} {st : DecodeSt} {env : BitVec 64}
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

private theorem g2_envFindSlot_some_occ {slots : List LkEnvSlot} {kns : Nat → Option LkName}
    {h mask pos : BitVec 64} {qnm : LkName} {fuel j : Nat}
    (hfs : lkEnvFindSlot slots kns h qnm mask pos fuel = some j) :
    ∃ hj : j < slots.length, ((slots[j]'hj).state &&& 3#64) = 1#64 := by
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
          exact ⟨hltP, hent ▸ hm1.1⟩
        · rw [ite_eq_right hm1] at hfs; exact ihf hfs

public section

/-- **Exact-State Gate 2 Total Safety (`lkSfVerifyEnvPinned_snapEnv_total_safe`):**
discharges `lkSfVerifyEnvPinnedRealSpec` over `lkDecodeModel.inv` while exposing the exact
post-state `envData' = envData ∨ ∃ fl' pk', envData' = { envData with qi := fl', upGen := pk' }`,
preserving `UnivDeclStepTotalSafeBase.sfSafeEnvInv`, `UnivModeVTotalSafeBase.sfSafeEnvInv`,
and `sfEnvDepthOk` simultaneously! -/
theorem lkSfVerifyEnvPinned_snapEnv_total_safe
    {rt env pins np : BitVec 64} {pes : List PinEntryTuple} {mvPins : List UnivPinSpec}
    {envData : LkDecodeEnvData} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hnpLe : np.toNat ≤ 256) (hpesLen : pes.length = np.toNat)
    (hPinsDen : PinsDen lkDecodeModel st pes mvPins)
    (hEnvMv : UnivModeVTotalSafeBase.sfSafeEnvInv st env envData)
    (hm : (lkDecodeModel.inv rt st roots ⋆ envData.mem st env ⋆
           univPinArrayMem pins pes ⋆ F) m)
    (hOut : ∀ (ok : BitVec 32) (envData' : LkDecodeEnvData) (m' : Mem 64),
      (envData' = envData ∨ ∃ fl' pk', envData' = { envData with qi := fl', upGen := pk' }) →
      (lkDecodeModel.inv rt st roots ⋆ envData'.mem st env ⋆
       univPinArrayMem pins pes ⋆ F) m' →
      Q (ok, ()) m') :
    lkCps lkSfVerifyEnvPinnedRealSpec (rt, env, pins, np, ()) Q m := by
  dsimp only [lkSfVerifyEnvPinnedRealSpec, lkSfVerifyEnvPinnedSpec, lkCps]
  by_cases h0 : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left h0]; exact hOut 0#32 envData m (Or.inl rfl) hm
  rw [ite_eq_right h0]; have ⟨hrt0, henv0⟩ := not_or.mp h0
  obtain ⟨R0, hmUp0⟩ := envData.upEnv_zero (m := m) (R := lkDecodeModel.inv rt st roots ⋆
    univPinArrayMem pins pes ⋆ F) (by framecalc using hm)
  refine ⟨0#64, R0, hmUp0, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  by_cases hpn : pins = 0#64 ∨ np = 0#64
  · rw [ite_eq_left hpn]; exact hOut 0#32 envData m (Or.inl rfl) hm
  rw [ite_eq_right hpn]; have ⟨hpins0, hnp0⟩ := not_or.mp hpn
  have hnpLe65 : (65535#64 : BitVec 64).ult np = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not]
    rw [show (65535#64 : BitVec 64).toNat = 65535 from rfl]; omega
  have hSlow : ∀ (pinKey : BitVec 64),
      lkSfVerifyEnvPinnedSlow lkEnvPinsCacheSetSpec c0MheapMallocSpec c0MheapFreeSpec
        lkSfEnvFindLocalSpec lkRoCheckPinEntrySpec rt env pins np pinKey m Q := by
    intro pinKey
    obtain ⟨w, mObj, hRo, _, _, _, hmSp, hRepack⟩ := lkDecodeInv_split_mObj (by fperm hm :
      (lkDecodeModel.inv rt st roots ⋆ (envData.mem st env ⋆ univPinArrayMem pins pes ⋆ F)) m)
    refine g2_mheap_malloc_free_le64 (by framecalc using hmSp)
      (fun regs' m1 hm1 => by
        dsimp only; rw [ite_eq_left rfl]
        exact hOut 0#32 envData m1 (Or.inl rfl)
          (by have h := hRepack regs' (envData.mem st env ⋆ univPinArrayMem pins pes ⋆ F) m1
                (by framecalc using hm1); fperm h))
      fun raw cap regs' m1 hraw0 _ h2072 _ hm1 hFree => ?_
    dsimp only; rw [ite_eq_right hraw0]
    have hsp24 := g2_region_split (a := raw) (n₁ := 24) (n₂ := 2048) (by decide)
      (by fperm hm1 : (region raw (24 + 2048) ⋆ _) m1)
    obtain ⟨wsHdr, hwsHL, hm1a⟩ := g2_region_split_u64s (m := m1) (base := raw) (n := 3) (by decide)
      (by framecalc using hsp24)
    rcases wsHdr with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try (simp at hwsHL)
    simp only [array64, sep_emp, BitVec.add_assoc] at hm1a
    refine ⟨w0, w1, w2, _, by unfold lkSfWorklistMem; framecalc using hm1a, fun m2 hm2 => ?_⟩
    obtain ⟨wsP, hwsPL, hm2p⟩ := g2_region_split_u64s (m := m2) (base := raw + 24#64) (n := 256)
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
        (worklistMem raw (raw + 24#64) 128#64 65536#64 ws' ⋆
         MultiHeapInv rt regs' (w.live.insert raw cap) ⋆ lkRtMetaMem rt w.rm ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         Eq mObj ⋆ region (raw + 2072#64) (cap - 2072) ⋆
         envData.mem st env ⋆ univPinArrayMem pins pes ⋆ F) m3 →
        lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m4 =>
          if ok ≠ 0#32 ∧ pinKey ≠ 0#64 then
            lkCps lkEnvPinsCacheSetSpec (env, pinKey, np, ()) (fun () m5 => Q (ok, ()) m5) m4
          else Q (ok, ()) m4) m3 := by
      intro ok ws' m3 hwsL' hm3
      unfold worklistMem at hm3
      have hreg24 : (region raw 24 ⋆ _) m3 := g2_array64_to_region (by simp)
        (show (array64 raw [raw + 24#64, 128#64, 65536#64] ⋆ _) m3 by
          simp only [array64, sep_emp, BitVec.add_assoc]; framecalc using hm3)
      have hreg2048 := g2_array64_to_region (m := m3) (a := raw + 24#64) (vs := ws') (by omega)
        (by framecalc using hreg24)
      rw [hwsL'] at hreg2048
      have hreg2072 := g2_region_merge (a := raw) (n₁ := 24) (n₂ := 2048) (by decide)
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
        obtain ⟨Rem, hmES, hReE⟩ := g2_envData_split_cells (by framecalc using hm4' :
          (envData.mem st env ⋆ _) m4)
        refine ⟨0#64, _, by framecalc using hmES, ?_⟩
        rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
        rw [ite_eq_right (by intro h; rcases h with h | h | h; exact hset.2 h; exact hnp0 h
                             exact absurd h (by rw [hnpLe65]; decide))]
        refine ⟨envData.qi, envData.upGen, _, by framecalc using hmES, ?_⟩
        by_cases hcv0 : (envData.qi &&& 0x100#32) = 0#32
        · rw [ite_eq_left hcv0]; exact hOut ok envData m4 (Or.inl rfl) hm4'
        · rw [ite_eq_right hcv0]; intro m5 hm5
          let fl' := ((envData.qi &&& 0xFFFF#32) ||| 0x200#32) ||| (np.setWidth 32 <<< 16#32)
          exact hOut ok { envData with qi := fl', upGen := pinKey } m5
            (Or.inr ⟨fl', pinKey, rfl⟩)
            (by have h := hReE fl' pinKey m5 (by framecalc using hm5); framecalc using h)
      · rw [ite_eq_right hset]; exact hOut ok envData m4 (Or.inl rfl) hm4'
    have hfuel : ∀ (n idx : Nat), pes.length - idx ≤ n →
        ∀ wsCur mCur, idx ≤ pes.length → wsCur.length = 256 →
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
        intro idx hidx wsCur mCur _ hwsL hmC
        rw [List.drop_eq_nil_of_le (by simp [psTriples]; omega)]
        exact hAfterLoop 1#32 wsCur mCur hwsL hmC
      | succ k ih =>
        intro idx hidx wsCur mCur hle hwsL hmC
        by_cases hlt : idx < pes.length
        · have hltT : idx < psTriples.length := by simpa [psTriples] using hlt
          rw [List.drop_eq_getElem_cons hltT]
          have hpeAt := g2_pinEntriesAt_of_univPinArray (m := mCur) (pins := pins) (pes := pes)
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
          obtain ⟨hnmNe, _, _, _, hnmDen, hciExpDen, _⟩ := hPinsDen.2 idx hlt (by omega)
          dsimp only [lkSfEnvFindLocalSpec, lkCps]
          rw [ite_eq_right (fun h => h.elim henv0 hnmNe)]
          obtain ⟨Rem, hmES, _⟩ := g2_envData_split_cells (by framecalc using hmC :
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
            refine ⟨envData.slots, kns, (mvPins[idx]'(by omega)).name, Rs, hpow, hcapLt, hslLen,
              hmSl, lkDecodeLiveName_to_upNameAt hRo hmObjC hnmDen.2, hMeta, ?_⟩
            cases hfs : lkEnvFindSlot envData.slots kns (mvPins[idx]'(by omega)).name.hash
                (mvPins[idx]'(by omega)).name (envData.cap - 1#64)
                ((mvPins[idx]'(by omega)).name.hash &&& (envData.cap - 1#64)) envData.cap.toNat with
            | none =>
              dsimp only; rw [ite_eq_left rfl]; exact hAfterLoop 0#32 wsCur mCur hwsL hmC
            | some j =>
              dsimp only
              obtain ⟨hjLt, hjSt⟩ := g2_envFindSlot_some_occ hfs
              have hgetEq : envData.slots[j]! = envData.slots[j]'hjLt := by
                rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjLt]; rfl
              rw [hgetEq]
              obtain ⟨gotCiVal, hGotDen, _⟩ :=
                (hSlotsOk (envData.slots[j]'hjLt) (List.getElem_mem hjLt) hjSt).2
              rw [ite_eq_right hGotDen.1]
              refine ⟨⟨_, by framecalc using hmPin⟩, ?_⟩
              refine ⟨mObj, lkConstInfoToRo gotCiVal,
                lkConstInfoToRo (mvPins[idx]'(by omega)).expected,
                raw + 24#64, 128#64, 65536#64, wsCur, _,
                lkDecodeObjsRo_roConstInfo hRo hGotDen.2,
                lkDecodeObjsRo_roConstInfo hRo hciExpDen.2,
                hraw0, by rw [hwsL]; decide, by decide, by framecalc using hmC,
                fun pok ws' m2 hwsL' _ _ hm2 => ?_⟩
              dsimp only
              by_cases hpok : pok = 0#32
              · rw [ite_eq_left hpok]
                exact hAfterLoop 0#32 ws' m2 (by omega) (by framecalc using hm2)
              · rw [ite_eq_right hpok]
                exact ih (idx + 1) (by omega) ws' m2 (by omega) (by omega) (by framecalc using hm2)
          · rw [ite_eq_right hloc]; rw [ite_eq_left rfl]
            exact hAfterLoop 0#32 wsCur mCur hwsL hmC
        · rw [List.drop_eq_nil_of_le (by simp [psTriples]; omega)]
          exact hAfterLoop 1#32 wsCur mCur hwsL hmC
    exact hfuel pes.length 0 (by omega) wsP m2 (Nat.zero_le _) hwsPL hm2w
  obtain ⟨Rem, hmES, _⟩ :=
    g2_envData_split_cells (by framecalc using hm : (envData.mem st env ⋆ _) m)
  dsimp only [lkEnvCleanValidSpec]; rw [ite_eq_right henv0]
  refine ⟨0#64, _, by framecalc using hmES, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  refine ⟨envData.qi, _, by framecalc using hmES, ?_⟩
  by_cases hcv : (if (envData.qi &&& 0x100#32) ≠ 0#32 then 1#32 else 0#32) ≠ 0#32 ∧
      np.ule 65535#64 = true
  · rw [ite_eq_left hcv]
    refine ⟨pes.map fun e => (e.1, e.2.1, e.2.2.1), by simp [hpesLen],
      g2_pinEntriesAt_of_univPinArray (by framecalc using hm), ?_⟩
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
    by_cases hcnt : (envData.qi >>> 16#32).zeroExtend 64 ≠ np
    · rw [ite_eq_left hcnt]; rw [ite_eq_right (by decide)]; exact hSlow _
    rw [ite_eq_right hcnt]
    refine ⟨envData.upGen, _, by framecalc using hmES, ?_⟩
    by_cases hhit : envData.upGen = lkSfPinsDigest pins (pes.map fun e => (e.1, e.2.1, e.2.2.1))
    · rw [ite_eq_left hhit]; rw [ite_eq_left (by decide)]
      exact hOut 1#32 envData m (Or.inl rfl) hm
    · rw [ite_eq_right hhit]; rw [ite_eq_right (by decide)]; exact hSlow _
  · rw [ite_eq_right hcv]; exact hSlow 0#64

end

#assert_std3 lkSfVerifyEnvPinned_snapEnv_total_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate2
