/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total-Safety Transitions for Real-C0 `LkEnv` Operations (`SingleFile/UnivDeclStepTotalSafeEnv`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E5 Track
`hSafe-A` Layer-1 `LkEnv` total-safety transitions over `lkDecodeModel.inv` + `sfSafeEnvInv`:

1. `sfSafeEnv_contains_step`: discharges `lkSfEnvContainsLocalSpec` (`0#32` or `1#32`) on ANY
   `sfSafeEnvInv` table + live `LkName`.
2. `sfSafeEnv_rehash_step`: discharges `lkEnvRehashSpec` (covering invalid/oversize `newCap`, OOM
   `0#64`, AND full power-of-2 reallocation + old-buffer free `1#64`), preserving
   `lkDecodeModel.inv`, `d.bag`, `sfSafeEnvInv`, and `LkDecodePreservesOn`.
3. `sfSafeEnv_insertSlot_step`: discharges `lkEnvInsertSlotSpec` via `lkDecodeInv_inc_live` (x2),
   updating `d.bag` by `bagSingle nmPtr + bagSingle ciPtr` and preserving `sfSafeEnvInv`.
4. `sfSafeEnv_addConst_step`: discharges `lkSfEnvAddConstLocalSpec` (`lk_env_add_const`) for ALL
   4 outcomes (`0#32` inserted, `1#32` OOM, `2#32` duplicate, `3#32` invalid).
5. `sfSafeEnv_erase_step`: discharges `lkEnvEraseExtSpec` (`lk_env_erase`, used on unsafe `Defn`
   rollback!) for BOTH not-found (`0#32`) and tombstoned+freed (`1#32`) via `lkDecObjSpec
   lkDecodeModel`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnv

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.ProofsTwoZone
open Env.Spec Env.ProofsDecl Env.ProofsUpstreamBase Env.ProofsEnv Env.ProofsEnvMut
open TypeChecker.EngineWpState Kernel Wp
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivAddDeclOwned UnivAddDeclCoreWpTable
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDeclStepTotalSafeEnv leaked arch imports: {arch.toList}"

private theorem lkDecodeInv_obj_sep_e2 {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {o : LkHeapObj}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) (ho : st.1 p = some o) :
    ∃ F : Mem 64 → Prop, (o.atPtr p ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, hwmem⟩, hR⟩ := sep_iff.mp hm
  have hmem : p ∈ w.addrs := (w.domH p).mp ⟨o, ho⟩
  have hcomb : (lkHeapObjsMem st.1 w.addrs ⋆
      (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R)) m := by
    have t : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
    unfold LkDecodeZoneData.mem at t; fperm t
  have go : ∀ {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop},
      p ∈ addrs → (lkHeapObjsMem st.1 addrs ⋆ F0) m → ∃ F, (o.atPtr p ⋆ F) m := by
    intro addrs; induction addrs with
    | nil => intro _ hp _; cases hp
    | cons a as ih =>
      intro F0 hp h0; dsimp only [lkHeapObjsMem] at h0
      rcases List.mem_cons.mp hp with rfl | htl
      · rw [ho] at h0; exact ⟨lkHeapObjsMem st.1 as ⋆ F0, by fperm h0⟩
      · cases hma : st.1 a with
        | none =>
          rw [hma] at h0
          obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp h0
          obtain ⟨_, _, _, _, hFalse, _⟩ := sep_iff.mp hF
          exact False.elim hFalse
        | some oa =>
          rw [hma] at h0
          exact ih htl (by fperm h0 : (lkHeapObjsMem st.1 as ⋆ (oa.atPtr a ⋆ F0)) m)
  exact go hmem hcomb

private theorem liveCInfoIn_ne_zero_e2 {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) : p ≠ 0#64 := by
  cases ci with
  | axInfo v | defnInfo v | thmInfo v | opaqueInfo v | quotInfo v | inductInfo v
  | ctorInfo v | recInfo v =>
    rcases h with ⟨_, hc, _⟩; exact hc.1

private theorem liveNameIn_ne_zero_e2 {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ | num _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

public section

/-- **`lk_sf_env_contains_local` Total-Safety Step:**
terminates cleanly with `0#32` or `1#32` on ANY `sfSafeEnvInv` table + live `LkName`, preserving
the entire memory `m` unchanged! -/
theorem sfSafeEnv_contains_step {rt pool envRaw nmPtr : BitVec 64} {nm : LkName}
    {st : DecodeSt} {roots : Bag} {d : LkDecodeEnvData} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]}
    (hEnv : sfSafeEnvInv st envRaw d)
    (hNm : LiveNameIn st.1 nmPtr nm)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m)
    (hQ : ∀ rc : BitVec 32, (rc = 0#32 ∨ rc = 1#32) → Q (rc, ()) m) :
    lkSfEnvContainsLocalSpec (pool, envRaw, nmPtr, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfEnvContainsLocalSpec, lkCps, lkSfEnvFindLocalSpec]
  have hup := lkDecodeInv_liveName_to_upNameAt (by fperm hm) hNm
  rw [ite_eq_right (not_or.mpr ⟨hEnv.1, hup.ne_zero⟩)]
  obtain ⟨mE, mRest, hu, hd, hEm, hRest⟩ := sep_iff.mp (by fperm hm :
    (d.mem st envRaw ⋆ (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ R)) m)
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have hcap0 := (hEnv.2.1 hes).1
    have hM0 : (lkEnvFullMem envRaw 0#64 0#64 d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        Eq mRest) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩; rwa [hcap0] at t
    refine ⟨0#64, 0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM0; fperm hM0, ?_⟩
    rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64 ∧ (0#64 : BitVec 64) ≠ 0#64))]
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    exact hQ 0#32 (Or.inl rfl)
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, hpow, hclt, _, _, htok, hsl, _, _, _, _, _, _⟩ := hEnv.2.2 hes
    rw [htok] at hEm; rcases hEm with ⟨_, _, hMemE⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    obtain ⟨kns, hMeta, _⟩ := sfSafeEnvInv_to_slotsMeta (by fperm hm) hEnv hes
    have hAll : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆
        (lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆ Eq mRest))
        m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, rfl⟩; fperm t
    refine ⟨d.es, d.cap, _, by unfold lkEnvFullMem lkEnvStructMem at hAll; fperm hAll, ?_⟩
    rw [ite_eq_left ⟨hcapNe, hes⟩]
    refine ⟨d.slots, kns, nm, _, hpow, hclt, hsl, by fperm hAll, hup, hMeta, ?_⟩
    cases lkEnvFindSlot d.slots kns nm.hash nm (d.cap - 1#64)
        (nm.hash &&& (d.cap - 1#64)) d.cap.toNat with
    | none =>
      dsimp only; rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
      exact hQ 0#32 (Or.inl rfl)
    | some j =>
      dsimp only
      by_cases hci : (d.slots[j]!).cinfo = 0#64
      · rw [hci, ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
        exact hQ 0#32 (Or.inl rfl)
      · rw [ite_eq_left hci]; exact hQ 1#32 (Or.inr rfl)

/-- **`lk_env_rehash` Total-Safety Step on `lkDecodeModel.inv` + `sfSafeEnvInv`:**
handles invalid/oversize `newCap`, OOM (`0#64`), AND successful power-of-2 reallocation (`1#64`)
with old-table free, preserving `lkDecodeModel.inv`, `d.bag`, `sfSafeEnvInv`, and
`LkDecodePreservesOn` for EVERY outer root and EVERY outer raw block in `envRaw ∪ F`! -/
theorem sfSafeEnv_rehash_step {rt envRaw newCap : BitVec 64} {st : DecodeSt} {roots : Bag}
    {d : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hEnv : sfSafeEnvInv st envRaw d)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ F) m)
    (hOom : ∀ m1, (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ F) m1 →
      Q (0#64, ()) m1)
    (hOk : ∀ (st' : DecodeSt) (d' : LkDecodeEnvData) (m' : Mem 64),
      st'.1 = st.1 →
      d'.es ≠ 0#64 → d'.cap = newCap → d'.len = d.len → d'.tombs = 0#64 →
      d'.qi = d.qi → d'.tl = d.tl → d'.ver = d.ver + 1#64 → d'.upGen = d.upGen →
      d'.bag = d.bag →
      (∀ s ∈ d'.slots, (s.state &&& 3#64) = 1#64 → s ∈ d.slots) →
      LkDecodePreservesOn st st' (bagAdd d.bag roots)
        (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw d' →
      (lkDecodeModel.inv rt st' (bagAdd d'.bag roots) ⋆ d'.mem st' envRaw ⋆ F) m' →
      Q (1#64, ()) m') :
    lkEnvRehashSpec (rt, envRaw, newCap, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨mI, mRest, hu0, hd0, ⟨w, hrl, hnd, hrc, hwmem⟩, hEF⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ (d.mem st envRaw ⋆ F)) m)
  obtain ⟨mE, mF, hu1, hd1, hEm, hFm⟩ := sep_iff.mp hEF
  by_cases hbad : newCap = 0#64 ∨ (newCap &&& (newCap - 1#64)) ≠ 0#64 ∨
      0x04000000 < newCap.toNat ∨ newCap.toNat ≤ d.len.toNat
  · have hcell : ∃ R0, (cell64 (envRaw + 16#64) d.len ⋆ R0) m := by
      unfold LkDecodeEnvData.mem at hEm
      by_cases hes : d.es = 0#64
      · rw [ite_eq_left hes] at hEm
        have hM : (lkEnvFullMem envRaw 0#64 d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
            (Eq mI ⋆ Eq mF)) m := by
          have t := sep_iff.mpr ⟨mI, mRest, hu0, hd0, rfl,
            sep_iff.mpr ⟨mE, mF, hu1, hd1, hEm.2.2, rfl⟩⟩
          fperm t
        unfold lkEnvFullMem lkEnvStructMem at hM; exact ⟨_, by fperm hM⟩
      · rw [ite_eq_right hes] at hEm
        rw [(hEnv.2.2 hes).2.2.2.2.2.1] at hEm
        have hM : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
            (lkEnvSlots d.es d.slots ⋆
             lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆
             Eq mI ⋆ Eq mF)) m := by
          have t := sep_iff.mpr ⟨mI, mRest, hu0, hd0, rfl,
            sep_iff.mpr ⟨mE, mF, hu1, hd1, hEm.2.2, rfl⟩⟩
          fperm t
        unfold lkEnvFullMem lkEnvStructMem at hM; exact ⟨_, by fperm hM⟩
    obtain ⟨R0, hR0⟩ := hcell
    refine ⟨d.es, d.cap, d.len, d.tombs, d.qi, d.tl, d.ver, 0#64, d.upGen, R0, ?_⟩
    rw [ite_eq_left hbad]; exact ⟨hR0, hOom m hm⟩
  · have ⟨hnc0, hbr1⟩ := not_or.mp hbad
    have ⟨hncPowN, hbr2⟩ := not_or.mp hbr1
    have ⟨hncMaxN, hncGtLenN⟩ := not_or.mp hbr2
    have hncPow : (newCap &&& (newCap - 1#64)) = 0#64 := Classical.not_not.mp hncPowN
    have hncMax : newCap.toNat ≤ 0x04000000 := Nat.le_of_not_lt hncMaxN
    have hncGtLen : d.len.toNat < newCap.toNat := Nat.lt_of_not_ge hncGtLenN
    have hncPos : 0 < newCap.toNat := by omega
    have hncLt59 : newCap.toNat < 2 ^ 59 := by omega
    let Rw := lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F
    let oldAlloc : Nat := if d.es = 0#64 then 0 else allocCap (d.cap.toNat * 32)
    have hPre : (d.es = 0#64 ∨ (d.slots.length = d.cap.toNat ∧ d.cap.toNat * 32 ≤ oldAlloc ∧
        oldAlloc ≤ 2 ^ 64 ∧ lkEnvCountUsed d.slots ≤ d.len.toNat ∧
        w.live d.es = some oldAlloc)) ∧
        (MultiHeapInv rt w.regs w.live ⋆
         lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
         (if d.es = 0#64 then emp
          else lkEnvSlots d.es d.slots ⋆
            region (d.es + BitVec.ofNat 64 (d.cap.toNat * 32)) (oldAlloc - d.cap.toNat * 32)) ⋆
         Rw) m ∧
        (∀ q, (q = envRaw ∨ ∀ mF0, F mF0 → q ∈ mF0) → d.es ≠ 0#64 → q ≠ d.es) := by
      unfold LkDecodeEnvData.mem at hEm
      by_cases hes : d.es = 0#64
      · rw [ite_eq_left hes] at hEm
        refine ⟨Or.inl hes, ?_, fun _ _ h => absurd hes h⟩
        rw [ite_eq_left hes]
        have t : (w.mem ⋆ (lkEnvFullMem envRaw 0#64 d.cap d.len d.tombs d.qi d.tl d.ver
            0#64 d.upGen ⋆ F)) m :=
          sep_iff.mpr ⟨mI, mRest, hu0, hd0, hwmem, sep_iff.mpr ⟨mE, mF, hu1, hd1, hEm.2.2, hFm⟩⟩
        unfold LkDecodeZoneData.mem at t; rw [hes]; dsimp only [Rw]; fperm t
      · rw [ite_eq_right hes] at hEm
        obtain ⟨_, _, _, hleAc, hfitAc, htok, hsl, hcnt, _, _, _, _, _⟩ := hEnv.2.2 hes
        rw [htok] at hEm; rcases hEm with ⟨_, hliveEs, hMemE⟩
        have hoa : oldAlloc = allocCap (d.cap.toNat * 32) := by
          dsimp only [oldAlloc]; rw [ite_eq_right hes]
        have hEsMem : ∀ mS, (lkEnvSlots d.es d.slots ⋆
            lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) mS →
            d.es ∈ mS := fun _ hS => by
          have hreg := sep_mono (P := lkEnvSlots d.es d.slots) (fun _ hs => by
            have hr := lkEnvSlots_to_region d.es d.slots (by omega) hs; rwa [hsl] at hr) hS
          exact lkDecodeRawLive_region_mem_base hliveEs hreg
        refine ⟨Or.inr ⟨hsl, hoa ▸ hleAc, hoa ▸ hfitAc, by omega,
            hoa ▸ w.rawInLive d.es _ hliveEs.1⟩, ?_, fun q hq _ => ?_⟩
        · rw [ite_eq_right hes, hoa]
          have t : (w.mem ⋆ ((lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver
              0#64 d.upGen ⋆ lkEnvSlots d.es d.slots ⋆
              lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) ⋆ F))
              m := sep_iff.mpr ⟨mI, mRest, hu0, hd0, hwmem,
                sep_iff.mpr ⟨mE, mF, hu1, hd1, hMemE, hFm⟩⟩
          unfold LkDecodeZoneData.mem at t; dsimp only [Rw, lkDecodeModel, lkDecodeRawSlack] at t ⊢
          fperm t
        · symm
          have hsep : ((lkEnvSlots d.es d.slots ⋆
              lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) ⋆
              (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆ F))
              mRest := by
            have t := sep_iff.mpr ⟨mE, mF, hu1, hd1, hMemE, hFm⟩; fperm t
          refine sep_disjoint_mem_ne hsep hEsMem fun _ hQ0 => ?_
          rcases hq with rfl | hqF
          · exact sep_mem_of_left hQ0 fun _ he => by
              unfold lkEnvFullMem lkEnvStructMem at he
              exact sep_mem_of_left (by fperm he : (cell64 q d.es ⋆ _) _)
                fun _ hc => cell64_mem_base hc
          · exact sep_mem_of_left (sep_cast hQ0 (sep_comm _ _)) hqF
    refine ⟨d.es, d.cap, d.len, d.tombs, d.qi, d.tl, d.ver, 0#64, d.upGen, Rw, ?_⟩
    rw [ite_eq_right hbad]
    refine ⟨w.regs, w.live, d.slots, oldAlloc, hPre.1, hPre.2.1, fun m1 _ hm1 => ?_,
      fun ne regs' newAlloc m1 _ hne0 _ hnaLe hnaAc hnaFit hneLiveNone hm1 => ?_⟩
    · refine hOom m1 ?_
      have hPack : (w.mem ⋆ (d.mem st envRaw ⋆ F)) m1 := by
        unfold LkDecodeEnvData.mem
        by_cases hes : d.es = 0#64
        · rw [ite_eq_left hes] at hm1 ⊢
          have hEm1 : (w.mem ⋆ (lkEnvFullMem envRaw 0#64 d.cap d.len d.tombs d.qi d.tl d.ver
              0#64 d.upGen ⋆ F)) m1 := by
            unfold LkDecodeZoneData.mem; rw [hes] at hm1; dsimp only [Rw] at hm1; fperm hm1
          have h0 := hEnv.2.1 hes
          exact sep_mono_r (fun _ h => sep_mono (fun _ h1 => ⟨h0.2.2.2.1, h0.2.2.2.2, h1⟩) h) hEm1
        · rw [ite_eq_right hes] at hm1 ⊢
          obtain ⟨_, _, _, _, _, htok, hsl, _, _, _, _, _, _⟩ := hEnv.2.2 hes
          have hoa : oldAlloc = allocCap (d.cap.toNat * 32) := by
            dsimp only [oldAlloc]; rw [ite_eq_right hes]
          rw [hoa] at hm1; rw [htok]
          unfold LkDecodeEnvData.mem at hEm; rw [ite_eq_right hes, htok] at hEm
          have hEm1 : (w.mem ⋆ ((lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver
              0#64 d.upGen ⋆ lkEnvSlots d.es d.slots ⋆
              lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) ⋆ F))
              m1 := by
            unfold LkDecodeZoneData.mem; dsimp only [Rw, lkDecodeModel, lkDecodeRawSlack] at hm1 ⊢
            fperm hm1
          exact sep_mono_r (fun _ h => sep_mono (fun _ h1 => ⟨hsl, hEm.2.1, h1⟩) h) hEm1
      have h2 : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ (d.mem st envRaw ⋆ F)) m1 :=
        sep_mono
          (fun _ hw => (⟨w, hrl, hnd, hrc, hw⟩ : lkDecodeModel.inv rt st (bagAdd d.bag roots) _))
          hPack
      fperm h2
    · let finalSlots :=
        if d.es = 0#64 then List.replicate newCap.toNat LkEnvSlot.empty
        else lkEnvRehashFold newCap (List.replicate newCap.toNat LkEnvSlot.empty) d.slots
      let finalLive :=
        if d.es = 0#64 then AllocMap.insert w.live ne newAlloc
        else (AllocMap.insert w.live ne newAlloc).erase d.es
      let raw' : RawMap :=
        if d.es = 0#64 then AllocMap.insert st.2 ne newAlloc
        else (AllocMap.insert st.2 ne newAlloc).erase d.es
      have hneNeEs : ne ≠ d.es := fun heq => by
        by_cases hes : d.es = 0#64
        · exact hne0 (heq.trans hes)
        · rcases hPre.1 with h0 | ⟨_, _, _, _, hlv⟩
          · exact hes h0
          · rw [← heq, hneLiveNone] at hlv; cases hlv
      have hneFinalLive : finalLive ne = some newAlloc := by
        dsimp only [finalLive]; by_cases hes : d.es = 0#64
        · rw [ite_eq_left hes, AllocMap.insert_self]
        · rw [ite_eq_right hes, AllocMap.erase_ne _ hneNeEs, AllocMap.insert_self]
      have hneRaw' : raw' ne = some newAlloc := by
        dsimp only [raw']; by_cases hes : d.es = 0#64
        · rw [ite_eq_left hes, AllocMap.insert_self]
        · rw [ite_eq_right hes, AllocMap.erase_ne _ hneNeEs, AllocMap.insert_self]
      have hneBounds : ne ≠ 0#64 ∧ ne.toNat % 16 = 0 ∧ 16 ≤ newAlloc ∧ newAlloc % 16 = 0 ∧
          ne.toNat + newAlloc < 2 ^ 64 := by
        obtain ⟨mMh, _, _, _, hMh, _⟩ := sep_iff.mp (by fperm hm1 :
          (MultiHeapInv rt regs' finalLive ⋆ _) m1)
        exact multiHeapInv_live_bounds hMh hneFinalLive
      have hneNotDom : ne ∉ w.addrs ∧ st.1 ne = none ∧ (0 < w.rm.delCap → ne ≠ w.rm.delStack) ∧
          (∀ q o lc, (st.1 q = some o ∨ LkHeapMap.empty q = some o) →
            o.pay.mpzBuf? = some (ne, lc) → False) := by
        have hnotIn : ¬ ∃ c, w.live ne = some c := by rw [hneLiveNone]; rintro ⟨_, h⟩; cases h
        have hnotRhs : ¬ (ne ∈ w.addrs ∨ ne ∈ ([] : List (BitVec 64)) ∨
            (0 < w.rm.delCap ∧ ne = w.rm.delStack) ∨ (∃ c, st.2 ne = some c) ∨
            (∃ c, AllocMap.empty ne = some c) ∨
            ∃ q o lc, (st.1 q = some o ∨ LkHeapMap.empty q = some o) ∧
              o.pay.mpzBuf? = some (ne, lc)) := fun h => hnotIn ((w.liveDom ne).mpr h)
        refine ⟨fun h => hnotRhs (Or.inl h), ?_,
          fun h1 h2 => hnotRhs (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))),
          fun q o lc hqo hmb =>
            hnotRhs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, o, lc, hqo, hmb⟩)))))⟩
        cases hH : st.1 ne with
        | none => rfl
        | some o => exact False.elim (hnotRhs (Or.inl ((w.domH ne).mp ⟨o, hH⟩)))
      have hesDisj : d.es ≠ 0#64 → st.1 d.es = none ∧ (0 < w.rm.delCap → d.es ≠ w.rm.delStack) ∧
          (∀ q o lc, (st.1 q = some o ∨ LkHeapMap.empty q = some o) →
            o.pay.mpzBuf? = some (d.es, lc) → False) ∧ d.es ∉ w.addrs := fun hes => by
        unfold LkDecodeEnvData.mem at hEm; rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hEm
        have ⟨h1, _, h3, h4⟩ := w.rawDisj d.es _ hEm.2.1.1
        refine ⟨h1, h3, h4, fun h => ?_⟩
        obtain ⟨o, ho⟩ := (w.domH d.es).mpr h; rw [h1] at ho; cases ho
      have hneRawNone : st.2 ne = none := by
        cases h : st.2 ne with
        | none => rfl
        | some c => have hlv := w.rawInLive ne c h; rw [hneLiveNone] at hlv; cases hlv
      let w' : LkDecodeZoneData rt st.1 LkHeapMap.empty [] raw' 0 AllocMap.empty :=
        { w with
          regs := regs', live := finalLive,
          capPos := fun hp => by
            obtain ⟨a, b, c, e, f⟩ := w.capPos hp
            refine ⟨a, ?_, c, e, f⟩
            dsimp only [finalLive]
            have hdsNeNe : w.rm.delStack ≠ ne := Ne.symm (hneNotDom.2.2.1 hp)
            by_cases hes : d.es = 0#64
            · rw [ite_eq_left hes, AllocMap.insert_ne _ hdsNeNe]; exact b
            · rw [ite_eq_right hes, AllocMap.erase_ne _ (Ne.symm ((hesDisj hes).2.1 hp)),
                AllocMap.insert_ne _ hdsNeNe]; exact b,
          rawInLive := fun q c hqc => by
            dsimp only [raw', finalLive] at hqc ⊢
            by_cases hes : d.es = 0#64
            · rw [ite_eq_left hes] at hqc ⊢
              by_cases hqn : q = ne
              · subst hqn; simp [AllocMap.insert] at hqc ⊢; exact hqc
              · rw [AllocMap.insert_ne _ hqn] at hqc ⊢; exact w.rawInLive q c hqc
            · rw [ite_eq_right hes] at hqc ⊢
              by_cases hqe : q = d.es
              · subst hqe; simp [AllocMap.erase] at hqc
              · rw [AllocMap.erase_ne _ hqe] at hqc ⊢
                by_cases hqn : q = ne
                · subst hqn; simp [AllocMap.insert] at hqc ⊢; exact hqc
                · rw [AllocMap.insert_ne _ hqn] at hqc ⊢; exact w.rawInLive q c hqc,
          popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
          rawDisj := fun q c hqc => by
            dsimp only [raw'] at hqc
            by_cases hqn : q = ne
            · subst hqn; exact ⟨hneNotDom.2.1, rfl, hneNotDom.2.2.1, hneNotDom.2.2.2⟩
            · by_cases hes : d.es = 0#64
              · rw [ite_eq_left hes, AllocMap.insert_ne _ hqn] at hqc; exact w.rawDisj q c hqc
              · rw [ite_eq_right hes] at hqc
                by_cases hqe : q = d.es
                · subst hqe; simp [AllocMap.erase] at hqc
                · rw [AllocMap.erase_ne _ hqe, AllocMap.insert_ne _ hqn] at hqc
                  exact w.rawDisj q c hqc,
          rawDisjPop := fun _ _ _ => rfl,
          objWf := fun q o hqo => by
            have hwf := w.objWf q o hqo
            have hqn : q ≠ ne := fun h => by
              subst h; rcases hqo with h1 | h2
              · rw [hneNotDom.2.1] at h1; cases h1
              · simp [LkHeapMap.empty] at h2
            have hLivePres : ∀ x c, x ≠ ne → (d.es ≠ 0#64 → x ≠ d.es) →
                w.live x = some c → finalLive x = some c := fun x c hxn hxe hlx => by
              dsimp only [finalLive]; by_cases hes : d.es = 0#64
              · rw [ite_eq_left hes, AllocMap.insert_ne _ hxn]; exact hlx
              · rw [ite_eq_right hes, AllocMap.erase_ne _ (hxe hes), AllocMap.insert_ne _ hxn]
                exact hlx
            have hqe : d.es ≠ 0#64 → q ≠ d.es := fun hes h => by
              subst h; rcases hqo with h1 | h2
              · rw [(hesDisj hes).1] at h1; cases h1
              · simp [LkHeapMap.empty] at h2
            refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
              hLivePres q o.cap hqn hqe hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1,
              fun mpD lc hmb => ?_⟩
            obtain ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2.2 mpD lc hmb
            exact ⟨a, b, hLivePres mpD lc (fun h => hneNotDom.2.2.2 q o lc hqo (h ▸ hmb))
              (fun hes h => (hesDisj hes).2.2.1 q o lc hqo (h ▸ hmb)) hl⟩,
          liveDom := fun q => by
            dsimp only [finalLive, raw']
            by_cases hqn : q = ne
            · rw [hqn]
              have h1 : ∃ c, (if d.es = 0#64 then AllocMap.insert w.live ne newAlloc
                  else (AllocMap.insert w.live ne newAlloc).erase d.es) ne = some c :=
                ⟨newAlloc, hneFinalLive⟩
              have h2 : ∃ c, (if d.es = 0#64 then AllocMap.insert st.2 ne newAlloc
                  else (AllocMap.insert st.2 ne newAlloc).erase d.es) ne = some c :=
                ⟨newAlloc, hneRaw'⟩
              simp [h1, h2]
            · by_cases hes : d.es = 0#64
              · simp only [ite_eq_left hes, AllocMap.insert_ne _ hqn, w.liveDom q]
              · rw [ite_eq_right hes, ite_eq_right hes]
                by_cases hqe : q = d.es
                · subst hqe
                  have hD := hesDisj hes
                  refine ⟨fun ⟨_, h⟩ => by simp [AllocMap.erase] at h, fun h => False.elim ?_⟩
                  rcases h with h1 | h2 | ⟨hp, h3⟩ | ⟨_, h4⟩ | ⟨_, h5⟩ | ⟨r, o, lc, hro, hmb⟩
                  · exact hD.2.2.2 h1
                  · cases h2
                  · exact hD.2.1 hp h3
                  · simp [AllocMap.erase] at h4
                  · simp [AllocMap.empty] at h5
                  · exact hD.2.2.1 r o lc hro hmb
                · simp only [AllocMap.erase_ne _ hqe, AllocMap.insert_ne _ hqn, w.liveDom q] }
      let st' : DecodeSt := (st.1, raw')
      let d' : LkDecodeEnvData :=
        { es := ne, cap := newCap, len := d.len, tombs := 0#64, qi := d.qi, tl := d.tl
        , ver := d.ver + 1#64, upGen := d.upGen, slots := finalSlots, tokEs := some newAlloc }
      have hBagEq : d'.bag = d.bag := by
        dsimp only [LkDecodeEnvData.bag, d', finalSlots]
        by_cases hes : d.es = 0#64
        · rw [ite_eq_left hes, (hEnv.2.1 hes).2.2.2.1]
          have go : ∀ n, bagOfEnvSlots (List.replicate n LkEnvSlot.empty) = bagEmpty := fun n => by
            induction n with
            | zero => rfl
            | succ k ih =>
              rw [List.replicate_succ]; dsimp only [bagOfEnvSlots, LkEnvSlot.empty]
              rw [ite_eq_right (by decide)]; exact ih
          exact go newCap.toNat
        · rw [ite_eq_right hes]
          have hcnt := (hEnv.2.2 hes).2.2.2.2.2.2.2.1
          exact lkEnvRehashFold_bag_eq hnc0 hncPow (by omega)
      have hSubSlots : ∀ s ∈ d'.slots, (s.state &&& 3#64) = 1#64 → s ∈ d.slots := by
        intro s hs hu; dsimp only [d', finalSlots] at hs
        by_cases hes : d.es = 0#64
        · rw [ite_eq_left hes, List.mem_replicate] at hs
          rw [hs.2] at hu; exact absurd hu (by decide)
        · rw [ite_eq_right hes] at hs
          have hcnt := (hEnv.2.2 hes).2.2.2.2.2.2.2.1
          exact ((lkEnvRehashFold_props hnc0 hncPow (by omega)).2.2.2 s).mp ⟨hs, hu⟩ |>.1
      have hEnv' : sfSafeEnvInv st' envRaw d' := by
        refine ⟨hEnv.1, fun h => absurd h hne0, fun _ => ?_⟩
        refine ⟨hncPos, hncPow, hncLt59, hnaAc ▸ hnaLe, hnaAc ▸ hnaFit,
          by dsimp only [d']; rw [hnaAc], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [d', finalSlots]; by_cases hes : d.es = 0#64
          · rw [ite_eq_left hes]; exact List.length_replicate
          · rw [ite_eq_right hes]
            exact (lkEnvRehashFold_props hnc0 hncPow (by
              have := (hEnv.2.2 hes).2.2.2.2.2.2.2.1; omega)).1
        · dsimp only [d', finalSlots]; by_cases hes : d.es = 0#64
          · rw [ite_eq_left hes, (hEnv.2.1 hes).2.1]
            have go : ∀ n, lkEnvCountUsed (List.replicate n LkEnvSlot.empty) = 0 := fun n => by
              induction n with
              | zero => rfl
              | succ k ih =>
                simp only [lkEnvCountUsed, List.replicate_succ, List.countP_cons, LkEnvSlot.empty]
                  at ih ⊢
                exact ih
            exact go newCap.toNat
          · rw [ite_eq_right hes]
            have hcnt := (hEnv.2.2 hes).2.2.2.2.2.2.2.1
            exact ((lkEnvRehashFold_props hnc0 hncPow (by omega)).2.1).trans hcnt
        · dsimp only [d', finalSlots]; by_cases hes : d.es = 0#64
          · rw [ite_eq_left hes]
            have go : ∀ n, lkEnvCountTombs (List.replicate n LkEnvSlot.empty) = 0 := fun n => by
              induction n with
              | zero => rfl
              | succ k ih =>
                simp only [lkEnvCountTombs, List.replicate_succ, List.countP_cons, LkEnvSlot.empty]
                  at ih ⊢
                exact ih
            exact go newCap.toNat
          · rw [ite_eq_right hes]; exact lkEnvRehashFold_tombs_zero
        · dsimp only [d', finalSlots]; by_cases hes : d.es = 0#64
          · rw [ite_eq_left hes]; exact lkEnvProbeWf_replicate_empty _
          · rw [ite_eq_right hes]
            exact (lkEnvRehashFold_props hnc0 hncPow (by
              have := (hEnv.2.2 hes).2.2.2.2.2.2.2.1; omega)).2.2.1
        · intro s hs hu
          have hmem := hSubSlots s hs hu
          by_cases hes : d.es = 0#64
          · rw [(hEnv.2.1 hes).2.2.2.1] at hmem; cases hmem
          · exact (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 s hmem hu
        · intro s hs hnu; dsimp only [d', finalSlots] at hs
          by_cases hes : d.es = 0#64
          · rw [ite_eq_left hes, List.mem_replicate] at hs; rw [hs.2]; rfl
          · rw [ite_eq_right hes] at hs; exact lkEnvRehashFold_unused_name_zero s hs hnu
        · dsimp only [d', finalSlots]; by_cases hes : d.es = 0#64
          · rw [ite_eq_left hes]; intro i _ hi _ hui
            rw [List.getElem_replicate] at hui; exact absurd hui (by decide)
          · rw [ite_eq_right hes]
            have h1 := hEnv.2.2 hes
            exact lkEnvRehashFold_keyUniq hnc0 hncPow (by have := h1.2.2.2.2.2.2.2.1; omega)
              h1.2.2.2.2.2.2.2.2.2.2.2.2
      have hpPres : LkDecodePreservesOn st st' (bagAdd d.bag roots)
          (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) := by
        refine ⟨fun _ _ _ h => h, fun q sz tk hq hl => ?_⟩
        have hqn : q ≠ ne := fun h => by
          have h1 := hl.1; rw [h, hneRawNone] at h1; cases h1
        refine ⟨?_, hl.2⟩
        dsimp only [st', raw']
        by_cases hes : d.es = 0#64
        · rw [ite_eq_left hes, AllocMap.insert_ne _ hqn]; exact hl.1
        · rw [ite_eq_right hes, AllocMap.erase_ne _ (hPre.2.2 q hq hes),
            AllocMap.insert_ne _ hqn]
          exact hl.1
      have hMem' : (lkDecodeModel.inv rt st' (bagAdd d'.bag roots) ⋆ d'.mem st' envRaw ⋆ F) m1 := by
        have hWmem1 : (w'.mem ⋆
            ((lkEnvFullMem envRaw ne newCap d.len 0#64 d.qi d.tl (d.ver + 1#64) 0#64 d.upGen ⋆
              lkEnvSlots ne finalSlots ⋆
              lkDecodeModel.rawSlack ne (newCap.toNat * 32) newAlloc) ⋆ F)) m1 := by
          unfold LkDecodeZoneData.mem; dsimp only [w', Rw, lkDecodeModel, lkDecodeRawSlack] at hm1 ⊢
          fperm hm1
        have hLenF : finalSlots.length = newCap.toNat := (hEnv'.2.2 hne0).2.2.2.2.2.2.1
        have hLiveNe : lkDecodeModel.rawLive st' ne (newCap.toNat * 32) newAlloc :=
          ⟨hneRaw', hne0, hnaLe, hneBounds.2.2.1, hneBounds.2.2.2.2⟩
        have hDmem : ∀ m0,
            (lkEnvFullMem envRaw ne newCap d.len 0#64 d.qi d.tl (d.ver + 1#64) 0#64 d.upGen ⋆
             lkEnvSlots ne finalSlots ⋆
             lkDecodeModel.rawSlack ne (newCap.toNat * 32) newAlloc) m0 →
            d'.mem st' envRaw m0 := fun _ hx => by
          unfold LkDecodeEnvData.mem; dsimp only [d']; rw [ite_eq_right hne0]
          exact ⟨hLenF, hLiveNe, hx⟩
        have h2 : (lkDecodeModel.inv rt st' (bagAdd d'.bag roots) ⋆ (d'.mem st' envRaw ⋆ F)) m1 :=
          sep_mono (fun _ hw => (⟨w', hBagEq ▸ hrl, hnd, hBagEq ▸ hrc, hw⟩ :
              lkDecodeModel.inv rt st' (bagAdd d'.bag roots) _))
            (sep_mono_r (fun _ h => sep_mono hDmem h) hWmem1)
        fperm h2
      exact hOk st' d' m1 rfl hne0 rfl rfl rfl rfl rfl rfl rfl hBagEq hSubSlots hpPres hEnv' hMem'

/-- **`lk_env_insert_slot` Total-Safety Step on `lkDecodeModel.inv` + `sfSafeEnvInv`:**
for a non-empty `sfSafeEnvInv` table (`d.es ≠ 0#64`) where `nm` is NOT already in `d.slots`,
inserts `(nmPtr, nm.hash, ciPtr, 1#64)` (calling `lk_inc` twice via `lkDecodeInv_inc_live`),
updating `d.bag` by `bagSingle nmPtr + bagSingle ciPtr` and preserving `sfSafeEnvInv` and
`LkDecodePreservesOn`! -/
theorem sfSafeEnv_insertSlot_step {rt envRaw nmPtr ciPtr : BitVec 64} {nm : LkName}
    {ci : LkConstInfo} {st : DecodeSt} {roots : Bag} {d : LkDecodeEnvData}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hEnv : sfSafeEnvInv st envRaw d) (hes : d.es ≠ 0#64)
    (hNm : LiveNameIn st.1 nmPtr nm) (hCi : LiveCInfoIn st.1 ciPtr ci) (hCiNm : ci.name = nm)
    (hNotIn : ∀ s ∈ d.slots, (s.state &&& 3#64) = 1#64 → ¬ LiveNameIn st.1 s.name nm)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ F) m)
    (hFail : Q (1#32, ()) m)
    (hOk : ∀ (st' : DecodeSt) (d' : LkDecodeEnvData) (m' : Mem 64),
      LkDecodePreservesOn st st' (bagAdd d.bag roots) (fun _ => True) →
      (st.1 ⊆_heap st'.1) →
      sfSafeEnvInv st' envRaw d' →
      (lkDecodeModel.inv rt st' (bagAdd d'.bag roots) ⋆ d'.mem st' envRaw ⋆ F) m' →
      Q (0#32, ()) m') :
    lkEnvInsertSlotSpec (envRaw, nmPtr, nm.hash, ciPtr, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hcapPos, hpow, hclt, hleAc, hfitAc, htok, hsl, hcnt, htombs, hpwf, hsnd, hunu, huniq⟩ :=
    hEnv.2.2 hes
  have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
  obtain ⟨mE, mRest, hu, hd, hEm, hRest⟩ := sep_iff.mp (by fperm hm :
    (d.mem st envRaw ⋆ (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ F)) m)
  unfold LkDecodeEnvData.mem at hEm; rw [ite_eq_right hes, htok] at hEm
  rcases hEm with ⟨_, hliveEs, hMemE⟩
  let Rslot := lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆
    lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ F
  have hmSlot : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
      lkEnvSlots d.es d.slots ⋆ Rslot) m := by
    have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, hRest⟩
    dsimp only [Rslot]; fperm t
  refine ⟨d.es, d.cap, d.len, d.tombs, d.qi, d.tl, d.ver, 0#64, d.upGen, d.slots, Rslot,
    hcapNe, hpow, hclt, hsl, hmSlot, ?_⟩
  cases hfi : lkEnvFindInsertSlot d.slots (d.cap - 1#64) (nm.hash &&& (d.cap - 1#64))
      d.cap d.cap d.cap.toNat with
  | none => exact hFail
  | some p =>
    rcases p with ⟨dst, reusedTomb⟩
    dsimp only
    obtain ⟨hdst, hnu, hsl', hcnt', hpwf', hmem'⟩ :=
      lkEnvFindInsertSlot_set_props hcapNe hpow hsl hpwf hfi (name := nmPtr) (cinfo := ciPtr)
    obtain ⟨hdst2, hTtrue, hTfalse, hBag'⟩ :=
      lkEnvFindInsertSlot_tombs_and_bag (name := nmPtr) (cinfo := ciPtr) hcapNe hpow hsl hfi
    have husedLt : d.len.toNat < d.cap.toNat := by
      have go : ∀ (xs : List LkEnvSlot) (i : Nat) (hi : i < xs.length),
          ((xs[i]'hi).state &&& 3#64) ≠ 1#64 → lkEnvCountUsed xs < xs.length := by
        intro xs; induction xs with
        | nil => intro _ hi; cases hi
        | cons x tl ih =>
          intro i hi hne; cases i with
          | zero =>
            simp only [List.getElem_cons_zero] at hne
            simp only [lkEnvCountUsed, List.countP_cons, beq_iff_eq, hne, ↓reduceIte,
              List.length_cons]
            have := List.countP_le_length
              (p := fun s : LkEnvSlot => (s.state &&& 3#64) == 1#64) (l := tl)
            omega
          | succ k =>
            have ih' := ih k (Nat.lt_of_succ_lt_succ hi) hne
            simp only [lkEnvCountUsed, List.countP_cons, List.length_cons] at ih' ⊢
            split <;> omega
      have h1 := go d.slots dst.toNat hdst hnu; omega
    let tombs' := if reusedTomb then d.tombs - 1#64 else d.tombs
    intro m0 hm0
    have hLiveNm : LkDecodeLiveAt st.1 nmPtr := lkDecodeDen_liveAt (v := .name nm) hNm
    refine lkDecodeInv_inc_live (rt := rt) (st := st) (roots := bagAdd d.bag roots)
      (R := lkEnvFullMem envRaw d.es d.cap d.len tombs' d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆ F)
      hLiveNm (by dsimp only [Rslot] at hm0; fperm hm0)
      fun st1 m1 hp1 hDen1 hle1 hm1 => ?_
    have hCi1 : LiveCInfoIn st1.1 ciPtr ci :=
      (hDen1 ciPtr (.cinfo ci) ⟨liveCInfoIn_ne_zero_e2 hCi, hCi⟩).2
    refine lkDecodeInv_inc_live (rt := rt) (st := st1)
      (roots := bagAdd (bagSingle nmPtr) (bagAdd d.bag roots))
      (R := lkEnvFullMem envRaw d.es d.cap d.len tombs' d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆ F)
      (lkDecodeDen_liveAt (v := .cinfo ci) hCi1) (by fperm hm1)
      fun st2 m2 hp2 hDen2 hle2 hm2 => ?_
    refine ⟨lkDecodeModel.inv rt st2
        (bagAdd (bagSingle ciPtr) (bagAdd (bagSingle nmPtr) (bagAdd d.bag roots))) ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆ F,
      by fperm hm2, fun m3 hm3 => ?_⟩
    let sNew : LkEnvSlot := ⟨nmPtr, nm.hash, ciPtr, 1#64⟩
    let slots' := d.slots.set dst.toNat sNew
    let d' : LkDecodeEnvData :=
      { es := d.es, cap := d.cap, len := d.len + 1#64, tombs := tombs'
      , qi := d.qi, tl := d.tl, ver := d.ver + 1#64, upGen := d.upGen
      , slots := slots', tokEs := some (allocCap (d.cap.toNat * 32)) }
    have hp02 : lkDecodeModel.PreservesRoots st st2 (bagAdd d.bag roots) :=
      hp1.trans (hp2.mono fun _ hq => bagAdd_pos_right hq)
    have hwf2 : LkHeapWf st2.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm3)).2.2.1
    have hBagEq : bagAdd (bagSingle ciPtr) (bagAdd (bagSingle nmPtr) (bagAdd d.bag roots)) =
        bagAdd d'.bag roots := by
      dsimp only [LkDecodeEnvData.bag, d', slots', sNew]; rw [hBag']
      funext q; dsimp only [bagAdd]; omega
    have hNm2 : LiveNameIn st2.1 nmPtr nm :=
      (hDen2 nmPtr (.name nm) (hDen1 nmPtr (.name nm) ⟨liveNameIn_ne_zero_e2 hNm, hNm⟩)).2
    have hCi2 : LiveCInfoIn st2.1 ciPtr ci :=
      (hDen2 ciPtr (.cinfo ci) ⟨liveCInfoIn_ne_zero_e2 hCi1, hCi1⟩).2
    have hlen1 : (d.len + 1#64).toNat = d.len.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have htombs' : lkEnvCountTombs slots' = tombs'.toNat := by
      dsimp only [tombs', slots', sNew]; cases hr : reusedTomb
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hTfalse hr).2.trans htombs
      · simp only [↓reduceIte]; have ⟨_, hposT, hct'⟩ := hTtrue hr
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          change 1 ≤ d.tombs.toNat; omega)), show (1#64 : BitVec 64).toNat = 1 from rfl]
        omega
    have hsnd' : ∀ s ∈ slots', (s.state &&& 3#64) = 1#64 →
        ∃ (nm0 : LkName) (ci0 : LkConstInfo),
          LiveNameIn st2.1 s.name nm0 ∧ s.hash = nm0.hash ∧
          LiveCInfoIn st2.1 s.cinfo ci0 ∧ ci0.name = nm0 := by
      intro s hs hu
      rcases (hmem' s).mp ⟨hs, hu⟩ with rfl | ⟨hs0, hu0⟩
      · exact ⟨nm, ci, hNm2, rfl, hCi2, hCiNm⟩
      · obtain ⟨nm0, ci0, hn0, hh0, hc0, hcn0⟩ := hsnd s hs0 hu0
        have hn2 := (hDen2 s.name (.name nm0) (hDen1 s.name (.name nm0)
          ⟨liveNameIn_ne_zero_e2 hn0, hn0⟩)).2
        have hc2 := (hDen2 s.cinfo (.cinfo ci0) (hDen1 s.cinfo (.cinfo ci0)
          ⟨liveCInfoIn_ne_zero_e2 hc0, hc0⟩)).2
        exact ⟨nm0, ci0, hn2, hh0, hc2, hcn0⟩
    have hunu' : ∀ s ∈ slots', (s.state &&& 3#64) ≠ 1#64 → s.name = 0#64 := by
      intro s hs hnu'
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
      rw [List.length_set] at hj
      by_cases hjd : j = dst.toNat
      · subst hjd; rw [List.getElem_set_self] at hnu'
        exact absurd (show (1#64 &&& 3#64 : BitVec 64) = 1#64 by decide) hnu'
      · rw [List.getElem_set_ne (Ne.symm hjd)] at hnu' ⊢
        exact hunu (d.slots[j]'hj) (List.getElem_mem hj) hnu'
    have huniq' : ∀ (i j : Nat) (hi : i < slots'.length) (hj : j < slots'.length),
        ((slots'[i]'hi).state &&& 3#64) = 1#64 → ((slots'[j]'hj).state &&& 3#64) = 1#64 →
        ∀ nm0, LiveNameIn st2.1 (slots'[i]'hi).name nm0 →
          LiveNameIn st2.1 (slots'[j]'hj).name nm0 → i = j := by
      have hEnv2 := sfSafeEnvInv_preserve hEnv
        (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
          (hp02.mono fun _ hq => bagAdd_pos_left hq)) hwf2
      have hNotIn2 : ∀ s ∈ d.slots, (s.state &&& 3#64) = 1#64 → ¬ LiveNameIn st2.1 s.name nm := by
        intro s hs hu hns2
        obtain ⟨nm0, _, hn0, _, _, _⟩ := hsnd s hs hu
        have hn2 := (hDen2 s.name (.name nm0) (hDen1 s.name (.name nm0)
          ⟨liveNameIn_ne_zero_e2 hn0, hn0⟩)).2
        have heq := liveNameIn_func hwf2 hn2 hns2
        subst heq; exact hNotIn s hs hu hn0
      intro i j hi hj hui huj nm0 hni hnj
      have hi0 : i < d.slots.length := by simpa [slots'] using hi
      have hj0 : j < d.slots.length := by simpa [slots'] using hj
      by_cases hid : i = dst.toNat <;> by_cases hjd : j = dst.toNat
      · omega
      · subst hid; simp only [slots', List.getElem_set_self, sNew] at hni
        simp only [slots', List.getElem_set_ne (Ne.symm hjd)] at huj hnj
        have heq := liveNameIn_func hwf2 hNm2 hni; subst heq
        exact False.elim (hNotIn2 (d.slots[j]'hj0) (List.getElem_mem hj0) huj hnj)
      · subst hjd; simp only [slots', List.getElem_set_self, sNew] at hnj
        simp only [slots', List.getElem_set_ne (Ne.symm hid)] at hui hni
        have heq := liveNameIn_func hwf2 hNm2 hnj; subst heq
        exact False.elim (hNotIn2 (d.slots[i]'hi0) (List.getElem_mem hi0) hui hni)
      · simp only [slots', List.getElem_set_ne (Ne.symm hid)] at hui hni
        simp only [slots', List.getElem_set_ne (Ne.symm hjd)] at huj hnj
        exact (hEnv2.2.2 hes).2.2.2.2.2.2.2.2.2.2.2.2 i j hi0 hj0 hui huj nm0 hni hnj
    have hEnv' : sfSafeEnvInv st2 envRaw d' :=
      ⟨hEnv.1, fun h => absurd h hes, fun _ =>
        ⟨hcapPos, hpow, hclt, hleAc, hfitAc, rfl, hsl'.trans hsl,
         by rw [hcnt', hcnt, hlen1], htombs', hpwf', hsnd', hunu', huniq'⟩⟩
    have hMem' : (lkDecodeModel.inv rt st2 (bagAdd d'.bag roots) ⋆ d'.mem st2 envRaw ⋆ F) m3 := by
      rw [hBagEq] at hm3
      have hDmem : ∀ mX,
          (lkEnvFullMem envRaw d.es d.cap (d.len + 1#64) tombs' d.qi d.tl (d.ver + 1#64)
            0#64 d.upGen ⋆ lkEnvSlots d.es slots' ⋆
           lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) mX →
          d'.mem st2 envRaw mX := fun _ hx => by
        unfold LkDecodeEnvData.mem; dsimp only [d']; rw [ite_eq_right hes]
        exact ⟨hsl'.trans hsl, hp02.2 d.es _ _ hliveEs, hx⟩
      have h2 := sep_mono (P := lkEnvFullMem envRaw d.es d.cap (d.len + 1#64) tombs' d.qi d.tl
          (d.ver + 1#64) 0#64 d.upGen ⋆ lkEnvSlots d.es slots' ⋆
          lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)))
        hDmem (by fperm hm3)
      fperm h2
    exact hOk st2 d' m3 (LkDecodePreservesOn.of_preservesRoots hp02) (hle1.trans hle2) hEnv' hMem'

/-- **`lk_env_add_const` (`lk_sf_env_insert_core_local(..., 0#32)`) Total-Safety Step:**
handles ALL outcomes (`0#32` inserted, `1#32` OOM, `2#32` duplicate, `3#32` invalid) on ANY
`sfSafeEnvInv` table and ANY live `LkConstInfo`, preserving `lkDecodeModel.inv`, `sfSafeEnvInv`,
and `LkDecodePreservesOn`! -/
theorem sfSafeEnv_addConst_step {rt pool envRaw ciPtr : BitVec 64} {ci : LkConstInfo}
    {st : DecodeSt} {roots : Bag} {d : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hEnv : sfSafeEnvInv st envRaw d)
    (hCi : LiveCInfoIn st.1 ciPtr ci)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ F) m)
    (hPost : ∀ (rc : BitVec 32) (st' : DecodeSt) (d' : LkDecodeEnvData) (m' : Mem 64),
      LkDecodePreservesReach st st' roots (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw d' →
      (lkDecodeModel.inv rt st' (bagAdd d'.bag roots) ⋆ d'.mem st' envRaw ⋆ F) m' →
      Q (rc, ()) m') :
    lkSfEnvAddConstLocalSpec (rt, pool, envRaw, ciPtr, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfEnvAddConstLocalSpec, lkSfEnvInsertCoreLocalSpec]
  have hCiParts : ciPtr ≠ 0#64 ∧ isTaggedScalar ciPtr = false ∧
      ∃ (kind : BitVec 32) (nmPtr : BitVec 64),
        kind.toNat ≤ 7 ∧ LiveNameIn st.1 nmPtr ci.name ∧
        (∀ (Q1 : Post [i32]), Q1 (kind, ()) m → lkCinfoKindSpec (ciPtr, ()) m Q1
          (fun _ _ _ _ => False)) ∧
        (∀ (Q2 : Post [i64]), Q2 (nmPtr, ()) m → lkCinfoCValFieldSpec 0 (ciPtr, ()) m Q2
          (fun _ _ _ _ => False)) := by
    have hCiSep : ∀ {tag : Nat} {valP : BitVec 64} {cv : LkConstantVal},
        LkTwoZoneCtor st.1 LkPersistMap.empty ciPtr tag [valP] [] →
        tag ≤ 7 →
        (∃ (cvP : BitVec 64) (vs : List (BitVec 64)) (sc : List UInt8),
          LkTwoZoneCtor st.1 LkPersistMap.empty valP 0 (cvP :: vs) sc ∧
          cv.Realizes st.1 LkPersistMap.empty cvP) →
        ciPtr ≠ 0#64 ∧ isTaggedScalar ciPtr = false ∧
        ∃ (kind : BitVec 32) (nmPtr : BitVec 64),
          kind.toNat ≤ 7 ∧ LiveNameIn st.1 nmPtr cv.name ∧
          (∀ Q1, Q1 (kind, ()) m → lkCinfoKindSpec (ciPtr, ()) m Q1 (fun _ _ _ _ => False)) ∧
          (∀ Q2, Q2 (nmPtr, ()) m → lkCinfoCValFieldSpec 0 (ciPtr, ()) m Q2
            (fun _ _ _ _ => False)) := by
      intro tag valP cv hciC htagLe ⟨cvP, vs, sc, hvalC, hcvR⟩
      rcases cv with ⟨nm, lps, ty⟩
      rcases hcvR with ⟨nmP, lpP, tyP, hcvC, hnmL, _, _⟩
      rcases hciC with ⟨hciNe, hciNs, ⟨oCi, hoCi, htagCi, _, hpayCi⟩ | ⟨_, hp, _⟩⟩
      · rcases hvalC with ⟨_, _, ⟨oV, hoV, _, _, hpayV⟩ | ⟨_, hp, _⟩⟩
        · rcases hcvC with ⟨_, _, ⟨oCv, hoCv, _, _, hpayCv⟩ | ⟨_, hp, _⟩⟩
          · obtain ⟨F1, hF1⟩ := lkDecodeInv_obj_sep_e2 (by fperm hm) hoCi
            obtain ⟨F2, hF2⟩ := lkDecodeInv_obj_sep_e2 (by fperm hm) hoV
            obtain ⟨F3, hF3⟩ := lkDecodeInv_obj_sep_e2 (by fperm hm) hoCv
            dsimp only [LkHeapObj.atPtr] at hF1 hF2 hF3
            rw [hpayCi] at hF1; rw [hpayV] at hF2; rw [hpayCv] at hF3
            dsimp only [LkObjPayload.atPtr] at hF1 hF2 hF3
            rw [array64_cons] at hF1 hF2 hF3
            have htk : oCi.hdr.tag.setWidth 32 = BitVec.ofNat 32 tag := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_setWidth, htagCi, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)]
            refine ⟨hciNe, hciNs, oCi.hdr.tag.setWidth 32, nmP,
              by rw [htk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact htagLe,
              hnmL, fun Q1 hQ1 => ?_, fun Q2 hQ2 => ?_⟩
            · dsimp only [lkCinfoKindSpec, lkObjTagSpec]; rw [ite_eq_right (by rw [hciNs]; decide)]
              exact ⟨oCi.hdr, _, by fperm hF1, hQ1⟩
            · refine ⟨valP, cvP, nmP, _, _, _, by fperm hF1, by fperm hF2, by fperm hF3, hQ2⟩
          · cases hp
        · cases hp
      · cases hp
    cases ci with
    | axInfo av =>
      rcases av with ⟨cv, iu⟩; rcases hCi with ⟨vp, hc, cp, hvc, hcv⟩
      exact hCiSep hc (by decide) ⟨cp, [], _, hvc, hcv⟩
    | defnInfo dv =>
      rcases dv with ⟨cv, v, h, s, a⟩; rcases hCi with ⟨vp, hc, cp, vp1, hp1, ap1, hvc, hcv, _⟩
      exact hCiSep hc (by decide) ⟨cp, [vp1, hp1, ap1], _, hvc, hcv⟩
    | thmInfo tv =>
      rcases tv with ⟨cv, v, a⟩; rcases hCi with ⟨vp, hc, cp, vp1, ap1, hvc, hcv, _⟩
      exact hCiSep hc (by decide) ⟨cp, [vp1, ap1], _, hvc, hcv⟩
    | opaqueInfo ov =>
      rcases ov with ⟨cv, v, iu, a⟩; rcases hCi with ⟨vp, hc, cp, vp1, ap1, hvc, hcv, _⟩
      exact hCiSep hc (by decide) ⟨cp, [vp1, ap1], _, hvc, hcv⟩
    | quotInfo qv =>
      rcases qv with ⟨cv, k⟩; rcases hCi with ⟨vp, hc, cp, hvc, hcv⟩
      exact hCiSep hc (by decide) ⟨cp, [], _, hvc, hcv⟩
    | inductInfo iv =>
      rcases iv with ⟨cv, np, ni, a, ct, nrec, nu, nr, nn, nni, nref, npr, nhp, nhe⟩
      rcases hCi with ⟨vp, hc, _, cp, npp, nip, ap, ctp, nnp, hvc, hcv, _⟩
      exact hCiSep hc (by decide) ⟨cp, [npp, nip, ap, ctp, nnp], _, hvc, hcv⟩
    | ctorInfo cv0 =>
      rcases cv0 with ⟨cv, ind, cidx, np, nf, iu⟩
      rcases hCi with ⟨vp, hc, cp, ip, cip, npp, nfp, hvc, hcv, _⟩
      exact hCiSep hc (by decide) ⟨cp, [ip, cip, npp, nfp], _, hvc, hcv⟩
    | recInfo rv =>
      rcases rv with ⟨cv, a, np, ni, nmot, nmin, rs, k, iu⟩
      rcases hCi with ⟨vp, hc, cp, ap, npp, nip, nmp, nmip, rsp, hvc, hcv, _⟩
      exact hCiSep hc (by decide) ⟨cp, [ap, npp, nip, nmp, nmip, rsp], _, hvc, hcv⟩
  obtain ⟨hciNe, hciNs, kind, nmPtr, hkindLe, hNmL, hKindSpec, hNmSpec⟩ := hCiParts
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨hEnv.1,
    not_or.mpr ⟨hciNe, by rw [hciNs]; decide⟩⟩⟩)]
  refine hKindSpec _ ?_
  rw [ite_eq_right (by omega : ¬ kind.toNat > 7)]
  refine hNmSpec _ ?_
  have hNmUp := lkDecodeInv_liveName_to_upNameAt (by fperm hm) hNmL
  rw [ite_eq_right hNmUp.ne_zero]
  have hAfter : (∀ s ∈ d.slots, (s.state &&& 3#64) = 1#64 → ¬ LiveNameIn st.1 s.name ci.name) →
      lkSfEnvInsertAfterLocalSpec rt envRaw ciPtr nmPtr ci.name.hash 0#32 d.cap d.len d.tombs m Q :=
    fun hNotIn => by
      have hDoRehash : ∀ (newCap : BitVec 64),
          lkCps lkEnvRehashSpec (rt, envRaw, newCap, ()) (fun (ok, ()) m2 =>
            if ok = 0#64 then Q (1#32, ()) m2
            else lkSfEnvInsertSlotWrap envRaw ciPtr nmPtr ci.name.hash 0#32 m2 Q) m := fun newCap =>
        sfSafeEnv_rehash_step hEnv hm
          (fun m1 hm1 => by
            dsimp only; rw [ite_eq_left rfl]
            exact hPost 1#32 st d m1 (LkDecodePreservesReach.refl _ _ _) hEnv hm1)
          (fun st1 d1 m1 hH1 hes1 _ _ _ _ _ _ _ hbag1 hsub1 hp1 hEnv1 hm1 => by
            dsimp only; rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
            dsimp only [lkSfEnvInsertSlotWrap]; rw [ite_eq_left rfl]
            have hNotIn1 : ∀ s ∈ d1.slots, (s.state &&& 3#64) = 1#64 →
                ¬ LiveNameIn st1.1 s.name ci.name := fun s hs hu =>
              hH1 ▸ hNotIn s (hsub1 s hs hu) hu
            refine sfSafeEnv_insertSlot_step hEnv1 hes1 (hH1 ▸ hNmL) (hH1 ▸ hCi) rfl hNotIn1 hm1
              (hPost 1#32 st1 d1 m1
                ⟨hp1.mono (fun _ hq => bagAdd_pos_right hq) (fun _ h => h),
                 by rw [hH1]; exact LkHeapLeOn.refl _ _⟩ hEnv1 hm1)
              fun st2 d2 m2 hp2 hle2 hEnv2 hm2 =>
                hPost 0#32 st2 d2 m2
                  ⟨(hp1.mono (fun _ hq => bagAdd_pos_right hq) (fun _ h => h)).trans
                    (hp2.mono (fun _ hq => bagAdd_pos_right hq) (fun _ _ => trivial)),
                   fun p o _ ho => hle2 p o trivial (hH1 ▸ ho)⟩
                  hEnv2 hm2)
      dsimp only [lkSfEnvInsertAfterLocalSpec]
      by_cases hc0 : d.cap = 0#64
      · rw [ite_eq_left hc0]; exact hDoRehash 16#64
      · rw [ite_eq_right hc0]
        by_cases hre : (d.cap * 3#64).ult ((d.len + d.tombs + 1#64) * 4#64) = true
        · rw [ite_eq_left hre]; exact hDoRehash _
        · rw [ite_eq_right hre]
          dsimp only [lkSfEnvInsertSlotWrap]; rw [ite_eq_left rfl]
          have hesNe : d.es ≠ 0#64 := fun h => hc0 (hEnv.2.1 h).1
          exact sfSafeEnv_insertSlot_step hEnv hesNe hNmL hCi rfl hNotIn hm
            (hPost 1#32 st d m (LkDecodePreservesReach.refl _ _ _) hEnv hm)
            fun st2 d2 m2 hp2 hle2 hEnv2 hm2 =>
              hPost 0#32 st2 d2 m2
                ⟨hp2.mono (fun _ hq => bagAdd_pos_right hq) (fun _ _ => trivial),
                 fun p o _ ho => hle2 p o trivial ho⟩
                hEnv2 hm2
  obtain ⟨mE, mRest, hu, hd, hEm, hRest⟩ := sep_iff.mp (by fperm hm :
    (d.mem st envRaw ⋆ (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ F)) m)
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have h0 := hEnv.2.1 hes
    have hM0 : (lkEnvFullMem envRaw 0#64 d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        Eq mRest) m := sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩
    refine ⟨ci.name, hNmUp, d.es, d.cap, d.len, d.tombs, d.qi, d.tl, d.ver, 0#64, d.upGen,
      d.slots, Eq mRest, ?_, ?_⟩
    · rw [ite_eq_right (fun h => h.2 hes), hes]; exact hM0
    · rw [ite_eq_right (fun h => h.2 hes)]
      exact hAfter fun s hs => by rw [h0.2.2.2.1] at hs; cases hs
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, hpow, hclt, _, _, htok, hsl, _, _, hpwf, hsnd, _, _⟩ := hEnv.2.2 hes
    rw [htok] at hEm; rcases hEm with ⟨_, _, hMemE⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    have hAll : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆
        (lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆ Eq mRest))
        m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, rfl⟩; fperm t
    obtain ⟨kns, hMeta, hknsLive⟩ := sfSafeEnvInv_to_slotsMeta (by fperm hm) hEnv hes
    have hwfH : LkHeapWf st.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm)).2.2.1
    refine ⟨ci.name, hNmUp, d.es, d.cap, d.len, d.tombs, d.qi, d.tl, d.ver, 0#64, d.upGen,
      d.slots, lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆
        Eq mRest, ?_, ?_⟩
    · rw [ite_eq_left ⟨hcapNe, hes⟩]; exact hAll
    · rw [ite_eq_left ⟨hcapNe, hes⟩]
      refine ⟨kns, hpow, hclt, hsl, hMeta, ?_⟩
      cases hfs : lkEnvFindSlot d.slots kns ci.name.hash ci.name (d.cap - 1#64)
          (ci.name.hash &&& (d.cap - 1#64)) d.cap.toNat with
      | some j =>
        dsimp only; rw [ite_eq_left rfl]
        exact hPost 2#32 st d m (LkDecodePreservesReach.refl _ _ _) hEnv hm
      | none =>
        dsimp only
        refine hAfter (lkEnvFindSlot_none_not_in hcapNe hpow hsl hpwf
          (fun s hs hu => let ⟨nm0, _, hn0, hh0, _, _⟩ := hsnd s hs hu; ⟨nm0, hn0, hh0⟩)
          (fun i hi hu =>
            let ⟨nm0, hk0, _, _⟩ := hMeta i hi hu
            ⟨nm0, hk0, hknsLive i hi hu nm0 hk0⟩) hwfH hfs)

/-- **`lk_env_erase` (`lkEnvEraseExtSpec`) Total-Safety Step on `lkDecodeModel.inv` +
`sfSafeEnvInv`:**
handles BOTH not-found (`0#32`, no-op) AND found (`1#32`, tombstoned slot + freeing `lk_dec` of old
`(name, cinfo)` via `lkDecObjSpec lkDecodeModel`), preserving `lkDecodeModel.inv`, `sfSafeEnvInv`,
and `LkDecodePreservesOn`! -/
theorem sfSafeEnv_erase_step {rt pool envRaw nmPtr : BitVec 64} {nm : LkName}
    {st : DecodeSt} {roots : Bag} {d : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]}
    (hEnv : sfSafeEnvInv st envRaw d) (hNm : LiveNameIn st.1 nmPtr nm)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ F) m)
    (hPost : ∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (d' : LkDecodeEnvData) (m' : Mem 64),
      LkDecodePreservesReach st st' roots (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw d' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd d'.bag roots)) ⋆ d'.mem st' envRaw ⋆ F) m' →
      Q (rc, ()) m') :
    lkEnvEraseExtSpec (rt, pool, envRaw, nmPtr, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkEnvEraseExtSpec]
  have hNmUp := lkDecodeInv_liveName_to_upNameAt (by fperm hm) hNm
  rw [ite_eq_right (not_or.mpr ⟨hEnv.1, hNmUp.ne_zero⟩)]
  obtain ⟨mE, mRest, hu, hd, hEm, hRest⟩ := sep_iff.mp (by fperm hm :
    (d.mem st envRaw ⋆ (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ F)) m)
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    refine ⟨0#64, d.cap, d.len, d.tombs, d.qi, d.tl, d.ver, 0#64, d.upGen, Eq mRest, ?_⟩
    rw [ite_eq_left (Or.inr rfl)]
    exact ⟨sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩,
      hPost 0#32 st bagEmpty d m (LkDecodePreservesReach.refl _ _ _) hEnv
        (by rw [bagAdd_empty_left]; exact hm)⟩
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, hpow, hclt, hleAc, hfitAc, htok, hsl, hcnt, htombs, hpwf, hsnd, hunu, huniq⟩ :=
      hEnv.2.2 hes
    rw [htok] at hEm; rcases hEm with ⟨_, hliveEs, hMemE⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    obtain ⟨kns, hMeta, _⟩ := sfSafeEnvInv_to_slotsMeta (by fperm hm) hEnv hes
    let Rsl := lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆
      lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ F
    have hAll : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆ Rsl) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, hRest⟩
      dsimp only [Rsl]; fperm t
    refine ⟨d.es, d.cap, d.len, d.tombs, d.qi, d.tl, d.ver, 0#64, d.upGen, Rsl, ?_⟩
    rw [ite_eq_right (not_or.mpr ⟨hcapNe, hes⟩)]
    refine ⟨d.slots, kns, nm, hpow, hclt, hsl, hAll, hNmUp, hMeta, ?_⟩
    cases hfs : lkEnvFindSlot d.slots kns nm.hash nm (d.cap - 1#64)
        (nm.hash &&& (d.cap - 1#64)) d.cap.toNat with
    | none =>
      exact hPost 0#32 st bagEmpty d m (LkDecodePreservesReach.refl _ _ _) hEnv
        (by rw [bagAdd_empty_left]; exact hm)
    | some j =>
      dsimp only
      have hHit : ∃ hj : j < d.slots.length, ((d.slots[j]'hj).state &&& 3#64) = 1#64 := by
        have go : ∀ (fuel : Nat) (idx : BitVec 64),
            lkEnvFindSlot d.slots kns nm.hash nm (d.cap - 1#64) idx fuel = some j →
            ∃ hj : j < d.slots.length, ((d.slots[j]'hj).state &&& 3#64) = 1#64 := by
          intro fuel; induction fuel with
          | zero => intro _ h; cases h
          | succ f ih =>
            intro idx h; dsimp only [lkEnvFindSlot] at h
            cases hget : d.slots[idx.toNat]? with
            | none => rw [hget] at h; cases h
            | some cur =>
              rw [hget] at h; dsimp only at h
              by_cases h0 : (cur.state &&& 3#64) = 0#64
              · rw [ite_eq_left h0] at h; cases h
              · rw [ite_eq_right h0] at h
                by_cases h1 : (cur.state &&& 3#64) = 1#64 ∧ cur.hash = nm.hash ∧
                    kns idx.toNat = some nm
                · rw [ite_eq_left h1] at h; cases Option.some.inj h
                  have hi : idx.toNat < d.slots.length := by
                    cases Nat.lt_or_ge idx.toNat d.slots.length with
                    | inl hlt => exact hlt
                    | inr hge => rw [List.getElem?_eq_none hge] at hget; cases hget
                  have heq : d.slots[idx.toNat]'hi = cur := by
                    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hget; exact hget
                  exact ⟨hi, heq ▸ h1.1⟩
                · rw [ite_eq_right h1] at h; exact ih _ h
        exact go d.cap.toNat (nm.hash &&& (d.cap - 1#64)) hfs
      obtain ⟨hj, hju⟩ := hHit
      have hgetBang : d.slots[j]! = d.slots[j]'hj := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
      rw [hgetBang]
      obtain ⟨hsl', hposU, hcu', hct', hpwf', hbagEq⟩ := lkEnvEraseSlot_props hj hju hpwf
      let qi' :=
        if ((d.slots[j]'hj).state &&& 0x0000000100000000#64) ≠ 0#64 then d.qi &&& 1#32
        else d.qi &&& 0x101#32
      let slots' := d.slots.set j LkEnvSlot.tomb
      let d' : LkDecodeEnvData :=
        { es := d.es, cap := d.cap, len := d.len - 1#64, tombs := d.tombs + 1#64
        , qi := qi', tl := d.tl, ver := d.ver + 1#64, upGen := d.upGen
        , slots := slots', tokEs := some (allocCap (d.cap.toNat * 32)) }
      have hSumLe : d.len.toNat + d.tombs.toNat ≤ d.cap.toNat := by
        have := lkEnvCountUsed_add_tombs_le d.slots; omega
      have hLenSub : (d.len - 1#64).toNat = d.len.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ d.len.toNat; omega)),
          show (1#64 : BitVec 64).toNat = 1 from rfl]
      have hTombsAdd : (d.tombs + 1#64).toNat = d.tombs.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      intro m1 hm1
      have hBagSplit : bagAdd d.bag roots =
          bagAdd (bagSingle (d.slots[j]'hj).name)
            (bagAdd (bagSingle (d.slots[j]'hj).cinfo) (bagAdd d'.bag roots)) := by
        dsimp only [LkDecodeEnvData.bag, d', slots']; rw [hbagEq]
        funext q; dsimp only [bagAdd]; omega
      let Fenv1 := lkEnvFullMem envRaw d.es d.cap (d.len - 1#64) (d.tombs + 1#64) qi' d.tl
          (d.ver + 1#64) 0#64 d.upGen ⋆ lkEnvSlots d.es slots' ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆ F
      have hm1a : (lkDecodeModel.inv rt st
            (bagAdd (bagSingle (d.slots[j]'hj).name)
              (bagAdd (bagSingle (d.slots[j]'hj).cinfo) (bagAdd d'.bag roots))) ⋆ Fenv1) m1 := by
        rw [← hBagSplit]; dsimp only [Rsl, Fenv1, slots'] at hm1 ⊢; fperm hm1
      refine ⟨st, bagAdd (bagSingle (d.slots[j]'hj).cinfo) (bagAdd d'.bag roots), Fenv1,
        hm1a, fun _ st1 ex1 m2 hp1 hle1 hm2 => ?_⟩
      have hBag2 : bagAdd ex1 (bagAdd (bagSingle (d.slots[j]'hj).cinfo) (bagAdd d'.bag roots)) =
          bagAdd (bagSingle (d.slots[j]'hj).cinfo) (bagAdd ex1 (bagAdd d'.bag roots)) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hBag2] at hm2
      refine ⟨st1, bagAdd ex1 (bagAdd d'.bag roots), Fenv1, hm2,
        fun _ st2 ex2 m3 hp2 hle2 hm3 => ?_⟩
      have hp02All : lkDecodeModel.PreservesRoots st st2 (bagAdd d'.bag roots) :=
        (hp1.mono fun _ hq => bagAdd_pos_right hq).trans
          (hp2.mono fun _ hq => bagAdd_pos_right hq)
      have hwf2 : LkHeapWf st2.1 := (lkDecodeInv_to_twoZoneExt_rc hm3).2.2.1
      have hEnv'1 : sfSafeEnvInv st envRaw d' := by
        refine ⟨hEnv.1, fun h => absurd h hes, fun _ =>
          ⟨hcapPos, hpow, hclt, hleAc, hfitAc, rfl, hsl'.trans hsl,
           by rw [hcu', hcnt, hLenSub], by rw [hct', htombs, hTombsAdd], hpwf', ?_, ?_, ?_⟩⟩
        · intro s hs hu
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
          rw [List.length_set] at hk
          by_cases hkj : k = j
          · subst hkj; rw [List.getElem_set_self] at hu
            simp only [LkEnvSlot.tomb] at hu; exact absurd hu (by decide)
          · rw [List.getElem_set_ne (Ne.symm hkj)] at hu ⊢
            exact hsnd (d.slots[k]'hk) (List.getElem_mem hk) hu
        · intro s hs hnu
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
          rw [List.length_set] at hk
          by_cases hkj : k = j
          · subst hkj; rw [List.getElem_set_self]; rfl
          · rw [List.getElem_set_ne (Ne.symm hkj)] at hnu ⊢
            exact hunu (d.slots[k]'hk) (List.getElem_mem hk) hnu
        · intro i k hi hk hui huk nm0 hni hnk
          have hi0 : i < d.slots.length := by simpa [d', slots'] using hi
          have hk0 : k < d.slots.length := by simpa [d', slots'] using hk
          have hij : i ≠ j := fun h => by
            subst h; simp only [d', slots', List.getElem_set_self, LkEnvSlot.tomb] at hui
            exact absurd hui (by decide)
          have hkj : k ≠ j := fun h => by
            subst h; simp only [d', slots', List.getElem_set_self, LkEnvSlot.tomb] at huk
            exact absurd huk (by decide)
          simp only [d', slots', List.getElem_set_ne (Ne.symm hij)] at hui hni
          simp only [d', slots', List.getElem_set_ne (Ne.symm hkj)] at huk hnk
          exact huniq i k hi0 hk0 hui huk nm0 hni hnk
      have hEnv2 : sfSafeEnvInv st2 envRaw d' :=
        sfSafeEnvInv_preserve hEnv'1
          (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
            (hp02All.mono fun _ hq => bagAdd_pos_left hq)) hwf2
      have hBag3 : bagAdd ex2 (bagAdd ex1 (bagAdd d'.bag roots)) =
          bagAdd (bagAdd ex2 ex1) (bagAdd d'.bag roots) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hBag3] at hm3
      have hDmem2 : ∀ mX,
          (lkEnvFullMem envRaw d.es d.cap (d.len - 1#64) (d.tombs + 1#64) qi' d.tl
            (d.ver + 1#64) 0#64 d.upGen ⋆ lkEnvSlots d.es slots' ⋆
           lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) mX →
          d'.mem st2 envRaw mX := fun _ hx => by
        unfold LkDecodeEnvData.mem; dsimp only [d']; rw [ite_eq_right hes]
        exact ⟨hsl'.trans hsl, hp02All.2 d.es _ _ hliveEs, hx⟩
      have hm3' : (lkDecodeModel.inv rt st2 (bagAdd (bagAdd ex2 ex1) (bagAdd d'.bag roots)) ⋆
          d'.mem st2 envRaw ⋆ F) m3 := by
        have h0 := sep_mono (P := lkEnvFullMem envRaw d.es d.cap (d.len - 1#64) (d.tombs + 1#64)
            qi' d.tl (d.ver + 1#64) 0#64 d.upGen ⋆ lkEnvSlots d.es slots' ⋆
            lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)))
          hDmem2 (by dsimp only [Fenv1] at hm3; fperm hm3)
        fperm h0
      have hle01 : LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st1.1 :=
        fun p o hp ho => hle1 p o
          (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho
      have hle12 : LkHeapLeOn (HeapReach st1.1 (fun q => 0 < roots q)) st1.1 st2.1 :=
        fun p o hp ho => hle2 p o
          (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho
      exact hPost 1#32 st2 (bagAdd ex2 ex1) d' m3
        ⟨LkDecodePreservesOn.of_preservesRoots (hp02All.mono fun _ hq => bagAdd_pos_right hq),
         lkHeapLeOn_reach_trans hle01 hle12⟩
        hEnv2 hm3'

end

/-! ## 2. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfSafeEnv_contains_step
#assert_std3 sfSafeEnv_rehash_step
#assert_std3 sfSafeEnv_insertSlot_step
#assert_std3 sfSafeEnv_addConst_step
#assert_std3 sfSafeEnv_erase_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnv
