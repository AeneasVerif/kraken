/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Mock Freeing `lk_tc_state_destroy` Framing & `sfTcStateExtFrameOk_real`
(`SingleFile/UnivAddIndSnapWpDest`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-E5 `hTc-C` Part-1c shard proving
genuine freeing-safe `SfTcStateExtFrameOk` for real compiled `lk_tc_state_init`
(`lkTcStateInitExtSpec`) + `lk_tc_state_destroy` (`FullWpL1Dec.sfTcStateDestroyGenSpec`):

1. **`sfLiveExtCore_delPush_pres`:** preserves `LkLiveHeapExtCore rt H`, `P`, and `kept` across
   BOTH `sfDelPushGrow0Spec` (`del_cap = 0 -> 16`) and `sfDelPushFast16Spec` (`del_cap = 16`).
2. **`sfDecGenSpec_pres_kernelFresh`:** genuinely frees `rc = 1` `"_kernel_fresh"` `(nm, s)` via
   real compiled `sfDecGenSpec` (`FullWpL1Dec.lk_dec_gen_wp`) while preserving
   `LkLiveHeapExtCore rt H`, `P`, `kept`, and `live` on every pointer inside `P`.
3. **`sfExprMapDestroyGenSpec_pres_clean` & `sfExprPsetDestroyGenSpec_pres_clean`:** handle BOTH
   empty (`es = 0#64`) AND allocated empty-slot (`es ≠ 0#64`, genuinely invoking
   `c0MheapFreeSpec`!) `LkExprMap` / `LkExprPset` caches.
4. **`sfTcStateDestroyGenSpec_pres_clean` & `sfTcStateExtFrameOk_real`:** directly discharges
   `SfTcStateExtFrameOk rt lkTcStateInitExtSpec sfTcStateDestroyGenSpec sfTcStateCleanMem
   (sfTcStatePrivOwn rt) (sfScratchOwn rt)` with ZERO mocks and ZERO axioms!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpDest

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
  (lkExprMapHdrMem lkExprMapEntriesMem LkExprMapEntryVal
   lkExprPsetHdrMem lkExprPsetEntriesMem LkExprPairEntryVal)
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors (lkStrHdr)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndSnapWpDest leaked arch imports: {arch.toList}"

/-! ## 1. `sfDelPushGenSpec` & `sfDecGenSpec` Preservation over `LkLiveHeapExtCore` -/

private theorem sfHdr_agree {a : BitVec 64} {h1 h2 : LeanObjHdr} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (hm1 : (LeanObjHdr.bytesRep.atPtr a h1 ⋆ R1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr a h2 ⋆ R2) m) : h1 = h2 := by
  change (cell64 a h1.toWord ⋆ R1) m at hm1
  change (cell64 a h2.toWord ⋆ R2) m at hm2
  have hw := sfCell64_agree hm1 hm2
  rw [← LeanObjHdr.fromWord_toWord h1, ← LeanObjHdr.fromWord_toWord h2, hw]

private theorem c64_eq_d {a v1 v2 : BitVec 64} {m : Mem 64}
    (h1 : m =*> cell64 a v1) (h2 : m =*> cell64 a v2) : v1 = v2 :=
  let ⟨_, hm1⟩ := h1; let ⟨_, hm2⟩ := h2; sfCell64_agree hm1 hm2

private theorem sep_mem_of_frame {P : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64}
    (h : m =*> P) (hp : ∀ mP, P mP → k ∈ mP) : k ∈ m :=
  let ⟨_, hR⟩ := h; sep_mem_of_left hR hp

private theorem lkDelStackMem_cap16_eq {rm : LkRtMeta} {dsRest : List (BitVec 64)}
    {dsCapBytes : Nat} (hcap : rm.delCap = 16) :
    lkDelStackMem rm [] dsRest dsCapBytes =
      (array64 rm.delStack dsRest ⋆ region (rm.delStack + 128#64) (dsCapBytes - 128)) := by
  unfold lkDelStackMem; rw [hcap]; simp

private theorem array64_len16_dom {base : BitVec 64} {xs : List (BitVec 64)} (hxl : xs.length = 16)
    {mA : Mem 64} (hA : array64 base xs mA) (q : BitVec 64) :
    q ∈ mA ↔ ∃ i < 128, q = base + BitVec.ofNat 64 i := by
  have hreg : region base 128 mA := by
    have h := array64_to_region (by omega : 8 * xs.length ≤ 2 ^ 64) hA
    simpa [hxl] using h
  exact region_mem_iff hreg q

private theorem live_eq_of_extCoreLocal_q {rt q : BitVec 64} {cq : Nat} :
    SfHeapExtCoreLocal rt
      (fun mx => ∃ regs live R, (MultiHeapInv rt regs live ⋆ R) mx ∧ live q = some cq) := by
  apply sfHeapExtCoreLocal_of_coreLocal
  intro H m1 m2 mc R1 R2 hmc hm1 hm2 ⟨regsA, liveA, RA, hA, hlvA⟩
  rcases hmc with ⟨regsC, liveC, rmC, addrsC, _, _, _, hC⟩
  obtain ⟨mMh, mRC, huC, hdC, hMhC, _⟩ := sep_iff.mp
    (by fperm hC :
      (MultiHeapInv rt regsC liveC ⋆ (lkRtMetaMem rt rmC ⋆ lkHeapObjsMem H addrsC)) mc)
  obtain ⟨_, mR1, hu1, hd1, rfl, _⟩ := sep_iff.mp hm1
  obtain ⟨_, hAEq, _⟩ := sep_tighten_r hA
  have hC1 : (MultiHeapInv rt regsC liveC ⋆ (Eq mRC ⋆ Eq mR1)) m1 := by
    have t : ((MultiHeapInv rt regsC liveC ⋆ Eq mRC) ⋆ Eq mR1) m1 :=
      sep_iff.mpr ⟨mc, mR1, hu1, hd1, sep_iff.mpr ⟨mMh, mRC, huC, hdC, hMhC, rfl⟩, rfl⟩
    rwa [sep_assoc] at t
  obtain ⟨_, hC1Eq, _⟩ := sep_tighten_r hC1
  obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hC1Eq hAEq
  subst hlvEq
  obtain ⟨_, mR2, hu2, hd2, rfl, _⟩ := sep_iff.mp hm2
  have hC2 : (MultiHeapInv rt regsC liveC ⋆ (Eq mRC ⋆ Eq mR2)) m2 := by
    have t : ((MultiHeapInv rt regsC liveC ⋆ Eq mRC) ⋆ Eq mR2) m2 :=
      sep_iff.mpr ⟨mc, mR2, hu2, hd2, sep_iff.mpr ⟨mMh, mRC, huC, hdC, hMhC, rfl⟩, rfl⟩
    rwa [sep_assoc] at t
  exact ⟨regsC, liveC, Eq mRC ⋆ Eq mR2, hC2, hlvA⟩

private theorem reg_merge_d {a : BitVec 64} {n1 n2 n : Nat} {m : Mem 64}
    (hsum : n1 + n2 = n) (hfit : n ≤ 2 ^ 64)
    (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) m) : region a n m := by
  rwa [region_merge_eq hsum hfit] at hm

private theorem sfNameGenMem_region16_d {p a b : BitVec 64} {m : Mem 64}
    (h : sfNameGenMem p a b m) : region p 16 m := by
  unfold sfNameGenMem at h
  exact reg_merge_d rfl (by decide)
    (sep_mono (fun _ => cell64_to_region8) (sep_mono_r (fun _ => cell64_to_region8) h))

private theorem lkExprMapHdrMem_region24_d {p a b c : BitVec 64} {m : Mem 64}
    (h : lkExprMapHdrMem p a b c m) : region p 24 m := by
  unfold lkExprMapHdrMem at h
  have h1 : (region p 16 ⋆ cell64 (p + 16#64) c) m :=
    sep_mono (P := cell64 p a ⋆ cell64 (p + 8#64) b) (fun _ hx => reg_merge_d (n := 16) rfl
      (by decide) (sep_mono (fun _ => cell64_to_region8)
        (sep_mono_r (fun _ => cell64_to_region8) hx))) h
  exact reg_merge_d (n := 24) rfl (by decide) (sep_mono_r (fun _ => cell64_to_region8) h1)

private theorem lkExprPsetHdrMem_region24_d {p a b c : BitVec 64} {m : Mem 64}
    (h : lkExprPsetHdrMem p a b c m) : region p 24 m :=
  lkExprMapHdrMem_region24_d h

public section

/-- `sfDelPushGenSpec` preservation over `LkLiveHeapExtCore rt H`: handles BOTH `del_cap = 0 -> 16`
growth (`sfDelPushGrow0Spec`) AND `del_cap = 16` fast push (`sfDelPushFast16Spec`), preserving
`H`, `P`, `kept`, and `live` on every pre-existing live pointer! -/
theorem sfLiveExtCore_delPush_pres {rt c : BitVec 64} {H : LkHeapMap}
    {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post [i64]}
    (hCore : (LkLiveHeapExtCore rt H ⋆ P) m)
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hPush : sfDelPushGenSpec (rt, c, ()) m Q (fun _ _ _ _ => False)) :
    sfDelPushGenSpec (rt, c, ()) m
      (fun (ok, ()) m1 => Q (ok, ()) m1 ∧
        (ok = 1#64 →
          ∃ (regs1 : List RegionEntry) (live1 : AllocMap) (rm1 : LkRtMeta)
            (addrs1 dsRest1 : List (BitVec 64)) (dsCapBytes1 : Nat),
            addrs1.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs1) ∧
            (∀ p o, H p = some o →
              p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
              o.hdr.rc ≠ 0#32 ∧ live1 p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
              LkObjCsSzWf o ∧
              (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
                mpD ≠ 0#64 ∧ mpD ≠ p ∧ live1 mpD = some lcap)) ∧
            rm1.delLen = 1 ∧ rm1.delCap = 16 ∧ rm1.delStack ≠ 0#64 ∧
            dsRest1.length = 15 ∧ 128 ≤ dsCapBytes1 ∧ dsCapBytes1 ≤ 2 ^ 64 ∧
            live1 rm1.delStack = some dsCapBytes1 ∧
            (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆
             array64 rm1.delStack (c :: dsRest1) ⋆
             region (rm1.delStack + 128#64) (dsCapBytes1 - 128) ⋆
             lkHeapObjsMem H addrs1 ⋆ P) m1 ∧
            SfScratchOwned (sfScratchOwn rt) kept m1 ∧
            ∀ q cq, (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
              live1 q = some cq))
      (fun _ _ _ _ => False) := by
  obtain ⟨mCore, mP, huCP, hdCP,
    ⟨regs0, live0, rm0, addrs0, dsR0, dsC0, hnd, hdom, hwf, hd0, hc0, hcp, hCoreM⟩, hPmP⟩ :=
    sep_iff.mp hCore
  have hm0 : (MultiHeapInv rt regs0 live0 ⋆ (lkRtMetaMem rt rm0 ⋆
      (lkDelStackMem rm0 [] dsR0 dsC0 ⋆ lkHeapObjsMem H addrs0 ⋆ P))) m := by
    have t := sep_iff.mpr ⟨mCore, mP, huCP, hdCP, hCoreM, hPmP⟩; fperm t
  have hKept0 : ∀ bp ∈ kept, live0 bp.2 = some (allocCap bp.1.toNat) := by
    intro bp hbp
    obtain ⟨regsB, liveB, RB, hmB, hlvB⟩ := hOwn bp hbp
    obtain ⟨_, hm0Eq, _⟩ := sep_tighten_r hm0
    obtain ⟨_, hmBEq, _⟩ := sep_tighten_r hmB
    obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hm0Eq hmBEq
    rwa [hlvEq]
  rcases hPush with hGrow | hFast
  · rcases hGrow with ⟨regs1, live1, rm1, R1, hds1, hdl1, hdc1, hno1, hm1, hk1⟩
    obtain ⟨mA0, hMh0Eq, hA0⟩ := sep_tighten_r hm0
    obtain ⟨mA1, hMh1Eq, hA1⟩ := sep_tighten_r (by fperm hm1 :
      (MultiHeapInv rt regs1 live1 ⋆ (lkRtMetaMem rt rm1 ⋆ R1)) m)
    obtain ⟨rfl, rfl, hAEq⟩ := multiHeapInv_det_split hMh0Eq hMh1Eq
    subst hAEq
    obtain ⟨mB0, hRm0Eq, hB0⟩ := sep_tighten_r hA0
    obtain ⟨mB1, hRm1Eq, hB1⟩ := sep_tighten_r hA1
    have hBEq : mB0 = mB1 := lkRtMetaMem_det_split hRm0Eq hRm1Eq
    subst hBEq
    have hRmEq := lkRtMetaMem_same_fields hRm0Eq hRm1Eq
    have hdc0 : rm0.delCap = 0 := by
      by_cases hz : rm0.delCap = 0
      · exact hz
      · have ⟨_, _, hle, hfit, _⟩ := hcp (Nat.pos_of_ne_zero hz)
        have hlt : rm0.delCap < 2 ^ 64 := by omega
        have heq := congrArg BitVec.toNat hRmEq.2.2.2.1
        rw [hdc1] at heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at heq; omega
    have hm1Eq : (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm1 ⋆ Eq mB0) m := by
      obtain ⟨m1a, _, hu1a, hd1a, h1a, rfl⟩ := sep_iff.mp hMh0Eq
      have t : (MultiHeapInv rt regs0 live0 ⋆ (lkRtMetaMem rt rm1 ⋆ Eq mB0)) m :=
        sep_iff.mpr ⟨m1a, mA0, hu1a, hd1a, h1a, hRm1Eq⟩
      fperm t
    refine Or.inl ⟨regs0, live0, rm1, Eq mB0, hds1, hdl1, hdc1, hno1, hm1Eq,
      fun np regs' cap rest m' hgeom hnpNe hnpAl h128 hcapEq hfit hlvNone hrestL hm' => ?_⟩
    refine ⟨hk1 np regs' cap rest m' hgeom hnpNe hnpAl h128 hcapEq hfit hlvNone hrestL
      (sep_mono_r (fun _ h => h ▸ hB1) hm'), fun _ => ?_⟩
    have hm'B0 : (MultiHeapInv rt regs' (live0.insert np cap) ⋆
        lkRtMetaMem rt { rm1 with delStack := np, delLen := 1, delCap := 16 } ⋆
        array64 np (c :: rest) ⋆ region (np + 128#64) (cap - 128) ⋆
        lkHeapObjsMem H addrs0 ⋆ P) m' := by
      have t := sep_mono_r (fun _ h => h ▸ hB0) hm'
      unfold lkDelStackMem at t; rw [ite_eq_left hdc0] at t; fperm t
    refine ⟨regs', live0.insert np cap, { rm1 with delStack := np, delLen := 1, delCap := 16 },
      addrs0, rest, cap, hnd, hdom, fun q o hqo => by
        have w := hwf q o hqo
        have hqn : q ≠ np := fun heq => by rw [heq, hlvNone] at w; cases w.2.2.2.2.1
        refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by rw [AllocMap.insert_ne _ hqn]; exact w.2.2.2.2.1,
          w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun mpD lc hmb => ?_⟩
        have wm := w.2.2.2.2.2.2.2 mpD lc hmb
        have hmn : mpD ≠ np := fun heq => by rw [heq, hlvNone] at wm; cases wm.2.2
        exact ⟨wm.1, wm.2.1, by rw [AllocMap.insert_ne _ hmn]; exact wm.2.2⟩,
      rfl, rfl, hnpNe, hrestL, h128, hfit, AllocMap.insert_self _ _ _, hm'B0, ?_, ?_⟩
    · intro bp hbp
      have hlvB := hKept0 bp hbp
      have hbn : bp.2 ≠ np := fun heq => by rw [heq, hlvNone] at hlvB; cases hlvB
      exact ⟨regs', live0.insert np cap, _, by fperm hm'B0, by
        rw [AllocMap.insert_ne _ hbn]; exact hlvB⟩
    · intro q cq hq0
      have hq := hq0 regs0 live0 _ hm0
      have hqn : q ≠ np := fun heq => by rw [heq, hlvNone] at hq; cases hq
      rw [AllocMap.insert_ne _ hqn]; exact hq
  · rcases hFast with ⟨rm1, ds, R1, hlt1, hdc1, hlen1, hm1, hk1⟩
    have hRmEq := lkRtMetaMem_same_fields
      (by fperm hm0 : (lkRtMetaMem rt rm0 ⋆ (MultiHeapInv rt regs0 live0 ⋆
        lkDelStackMem rm0 [] dsR0 dsC0 ⋆ lkHeapObjsMem H addrs0 ⋆ P)) m)
      (by fperm hm1 : (lkRtMetaMem rt rm1 ⋆ (array64 rm1.delStack ds ⋆ R1)) m)
    have hdc0 : rm0.delCap = 16 := by
      by_cases hz : rm0.delCap = 0
      · have heq := congrArg BitVec.toNat hRmEq.2.2.2.1; rw [hz, hdc1] at heq; simp at heq
      · have ⟨_, _, hle, hfit, _⟩ := hcp (Nat.pos_of_ne_zero hz)
        have hlt : rm0.delCap < 2 ^ 64 := by omega
        have heq := congrArg BitVec.toNat hRmEq.2.2.2.1
        rw [hdc1] at heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at heq; exact heq
    have hdl1 : rm1.delLen = 0 := by
      have heq := congrArg BitVec.toNat hRmEq.2.2.1; rw [hd0] at heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rm1.delLen < 2 ^ 64)] at heq
      exact heq.symm
    obtain ⟨hdsNe, hdsLen0, h128, hfit, hlvDs⟩ := hcp (by omega : 0 < rm0.delCap)
    rw [hdc0] at hdsLen0 h128
    have hdsEq : rm1.delStack = rm0.delStack := hRmEq.2.1.symm
    obtain ⟨mB1, hm1Eq, hR1⟩ := sep_tighten_r
      (by fperm hm1 : ((lkRtMetaMem rt rm1 ⋆ array64 rm1.delStack ds) ⋆ R1) m)
    refine Or.inr ⟨rm1, ds, Eq mB1, hlt1, hdc1, hlen1, by fperm hm1Eq, fun m' hm' => ?_⟩
    refine ⟨hk1 m' (sep_mono_r (fun _ h => h ▸ hR1) hm'), fun _ => ?_⟩
    have hm0Sp : ((MultiHeapInv rt regs0 live0 ⋆ region (rm0.delStack + 128#64) (dsC0 - 128) ⋆
        lkHeapObjsMem H addrs0 ⋆ P) ⋆ (lkRtMetaMem rt rm0 ⋆ array64 rm0.delStack dsR0)) m := by
      rw [lkDelStackMem_cap16_eq hdc0] at hm0; fperm hm0
    have hRep := sep_sameDom_replace
      (dom := fun k => (∃ i < 48, k = (rt + 1552#64) + BitVec.ofNat 64 i) ∨
        (∃ i < 128, k = rm0.delStack + BitVec.ofNat 64 i))
      (fun _ hA => sep_dom_iff (fun _ hRm => region_mem_iff (lkRtMetaMem_region48 hRm))
        (fun _ => array64_len16_dom hdsLen0) hA)
      (fun _ hB => sep_dom_iff (fun _ hRm => region_mem_iff (lkRtMetaMem_region48 hRm))
        (fun _ => array64_len16_dom hlen1) (hdsEq ▸ hB))
      hm0Sp hm1Eq (by fperm hm')
    cases ds with
    | nil => simp at hlen1
    | cons d0 dsTl =>
      have hlenTl : dsTl.length = 15 := by simpa using hlen1
      rw [hdl1, List.set_cons_zero] at hRep
      refine ⟨regs0, live0, { rm1 with delLen := 1 }, addrs0, dsTl, dsC0,
        hnd, hdom, hwf, rfl, hdc1, hdsEq ▸ hdsNe, hlenTl, h128, hfit, hdsEq ▸ hlvDs,
        by rw [hdsEq] at hRep; rw [hdsEq]; fperm hRep, ?_, fun q cq hq0 => hq0 regs0 live0 _ hm0⟩
      intro bp hbp; exact ⟨regs0, live0, _, by fperm hRep, hKept0 bp hbp⟩

end

private theorem sfDecDrain_step2_str {rt ngPfx s : BitVec 64} {H : LkHeapMap}
    {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {regs2 : List RegionEntry} {live1 : AllocMap} {rm1 rm1b : LkRtMeta}
    {addrs1 dsR1 : List (BitVec 64)} {dsC1 : Nat} {m2 : Mem 64} {Q : Post [i32]} {n1 : Nat}
    (hsObj : LkHeapObj)
    (hsObjEq : hsObj = { hdr := lkStrHdr, cap := allocCap 46
                       , pay := .string 14 14 13 lkKernelFreshBytes })
    (hSWf : hsObj.pay.Wf hsObj.hdr hsObj.cap)
    (hSAt : hsObj.atPtr s =
      (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
       cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
       bytes (s + 32#64) lkKernelFreshBytes ⋆ region (s + 46#64) (allocCap 46 - 46)))
    (hNmNeS : ngPfx ≠ s) (hnd1 : addrs1.Nodup)
    (hdom1 : ∀ p, (∃ o, H p = some o) ↔ p ∈ addrs1)
    (hwf1 : ∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live1 p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      LkObjCsSzWf o ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live1 mpD = some lcap))
    (hdc1 : rm1.delCap = 16) (hdsNe1 : rm1.delStack ≠ 0#64) (hlenR1 : dsR1.length = 15)
    (h128_1 : 128 ≤ dsC1) (hfit1 : dsC1 ≤ 2 ^ 64) (hlvDs1 : live1 rm1.delStack = some dsC1)
    (hlvS1 : live1 s = some (allocCap 46))
    (hRmFields1 :
      rm1.delStack = rm1b.delStack ∧
      BitVec.ofNat 64 rm1.delCap = BitVec.ofNat 64 rm1b.delCap ∧
      BitVec.ofNat 64 rm1.liveMpzLimbs = BitVec.ofNat 64 rm1b.liveMpzLimbs ∧
      BitVec.ofNat 64 rm1.oomDrops = BitVec.ofNat 64 rm1b.oomDrops)
    (hCoreDisjNm : (∀ q o, H q = some o → q ≠ ngPfx ∧
        ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ ngPfx) ∧ rm1.delStack ≠ ngPfx)
    (hKeptLive1 : ∀ bp ∈ kept, live1 bp.2 = some (allocCap bp.1.toNat))
    (hNeKeptNm : ∀ bp ∈ kept, bp.2 ≠ ngPfx) (hNeKeptS : ∀ bp ∈ kept, bp.2 ≠ s)
    (hm2Full : (MultiHeapInv rt regs2 (live1.erase ngPfx) ⋆
      lkRtMetaMem rt { rm1b with liveObjs := rm1b.liveObjs - 1, delLen := 0 } ⋆
      array64 rm1.delStack (s :: dsR1) ⋆ region (rm1.delStack + 128#64) (dsC1 - 128) ⋆
      lkHeapObjsMem H addrs1 ⋆ hsObj.atPtr s ⋆ P) m2)
    (hlp2 : sfDecDrainLoopSpec rt n1 s m2 Q) :
    sfDecDrainLoopSpec rt n1 s m2
      (fun (r, ()) m3 => Q (r, ()) m3 ∧
        ∃ F' : Mem 64 → Prop, (LkLiveHeapExtCore rt H ⋆ P ⋆ F') m3 ∧
          SfScratchOwned (sfScratchOwn rt) kept m3 ∧
          ∀ q cq, q ≠ ngPfx → q ≠ s → live1 q = some cq →
            ∀ regs' live' R', (MultiHeapInv rt regs' live' ⋆ R') m3 → live' q = some cq) := by
  cases n1 with
  | zero => exact False.elim hlp2
  | succ n2 =>
    dsimp only [sfDecDrainLoopSpec, FullWpDecode.sfCps] at hlp2 ⊢
    rcases hlp2 with ⟨hdr2, R2, hm2Hdr, hbr2⟩
    have hHdrS2 : (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
        (MultiHeapInv rt regs2 (live1.erase ngPfx) ⋆
         lkRtMetaMem rt { rm1b with liveObjs := rm1b.liveObjs - 1, delLen := 0 } ⋆
         array64 rm1.delStack (s :: dsR1) ⋆ region (rm1.delStack + 128#64) (dsC1 - 128) ⋆
         lkHeapObjsMem H addrs1 ⋆ cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆
         cell64 (s + 24#64) 13#64 ⋆ bytes (s + 32#64) lkKernelFreshBytes ⋆
         region (s + 46#64) (allocCap 46 - 46) ⋆ P)) m2 := by
      have t := hm2Full; rw [hSAt] at t; fperm t
    have hEqHdr2 : hdr2 = lkStrHdr := sfHdr_agree hm2Hdr hHdrS2
    refine ⟨hdr2, R2, hm2Hdr, ?_⟩
    rw [hEqHdr2] at hbr2 ⊢; simp only [lkStrHdr, ↓reduceIte] at hbr2 ⊢
    rcases hbr2 with ⟨hok2, wS0, capS, regs2b, live2b, rm2b, Rfree2, hcur2, hle8_2, hfitS,
      hlvS2, hlo2, hloLt2, hmFree2, hkFree2⟩
    have hlvS2_eq : (live1.erase ngPfx) s = some (allocCap 46) := by
      simp [AllocMap.erase, hNmNeS.symm, hlvS1]
    obtain ⟨mF2a, hm2aEq, hF2a⟩ := sep_tighten_r (by fperm hm2Full :
      (MultiHeapInv rt regs2 (live1.erase ngPfx) ⋆
        (lkRtMetaMem rt { rm1b with liveObjs := rm1b.liveObjs - 1, delLen := 0 } ⋆
         (array64 rm1.delStack (s :: dsR1) ⋆ region (rm1.delStack + 128#64) (dsC1 - 128) ⋆
          lkHeapObjsMem H addrs1 ⋆ hsObj.atPtr s ⋆ P))) m2)
    obtain ⟨mF2b, hm2bEq, hF2b⟩ := sep_tighten_r (by fperm hmFree2 :
      (MultiHeapInv rt regs2b live2b ⋆ (lkRtMetaMem rt rm2b ⋆
        cell64 s wS0 ⋆ region (s + 8#64) (capS - 8) ⋆ Rfree2)) m2)
    obtain ⟨rfl, rfl, hF2Eq⟩ := multiHeapInv_det_split hm2aEq hm2bEq
    subst hF2Eq
    have hCapSEq : capS = allocCap 46 := Option.some.inj (hlvS2.symm.trans hlvS2_eq)
    subst hCapSEq
    obtain ⟨mRm2a, hRm2aEq, hRm2a⟩ := sep_tighten_r hF2a
    obtain ⟨mRm2b, hRm2bEq, hRm2b⟩ := sep_tighten_r (by fperm hF2b :
      (lkRtMetaMem rt rm2b ⋆ (cell64 s wS0 ⋆ region (s + 8#64) (allocCap 46 - 8) ⋆ Rfree2)) mF2a)
    have hRm2Eq := lkRtMetaMem_det_split hRm2aEq hRm2bEq
    subst hRm2Eq
    have hRmFields2 := lkRtMetaMem_same_fields hRm2aEq hRm2bEq
    have hSReg2 : (region s (allocCap 46) ⋆ (array64 rm1.delStack (s :: dsR1) ⋆
        region (rm1.delStack + 128#64) (dsC1 - 128) ⋆ lkHeapObjsMem H addrs1 ⋆ P)) mRm2a := by
      have t := sep_mono (P := hsObj.atPtr s)
        (fun _ hx => by
          have hr := lkHeapObj_atPtr_to_region hSWf (by rw [hsObjEq]; rfl)
            (by rw [hsObjEq]; decide) (by rw [hsObjEq]; decide) hx
          rwa [hsObjEq] at hr)
        (by fperm hRm2a : (hsObj.atPtr s ⋆ (array64 rm1.delStack (s :: dsR1) ⋆
          region (rm1.delStack + 128#64) (dsC1 - 128) ⋆ lkHeapObjsMem H addrs1 ⋆ P)) mRm2a)
      fperm t
    obtain ⟨mReg2a, hReg2aEq, hReg2a⟩ := sep_tighten_r hSReg2
    obtain ⟨mReg2b, hReg2bEq, hReg2b⟩ := sep_tighten_r (by fperm hRm2b :
      ((cell64 s wS0 ⋆ region (s + 8#64) (allocCap 46 - 8)) ⋆ Rfree2) mRm2a)
    have hReg2Eq : mReg2a = mReg2b :=
      sep_fixedDom_cancel (hasFixedDom_region s (allocCap 46))
        (fun _ hx k => by
          have hr : region s (allocCap 46) _ :=
            reg_merge_d (by decide) (by decide)
              (sep_mono (fun _ hc => cell64_to_region8 hc) hx)
          exact region_mem_iff hr k) hReg2aEq hReg2bEq
    subst hReg2Eq
    have hCoreDisjS : (∀ q o, H q = some o → q ≠ s ∧
        ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ s) ∧ rm1.delStack ≠ s := by
      obtain ⟨_, _, _, _, hMhOnly, _⟩ := sep_iff.mp hm2aEq
      refine ⟨fun q o hqo => ?_, fun heq => ?_⟩
      · have hqm := (hdom1 q).mp ⟨o, hqo⟩
        have hqp : q ≠ s := fun heq => by
          subst heq
          exact sep_disjoint_mem_ne (by fperm hSReg2 : (region q (allocCap 46) ⋆
            (lkHeapObjsMem H addrs1 ⋆ (array64 rm1.delStack (q :: dsR1) ⋆
              region (rm1.delStack + 128#64) (dsC1 - 128) ⋆ P))) mRm2a)
            (fun _ hr => region_mem_base (by decide) hr)
            (fun _ ho => sep_mem_of_left ho fun _ h => lkHeapObjsMem_obj_mem hqm hqo h) rfl
        refine ⟨hqp, fun mpD lcap hmb => ?_⟩
        have w := hwf1 q o hqo
        have hmpNeNm := (hCoreDisjNm.1 q o hqo).2 mpD lcap hmb
        have hlvMp := (w.2.2.2.2.2.2.2 mpD lcap hmb).2.2
        have hl16 : 16 ≤ lcap := multiHeapInv_live_ge16 (p := mpD) hMhOnly
          (by simp [AllocMap.erase, hmpNeNm, hlvMp])
        exact fun heq => by
          subst heq
          exact sep_disjoint_mem_ne (by fperm hSReg2 : (region mpD (allocCap 46) ⋆
            (lkHeapObjsMem H addrs1 ⋆ (array64 rm1.delStack (mpD :: dsR1) ⋆
              region (rm1.delStack + 128#64) (dsC1 - 128) ⋆ P))) mRm2a)
            (fun _ hr => region_mem_base (by decide) hr)
            (fun _ ho => sep_mem_of_left ho fun _ h =>
              lkHeapObjsMem_mpz_mem hqm hqo hmb w.2.2.2.2.2.1 (by omega) h) rfl
      · exact sep_disjoint_mem_ne (by rw [← heq] at hSReg2; fperm hSReg2 :
          (region rm1.delStack (allocCap 46) ⋆ (array64 rm1.delStack (rm1.delStack :: dsR1) ⋆
            (region (rm1.delStack + 128#64) (dsC1 - 128) ⋆ lkHeapObjsMem H addrs1 ⋆ P))) mRm2a)
          (fun _ hr => region_mem_base (by decide) hr)
          (fun _ ha => sep_mem_of_left ha fun _ h => mem_dom_of_array64_pos (by simp) h) rfl
    have hmFree2Eq : (cell64 s wS0 ⋆ region (s + 8#64) (allocCap 46 - 8) ⋆
        MultiHeapInv rt regs2 (live1.erase ngPfx) ⋆ lkRtMetaMem rt rm2b ⋆ Eq mReg2a) m2 := by
      obtain ⟨m1x, _, hu1x, hd1x, h1x, rfl⟩ := sep_iff.mp hm2aEq
      obtain ⟨m2x, _, hu2x, hd2x, h2x, rfl⟩ := sep_iff.mp hRm2bEq
      have t : (MultiHeapInv rt regs2 (live1.erase ngPfx) ⋆ (lkRtMetaMem rt rm2b ⋆
          ((cell64 s wS0 ⋆ region (s + 8#64) (allocCap 46 - 8)) ⋆ Eq mReg2a))) m2 :=
        sep_iff.mpr ⟨m1x, mF2a, hu1x, hd1x, h1x,
          sep_iff.mpr ⟨m2x, mRm2a, hu2x, hd2x, h2x, hReg2bEq⟩⟩
      fperm t
    refine ⟨hok2, wS0, allocCap 46, regs2, live1.erase ngPfx, rm2b, Eq mReg2a,
      hcur2, hle8_2, hfitS, hlvS2, hlo2, hloLt2, hmFree2Eq, fun regs3 m3 hgeom3 => ?_⟩
    have hk3 := hkFree2 regs3 m3 hgeom3
    by_cases hd0_2 : rm2b.delLen = 0
    · rw [dite_eq_left hd0_2] at hk3 ⊢; intro hm3
      refine ⟨hk3 (sep_mono_r (fun _ h => h ▸ hReg2b) hm3), emp, ?_, ?_, ?_⟩
      · have hm3Full : (MultiHeapInv rt regs3 ((live1.erase ngPfx).erase s) ⋆
            lkRtMetaMem rt { rm2b with liveObjs := rm2b.liveObjs - 1 } ⋆
            array64 rm1.delStack (s :: dsR1) ⋆ region (rm1.delStack + 128#64) (dsC1 - 128) ⋆
            lkHeapObjsMem H addrs1 ⋆ P) m3 := by
          have t := sep_mono_r (fun _ h => h ▸ hReg2a) hm3; fperm t
        let rm3 : LkRtMeta := { rm1 with delLen := 0, liveObjs := rm2b.liveObjs - 1 }
        have hRm3Eq : lkRtMetaMem rt { rm2b with liveObjs := rm2b.liveObjs - 1 } =
            lkRtMetaMem rt rm3 := by
          unfold lkRtMetaMem; dsimp only [rm3]
          rw [hRmFields2.2.1.symm, hRmFields1.1.symm, hd0_2,
            hRmFields2.2.2.2.1.symm, hRmFields1.2.1.symm,
            hRmFields2.2.2.2.2.2.1.symm, hRmFields1.2.2.1.symm,
            hRmFields2.2.2.2.2.2.2.symm, hRmFields1.2.2.2.symm]
        have hPack3 : ((MultiHeapInv rt regs3 ((live1.erase ngPfx).erase s) ⋆
            lkRtMetaMem rt rm3 ⋆ lkDelStackMem rm3 [] (s :: dsR1) dsC1 ⋆
            lkHeapObjsMem H addrs1) ⋆ (P ⋆ emp)) m3 := by
          rw [hRm3Eq] at hm3Full
          rw [lkDelStackMem_cap16_eq (rm := rm3) hdc1, sep_emp]; fperm hm3Full
        have hPack3' := sep_mono (P' := LkLiveHeapExtCore rt H) (fun _ hc =>
          ⟨regs3, (live1.erase ngPfx).erase s, rm3, addrs1, s :: dsR1, dsC1, hnd1, hdom1,
           fun q o hqo => by
            have w := hwf1 q o hqo
            have ⟨h1, hm1⟩ := hCoreDisjNm.1 q o hqo
            have ⟨h2, hm2⟩ := hCoreDisjS.1 q o hqo
            exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1,
              by simp [AllocMap.erase, h1, h2, w.2.2.2.2.1],
              w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun mpD lc hmb =>
              let wm := w.2.2.2.2.2.2.2 mpD lc hmb
              ⟨wm.1, wm.2.1, by simp [AllocMap.erase, hm1 mpD lc hmb, hm2 mpD lc hmb, wm.2.2]⟩⟩,
           rfl, fun h0 => by simp [rm3, hdc1] at h0, fun _ =>
            ⟨hdsNe1, by simp [rm3, hdc1, hlenR1], by simp [rm3, hdc1, h128_1], hfit1,
             by simp [rm3, AllocMap.erase, hCoreDisjNm.2, hCoreDisjS.2, hlvDs1]⟩, hc⟩) hPack3
        fperm hPack3'
      · intro bp hbp
        exact ⟨regs3, (live1.erase ngPfx).erase s, _, by fperm hm3,
          by simp [AllocMap.erase, hNeKeptNm bp hbp, hNeKeptS bp hbp, hKeptLive1 bp hbp]⟩
      · intro q cq hqNm hqS hq1 regs' live' R' hm'
        obtain ⟨_, hm3Eq, _⟩ := sep_tighten_r (by fperm hm3 :
          (MultiHeapInv rt regs3 ((live1.erase ngPfx).erase s) ⋆
            (lkRtMetaMem rt { rm2b with liveObjs := rm2b.liveObjs - 1 } ⋆ Eq mReg2a)) m3)
        obtain ⟨_, hm'Eq, _⟩ := sep_tighten_r hm'
        obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hm3Eq hm'Eq
        rw [← hlvEq]; simp [AllocMap.erase, hqNm, hqS, hq1]
    · exfalso
      rw [dite_eq_right hd0_2] at hk3
      have heq := congrArg BitVec.toNat hRmFields2.2.2.1
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk3.1] at heq
      exact hd0_2 heq.symm

public section

/-- **Real Zero-Mock Freeing `sfDecGenSpec` Preservation for `"_kernel_fresh"` `(nm, s)`**:
genuinely frees `rc = 1` `(nm, s)` via `FullWpL1Dec.sfDecGenSpec` (or no-ops on `1#64`) while
preserving `LkLiveHeapExtCore rt H`, `P`, `kept`, and `live` on every unrelated pointer! -/
theorem sfDecGenSpec_pres_kernelFresh {rt ngPfx : BitVec 64} {H : LkHeapMap}
    {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post [i32]}
    (hCore : (LkLiveHeapExtCore rt H ⋆ sfCleanNgenPrivMem ngPfx ⋆ P) m)
    (hLivePriv : ngPfx ≠ 1#64 → ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m →
      live ngPfx = some (allocCap 32) ∧
      ∀ s Rs, (cell64 (ngPfx + 16#64) s ⋆ Rs) m → live s = some (allocCap 46))
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hDisj : ∀ bp ∈ kept, ∀ mP, P mP → bp.2 ∈ mP)
    (hDec : sfDecGenSpec (rt, ngPfx, ()) m Q (fun _ _ _ _ => False)) :
    sfDecGenSpec (rt, ngPfx, ()) m
      (fun (r, ()) m' => Q (r, ()) m' ∧
        ∃ F' : Mem 64 → Prop, (LkLiveHeapExtCore rt H ⋆ P ⋆ F') m' ∧
          SfScratchOwned (sfScratchOwn rt) kept m' ∧
          ∀ q cq, (∀ mP, P mP → q ∈ mP) →
            (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
            ∀ regs' live' R', (MultiHeapInv rt regs' live' ⋆ R') m' → live' q = some cq)
      (fun _ _ _ _ => False) := by
  rcases hDec with hnf | ⟨hng0, hngNs, hdr, Rhdr, n, hrc1, hmHdr, hlp⟩
  · dsimp only [lkDecNonFreeSpec] at hnf
    by_cases hsc : ngPfx = 0#64 ∨ isTaggedScalar ngPfx = true
    · rw [ite_eq_left hsc] at hnf
      refine Or.inl ?_; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left hsc]
      exact ⟨hnf, sfCleanNgenPrivMem ngPfx, by fperm hCore, hOwn,
        fun _ _ _ hq0 _ _ _ hm' => hq0 _ _ _ hm'⟩
    · exfalso; rw [ite_eq_right hsc] at hnf
      rcases hnf with ⟨hdr', Rh', hnl, hmH', _⟩
      obtain ⟨mPr, mRest, huP, hdP, hPr, _⟩ := sep_iff.mp
        (by fperm hCore : (sfCleanNgenPrivMem ngPfx ⋆ (LkLiveHeapExtCore rt H ⋆ P)) m)
      rcases hPr with ⟨rfl, _⟩ | ⟨s, hashV, _, _, _, _, _, _, _, hNmS⟩
      · exact hsc (Or.inr (by decide))
      · obtain ⟨_, _, hNAt⟩ := sfNameMkStr_ctorObj_atPtr (p := ngPfx) (pre := 1#64) (s := s)
          (hash := hashV) (cap2 := allocCap 32) (by decide) (by decide)
        have hHdrNm : (LeanObjHdr.bytesRep.atPtr ngPfx (lkMkCtorHdr 1 2 8) ⋆
            (cell64 (ngPfx + 8#64) 1#64 ⋆ cell64 (ngPfx + 16#64) s ⋆
             cell64 (ngPfx + 24#64) hashV ⋆ region (ngPfx + 32#64) (allocCap 32 - 32) ⋆
             ({ hdr := lkStrHdr, cap := allocCap 46
              , pay := .string 14 14 13 lkKernelFreshBytes } : LkHeapObj).atPtr s ⋆
             Eq mRest)) m := by
          dsimp only at hNmS; rw [hNAt] at hNmS
          have t := sep_iff.mpr ⟨mPr, mRest, huP, hdP, hNmS, rfl⟩; fperm t
        rw [sfHdr_agree hmH' hHdrNm] at hnl; exact absurd hnl (by decide)
  · obtain ⟨mPr, mRest, huP, hdP, hPr, hRestP⟩ := sep_iff.mp
      (by fperm hCore : (sfCleanNgenPrivMem ngPfx ⋆ (LkLiveHeapExtCore rt H ⋆ P)) m)
    rcases hPr with ⟨rfl, _⟩ | ⟨s, hashV, _, _, _, hs0, hsNs, _, hNmNeS, hNmS⟩
    · exact absurd hngNs (by decide)
    let sObj : LkHeapObj :=
      { hdr := lkStrHdr, cap := allocCap 46, pay := .string 14 14 13 lkKernelFreshBytes }
    let nmObj : LkHeapObj :=
      { hdr := lkMkCtorHdr 1 2 8, cap := allocCap 32
      , pay := .ctor [1#64, s] (scalarToBytes i64 hashV) }
    have hNmS' : (LkLiveHeapExtCore rt H ⋆ nmObj.atPtr ngPfx ⋆ sObj.atPtr s ⋆ P) m := by
      have t := sep_iff.mpr ⟨mPr, mRest, huP, hdP, hNmS, hRestP⟩; fperm t
    obtain ⟨hSWf, _, hSAt⟩ := sfKernelFresh_strObj_atPtr (s := s) (cap1 := allocCap 46)
      (by decide) (by decide)
    obtain ⟨hNWf, _, hNAt⟩ := sfNameMkStr_ctorObj_atPtr (p := ngPfx) (pre := 1#64) (s := s)
      (hash := hashV) (cap2 := allocCap 32) (by decide) (by decide)
    have hngNe1 : ngPfx ≠ 1#64 := fun h => by rw [h] at hngNs; exact absurd hngNs (by decide)
    obtain ⟨RsCell, hSAtCell⟩ : m =*> cell64 (ngPfx + 16#64) s := by
      have h1 := hNmS'; dsimp only [nmObj] at h1; rw [hNAt] at h1; framecalc using h1
    have hNeKeptNm : ∀ bp ∈ kept, bp.2 ≠ ngPfx := fun bp hbp heq => by
      subst heq
      have hRegNm := sep_mono (P := nmObj.atPtr bp.2)
        (fun _ hx => lkHeapObj_atPtr_to_region hNWf rfl (by change 8 ≤ allocCap 32; decide)
          (by change allocCap 32 ≤ 2 ^ 64; decide) hx)
        (by fperm hNmS' : (nmObj.atPtr bp.2 ⋆ (P ⋆ (LkLiveHeapExtCore rt H ⋆ sObj.atPtr s))) m)
      exact sep_disjoint_mem_ne hRegNm
        (fun _ hr => region_mem_base (by change 0 < allocCap 32; decide) hr)
        (fun _ hp => sep_mem_of_left hp (hDisj bp hbp)) rfl
    have hNeKeptS : ∀ bp ∈ kept, bp.2 ≠ s := fun bp hbp heq => by
      subst heq
      have hRegS := sep_mono (P := sObj.atPtr bp.2)
        (fun _ hx => lkHeapObj_atPtr_to_region hSWf rfl (by decide) (by decide) hx)
        (by fperm hNmS' : (sObj.atPtr bp.2 ⋆ (P ⋆ (LkLiveHeapExtCore rt H ⋆ nmObj.atPtr ngPfx))) m)
      exact sep_disjoint_mem_ne hRegS (fun _ hr => region_mem_base (by decide) hr)
        (fun _ hp => sep_mem_of_left hp (hDisj bp hbp)) rfl
    refine Or.inr ⟨hng0, hngNs, hdr, Rhdr, n, hrc1, hmHdr, ?_⟩
    cases n with
    | zero => exact False.elim hlp
    | succ n1 =>
      dsimp only [sfDecDrainLoopSpec, FullWpDecode.sfCps] at hlp ⊢
      rcases hlp with ⟨hdr1, R1, hm1, hbr1⟩
      have hHdrNm : (LeanObjHdr.bytesRep.atPtr ngPfx (lkMkCtorHdr 1 2 8) ⋆
          (LkLiveHeapExtCore rt H ⋆ cell64 (ngPfx + 8#64) 1#64 ⋆ cell64 (ngPfx + 16#64) s ⋆
           cell64 (ngPfx + 24#64) hashV ⋆ region (ngPfx + 32#64) (allocCap 32 - 32) ⋆
           sObj.atPtr s ⋆ P)) m := by
        have h1 := hNmS'; dsimp only [nmObj] at h1; rw [hNAt] at h1; fperm h1
      have hEqHdr1 : hdr1 = lkMkCtorHdr 1 2 8 := sfHdr_agree hm1 hHdrNm
      refine ⟨hdr1, R1, hm1, ?_⟩; rw [hEqHdr1] at hbr1 ⊢
      rw [ite_eq_right (by decide : (lkMkCtorHdr 1 2 8).tag ≠ 249#8)] at hbr1 ⊢
      rcases hbr1 with ⟨htle, cs, hcsLen, hcsLp⟩; refine ⟨htle, cs, hcsLen, ?_⟩
      have hcs2 : cs.length = 2 := by simpa [lkMkCtorHdr] using hcsLen
      rcases cs with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> try (simp at hcs2)
      rcases hcsLp with ⟨⟨Rc0, hmc0⟩, hStep0⟩
      have hc0Eq : c0 = 1#64 := by
        have h1 : (cell64 (ngPfx + 8#64) 1#64 ⋆
            (LkLiveHeapExtCore rt H ⋆ LeanObjHdr.bytesRep.atPtr ngPfx (lkMkCtorHdr 1 2 8) ⋆
             cell64 (ngPfx + 16#64) s ⋆ cell64 (ngPfx + 24#64) hashV ⋆
             region (ngPfx + 32#64) (allocCap 32 - 32) ⋆ sObj.atPtr s ⋆ P)) m := by
          have t := hNmS'; dsimp only [nmObj] at t; rw [hNAt] at t; fperm t
        exact sfCell64_agree (by simpa using hmc0) h1
      subst hc0Eq; refine ⟨⟨Rc0, hmc0⟩, ?_⟩
      dsimp only [FullWpDecode.sfCps, sfDecChildGenSpec] at hStep0 ⊢
      rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))] at hStep0 ⊢
      rcases hStep0 with ⟨hok0, Rw0, hmw0, hkw0⟩
      obtain ⟨mW0, hmw0Eq, hRw0⟩ := sep_tighten_r hmw0
      refine ⟨hok0, Eq mW0, hmw0Eq, fun m1a hm1a => ?_⟩
      have hm1aEq : m1a = m := by
        obtain ⟨mC0, mR0, hu0, _, hC0, hR0⟩ := sep_iff.mp hmw0Eq
        obtain ⟨mC1, mR1, hu1, _, hC1, hR1⟩ := sep_iff.mp hm1a
        subst hR0; subst hR1; rw [← hu1, ← hu0, hC1.symm.trans hC0]
      subst m1a
      rcases hkw0 m (sep_mono_r (fun _ h => h ▸ hRw0) hm1a) with ⟨⟨Rc1, hmc1⟩, hStep1⟩
      have h16 : ngPfx + 8#64 + BitVec.ofNat 64 (1 * 8) = ngPfx + 16#64 := by
        rw [BitVec.add_assoc]; rfl
      have hc1Eq : c1 = s := by
        rw [h16] at hmc1; exact sfCell64_agree hmc1 hSAtCell
      subst c1; refine ⟨⟨Rc1, hmc1⟩, ?_⟩
      dsimp only [FullWpDecode.sfCps, sfDecChildGenSpec] at hStep1 ⊢
      have hNotScS : ¬ (s = 0#64 ∨ isTaggedScalar s = true) := fun h => by
        rcases h with rfl | ht
        · exact hs0 rfl
        · rw [hsNs] at ht; cases ht
      rw [ite_eq_right hNotScS] at hStep1 ⊢
      rcases hStep1 with ⟨hdrS, RhS, hmHS, hBrS⟩
      have hHdrS : (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
          (LkLiveHeapExtCore rt H ⋆ nmObj.atPtr ngPfx ⋆ cell64 (s + 8#64) 14#64 ⋆
           cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
           bytes (s + 32#64) lkKernelFreshBytes ⋆
           region (s + 46#64) (allocCap 46 - 46) ⋆ P)) m := by
        have t := hNmS'; dsimp only [sObj] at t; rw [hSAt] at t; fperm t
      have hEqHdrS : hdrS = lkStrHdr := sfHdr_agree hmHS hHdrS
      refine ⟨hdrS, RhS, hmHS, ?_⟩; rw [hEqHdrS] at hBrS ⊢
      rw [ite_eq_left (by rfl : lkStrHdr.rc = 1#32)] at hBrS ⊢
      have hPushOut := sfLiveExtCore_delPush_pres (P := nmObj.atPtr ngPfx ⋆ sObj.atPtr s ⋆ P)
        (by fperm hNmS') hOwn hBrS
      refine sfDelPushGenSpec_mono _ _ _ _ _ _ hPushOut
        fun ⟨okP, ⟨⟩⟩ m1 ⟨⟨hokP, hok1, Rw1, hmw1, hkw1⟩, hSt1⟩ => ?_
      refine ⟨hokP, hok1, ?_⟩
      obtain ⟨regs1, live1, rm1, addrs1, dsR1, dsC1, hnd1, hdom1, hwf1, hdl1, hdc1, hdsNe1,
        hlenR1, h128_1, hfit1, hlvDs1, hm1Full, hOwn1, hLivePres1⟩ := hSt1 hokP
      obtain ⟨mW1, hmw1Eq, hRw1⟩ := sep_tighten_r hmw1
      refine ⟨Eq mW1, hmw1Eq, fun m1b hm1b => ?_⟩
      have hNmReg1b : (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆
          array64 rm1.delStack (s :: dsR1) ⋆ region (rm1.delStack + 128#64) (dsC1 - 128) ⋆
          lkHeapObjsMem H addrs1 ⋆ region ngPfx (allocCap 32) ⋆ sObj.atPtr s ⋆ P) m1b := by
        have h1 : ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆
            array64 rm1.delStack (s :: dsR1) ⋆ region (rm1.delStack + 128#64) (dsC1 - 128) ⋆
            lkHeapObjsMem H addrs1 ⋆ sObj.atPtr s ⋆ P ⋆
            LeanObjHdr.bytesRep.atPtr ngPfx (lkMkCtorHdr 1 2 8) ⋆
            cell64 (ngPfx + 8#64) 1#64 ⋆ cell64 (ngPfx + 24#64) hashV ⋆
            region (ngPfx + 32#64) (allocCap 32 - 32)) ⋆ cell64 (ngPfx + 16#64) s) m1 := by
          dsimp only [nmObj] at hm1Full; rw [hNAt] at hm1Full; fperm hm1Full
        rw [h16] at hmw1Eq hm1b
        have hRep := sep_sameDom_replace
          (dom := fun k => ∃ i < 8, k = (ngPfx + 16#64) + BitVec.ofNat 64 i)
          (fun _ hc => region_mem_iff (cell64_to_region8 hc))
          (fun _ hc => region_mem_iff (cell64_to_region8 hc)) h1 hmw1Eq hm1b
        let nmObj1 : LkHeapObj :=
          { hdr := lkMkCtorHdr 1 2 8, cap := allocCap 32
          , pay := .ctor [1#64, 1#64] (scalarToBytes i64 hashV) }
        obtain ⟨hNWf1, _, hNAt1⟩ := sfNameMkStr_ctorObj_atPtr (p := ngPfx) (pre := 1#64) (s := 1#64)
          (hash := hashV) (cap2 := allocCap 32) (by decide) (by decide)
        have h2 := sep_mono (P := nmObj1.atPtr ngPfx)
          (fun _ hx => lkHeapObj_atPtr_to_region hNWf1 rfl
            (by change 8 ≤ allocCap 32; decide) (by change allocCap 32 ≤ 2 ^ 64; decide) hx)
          (by dsimp only [nmObj1]; rw [hNAt1]; fperm hRep)
        fperm h2
      rcases hkw1 m1b (sep_mono_r (fun _ h => h ▸ hRw1) hm1b) with
        ⟨hok1, w0, capNm, regs1b, live1b, rm1b, Rfree1, hcur1, hle8_1, hfitNm, hlvNm1,
         hlo1, hloLt1, hmFree1, hkFree1⟩
      have hlvNm1_eq : live1 ngPfx = some (allocCap 32) :=
        hLivePres1 ngPfx (allocCap 32) (fun regs live R hmR => (hLivePriv hngNe1 regs live R hmR).1)
      have hlvS1_eq : live1 s = some (allocCap 46) :=
        hLivePres1 s (allocCap 46)
          (fun regs live R hmR => (hLivePriv hngNe1 regs live R hmR).2 s _ hSAtCell)
      obtain ⟨mF1a, hm1aEq, hF1a⟩ := sep_tighten_r (by fperm hNmReg1b :
        (MultiHeapInv rt regs1 live1 ⋆ (lkRtMetaMem rt rm1 ⋆
          (array64 rm1.delStack (s :: dsR1) ⋆ region (rm1.delStack + 128#64) (dsC1 - 128) ⋆
           lkHeapObjsMem H addrs1 ⋆ region ngPfx (allocCap 32) ⋆ sObj.atPtr s ⋆ P))) m1b)
      obtain ⟨mF1b, hm1bEq, hF1b⟩ := sep_tighten_r (by fperm hmFree1 :
        (MultiHeapInv rt regs1b live1b ⋆ (lkRtMetaMem rt rm1b ⋆
          cell64 ngPfx w0 ⋆ region (ngPfx + 8#64) (capNm - 8) ⋆ Rfree1)) m1b)
      obtain ⟨rfl, rfl, hF1Eq⟩ := multiHeapInv_det_split hm1aEq hm1bEq
      subst hF1Eq
      have hCapNmEq : capNm = allocCap 32 := Option.some.inj (hlvNm1.symm.trans hlvNm1_eq)
      subst hCapNmEq
      obtain ⟨mRm1a, hRm1aEq, hRm1a⟩ := sep_tighten_r hF1a
      obtain ⟨mRm1b, hRm1bEq, hRm1b⟩ := sep_tighten_r (by fperm hF1b :
        (lkRtMetaMem rt rm1b ⋆ (cell64 ngPfx w0 ⋆ region (ngPfx + 8#64) (allocCap 32 - 8) ⋆
          Rfree1)) mF1a)
      have hRm1Eq := lkRtMetaMem_det_split hRm1aEq hRm1bEq
      subst hRm1Eq
      have hRmFields1 := lkRtMetaMem_same_fields hRm1aEq hRm1bEq
      obtain ⟨mReg1a, hReg1aEq, hReg1a⟩ := sep_tighten_r (by fperm hRm1a :
        (region ngPfx (allocCap 32) ⋆ (array64 rm1.delStack (s :: dsR1) ⋆
          region (rm1.delStack + 128#64) (dsC1 - 128) ⋆
          lkHeapObjsMem H addrs1 ⋆ sObj.atPtr s ⋆ P)) mRm1a)
      obtain ⟨mReg1b, hReg1bEq, hReg1b⟩ := sep_tighten_r (by fperm hRm1b :
        ((cell64 ngPfx w0 ⋆ region (ngPfx + 8#64) (allocCap 32 - 8)) ⋆ Rfree1) mRm1a)
      have hReg1Eq : mReg1a = mReg1b :=
        sep_fixedDom_cancel (hasFixedDom_region ngPfx (allocCap 32))
          (fun _ hx k => by
            have hr : region ngPfx (allocCap 32) _ :=
              reg_merge_d (by decide) (by decide)
                (sep_mono (fun _ hc => cell64_to_region8 hc) hx)
            exact region_mem_iff hr k) hReg1aEq hReg1bEq
      subst hReg1Eq
      have hdl1b : rm1b.delLen ≠ 0 := fun hz => by
        have heq := congrArg BitVec.toNat hRmFields1.2.2.1; rw [hdl1, hz] at heq; simp at heq
      have hCoreDisjNm : (∀ q o, H q = some o → q ≠ ngPfx ∧
          ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ ngPfx) ∧ rm1.delStack ≠ ngPfx := by
        obtain ⟨_, _, _, _, hMhOnly, _⟩ := sep_iff.mp hm1aEq
        have hNmP : (region ngPfx (allocCap 32) ⋆ lkHeapObjsMem H addrs1 ⋆
            array64 rm1.delStack (s :: dsR1) ⋆
            (region (rm1.delStack + 128#64) (dsC1 - 128) ⋆ sObj.atPtr s ⋆ P)) mRm1a := by
          fperm hRm1a
        refine ⟨fun q o hqo => ?_, fun heq => ?_⟩
        · have hqm := (hdom1 q).mp ⟨o, hqo⟩
          have hqp : q ≠ ngPfx := fun heq => by
            subst heq
            exact sep_disjoint_mem_ne (by fperm hNmP : (region q (allocCap 32) ⋆
              (lkHeapObjsMem H addrs1 ⋆ (array64 rm1.delStack (s :: dsR1) ⋆
                region (rm1.delStack + 128#64) (dsC1 - 128) ⋆ sObj.atPtr s ⋆ P))) mRm1a)
              (fun _ hr => region_mem_base (by decide) hr)
              (fun _ ho => sep_mem_of_left ho fun _ h => lkHeapObjsMem_obj_mem hqm hqo h) rfl
          refine ⟨hqp, fun mpD lcap hmb => ?_⟩
          have w := hwf1 q o hqo
          have hl16 : 16 ≤ lcap := multiHeapInv_live_ge16 hMhOnly (w.2.2.2.2.2.2.2 mpD lcap hmb).2.2
          exact fun heq => by
            subst heq
            exact sep_disjoint_mem_ne (by fperm hNmP : (region mpD (allocCap 32) ⋆
              (lkHeapObjsMem H addrs1 ⋆ (array64 rm1.delStack (s :: dsR1) ⋆
                region (rm1.delStack + 128#64) (dsC1 - 128) ⋆ sObj.atPtr s ⋆ P))) mRm1a)
              (fun _ hr => region_mem_base (by decide) hr)
              (fun _ ho => sep_mem_of_left ho fun _ h =>
                lkHeapObjsMem_mpz_mem hqm hqo hmb w.2.2.2.2.2.1 (by omega) h) rfl
        · exact sep_disjoint_mem_ne (by rw [← heq] at hNmP; fperm hNmP :
            (region rm1.delStack (allocCap 32) ⋆ (array64 rm1.delStack (s :: dsR1) ⋆
              (lkHeapObjsMem H addrs1 ⋆ region (rm1.delStack + 128#64) (dsC1 - 128) ⋆
               sObj.atPtr s ⋆ P))) mRm1a)
            (fun _ hr => region_mem_base (by decide) hr)
            (fun _ ha => sep_mem_of_left ha fun _ h => mem_dom_of_array64_pos (by simp) h) rfl
      have hmFree1Eq : (cell64 ngPfx w0 ⋆ region (ngPfx + 8#64) (allocCap 32 - 8) ⋆
          MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1b ⋆ Eq mReg1a) m1b := by
        obtain ⟨m1x, _, hu1x, hd1x, h1x, rfl⟩ := sep_iff.mp hm1aEq
        obtain ⟨m2x, _, hu2x, hd2x, h2x, rfl⟩ := sep_iff.mp hRm1bEq
        have t : (MultiHeapInv rt regs1 live1 ⋆ (lkRtMetaMem rt rm1b ⋆
            ((cell64 ngPfx w0 ⋆ region (ngPfx + 8#64) (allocCap 32 - 8)) ⋆ Eq mReg1a))) m1b :=
          sep_iff.mpr ⟨m1x, mF1a, hu1x, hd1x, h1x,
            sep_iff.mpr ⟨m2x, mRm1a, hu2x, hd2x, h2x, hReg1bEq⟩⟩
        fperm t
      refine ⟨hok1, w0, allocCap 32, regs1, live1, rm1b, Eq mReg1a,
        hcur1, hle8_1, hfitNm, hlvNm1, hlo1, hloLt1, hmFree1Eq, fun regs2 m2 hgeom2 => ?_⟩
      have hk2 := hkFree1 regs2 m2 hgeom2
      rw [dite_eq_right hdl1b] at hk2 ⊢
      refine ⟨hk2.1, fun hm2 => ?_⟩
      have hdl1b_eq : rm1b.delLen = 1 := by
        have heq := congrArg BitVec.toNat hRmFields1.2.2.1; rw [hdl1] at heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2.1] at heq; exact heq.symm
      have hm2Full : (MultiHeapInv rt regs2 (live1.erase ngPfx) ⋆
          lkRtMetaMem rt { rm1b with liveObjs := rm1b.liveObjs - 1, delLen := 0 } ⋆
          array64 rm1.delStack (s :: dsR1) ⋆ region (rm1.delStack + 128#64) (dsC1 - 128) ⋆
          lkHeapObjsMem H addrs1 ⋆ sObj.atPtr s ⋆ P) m2 := by
        rw [hdl1b_eq] at hm2
        have t := sep_mono_r (fun _ h => h ▸ hReg1a) hm2; fperm t
      rcases hk2.2 (sep_mono_r (fun _ h => h ▸ hReg1b) hm2) with
        ⟨ds2, Rd2, hle2, hfitDs2, hmDs2, hlp2⟩
      refine ⟨ds2, Rd2, hle2, hfitDs2, hmDs2, ?_⟩
      have hPopS : ds2[rm1b.delLen - 1]'(by omega) = s := by
        have hidx0 : rm1b.delLen - 1 = 0 := by omega
        cases ds2 with
        | nil => simp at hle2; omega
        | cons d0 _ =>
          simp only [hidx0, List.getElem_cons_zero]
          rw [array64_cons] at hmDs2
          have hsCell : (cell64 rm1.delStack s ⋆
              (MultiHeapInv rt regs2 (live1.erase ngPfx) ⋆
               lkRtMetaMem rt { rm1b with liveObjs := rm1b.liveObjs - 1, delLen := 0 } ⋆
               array64 (rm1.delStack + 8#64) dsR1 ⋆
               region (rm1.delStack + 128#64) (dsC1 - 128) ⋆
               lkHeapObjsMem H addrs1 ⋆ sObj.atPtr s ⋆ P)) m2 := by
            rw [array64_cons] at hm2Full; fperm hm2Full
          rw [← hRmFields1.2.1] at hmDs2
          exact c64_eq_d (a := rm1.delStack) (m := m2) (by framecalc using hmDs2) ⟨_, hsCell⟩
      rw [hPopS] at hlp2 ⊢
      have hKeptLive1 : ∀ bp ∈ kept, live1 bp.2 = some (allocCap bp.1.toNat) := fun bp hbp => by
        obtain ⟨regsB, liveB, RB, hmB, hlvB⟩ := hOwn1 bp hbp
        obtain ⟨_, hm1Eq, _⟩ := sep_tighten_r (by fperm hm1Full :
          (MultiHeapInv rt regs1 live1 ⋆ (lkRtMetaMem rt rm1 ⋆
            array64 rm1.delStack (s :: dsR1) ⋆ region (rm1.delStack + 128#64) (dsC1 - 128) ⋆
            lkHeapObjsMem H addrs1 ⋆ nmObj.atPtr ngPfx ⋆ sObj.atPtr s ⋆ P)) m1)
        obtain ⟨_, hmBEq, _⟩ := sep_tighten_r hmB
        obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hm1Eq hmBEq
        rwa [hlvEq]
      have hStep2 := sfDecDrain_step2_str (hsObj := sObj) rfl hSWf hSAt hNmNeS hnd1 hdom1 hwf1
        hdc1 hdsNe1 hlenR1 h128_1 hfit1 hlvDs1 hlvS1_eq
        ⟨hRmFields1.2.1, hRmFields1.2.2.2.1, hRmFields1.2.2.2.2.2.1, hRmFields1.2.2.2.2.2.2⟩
        hCoreDisjNm hKeptLive1 hNeKeptNm hNeKeptS hm2Full hlp2
      exact sfDecDrainLoopSpec_mono rt n1 s m2 _ _
        (fun ⟨r, ⟨⟩⟩ m3 ⟨hq, F', hC3, hO3, hL3⟩ =>
          ⟨hq, F', hC3, hO3, fun q cq hqP hq0 regs' live' R' hm' =>
            have hqNm : q ≠ ngPfx := fun heq => by
              subst heq
              have hRegNm := sep_mono (P := nmObj.atPtr q)
                (fun _ hx => lkHeapObj_atPtr_to_region hNWf rfl (by change 8 ≤ allocCap 32; decide)
                  (by change allocCap 32 ≤ 2 ^ 64; decide) hx)
                (by fperm hNmS' : (nmObj.atPtr q ⋆ (P ⋆ (LkLiveHeapExtCore rt H ⋆ sObj.atPtr s))) m)
              exact sep_disjoint_mem_ne hRegNm
                (fun _ hr => region_mem_base (by change 0 < allocCap 32; decide) hr)
                (fun _ hp => sep_mem_of_left hp hqP) rfl
            have hqS : q ≠ s := fun heq => by
              subst heq
              have hRegS := sep_mono (P := sObj.atPtr q)
                (fun _ hx => lkHeapObj_atPtr_to_region hSWf rfl (by decide) (by decide) hx)
                (by fperm hNmS' :
                  (sObj.atPtr q ⋆ (P ⋆ (LkLiveHeapExtCore rt H ⋆ nmObj.atPtr ngPfx))) m)
              exact sep_disjoint_mem_ne hRegS (fun _ hr => region_mem_base (by decide) hr)
                (fun _ hp => sep_mem_of_left hp hqP) rfl
            hL3 q cq hqNm hqS (hLivePres1 q cq hq0) regs' live' R' hm'⟩)
        hStep2


/-! ## 2. Clean Cache Teardown (`sfExprMapDestroyGenSpec`, `sfExprPsetDestroyGenSpec`) -/

end

private theorem sfExprMapClearSlots_empty_iff {rt es : BitVec 64} {Fc : Mem 64 → Prop} :
    ∀ (done rem : List LkExprMapEntryVal) (m : Mem 64) (K : Mem 64 → Prop),
      (∀ e ∈ rem, e.state ≠ 1#32) →
      (sfExprMapClearSlotsGenSpec rt es Fc done rem m K ↔ K m)
  | _, [], _, _, _ => Iff.rfl
  | done, e :: rest, m, K, hall => by
    dsimp only [sfExprMapClearSlotsGenSpec]
    rw [ite_eq_right (hall e List.mem_cons_self)]
    exact sfExprMapClearSlots_empty_iff (done ++ [e]) rest m K
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem sfExprPsetClearSlots_empty_iff {rt es : BitVec 64} {Fc : Mem 64 → Prop} :
    ∀ (done rem : List LkExprPairEntryVal) (m : Mem 64) (K : Mem 64 → Prop),
      (∀ e ∈ rem, e.state ≠ 1#64) →
      (sfExprPsetClearSlotsGenSpec rt es Fc done rem m K ↔ K m)
  | _, [], _, _, _ => Iff.rfl
  | done, e :: rest, m, K, hall => by
    dsimp only [sfExprPsetClearSlotsGenSpec]
    rw [ite_eq_right (hall e List.mem_cons_self)]
    exact sfExprPsetClearSlots_empty_iff (done ++ [e]) rest m K
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem live_q_of_extCore {rt q : BitVec 64} {cq : Nat} {H : LkHeapMap}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hCore : (LkLiveHeapExtCore rt H ⋆ R) m)
    (hq0 : ∀ regs live R0, (MultiHeapInv rt regs live ⋆ R0) m → live q = some cq) :
    ∃ regs live R0, (MultiHeapInv rt regs live ⋆ R0) m ∧ live q = some cq := by
  obtain ⟨mC, mR, huC, hdC, ⟨regs0, live0, rm0, addrs0, dsR0, dsC0, _, _, _, _, _, _, hmC0⟩, _⟩ :=
    sep_iff.mp hCore
  have hMh0 : (MultiHeapInv rt regs0 live0 ⋆
      (lkRtMetaMem rt rm0 ⋆ lkDelStackMem rm0 [] dsR0 dsC0 ⋆
       lkHeapObjsMem H addrs0 ⋆ Eq mR)) m := by
    have t := sep_iff.mpr ⟨mC, mR, huC, hdC, hmC0, rfl⟩; fperm t
  exact ⟨regs0, live0, _, hMh0, hq0 regs0 live0 _ hMh0⟩

private theorem live_q_elim {rt q : BitVec 64} {cq : Nat} {m : Mem 64}
    (h : ∃ regs live R, (MultiHeapInv rt regs live ⋆ R) m ∧ live q = some cq) :
    ∀ regs' live' R', (MultiHeapInv rt regs' live' ⋆ R') m → live' q = some cq := by
  rcases h with ⟨regsA, liveA, RA, hA, hlvA⟩
  intro regs' live' R' hm'
  obtain ⟨_, hAEq, _⟩ := sep_tighten_r hA
  obtain ⟨_, h'Eq, _⟩ := sep_tighten_r hm'
  obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hAEq h'Eq
  rwa [← hlvEq]

public section

/-- **Real Zero-Mock Clean `LkExprMap` Destroy Preservation**: handles BOTH empty (`es = 0#64`)
AND allocated empty-slot (`es ≠ 0#64`, genuinely calling `c0MheapFreeSpec`!) caches, preserving
`LkLiveHeapExtCore rt H`, `P`, `kept`, and `live` on every pointer inside `P`! -/
theorem sfExprMapDestroyGenSpec_pres_clean {rt mp : BitVec 64} {H : LkHeapMap}
    {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post []}
    (hCore : (LkLiveHeapExtCore rt H ⋆ sfCleanExprMapMem mp ⋆ P) m)
    (hLiveEs : ∀ es cap Rm, (cell64 mp es ⋆ cell64 (mp + 8#64) cap ⋆ Rm) m → es ≠ 0#64 →
      ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m → live es = some (allocCap (cap.toNat * 24)))
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hDisj : ∀ bp ∈ kept, ∀ mP, P mP → bp.2 ∈ mP)
    (hDest : sfExprMapDestroyGenSpec (rt, mp, ()) m Q (fun _ _ _ _ => False)) :
    sfExprMapDestroyGenSpec (rt, mp, ()) m
      (fun () m' => Q () m' ∧
        (LkLiveHeapExtCore rt H ⋆ lkExprMapHdrMem mp 0#64 0#64 0#64 ⋆ P) m' ∧
        SfScratchOwned (sfScratchOwn rt) kept m' ∧
        ∀ q cq, (∀ mP, P mP → q ∈ mP) →
          (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
          ∀ regs' live' R', (MultiHeapInv rt regs' live' ⋆ R') m' → live' q = some cq)
      (fun _ _ _ _ => False) := by
  have hLocK : SfHeapExtCoreLocal rt (SfScratchOwned (sfScratchOwn rt) kept) :=
    sfScratchOwned_extLocal
      (fun sz p => sfHeapExtCoreLocal_of_coreLocal (sfScratchOwn_local rt sz p)) kept
  obtain ⟨mM, mRest, huM, hdM, ⟨es0, cap0, len0, hMbr⟩, hRest⟩ := sep_iff.mp
    (by fperm hCore : (sfCleanExprMapMem mp ⋆ (LkLiveHeapExtCore rt H ⋆ P)) m)
  rcases hDest with ⟨es, cap, len, R, hbr⟩
  by_cases hes0 : es0 = 0#64
  · rw [ite_eq_left hes0] at hMbr; subst hes0
    have hHdr0 : (lkExprMapHdrMem mp 0#64 cap0 len0 ⋆ (LkLiveHeapExtCore rt H ⋆ P)) m :=
      sep_iff.mpr ⟨mM, mRest, huM, hdM, hMbr, hRest⟩
    have hesEq : es = 0#64 := by
      by_cases hes : es = 0#64
      · exact hes
      · rw [ite_eq_right hes] at hbr; rcases hbr with ⟨_, _, _, hm1, _⟩
        unfold lkExprMapHdrMem at hm1 hHdr0
        exact c64_eq_d (a := mp) (m := m) (by framecalc using hm1) (by framecalc using hHdr0)
    subst hesEq; rw [ite_eq_left rfl] at hbr
    rcases hbr with ⟨hmR, hk⟩
    obtain ⟨mR, hmREq, hR⟩ := sep_tighten_r hmR
    refine ⟨0#64, cap, len, Eq mR, ?_⟩; rw [ite_eq_left rfl]
    refine ⟨hmREq, fun m' hm' => ?_⟩
    obtain ⟨hRep, hOwn'⟩ := sep_sameDom_replace_extCoreLocal hLocK
      (dom := fun k => ∃ i < 24, k = mp + BitVec.ofNat 64 i)
      (fun _ h => region_mem_iff (lkExprMapHdrMem_region24_d h))
      (fun _ h => region_mem_iff (lkExprMapHdrMem_region24_d h))
      (by fperm hHdr0) hmREq hm' hOwn
    refine ⟨hk m' (sep_mono_r (fun _ h => h ▸ hR) hm'), by fperm hRep, hOwn',
      fun q cq _ hq0 => live_q_elim (sep_sameDom_replace_extCoreLocal
        (live_eq_of_extCoreLocal_q (rt := rt) (q := q) (cq := cq))
        (dom := fun k => ∃ i < 24, k = mp + BitVec.ofNat 64 i)
        (fun _ h => region_mem_iff (lkExprMapHdrMem_region24_d h))
        (fun _ h => region_mem_iff (lkExprMapHdrMem_region24_d h))
        (by fperm hHdr0) hmREq hm'
        (live_q_of_extCore
          (by fperm hCore : (LkLiveHeapExtCore rt H ⋆ (sfCleanExprMapMem mp ⋆ P)) m)
          hq0)).2⟩
  · rw [ite_eq_right hes0] at hMbr
    rcases hMbr with ⟨slots0, hcap0, hleCap0, hfitCap0, hposCap0, hEmpty0, hm0⟩
    have hm0All : (lkExprMapHdrMem mp es0 cap0 len0 ⋆ lkExprMapEntriesMem es0 slots0 ⋆
        region (es0 + BitVec.ofNat 64 (slots0.length * 24))
          (allocCap (slots0.length * 24) - slots0.length * 24) ⋆
        LkLiveHeapExtCore rt H ⋆ P) m := by
      have t := sep_iff.mpr ⟨mM, mRest, huM, hdM, hm0, hRest⟩; fperm t
    have hesEq : es = es0 := by
      by_cases hes : es = 0#64
      · rw [ite_eq_left hes] at hbr; subst hes
        unfold lkExprMapHdrMem at hbr hm0All
        have hbr1 := hbr.1
        exact c64_eq_d (a := mp) (m := m) (by framecalc using hbr1) (by framecalc using hm0All)
      · rw [ite_eq_right hes] at hbr; rcases hbr with ⟨_, _, _, hm1, _⟩
        unfold lkExprMapHdrMem at hm1 hm0All
        exact c64_eq_d (a := mp) (m := m) (by framecalc using hm1) (by framecalc using hm0All)
    subst hesEq; rw [ite_eq_right hes0] at hbr
    rcases hbr with ⟨slots, hcap, hfitSl, hmSl, hlp⟩
    have hcapEq : cap = cap0 := by
      unfold lkExprMapHdrMem at hmSl hm0All
      exact c64_eq_d (a := mp + 8#64) (m := m) (by framecalc using hmSl) (by framecalc using hm0All)
    subst hcapEq
    have hSlotsEq : slots = slots0 :=
      lkExprMapEntriesMem_det (hcap.symm.trans hcap0) (by fperm hmSl) (by fperm hm0All)
    subst hSlotsEq
    have hRegEs : (LkLiveHeapExtCore rt H ⋆ region es (allocCap (slots.length * 24)) ⋆
        (lkExprMapHdrMem mp es cap len0 ⋆ P)) m := by
      have h1 := sep_mono (P := lkExprMapEntriesMem es slots)
        (fun _ hx => lkExprMapEntriesMem_region (by omega) hx)
        (by fperm hm0All : (lkExprMapEntriesMem es slots ⋆
          (lkExprMapHdrMem mp es cap len0 ⋆
           region (es + BitVec.ofNat 64 (slots.length * 24))
             (allocCap (slots.length * 24) - slots.length * 24) ⋆
           LkLiveHeapExtCore rt H ⋆ P)) m)
      have h2 := sep_mono (fun _ hx => reg_merge_d (by omega) hfitCap0 hx)
        (by fperm h1 : ((region es (slots.length * 24) ⋆
          region (es + BitVec.ofNat 64 (slots.length * 24))
            (allocCap (slots.length * 24) - slots.length * 24)) ⋆
          (LkLiveHeapExtCore rt H ⋆ lkExprMapHdrMem mp es cap len0 ⋆ P)) m)
      fperm h2
    have hNePEs : ∀ q, (∀ mP, P mP → q ∈ mP) → q ≠ es := fun q hqP heq => by
      subst heq
      exact sep_disjoint_mem_ne (by fperm hRegEs : (region q (allocCap (slots.length * 24)) ⋆
        (P ⋆ (LkLiveHeapExtCore rt H ⋆ lkExprMapHdrMem mp q cap len0))) m)
        (fun _ hr => region_mem_base hposCap0 hr)
        (fun _ hp => sep_mem_of_left hp hqP) rfl
    have hNeKeptEs : ∀ bp ∈ kept, bp.2 ≠ es := fun bp hbp => hNePEs bp.2 (hDisj bp hbp)
    rw [sfExprMapClearSlots_empty_iff [] slots m _ hEmpty0] at hlp
    rcases hlp with ⟨R1, hm1, hk2⟩
    obtain ⟨mR1, hm1Eq, hR1⟩ := sep_tighten_r hm1
    refine ⟨es, cap, len, R, ?_⟩; rw [ite_eq_right hes0]
    refine ⟨slots, hcap, hfitSl, hmSl, ?_⟩
    rw [sfExprMapClearSlots_empty_iff [] slots m _ hEmpty0]
    refine ⟨Eq mR1, hm1Eq, fun m2 hm2 => ?_⟩
    have hLiveEs0 : ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m →
        live es = some (allocCap (slots.length * 24)) := fun regs live R hmMh => by
      have hEsCap : (cell64 mp es ⋆ cell64 (mp + 8#64) cap ⋆
          (cell64 (mp + 16#64) len0 ⋆ lkExprMapEntriesMem es slots ⋆
           region (es + BitVec.ofNat 64 (slots.length * 24))
             (allocCap (slots.length * 24) - slots.length * 24) ⋆
           LkLiveHeapExtCore rt H ⋆ P)) m := by
        unfold lkExprMapHdrMem at hm0All; fperm hm0All
      have hlv := hLiveEs es cap _ hEsCap hes0 regs live R hmMh
      rwa [hcap] at hlv
    have hLiveEs2 : ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m2 →
        live es = some (allocCap (slots.length * 24)) :=
      live_q_elim (sep_sameDom_replace_extCoreLocal
        (live_eq_of_extCoreLocal_q (rt := rt) (q := es) (cq := allocCap (slots.length * 24)))
        (dom := fun k => ∃ i < 24, k = mp + BitVec.ofNat 64 i)
        (fun _ h => region_mem_iff (lkExprMapHdrMem_region24_d h))
        (fun _ h => region_mem_iff (lkExprMapHdrMem_region24_d h))
        (by fperm hRegEs) hm1Eq hm2
        (live_q_of_extCore
          (by fperm hCore : (LkLiveHeapExtCore rt H ⋆ (sfCleanExprMapMem mp ⋆ P)) m)
          hLiveEs0)).2
    obtain ⟨hRep2, hOwn2⟩ := sep_sameDom_replace_extCoreLocal hLocK
      (dom := fun k => ∃ i < 24, k = mp + BitVec.ofNat 64 i)
      (fun _ h => region_mem_iff (lkExprMapHdrMem_region24_d h))
      (fun _ h => region_mem_iff (lkExprMapHdrMem_region24_d h))
      (by fperm hRegEs) hm1Eq hm2 hOwn
    have hFreeOut := sfLiveExtCore_free_raw hes0 hposCap0 (by fperm hRep2) hLiveEs2 hOwn2 hNeKeptEs
      (hk2 m2 (sep_mono_r (fun _ h => h ▸ hR1) hm2))
    refine c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hFreeOut
      fun () m3 ⟨⟨R2, hm3, hk4⟩, hCore3, hOwn3, hLive3⟩ => ?_
    obtain ⟨mR2, hm3Eq, hR2⟩ := sep_tighten_r hm3
    refine ⟨Eq mR2, hm3Eq, fun m4 hm4 => ?_⟩
    obtain ⟨hRep4, hOwn4⟩ := sep_sameDom_replace_extCoreLocal hLocK
      (dom := fun k => ∃ i < 24, k = mp + BitVec.ofNat 64 i)
      (fun _ h => region_mem_iff (lkExprMapHdrMem_region24_d h))
      (fun _ h => region_mem_iff (lkExprMapHdrMem_region24_d h))
      (by fperm hCore3) hm3Eq hm4 hOwn3
    refine ⟨hk4 m4 (sep_mono_r (fun _ h => h ▸ hR2) hm4), by fperm hRep4, hOwn4,
      fun q cq hqP hq0 => ?_⟩
    have hLive2q : ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m2 → live q = some cq :=
      live_q_elim (sep_sameDom_replace_extCoreLocal
        (live_eq_of_extCoreLocal_q (rt := rt) (q := q) (cq := cq))
        (dom := fun k => ∃ i < 24, k = mp + BitVec.ofNat 64 i)
        (fun _ h => region_mem_iff (lkExprMapHdrMem_region24_d h))
        (fun _ h => region_mem_iff (lkExprMapHdrMem_region24_d h))
        (by fperm hRegEs) hm1Eq hm2
        (live_q_of_extCore
          (by fperm hCore : (LkLiveHeapExtCore rt H ⋆ (sfCleanExprMapMem mp ⋆ P)) m)
          hq0)).2
    have hLive3q := hLive3 q cq (hNePEs q hqP) hLive2q
    exact live_q_elim (sep_sameDom_replace_extCoreLocal
      (live_eq_of_extCoreLocal_q (rt := rt) (q := q) (cq := cq))
      (dom := fun k => ∃ i < 24, k = mp + BitVec.ofNat 64 i)
      (fun _ h => region_mem_iff (lkExprMapHdrMem_region24_d h))
      (fun _ h => region_mem_iff (lkExprMapHdrMem_region24_d h))
      (by fperm hCore3) hm3Eq hm4
      (live_q_of_extCore (by fperm hCore3 :
        (LkLiveHeapExtCore rt H ⋆ (lkExprMapHdrMem mp es cap 0#64 ⋆ P)) m3) hLive3q)).2

/-- **Real Zero-Mock Clean `LkExprPset` Destroy Preservation**: handles BOTH empty (`es = 0#64`)
AND allocated empty-slot (`es ≠ 0#64`, genuinely calling `c0MheapFreeSpec`!) caches, preserving
`LkLiveHeapExtCore rt H`, `P`, `kept`, and `live` on every pointer inside `P`! -/
theorem sfExprPsetDestroyGenSpec_pres_clean {rt sp : BitVec 64} {H : LkHeapMap}
    {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post []}
    (hCore : (LkLiveHeapExtCore rt H ⋆ sfCleanExprPsetMem sp ⋆ P) m)
    (hLiveEs : ∀ es cap Rm, (cell64 sp es ⋆ cell64 (sp + 8#64) cap ⋆ Rm) m → es ≠ 0#64 →
      ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m → live es = some (allocCap (cap.toNat * 32)))
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hDisj : ∀ bp ∈ kept, ∀ mP, P mP → bp.2 ∈ mP)
    (hDest : sfExprPsetDestroyGenSpec (rt, sp, ()) m Q (fun _ _ _ _ => False)) :
    sfExprPsetDestroyGenSpec (rt, sp, ()) m
      (fun () m' => Q () m' ∧
        (LkLiveHeapExtCore rt H ⋆ lkExprPsetHdrMem sp 0#64 0#64 0#64 ⋆ P) m' ∧
        SfScratchOwned (sfScratchOwn rt) kept m' ∧
        ∀ q cq, (∀ mP, P mP → q ∈ mP) →
          (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
          ∀ regs' live' R', (MultiHeapInv rt regs' live' ⋆ R') m' → live' q = some cq)
      (fun _ _ _ _ => False) := by
  have hLocK : SfHeapExtCoreLocal rt (SfScratchOwned (sfScratchOwn rt) kept) :=
    sfScratchOwned_extLocal
      (fun sz p => sfHeapExtCoreLocal_of_coreLocal (sfScratchOwn_local rt sz p)) kept
  obtain ⟨mM, mRest, huM, hdM, ⟨es0, cap0, len0, hMbr⟩, hRest⟩ := sep_iff.mp
    (by fperm hCore : (sfCleanExprPsetMem sp ⋆ (LkLiveHeapExtCore rt H ⋆ P)) m)
  rcases hDest with ⟨es, cap, len, R, hbr⟩
  by_cases hes0 : es0 = 0#64
  · rw [ite_eq_left hes0] at hMbr; subst hes0
    have hHdr0 : (lkExprPsetHdrMem sp 0#64 cap0 len0 ⋆ (LkLiveHeapExtCore rt H ⋆ P)) m :=
      sep_iff.mpr ⟨mM, mRest, huM, hdM, hMbr, hRest⟩
    have hesEq : es = 0#64 := by
      by_cases hes : es = 0#64
      · exact hes
      · rw [ite_eq_right hes] at hbr; rcases hbr with ⟨_, _, _, hm1, _⟩
        unfold lkExprPsetHdrMem at hm1 hHdr0
        exact c64_eq_d (a := sp) (m := m) (by framecalc using hm1) (by framecalc using hHdr0)
    subst hesEq; rw [ite_eq_left rfl] at hbr
    rcases hbr with ⟨hmR, hk⟩
    obtain ⟨mR, hmREq, hR⟩ := sep_tighten_r hmR
    refine ⟨0#64, cap, len, Eq mR, ?_⟩; rw [ite_eq_left rfl]
    refine ⟨hmREq, fun m' hm' => ?_⟩
    obtain ⟨hRep, hOwn'⟩ := sep_sameDom_replace_extCoreLocal hLocK
      (dom := fun k => ∃ i < 24, k = sp + BitVec.ofNat 64 i)
      (fun _ h => region_mem_iff (lkExprPsetHdrMem_region24_d h))
      (fun _ h => region_mem_iff (lkExprPsetHdrMem_region24_d h))
      (by fperm hHdr0) hmREq hm' hOwn
    refine ⟨hk m' (sep_mono_r (fun _ h => h ▸ hR) hm'), by fperm hRep, hOwn',
      fun q cq _ hq0 => live_q_elim (sep_sameDom_replace_extCoreLocal
        (live_eq_of_extCoreLocal_q (rt := rt) (q := q) (cq := cq))
        (dom := fun k => ∃ i < 24, k = sp + BitVec.ofNat 64 i)
        (fun _ h => region_mem_iff (lkExprPsetHdrMem_region24_d h))
        (fun _ h => region_mem_iff (lkExprPsetHdrMem_region24_d h))
        (by fperm hHdr0) hmREq hm'
        (live_q_of_extCore
          (by fperm hCore : (LkLiveHeapExtCore rt H ⋆ (sfCleanExprPsetMem sp ⋆ P)) m)
          hq0)).2⟩
  · rw [ite_eq_right hes0] at hMbr
    rcases hMbr with ⟨slots0, hcap0, hleCap0, hfitCap0, hposCap0, hEmpty0, hm0⟩
    have hm0All : (lkExprPsetHdrMem sp es0 cap0 len0 ⋆ lkExprPsetEntriesMem es0 slots0 ⋆
        region (es0 + BitVec.ofNat 64 (slots0.length * 32))
          (allocCap (slots0.length * 32) - slots0.length * 32) ⋆
        LkLiveHeapExtCore rt H ⋆ P) m := by
      have t := sep_iff.mpr ⟨mM, mRest, huM, hdM, hm0, hRest⟩; fperm t
    have hesEq : es = es0 := by
      by_cases hes : es = 0#64
      · rw [ite_eq_left hes] at hbr; subst hes
        unfold lkExprPsetHdrMem at hbr hm0All
        have hbr1 := hbr.1
        exact c64_eq_d (a := sp) (m := m) (by framecalc using hbr1) (by framecalc using hm0All)
      · rw [ite_eq_right hes] at hbr; rcases hbr with ⟨_, _, _, hm1, _⟩
        unfold lkExprPsetHdrMem at hm1 hm0All
        exact c64_eq_d (a := sp) (m := m) (by framecalc using hm1) (by framecalc using hm0All)
    subst hesEq; rw [ite_eq_right hes0] at hbr
    rcases hbr with ⟨slots, hcap, hfitSl, hmSl, hlp⟩
    have hcapEq : cap = cap0 := by
      unfold lkExprPsetHdrMem at hmSl hm0All
      exact c64_eq_d (a := sp + 8#64) (m := m) (by framecalc using hmSl) (by framecalc using hm0All)
    subst hcapEq
    have hSlotsEq : slots = slots0 :=
      lkExprPsetEntriesMem_det (hcap.symm.trans hcap0) (by fperm hmSl) (by fperm hm0All)
    subst hSlotsEq
    have hRegEs : (LkLiveHeapExtCore rt H ⋆ region es (allocCap (slots.length * 32)) ⋆
        (lkExprPsetHdrMem sp es cap len0 ⋆ P)) m := by
      have h1 := sep_mono (P := lkExprPsetEntriesMem es slots)
        (fun _ hx => lkExprPsetEntriesMem_region (by omega) hx)
        (by fperm hm0All : (lkExprPsetEntriesMem es slots ⋆
          (lkExprPsetHdrMem sp es cap len0 ⋆
           region (es + BitVec.ofNat 64 (slots.length * 32))
             (allocCap (slots.length * 32) - slots.length * 32) ⋆
           LkLiveHeapExtCore rt H ⋆ P)) m)
      have h2 := sep_mono (fun _ hx => reg_merge_d (by omega) hfitCap0 hx)
        (by fperm h1 : ((region es (slots.length * 32) ⋆
          region (es + BitVec.ofNat 64 (slots.length * 32))
            (allocCap (slots.length * 32) - slots.length * 32)) ⋆
          (LkLiveHeapExtCore rt H ⋆ lkExprPsetHdrMem sp es cap len0 ⋆ P)) m)
      fperm h2
    have hNePEs : ∀ q, (∀ mP, P mP → q ∈ mP) → q ≠ es := fun q hqP heq => by
      subst heq
      exact sep_disjoint_mem_ne (by fperm hRegEs : (region q (allocCap (slots.length * 32)) ⋆
        (P ⋆ (LkLiveHeapExtCore rt H ⋆ lkExprPsetHdrMem sp q cap len0))) m)
        (fun _ hr => region_mem_base hposCap0 hr)
        (fun _ hp => sep_mem_of_left hp hqP) rfl
    have hNeKeptEs : ∀ bp ∈ kept, bp.2 ≠ es := fun bp hbp => hNePEs bp.2 (hDisj bp hbp)
    rw [sfExprPsetClearSlots_empty_iff [] slots m _ hEmpty0] at hlp
    rcases hlp with ⟨R1, hm1, hk2⟩
    obtain ⟨mR1, hm1Eq, hR1⟩ := sep_tighten_r hm1
    refine ⟨es, cap, len, R, ?_⟩; rw [ite_eq_right hes0]
    refine ⟨slots, hcap, hfitSl, hmSl, ?_⟩
    rw [sfExprPsetClearSlots_empty_iff [] slots m _ hEmpty0]
    refine ⟨Eq mR1, hm1Eq, fun m2 hm2 => ?_⟩
    have hLiveEs0 : ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m →
        live es = some (allocCap (slots.length * 32)) := fun regs live R hmMh => by
      have hEsCap : (cell64 sp es ⋆ cell64 (sp + 8#64) cap ⋆
          (cell64 (sp + 16#64) len0 ⋆ lkExprPsetEntriesMem es slots ⋆
           region (es + BitVec.ofNat 64 (slots.length * 32))
             (allocCap (slots.length * 32) - slots.length * 32) ⋆
           LkLiveHeapExtCore rt H ⋆ P)) m := by
        unfold lkExprPsetHdrMem at hm0All; fperm hm0All
      have hlv := hLiveEs es cap _ hEsCap hes0 regs live R hmMh
      rwa [hcap] at hlv
    have hLiveEs2 : ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m2 →
        live es = some (allocCap (slots.length * 32)) :=
      live_q_elim (sep_sameDom_replace_extCoreLocal
        (live_eq_of_extCoreLocal_q (rt := rt) (q := es) (cq := allocCap (slots.length * 32)))
        (dom := fun k => ∃ i < 24, k = sp + BitVec.ofNat 64 i)
        (fun _ h => region_mem_iff (lkExprPsetHdrMem_region24_d h))
        (fun _ h => region_mem_iff (lkExprPsetHdrMem_region24_d h))
        (by fperm hRegEs) hm1Eq hm2
        (live_q_of_extCore
          (by fperm hCore : (LkLiveHeapExtCore rt H ⋆ (sfCleanExprPsetMem sp ⋆ P)) m)
          hLiveEs0)).2
    obtain ⟨hRep2, hOwn2⟩ := sep_sameDom_replace_extCoreLocal hLocK
      (dom := fun k => ∃ i < 24, k = sp + BitVec.ofNat 64 i)
      (fun _ h => region_mem_iff (lkExprPsetHdrMem_region24_d h))
      (fun _ h => region_mem_iff (lkExprPsetHdrMem_region24_d h))
      (by fperm hRegEs) hm1Eq hm2 hOwn
    have hFreeOut := sfLiveExtCore_free_raw hes0 hposCap0 (by fperm hRep2) hLiveEs2 hOwn2 hNeKeptEs
      (hk2 m2 (sep_mono_r (fun _ h => h ▸ hR1) hm2))
    refine c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hFreeOut
      fun () m3 ⟨⟨R2, hm3, hk4⟩, hCore3, hOwn3, hLive3⟩ => ?_
    obtain ⟨mR2, hm3Eq, hR2⟩ := sep_tighten_r hm3
    refine ⟨Eq mR2, hm3Eq, fun m4 hm4 => ?_⟩
    obtain ⟨hRep4, hOwn4⟩ := sep_sameDom_replace_extCoreLocal hLocK
      (dom := fun k => ∃ i < 24, k = sp + BitVec.ofNat 64 i)
      (fun _ h => region_mem_iff (lkExprPsetHdrMem_region24_d h))
      (fun _ h => region_mem_iff (lkExprPsetHdrMem_region24_d h))
      (by fperm hCore3) hm3Eq hm4 hOwn3
    refine ⟨hk4 m4 (sep_mono_r (fun _ h => h ▸ hR2) hm4), by fperm hRep4, hOwn4,
      fun q cq hqP hq0 => ?_⟩
    have hLive2q : ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m2 → live q = some cq :=
      live_q_elim (sep_sameDom_replace_extCoreLocal
        (live_eq_of_extCoreLocal_q (rt := rt) (q := q) (cq := cq))
        (dom := fun k => ∃ i < 24, k = sp + BitVec.ofNat 64 i)
        (fun _ h => region_mem_iff (lkExprPsetHdrMem_region24_d h))
        (fun _ h => region_mem_iff (lkExprPsetHdrMem_region24_d h))
        (by fperm hRegEs) hm1Eq hm2
        (live_q_of_extCore
          (by fperm hCore : (LkLiveHeapExtCore rt H ⋆ (sfCleanExprPsetMem sp ⋆ P)) m)
          hq0)).2
    have hLive3q := hLive3 q cq (hNePEs q hqP) hLive2q
    exact live_q_elim (sep_sameDom_replace_extCoreLocal
      (live_eq_of_extCoreLocal_q (rt := rt) (q := q) (cq := cq))
      (dom := fun k => ∃ i < 24, k = sp + BitVec.ofNat 64 i)
      (fun _ h => region_mem_iff (lkExprPsetHdrMem_region24_d h))
      (fun _ h => region_mem_iff (lkExprPsetHdrMem_region24_d h))
      (by fperm hCore3) hm3Eq hm4
      (live_q_of_extCore (by fperm hCore3 :
        (LkLiveHeapExtCore rt H ⋆ (lkExprPsetHdrMem sp es cap 0#64 ⋆ P)) m3) hLive3q)).2

/-! ## 3. `sfTcStateDestroyGenSpec` Framing & Zero-Mock `sfTcStateExtFrameOk_real` -/

theorem sfTcStateDestroyGenSpec_mono : SpecMono sfTcStateDestroyGenSpec := by
  rintro ⟨st, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, R, hm, hk⟩ imp
  refine ⟨rt, R, hm, ?_⟩
  rcases hk with ⟨pfx, nxt, Rn, hmn, hkn⟩
  refine ⟨pfx, nxt, Rn, hmn, fun m1 hm1 => sfDecGenSpec_mono _ _ _ _ _ _ (hkn m1 hm1) fun _ m2 h2 =>
    sfExprMapDestroyGenSpec_mono _ _ _ _ _ _ h2 fun () m3 h3 =>
      sfExprMapDestroyGenSpec_mono _ _ _ _ _ _ h3 fun () m4 h4 =>
        sfExprMapDestroyGenSpec_mono _ _ _ _ _ _ h4 fun () m5 h5 =>
          sfExprMapDestroyGenSpec_mono _ _ _ _ _ _ h5 fun () m6 h6 =>
            sfExprMapDestroyGenSpec_mono _ _ _ _ _ _ h6 fun () m7 h7 =>
              sfExprPsetDestroyGenSpec_mono _ _ _ _ _ _ h7 fun () m8 h8 =>
                sfExprPsetDestroyGenSpec_mono _ _ _ _ _ _ h8 fun () m9 ⟨e0, v0, R8, hm8, hk8⟩ =>
                  ⟨e0, v0, R8, hm8, fun m10 hm10 => imp () m10 (hk8 m10 hm10)⟩⟩

end

private def sfCleanExprMapAt (mp es cap len : BitVec 64) : Mem 64 → Prop :=
  fun m =>
    if es = 0#64 then lkExprMapHdrMem mp 0#64 cap len m
    else
      ∃ (slots : List LkExprMapEntryVal),
        let cCap := allocCap (slots.length * 24)
        cap.toNat = slots.length ∧ slots.length * 24 ≤ cCap ∧ cCap ≤ 2 ^ 64 ∧ 0 < cCap ∧
        (∀ e ∈ slots, e.state ≠ 1#32) ∧
        (lkExprMapHdrMem mp es cap len ⋆ lkExprMapEntriesMem es slots ⋆
         region (es + BitVec.ofNat 64 (slots.length * 24)) (cCap - slots.length * 24)) m

private def sfCleanExprPsetAt (sp es cap len : BitVec 64) : Mem 64 → Prop :=
  fun m =>
    if es = 0#64 then lkExprPsetHdrMem sp 0#64 cap len m
    else
      ∃ (slots : List LkExprPairEntryVal),
        let cCap := allocCap (slots.length * 32)
        cap.toNat = slots.length ∧ slots.length * 32 ≤ cCap ∧ cCap ≤ 2 ^ 64 ∧ 0 < cCap ∧
        (∀ e ∈ slots, e.state ≠ 1#64) ∧
        (lkExprPsetHdrMem sp es cap len ⋆ lkExprPsetEntriesMem es slots ⋆
         region (es + BitVec.ofNat 64 (slots.length * 32)) (cCap - slots.length * 32)) m

private theorem sfCleanExprMapAt_mem_es {mp es cap len : BitVec 64} {m : Mem 64}
    (hes : es ≠ 0#64) (h : sfCleanExprMapAt mp es cap len m) : es ∈ m := by
  unfold sfCleanExprMapAt at h; rw [ite_eq_right hes] at h
  rcases h with ⟨slots, _, hle, hfit, hpos, _, hm⟩
  have h1 := sep_mono (P := lkExprMapEntriesMem es slots)
    (fun _ hx => lkExprMapEntriesMem_region (by omega) hx)
    (by fperm hm : (lkExprMapEntriesMem es slots ⋆
      (region (es + BitVec.ofNat 64 (slots.length * 24))
        (allocCap (slots.length * 24) - slots.length * 24) ⋆
       lkExprMapHdrMem mp es cap len)) m)
  have h2 := sep_mono (fun _ hx => reg_merge_d (by omega) hfit hx)
    (by fperm h1 : ((region es (slots.length * 24) ⋆
      region (es + BitVec.ofNat 64 (slots.length * 24))
        (allocCap (slots.length * 24) - slots.length * 24)) ⋆
      lkExprMapHdrMem mp es cap len) m)
  exact sep_mem_of_left h2 fun _ hr => region_mem_base hpos hr

private theorem sfCleanExprPsetAt_mem_es {sp es cap len : BitVec 64} {m : Mem 64}
    (hes : es ≠ 0#64) (h : sfCleanExprPsetAt sp es cap len m) : es ∈ m := by
  unfold sfCleanExprPsetAt at h; rw [ite_eq_right hes] at h
  rcases h with ⟨slots, _, hle, hfit, hpos, _, hm⟩
  have h1 := sep_mono (P := lkExprPsetEntriesMem es slots)
    (fun _ hx => lkExprPsetEntriesMem_region (by omega) hx)
    (by fperm hm : (lkExprPsetEntriesMem es slots ⋆
      (region (es + BitVec.ofNat 64 (slots.length * 32))
        (allocCap (slots.length * 32) - slots.length * 32) ⋆
       lkExprPsetHdrMem sp es cap len)) m)
  have h2 := sep_mono (fun _ hx => reg_merge_d (by omega) hfit hx)
    (by fperm h1 : ((region es (slots.length * 32) ⋆
      region (es + BitVec.ofNat 64 (slots.length * 32))
        (allocCap (slots.length * 32) - slots.length * 32)) ⋆
      lkExprPsetHdrMem sp es cap len) m)
  exact sep_mem_of_left h2 fun _ hr => region_mem_base hpos hr

private theorem sfCleanExprMapAt_hdr {mp es cap len : BitVec 64} {m : Mem 64}
    (h : sfCleanExprMapAt mp es cap len m) :
    ∃ R, (cell64 mp es ⋆ cell64 (mp + 8#64) cap ⋆ R) m := by
  unfold sfCleanExprMapAt at h
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at h; subst hes; unfold lkExprMapHdrMem at h; exact ⟨_, by fperm h⟩
  · rw [ite_eq_right hes] at h; rcases h with ⟨_, _, _, _, _, _, hm⟩
    unfold lkExprMapHdrMem at hm; exact ⟨_, by fperm hm⟩

private theorem sfCleanExprPsetAt_hdr {sp es cap len : BitVec 64} {m : Mem 64}
    (h : sfCleanExprPsetAt sp es cap len m) :
    ∃ R, (cell64 sp es ⋆ cell64 (sp + 8#64) cap ⋆ R) m := by
  unfold sfCleanExprPsetAt at h
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at h; subst hes; unfold lkExprPsetHdrMem at h; exact ⟨_, by fperm h⟩
  · rw [ite_eq_right hes] at h; rcases h with ⟨_, _, _, _, _, _, hm⟩
    unfold lkExprPsetHdrMem at hm; exact ⟨_, by fperm hm⟩

private theorem sfCleanExprMapAt_step {rt mp es cap len : BitVec 64} {H : LkHeapMap}
    {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post []}
    (hCore : (LkLiveHeapExtCore rt H ⋆ sfCleanExprMapAt mp es cap len ⋆ P) m)
    (hLive : es ≠ 0#64 → ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m →
      live es = some (allocCap (cap.toNat * 24)))
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hDisj : ∀ bp ∈ kept, ∀ mP, P mP → bp.2 ∈ mP)
    (hDest : sfExprMapDestroyGenSpec (rt, mp, ()) m Q (fun _ _ _ _ => False)) :
    sfExprMapDestroyGenSpec (rt, mp, ()) m
      (fun () m' => Q () m' ∧
        (LkLiveHeapExtCore rt H ⋆ lkExprMapHdrMem mp 0#64 0#64 0#64 ⋆ P) m' ∧
        SfScratchOwned (sfScratchOwn rt) kept m' ∧
        ∀ q cq, (∀ mP, P mP → q ∈ mP) →
          (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
          ∀ regs' live' R', (MultiHeapInv rt regs' live' ⋆ R') m' → live' q = some cq)
      (fun _ _ _ _ => False) := by
  have hMem : (LkLiveHeapExtCore rt H ⋆ sfCleanExprMapMem mp ⋆ P) m := by
    have h1 := sep_mono (P := sfCleanExprMapAt mp es cap len) (P' := sfCleanExprMapMem mp)
      (fun _ hx => ⟨es, cap, len, hx⟩)
      (by fperm hCore : (sfCleanExprMapAt mp es cap len ⋆ (LkLiveHeapExtCore rt H ⋆ P)) m)
    fperm h1
  refine sfExprMapDestroyGenSpec_pres_clean hMem ?_ hOwn hDisj hDest
  intro es' cap' Rm hC hes' regs live R hmMh
  obtain ⟨mA, mR, hu, hd, hAt, _⟩ := sep_iff.mp
    (by fperm hCore : (sfCleanExprMapAt mp es cap len ⋆ (LkLiveHeapExtCore rt H ⋆ P)) m)
  obtain ⟨Rh, hRh⟩ := sfCleanExprMapAt_hdr hAt
  have hInM : (cell64 mp es ⋆ cell64 (mp + 8#64) cap ⋆ (Rh ⋆ Eq mR)) m := by
    have t := sep_iff.mpr ⟨mA, mR, hu, hd, hRh, rfl⟩; fperm t
  have hesEq : es' = es :=
    c64_eq_d (a := mp) (m := m) (by framecalc using hC) (by framecalc using hInM)
  have hcapEq : cap' = cap :=
    c64_eq_d (a := mp + 8#64) (m := m) (by framecalc using hC) (by framecalc using hInM)
  subst hesEq; subst hcapEq
  exact hLive hes' regs live R hmMh

private theorem sfCleanExprPsetAt_step {rt sp es cap len : BitVec 64} {H : LkHeapMap}
    {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post []}
    (hCore : (LkLiveHeapExtCore rt H ⋆ sfCleanExprPsetAt sp es cap len ⋆ P) m)
    (hLive : es ≠ 0#64 → ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m →
      live es = some (allocCap (cap.toNat * 32)))
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hDisj : ∀ bp ∈ kept, ∀ mP, P mP → bp.2 ∈ mP)
    (hDest : sfExprPsetDestroyGenSpec (rt, sp, ()) m Q (fun _ _ _ _ => False)) :
    sfExprPsetDestroyGenSpec (rt, sp, ()) m
      (fun () m' => Q () m' ∧
        (LkLiveHeapExtCore rt H ⋆ lkExprPsetHdrMem sp 0#64 0#64 0#64 ⋆ P) m' ∧
        SfScratchOwned (sfScratchOwn rt) kept m' ∧
        ∀ q cq, (∀ mP, P mP → q ∈ mP) →
          (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
          ∀ regs' live' R', (MultiHeapInv rt regs' live' ⋆ R') m' → live' q = some cq)
      (fun _ _ _ _ => False) := by
  have hMem : (LkLiveHeapExtCore rt H ⋆ sfCleanExprPsetMem sp ⋆ P) m := by
    have h1 := sep_mono (P := sfCleanExprPsetAt sp es cap len) (P' := sfCleanExprPsetMem sp)
      (fun _ hx => ⟨es, cap, len, hx⟩)
      (by fperm hCore : (sfCleanExprPsetAt sp es cap len ⋆ (LkLiveHeapExtCore rt H ⋆ P)) m)
    fperm h1
  refine sfExprPsetDestroyGenSpec_pres_clean hMem ?_ hOwn hDisj hDest
  intro es' cap' Rm hC hes' regs live R hmMh
  obtain ⟨mA, mR, hu, hd, hAt, _⟩ := sep_iff.mp
    (by fperm hCore : (sfCleanExprPsetAt sp es cap len ⋆ (LkLiveHeapExtCore rt H ⋆ P)) m)
  obtain ⟨Rh, hRh⟩ := sfCleanExprPsetAt_hdr hAt
  have hInM : (cell64 sp es ⋆ cell64 (sp + 8#64) cap ⋆ (Rh ⋆ Eq mR)) m := by
    have t := sep_iff.mpr ⟨mA, mR, hu, hd, hRh, rfl⟩; fperm t
  have hesEq : es' = es :=
    c64_eq_d (a := sp) (m := m) (by framecalc using hC) (by framecalc using hInM)
  have hcapEq : cap' = cap :=
    c64_eq_d (a := sp + 8#64) (m := m) (by framecalc using hC) (by framecalc using hInM)
  subst hesEq; subst hcapEq
  exact hLive hes' regs live R hmMh

private theorem sfClean_unpack_maps {stRaw rt pool envPtr : BitVec 64} {m : Mem 64}
    (h : sfTcStateCleanMem stRaw rt pool envPtr m) :
    ∃ (ngPfx ngIdx envVer : BitVec 64)
      (e0 c0 l0 e1 c1 l1 e2 c2 l2 e3 c3 l3 e4 c4 l4 p0 pc0 pl0 p1 pc1 pl1 : BitVec 64),
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
       sfNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆
       sfCleanExprMapAt (stRaw + 40#64) e0 c0 l0 ⋆ sfCleanExprMapAt (stRaw + 64#64) e1 c1 l1 ⋆
       sfCleanExprMapAt (stRaw + 88#64) e2 c2 l2 ⋆ sfCleanExprMapAt (stRaw + 112#64) e3 c3 l3 ⋆
       sfCleanExprMapAt (stRaw + 136#64) e4 c4 l4 ⋆
       sfCleanExprPsetAt (stRaw + 160#64) p0 pc0 pl0 ⋆
       sfCleanExprPsetAt (stRaw + 184#64) p1 pc1 pl1 ⋆
       cell64 (stRaw + 208#64) envVer ⋆ sfCleanNgenPrivMem ngPfx) m := by
  rcases h with ⟨ngPfx, ngIdx, envVer, hm⟩
  have pullMap : ∀ {mp : BitVec 64} {Q : Mem 64 → Prop} {mx : Mem 64},
      (sfCleanExprMapMem mp ⋆ Q) mx →
      ∃ es cap len, (sfCleanExprMapAt mp es cap len ⋆ Q) mx := by
    intro mp Q mx hmx
    obtain ⟨ma, mb, hu, hd, ⟨es, cap, len, ha⟩, hb⟩ := sep_iff.mp hmx
    exact ⟨es, cap, len, sep_iff.mpr ⟨ma, mb, hu, hd, ha, hb⟩⟩
  have pullPset : ∀ {sp : BitVec 64} {Q : Mem 64 → Prop} {mx : Mem 64},
      (sfCleanExprPsetMem sp ⋆ Q) mx →
      ∃ es cap len, (sfCleanExprPsetAt sp es cap len ⋆ Q) mx := by
    intro sp Q mx hmx
    obtain ⟨ma, mb, hu, hd, ⟨es, cap, len, ha⟩, hb⟩ := sep_iff.mp hmx
    exact ⟨es, cap, len, sep_iff.mpr ⟨ma, mb, hu, hd, ha, hb⟩⟩
  let hdr := cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
    sfNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cell64 (stRaw + 208#64) envVer ⋆
    sfCleanNgenPrivMem ngPfx
  obtain ⟨e0, c0, l0, h0⟩ := pullMap (mp := stRaw + 40#64) (by dsimp only [hdr]; fperm hm :
    (sfCleanExprMapMem (stRaw + 40#64) ⋆ (sfCleanExprMapMem (stRaw + 64#64) ⋆
      sfCleanExprMapMem (stRaw + 88#64) ⋆ sfCleanExprMapMem (stRaw + 112#64) ⋆
      sfCleanExprMapMem (stRaw + 136#64) ⋆ sfCleanExprPsetMem (stRaw + 160#64) ⋆
      sfCleanExprPsetMem (stRaw + 184#64) ⋆ hdr)) m)
  obtain ⟨e1, c1, l1, h1⟩ := pullMap (mp := stRaw + 64#64) (by fperm h0 :
    (sfCleanExprMapMem (stRaw + 64#64) ⋆ (sfCleanExprMapAt (stRaw + 40#64) e0 c0 l0 ⋆
      sfCleanExprMapMem (stRaw + 88#64) ⋆ sfCleanExprMapMem (stRaw + 112#64) ⋆
      sfCleanExprMapMem (stRaw + 136#64) ⋆ sfCleanExprPsetMem (stRaw + 160#64) ⋆
      sfCleanExprPsetMem (stRaw + 184#64) ⋆ hdr)) m)
  obtain ⟨e2, c2, l2, h2⟩ := pullMap (mp := stRaw + 88#64) (by fperm h1 :
    (sfCleanExprMapMem (stRaw + 88#64) ⋆ (sfCleanExprMapAt (stRaw + 40#64) e0 c0 l0 ⋆
      sfCleanExprMapAt (stRaw + 64#64) e1 c1 l1 ⋆ sfCleanExprMapMem (stRaw + 112#64) ⋆
      sfCleanExprMapMem (stRaw + 136#64) ⋆ sfCleanExprPsetMem (stRaw + 160#64) ⋆
      sfCleanExprPsetMem (stRaw + 184#64) ⋆ hdr)) m)
  obtain ⟨e3, c3, l3, h3⟩ := pullMap (mp := stRaw + 112#64) (by fperm h2 :
    (sfCleanExprMapMem (stRaw + 112#64) ⋆ (sfCleanExprMapAt (stRaw + 40#64) e0 c0 l0 ⋆
      sfCleanExprMapAt (stRaw + 64#64) e1 c1 l1 ⋆ sfCleanExprMapAt (stRaw + 88#64) e2 c2 l2 ⋆
      sfCleanExprMapMem (stRaw + 136#64) ⋆ sfCleanExprPsetMem (stRaw + 160#64) ⋆
      sfCleanExprPsetMem (stRaw + 184#64) ⋆ hdr)) m)
  obtain ⟨e4, c4, l4, h4⟩ := pullMap (mp := stRaw + 136#64) (by fperm h3 :
    (sfCleanExprMapMem (stRaw + 136#64) ⋆ (sfCleanExprMapAt (stRaw + 40#64) e0 c0 l0 ⋆
      sfCleanExprMapAt (stRaw + 64#64) e1 c1 l1 ⋆ sfCleanExprMapAt (stRaw + 88#64) e2 c2 l2 ⋆
      sfCleanExprMapAt (stRaw + 112#64) e3 c3 l3 ⋆ sfCleanExprPsetMem (stRaw + 160#64) ⋆
      sfCleanExprPsetMem (stRaw + 184#64) ⋆ hdr)) m)
  obtain ⟨p0, pc0, pl0, h5⟩ := pullPset (sp := stRaw + 160#64) (by fperm h4 :
    (sfCleanExprPsetMem (stRaw + 160#64) ⋆ (sfCleanExprMapAt (stRaw + 40#64) e0 c0 l0 ⋆
      sfCleanExprMapAt (stRaw + 64#64) e1 c1 l1 ⋆ sfCleanExprMapAt (stRaw + 88#64) e2 c2 l2 ⋆
      sfCleanExprMapAt (stRaw + 112#64) e3 c3 l3 ⋆ sfCleanExprMapAt (stRaw + 136#64) e4 c4 l4 ⋆
      sfCleanExprPsetMem (stRaw + 184#64) ⋆ hdr)) m)
  obtain ⟨p1, pc1, pl1, h6⟩ := pullPset (sp := stRaw + 184#64) (by fperm h5 :
    (sfCleanExprPsetMem (stRaw + 184#64) ⋆ (sfCleanExprMapAt (stRaw + 40#64) e0 c0 l0 ⋆
      sfCleanExprMapAt (stRaw + 64#64) e1 c1 l1 ⋆ sfCleanExprMapAt (stRaw + 88#64) e2 c2 l2 ⋆
      sfCleanExprMapAt (stRaw + 112#64) e3 c3 l3 ⋆ sfCleanExprMapAt (stRaw + 136#64) e4 c4 l4 ⋆
      sfCleanExprPsetAt (stRaw + 160#64) p0 pc0 pl0 ⋆ hdr)) m)
  exact ⟨ngPfx, ngIdx, envVer, e0, c0, l0, e1, c1, l1, e2, c2, l2, e3, c3, l3, e4, c4, l4,
    p0, pc0, pl0, p1, pc1, pl1, by dsimp only [hdr] at h6; fperm h6⟩

private theorem sfPriv_map_live {rt stRaw off es cap len : BitVec 64} {m : Mem 64}
    (hoff : off ∈ ([40#64, 64#64, 88#64, 112#64, 136#64] : List (BitVec 64)))
    (hOwn : sfTcStatePrivOwn rt stRaw m)
    (hAt : m =*> sfCleanExprMapAt (stRaw + off) es cap len) :
    es ≠ 0#64 → ∀ regs live Rm, (MultiHeapInv rt regs live ⋆ Rm) m →
      live es = some (allocCap (cap.toNat * 24)) := by
  intro hes regs live Rm hmMh
  obtain ⟨regsO, liveO, RO, hmO, _, hMpO, _⟩ := hOwn
  obtain ⟨_, hmOEq, _⟩ := sep_tighten_r hmO
  obtain ⟨_, hmEq, _⟩ := sep_tighten_r hmMh
  obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hmOEq hmEq
  rw [← hlvEq]
  obtain ⟨R, hAtR⟩ := hAt
  obtain ⟨mA, mR, hu, hd, ha, _⟩ := sep_iff.mp hAtR
  obtain ⟨Rh, hRh⟩ := sfCleanExprMapAt_hdr ha
  have hIn : (cell64 (stRaw + off) es ⋆ cell64 (stRaw + off + 8#64) cap ⋆ (Rh ⋆ Eq mR)) m := by
    have t := sep_iff.mpr ⟨mA, mR, hu, hd, hRh, rfl⟩; fperm t
  exact hMpO off hoff es cap _ hIn hes

private theorem sfPriv_pset_live {rt stRaw off es cap len : BitVec 64} {m : Mem 64}
    (hoff : off ∈ ([160#64, 184#64] : List (BitVec 64)))
    (hOwn : sfTcStatePrivOwn rt stRaw m)
    (hAt : m =*> sfCleanExprPsetAt (stRaw + off) es cap len) :
    es ≠ 0#64 → ∀ regs live Rm, (MultiHeapInv rt regs live ⋆ Rm) m →
      live es = some (allocCap (cap.toNat * 32)) := by
  intro hes regs live Rm hmMh
  obtain ⟨regsO, liveO, RO, hmO, _, _, hPsO⟩ := hOwn
  obtain ⟨_, hmOEq, _⟩ := sep_tighten_r hmO
  obtain ⟨_, hmEq, _⟩ := sep_tighten_r hmMh
  obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hmOEq hmEq
  rw [← hlvEq]
  obtain ⟨R, hAtR⟩ := hAt
  obtain ⟨mA, mR, hu, hd, ha, _⟩ := sep_iff.mp hAtR
  obtain ⟨Rh, hRh⟩ := sfCleanExprPsetAt_hdr ha
  have hIn : (cell64 (stRaw + off) es ⋆ cell64 (stRaw + off + 8#64) cap ⋆ (Rh ⋆ Eq mR)) m := by
    have t := sep_iff.mpr ⟨mA, mR, hu, hd, hRh, rfl⟩; fperm t
  exact hPsO off hoff es cap _ hIn hes

private theorem sfDisj_with_stRaw {stRaw rt : BitVec 64} {P : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    (hDisj : SfScratchDisjFromTcState stRaw P kept) :
    ∀ bp ∈ kept, ∀ mx, (mx =*> (cell64 stRaw rt ⋆ P)) → bp.2 ∈ mx := by
  intro bp hbp mx ⟨Q, hmx⟩
  rcases hDisj bp hbp with hSt | hP
  · rw [hSt]
    exact sep_mem_of_left (by fperm hmx : (cell64 stRaw rt ⋆ (P ⋆ Q)) mx) (fun _ => cell64_mem_base)
  · exact sep_mem_of_left (by fperm hmx : (P ⋆ (cell64 stRaw rt ⋆ Q)) mx) hP

public section

/-- **Real Zero-Mock Freeing `lk_tc_state_destroy` Preservation**:
destroys a clean-cache `sfTcStateCleanMem stRaw rt pool envPtr` using verbatim
`FullWpL1Dec.sfTcStateDestroyGenSpec` (genuinely freeing `rc = 1` `"_kernel_fresh"` `(nm, s)` AND
any allocated empty-slot cache arrays!), returning `region stRaw 216` while preserving
`LkLiveHeapExtCore rt H`, `P`, and `kept`! -/
theorem sfTcStateDestroyGenSpec_pres_clean {rt : BitVec 64} {H : LkHeapMap}
    {stRaw pool envPtr : BitVec 64} {P F : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post []}
    (hCore : (LkLiveHeapExtCore rt H ⋆ sfTcStateCleanMem stRaw rt pool envPtr ⋆ P ⋆ F) m)
    (hPriv : sfTcStatePrivOwn rt stRaw m)
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hDisj : SfScratchDisjFromTcState stRaw P kept)
    (hDest : sfTcStateDestroyGenSpec (stRaw, ()) m Q (fun _ _ _ _ => False)) :
    sfTcStateDestroyGenSpec (stRaw, ()) m
      (fun () m' => Q () m' ∧
        ∃ (H' : LkHeapMap) (F' : Mem 64 → Prop),
          H ⊆_heap H' ∧
          (LkLiveHeapExtCore rt H' ⋆ region stRaw 216 ⋆ P ⋆ F') m' ∧
          SfScratchOwned (sfScratchOwn rt) kept m')
      (fun _ _ _ _ => False) := by
  have hLocK : SfHeapExtCoreLocal rt (SfScratchOwned (sfScratchOwn rt) kept) :=
    sfScratchOwned_extLocal
      (fun sz p => sfHeapExtCoreLocal_of_coreLocal (sfScratchOwn_local rt sz p)) kept
  obtain ⟨mSt, mRest0, huSt, hdSt, hStClean, hRest0⟩ := sep_iff.mp
    (by fperm hCore : (sfTcStateCleanMem stRaw rt pool envPtr ⋆ (LkLiveHeapExtCore rt H ⋆ P ⋆ F)) m)
  obtain ⟨ngPfx, ngIdx, envVer, e0, c0, l0, e1, c1, l1, e2, c2, l2, e3, c3, l3, e4, c4, l4,
    p0, pc0, pl0, p1, pc1, pl1, hStFlat⟩ := sfClean_unpack_maps hStClean
  let M0 := sfCleanExprMapAt (stRaw + 40#64) e0 c0 l0
  let M1 := sfCleanExprMapAt (stRaw + 64#64) e1 c1 l1
  let M2 := sfCleanExprMapAt (stRaw + 88#64) e2 c2 l2
  let M3 := sfCleanExprMapAt (stRaw + 112#64) e3 c3 l3
  let M4 := sfCleanExprMapAt (stRaw + 136#64) e4 c4 l4
  let S0 := sfCleanExprPsetAt (stRaw + 160#64) p0 pc0 pl0
  let S1 := sfCleanExprPsetAt (stRaw + 184#64) p1 pc1 pl1
  let H0 := lkExprMapHdrMem (stRaw + 40#64) 0#64 0#64 0#64
  let H1 := lkExprMapHdrMem (stRaw + 64#64) 0#64 0#64 0#64
  let H2 := lkExprMapHdrMem (stRaw + 88#64) 0#64 0#64 0#64
  let H3 := lkExprMapHdrMem (stRaw + 112#64) 0#64 0#64 0#64
  let H4 := lkExprMapHdrMem (stRaw + 136#64) 0#64 0#64 0#64
  let T0 := lkExprPsetHdrMem (stRaw + 160#64) 0#64 0#64 0#64
  let T1 := lkExprPsetHdrMem (stRaw + 184#64) 0#64 0#64 0#64
  let BaseF := cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
    cell64 (stRaw + 208#64) envVer ⋆ P ⋆ F
  have hmAll : (LkLiveHeapExtCore rt H ⋆ sfNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆
      sfCleanNgenPrivMem ngPfx ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ BaseF) m := by
    have t := sep_iff.mpr ⟨mSt, mRest0, huSt, hdSt, hStFlat, hRest0⟩
    dsimp only [M0, M1, M2, M3, M4, S0, S1, BaseF]; fperm t
  have hLvM0 := sfPriv_map_live (off := 40#64) (es := e0) (cap := c0) (len := l0) (by simp) hPriv
    (by dsimp only [M0] at hmAll; framecalc using hmAll)
  have hLvM1 := sfPriv_map_live (off := 64#64) (es := e1) (cap := c1) (len := l1) (by simp) hPriv
    (by dsimp only [M1] at hmAll; framecalc using hmAll)
  have hLvM2 := sfPriv_map_live (off := 88#64) (es := e2) (cap := c2) (len := l2) (by simp) hPriv
    (by dsimp only [M2] at hmAll; framecalc using hmAll)
  have hLvM3 := sfPriv_map_live (off := 112#64) (es := e3) (cap := c3) (len := l3) (by simp) hPriv
    (by dsimp only [M3] at hmAll; framecalc using hmAll)
  have hLvM4 := sfPriv_map_live (off := 136#64) (es := e4) (cap := c4) (len := l4) (by simp) hPriv
    (by dsimp only [M4] at hmAll; framecalc using hmAll)
  have hLvS0 := sfPriv_pset_live (off := 160#64) (es := p0) (cap := pc0) (len := pl0)
    (by simp) hPriv
    (by dsimp only [S0] at hmAll; framecalc using hmAll)
  have hLvS1 := sfPriv_pset_live (off := 184#64) (es := p1) (cap := pc1) (len := pl1)
    (by simp) hPriv
    (by dsimp only [S1] at hmAll; framecalc using hmAll)
  have hLvNg0 : ngPfx ≠ 1#64 → ∀ regs live Rm, (MultiHeapInv rt regs live ⋆ Rm) m →
      live ngPfx = some (allocCap 32) ∧
      ∀ s Rs, (cell64 (ngPfx + 16#64) s ⋆ Rs) m → live s = some (allocCap 46) := by
    intro hne1 regs live Rm hmMh
    obtain ⟨regsO, liveO, RO, hmO, hNgO, _, _⟩ := hPriv
    obtain ⟨_, hmOEq, _⟩ := sep_tighten_r hmO
    obtain ⟨_, hmEq, _⟩ := sep_tighten_r hmMh
    obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hmOEq hmEq
    rw [← hlvEq]
    obtain ⟨RngC, hNgCell⟩ : m =*> cell64 (stRaw + 24#64) ngPfx := by
      have t := hmAll; unfold sfNameGenMem at t; framecalc using t
    exact hNgO ngPfx RngC hNgCell hne1
  rcases hDest with ⟨rt0, Rrt, hmRt, pfx0, nxt0, Rng, hmNg, hkNg⟩
  have hrtEq : rt0 = rt :=
    c64_eq_d (a := stRaw) (m := m) ⟨Rrt, hmRt⟩
      (by dsimp only [BaseF] at hmAll; framecalc using hmAll)
  subst rt0
  have hpfxEq : pfx0 = ngPfx := by
    unfold sfNameGenMem at hmNg
    have t := hmAll; unfold sfNameGenMem at t
    exact c64_eq_d (a := stRaw + 24#64) (m := m) (by framecalc using hmNg) (by framecalc using t)
  subst pfx0
  obtain ⟨mRng, hmNgEq, hRng⟩ := sep_tighten_r hmNg
  refine ⟨rt, Rrt, hmRt, ngPfx, nxt0, Eq mRng, hmNgEq, fun m1 hm1 => ?_⟩
  obtain ⟨hRep1, hOwn1⟩ := sep_sameDom_replace_extCoreLocal hLocK
    (dom := fun k => ∃ i < 16, k = (stRaw + 24#64) + BitVec.ofNat 64 i)
    (fun _ h => region_mem_iff (sfNameGenMem_region16_d h))
    (fun _ h => region_mem_iff (sfNameGenMem_region16_d h))
    (by fperm hmAll : ((LkLiveHeapExtCore rt H ⋆
      (sfCleanNgenPrivMem ngPfx ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ BaseF)) ⋆
      sfNameGenMem (stRaw + 24#64) ngPfx ngIdx) m) hmNgEq hm1 hOwn
  have hLive1 : ∀ q cq,
      (∀ regs live Rm, (MultiHeapInv rt regs live ⋆ Rm) m → live q = some cq) →
      ∀ regs live Rm, (MultiHeapInv rt regs live ⋆ Rm) m1 → live q = some cq := fun q cq hq0 =>
    live_q_elim (sep_sameDom_replace_extCoreLocal
      (live_eq_of_extCoreLocal_q (rt := rt) (q := q) (cq := cq))
      (dom := fun k => ∃ i < 16, k = (stRaw + 24#64) + BitVec.ofNat 64 i)
      (fun _ h => region_mem_iff (sfNameGenMem_region16_d h))
      (fun _ h => region_mem_iff (sfNameGenMem_region16_d h))
      (by fperm hmAll : ((LkLiveHeapExtCore rt H ⋆
        (sfCleanNgenPrivMem ngPfx ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ BaseF)) ⋆
        sfNameGenMem (stRaw + 24#64) ngPfx ngIdx) m) hmNgEq hm1
      (live_q_of_extCore (by fperm hmAll :
        (LkLiveHeapExtCore rt H ⋆ (sfNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆
          sfCleanNgenPrivMem ngPfx ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ BaseF)) m) hq0)).2
  have hLvNg1 : ngPfx ≠ 1#64 → ∀ regs live Rm, (MultiHeapInv rt regs live ⋆ Rm) m1 →
      live ngPfx = some (allocCap 32) ∧
      ∀ s Rs, (cell64 (ngPfx + 16#64) s ⋆ Rs) m1 → live s = some (allocCap 46) := by
    intro hne1 regs live Rm hm1Mh
    refine ⟨hLive1 ngPfx (allocCap 32)
      (fun r l R0 h => (hLvNg0 hne1 r l R0 h).1) regs live Rm hm1Mh,
      fun s Rs hS1 => ?_⟩
    obtain ⟨mPr0, mPrR0, huPr0, hdPr0, hPr0, hPrRest0⟩ := sep_iff.mp (by fperm hmAll :
      (sfCleanNgenPrivMem ngPfx ⋆ (LkLiveHeapExtCore rt H ⋆
        sfNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ BaseF)) m)
    rcases hPr0 with ⟨rfl, _⟩ | ⟨s0, hashV, _, _, _, _, _, _, _, hPrM0⟩
    · exact absurd rfl hne1
    · obtain ⟨_, _, hNAt0⟩ := sfNameMkStr_ctorObj_atPtr (p := ngPfx) (pre := 1#64) (s := s0)
        (hash := hashV) (cap2 := allocCap 32) (by decide) (by decide)
      let nmRest : Mem 64 → Prop :=
        LeanObjHdr.bytesRep.atPtr ngPfx (lkMkCtorHdr 1 2 8) ⋆
        cell64 (ngPfx + 8#64) 1#64 ⋆ cell64 (ngPfx + 24#64) hashV ⋆
        region (ngPfx + 32#64) (allocCap 32 - 32) ⋆
        ({ hdr := lkStrHdr, cap := allocCap 46
         , pay := .string 14 14 13 lkKernelFreshBytes } : LkHeapObj).atPtr s0
      have hmWithS0 : ((LkLiveHeapExtCore rt H ⋆
          (cell64 (ngPfx + 16#64) s0 ⋆ nmRest ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ BaseF)) ⋆
          sfNameGenMem (stRaw + 24#64) ngPfx ngIdx) m := by
        dsimp only at hPrM0; rw [hNAt0] at hPrM0
        have t := sep_iff.mpr ⟨mPr0, mPrR0, huPr0, hdPr0, hPrM0, hPrRest0⟩
        dsimp only [nmRest]; fperm t
      have hm1WithS0 := (sep_sameDom_replace_extCoreLocal
        (K := fun _ => True) (fun _ _ _ _ => trivial)
        (dom := fun k => ∃ i < 16, k = (stRaw + 24#64) + BitVec.ofNat 64 i)
        (fun _ h => region_mem_iff (sfNameGenMem_region16_d h))
        (fun _ h => region_mem_iff (sfNameGenMem_region16_d h))
        hmWithS0 hmNgEq hm1 trivial).1
      have hsEq : s = s0 :=
        c64_eq_d (a := ngPfx + 16#64) (m := m1) ⟨Rs, hS1⟩ (by framecalc using hm1WithS0)
      subst hsEq
      exact hLive1 s (allocCap 46)
        (fun r l R0 h => by
          obtain ⟨Rs0, hS0⟩ : m =*> cell64 (ngPfx + 16#64) s := (by framecalc using hmWithS0)
          exact (hLvNg0 hne1 r l R0 h).2 s Rs0 hS0) regs live Rm hm1Mh
  let NG1 := sfNameGenMem (stRaw + 24#64) 1#64 0#64
  have hDec1 := sfDecGenSpec_pres_kernelFresh
    (P := NG1 ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ BaseF)
    (by fperm hRep1) hLvNg1 hOwn1
    (fun bp hbp mx hmx => sfDisj_with_stRaw (rt := rt) hDisj bp hbp mx
      (by dsimp only [BaseF] at hmx; framecalc using hmx))
    (hkNg m1 (sep_mono_r (fun _ h => h ▸ hRng) hm1))
  refine sfDecGenSpec_mono _ _ _ _ _ _ hDec1 fun _ m2 ⟨h2, F1, hm2, hOwn2, hLive2⟩ => ?_
  have hLv2M0 : e0 ≠ 0#64 → ∀ r l R0, (MultiHeapInv rt r l ⋆ R0) m2 →
      l e0 = some (allocCap (c0.toNat * 24)) := fun he =>
    hLive2 e0 _ (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> M0)
      (fun _ => sfCleanExprMapAt_mem_es he)) (hLive1 e0 _ (hLvM0 he))
  have hLv2M1 : e1 ≠ 0#64 → ∀ r l R0, (MultiHeapInv rt r l ⋆ R0) m2 →
      l e1 = some (allocCap (c1.toNat * 24)) := fun he =>
    hLive2 e1 _ (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> M1)
      (fun _ => sfCleanExprMapAt_mem_es he)) (hLive1 e1 _ (hLvM1 he))
  have hLv2M2 : e2 ≠ 0#64 → ∀ r l R0, (MultiHeapInv rt r l ⋆ R0) m2 →
      l e2 = some (allocCap (c2.toNat * 24)) := fun he =>
    hLive2 e2 _ (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> M2)
      (fun _ => sfCleanExprMapAt_mem_es he)) (hLive1 e2 _ (hLvM2 he))
  have hLv2M3 : e3 ≠ 0#64 → ∀ r l R0, (MultiHeapInv rt r l ⋆ R0) m2 →
      l e3 = some (allocCap (c3.toNat * 24)) := fun he =>
    hLive2 e3 _ (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> M3)
      (fun _ => sfCleanExprMapAt_mem_es he)) (hLive1 e3 _ (hLvM3 he))
  have hLv2M4 : e4 ≠ 0#64 → ∀ r l R0, (MultiHeapInv rt r l ⋆ R0) m2 →
      l e4 = some (allocCap (c4.toNat * 24)) := fun he =>
    hLive2 e4 _ (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> M4)
      (fun _ => sfCleanExprMapAt_mem_es he)) (hLive1 e4 _ (hLvM4 he))
  have hLv2S0 : p0 ≠ 0#64 → ∀ r l R0, (MultiHeapInv rt r l ⋆ R0) m2 →
      l p0 = some (allocCap (pc0.toNat * 32)) := fun he =>
    hLive2 p0 _ (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> S0)
      (fun _ => sfCleanExprPsetAt_mem_es he)) (hLive1 p0 _ (hLvS0 he))
  have hLv2S1 : p1 ≠ 0#64 → ∀ r l R0, (MultiHeapInv rt r l ⋆ R0) m2 →
      l p1 = some (allocCap (pc1.toNat * 32)) := fun he =>
    hLive2 p1 _ (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> S1)
      (fun _ => sfCleanExprPsetAt_mem_es he)) (hLive1 p1 _ (hLvS1 he))
  have hD2 := sfCleanExprMapAt_step (P := NG1 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ BaseF ⋆ F1)
    (by fperm hm2) hLv2M0 hOwn2
    (fun bp hbp mx hmx => sfDisj_with_stRaw (rt := rt) hDisj bp hbp mx
      (by dsimp only [BaseF] at hmx; framecalc using hmx))
    h2
  refine sfExprMapDestroyGenSpec_mono _ _ _ _ _ _ hD2 fun () m3 ⟨h3, hm3, hOwn3, hLive3⟩ => ?_
  have hD3 := sfCleanExprMapAt_step (P := NG1 ⋆ H0 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ BaseF ⋆ F1)
    (by fperm hm3)
    (fun he => hLive3 e1 _ (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> M1)
      (fun _ => sfCleanExprMapAt_mem_es he)) (hLv2M1 he))
    hOwn3
    (fun bp hbp mx hmx => sfDisj_with_stRaw (rt := rt) hDisj bp hbp mx
      (by dsimp only [BaseF] at hmx; framecalc using hmx))
    h3
  have hLv3M2 := fun he => hLive3 e2 _
    (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> M2)
    (fun _ => sfCleanExprMapAt_mem_es he)) (hLv2M2 he)
  have hLv3M3 := fun he => hLive3 e3 _
    (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> M3)
    (fun _ => sfCleanExprMapAt_mem_es he)) (hLv2M3 he)
  have hLv3M4 := fun he => hLive3 e4 _
    (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> M4)
    (fun _ => sfCleanExprMapAt_mem_es he)) (hLv2M4 he)
  have hLv3S0 := fun he => hLive3 p0 _
    (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> S0)
    (fun _ => sfCleanExprPsetAt_mem_es he)) (hLv2S0 he)
  have hLv3S1 := fun he => hLive3 p1 _
    (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> S1)
    (fun _ => sfCleanExprPsetAt_mem_es he)) (hLv2S1 he)
  refine sfExprMapDestroyGenSpec_mono _ _ _ _ _ _ hD3 fun () m4 ⟨h4, hm4, hOwn4, hLive4⟩ => ?_
  have hD4 := sfCleanExprMapAt_step (P := NG1 ⋆ H0 ⋆ H1 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ BaseF ⋆ F1)
    (by fperm hm4)
    (fun he => hLive4 e2 _ (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> M2)
      (fun _ => sfCleanExprMapAt_mem_es he)) (hLv3M2 he))
    hOwn4
    (fun bp hbp mx hmx => sfDisj_with_stRaw (rt := rt) hDisj bp hbp mx
      (by dsimp only [BaseF] at hmx; framecalc using hmx))
    h4
  have hLv4M3 := fun he => hLive4 e3 _
    (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> M3)
    (fun _ => sfCleanExprMapAt_mem_es he)) (hLv3M3 he)
  have hLv4M4 := fun he => hLive4 e4 _
    (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> M4)
    (fun _ => sfCleanExprMapAt_mem_es he)) (hLv3M4 he)
  have hLv4S0 := fun he => hLive4 p0 _
    (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> S0)
    (fun _ => sfCleanExprPsetAt_mem_es he)) (hLv3S0 he)
  have hLv4S1 := fun he => hLive4 p1 _
    (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> S1)
    (fun _ => sfCleanExprPsetAt_mem_es he)) (hLv3S1 he)
  refine sfExprMapDestroyGenSpec_mono _ _ _ _ _ _ hD4 fun () m5 ⟨h5, hm5, hOwn5, hLive5⟩ => ?_
  have hD5 := sfCleanExprMapAt_step (P := NG1 ⋆ H0 ⋆ H1 ⋆ H2 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ BaseF ⋆ F1)
    (by fperm hm5)
    (fun he => hLive5 e3 _ (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> M3)
      (fun _ => sfCleanExprMapAt_mem_es he)) (hLv4M3 he))
    hOwn5
    (fun bp hbp mx hmx => sfDisj_with_stRaw (rt := rt) hDisj bp hbp mx
      (by dsimp only [BaseF] at hmx; framecalc using hmx))
    h5
  have hLv5M4 := fun he => hLive5 e4 _
    (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> M4)
    (fun _ => sfCleanExprMapAt_mem_es he)) (hLv4M4 he)
  have hLv5S0 := fun he => hLive5 p0 _
    (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> S0)
    (fun _ => sfCleanExprPsetAt_mem_es he)) (hLv4S0 he)
  have hLv5S1 := fun he => hLive5 p1 _
    (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> S1)
    (fun _ => sfCleanExprPsetAt_mem_es he)) (hLv4S1 he)
  refine sfExprMapDestroyGenSpec_mono _ _ _ _ _ _ hD5 fun () m6 ⟨h6, hm6, hOwn6, hLive6⟩ => ?_
  have hD6 := sfCleanExprMapAt_step (P := NG1 ⋆ H0 ⋆ H1 ⋆ H2 ⋆ H3 ⋆ S0 ⋆ S1 ⋆ BaseF ⋆ F1)
    (by fperm hm6)
    (fun he => hLive6 e4 _ (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> M4)
      (fun _ => sfCleanExprMapAt_mem_es he)) (hLv5M4 he))
    hOwn6
    (fun bp hbp mx hmx => sfDisj_with_stRaw (rt := rt) hDisj bp hbp mx
      (by dsimp only [BaseF] at hmx; framecalc using hmx))
    h6
  have hLv6S0 := fun he => hLive6 p0 _
    (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> S0)
    (fun _ => sfCleanExprPsetAt_mem_es he)) (hLv5S0 he)
  have hLv6S1 := fun he => hLive6 p1 _
    (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> S1)
    (fun _ => sfCleanExprPsetAt_mem_es he)) (hLv5S1 he)
  refine sfExprMapDestroyGenSpec_mono _ _ _ _ _ _ hD6 fun () m7 ⟨h7, hm7, hOwn7, hLive7⟩ => ?_
  have hD7 := sfCleanExprPsetAt_step (P := NG1 ⋆ H0 ⋆ H1 ⋆ H2 ⋆ H3 ⋆ H4 ⋆ S1 ⋆ BaseF ⋆ F1)
    (by fperm hm7)
    (fun he => hLive7 p0 _ (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> S0)
      (fun _ => sfCleanExprPsetAt_mem_es he)) (hLv6S0 he))
    hOwn7
    (fun bp hbp mx hmx => sfDisj_with_stRaw (rt := rt) hDisj bp hbp mx
      (by dsimp only [BaseF] at hmx; framecalc using hmx))
    h7
  have hLv7S1 := fun he => hLive7 p1 _
    (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> S1)
    (fun _ => sfCleanExprPsetAt_mem_es he)) (hLv6S1 he)
  refine sfExprPsetDestroyGenSpec_mono _ _ _ _ _ _ hD7 fun () m8 ⟨h8, hm8, hOwn8, hLive8⟩ => ?_
  have hD8 := sfCleanExprPsetAt_step (P := NG1 ⋆ H0 ⋆ H1 ⋆ H2 ⋆ H3 ⋆ H4 ⋆ T0 ⋆ BaseF ⋆ F1)
    (by fperm hm8)
    (fun he => hLive8 p1 _ (fun mx hmx => sep_mem_of_frame (by framecalc using hmx : mx =*> S1)
      (fun _ => sfCleanExprPsetAt_mem_es he)) (hLv7S1 he))
    hOwn8
    (fun bp hbp mx hmx => sfDisj_with_stRaw (rt := rt) hDisj bp hbp mx
      (by dsimp only [BaseF] at hmx; framecalc using hmx))
    h8
  refine sfExprPsetDestroyGenSpec_mono _ _ _ _ _ _ hD8
    fun () m9 ⟨⟨e0v, v0v, R8, hm9, hk9⟩, hm9Core, hOwn9, _⟩ => ?_
  obtain ⟨mR8, hm9Eq, hR8⟩ := sep_tighten_r
    (by fperm hm9 : ((cell64 (stRaw + 16#64) e0v ⋆ cell64 (stRaw + 208#64) v0v) ⋆ R8) m9)
  refine ⟨e0v, v0v, Eq mR8, by fperm hm9Eq, fun m10 hm10 => ?_⟩
  obtain ⟨hRep10, hOwn10⟩ := sep_sameDom_replace_extCoreLocal hLocK
    (dom := fun k => (∃ i < 8, k = (stRaw + 16#64) + BitVec.ofNat 64 i) ∨
      (∃ i < 8, k = (stRaw + 208#64) + BitVec.ofNat 64 i))
    (fun _ h => sep_dom_iff (fun _ hc => region_mem_iff (cell64_to_region8 hc))
      (fun _ hc => region_mem_iff (cell64_to_region8 hc)) h)
    (fun _ h => sep_dom_iff (fun _ hc => region_mem_iff (cell64_to_region8 hc))
      (fun _ hc => region_mem_iff (cell64_to_region8 hc)) h)
    (by dsimp only [BaseF] at hm9Core; fperm hm9Core :
      ((LkLiveHeapExtCore rt H ⋆ (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆
        NG1 ⋆ H0 ⋆ H1 ⋆ H2 ⋆ H3 ⋆ H4 ⋆ T0 ⋆ T1 ⋆ P ⋆ F ⋆ F1)) ⋆
        (cell64 (stRaw + 16#64) envPtr ⋆ cell64 (stRaw + 208#64) envVer)) m9)
    hm9Eq (by fperm hm10) hOwn9
  have hReg216 : (LkLiveHeapExtCore rt H ⋆ region stRaw 216 ⋆ P ⋆ (F ⋆ F1)) m10 := by
    have t1 : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) 0#64 ⋆
        NG1 ⋆ H0 ⋆ H1 ⋆ H2 ⋆ H3 ⋆ H4 ⋆ T0 ⋆ T1 ⋆ cell64 (stRaw + 208#64) 0#64) ⋆
        (LkLiveHeapExtCore rt H ⋆ P ⋆ (F ⋆ F1))) m10 := by fperm hRep10
    have t2 := sep_mono (P' := region stRaw 216) (fun _ hx => lkTcStateClean_region216 hx) t1
    fperm t2
  exact ⟨hk9 m10 (sep_mono_r (fun _ h => h ▸ hR8) hm10), H, F ⋆ F1,
    (fun _ o _ h => ⟨o, h, rfl, rfl, rfl, rfl⟩), hReg216, hOwn10⟩

/-- **Zero-Mock Real Compiled `SfTcStateExtFrameOk` Instance (`sfTcStateExtFrameOk_real`)**:
genuinely inhabits freeing-safe `SfTcStateExtFrameOk` for real compiled `lk_tc_state_init`
(`lkTcStateInitExtSpec`) and real freeing `lk_tc_state_destroy`
(`FullWpL1Dec.sfTcStateDestroyGenSpec`) over `LkLiveHeapExtCore rt H`! -/
theorem sfTcStateExtFrameOk_real (rt : BitVec 64) :
    SfTcStateExtFrameOk rt lkTcStateInitExtSpec sfTcStateDestroyGenSpec
      sfTcStateCleanMem (sfTcStatePrivOwn rt) (sfScratchOwn rt) where
  stInit_mono := lkTcStateInitExtSpec_mono
  stDest_mono := sfTcStateDestroyGenSpec_mono
  stInit_header := fun h => sfTcStateCleanMem_header h
  stPrivOwn_local := fun hA1 hB1 hP hm hmw hOwn =>
    sfTcStatePrivOwn_disj_replace hA1 hB1 hP hm hmw hOwn
  stInit_pres := fun _ hCore hOwn hInit =>
    lkTcStateInitExtSpec_pres_extCore hCore hOwn hInit
  stDest_pres_ext := fun hCore hPriv hOwn hDisj hDest =>
    sfTcStateDestroyGenSpec_pres_clean hCore hPriv hOwn hDisj hDest

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfLiveExtCore_delPush_pres
#assert_std3 sfDecGenSpec_pres_kernelFresh
#assert_std3 sfExprMapDestroyGenSpec_pres_clean
#assert_std3 sfExprPsetDestroyGenSpec_pres_clean
#assert_std3 sfTcStateDestroyGenSpec_mono
#assert_std3 sfTcStateDestroyGenSpec_pres_clean
#assert_std3 sfTcStateExtFrameOk_real

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpDest
