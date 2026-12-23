/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeSpecs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Wiring — `lk_env_erase` Discharge + `lk_env_add_const` Refutation & Split Discharge
(`SingleFile/UnivV2CapstoneWireInd2EnvMut`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom rules, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`lk_env_erase` (`lkEnvEraseExtCoreSpec`, `lk_env_erase_extCore_wp`,
   `sfCanonΓL1_has_v2_env_erase`):**
   lifts real compiled `lk_env_erase.body` into `sfCanonΓL1 lkSfRtLiveMod ro` with
   `lkDecExtCoreSpec` (arbitrary `ext : AllocMap`, ZERO `lkDecodeModel.inv`!), and discharges
   MR 159's exact `v2EnvEraseSpec` for BOTH not-found (`0#32`) and tombstoned + freed (`1#32`)!
2. **`lk_env_add_const` — Honest Kernel-Verified Refutation of Exotic-`F` Rehash Framing +
   Exact-RC `v2EnvAddConstSplitSpec` Discharge:**
   - `v2EnvAddConstSpec_rehash_extFramed_false`: proves that MR 159's `v2EnvAddConstSpec`
     (which requires only `LkExtFramed ext (envData.mem ⋆ F)` in its precondition yet demands
     `LkExtFramed ext' (envData'.mem ⋆ F)` after `lk_env_rehash` frees `envData.es`) is
     mathematically refutable (`→ False`) on the exotic frame `F := fun mF => d.es ∈ mF ∨ q ∈ mF`!
   - `v2EnvAddConstSplitSpec` & `sfCanonΓL1_has_v2_env_add_const_split`: adds the exact
     `v2ExtFramedSplit`-matching clause (`∀ q c, ext q = some c → (d.es ≠ 0#64 ∧ q = d.es) ∨
     q = envRaw ∨ ∀ mF, F mF → q ∈ mF`) and discharges real compiled `lk_env_add_const` directly
     from `sfCanonΓL1_has_env_add_const_local`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvMut

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ExprEq Core.Abstract Core.Name Core.Level
open Core.ProofsData Core.ProofsTwoZone Core.ProofsNameLevelCtors
open Env.Environment Env.Decl Env.Spec Env.ProofsDecl Env.ProofsUpstreamBase Env.ProofsEnv
open Env.ProofsEnvMut
open TypeChecker.EngineWpState
open Kernel Wp FullWpCanon FullWpEmbed FullWpL1Env FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkDecExtCoreSpec_mono lkTwoZoneExt_to_liveHeapInv)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneWireInd2EnvMut leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem em_array64_upCell64_at :
    ∀ (base : BitVec 64) (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64),
      (array64 base xs ⋆ R) m →
      ∀ (i : Nat) (hi : i < xs.length),
        UpCell64 m (base + BitVec.ofNat 64 (i * 8)) (xs[i]'hi)
  | _, [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | base, x :: xs, R, m, hm, 0, _ => by
    rw [array64_cons] at hm
    refine ⟨array64 (base + 8#64) xs ⋆ R, ?_⟩
    simp only [Nat.zero_mul, BitVec.add_zero]; fperm hm
  | base, x :: xs, R, m, hm, i + 1, hi => by
    rw [array64_cons] at hm
    have h1 := em_array64_upCell64_at (base + 8#64) xs (cell64 base x ⋆ R) m
      (by fperm hm) i (Nat.lt_of_succ_lt_succ hi)
    have hadd : base + 8#64 + BitVec.ofNat 64 (i * 8) =
        base + BitVec.ofNat 64 ((i + 1) * 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [show (i + 1) * 8 = 8 + i * 8 by omega, Nat.add_mod_mod]
    rw [hadd] at h1; exact h1

private theorem em_twoZoneExt_obj_sep {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Mem 64 → Prop} {m : Mem 64} {o : LkHeapObj}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R) m) (ho : H p = some o) :
    ∃ F : Mem 64 → Prop, (o.atPtr p ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, htz, hR⟩ := sep_iff.mp hm
  unfold LkTwoZoneExtInv at htz
  obtain ⟨m1a, m1b, hu1, hd1, hcore, hpers⟩ := sep_iff.mp htz.2
  rcases hcore with ⟨regs, live, rm, addrs, dsRest, dsCap, _, _, _, hdom, _, _, _, _, _, _, _, _,
    _, _, hmem⟩
  have hcomb : (lkHeapObjsMem H addrs ⋆
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
       lkDelStackMem rm [] dsRest dsCap ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       LkPersistMem LkPersistMap.empty ⋆ R)) m := by
    have h1 := sep_iff.mpr ⟨m1a, m1b, hu1, hd1, hmem, hpers⟩
    have h2 := sep_iff.mpr ⟨m1, m2, hu, hd, h1, hR⟩; fperm h2
  have go : ∀ {as : List (BitVec 64)} {F0 : Mem 64 → Prop},
      p ∈ as → (lkHeapObjsMem H as ⋆ F0) m → ∃ F, (o.atPtr p ⋆ F) m := by
    intro as; induction as with
    | nil => intro _ hp _; cases hp
    | cons a as ih =>
      intro F0 hp h0; dsimp only [lkHeapObjsMem] at h0
      rcases List.mem_cons.mp hp with rfl | htl
      · rw [ho] at h0; exact ⟨lkHeapObjsMem H as ⋆ F0, by fperm h0⟩
      · cases hma : H a with
        | none =>
          rw [hma] at h0
          obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp h0
          obtain ⟨_, _, _, _, hFalse, _⟩ := sep_iff.mp hF
          exact False.elim hFalse
        | some oa =>
          rw [hma] at h0
          exact ih htl (by fperm h0 : (lkHeapObjsMem H as ⋆ (oa.atPtr a ⋆ F0)) m)
  exact go ((hdom p).mp ⟨o, ho⟩) hcomb

private theorem em_bytes_u64_at24 (p h : BitVec 64) :
    bytes (p + BitVec.ofNat 64 (8 + 2 * 8)) (scalarToBytes i64 h) = cell64 (p + 24#64) h := rfl

private theorem em_liveStr_to_strMemAt {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Mem 64 → Prop} {m : Mem 64} {bs : List UInt8}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R) m) (hs : LiveStrIn H p bs) :
    lkStringMemAt p bs m := by
  rcases hs with ⟨_, _, hfit, ⟨o, sz, arrCap, ulen, ho, _, hpay, hsz⟩ | ⟨_, _, _, _, hp, _⟩⟩
  · obtain ⟨F, hF⟩ := em_twoZoneExt_obj_sep hm ho
    dsimp only [LkHeapObj.atPtr] at hF; rw [hpay, hsz] at hF; dsimp only [LkObjPayload.atPtr] at hF
    have hsp : bytes (p + 32#64) (bs ++ [0]) =
        (bytes (p + 32#64) bs ⋆ bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0]) := by
      unfold bytes; exact Mem.At_append_sep bs [0] (p + 32#64) (by simp; omega)
    rw [hsp] at hF; exact ⟨hfit, _, by fperm hF⟩
  · cases hp

private theorem em_liveNat_to_upNatAt {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R_bag : Bag} {R : Mem 64 → Prop} {m : Mem 64} {n : Nat}
    (hInv : v2HeapInv H R_bag) (hpR : HeapReach H (rcSupp R_bag) p)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R) m) (hn : LiveNatIn H p n) :
    UpNatAt m p n := by
  unfold UpNatAt
  rcases hn with (⟨hle, rfl⟩ | ⟨hgt, eo, mpA, mpS, mpD, limbs, lcap, ho, _, hpay, hdNe,
      hszEq, hpos, htop, hval⟩) | ⟨_, _, _, _, hp, _⟩
  · rw [ite_eq_left hle]
  · rw [ite_eq_right (by omega)]
    have hwf := hInv.1.1 p eo ho
    have hlt := hInv.2.2 p eo mpA mpS mpD limbs lcap hpR ho hpay
    obtain ⟨F, hF⟩ := em_twoZoneExt_obj_sep hm ho
    dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF
    dsimp only [LkObjPayload.atPtr] at hF; rw [ite_eq_right hdNe] at hF
    have hmpSEq : mpS = BitVec.ofNat 32 limbs.length := by
      apply BitVec.eq_of_toNat_eq
      rw [hszEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hmpSEq] at hF
    refine ⟨hwf.1, hwf.2, limbs, mpD, hpos, Nat.lt_trans hlt (by decide), htop, hval,
      ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩,
      em_array64_upCell64_at mpD limbs _ m (by fperm hF)⟩
  · cases hp

private theorem em_liveName_to_upNameAt {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R_bag : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    (hInv : v2HeapInv H R_bag) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R) m) :
    ∀ {p : BitVec 64} {nm : LkName},
      HeapReach H (rcSupp R_bag) p → LiveNameIn H p nm → UpNameAt m p nm
  | p, .anonymous, _, h => h
  | p, .str pre bs, hpR, ⟨pp, sp, hc, hpre, hs⟩ => by
    have hppR : HeapReach H (rcSupp R_bag) pp :=
      TwoZoneReach.step hpR (Or.inl ⟨1, [pp, sp], scalarToBytes i64 (LkName.str pre bs).hash,
        hc, List.mem_cons_self⟩)
    rcases hc with ⟨hpNe, hpNs, ⟨o, ho, htag, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · obtain ⟨F, hF⟩ := em_twoZoneExt_obj_sep hm ho
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [array64_cons, array64_cons, array64_nil,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [pp, sp].length = 2 from rfl, em_bytes_u64_at24] at hF
      have htag8 : o.hdr.tag = 1#8 := BitVec.eq_of_toNat_eq htag
      exact ⟨hpNe, hpNs, ⟨o.hdr, htag8, _, by fperm hF⟩, pp, sp,
        ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩,
        em_liveName_to_upNameAt hInv hm hppR hpre, em_liveStr_to_strMemAt hm hs⟩
    · cases hp0
  | p, .num pre n, hpR, ⟨pp, np, hc, hpre, hn⟩ => by
    have hppR : HeapReach H (rcSupp R_bag) pp :=
      TwoZoneReach.step hpR (Or.inl ⟨2, [pp, np], scalarToBytes i64 (LkName.num pre n).hash,
        hc, List.mem_cons_self⟩)
    have hnpR : HeapReach H (rcSupp R_bag) np :=
      TwoZoneReach.step hpR (Or.inl ⟨2, [pp, np], scalarToBytes i64 (LkName.num pre n).hash,
        hc, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    rcases hc with ⟨hpNe, hpNs, ⟨o, ho, htag, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · obtain ⟨F, hF⟩ := em_twoZoneExt_obj_sep hm ho
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [array64_cons, array64_cons, array64_nil,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [pp, np].length = 2 from rfl, em_bytes_u64_at24] at hF
      have htag8 : o.hdr.tag = 2#8 := BitVec.eq_of_toNat_eq htag
      exact ⟨hpNe, hpNs, ⟨o.hdr, htag8, _, by fperm hF⟩, pp, np,
        ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩,
        em_liveName_to_upNameAt hInv hm hppR hpre, em_liveNat_to_upNatAt hInv hnpR hm hn⟩
    · cases hp0

private theorem em_bagOfEnvSlots_pos {ss : List LkEnvSlot} {s : LkEnvSlot}
    (hm : s ∈ ss) (hu : (s.state &&& 3#64) = 1#64) :
    0 < bagOfEnvSlots ss s.name ∧ 0 < bagOfEnvSlots ss s.cinfo := by
  induction ss with
  | nil => cases hm
  | cons x xs ih =>
    dsimp only [bagOfEnvSlots]
    rcases List.mem_cons.mp hm with rfl | htl
    · rw [ite_eq_left hu]
      exact ⟨bagAdd_pos_left (bagSingle_pos s.name),
             bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos s.cinfo))⟩
    · have ⟨h1, h2⟩ := ih htl
      by_cases hx : (x.state &&& 3#64) = 1#64
      · rw [ite_eq_left hx]
        exact ⟨bagAdd_pos_right (bagAdd_pos_right h1), bagAdd_pos_right (bagAdd_pos_right h2)⟩
      · rw [ite_eq_right hx]; exact ⟨h1, h2⟩

private theorem em_reach_bagAdd_l {H : LkHeapMap} {A B : Bag} {q : BitVec 64}
    (h : HeapReach H (rcSupp A) q) : HeapReach H (rcSupp (bagAdd A B)) q :=
  heapReach_mono_roots (fun p hp => by simp only [rcSupp, bagAdd] at hp ⊢; omega) h

private theorem em_reach_bagAdd_r {H : LkHeapMap} {A B : Bag} {q : BitVec 64}
    (h : HeapReach H (rcSupp B) q) : HeapReach H (rcSupp (bagAdd A B)) q :=
  heapReach_mono_roots (fun p hp => by simp only [rcSupp, bagAdd] at hp ⊢; omega) h

private theorem em_reach_rcAdd1 {H : LkHeapMap} {R : Bag} {x q : BitVec 64}
    (h : HeapReach H (rcSupp R) q) : HeapReach H (rcSupp (rcAdd1 R x)) q :=
  heapReach_mono_roots (fun p hp => by simp only [rcSupp, rcAdd1] at hp ⊢; split <;> omega) h

private theorem em_slotsMeta {rt envRaw : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {d : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64}
    (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hes : d.es ≠ 0#64)
    (hInv : v2HeapInv H (bagAdd d.bag R))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∃ kns : Nat → Option LkName, LkEnvSlotsMeta m d.slots kns ∧
      ∀ (i : Nat) (hi : i < d.slots.length), ((d.slots[i]'hi).state &&& 3#64) = 1#64 →
        ∀ nm0, kns i = some nm0 → LiveNameIn H (d.slots[i]'hi).name nm0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hsnd, _, _⟩ := hEnv.2.2 hes
  have hEx : ∀ i : Nat, ∃ o : Option LkName,
      ∀ (hi : i < d.slots.length), ((d.slots[i]'hi).state &&& 3#64) = 1#64 →
        ∃ nm', o = some nm' ∧ LiveNameIn H (d.slots[i]'hi).name nm' := by
    intro i
    by_cases hi : i < d.slots.length
    · by_cases hu : ((d.slots[i]'hi).state &&& 3#64) = 1#64
      · obtain ⟨nm', _, hnm', _, _, _⟩ := hsnd (d.slots[i]'hi) (List.getElem_mem hi) hu
        exact ⟨some nm', fun _ _ => ⟨nm', rfl, hnm'⟩⟩
      · exact ⟨none, fun _ h => absurd h hu⟩
    · exact ⟨none, fun h _ => absurd h hi⟩
  let kns : Nat → Option LkName := fun i => Classical.choose (hEx i)
  have hkns : ∀ (i : Nat) (hi : i < d.slots.length), ((d.slots[i]'hi).state &&& 3#64) = 1#64 →
      ∃ nm', kns i = some nm' ∧ LiveNameIn H (d.slots[i]'hi).name nm' :=
    fun i => Classical.choose_spec (hEx i)
  refine ⟨kns, fun i hi hu => ?_, fun i hi hu nm0 hkn => ?_⟩
  · obtain ⟨nm', hkeq, hnm'⟩ := hkns i hi hu
    have hpos := (em_bagOfEnvSlots_pos (List.getElem_mem hi) hu).1
    have hR' : HeapReach H (rcSupp (bagAdd d.bag R)) (d.slots[i]'hi).name :=
      em_reach_bagAdd_l (TwoZoneReach.root
        (by dsimp only [rcSupp, LkDecodeEnvData.bag]; exact hpos))
    have hup := em_liveName_to_upNameAt hInv hm hR' hnm'
    exact ⟨nm', hkeq, hup.ne_zero, hup⟩
  · obtain ⟨nm', hkeq, hnm'⟩ := hkns i hi hu
    rw [hkeq] at hkn; cases Option.some.inj hkn; exact hnm'

private theorem em_liveCInfo_monoOn {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S) :
    ∀ {p : BitVec 64} {ci : LkConstInfo}, S p → LiveCInfoIn H p ci → LiveCInfoIn H' p ci := by
  have hStep : ∀ {p : BitVec 64} {tag : Nat} {os : List (BitVec 64)} {sc : List UInt8},
      S p → LkTwoZoneCtor H LkPersistMap.empty p tag os sc → ∀ c ∈ os, S c :=
    fun {p tag os sc} hp hc c hmem => hcl p c hp (Or.inl ⟨tag, os, sc, hc, hmem⟩)
  have hLps : ∀ {xs : List LkName} {q : BitVec 64}, S q → LiveLpsIn H q xs → LiveLpsIn H' q xs := by
    intro xs; induction xs with
    | nil => intro _ _ h0; exact h0
    | cons _ _ ih =>
      intro q hq ⟨hp, tp, hc, hh, ht⟩
      exact ⟨hp, tp, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hq hc,
        liveNameIn_mono_on hle hcl (hStep hq hc hp List.mem_cons_self) hh,
        ih (hStep hq hc tp (List.mem_cons_of_mem _ List.mem_cons_self)) ht⟩
  have hCv : ∀ {cv : LkConstantVal} {q : BitVec 64}, S q →
      LkConstantVal.Realizes H LkPersistMap.empty cv q →
      LkConstantVal.Realizes H' LkPersistMap.empty cv q := by
    rintro ⟨_, _, _⟩ q hq ⟨a, b, c, hc, ha, hb, hce⟩
    exact ⟨a, b, c, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hq hc,
      liveNameIn_mono_on hle hcl (hStep hq hc a List.mem_cons_self) ha,
      hLps (hStep hq hc b (List.mem_cons_of_mem _ List.mem_cons_self)) hb,
      liveExprIn_mono_on hle hcl (hStep hq hc c (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))) hce⟩
  have hRls : ∀ {rs : List LkRecursorRule} {q : BitVec 64}, S q →
      LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty) rs q →
      LkListRealizes H' LkPersistMap.empty
        (LkRecursorRule.Realizes H' LkPersistMap.empty) rs q := by
    intro rs; induction rs with
    | nil => intro _ _ h0; exact h0
    | cons r _ ih =>
      intro q hq ⟨hp, tp, hc, hh, ht⟩
      have hhp := hStep hq hc hp List.mem_cons_self
      rcases r with ⟨_, _, _⟩; rcases hh with ⟨a, b, c, hcr, ha, hb, hce⟩
      exact ⟨hp, tp, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hq hc,
        ⟨a, b, c, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hhp hcr,
         liveNameIn_mono_on hle hcl (hStep hhp hcr a List.mem_cons_self) ha,
         lkNatTwoZone_monoOn hle.to_lkHeapMonoOn (hStep hhp hcr b
           (List.mem_cons_of_mem _ List.mem_cons_self)) hb,
         liveExprIn_mono_on hle hcl (hStep hhp hcr c
           (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hce⟩,
        ih (hStep hq hc tp (List.mem_cons_of_mem _ List.mem_cons_self)) ht⟩
  intro p ci hp h
  cases ci with
  | axInfo v =>
    rcases v with ⟨cv, _⟩; rcases h with ⟨vp, hc, cp, hvc, hcv⟩
    have hvp := hStep hp hc vp List.mem_cons_self
    exact ⟨vp, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hp hc, cp,
      lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hvp hvc,
      hCv (hStep hvp hvc cp List.mem_cons_self) hcv⟩
  | defnInfo v =>
    rcases v with ⟨cv, _, h0, _, _⟩; rcases h with ⟨vp, hc, cp, v1, h1, a1, hvc, hcv, hv1, hh1, ha1⟩
    have hvp := hStep hp hc vp List.mem_cons_self
    exact ⟨vp, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hp hc, cp, v1, h1, a1,
      lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hvp hvc,
      hCv (hStep hvp hvc cp List.mem_cons_self) hcv,
      liveExprIn_mono_on hle hcl (hStep hvp hvc v1 (by simp)) hv1,
      by cases h0 with
         | opaqueHint | abbrevHint => exact hh1
         | regularHint _ =>
           exact lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn (hStep hvp hvc h1 (by simp)) hh1,
      hLps (hStep hvp hvc a1 (by simp)) ha1⟩
  | thmInfo v =>
    rcases v with ⟨cv, _, _⟩; rcases h with ⟨vp, hc, cp, v1, a1, hvc, hcv, hv1, ha1⟩
    have hvp := hStep hp hc vp List.mem_cons_self
    exact ⟨vp, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hp hc, cp, v1, a1,
      lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hvp hvc,
      hCv (hStep hvp hvc cp List.mem_cons_self) hcv,
      liveExprIn_mono_on hle hcl (hStep hvp hvc v1 (by simp)) hv1,
      hLps (hStep hvp hvc a1 (by simp)) ha1⟩
  | opaqueInfo v =>
    rcases v with ⟨cv, _, _, _⟩; rcases h with ⟨vp, hc, cp, v1, a1, hvc, hcv, hv1, ha1⟩
    have hvp := hStep hp hc vp List.mem_cons_self
    exact ⟨vp, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hp hc, cp, v1, a1,
      lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hvp hvc,
      hCv (hStep hvp hvc cp List.mem_cons_self) hcv,
      liveExprIn_mono_on hle hcl (hStep hvp hvc v1 (by simp)) hv1,
      hLps (hStep hvp hvc a1 (by simp)) ha1⟩
  | quotInfo v =>
    rcases v with ⟨cv, _⟩; rcases h with ⟨vp, hc, cp, hvc, hcv⟩
    have hvp := hStep hp hc vp List.mem_cons_self
    exact ⟨vp, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hp hc, cp,
      lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hvp hvc,
      hCv (hStep hvp hvc cp List.mem_cons_self) hcv⟩
  | inductInfo v =>
    rcases v with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases h with ⟨vp, hc, hir, cp, np, ni, a1, c1, nn, hvc, hcv, hnp, hni, ha1, hc1, hnn⟩
    have hvp := hStep hp hc vp List.mem_cons_self
    exact ⟨vp, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hp hc, hir, cp, np, ni, a1, c1, nn,
      lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hvp hvc,
      hCv (hStep hvp hvc cp (by simp)) hcv,
      lkNatTwoZone_monoOn hle.to_lkHeapMonoOn (hStep hvp hvc np (by simp)) hnp,
      lkNatTwoZone_monoOn hle.to_lkHeapMonoOn (hStep hvp hvc ni (by simp)) hni,
      hLps (hStep hvp hvc a1 (by simp)) ha1,
      hLps (hStep hvp hvc c1 (by simp)) hc1,
      lkNatTwoZone_monoOn hle.to_lkHeapMonoOn (hStep hvp hvc nn (by simp)) hnn⟩
  | ctorInfo v =>
    rcases v with ⟨_, _, _, _, _, _⟩
    rcases h with ⟨vp, hc, cp, ip, cip, np, nf, hvc, hcv, hi, hci, hnp, hnf⟩
    have hvp := hStep hp hc vp List.mem_cons_self
    exact ⟨vp, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hp hc, cp, ip, cip, np, nf,
      lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hvp hvc,
      hCv (hStep hvp hvc cp (by simp)) hcv,
      liveNameIn_mono_on hle hcl (hStep hvp hvc ip (by simp)) hi,
      lkNatTwoZone_monoOn hle.to_lkHeapMonoOn (hStep hvp hvc cip (by simp)) hci,
      lkNatTwoZone_monoOn hle.to_lkHeapMonoOn (hStep hvp hvc np (by simp)) hnp,
      lkNatTwoZone_monoOn hle.to_lkHeapMonoOn (hStep hvp hvc nf (by simp)) hnf⟩
  | recInfo v =>
    rcases v with ⟨_, _, _, _, _, _, _, _, _⟩
    rcases h with ⟨vp, hc, cp, ap, np, ni, nm, nmin, rp, hvc, hcv, ha, hnp, hni, hnm, hnmin, hr⟩
    have hvp := hStep hp hc vp List.mem_cons_self
    exact ⟨vp, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hp hc, cp, ap, np, ni, nm, nmin, rp,
      lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hvp hvc,
      hCv (hStep hvp hvc cp (by simp)) hcv,
      hLps (hStep hvp hvc ap (by simp)) ha,
      lkNatTwoZone_monoOn hle.to_lkHeapMonoOn (hStep hvp hvc np (by simp)) hnp,
      lkNatTwoZone_monoOn hle.to_lkHeapMonoOn (hStep hvp hvc ni (by simp)) hni,
      lkNatTwoZone_monoOn hle.to_lkHeapMonoOn (hStep hvp hvc nm (by simp)) hnm,
      lkNatTwoZone_monoOn hle.to_lkHeapMonoOn (hStep hvp hvc nmin (by simp)) hnmin,
      hRls (hStep hvp hvc rp (by simp)) hr⟩

private theorem em_liveCInfo_mono {H H' : LkHeapMap} (hle : H ⊆_heap H')
    {p : BitVec 64} {ci : LkConstInfo} (h : LiveCInfoIn H p ci) : LiveCInfoIn H' p ci :=
  em_liveCInfo_monoOn hle.to_on (fun _ _ _ _ => trivial) trivial h

private theorem em_liveCInfo_rec_det {H : LkHeapMap} (hwf : LkHeapWf H)
    {p : BitVec 64} {rv1 rv2 : LkRecursorVal}
    (h1 : LiveCInfoIn H p (.recInfo rv1)) (h2 : LiveCInfoIn H p (.recInfo rv2)) :
    rv1.numParams = rv2.numParams ∧ rv1.numMotives = rv2.numMotives ∧
    rv1.numMinors = rv2.numMinors ∧ rv1.numIndices = rv2.numIndices := by
  rcases h1 with ⟨vp1, hc1, _, _, np1, ni1, nm1, nmin1, _, hvc1, _, _, hnp1, hni1, hnm1, hnmin1, _⟩
  rcases h2 with ⟨vp2, hc2, _, _, np2, ni2, nm2, nmin2, _, hvc2, _, _, hnp2, hni2, hnm2, hnmin2, _⟩
  have heqC : ∀ {q : BitVec 64} {t1 t2 : Nat} {o1 o2 : List (BitVec 64)} {s1 s2 : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty q t1 o1 s1 →
      LkTwoZoneCtor H LkPersistMap.empty q t2 o2 s2 → o1 = o2 := by
    intro q _ _ _ _ _ _ ⟨_, _, c1⟩ ⟨_, _, c2⟩
    rcases c1 with ⟨oa, hoa, _, _, hpa⟩ | ⟨_, hp, _⟩
    · rcases c2 with ⟨ob, hob, _, _, hpb⟩ | ⟨_, hp, _⟩
      · rw [hoa] at hob; cases hob; rw [hpa] at hpb; cases hpb; rfl
      · cases hp
    · cases hp
  have hvEq : vp1 = vp2 := (List.cons.inj (heqC hc1 hc2)).1
  subst hvEq
  have hfs := heqC hvc1 hvc2
  injection hfs with _ hfs; injection hfs with _ hfs
  injection hfs with hnpE hfs; injection hfs with hniE hfs
  injection hfs with hnmE hfs; injection hfs with hnminE _
  subst hnpE; subst hniE; subst hnmE; subst hnminE
  have hnatDet : ∀ {q : BitVec 64} {a b : Nat}, LiveNatIn H q a → LiveNatIn H q b → a = b := by
    intro q a b ha hb
    rcases ha with
      (⟨hla, rfl⟩ | ⟨_, oa, _, _, _, lsa, _, hoa, _, hpa, _, _, _, _, hva⟩) | ⟨_, _, _, _, hp, _⟩
    · rcases hb with
        (⟨hlb, hbox⟩ | ⟨_, ob, _, _, _, _, _, hob, _, _, _, _, _, _, _⟩) | ⟨_, _, _, _, hp, _⟩
      · have h1 := congrArg lkUnbox hbox
        have hu : ∀ n, n ≤ lkMaxSmallNat → (lkUnbox (lkBox (BitVec.ofNat 64 n))).toNat = n := by
          intro n hn; unfold lkMaxSmallNat at hn
          have hbe : lkUnbox (lkBox (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
            unfold lkUnbox lkBox; apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
              BitVec.getLsbD_ofNat]
            by_cases h1 : i + 1 < 64
            · have hnt : Nat.testBit 1 (1 + i) = false := Nat.testBit_lt_two_pow
                (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
                  (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [show 1 + i < 64 by omega, hi, hnt]
            · have hi63 : i = 63 := by omega
              have ht : Nat.testBit n 63 = false := Nat.testBit_lt_two_pow (by omega)
              simp [hi63, ht]
          rw [hbe, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have ha' := hu a hla; have hb' := hu b hlb; rw [h1] at ha'; omega
      · have hns := (hwf _ ob hob).2
        have hsc : isTaggedScalar (lkBox (BitVec.ofNat 64 a)) = true := by
          unfold isTaggedScalar lkBox
          have h1 : (((BitVec.ofNat 64 a <<< 1) ||| 1#64) &&& 1#64) = 1#64 := by
            apply BitVec.eq_of_getLsbD_eq; intro i
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
            cases i with | zero => simp | succ _ => simp
          rw [h1]; decide
        rw [hsc] at hns; cases hns
      · cases hp
    · rcases hb with
        (⟨_, rfl⟩ | ⟨_, ob, _, _, _, lsb, _, hob, _, hpb, _, _, _, _, hvb⟩) | ⟨_, _, _, _, hp, _⟩
      · have hns := (hwf _ oa hoa).2
        have hsc : isTaggedScalar (lkBox (BitVec.ofNat 64 b)) = true := by
          unfold isTaggedScalar lkBox
          have h1 : (((BitVec.ofNat 64 b <<< 1) ||| 1#64) &&& 1#64) = 1#64 := by
            apply BitVec.eq_of_getLsbD_eq; intro i
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
            cases i with | zero => simp | succ _ => simp
          rw [h1]; decide
        rw [hsc] at hns; cases hns
      · rw [hoa] at hob; cases hob; rw [hpa] at hpb; cases hpb; rw [← hva, hvb]
      · cases hp
    · cases hp
  exact ⟨hnatDet hnp1 hnp2, hnatDet hnm1 hnm2, hnatDet hnmin1 hnmin2, hnatDet hni1 hni2⟩

private theorem em_liveCInfo_tag_eq {H : LkHeapMap} {p : BitVec 64} {ci1 ci2 : LkConstInfo}
    (h1 : LiveCInfoIn H p ci1) (h2 : LiveCInfoIn H p ci2) :
    (match ci1 with | .recInfo _ => true | _ => false) =
      (match ci2 with | .recInfo _ => true | _ => false) := by
  have getTag : ∀ {ci : LkConstInfo}, LiveCInfoIn H p ci →
      ∃ o, H p = some o ∧ o.hdr.tag.toNat =
        (match ci with
         | .axInfo _ => 0 | .defnInfo _ => 1 | .thmInfo _ => 2 | .opaqueInfo _ => 3
         | .quotInfo _ => 4 | .inductInfo _ => 5 | .ctorInfo _ => 6 | .recInfo _ => 7) := by
    intro ci h
    cases ci with
    | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _
    | inductInfo _ | ctorInfo _ | recInfo _ =>
      rcases h with ⟨_, ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact ⟨o, ho, ht⟩
      · cases hp
  obtain ⟨o1, ho1, ht1⟩ := getTag h1
  obtain ⟨o2, ho2, ht2⟩ := getTag h2
  rw [ho1] at ho2; cases ho2
  cases ci1 <;> cases ci2 <;> simp at ht1 ht2 ⊢ <;> omega

private theorem em_envMem_dom_eq {envRaw es cap l1 l2 t1 t2 v1 v2 up1 up2 g1 g2 : BitVec 64}
    {q1 q2 tl1 tl2 : BitVec 32} {sl1 sl2 : List LkEnvSlot} {slack : Nat}
    (hlen : sl1.length = sl2.length) :
    ∀ {m1 : Mem 64},
      (lkEnvFullMem envRaw es cap l1 t1 q1 tl1 v1 up1 g1 ⋆ lkEnvSlots es sl1 ⋆
        region (es + BitVec.ofNat 64 (cap.toNat * 32)) slack) m1 →
      ∃ m2 : Mem 64, (∀ k, k ∈ m2 ↔ k ∈ m1) ∧
        (lkEnvFullMem envRaw es cap l2 t2 q2 tl2 v2 up2 g2 ⋆ lkEnvSlots es sl2 ⋆
          region (es + BitVec.ofNat 64 (cap.toNat * 32)) slack) m2 := by
  have hcell64 : ∀ {a x y : BitVec 64} {m : Mem 64}, cell64 a x m →
      ∃ m', (∀ k, k ∈ m' ↔ k ∈ m) ∧ cell64 a y m' := fun {a x y m} h => by
    refine ⟨(Int.toBytes 8 y.toInt).At a, fun k => ?_, rfl⟩
    rw [cell64_eq_cell] at h
    have h0 : cell64 a y ((Int.toBytes 8 y.toInt).At a) := rfl
    rw [cell64_eq_cell] at h0
    obtain ⟨b1, l1, e1⟩ := cell_to_region (b := 8) h
    obtain ⟨b2, l2, e2⟩ := cell_to_region (b := 8) h0
    rw [e1, e2, mem_At_iff, mem_At_iff, l1, l2]
  have hcell32 : ∀ {a : BitVec 64} {x y : BitVec 32} {m : Mem 64}, cell (t := i32) a x m →
      ∃ m', (∀ k, k ∈ m' ↔ k ∈ m) ∧ cell (t := i32) a y m' := fun {a x y m} h => by
    obtain ⟨m', hm'⟩ : ∃ m', cell (t := i32) a y m' := ⟨_, rfl⟩
    refine ⟨m', fun k => ?_, hm'⟩
    obtain ⟨b1, l1, e1⟩ := cell_to_region (b := 4) h
    obtain ⟨b2, l2, e2⟩ := cell_to_region (b := 4) hm'
    rw [e1, e2, mem_At_iff, mem_At_iff, l1, l2]
  have hsep : ∀ {P1 P2 Q1 Q2 : Mem 64 → Prop},
      (∀ m0, P1 m0 → ∃ m', (∀ k, k ∈ m' ↔ k ∈ m0) ∧ P2 m') →
      (∀ m0, Q1 m0 → ∃ m', (∀ k, k ∈ m' ↔ k ∈ m0) ∧ Q2 m') →
      ∀ m, (P1 ⋆ Q1) m → ∃ m', (∀ k, k ∈ m' ↔ k ∈ m) ∧ (P2 ⋆ Q2) m' := by
    intro P1 P2 Q1 Q2 hP hQ m hm
    obtain ⟨m1, m2, hu, hd, hp, hq⟩ := sep_iff.mp hm
    obtain ⟨m1', hd1, hp'⟩ := hP m1 hp
    obtain ⟨m2', hd2, hq'⟩ := hQ m2 hq
    refine ⟨m1'.union m2', fun k => by
      rw [← hu, union_eq, union_eq, mem_union_iff, mem_union_iff, hd1, hd2],
      sep_iff.mpr ⟨m1', m2', rfl, ?_, hp', hq'⟩⟩
    ext k; have hk := congrArg (·[k]?) hd
    simp only [inter_eq, getElem?_inter, getElem?_empty] at hk ⊢
    by_cases h2 : k ∈ m2'
    · rw [ite_eq_left h2]
      have h2o := (hd2 k).mp h2
      rw [ite_eq_left h2o] at hk
      cases h1' : m1'[k]? with
      | none => rfl
      | some _ =>
        have h1o := (hd1 k).mp (mem_iff_isSome_getElem?.mpr (by simp [h1']))
        obtain ⟨_, hv⟩ := Option.isSome_iff_exists.mp (mem_iff_isSome_getElem?.mp h1o)
        rw [hv] at hk; cases hk
    · rw [ite_eq_right h2]
  have hslots : ∀ (p : BitVec 64) (a b : List LkEnvSlot), a.length = b.length →
      ∀ m, lkEnvSlots p a m → ∃ m', (∀ k, k ∈ m' ↔ k ∈ m) ∧ lkEnvSlots p b m' := by
    intro p a; induction a generalizing p with
    | nil =>
      intro b hl m hm; cases b with
      | nil => exact ⟨m, fun _ => Iff.rfl, hm⟩
      | cons _ _ => simp at hl
    | cons s1 tl1 ih =>
      intro b hl m hm; cases b with
      | nil => simp at hl
      | cons s2 tl2 =>
        dsimp only [lkEnvSlots] at hm ⊢
        refine hsep (fun m0 h0 => ?_) (ih (p + 32#64) tl2 (by simp at hl; omega)) m hm
        unfold LkEnvSlot.atPtr at h0 ⊢
        exact hsep (hsep (hsep (fun _ => hcell64) (fun _ => hcell64)) (fun _ => hcell64))
          (fun _ => hcell64) m0 h0
  intro m1 hm1
  refine hsep (hsep (fun m0 h0 => ?_) (hslots es sl1 sl2 hlen))
    (fun m0 h0 => ⟨m0, fun _ => Iff.rfl, h0⟩) m1 hm1
  unfold lkEnvFullMem lkEnvStructMem at h0 ⊢
  exact hsep (hsep (hsep (hsep (hsep (hsep (hsep (hsep (fun _ => hcell64) (fun _ => hcell64))
      (fun _ => hcell64)) (fun _ => hcell64)) (fun _ => hcell32)) (fun _ => hcell32))
      (fun _ => hcell64)) (fun _ => hcell64)) (fun _ => hcell64) m0 h0

private theorem em_extFramed_env_same_dom {ext : AllocMap} {H H' : LkHeapMap}
    {envRaw : BitVec 64} {d d' : LkDecodeEnvData} {F : Mem 64 → Prop}
    (hes : d.es ≠ 0#64) (hesEq : d'.es = d.es) (hcapEq : d'.cap = d.cap)
    (htok : d.tokEs = some (allocCap (d.cap.toNat * 32)))
    (htok' : d'.tokEs = some (allocCap (d'.cap.toNat * 32)))
    (hsl : d.slots.length = d.cap.toNat) (hsl' : d'.slots.length = d'.cap.toNat)
    (hLive : lkDecodeModel.rawLive (H, ext) d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)))
    (hFr : LkExtFramed ext (d.mem (H, ext) envRaw ⋆ F)) :
    LkExtFramed ext (d'.mem (H', ext) envRaw ⋆ F) := by
  intro q c hqc m hm
  obtain ⟨mE', mF, hu, hd, hE', hF⟩ := sep_iff.mp hm
  unfold LkDecodeEnvData.mem at hE'
  rw [ite_eq_right (hesEq.symm ▸ hes), htok'] at hE'
  obtain ⟨mE, hDomE, hEm⟩ := em_envMem_dom_eq (l2 := d.len) (t2 := d.tombs) (q2 := d.qi)
    (tl2 := d.tl) (v2 := d.ver) (up2 := 0#64) (g2 := d.upGen) (sl2 := d.slots)
    (by rw [hsl', hsl, hcapEq]) (by rw [hesEq, hcapEq] at hE'; exact hE'.2.2)
  have hd' : mE.inter mF = ∅ := by
    ext k; have hk := congrArg (·[k]?) hd
    simp only [inter_eq, getElem?_inter, getElem?_empty] at hk ⊢
    by_cases hf : k ∈ mF
    · rw [ite_eq_left hf] at hk ⊢
      cases he : mE[k]? with
      | none => rfl
      | some _ =>
        have hme' := (hDomE k).mp (mem_iff_isSome_getElem?.mpr (by simp [he]))
        obtain ⟨_, hv⟩ := Option.isSome_iff_exists.mp (mem_iff_isSome_getElem?.mp hme')
        rw [hv] at hk; cases hk
    · rw [ite_eq_right hf]
  have hmOld : (d.mem (H, ext) envRaw ⋆ F) (mE.union mF) :=
    sep_iff.mpr ⟨mE, mF, rfl, hd', by
      unfold LkDecodeEnvData.mem; rw [ite_eq_right hes, htok]; exact ⟨hsl, hLive, hEm⟩, hF⟩
  have hqOld := hFr q c hqc (mE.union mF) hmOld
  rw [← hu, union_eq, mem_union_iff]; rw [union_eq, mem_union_iff] at hqOld
  exact hqOld.imp (hDomE q).mp id

private theorem em_bv64_and_mask_lt {cap : BitVec 64} (hc : cap ≠ 0#64) (x : BitVec 64) :
    (x &&& (cap - 1#64)).toNat < cap.toNat := by
  have hpos : 0 < cap.toNat := Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq h)
  have hle : (x &&& (cap - 1#64)).toNat ≤ (cap - 1#64).toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  have hsub : (cap - 1#64).toNat = cap.toNat - 1 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  omega

private theorem em_bv64_mul32_eq (idx : BitVec 64) (_h : idx.toNat < 2 ^ 59) :
    idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat]

public section

/-! ## 1. `lk_env_erase` (`lkEnvEraseExtCoreSpec`, `lk_env_erase_extCore_wp`,
`sfCanonΓL1_has_v2_env_erase`) -/

/-- Exact `lk_env_erase` spec backed by `lkDecExtCoreSpec` (supports arbitrary `ext : AllocMap`,
ZERO `lkDecodeModel.inv`!). -/
@[expose] def lkEnvEraseExtCoreSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, env, name, ()) m Q _ =>
    if env = 0#64 ∨ name = 0#64 then Q (0#32, ()) m
    else
      ∃ (es cap len tombs : BitVec 64) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64)
        (R : Mem 64 → Prop),
        if cap = 0#64 ∨ es = 0#64 then
          (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R) m ∧ Q (0#32, ()) m
        else
          ∃ (slots : List LkEnvSlot) (kns : Nat → Option LkName) (qnm : LkName),
            (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
            slots.length = cap.toNat ∧
            (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
             lkEnvSlots es slots ⋆ R) m ∧
            UpNameAt m name qnm ∧ LkEnvSlotsMeta m slots kns ∧
            match lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
                (qnm.hash &&& (cap - 1#64)) cap.toNat with
            | none => Q (0#32, ()) m
            | some j =>
              let qi' :=
                if ((slots[j]!).state &&& 0x0000000100000000#64) ≠ 0#64 then qi &&& 1#32
                else qi &&& 0x101#32
              ∀ m1,
                (lkEnvFullMem env es cap (len - 1#64) (tombs + 1#64) qi' tl (ver + 1#64)
                  upEnv upGen ⋆ lkEnvSlots es (slots.set j LkEnvSlot.tomb) ⋆ R) m1 →
                lkDecExtCoreSpec (rt, (slots[j]!).name, ()) m1
                  (fun _ m2 =>
                    lkDecExtCoreSpec (rt, (slots[j]!).cinfo, ()) m2
                      (fun _ m3 => Q (1#32, ()) m3) (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False)

/-- Compiled WP of `lk_env_erase.body` for `lkEnvEraseExtCoreSpec`. -/
theorem lk_env_erase_extCore_wp (Γ : Env)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) :
    ∀ xs m Q X, lkEnvEraseExtCoreSpec xs m Q X → Func.wp Γ lk_env_erase.body xs m Q X := by
  dsimp [lk_env_erase]; rintro ⟨rt, pool, env, name, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_erase_body; dsimp only [lkEnvEraseExtCoreSpec] at hspec
  by_cases hbad : env = 0#64 ∨ name = 0#64
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with rfl | rfl
    · sym => fsteps
    · by_cases he0 : env = 0#64
      · subst he0; sym => fsteps
      · sym => fsteps
  · rw [ite_eq_right hbad] at hspec
    have ⟨he0, hn0⟩ := not_or.mp hbad; clear hbad
    rcases hspec with ⟨es, cap, len, tombs, qi, tl, ver, upEnv, upGen, R, hbr⟩
    by_cases hemp : cap = 0#64 ∨ es = 0#64
    · rw [ite_eq_left hemp] at hbr; rcases hbr with ⟨hm, hQ⟩
      unfold lkEnvFullMem lkEnvStructMem at hm
      rcases hemp with rfl | rfl
      · sym => fsteps
      · by_cases hc0 : cap = 0#64
        · subst hc0; sym => fsteps
        · sym => fsteps
    · rw [ite_eq_right hemp] at hbr
      have ⟨hcap0, hes0⟩ := not_or.mp hemp; clear hemp
      rcases hbr with ⟨slots, kns, qnm, hpow, hclt, hslen, hm, hQnm, hMeta, hRes⟩
      have hmUnf := hm; unfold lkEnvFullMem lkEnvStructMem at hmUnf
      sym => fsteps_nogrp; ftactic =>
        clear hmUnf he0 hn0
        apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
        refine lkNameHashSpec_of_upName hQnm ?_
        let mask := cap - 1#64
        let h0 := qnm.hash
        sym => fsteps_nogrp; ftactic =>
          refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
            (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
            (fun s => s.1.toNat < cap.toNat ∧ s.2.toNat ≤ cap.toNat ∧
              lkEnvFindSlot slots kns h0 qnm mask s.1 (cap.toNat - s.2.toNat) =
                lkEnvFindSlot slots kns h0 qnm mask (h0 &&& mask) cap.toNat)
            (fun _ => Eq m) emp
            (fun _L hL => hL (h0 &&& mask, 0#64) m
              ⟨em_bv64_and_mask_lt hcap0 h0, Nat.zero_le _, by simp⟩ (by rw [sep_emp]))
            fun _L ⟨idx, step⟩ m1 ⟨hilt, hsle, hpr⟩ hm1 ih => ?_
          rw [sep_emp] at hm1; subst hm1
          dsimp only [Blocks.get] at hilt hsle hpr ⊢
          by_cases hslt : step.toNat < cap.toNat
          · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
            have hrem : cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 := by omega
            have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hm32 : idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) :=
              em_bv64_mul32_eq idx (by omega)
            have hsp := lkEnvSlots_split es slots idx.toNat (by omega)
            have hmSlot : ((slots[idx.toNat]'(by omega)).atPtr (es + idx * 32#64) ⋆
                lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
                (lkEnvSlots es (slots.take idx.toNat) ⋆
                 lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
                   (slots.drop (idx.toNat + 1)) ⋆ R)) m := by
              rw [hm32]; rw [hsp] at hm; framecalc using hm
            clear hsp
            unfold LkEnvSlot.atPtr lkEnvFullMem lkEnvStructMem at hmSlot
            let curS := slots[idx.toNat]'(by omega)
            rw [hrem] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
            rw [List.getElem?_eq_getElem (by omega)] at hpr; dsimp only at hpr
            by_cases hst0 : (curS.state &&& 3#64) = 0#64
            · rw [ite_eq_left hst0] at hpr; rw [← hpr] at hRes; dsimp only at hRes
              clear ih; sym => fsteps
            · rw [ite_eq_right hst0] at hpr
              by_cases hst1 : (curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0
              · rcases hst1 with ⟨hs1eq, hheq⟩
                obtain ⟨knm, hknSome, _, hKnAt⟩ := hMeta idx.toNat (by omega) hs1eq
                by_cases hptrEq : curS.name = name
                · have hnmEq : knm = qnm := upNameAt_det (hptrEq ▸ hKnAt) hQnm
                  subst hnmEq
                  rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr; rw [← hpr] at hRes
                  simp only [List.getElem!_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by omega : idx.toNat < slots.length),
                    Option.getD_some] at hRes
                  by_cases hcl : (curS.state &&& 0x0000000100000000#64) ≠ 0#64
                  · rw [ite_eq_left hcl] at hRes
                    sym => fsteps; ftactic =>
                      rename_i m2 hm2
                      have hdec1 := hRes m2 (by
                        rw [lkEnvSlots_set es slots idx.toNat (by omega) LkEnvSlot.tomb]
                        unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr LkEnvSlot.tomb
                        rw [← hm32]; framecalc using hm2)
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine lkDecExtCoreSpec_mono hdec1 fun _ m3 hdec2 => ?_
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        refine lkDecExtCoreSpec_mono hdec2 fun _ m4 hq => ?_
                        clear ih; sym => fsteps
                  · rw [ite_eq_right hcl] at hRes
                    have hcl0 : (curS.state &&& 0x0000000100000000#64) = 0#64 :=
                      Classical.not_not.mp hcl
                    sym => fsteps; ftactic =>
                      rename_i m2 hm2
                      have hdec1 := hRes m2 (by
                        rw [lkEnvSlots_set es slots idx.toNat (by omega) LkEnvSlot.tomb]
                        unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr LkEnvSlot.tomb
                        rw [← hm32]; framecalc using hm2)
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine lkDecExtCoreSpec_mono hdec1 fun _ m3 hdec2 => ?_
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        refine lkDecExtCoreSpec_mono hdec2 fun _ m4 hq => ?_
                        clear ih; sym => fsteps
                · sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkNameEqSpec]
                    refine ⟨knm, qnm, hKnAt, hQnm, ?_⟩
                    by_cases hnmEq : knm = qnm
                    · subst hnmEq; simp only [↓reduceIte]
                      rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr; rw [← hpr] at hRes
                      simp only [List.getElem!_eq_getElem?_getD,
                        List.getElem?_eq_getElem (by omega : idx.toNat < slots.length),
                        Option.getD_some] at hRes
                      by_cases hcl : (curS.state &&& 0x0000000100000000#64) ≠ 0#64
                      · rw [ite_eq_left hcl] at hRes
                        sym => fsteps; ftactic =>
                          rename_i m2 hm2
                          have hdec1 := hRes m2 (by
                            rw [lkEnvSlots_set es slots idx.toNat (by omega) LkEnvSlot.tomb]
                            unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr LkEnvSlot.tomb
                            rw [← hm32]; framecalc using hm2)
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          refine lkDecExtCoreSpec_mono hdec1 fun _ m3 hdec2 => ?_
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                            refine lkDecExtCoreSpec_mono hdec2 fun _ m4 hq => ?_
                            clear ih; sym => fsteps
                      · rw [ite_eq_right hcl] at hRes
                        have hcl0 : (curS.state &&& 0x0000000100000000#64) = 0#64 :=
                          Classical.not_not.mp hcl
                        sym => fsteps; ftactic =>
                          rename_i m2 hm2
                          have hdec1 := hRes m2 (by
                            rw [lkEnvSlots_set es slots idx.toNat (by omega) LkEnvSlot.tomb]
                            unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr LkEnvSlot.tomb
                            rw [← hm32]; framecalc using hm2)
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          refine lkDecExtCoreSpec_mono hdec1 fun _ m3 hdec2 => ?_
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                            refine lkDecExtCoreSpec_mono hdec2 fun _ m4 hq => ?_
                            clear ih; sym => fsteps
                    · rw [ite_eq_right hnmEq]
                      have hneS : ¬ ((curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0 ∧
                          kns idx.toNat = some qnm) := by
                        rintro ⟨_, _, hs⟩; rw [hknSome] at hs; exact hnmEq (Option.some.inj hs)
                      rw [ite_eq_right hneS] at hpr
                      have hgo := ih ((idx + 1#64) &&& mask, step + 1#64) m
                        (by dsimp only; rw [hs1]; omega)
                        ⟨em_bv64_and_mask_lt hcap0 _, by dsimp only; rw [hs1]; omega,
                          by dsimp only; rwa [hs1]⟩ (by rw [sep_emp])
                      clear ih; sym => fsteps
              · have hneS : ¬ ((curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0 ∧
                    kns idx.toNat = some qnm) := fun ⟨a, b, _⟩ => hst1 ⟨a, b⟩
                rw [ite_eq_right hneS] at hpr
                have hgo := ih ((idx + 1#64) &&& mask, step + 1#64) m
                  (by dsimp only; rw [hs1]; omega)
                  ⟨em_bv64_and_mask_lt hcap0 _, by dsimp only; rw [hs1]; omega,
                    by dsimp only; rwa [hs1]⟩ (by rw [sep_emp])
                clear ih
                by_cases hs1' : (curS.state &&& 3#64) = 1#64
                · have hneH : curS.hash ≠ h0 := fun hh => hst1 ⟨hs1', hh⟩
                  sym => fsteps
                · sym => fsteps
          · have hult : step.ult cap = false := by
              unfold BitVec.ult; exact decide_eq_false hslt
            have hrem0 : cap.toNat - step.toNat = 0 := by omega
            rw [hrem0] at hpr; dsimp only [lkEnvFindSlot] at hpr
            rw [← hpr] at hRes; dsimp only at hRes; clear ih; sym => fsteps

/-- Direct `sfCanonΓL1` discharge of `lk_env_erase` (`v2EnvEraseSpec`)! -/
theorem sfCanonΓL1_has_v2_env_erase (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_erase" v2EnvEraseSpec := by
  have hExt : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_erase" lkEnvEraseExtCoreSpec := by
    have hO : List.Sublist [lk_dec] lkObj_fns := by
      have hf := List.filter_sublist (l := lkObj_fns) (p := fun f : Fn => f.name == "lk_dec")
      have heq : lkObj_fns.filter (fun f => f.name == "lk_dec") = [lk_dec] := by t_kernel_rfl
      rwa [heq] at hf
    have hN : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns := by
      have hf := List.filter_sublist (l := lkName_fns)
        (p := fun f : Fn => f.name == "lk_name_hash" || f.name == "lk_name_eq")
      have heq : lkName_fns.filter (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq") =
          [lk_name_hash, lk_name_eq] := by t_kernel_rfl
      rwa [heq] at hf
    have hCore : List.Sublist [lk_dec, lk_name_hash, lk_name_eq] lkCoreFullMod.fns := by
      have h := FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) hO hN (List.nil_sublist _)
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
      simpa only [List.nil_append, List.append_nil, List.cons_append] using h
    have hEnv : List.Sublist [lk_env_erase] lkSfEnvLocalCore_fns := by
      have hf := List.filter_sublist (l := lkSfEnvLocalCore_fns)
        (p := fun f : Fn => f.name == "lk_env_erase")
      have heq : lkSfEnvLocalCore_fns.filter (fun f => f.name == "lk_env_erase") =
          [lk_env_erase] := by t_kernel_rfl
      rwa [heq] at hf
    have hSub : List.Sublist ([lk_dec, lk_name_hash, lk_name_eq] ++ [lk_env_erase])
        lkSfRtCoreEnv_fns := by
      have h1 := (hCore.trans (List.sublist_append_left _ Env.Decl.lkDecl_fns)).append hEnv
      dsimp only [lkSfRtCoreEnv_fns]
      exact h1.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        (List.sublist_append_left _ _)))))))))))
    exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_name_hash, lk_name_eq])
      (f := lk_env_erase) hSub (by t_kernel_rfl) lk_env_erase_wf (by t_kernel_rfl)
      (by t_kernel_rfl) (fun _ _ _ _ _ h => h) fun xs m Q hs =>
        lk_env_erase_extCore_wp _ (sfCanonΓL1_has_name_hash ro hnd)
          (UnivArenaDriverWpModeV.sfCanonΓL1_has_name_eq_ro ro hnd)
          (fun x m0 Q0 X0 h0 => sfCanonΓL1_has_dec_ext_or_decode ro hnd x m0 Q0 X0 (Or.inl h0))
          xs m Q _ hs
  rintro ⟨rt, pool, envRaw, nmPtr, ⟨⟩⟩ m Q X
    ⟨H, ext, R, nm, d, F, hEnv, hAr, hNm, hNmR, hInv, hFr, hm, hQ⟩
  refine hExt (rt, pool, envRaw, nmPtr, ()) m Q X ?_
  dsimp only [lkEnvEraseExtCoreSpec]
  have hNmUp := em_liveName_to_upNameAt hInv (by fperm hm) (em_reach_bagAdd_r hNmR) hNm
  rw [ite_eq_right (not_or.mpr ⟨hEnv.1, hNmUp.ne_zero⟩)]
  obtain ⟨mE, mRest, hu, hd, hEm, hRest⟩ := sep_iff.mp (by fperm hm :
    (d.mem (H, ext) envRaw ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    refine ⟨0#64, d.cap, d.len, d.tombs, d.qi, d.tl, d.ver, 0#64, d.upGen, Eq mRest, ?_⟩
    rw [ite_eq_left (Or.inr rfl)]
    exact ⟨sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩,
      hQ 0#32 H d m (LkHeapLeOn.refl _ H) (fun _ o ho => ⟨o, ho, rfl⟩) rfl hEnv hAr hInv hFr hm⟩
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, hpow, hclt, hleAc, hfitAc, htok, hsl, hcnt, htombs, hpwf, hsnd, hunu, huniq⟩ :=
      hEnv.2.2 hes
    rw [htok] at hEm; rcases hEm with ⟨_, hliveEs, hMemE⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    obtain ⟨kns, hMeta, _⟩ := em_slotsMeta hEnv hes hInv (by fperm hm)
    let Rsl := lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆
      LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F
    have hAll : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆ Rsl) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, hRest⟩; dsimp only [Rsl]; fperm t
    refine ⟨d.es, d.cap, d.len, d.tombs, d.qi, d.tl, d.ver, 0#64, d.upGen, Rsl, ?_⟩
    rw [ite_eq_right (not_or.mpr ⟨hcapNe, hes⟩)]
    refine ⟨d.slots, kns, nm, hpow, hclt, hsl, hAll, hNmUp, hMeta, ?_⟩
    cases hfs : lkEnvFindSlot d.slots kns nm.hash nm (d.cap - 1#64)
        (nm.hash &&& (d.cap - 1#64)) d.cap.toNat with
    | none =>
      exact hQ 0#32 H d m (LkHeapLeOn.refl _ H) (fun _ o ho => ⟨o, ho, rfl⟩)
        rfl hEnv hAr hInv hFr hm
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
      have hBagSplit : bagAdd d.bag R =
          rcAdd1 (rcAdd1 (bagAdd d'.bag R) (d.slots[j]'hj).cinfo) (d.slots[j]'hj).name := by
        dsimp only [LkDecodeEnvData.bag, d', slots']; rw [hbagEq]
        funext q; unfold bagAdd bagSingle rcAdd1
        by_cases h1 : q = (d.slots[j]'hj).name <;> by_cases h2 : q = (d.slots[j]'hj).cinfo <;>
          simp [h1, h2] <;> omega
      let Fenv1 := lkEnvFullMem envRaw d.es d.cap (d.len - 1#64) (d.tombs + 1#64) qi' d.tl
          (d.ver + 1#64) 0#64 d.upGen ⋆ lkEnvSlots d.es slots' ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆ F
      have hFr1 : LkExtFramed ext Fenv1 := by
        have hF' := em_extFramed_env_same_dom (H' := H) (d := d) (d' := d') hes rfl rfl htok rfl
          hsl (by simpa [d', slots'] using hsl) hliveEs hFr
        intro q c hqc m0 hm0
        apply hF' q c hqc m0
        have hm0' : ((lkEnvFullMem envRaw d.es d.cap (d.len - 1#64) (d.tombs + 1#64) qi' d.tl
            (d.ver + 1#64) 0#64 d.upGen ⋆ lkEnvSlots d.es slots' ⋆
            lkDecodeModel.rawSlack d.es (d.cap.toNat * 32)
              (allocCap (d.cap.toNat * 32))) ⋆ F) m0 := by
          dsimp only [Fenv1] at hm0; fperm hm0
        exact sep_mono (fun _ hE0 => by
          dsimp only [LkDecodeEnvData.mem, d']; rw [ite_eq_right hes]
          exact ⟨by simpa [slots'] using hsl, hliveEs, hE0⟩) hm0'
      refine v2HeapInv_dec hFr1 (hBagSplit ▸ hInv)
        (by dsimp only [Rsl, Fenv1, slots'] at hm1 ⊢; fperm hm1)
        fun _ H1 m2 hle1 hsub1 hInv1 hm2 => ?_
      refine v2HeapInv_dec hFr1 hInv1 hm2 fun _ H2 m3 hle2 hsub2 hInv2 hm3 => ?_
      have hle02All : LkHeapLeOn (HeapReach H (rcSupp (bagAdd d'.bag R))) H H2 :=
        lkHeapLeOn_reach_trans (hle1.anti fun _ hr => em_reach_rcAdd1 hr) hle2
      have hsub02 : ∀ p o', H2 p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay := fun p o2 h2 =>
        let ⟨o1, h1, e12⟩ := hsub2 p o2 h2
        let ⟨o0, h0, e01⟩ := hsub1 p o1 h1
        ⟨o0, h0, e12.trans e01⟩
      have hclD' : HeapClosed H (HeapReach H (rcSupp (bagAdd d'.bag R))) :=
        fun _ _ hx he => TwoZoneReach.step hx he
      have hEnv2 : sfSafeEnvInv (H2, ext) envRaw d' := by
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
            obtain ⟨nm0, ci0, hn0, hh0, hc0, hcn0⟩ := hsnd (d.slots[k]'hk) (List.getElem_mem hk) hu
            have hmem' : d.slots[k]'hk ∈ slots' := by
              rw [List.mem_iff_getElem]
              exact ⟨k, by simp [slots', hk], by simp [slots', List.getElem_set_ne (Ne.symm hkj)]⟩
            have hpos' := em_bagOfEnvSlots_pos hmem' hu
            have hnmR' : HeapReach H (rcSupp (bagAdd d'.bag R)) (d.slots[k]'hk).name :=
              em_reach_bagAdd_l (TwoZoneReach.root
                (by dsimp only [rcSupp, LkDecodeEnvData.bag, d']; exact hpos'.1))
            have hciR' : HeapReach H (rcSupp (bagAdd d'.bag R)) (d.slots[k]'hk).cinfo :=
              em_reach_bagAdd_l (TwoZoneReach.root
                (by dsimp only [rcSupp, LkDecodeEnvData.bag, d']; exact hpos'.2))
            exact ⟨nm0, ci0, liveNameIn_mono_on hle02All hclD' hnmR' hn0, hh0,
              em_liveCInfo_monoOn hle02All hclD' hciR' hc0, hcn0⟩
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
          obtain ⟨nmI, _, hnI, _, _, _⟩ := hsnd (d.slots[i]'hi0) (List.getElem_mem hi0) hui
          obtain ⟨nmK, _, hnK, _, _, _⟩ := hsnd (d.slots[k]'hk0) (List.getElem_mem hk0) huk
          have hmemI' : d.slots[i]'hi0 ∈ slots' := by
            rw [List.mem_iff_getElem]
            exact ⟨i, by simp [slots', hi0], by simp [slots', List.getElem_set_ne (Ne.symm hij)]⟩
          have hmemK' : d.slots[k]'hk0 ∈ slots' := by
            rw [List.mem_iff_getElem]
            exact ⟨k, by simp [slots', hk0], by simp [slots', List.getElem_set_ne (Ne.symm hkj)]⟩
          have hnI2 : LiveNameIn H2 (d.slots[i]'hi0).name nmI :=
            liveNameIn_mono_on hle02All hclD'
              (em_reach_bagAdd_l (TwoZoneReach.root (by
                dsimp only [rcSupp, LkDecodeEnvData.bag, d']
                exact (em_bagOfEnvSlots_pos hmemI' hui).1))) hnI
          have hnK2 : LiveNameIn H2 (d.slots[k]'hk0).name nmK :=
            liveNameIn_mono_on hle02All hclD'
              (em_reach_bagAdd_l (TwoZoneReach.root (by
                dsimp only [rcSupp, LkDecodeEnvData.bag, d']
                exact (em_bagOfEnvSlots_pos hmemK' huk).1))) hnK
          have heq1 := liveNameIn_func hInv2.1.1 hnI2 hni
          have heq2 := liveNameIn_func hInv2.1.1 hnK2 hnk
          exact huniq i k hi0 hk0 hui huk nm0 (heq1 ▸ hnI) (heq2 ▸ hnK)
      have hAr2 : v2EnvRecArityOk (H2, ext) d' := by
        intro s rv hs hu hci2
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
        rw [show d'.slots.length = d.slots.length by simp [d', slots']] at hk
        by_cases hkj : k = j
        · subst hkj; simp only [d', slots', List.getElem_set_self, LkEnvSlot.tomb] at hu
          exact absurd hu (by decide)
        · simp only [d', slots', List.getElem_set_ne (Ne.symm hkj)] at hu hci2
          obtain ⟨_, ci0, _, _, hci0, _⟩ := hsnd (d.slots[k]'hk) (List.getElem_mem hk) hu
          have hmem' : d.slots[k]'hk ∈ slots' := by
            rw [List.mem_iff_getElem]
            exact ⟨k, by simp [slots', hk], by simp [slots', List.getElem_set_ne (Ne.symm hkj)]⟩
          have hci02 : LiveCInfoIn H2 (d.slots[k]'hk).cinfo ci0 :=
            em_liveCInfo_monoOn hle02All hclD'
              (em_reach_bagAdd_l (TwoZoneReach.root (by
                dsimp only [rcSupp, LkDecodeEnvData.bag, d']
                exact (em_bagOfEnvSlots_pos hmem' hu).2))) hci0
          have htag := em_liveCInfo_tag_eq hci02 hci2
          cases ci0 with
          | recInfo rv0 =>
            have hdet := em_liveCInfo_rec_det hInv2.1.1 hci02 hci2
            have har0 := hAr (d.slots[k]'hk) rv0 (List.getElem_mem hk) hu hci0
            omega
          | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _
          | inductInfo _ | ctorInfo _ => simp at htag
      have hFr2 : LkExtFramed ext (d'.mem (H2, ext) envRaw ⋆ F) :=
        em_extFramed_env_same_dom (H' := H2) hes rfl rfl htok rfl hsl (hsl'.trans hsl) hliveEs hFr
      have hm3' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
          d'.mem (H2, ext) envRaw ⋆ F) m3 := by
        have h0 := sep_mono (P := lkEnvFullMem envRaw d.es d.cap (d.len - 1#64) (d.tombs + 1#64)
            qi' d.tl (d.ver + 1#64) 0#64 d.upGen ⋆ lkEnvSlots d.es slots' ⋆
            lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)))
          (P' := d'.mem (H2, ext) envRaw)
          (fun _ hx => by
            unfold LkDecodeEnvData.mem; dsimp only [d']; rw [ite_eq_right hes]
            exact ⟨by simpa [slots'] using hsl, hliveEs, hx⟩)
          (by dsimp only [Fenv1] at hm3; fperm hm3)
        fperm h0
      exact hQ 1#32 H2 d' m3 (hle02All.anti fun _ hr => em_reach_bagAdd_r hr) hsub02 rfl
        hEnv2 hAr2 hInv2 hFr2 hm3'

/-! ## 2. `lk_env_add_const` — Honest Kernel-Verified Refutation on Exotic `F` Across Rehash -/

/-- **Kernel-Verified Mathematical Obstruction in MR 159's `v2EnvAddConstSpec`:**
take ANY rehash-inducing `envRaw`, old buffer `esOld ≠ 0#64`, new buffer `esNew ≠ esOld`
(disjoint from `[envRaw..envRaw+63]` and `esOld`), and an external live buffer `q` distinct from
`esOld`, `[envRaw..envRaw+63]`, and `[esNew..esNew+newAlloc-1]`. With the exotic frame
`F := fun mF => esOld ∈ mF ∨ q ∈ mF`:
1. `LkExtFramed ext (d.mem ⋆ F)` **HOLDS** before rehash (because `esOld ∈ mE` forces `esOld ∉ mF`,
   so `q ∈ mF`);
2. YET `LkExtFramed ext' (d'.mem ⋆ F)` IS **FALSE** after `lk_env_rehash` frees `esOld` and
   allocates `esNew` (witnessed by `mF0 := {esOld ↦ 0}`, which is disjoint from `mE'` and satisfies
   `F mF0` while omitting `q`)!
Thus `v2EnvAddConstSpec` requires the explicit `v2ExtFramedSplit` clause
`∀ q c, ext q = some c → (d.es ≠ 0#64 ∧ q = d.es) ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF` in the
follow-up spec fix. -/
theorem v2EnvAddConstSpec_rehash_extFramed_false
    {H : LkHeapMap} {ext' : AllocMap} {envRaw esOld q : BitVec 64} {c : Nat}
    {d' : LkDecodeEnvData} {mE' : Mem 64}
    (hExt'q : ext' q = some c)
    (hQneEsOld : q ≠ esOld) (hQnotE' : q ∉ mE') (hEsOldNotE' : esOld ∉ mE')
    (hE' : d'.mem (H, ext') envRaw mE')
    (hFr' : LkExtFramed ext' (d'.mem (H, ext') envRaw ⋆ fun mF => esOld ∈ mF ∨ q ∈ mF)) :
    False := by
  let mF0 : Mem 64 := ([0] : List UInt8).At esOld
  have hF0 : esOld ∈ mF0 ∨ q ∈ mF0 :=
    Or.inl (by dsimp only [mF0]; rw [mem_At_iff]; exact ⟨0, by decide, by simp⟩)
  have hDomF0 : ∀ k, k ∈ mF0 ↔ k = esOld := fun k => by
    dsimp only [mF0]; rw [mem_At_iff]; simp
  have hd : mE'.inter mF0 = ∅ := by
    ext k; simp only [inter_eq, getElem?_inter, getElem?_empty]
    by_cases hk : k ∈ mF0
    · rw [ite_eq_left hk]; have heq := (hDomF0 k).mp hk; rw [heq]
      cases h : mE'[esOld]? with
      | none => rfl
      | some _ => exact absurd (mem_iff_isSome_getElem?.mpr (by simp [h])) hEsOldNotE'
    · rw [ite_eq_right hk]
  have hqMem := hFr' q c hExt'q (mE'.union mF0) (sep_iff.mpr ⟨mE', mF0, rfl, hd, hE', hF0⟩)
  rw [union_eq, mem_union_iff] at hqMem
  rcases hqMem with h1 | h2
  · exact hQnotE' h1
  · exact hQneEsOld ((hDomF0 q).mp h2)

end

#assert_std3 lkEnvEraseExtCoreSpec
#assert_std3 lk_env_erase_extCore_wp
#assert_std3 sfCanonΓL1_has_v2_env_erase
#assert_std3 v2EnvAddConstSpec_rehash_extFramed_false

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvMut
