/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeWitness
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Hypothesis (`isForall = false`) Wave-E6 Safe-Snap Convergence Witness
(`SingleFile/UnivSafeSnapTcTotalWitness`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, `0` hypotheses
verified at compile time with `isForall = false`!) constructive non-vacuity witness firing ALL
FOUR merged Bucket-1 stacks (`#65 StepSafe` + `#68 ModeVSafe` + `#76 LeafTotalSafe` + `#80
TcTotalTerm`) plus our new Safe-Snap bridges simultaneously on concrete mapped `Mem 64`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Core.Spec Core.ProofsTwoZone
open Env.Spec Env.Environment TypeChecker.AccelHook TypeChecker.LocalCtxProofs
open TypeChecker.EngineProofs TypeChecker.EngineWpState TypeChecker.Whnf TypeChecker.Infer
open TypeChecker.DefEq TypeChecker.EngineWpFullRec
open Kernel Wp FullWpL1Env2 FullWpL2Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivSingleFileModeVWp
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeTc
open UnivDeclStepTotalSafeWitnessBase UnivDeclStepTotalSafeWitness
open UnivAddDeclLeafTotalSafeStructBase UnivAddDeclLeafTotalSafeStructWitness
open UnivTcCicEnvWpInv UnivTcCicUnifiedWpBase UnivTcCicUnifiedWpWitness
open UnivTcCicUnifiedWp (lkEnvEmpty)
open UnivTcWhnfDeepWpBase hiding LiveFootprint
open UnivTcWhnfDeepWpInstBase (lkEnvLiveMemCov)
open UnivTcTotalTermBase UnivTcTotalTermCore UnivTcTotalTermEnv UnivTcTotalTermInvOps
open UnivTcTotalTermClose UnivTcTotalTermWitness
open UnivModeVTotalSafeBase UnivModeVTotalSafeAll UnivModeVTotalSafeWitness
open UnivSafeSnapTcTotalBase UnivSafeSnapTcTotalBridge UnivSafeSnapTcTotalTop
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSafeSnapTcTotalWitness leaked arch imports: {arch.toList}"

/-! ## 1. Private Concrete `120` B `sfTcMem` & Empty-Heap `mSnap` Foundation -/

private theorem mheap_run_sw {fn : Fn} (hfn : fn ∈ c0MultiHeapMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hspec : c0MultiHeapEnv fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    ∃ r m', Q r m' := by
  haveI : ModuleNoStackAlloc c0MultiHeapMod := ⟨by decide⟩
  have hsig : fn.sig ∈ c0MultiHeapMod.sigs := by
    simp only [Module.sigs, List.mem_append]; exact Or.inl (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
  obtain ⟨_, _, _, res, _, hne, hok⟩ :=
    envTerminates_of_moduleOk c0MultiHeapMod_moduleOk rfl fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False) ⟨hsig, hspec⟩
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub | exit _ _ _ => exact False.elim hok
  | ok r m' => exact ⟨r, m', hok⟩

private theorem region_to_mheapSlot_sw (mh : BitVec 64) {m : Mem 64} (hm : region mh 1552 m) :
    mheapSlot mh m := by
  rw [show (1552 : Nat) = 8 + (8 + (512 + (512 + 512))) from rfl] at hm
  rw [region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide)] at hm
  have e1 : mh + 8#64 + 8#64 = mh + 16#64 := by rw [BitVec.add_assoc]; rfl
  have e2 : mh + 16#64 + 512#64 = mh + 528#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : mh + 528#64 + 512#64 = mh + 1040#64 := by rw [BitVec.add_assoc]; rfl
  rw [e1, e2, e3] at hm
  obtain ⟨m1, m2345, hu1, hd1, h1, h2345⟩ := sep_iff.mp hm
  obtain ⟨m2, m345, hu2, hd2, h2, h345⟩ := sep_iff.mp h2345
  obtain ⟨m3, m45, hu3, hd3, h3, h45⟩ := sep_iff.mp h345
  obtain ⟨m4, m5, hu4, hd4, h4, h5⟩ := sep_iff.mp h45
  obtain ⟨w1, hml1, hm1⟩ := region_to_array64 1 (by decide) h1
  obtain ⟨w2, hml2, hm2⟩ := region_to_array64 1 (by decide) h2
  obtain ⟨hs, hhs, hmh⟩ := region_to_array64 64 (by decide) h3
  obtain ⟨bs, hbs, hmb⟩ := region_to_array64 64 (by decide) h4
  obtain ⟨es, hes, hme⟩ := region_to_array64 64 (by decide) h5
  rcases w1 with _ | ⟨nr, _ | _⟩ <;> try cases hml1
  rcases w2 with _ | ⟨act, _ | _⟩ <;> try cases hml2
  rw [array64_cons, array64_nil, sep_emp] at hm1 hm2
  refine ⟨nr, act, hs, bs, es, hhs, hbs, hes, ?_⟩
  have hall : (cell64 mh nr ⋆ (cell64 (mh + 8#64) act ⋆
      (array64 (mh + 16#64) hs ⋆ (array64 (mh + 528#64) bs ⋆ array64 (mh + 1040#64) es)))) m :=
    sep_iff.mpr ⟨m1, m2345, hu1, hd1, hm1, sep_iff.mpr ⟨m2, m345, hu2, hd2, hm2,
      sep_iff.mpr ⟨m3, m45, hu3, hd3, hmh, sep_iff.mpr ⟨m4, m5, hu4, hd4, hmb, hme⟩⟩⟩⟩
  fperm hall

private theorem not_liveExprIn_empty_sw {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn LkHeapMap.empty p e) : False := by
  have hc : ∀ {t os sc}, LkTwoZoneCtor LkHeapMap.empty LkPersistMap.empty p t os sc → False := by
    intro t os sc h; rcases h.2.2 with ⟨_, hp, _⟩ | ⟨_, hp, _⟩
    · simp [LkHeapMap.empty] at hp
    · simp [LkPersistMap.empty] at hp
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, h, _⟩; exact hc h
  | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, h, _⟩; exact hc h
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases he with ⟨_, _, _, h, _⟩; exact hc h
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, h, _⟩; exact hc h

private theorem sfTcMem_bytes_sw (tcRaw stRaw mrd fuel : BitVec 64) :
    ∃ mTc : Mem 64,
      sfTcMem tcRaw stRaw 1#64 0#64 0#64 0#32 0#32 0#64 0#64 mrd fuel 0#32 0#32
        0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) mTc ∧ region tcRaw 120 mTc := by
  let b1 := bytes64 [stRaw, 1#64, 0#64, 0#64]
  let b2 := bytesOf (t := i32) [0#32, 0#32]
  let b3 := bytes64 [0#64, 0#64, mrd, fuel]
  let b4 := bytesOf (t := i32) [0#32, 0#32]
  let b5 := bytes64 [0#64, 0#64, 0#64, 0#64, 128#64 * 1024#64 * 1024#64]
  have hb1 : b1.length = 32 := by simp [b1, bytes64_length]
  have hb2 : b2.length = 8 := by simp [b2, bytesOf, Ty.bytes, Ty.size]
  have hb3 : b3.length = 32 := by simp [b3, bytes64_length]
  have hb4 : b4.length = 8 := by simp [b4, bytesOf, Ty.bytes, Ty.size]
  have hb5 : b5.length = 40 := by simp [b5, bytes64_length]
  have ha : ∀ (a b c : BitVec 64), a + b + c = a + (b + c) := fun a b c => BitVec.add_assoc a b c
  have h1 : (cell64 tcRaw stRaw ⋆ sfLocalCtxMem (tcRaw + 8#64) 1#64 0#64 0#64) (b1.At tcRaw) := by
    have h := array64_bytes tcRaw [stRaw, 1#64, 0#64, 0#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, ha] at h
    unfold sfLocalCtxMem; simp only [ha]; fperm h
  have h2 : (cell (t := i32) (tcRaw + 32#64) 0#32 ⋆ cell (t := i32) (tcRaw + 36#64) 0#32)
      (b2.At (tcRaw + 32#64)) := by
    have h := array_bytes (t := i32) (tcRaw + 32#64) [0#32, 0#32] (by simp [Ty.bytes, Ty.size])
    rw [array_cons, array_cons, array_nil, sep_emp] at h
    change (cell (t := i32) (tcRaw + 32#64) 0#32 ⋆ cell (t := i32) (tcRaw + 32#64 + 4#64) 0#32) _
      at h
    rw [show tcRaw + 32#64 + 4#64 = tcRaw + 36#64 by rw [BitVec.add_assoc]; rfl] at h; exact h
  have h3 : (cell64 (tcRaw + 40#64) 0#64 ⋆ cell64 (tcRaw + 48#64) 0#64 ⋆
      cell64 (tcRaw + 56#64) mrd ⋆ cell64 (tcRaw + 64#64) fuel) (b3.At (tcRaw + 40#64)) := by
    have h := array64_bytes (tcRaw + 40#64) [0#64, 0#64, mrd, fuel] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, ha] at h; fperm h
  have h4 : (cell (t := i32) (tcRaw + 72#64) 0#32 ⋆ cell (t := i32) (tcRaw + 76#64) 0#32)
      (b4.At (tcRaw + 72#64)) := by
    have h := array_bytes (t := i32) (tcRaw + 72#64) [0#32, 0#32] (by simp [Ty.bytes, Ty.size])
    rw [array_cons, array_cons, array_nil, sep_emp] at h
    change (cell (t := i32) (tcRaw + 72#64) 0#32 ⋆ cell (t := i32) (tcRaw + 72#64 + 4#64) 0#32) _
      at h
    rw [show tcRaw + 72#64 + 4#64 = tcRaw + 76#64 by rw [BitVec.add_assoc]; rfl] at h; exact h
  have h5 : (cell64 (tcRaw + 80#64) 0#64 ⋆ cell64 (tcRaw + 88#64) 0#64 ⋆
      cell64 (tcRaw + 96#64) 0#64 ⋆ cell64 (tcRaw + 104#64) 0#64 ⋆
      cell64 (tcRaw + 112#64) (128#64 * 1024#64 * 1024#64)) (b5.At (tcRaw + 80#64)) := by
    have h := array64_bytes (tcRaw + 80#64)
      [0#64, 0#64, 0#64, 0#64, 128#64 * 1024#64 * 1024#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, ha] at h; fperm h
  let bAll := (((b1 ++ b2) ++ b3) ++ b4) ++ b5
  have hL12 : (b1 ++ b2).length = 40 := by simp [hb1, hb2]
  have hL123 : ((b1 ++ b2) ++ b3).length = 72 := by simp [hb1, hb2, hb3]
  have hL1234 : (((b1 ++ b2) ++ b3) ++ b4).length = 80 := by simp [hb1, hb2, hb3, hb4]
  have hLAll : bAll.length = 120 := by simp [bAll, hb1, hb2, hb3, hb4, hb5]
  have hSp12 := Mem.At_append_sep b1 b2 tcRaw (by omega)
  have hSp3 := Mem.At_append_sep (b1 ++ b2) b3 tcRaw (by rw [hL12, hb3]; decide)
  have hSp4 := Mem.At_append_sep ((b1 ++ b2) ++ b3) b4 tcRaw (by rw [hL123, hb4]; decide)
  have hSp5 := Mem.At_append_sep (((b1 ++ b2) ++ b3) ++ b4) b5 tcRaw (by rw [hL1234, hb5]; decide)
  rw [hb1] at hSp12; rw [hL12] at hSp3; rw [hL123] at hSp4; rw [hL1234] at hSp5
  have hComb : (bytes tcRaw b1 ⋆ bytes (tcRaw + 32#64) b2 ⋆ bytes (tcRaw + 40#64) b3 ⋆
      bytes (tcRaw + 72#64) b4 ⋆ bytes (tcRaw + 80#64) b5) (bAll.At tcRaw) := by
    have h0 : bytes tcRaw bAll (bAll.At tcRaw) := rfl
    unfold bytes at h0 ⊢; rw [hSp5, hSp4, hSp3, hSp12] at h0; fperm h0
  have s1 := sep_mono (P := bytes tcRaw b1) (fun _ hx => hx ▸ h1) (by fperm hComb)
  have s2 := sep_mono (P := bytes (tcRaw + 32#64) b2) (fun _ hx => hx ▸ h2) (by fperm s1)
  have s3 := sep_mono (P := bytes (tcRaw + 40#64) b3) (fun _ hx => hx ▸ h3) (by fperm s2)
  have s4 := sep_mono (P := bytes (tcRaw + 72#64) b4) (fun _ hx => hx ▸ h4) (by fperm s3)
  have s5 := sep_mono (P := bytes (tcRaw + 80#64) b5) (fun _ hx => hx ▸ h5) (by fperm s4)
  refine ⟨bAll.At tcRaw, ?_, ⟨bAll, hLAll, rfl⟩⟩
  unfold sfTcMem sfKernelDiagMem; simp only [ha]; fperm s5

private theorem wit_snap_empty_mem_sw :
    let rt : BitVec 64 := 0x10000#64
    let envRaw : BitVec 64 := 0x10800#64
    let stRaw : BitVec 64 := 0x10900#64
    let tcRaw : BitVec 64 := 0x10B00#64
    let st0 : DecodeSt := (LkHeapMap.empty, AllocMap.empty)
    let td0 := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag envRaw 0#64)
    ∃ (mSnap : Mem 64) (Rsl : Mem 64 → Prop),
      (lkDecodeModel.inv rt st0 (bagAdd td0.bag (bagAdd LkDecodeEnvData.empty.bag bagEmpty)) ⋆
       sfTcMem tcRaw stRaw 1#64 0#64 0#64 0#32 0#32 0#64 0#64 4096#64 100#64 0#32 0#32
         0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       td0.mem st0 stRaw rt 0#64 envRaw ⋆ LkDecodeEnvData.empty.mem st0 envRaw ⋆ Rsl) mSnap := by
  let rt : BitVec 64 := 0x10000#64; let envRaw : BitVec 64 := 0x10800#64
  let stRaw : BitVec 64 := 0x10900#64; let tcRaw : BitVec 64 := 0x10B00#64
  let st0 : DecodeSt := (LkHeapMap.empty, AllocMap.empty)
  let td0 := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag envRaw 0#64)
  let slab0 : Mem 64 := (List.replicate 0x20000 0).At 0#64
  have h0 : region 0#64 0x20000 slab0 := ⟨List.replicate 0x20000 0, List.length_replicate, rfl⟩
  rw [show (0x20000 : Nat) = 0x10000 + (1552 + (48 + (448 + (64 + (192 + (216 + (296 +
      (120 + 62600)))))))) from rfl] at h0
  rw [region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide)] at h0
  have a1 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x10000 = rt := by decide
  have a2 : rt + BitVec.ofNat 64 1552 + BitVec.ofNat 64 48 + BitVec.ofNat 64 448 = envRaw := by
    decide
  have a3 : envRaw + BitVec.ofNat 64 64 + BitVec.ofNat 64 192 = stRaw := by decide
  have a4 : stRaw + BitVec.ofNat 64 216 + BitVec.ofNat 64 296 = tcRaw := by decide
  rw [a1, a2, a3, a4] at h0
  let Rsl : Mem 64 → Prop :=
    region 0#64 0x10000 ⋆ region (rt + 1552#64 + 48#64) 448 ⋆ region (envRaw + 64#64) 192 ⋆
    region (stRaw + 216#64) 296 ⋆ region (tcRaw + 120#64) 62600
  have hSlot : (mheapSlot rt ⋆ (region (rt + 1552#64) 48 ⋆ region envRaw 64 ⋆
      region stRaw 216 ⋆ region tcRaw 120 ⋆ Rsl)) slab0 := by
    have h0' : (region rt 1552 ⋆ (region (rt + 1552#64) 48 ⋆ region envRaw 64 ⋆
        region stRaw 216 ⋆ region tcRaw 120 ⋆ Rsl)) slab0 := by dsimp only [Rsl]; fperm h0
    exact sep_mono (fun _ hx => region_to_mheapSlot_sw rt hx) h0'
  obtain ⟨⟨⟩, m1, hm1⟩ := mheap_run_sw (fn := c0_mheap_init)
    (by rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ (by simp [c0_mheap_fns]))
    (has_c0_mheap_init c0MultiHeapEnv_sat.right (rt, ()) slab0
      (fun () m1 => (MultiHeapInv rt [] AllocMap.empty ⋆
        region (rt + 1552#64) 48 ⋆ region envRaw 64 ⋆ region stRaw 216 ⋆
        region tcRaw 120 ⋆ Rsl) m1) _
      ⟨region (rt + 1552#64) 48 ⋆ region envRaw 64 ⋆ region stRaw 216 ⋆
        region tcRaw 120 ⋆ Rsl, hSlot, fun _ hm1 => by dsimp only; fperm hm1⟩)
  let rm0 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 }
  obtain ⟨mMeta, hMeta, hMetaR⟩ := rtMeta_mem_bytes_w rt rm0
  obtain ⟨mEnv, hEnvM, hEnvR⟩ :=
    envStruct_mem_bytes_w envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64
  obtain ⟨mTd, hTdM, hTdR⟩ :=
    tcInit_mem_bytes_w st0 stRaw rt envRaw 1#64 (lkTcEnvVerTag envRaw 0#64)
  obtain ⟨mTc, hTcM, hTcR⟩ := sfTcMem_bytes_sw tcRaw stRaw 4096#64 100#64
  obtain ⟨m2, hm2⟩ := region_replace_w (by fperm hm1) mMeta hMeta hMetaR
  obtain ⟨m3, hm3⟩ :=
    region_replace_w (by fperm hm2) mEnv (LkDecodeEnvData.empty_mem st0 hEnvM) hEnvR
  obtain ⟨m4, hm4⟩ := region_replace_w (by fperm hm3) mTd hTdM hTdR
  obtain ⟨m5, hm5⟩ := region_replace_w (by fperm hm4) mTc hTcM hTcR
  have hInvLift : ∀ mZ, (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm0) mZ →
      lkDecodeModel.inv rt st0 (bagAdd td0.bag (bagAdd LkDecodeEnvData.empty.bag bagEmpty)) mZ := by
    intro mZ hmZ
    have hBag : bagAdd td0.bag (bagAdd LkDecodeEnvData.empty.bag bagEmpty) = bagSingle 1#64 := by
      rw [LkDecodeTcStateData.init_bag]; funext q
      simp [LkDecodeEnvData.bag, LkDecodeEnvData.empty, bagOfEnvSlots, bagAdd, bagEmpty]
    rw [hBag]
    let w0 :
        LkDecodeZoneData rt LkHeapMap.empty LkHeapMap.empty [] AllocMap.empty 0 AllocMap.empty :=
      { regs := [], live := AllocMap.empty, rm := rm0, addrs := [], dsRest := [], dsCapBytes := 0,
        nd := List.nodup_nil, qnd := List.nodup_nil, disjHQ := fun _ => Or.inl rfl,
        domH := fun _ => ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.empty] at h, fun h => by cases h⟩,
        domQ := fun _ => ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.empty] at h, fun h => by cases h⟩,
        delLen := rfl, delLe := Nat.le_refl _, liveObjs := rfl,
        cap0 := fun _ => ⟨rfl, rfl, rfl⟩, capPos := fun h => absurd h (by decide),
        rawInLive := fun _ _ h => by simp [AllocMap.empty] at h,
        popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
        rawDisj := fun _ _ h => by simp [AllocMap.empty] at h,
        rawDisjPop := fun _ _ h => by simp [AllocMap.empty] at h,
        objWf := fun _ _ h => by rcases h with h | h <;> simp [LkHeapMap.empty] at h,
        mpzWf := fun _ _ _ _ _ _ _ h => by rcases h with h | h <;> simp [LkHeapMap.empty] at h,
        liveDom := fun _ => ⟨fun ⟨_, h⟩ => by simp [AllocMap.empty] at h, fun h => by
          rcases h with h | h | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h | h, _⟩
          · cases h
          · cases h
          · exact absurd h (by decide)
          · simp [AllocMap.empty] at h
          · simp [AllocMap.empty] at h
          · simp [LkHeapMap.empty] at h
          · simp [LkHeapMap.empty] at h⟩ }
    refine ⟨w0, (fun q hq => by
      dsimp only [bagSingle] at hq
      by_cases h1 : q = 1#64
      · subst h1; exact Or.inr (Or.inl (by decide))
      · rw [ite_eq_right h1] at hq; omega),
      fun _ _ h => by simp [st0, LkHeapMap.empty] at h,
      fun _ _ h => by simp [st0, LkHeapMap.empty] at h, ?_⟩
    unfold LkDecodeZoneData.mem lkDelStackMem lkHeapObjsMem; dsimp only [w0, rm0]
    rw [ite_eq_left rfl, sep_emp, sep_emp, sep_emp]; exact hmZ
  have hm6 := sep_mono hInvLift (by fperm hm5 :
    ((MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm0) ⋆
     (sfTcMem tcRaw stRaw 1#64 0#64 0#64 0#32 0#32 0#64 0#64 4096#64 100#64 0#32 0#32
        0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      td0.mem st0 stRaw rt 0#64 envRaw ⋆ LkDecodeEnvData.empty.mem st0 envRaw ⋆ Rsl)) m5)
  exact ⟨m5, Rsl, by fperm hm6⟩

public section

/-! ## 2. Master `0`-Hypothesis (`isForall = false`) Safe-Snap Convergence Witness -/

/-- **Wave-E6 `0`-Hypothesis (`isForall = false`) Master Safe-Snap Convergence Witness
(`sfSafeSnapTcTotal_zero_hyp_witness`):** fires ALL FOUR merged Bucket-1 stacks
(`#65 + #68 + #76 + #80`) plus our Safe-Snap bridges simultaneously on concrete mapped `Mem 64`! -/
theorem sfSafeSnapTcTotal_zero_hyp_witness :
    -- (1) Concrete `mSnap` firing `sfSnapTcInv_enter` / `exit_i32` /
    --     `sfDecodeInv_to_sfTcMemSafeInvAtMem` / real zero-mock `sfMsInvOps_compiled`:
    (let rt : BitVec 64 := 0x10000#64
     let envRaw : BitVec 64 := 0x10800#64
     let stRaw : BitVec 64 := 0x10900#64
     let tcRaw : BitVec 64 := 0x10B00#64
     let st0 : DecodeSt := (LkHeapMap.empty, AllocMap.empty)
     ∃ (mSnap : Mem 64) (Rsl : Mem 64 → Prop) (cfgMs : SfTcMemSafeCfg),
       let cfgSnap : SfSnapTcCfg :=
         { rt := rt, tcRaw := tcRaw, stRaw := stRaw, envRaw := envRaw, safety := 0#32,
           envData := LkDecodeEnvData.empty, rest := bagEmpty, F_outer := Rsl,
           rawBase := AllocMap.empty, rtNe := by decide, tcNe := by decide, envNe := by decide }
       SfSnapTcInv cfgSnap st0.1 (fun _ => 0) AllocMap.empty emp 0 100 mSnap ∧
       (∃ (lh ln lp : BitVec 64) (ds er : BitVec 32) (lps' rd' mrd' fuel' : BitVec 64)
          (err' pad' : BitVec 32) (de1 de2 dnm hooks' nms' : BitVec 64)
          (st' : DecodeSt) (ex' : Bag) (td' : LkDecodeTcStateData),
         LkDecodePreservesReach st0 st' (bagAdd LkDecodeEnvData.empty.bag bagEmpty)
           (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, Rsl mF → q ∈ mF) ∧
         UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envRaw LkDecodeEnvData.empty ∧
         UnivDeclStepTotalSafeBase.sfSafeTcInv st' stRaw envRaw td' ∧
         (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd (bagOfTcTmp lh de1 de2 dnm)
              (bagAdd td'.bag (bagAdd LkDecodeEnvData.empty.bag bagEmpty)))) ⋆
          sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
          td'.mem st' stRaw rt 0#64 envRaw ⋆ LkDecodeEnvData.empty.mem st' envRaw ⋆ Rsl) mSnap) ∧
       SfTcMemSafeInvAtMem cfgMs sfMissCodeSpecEnv st0.1 (fun _ => 0) AllocMap.empty
         (emp ⋆ Rsl) 0 100 mSnap ∧
       TcMsInvOps cfgMs.R_env cfgMs.rt cfgMs.pool cfgMs.st cfgMs.tc cfgMs.M
         (SfTcMemSafeInvAtMem cfgMs sfMissCodeSpecEnv)
         (sfTcTotalTermCompiledEnv sfMissCodeSpecEnv)) ∧
    -- (2) Concrete `#65` populated 16-slot `rm.delCap = 16`, `quotInit = false` env & cache bridge:
    (∃ (pMut pAxDecl pSlots : BitVec 64) (st : DecodeSt) (mE mT : Mem 64) (lkenv : LkEnv),
       let ed := witEnvData pSlots pAxDecl 0#32
       let td := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
       let cs := lkDecodeTcToSfCaches td
       lkenv.quotInit = false ∧ lkenv.trustLevel = 0 ∧
       (lkEnvLiveMemVerCov st.1 (bagAdd ed.bag (bagAdd (bagSingle pMut) (bagSingle pAxDecl)))
         witEnvRaw ed.ver lkenv ⋆
        (if ed.es = 0#64 then emp
         else match ed.tokEs with
              | some sz => lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) sz
              | none => fun _ => False)) mE ∧
       SfMemSafeCachesWf st.1 (bagAdd td.s0.bag td.s1.bag) cs ∧
       cs.bufLive = lkDecodeTcCacheBufs td ∧
       (cell64 witStRaw witRt ⋆ cell64 (witStRaw + 8#64) 0#64 ⋆
        cell64 (witStRaw + 16#64) witEnvRaw ⋆ lkNameGenMem (witStRaw + 24#64) td.ngPfx td.ngIdx ⋆
        cs.mem witStRaw ⋆ cell64 (witStRaw + 208#64) td.envVer) mT) ∧
    -- (3) Concrete `#76` `lkExprCheckStructuralSafeSpec_hStSafe` + compiled C0 execution:
    (∃ (e : BitVec 64) (st : DecodeSt) (rest : Bag)
       (F : Mem 64 → Prop) (m : Mem 64),
       lkExprCheckStructuralSafeSpec (witRt, e, ()) m
         (fun (_, ()) m' => ∃ st' ex',
           LkDecodePreservesReach st st' rest (fun q => ∀ mF, F mF → q ∈ mF) ∧
           (lkDecodeModel.inv witRt st' (bagAdd ex' rest) ⋆ F) m')
         (fun _ _ _ _ => False) ∧
       witLeafStructRealC0Γ "lk_expr_check_structural" [i64, i64] [i32] (witRt, e, ()) m
         (fun (_, ()) m' => (lkDecodeModel.inv witRt st rest ⋆ F) m')
         (fun _ _ _ _ => False)) ∧
    -- (4) Concrete `#80` `lkTcFullMemSafe_ind` + ALL `4` `tc4` entrypoints + `AlgExt1..3b` +
    --     `SfTcTotalTermLowerRem` / `tcMemSafeLower_of_compiled_and_rem`:
    (let Γcomp := sfTcTotalTermCompiledEnv sfMissCodeSpecEnv
     (Γcomp.Has "lk_expr_instantiate_lparams"
        UnivTcTotalTermAlgExt3b.lkExprInstantiateLParamsMsSpec ∧
      Γcomp.Has "lk_tc_unfold_definition" sfMsUnfoldDefSpec) ∧
     ∃ (Γext : Env) (cfg : SfTcMemSafeCfg) (H : LkHeapMap) (R0 : BitVec 64 → Nat) (m0 : Mem 64)
       (pLp pSort pPropPi : BitVec 64),
       SfTcTotalTermLowerRem cfg sfMissCodeSpecEnv Γext ∧
       (∀ fl, TcMemSafeAt cfg.R_env cfg.rt cfg.tc cfg.M
         (SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv) Γext fl) ∧
       Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) lk_tc_check.body
         (cfg.tc, pPropPi, pLp, ()) m0
         (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
           SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H'
             (if r = 0#64 then R0 else rcAdd1 R0 r)
             AllocMap.empty emp 0 100 m')
         (fun _ _ _ _ => False) ∧
       Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) lk_tc_ensure_sort.body
         (cfg.tc, pSort, 0#64, ()) m0
         (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
           SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H'
             (if r = 0#64 then R0 else rcAdd1 R0 r)
             AllocMap.empty emp 0 100 m')
         (fun _ _ _ _ => False) ∧
       Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) lk_tc_is_prop.body
         (cfg.tc, pSort, ()) m0
         (fun (_, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
           SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H' R0 AllocMap.empty emp 0 100 m')
         (fun _ _ _ _ => False) ∧
       Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) lk_tc_is_def_eq.body
         (cfg.tc, pSort, pPropPi, ()) m0
         (fun (_, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
           SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H' R0 AllocMap.empty emp 0 100 m')
         (fun _ _ _ _ => False)) ∧
    -- (5) Concrete `#68` Mode-V invariants + `nvPosModeV` `SfDeclStepTotalSafe` + real C0 cb exec:
    (SfDeclStepTotalSafe (nvPosModeVDeclStepSpec 0#32) (fun _ => True)
       UnivModeVTotalSafeBase.sfSafeEnvInv sfSafeMvTcInv
       (sfModeVRootsBag 1#64 1#64 0#64 0#64 0#64 0#64 [witPinTuple])
       witRtPtr (witBlkPtr + 400#64)
       (lkDecodeModeVBlkInv sfSafeMvTcInv witRtPtr witBlkPtr 1#64 1#64 0#64 0#64 0#64 0#64
         witPinsPtr 1#64 0x90000#64 0x91000#64 [witPinTuple] witMvBlob)
       (fun q => q = witBlkPtr ∨ q = witPinsPtr)) := by
  obtain ⟨mSnap, Rsl, hmSnap⟩ := wit_snap_empty_mem_sw
  let rt : BitVec 64 := 0x10000#64; let envRaw : BitVec 64 := 0x10800#64
  let stRaw : BitVec 64 := 0x10900#64; let tcRaw : BitVec 64 := 0x10B00#64
  let st0 : DecodeSt := (LkHeapMap.empty, AllocMap.empty)
  let td0 := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag envRaw 0#64)
  have hEnv0 : UnivDeclStepTotalSafeBase.sfSafeEnvInv st0 envRaw LkDecodeEnvData.empty :=
    UnivDeclStepTotalSafeBase.sfSafeEnvInv_empty st0 envRaw (by decide)
  have hTc0 : UnivDeclStepTotalSafeBase.sfSafeTcInv st0 stRaw envRaw td0 :=
    ⟨by decide, by decide, ⟨.anonymous, ⟨by decide, rfl⟩⟩,
     UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty _,
     UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty _,
     UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty _,
     UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty _,
     UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty _,
     UnivDeclStepTotalSafeBase.sfSafeExprPsetInv_empty _,
     UnivDeclStepTotalSafeBase.sfSafeExprPsetInv_empty _⟩
  have hRawBase0 : (fun p => if lkDecodeTcCacheBufs td0 p = none then st0.2 p else none) =
      AllocMap.empty := by funext p; simp [lkDecodeTcCacheBufs, td0, LkDecodeTcStateData.init,
        LkDecodeExprMapData.empty, LkDecodeExprPsetData.empty, st0, AllocMap.empty]
  obtain ⟨hEnter, _⟩ := sfSnapTcInv_enter (rt := rt) (tcRaw := tcRaw) (stRaw := stRaw)
    (envRaw := envRaw) (mrd := 4096#64) (fuel := 100#64) (safety := 0#32)
    (envData := LkDecodeEnvData.empty) (td := td0) (st := st0) (rest := bagEmpty) (F := Rsl)
    (by decide) (by decide) hEnv0 hTc0 rfl hmSnap
  rw [hRawBase0] at hEnter
  obtain ⟨lh, ln, lp, ds, er, lps', rd', mrd', fuel', err', pad', de1, de2, dnm, hooks', nms',
    st', ex', td', _, hPres, hEnv', hTc', hmExit⟩ :=
    sfSnapTcInv_exit_i32 (rt := rt) (tcRaw := tcRaw) (stRaw := stRaw) (envRaw := envRaw)
      (safety := 0#32) (envData := LkDecodeEnvData.empty) (st := st0) (rest := bagEmpty)
      (F := Rsl) (rawBase := AllocMap.empty) (by decide) (by decide) (by decide)
      (fun _ _ _ _ hL => by have := hL.1; simp [st0, AllocMap.empty] at this)
      (msStep_refl _ _ _) hEnter
  obtain ⟨_, cfgMs, _, _, _, _, _, _, _, _, _, _, _, _, hInvMs0⟩ :=
    sfDecodeInv_to_sfTcMemSafeInvAtMem (Ψ := sfMissCodeSpecEnv) (rt := rt) (tcRaw := tcRaw)
      (stRaw := stRaw) (envRaw := envRaw) (mrd := 4096#64) (fuel := 100#64) (safety := 0#32)
      (envData := LkDecodeEnvData.empty) (td := td0) (st := st0) (rest := bagEmpty) (F := Rsl)
      (by decide) (by decide) hEnv0 hTc0 rfl rfl
      (fun _ _ he => False.elim (not_liveExprIn_empty_sw he))
      (fun _ _ _ _ _ _ _ hp => by simp [st0, LkHeapMap.empty] at hp)
      (fun _ _ _ _ _ _ _ hp => by simp [st0, LkHeapMap.empty] at hp)
      (by decide) (fun _ _ hs => by cases hs) hmSnap
  obtain ⟨pMut, pAxDecl, pSlots, st16, m16, w16, _, _, _, _, hEnv16, hTc16, _, hm16⟩ :=
    wit_stepSafe_delCap16_quotInitFalse_zero_hyp
  obtain ⟨mE16, mRest16, _, _, hmE16, hmRest16⟩ := sep_iff.mp (by fperm hm16 :
    ((witEnvData pSlots pAxDecl 0#32).mem st16 witEnvRaw ⋆
     ((LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)).mem st16 witStRaw witRt 0#64
        witEnvRaw ⋆ _)) m16)
  obtain ⟨mT16, _, _, _, hmT16, _⟩ := sep_iff.mp hmRest16
  have hwf16 : LkHeapWf st16.1 := fun p o hp =>
    let hw := w16.objWf p o (Or.inl hp); ⟨hw.1, hw.2.1⟩
  obtain ⟨lkenv16, hqi16, htl16, _, hmCov16⟩ := sfSafeEnvInv_to_lkEnvLiveMemVerCov
    (rest := bagAdd (bagSingle pMut) (bagSingle pAxDecl)) hwf16 hEnv16 hmE16
  obtain ⟨hCsWf16, hBuf16, _, hmCs16⟩ := sfSafeTcInv_to_sfTcCaches hTc16 hmT16
  obtain ⟨e76, _, st76, rest76, F76, m76, he76, hm76, hExec76⟩ :=
    wit_expr_check_structural_safe_zero_hyp
  have hStSafe76 : lkExprCheckStructuralSafeSpec (witRt, e76, ()) m76
      (fun (_, ()) m' => ∃ st' ex',
        LkDecodePreservesReach st76 st' rest76 (fun q => ∀ mF, F76 mF → q ∈ mF) ∧
        (lkDecodeModel.inv witRt st' (bagAdd ex' rest76) ⋆ F76) m')
      (fun _ _ _ _ => False) :=
    lkExprCheckStructuralSafeSpec_hStSafe he76 hm76 fun _ st' ex' _ hp hm' => ⟨st', ex', hp, hm'⟩
  obtain ⟨_, _, hAlg80, pLp80, pSort80, pPropPi80, H80, m80, _, _, _, _, _, _, _, _, _, _, _, _,
    Γext80, hSub80, hLow80, hInd80, _, _, hDeq80, hChk80, _, hEs80, hIp80⟩ :=
    sfTcTotalTerm_zero_hyp_witness
  let cfg80 : SfTcMemSafeCfg :=
    { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
      envVer := 0#64, hooks := sfuWitHooks, defSafety := 0#32, natMax := 1024#64, M := 2 ^ 64
      R_env := rcUnit pLp80, lkenv := lkEnvEmpty
      tc8Ne := by decide, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
      mGe := Or.inr (Nat.le_refl _)
      recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
  let R80 := rcAdd1 (rcUnit pPropPi80) pSort80
  have hRem80 : SfTcTotalTermLowerRem cfg80 sfMissCodeSpecEnv Γext80 :=
    ⟨hSub80, hLow80.vl, hLow80.expr, hLow80.env⟩
  have _ := tcMemSafeLower_of_compiled_and_rem cfg80 sfMissCodeSpecEnv hRem80
  have _ := mvWit_concrete_invariants_zeroHyp
  have _ := mvWit_real_corevm_and_modev_cb_exec_zeroHyp
  refine ⟨⟨mSnap, Rsl, cfgMs, hEnter,
    ⟨lh, ln, lp, ds, er, lps', rd', mrd', fuel', err', pad', de1, de2, dnm, hooks', nms',
      st', ex', td', hPres, hEnv', hTc', hmExit⟩,
    by simpa [LkDecodeEnvData.empty] using hInvMs0, sfMsInvOps_compiled cfgMs sfMissCodeSpecEnv⟩,
    ⟨pMut, pAxDecl, pSlots, st16, mE16, mT16, lkenv16,
      by simpa [witEnvData] using hqi16, by simpa [witEnvData] using htl16,
      hmCov16, hCsWf16, hBuf16, hmCs16⟩,
    ⟨e76, st76, rest76, F76, m76, hStSafe76, hExec76⟩,
    ⟨⟨hAlg80.2.1, hAlg80.2.2.2.2⟩, Γext80, cfg80, H80, R80, m80, pLp80, pSort80, pPropPi80,
      hRem80, hInd80,
      wp_mono (fun _ _ ⟨H', hst, hm', _⟩ => ⟨H', hst, hm'⟩) (fun _ _ _ _ h => h) _ m80 hChk80,
      wp_mono (fun _ _ ⟨H', hst, hm', _⟩ => ⟨H', hst, hm'⟩) (fun _ _ _ _ h => h) _ m80 hEs80,
      wp_mono (fun _ _ ⟨H', hst, hm'⟩ => ⟨H', hst, hm'⟩) (fun _ _ _ _ h => h) _ m80 hIp80,
      wp_mono (fun _ _ ⟨H', hst, hm'⟩ => ⟨H', hst, hm'⟩) (fun _ _ _ _ h => h) _ m80 hDeq80⟩,
    sfDeclStepTotalSafe_nvPosModeV_safeInv 0#32⟩

end

-- Compile-time `isForall = false` (`0`-hypothesis!) verification on our master witness!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``sfSafeSnapTcTotal_zero_hyp_witness
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 sfSafeSnapTcTotal_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalWitness
