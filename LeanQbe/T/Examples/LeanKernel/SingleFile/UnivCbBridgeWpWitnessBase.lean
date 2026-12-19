/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness2
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Witness Infrastructure: Real `9`-Region Heap & Non-Vacuous `CodeSpec`
(`UnivCbBridgeWpWitnessBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on all public declarations, `0` `sorry`) concrete finite-`Mem 64`
foundation shared by the `0`-hypothesis witnesses in `UnivCbBridgeWpWitness`:

1. **Real `9`-Region `c0MultiHeapMod` State (`witCb_9reg_state`, `0` hypotheses!)**:
   - Executes REAL `c0MultiHeapMod` (`c0_mheap_init`, `9 × c0_mheap_add_region`,
     `8 × c0_mheap_malloc` via `envTerminates_of_moduleOk c0MultiHeapMod_moduleOk`, ZERO mocks!),
     allocating `pStr`, `pNm`, `pLp`, `pSort = Sort 0`, `pPropPi = Prop → Prop`, and `3`
     pre-allocated `4`-slot caches (`pMapBuf`, `pIoBuf`, `pPsetBuf`) plus a `9`th free region at
     `0xA0000#64` (`¬ MultiMayOom regs 120`) so dynamic `c0_mheap_malloc(sfuWitRt, 120)` succeeds!
2. **Zero-Mock Non-Vacuous `(witCbGuardedEnv, witCbRealPsi)`**:
   - `witCbBotAlgEnv := False` (`0` mocks!), `witCbRealPsi_mono`, `witCbRealPsi_all`,
     `witCbRealPsi_conforms`, and `witCbGuardedEnv_sub_compiled` covering all `5` mapped real
     compiled callbacks in `sfCbWitRo` alongside Mode-V `4`-arg miss calls!
3. **Heap Determinism, `ExtraLivePinSafe`, RC-Match, & `SfAssemblyInvH` Constructors**:
   - `witCb_extraLive_pinSafe_3buf`, `witCb_assembly_inv_of_state`, `witCb_liveExpr_sort0_det`,
     `witCb_liveExpr_sort1_det`, `witCb_he_rc_match`, and `witCb_he_liveExpr_in_H` supporting
     the `0`-hypothesis concrete witnesses in `UnivCbBridgeWpWitness`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessBase

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec (lkZoneCore_unpack)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
  (multiHeapInv_det_split sep_tighten_r)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (LkRcInv rcAdd1 rcSupp rcFull)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp (lkEnvEmpty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf (liveCInfoIn_tag_d)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivCbBridgeWpWitnessBase leaked arch imports: {arch.toList}"

/-! ## 0. Concrete Witness Addresses, `RoState`, & Byte-Layout Helpers -/

public section

/-- Concrete `40`-byte `LkSfCtx` address right after the `496`-byte witness header block. -/
@[expose] def sfCbWitCtx : BitVec 64 := sfuWitRt + 2048#64

/-- Concrete `56`-byte `LkAddDeclTcOps` address right after `sfCbWitCtx`. -/
@[expose] def sfCbWitOps : BitVec 64 := sfuWitRt + 2088#64

/-- Concrete `4`-byte caller `out_err` cell right after `sfCbWitOps`
(disjoint from ops/ctx/env!). -/
@[expose] def sfCbWitErr : BitVec 64 := sfuWitRt + 2144#64

/-- Concrete `LkTcCallbackAddrs` with distinct code pointers for all `5` declaration callbacks. -/
@[expose] def sfCbWitAddrs : LkTcCallbackAddrs :=
  { checkFn := 0x91000#64
    ensureSortFn := 0x91010#64
    isPropFn := 0x91020#64
    isDefEqFn := 0x91030#64
    addIndFn := 0x91040#64
    tcCtx := sfCbWitCtx
    indWhnfFn := 0#64
    indInferFn := 0#64
    indCheckFn := 0#64
    indEnsSortFn := 0#64
    indEnsTypeFn := 0#64
    indIsDefEqFn := 0x91050#64
    indTcCtx := sfCbWitCtx }

/-- Concrete `RoState` mapping the `5` real compiled callback wrapper symbols in `lkSfFullMod`
to their distinct code addresses (`0x91000..0x91050`)! -/
@[expose] def sfCbWitRo : RoState :=
  { mem := ∅
    addr := fun _ => none
    codeAddr := fun s =>
      if s = "lk_sf_ad_check" then some sfCbWitAddrs.checkFn
      else if s = "lk_sf_ad_ensure_sort" then some sfCbWitAddrs.ensureSortFn
      else if s = "lk_sf_ad_is_prop" then some sfCbWitAddrs.isPropFn
      else if s = "lk_sf_ad_is_def_eq" then some sfCbWitAddrs.isDefEqFn
      else if s = "lk_sf_ind_is_def_eq" then some 0x91050#64
      else none }

end

private theorem at_append_sep_cb {P Q : Mem 64 → Prop} {bs1 bs2 : List UInt8}
    {p q : BitVec 64} {n1 n2 : Nat}
    (h1len : bs1.length = n1) (h2len : bs2.length = n2)
    (hle : n1 + n2 ≤ 2 ^ 64) (hq : p + BitVec.ofNat 64 n1 = q)
    (h1 : P (bs1.At p)) (h2 : Q (bs2.At q)) :
    (P ⋆ Q) ((bs1 ++ bs2).At p) := by
  have hlen : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  rw [← hq, ← h1len] at h2; rw [List.At_append bs1 bs2 p hlen]
  exact sep_iff.mpr ⟨bs1.At p, bs2.At (p + BitVec.ofNat 64 bs1.length), rfl,
    List.disjoint_At_append bs1 bs2 p hlen, h1, h2⟩

private theorem array64_2_cb (p a b : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b) ((bytes64 [a, b]).At p) := by
  have h := array64_bytes p [a, b] (by simp)
  rw [array64_cons, array64_cons, array64_nil, sep_emp] at h; exact h

private theorem array64_3_cb (p a b c : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) ((bytes64 [a, b, c]).At p) := by
  have h := array64_bytes p [a, b, c] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ cell64 (p + 8#64 + 8#64) c)) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_4_cb (p a b c d : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆ cell64 (p + 24#64) d)
      ((bytes64 [a, b, c, d]).At p) := by
  have h := array64_bytes p [a, b, c, d] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆
    (cell64 (p + 8#64 + 8#64) c ⋆ cell64 (p + 8#64 + 8#64 + 8#64) d))) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_6_cb (p a b c d e f : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆
     cell64 (p + 24#64) d ⋆ cell64 (p + 32#64) e ⋆ cell64 (p + 40#64) f)
      ((bytes64 [a, b, c, d, e, f]).At p) := by
  have h := array64_bytes p [a, b, c, d, e, f] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_cons,
    array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ (cell64 (p + 8#64 + 8#64) c ⋆
    (cell64 (p + 8#64 + 8#64 + 8#64) d ⋆ (cell64 (p + 8#64 + 8#64 + 8#64 + 8#64) e ⋆
     cell64 (p + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) f))))) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
    show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem i32_pair_cb (p : BitVec 64) (a b : BitVec 32) :
    (cell (t := i32) p a ⋆ cell (t := i32) (p + 4#64) b) ((bytesOf (t := i32) [a, b]).At p) := by
  have h := array_bytes (t := i32) p [a, b] (by simp [Ty.bytes, Ty.size])
  rw [array_cons, array_cons, array_nil, sep_emp] at h; exact h

private theorem region_replace_cb {a : BitVec 64} {n : Nat} {F P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ F) m) (mNew : Mem 64) (hP : P mNew) (hReg : region a n mNew) :
    ∃ m', (P ⋆ F) m' := by
  obtain ⟨m1, m2, _, hd, ⟨bs1, hl1, rfl⟩, hF⟩ := sep_iff.mp hm
  obtain ⟨bs2, hl2, rfl⟩ := hReg
  have hd' : (bs2.At a).inter m2 = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro k; rw [getElem?_empty]
    cases hk : ((bs2.At a).inter m2)[k]? with
    | none => rfl
    | some _ =>
      have hmem : k ∈ (bs2.At a).inter m2 :=
        Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
      rw [inter_eq, mem_inter_iff] at hmem
      have h1 : k ∈ bs1.At a := by
        obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs2 a k).mp hmem.1
        exact (mem_At_iff bs1 a _).mpr ⟨i, by omega, rfl⟩
      have hbad : k ∈ (bs1.At a).inter m2 := by rw [inter_eq, mem_inter_iff]; exact ⟨h1, hmem.2⟩
      rw [hd] at hbad; exact absurd hbad (by simp)
  exact ⟨(bs2.At a).union m2, sep_iff.mpr ⟨bs2.At a, m2, rfl, hd', hP, hF⟩⟩

private theorem region_to_mheapSlot_cb (mh : BitVec 64) {m : Mem 64} (hm : region mh 1552 m) :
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
    sep_iff.mpr ⟨m1, m2345, hu1, hd1, hm1,
      sep_iff.mpr ⟨m2, m345, hu2, hd2, hm2,
        sep_iff.mpr ⟨m3, m45, hu3, hd3, hmh,
          sep_iff.mpr ⟨m4, m5, hu4, hd4, hmb, hme⟩⟩⟩⟩
  fperm hall

private theorem mheap_run_cb {fn : Fn} (hfn : fn ∈ c0MultiHeapMod.fns)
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

private theorem mem_c0Mheap_cb {f : Fn} (hf : f ∈ c0_mheap_fns) : f ∈ c0MultiHeapMod.fns := by
  rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ hf

private theorem wit_add_region_cb (regs : List RegionEntry) {live : AllocMap}
    {F : Mem 64 → Prop} {base : BitVec 64} {m : Mem 64}
    (hlen : regs.length < mheapMaxRegions)
    (hbaseFit : base.toNat + 33500 < 2 ^ 64) (hpad0 : initPad base = 0)
    (hdisjR : ∀ r ∈ regs,
      base.toNat + 33500 ≤ r.base.toNat ∨ r.base.toNat + r.cap ≤ base.toNat)
    (hm : (MultiHeapInv sfuWitRt regs live ⋆ region base 33500 ⋆ F) m) :
    let rNew : RegionEntry :=
      { h := base + BitVec.ofNat 64 (initPad base), base := base, cap := 33500
        live := AllocMap.empty }
    ∃ m1 : Mem 64, (MultiHeapInv sfuWitRt (regs ++ [rNew]) live ⋆ F) m1 := by
  have hSat := c0MultiHeapEnv_sat.right
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  let rNew : RegionEntry :=
    { h := base + BitVec.ofNat 64 (initPad base), base := base, cap := 33500
      live := AllocMap.empty }
  obtain ⟨⟨_, ⟨⟩⟩, m1, hm1⟩ := mheap_run_cb (fn := c0_mheap_add_region)
    (mem_c0Mheap_cb (by simp [c0_mheap_fns]))
    (has_c0_mheap_add_region hSat (sfuWitRt, base, 33500#64, ()) m
      (fun (_, ()) m1 => (MultiHeapInv sfuWitRt (regs ++ [rNew]) live ⋆ F) m1) _
      ⟨regs, live, F, by rw [hcap33500]; fperm hm, fun _ m1 hres => by
        rcases hres with ⟨_, hbad, _⟩ | ⟨_, _, _, _, _, _, hm1⟩
        · exfalso; rcases hbad with h1 | h2 | h3 | h4 | ⟨r, hr, hnd⟩
          · omega
          · exact absurd h2 (by decide)
          · rw [hcap33500] at h3; omega
          · rw [hcap33500, hpad0] at h4; unfold heapBytes pageStride at h4; omega
          · rw [hcap33500] at hnd; exact hnd (hdisjR r hr)
        · rw [hcap33500] at hm1; exact hm1⟩)
  exact ⟨m1, hm1⟩

private theorem wit_add_and_alloc_cb (regs : List RegionEntry) {live : AllocMap}
    {F : Mem 64 → Prop} {base sz : BitVec 64} {m : Mem 64}
    (hlen : regs.length < mheapMaxRegions)
    (hbaseFit : base.toNat + 33500 < 2 ^ 64) (hpad0 : initPad base = 0)
    (hBnd : ∀ r ∈ regs, r.base.toNat + r.cap ≤ base.toNat)
    (hszPos : 0 < sz.toNat) (hszLe : sz.toNat ≤ 128)
    (hm : (MultiHeapInv sfuWitRt regs live ⋆ region base 33500 ⋆ F) m) :
    ∃ (p : BitVec 64) (regs' : List RegionEntry) (m' : Mem 64),
      p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧ live p = none ∧
      (∀ r ∈ regs', r.base.toNat + r.cap ≤ base.toNat + 33500) ∧
      regs'.length = regs.length + 1 ∧
      (MultiHeapInv sfuWitRt regs' (live.insert p (allocCap sz.toNat)) ⋆
       region p (allocCap sz.toNat) ⋆ F) m' := by
  have hSat := c0MultiHeapEnv_sat.right
  let rNew : RegionEntry :=
    { h := base + BitVec.ofNat 64 (initPad base), base := base, cap := 33500
      live := AllocMap.empty }
  obtain ⟨m1, hm1⟩ := wit_add_region_cb regs hlen hbaseFit hpad0
    (fun r hr => Or.inr (hBnd r hr)) hm
  obtain ⟨⟨p, ⟨⟩⟩, m2, hp0, hpal, hnone, regs', hgeom, hm2⟩ :=
    mheap_run_cb (fn := c0_mheap_malloc) (mem_c0Mheap_cb (by simp [c0_mheap_fns]))
      (has_c0_mheap_malloc hSat (sfuWitRt, sz, ()) m1
        (fun (p, ()) m2 => p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ live p = none ∧
          ∃ regs', SameRegionsGeom (regs ++ [rNew]) regs' ∧
            (MultiHeapInv sfuWitRt regs' (live.insert p (allocCap sz.toNat)) ⋆
             region p (allocCap sz.toNat) ⋆ F) m2) _
        ⟨regs ++ [rNew], live, F, hm1, fun p m2 hres => by
          rcases hres with ⟨_, hoom, _⟩ |
              ⟨regs', cap', hgeom, hp0, hpal, _, hcapAc, _, _, _, hnone, hm2⟩
          · exfalso
            have hrM : rNew ∈ regs ++ [rNew] := List.mem_append_right _ List.mem_cons_self
            exact not_mayOom_small_empty (by omega) (hoom rNew hrM)
          · subst hcapAc; exact ⟨hp0, hpal, hnone, regs', hgeom, hm2⟩⟩)
  have hpNs : isTaggedScalar p = false := by
    unfold isTaggedScalar; simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
    change p.toNat % 2 = 0; omega
  have hlen' : regs'.length = regs.length + 1 := by have := hgeom.1; simp at this; omega
  have hBnd' : ∀ r ∈ regs', r.base.toNat + r.cap ≤ base.toNat + 33500 := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi0 : i < (regs ++ [rNew]).length := by rw [← hgeom.1]; exact hi
    have hgi := hgeom.2 i hi0 hi; have hmem0 := List.getElem_mem hi0
    rw [hgi.2.1, hgi.2.2]
    rcases List.mem_append.mp hmem0 with hL | hR
    · exact Nat.le_trans (hBnd _ hL) (Nat.le_add_right _ _)
    · rw [List.mem_singleton] at hR; rw [hR]; exact Nat.le_refl _
  exact ⟨p, regs', m2, hp0, hpal, hpNs, hnone, hBnd', hlen', hm2⟩

private theorem witCb_live_lt_2p56 {regs : List RegionEntry} {live : AllocMap}
    {R : Mem 64 → Prop} {m : Mem 64} {p : BitVec 64} {c : Nat}
    (hBnd : ∀ r ∈ regs, r.base.toNat + r.cap < 2 ^ 56)
    (hm : (MultiHeapInv sfuWitRt regs live ⋆ R) m) (hp : live p = some c) :
    p.toNat < 2 ^ 56 := by
  obtain ⟨m1, _, _, _, ⟨st, hwf, hregs, hml, _⟩, _⟩ := sep_iff.mp hm
  subst hregs; rw [← hml] at hp
  have hgo : ∀ (rs : List RegionEntry),
      (∀ r ∈ rs, r.Wf ∧ r.base.toNat + r.cap < 2 ^ 56) →
      multiLive rs p = some c → p.toNat < 2 ^ 56 := by
    intro rs; induction rs with
    | nil => intro _ h; cases h
    | cons r rs ih =>
      intro hall h; dsimp only [multiLive] at h
      have hr := hall r List.mem_cons_self
      cases hrl : r.live p with
      | some c0 => exact Nat.lt_trans (hr.1.2.2.2.2.2 p c0 hrl).2 hr.2
      | none => rw [hrl] at h; exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) h
  refine hgo st.regs (fun r hr => ?_) hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  exact ⟨(hwf.2.2.2.2.2.2.2 i hi).1, hBnd _ hr⟩

private theorem wit_cb_9reg_8blocks :
    ∃ (pStr pNm pLp pSort pPi pMapBuf pIoBuf pPsetBuf : BitVec 64)
      (regs : List RegionEntry) (m0 : Mem 64),
      pStr ≠ 0#64 ∧ pStr.toNat % 16 = 0 ∧ isTaggedScalar pStr = false ∧
      pNm ≠ 0#64 ∧ pNm.toNat % 16 = 0 ∧ isTaggedScalar pNm = false ∧ pNm ≠ pStr ∧
      pLp ≠ 0#64 ∧ pLp.toNat % 16 = 0 ∧ isTaggedScalar pLp = false ∧
      pLp ≠ pStr ∧ pLp ≠ pNm ∧
      pSort ≠ 0#64 ∧ pSort.toNat % 16 = 0 ∧ isTaggedScalar pSort = false ∧
      pSort.toNat < 2 ^ 56 ∧ pSort ≠ pStr ∧ pSort ≠ pNm ∧ pSort ≠ pLp ∧
      pPi ≠ 0#64 ∧ pPi.toNat % 16 = 0 ∧ isTaggedScalar pPi = false ∧
      pPi ≠ pStr ∧ pPi ≠ pNm ∧ pPi ≠ pLp ∧ pPi ≠ pSort ∧
      pMapBuf ≠ 0#64 ∧ pMapBuf.toNat % 16 = 0 ∧
      pMapBuf ≠ pStr ∧ pMapBuf ≠ pNm ∧ pMapBuf ≠ pLp ∧ pMapBuf ≠ pSort ∧ pMapBuf ≠ pPi ∧
      pIoBuf ≠ 0#64 ∧ pIoBuf.toNat % 16 = 0 ∧
      pIoBuf ≠ pStr ∧ pIoBuf ≠ pNm ∧ pIoBuf ≠ pLp ∧ pIoBuf ≠ pSort ∧ pIoBuf ≠ pPi ∧
      pIoBuf ≠ pMapBuf ∧
      pPsetBuf ≠ 0#64 ∧ pPsetBuf.toNat % 16 = 0 ∧
      pPsetBuf ≠ pStr ∧ pPsetBuf ≠ pNm ∧ pPsetBuf ≠ pLp ∧ pPsetBuf ≠ pSort ∧ pPsetBuf ≠ pPi ∧
      pPsetBuf ≠ pMapBuf ∧ pPsetBuf ≠ pIoBuf ∧
      ¬ MultiMayOom regs 120 ∧
      let live8 :=
        (((((((AllocMap.empty.insert pStr 48).insert pNm 32).insert pLp 32).insert pSort 32).insert
          pPi 48).insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128
      (MultiHeapInv sfuWitRt regs live8 ⋆ region pStr 48 ⋆ region pNm 32 ⋆ region pLp 32 ⋆
       region pSort 32 ⋆ region pPi 48 ⋆ region pMapBuf 96 ⋆ region pIoBuf 96 ⋆
       region pPsetBuf 128 ⋆ region (sfuWitRt + 1552#64) 496 ⋆ region sfCbWitCtx 40 ⋆
       region sfCbWitOps 56 ⋆ region sfCbWitErr 4) m0 := by
  let slab0 : Mem 64 := (List.replicate 0xB0000 (0 : UInt8)).At 0#64
  have h0 : region 0#64 0xB0000 slab0 := ⟨List.replicate 0xB0000 0, List.length_replicate, rfl⟩
  rw [show (0xB0000 : Nat) = 0x10000 + (1552 + (496 + (40 + (56 + (4 + (63388 +
      (33500 + (32036 + (33500 + (32036 + (33500 + (32036 + (33500 + (32036 +
      (33500 + (32036 + (33500 + (32036 + (33500 + (32036 + (33500 + (32036 +
      (33500 + 32036)))))))))))))))))))))))
      from rfl] at h0
  rw [region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide)] at h0
  have a1 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x10000 = sfuWitRt := by decide
  have a1b : sfuWitRt + BitVec.ofNat 64 1552 + BitVec.ofNat 64 496 = sfCbWitCtx := by decide
  have a1c : sfCbWitCtx + BitVec.ofNat 64 40 = sfCbWitOps := by decide
  have a1d : sfCbWitOps + BitVec.ofNat 64 56 = sfCbWitErr := by decide
  have a2 : sfCbWitErr + BitVec.ofNat 64 4 + BitVec.ofNat 64 63388 = 0x20000#64 := by decide
  have a3 : 0x20000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x30000#64 := by decide
  have a4 : 0x30000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x40000#64 := by decide
  have a5 : 0x40000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x50000#64 := by decide
  have a6 : 0x50000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x60000#64 := by decide
  have a7 : 0x60000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x70000#64 := by decide
  have a8 : 0x70000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x80000#64 := by decide
  have a9 : 0x80000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x90000#64 := by decide
  have a10 : 0x90000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0xA0000#64 := by decide
  rw [a1, a1b, a1c, a1d, a2, a3, a4, a5, a6, a7, a8, a9, a10] at h0
  let Rsl : Mem 64 → Prop :=
    region 0#64 0x10000 ⋆ region (sfCbWitErr + 4#64) 63388 ⋆
    region (0x20000#64 + 33500#64) 32036 ⋆ region (0x30000#64 + 33500#64) 32036 ⋆
    region (0x40000#64 + 33500#64) 32036 ⋆ region (0x50000#64 + 33500#64) 32036 ⋆
    region (0x60000#64 + 33500#64) 32036 ⋆ region (0x70000#64 + 33500#64) 32036 ⋆
    region (0x80000#64 + 33500#64) 32036 ⋆ region (0x90000#64 + 33500#64) 32036 ⋆
    region (0xA0000#64 + 33500#64) 32036
  let Ftail : Mem 64 → Prop :=
    region (sfuWitRt + 1552#64) 496 ⋆ region sfCbWitCtx 40 ⋆ region sfCbWitOps 56 ⋆
    region sfCbWitErr 4
  have hmInit0 : (mheapSlot sfuWitRt ⋆ (Ftail ⋆ region 0x20000#64 33500 ⋆ region 0x30000#64 33500 ⋆
      region 0x40000#64 33500 ⋆ region 0x50000#64 33500 ⋆ region 0x60000#64 33500 ⋆
      region 0x70000#64 33500 ⋆ region 0x80000#64 33500 ⋆ region 0x90000#64 33500 ⋆
      region 0xA0000#64 33500 ⋆ Rsl)) slab0 := by
    dsimp only [Rsl, Ftail]; sep_frame h0; exact fun _ => region_to_mheapSlot_cb sfuWitRt
  have hSat := c0MultiHeapEnv_sat.right
  obtain ⟨_, m1, hm1⟩ :=
    mheap_run_cb (fn := c0_mheap_init) (mem_c0Mheap_cb (by simp [c0_mheap_fns]))
    (has_c0_mheap_init hSat (sfuWitRt, ()) slab0
      (fun () m1 => (MultiHeapInv sfuWitRt [] AllocMap.empty ⋆
        (Ftail ⋆ region 0x20000#64 33500 ⋆ region 0x30000#64 33500 ⋆ region 0x40000#64 33500 ⋆
         region 0x50000#64 33500 ⋆ region 0x60000#64 33500 ⋆ region 0x70000#64 33500 ⋆
         region 0x80000#64 33500 ⋆ region 0x90000#64 33500 ⋆ region 0xA0000#64 33500 ⋆ Rsl)) m1) _
      ⟨_, hmInit0, fun _ h => h⟩)
  have hac48 : allocCap (48#64 : BitVec 64).toNat = 48 := by decide
  have hac32 : allocCap (32#64 : BitVec 64).toNat = 32 := by decide
  have hac96 : allocCap (96#64 : BitVec 64).toNat = 96 := by decide
  have hac128 : allocCap (128#64 : BitVec 64).toNat = 128 := by decide
  obtain ⟨pStr, regs1, m2, hS0, hSal, hSns, _, hB1, hRl1, hm2⟩ :=
    wit_add_and_alloc_cb [] (base := 0x20000#64) (sz := 48#64)
      (F := Ftail ⋆ region 0x30000#64 33500 ⋆ region 0x40000#64 33500 ⋆ region 0x50000#64 33500 ⋆
        region 0x60000#64 33500 ⋆ region 0x70000#64 33500 ⋆ region 0x80000#64 33500 ⋆
        region 0x90000#64 33500 ⋆ region 0xA0000#64 33500 ⋆ Rsl)
      (by decide) (by decide) (by decide) (fun _ h => by cases h) (by decide) (by decide)
      (by fperm hm1)
  rw [hac48] at hm2
  obtain ⟨pNm, regs2, m3, hN0, hNal, hNns, hNnone, hB2, hRl2, hm3⟩ :=
    wit_add_and_alloc_cb regs1 (base := 0x30000#64) (sz := 32#64)
      (F := region pStr 48 ⋆ Ftail ⋆ region 0x40000#64 33500 ⋆ region 0x50000#64 33500 ⋆
        region 0x60000#64 33500 ⋆ region 0x70000#64 33500 ⋆ region 0x80000#64 33500 ⋆
        region 0x90000#64 33500 ⋆ region 0xA0000#64 33500 ⋆ Rsl)
      (by rw [hRl1]; decide) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB1 r hr) (by decide)) (by decide) (by decide) (by fperm hm2)
  rw [hac32] at hm3
  have hNS : pNm ≠ pStr := fun h => by subst h; simp [AllocMap.insert] at hNnone
  obtain ⟨pLp, regs3, m4, hL0, hLal, hLns, hLnone, hB3, hRl3, hm4⟩ :=
    wit_add_and_alloc_cb regs2 (base := 0x40000#64) (sz := 32#64)
      (F := region pNm 32 ⋆ region pStr 48 ⋆ Ftail ⋆ region 0x50000#64 33500 ⋆
        region 0x60000#64 33500 ⋆ region 0x70000#64 33500 ⋆ region 0x80000#64 33500 ⋆
        region 0x90000#64 33500 ⋆ region 0xA0000#64 33500 ⋆ Rsl)
      (by rw [hRl2, hRl1]; decide) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB2 r hr) (by decide)) (by decide) (by decide) (by fperm hm3)
  rw [hac32] at hm4
  have hLS : pLp ≠ pStr := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hNS] at hLnone
  have hLN : pLp ≠ pNm := fun h => by subst h; simp [AllocMap.insert] at hLnone
  obtain ⟨pSort, regs4, m5, hE0, hEal, hEns, hEnone, hB4, hRl4, hm5⟩ :=
    wit_add_and_alloc_cb regs3 (base := 0x50000#64) (sz := 32#64)
      (F := region pLp 32 ⋆ region pNm 32 ⋆ region pStr 48 ⋆ Ftail ⋆ region 0x60000#64 33500 ⋆
        region 0x70000#64 33500 ⋆ region 0x80000#64 33500 ⋆ region 0x90000#64 33500 ⋆
        region 0xA0000#64 33500 ⋆ Rsl)
      (by rw [hRl3, hRl2, hRl1]; decide) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB3 r hr) (by decide)) (by decide) (by decide) (by fperm hm4)
  rw [hac32] at hm5
  have hELt : pSort.toNat < 2 ^ 56 :=
    witCb_live_lt_2p56 (fun r hr => Nat.lt_of_le_of_lt (hB4 r hr) (by decide))
      (by fperm hm5) (AllocMap.insert_self _ _ _)
  have hES : pSort ≠ pStr := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hNS, Ne.symm hLS] at hEnone
  have hEN : pSort ≠ pNm := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hLN] at hEnone
  have hEL : pSort ≠ pLp := fun h => by subst h; simp [AllocMap.insert] at hEnone
  obtain ⟨pPi, regs5, m6, hP0, hPal, hPns, hPnone, hB5, hRl5, hm6⟩ :=
    wit_add_and_alloc_cb regs4 (base := 0x60000#64) (sz := 48#64)
      (F := region pSort 32 ⋆ region pLp 32 ⋆ region pNm 32 ⋆ region pStr 48 ⋆ Ftail ⋆
        region 0x70000#64 33500 ⋆ region 0x80000#64 33500 ⋆ region 0x90000#64 33500 ⋆
        region 0xA0000#64 33500 ⋆ Rsl)
      (by rw [hRl4, hRl3, hRl2, hRl1]; decide) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB4 r hr) (by decide)) (by decide) (by decide) (by fperm hm5)
  rw [hac48] at hm6
  have hPS : pPi ≠ pStr := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hNS, Ne.symm hLS, Ne.symm hES] at hPnone
  have hPN : pPi ≠ pNm := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hLN, Ne.symm hEN] at hPnone
  have hPL : pPi ≠ pLp := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hEL] at hPnone
  have hPE : pPi ≠ pSort := fun h => by subst h; simp [AllocMap.insert] at hPnone
  obtain ⟨pMapBuf, regs6, m7, hM0, hMal, _, hMnone, hB6, hRl6, hm7⟩ :=
    wit_add_and_alloc_cb regs5 (base := 0x70000#64) (sz := 96#64)
      (F := region pPi 48 ⋆ region pSort 32 ⋆ region pLp 32 ⋆ region pNm 32 ⋆ region pStr 48 ⋆
        Ftail ⋆ region 0x80000#64 33500 ⋆ region 0x90000#64 33500 ⋆ region 0xA0000#64 33500 ⋆ Rsl)
      (by rw [hRl5, hRl4, hRl3, hRl2, hRl1]; decide) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB5 r hr) (by decide)) (by decide) (by decide) (by fperm hm6)
  rw [hac96] at hm7
  have hMS : pMapBuf ≠ pStr := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hNS, Ne.symm hLS, Ne.symm hES, Ne.symm hPS] at hMnone
  have hMN : pMapBuf ≠ pNm := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hLN, Ne.symm hEN, Ne.symm hPN] at hMnone
  have hML : pMapBuf ≠ pLp := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hEL, Ne.symm hPL] at hMnone
  have hME : pMapBuf ≠ pSort := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hPE] at hMnone
  have hMP : pMapBuf ≠ pPi := fun h => by subst h; simp [AllocMap.insert] at hMnone
  obtain ⟨pIoBuf, regs7, m8, hI0, hIal, _, hInone, hB7, hRl7, hm8⟩ :=
    wit_add_and_alloc_cb regs6 (base := 0x80000#64) (sz := 96#64)
      (F := region pMapBuf 96 ⋆ region pPi 48 ⋆ region pSort 32 ⋆ region pLp 32 ⋆ region pNm 32 ⋆
        region pStr 48 ⋆ Ftail ⋆ region 0x90000#64 33500 ⋆ region 0xA0000#64 33500 ⋆ Rsl)
      (by rw [hRl6, hRl5, hRl4, hRl3, hRl2, hRl1]; decide) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB6 r hr) (by decide)) (by decide) (by decide) (by fperm hm7)
  rw [hac96] at hm8
  have hIS : pIoBuf ≠ pStr := fun h => by
    subst h
    simp [AllocMap.insert, Ne.symm hNS, Ne.symm hLS, Ne.symm hES, Ne.symm hPS,
      Ne.symm hMS] at hInone
  have hIN : pIoBuf ≠ pNm := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hLN, Ne.symm hEN, Ne.symm hPN, Ne.symm hMN] at hInone
  have hIL : pIoBuf ≠ pLp := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hEL, Ne.symm hPL, Ne.symm hML] at hInone
  have hIE : pIoBuf ≠ pSort := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hPE, Ne.symm hME] at hInone
  have hIP : pIoBuf ≠ pPi := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hMP] at hInone
  have hIM : pIoBuf ≠ pMapBuf := fun h => by subst h; simp [AllocMap.insert] at hInone
  obtain ⟨pPsetBuf, regs8, m9, hQ0, hQal, _, hQnone, hB8, hRl8, hm9⟩ :=
    wit_add_and_alloc_cb regs7 (base := 0x90000#64) (sz := 128#64)
      (F := region pIoBuf 96 ⋆ region pMapBuf 96 ⋆ region pPi 48 ⋆ region pSort 32 ⋆ region pLp 32 ⋆
        region pNm 32 ⋆ region pStr 48 ⋆ Ftail ⋆ region 0xA0000#64 33500 ⋆ Rsl)
      (by rw [hRl7, hRl6, hRl5, hRl4, hRl3, hRl2, hRl1]; decide) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB7 r hr) (by decide)) (by decide) (by decide) (by fperm hm8)
  rw [hac128] at hm9
  have hQS : pPsetBuf ≠ pStr := fun h => by
    subst h
    simp [AllocMap.insert, Ne.symm hNS, Ne.symm hLS, Ne.symm hES, Ne.symm hPS,
      Ne.symm hMS, Ne.symm hIS] at hQnone
  have hQN : pPsetBuf ≠ pNm := fun h => by
    subst h
    simp [AllocMap.insert, Ne.symm hLN, Ne.symm hEN, Ne.symm hPN, Ne.symm hMN,
      Ne.symm hIN] at hQnone
  have hQL : pPsetBuf ≠ pLp := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hEL, Ne.symm hPL, Ne.symm hML, Ne.symm hIL] at hQnone
  have hQE : pPsetBuf ≠ pSort := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hPE, Ne.symm hME, Ne.symm hIE] at hQnone
  have hQP : pPsetBuf ≠ pPi := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hMP, Ne.symm hIP] at hQnone
  have hQM : pPsetBuf ≠ pMapBuf := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hIM] at hQnone
  have hQI : pPsetBuf ≠ pIoBuf := fun h => by subst h; simp [AllocMap.insert] at hQnone
  obtain ⟨m10, hm10⟩ := wit_add_region_cb regs8 (base := 0xA0000#64)
    (F := region pPsetBuf 128 ⋆ region pIoBuf 96 ⋆ region pMapBuf 96 ⋆ region pPi 48 ⋆
      region pSort 32 ⋆ region pLp 32 ⋆ region pNm 32 ⋆ region pStr 48 ⋆ Ftail ⋆ Rsl)
    (by rw [hRl8, hRl7, hRl6, hRl5, hRl4, hRl3, hRl2, hRl1]; decide) (by decide) (by decide)
    (fun r hr => Or.inr (Nat.le_trans (hB8 r hr) (by decide))) (by fperm hm9)
  let r9 : RegionEntry :=
    { h := 0xA0000#64 + BitVec.ofNat 64 (initPad 0xA0000#64), base := 0xA0000#64, cap := 33500
      live := AllocMap.empty }
  have hNoOom120 : ¬ MultiMayOom (regs8 ++ [r9]) 120 := fun hoom =>
    not_mayOom_small_empty (by decide) (hoom r9 (List.mem_append_right _ List.mem_cons_self))
  obtain ⟨mOut, _, _, _, hOut, _⟩ := sep_iff.mp (by dsimp only [Ftail] at hm10; fperm hm10 :
    ((MultiHeapInv sfuWitRt (regs8 ++ [r9]) _ ⋆ region pStr 48 ⋆ region pNm 32 ⋆ region pLp 32 ⋆
      region pSort 32 ⋆ region pPi 48 ⋆ region pMapBuf 96 ⋆ region pIoBuf 96 ⋆
      region pPsetBuf 128 ⋆ region (sfuWitRt + 1552#64) 496 ⋆ region sfCbWitCtx 40 ⋆
      region sfCbWitOps 56 ⋆ region sfCbWitErr 4) ⋆ Rsl) m10)
  exact ⟨pStr, pNm, pLp, pSort, pPi, pMapBuf, pIoBuf, pPsetBuf, regs8 ++ [r9], mOut,
    hS0, hSal, hSns, hN0, hNal, hNns, hNS, hL0, hLal, hLns, hLS, hLN,
    hE0, hEal, hEns, hELt, hES, hEN, hEL, hP0, hPal, hPns, hPS, hPN, hPL, hPE,
    hM0, hMal, hMS, hMN, hML, hME, hMP, hI0, hIal, hIS, hIN, hIL, hIE, hIP, hIM,
    hQ0, hQal, hQS, hQN, hQL, hQE, hQP, hQM, hQI, hNoOom120, hOut⟩

public section

@[expose] def witCbStrObj : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 0#16, other := 0#8, tag := BitVec.ofNat 8 lkTagString }
    pay := .string 2 2 1 [117, 0], cap := 48 }
@[expose] def witCbNmObj (pStr : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 2#32, csSz := 32#16, other := 2#8, tag := 1#8 }
    pay := .ctor [1#64, pStr] (scalarToBytes i64 (LkName.str .anonymous [117]).hash), cap := 32 }
@[expose] def witCbLpObj (pNm : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 24#16, other := 2#8, tag := 1#8 }
    pay := .ctor [pNm, 1#64] [], cap := 32 }
@[expose] def witCbSort0Obj : LkHeapObj :=
  { hdr := { rc := 3#32, csSz := 24#16, other := 1#8, tag := 3#8 }
    pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data), cap := 32 }
@[expose] def witCbPropPiObj (pSort : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 41#16, other := 3#8, tag := 7#8 }
    pay := .ctor [1#64, pSort, pSort] (scalarToBytes i64 sfAsmPropPiExpr.data ++ [0]), cap := 48 }

end

private theorem witCb_ctx_mem :
    ∃ mCtx, lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 mCtx ∧
      region sfCbWitCtx 40 mCtx := by
  let bs : List UInt8 :=
    bytes64 [sfuWitSt, sfuWitHooks, 100#64, 100#64] ++ bytesOf (t := i32) [0#32, 0#32]
  have hlen : bs.length = 40 := by simp [bs, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  refine ⟨bs.At sfCbWitCtx, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_4_cb sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64
  have h2 := i32_pair_cb (sfCbWitCtx + 32#64) 0#32 0#32
  have s := at_append_sep_cb (n1 := 32) (n2 := 8) (by simp [bytes64_length])
    (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by decide) rfl h1 h2
  have e36 : sfCbWitCtx + 32#64 + 4#64 = sfCbWitCtx + 36#64 := by decide
  rw [e36] at s; unfold lkSfCtxMem; dsimp only [bs]; fperm s

private theorem witCb_ops_mem :
    ∃ mOps, lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
        sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
        sfCbWitAddrs.tcCtx 0#32 0#32 mOps ∧ region sfCbWitOps 56 mOps := by
  let bs : List UInt8 :=
    bytes64 [sfCbWitAddrs.checkFn, sfCbWitAddrs.ensureSortFn, sfCbWitAddrs.isPropFn,
      sfCbWitAddrs.isDefEqFn, sfCbWitAddrs.addIndFn, sfCbWitAddrs.tcCtx] ++
    bytesOf (t := i32) [0#32, 0#32]
  have hlen : bs.length = 56 := by simp [bs, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  refine ⟨bs.At sfCbWitOps, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_6_cb sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
    sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn sfCbWitAddrs.tcCtx
  have h2 := i32_pair_cb (sfCbWitOps + 48#64) 0#32 0#32
  have s := at_append_sep_cb (n1 := 48) (n2 := 8) (by simp [bytes64_length])
    (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by decide) rfl h1 h2
  have e52 : sfCbWitOps + 48#64 + 4#64 = sfCbWitOps + 52#64 := by decide
  rw [e52] at s; unfold lkAddDeclTcOpsMem; dsimp only [bs]; fperm s

private theorem witCb_obj_mems (pStr pNm pLp pSort pPi : BitVec 64) :
    (∃ mS, witCbStrObj.atPtr pStr mS ∧ region pStr 48 mS) ∧
    (∃ mN, (witCbNmObj pStr).atPtr pNm mN ∧ region pNm 32 mN) ∧
    (∃ mL, (witCbLpObj pNm).atPtr pLp mL ∧ region pLp 32 mL) ∧
    (∃ mE, witCbSort0Obj.atPtr pSort mE ∧ region pSort 32 mE) ∧
    (∃ mP, (witCbPropPiObj pSort).atPtr pPi mP ∧ region pPi 48 mP) := by
  have hscNm : (scalarToBytes i64 (LkName.str .anonymous [117]).hash).length = 8 :=
    scalarToBytes_length i64 _
  have hscSort : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 :=
    scalarToBytes_length i64 _
  have hscPi : (scalarToBytes i64 sfAsmPropPiExpr.data).length = 8 :=
    scalarToBytes_length i64 _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let bs : List UInt8 :=
      bytes64 [witCbStrObj.hdr.toWord, 2#64, 2#64, 1#64] ++ [117, 0] ++ List.replicate 14 0
    refine ⟨bs.At pStr, ?_, ⟨bs, by simp [bs, bytes64_length], rfl⟩⟩
    have h1 := array64_4_cb pStr witCbStrObj.hdr.toWord 2#64 2#64 1#64
    have h2 : bytes (pStr + 32#64) [117, 0] (([117, 0] : List UInt8).At (pStr + 32#64)) := rfl
    have h3 : region (pStr + 34#64) 14 ((List.replicate 14 0).At (pStr + 34#64)) :=
      ⟨List.replicate 14 0, List.length_replicate, rfl⟩
    have s2 := at_append_sep_cb (n1 := 2) (n2 := 14) rfl List.length_replicate (by decide)
      (by rw [BitVec.add_assoc]; rfl) h2 h3
    have s1 := at_append_sep_cb (n1 := 32) (n2 := 16) (by simp [bytes64_length]) (by simp)
      (by decide) rfl h1 s2
    unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [witCbStrObj, bs] at s1 ⊢
    change (cell64 pStr _ ⋆ _) _; simp only [List.append_assoc]; fperm s1
  · let bs : List UInt8 :=
      bytes64 [(witCbNmObj pStr).hdr.toWord, 1#64, pStr] ++
      scalarToBytes i64 (LkName.str .anonymous [117]).hash
    refine ⟨bs.At pNm, ?_, ⟨bs, by simp [bs, bytes64_length, hscNm], rfl⟩⟩
    have h1 := array64_3_cb pNm (witCbNmObj pStr).hdr.toWord 1#64 pStr
    have h2 : bytes (pNm + 24#64) (scalarToBytes i64 (LkName.str .anonymous [117]).hash)
        ((scalarToBytes i64 (LkName.str .anonymous [117]).hash).At (pNm + 24#64)) := rfl
    have s1 := at_append_sep_cb (n1 := 24) (n2 := 8) (by simp [bytes64_length]) hscNm
      (by decide) rfl h1 h2
    unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [witCbNmObj, bs] at s1 ⊢
    change (cell64 pNm _ ⋆ _) _
    simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil, hscNm,
      show (32 : Nat) - (8 + (0 + 1 + 1) * 8 + 8) = 0 from rfl, region_zero,
      show pNm + 8#64 + 8 = pNm + 16#64 by rw [BitVec.add_assoc]; rfl]
    fperm s1
  · let bs : List UInt8 := bytes64 [(witCbLpObj pNm).hdr.toWord, pNm, 1#64] ++ List.replicate 8 0
    refine ⟨bs.At pLp, ?_, ⟨bs, by simp [bs, bytes64_length], rfl⟩⟩
    have h1 := array64_3_cb pLp (witCbLpObj pNm).hdr.toWord pNm 1#64
    have h2 : region (pLp + 24#64) 8 ((List.replicate 8 0).At (pLp + 24#64)) :=
      ⟨List.replicate 8 0, List.length_replicate, rfl⟩
    have s1 := at_append_sep_cb (n1 := 24) (n2 := 8) (by simp [bytes64_length])
      List.length_replicate (by decide) rfl h1 h2
    unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [witCbLpObj, bs] at s1 ⊢
    change (cell64 pLp _ ⋆ _) _
    simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil, bytes_nil,
      show (32 : Nat) - (8 + (0 + 1 + 1) * 8 + 0) = 8 from rfl,
      show pLp + 8#64 + 8 = pLp + 16#64 by rw [BitVec.add_assoc]; rfl]
    fperm s1
  · let bs : List UInt8 :=
      bytes64 [witCbSort0Obj.hdr.toWord, 1#64] ++
      scalarToBytes i64 (LkExpr.sort .zero).data ++ List.replicate 8 0
    refine ⟨bs.At pSort, ?_, ⟨bs, by simp [bs, bytes64_length, hscSort], rfl⟩⟩
    have h1 := array64_2_cb pSort witCbSort0Obj.hdr.toWord 1#64
    have h2 : bytes (pSort + 16#64) (scalarToBytes i64 (LkExpr.sort .zero).data)
        ((scalarToBytes i64 (LkExpr.sort .zero).data).At (pSort + 16#64)) := rfl
    have h3 : region (pSort + 24#64) 8 ((List.replicate 8 0).At (pSort + 24#64)) :=
      ⟨List.replicate 8 0, List.length_replicate, rfl⟩
    have s2 := at_append_sep_cb (n1 := 8) (n2 := 8) hscSort List.length_replicate (by decide)
      (by rw [BitVec.add_assoc]; rfl) h2 h3
    have s1 := at_append_sep_cb (n1 := 16) (n2 := 16) (by simp [bytes64_length])
      (by simp [hscSort]) (by decide) rfl h1 s2
    unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [witCbSort0Obj, bs] at s1 ⊢
    change (cell64 pSort _ ⋆ _) _
    simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil, hscSort,
      show (32 : Nat) - (8 + (0 + 1) * 8 + 8) = 8 from rfl, List.append_assoc]
    fperm s1
  · let bs : List UInt8 :=
      bytes64 [(witCbPropPiObj pSort).hdr.toWord, 1#64, pSort, pSort] ++
      (scalarToBytes i64 sfAsmPropPiExpr.data ++ [0]) ++ List.replicate 7 0
    refine ⟨bs.At pPi, ?_, ⟨bs, by simp [bs, bytes64_length, hscPi], rfl⟩⟩
    have h1 := array64_4_cb pPi (witCbPropPiObj pSort).hdr.toWord 1#64 pSort pSort
    have h2 : bytes (pPi + 32#64) (scalarToBytes i64 sfAsmPropPiExpr.data ++ [0])
        ((scalarToBytes i64 sfAsmPropPiExpr.data ++ [0]).At (pPi + 32#64)) := rfl
    have h3 : region (pPi + 41#64) 7 ((List.replicate 7 0).At (pPi + 41#64)) :=
      ⟨List.replicate 7 0, List.length_replicate, rfl⟩
    have s2 := at_append_sep_cb (n1 := 9) (n2 := 7) (by simp [hscPi]) List.length_replicate
      (by decide) (by rw [BitVec.add_assoc]; rfl) h2 h3
    have s1 := at_append_sep_cb (n1 := 32) (n2 := 16) (by simp [bytes64_length])
      (by simp [hscPi]) (by decide) rfl h1 s2
    unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [witCbPropPiObj, bs] at s1 ⊢
    change (cell64 pPi _ ⋆ _) _
    simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil,
      List.length_append, hscPi,
      show 8 + (0 + 1 + 1 + 1) * 8 = 32 from rfl,
      show 8 + (0 + 1 + 1 + 1) * 8 + (8 + 1) = 41 from rfl,
      show (48 : Nat) - (8 + (0 + 1 + 1 + 1) * 8 + (8 + 1)) = 7 from rfl,
      show pPi + 8#64 + 8 = pPi + 16#64 by rw [BitVec.add_assoc]; rfl,
      show pPi + 16#64 + 8 = pPi + 24#64 by rw [BitVec.add_assoc]; rfl]
    simp only [List.append_assoc] at s1 ⊢
    fperm s1

public section

@[expose] def witCbInitMap (pMapBuf : BitVec 64) : SfMapState :=
  { entries := pMapBuf, cap := 4#64, len := 0#64
    es := List.replicate 4 LkExprMapEntryVal.empty, allocCap := 96 }

@[expose] def witCbInitPset (pPsetBuf : BitVec 64) : SfPsetState :=
  { entries := pPsetBuf, cap := 4#64, len := 0#64
    es := List.replicate 4 LkExprPairEntryVal.empty, allocCap := 128 }

@[expose] def witCbInitCaches (pMapBuf pIoBuf pPsetBuf : BitVec 64) : SfTcCaches :=
  { mInfer := witCbInitMap pMapBuf
    mInferOnly := witCbInitMap pIoBuf
    mWhnf := sfuWitEmptyMap
    mWhnfCore := sfuWitEmptyMap
    mUnfold := sfuWitEmptyMap
    pDefEq := witCbInitPset pPsetBuf
    pFail := sfuWitEmptyPset }

end

private def witCbStBytes (pMapBuf pIoBuf pPsetBuf : BitVec 64) : List UInt8 :=
  bytes64 ([sfuWitRt, 0#64, sfuWitEnvP, 1#64, 0#64, pMapBuf, 4#64, 0#64, pIoBuf, 4#64, 0#64] ++
    List.replicate 9 0#64 ++ [pPsetBuf, 4#64, 0#64, 0#64, 0#64, 0#64,
    lkTcEnvVerTag sfuWitEnvP 0#64])
private def witCbTcBytes : List UInt8 :=
  bytes64 [sfuWitSt, 1#64, 0#64, 0#64] ++ bytesOf (t := i32) [0#32, 0#32] ++
  bytes64 [1#64, 0#64, 100#64, 100#64] ++ bytesOf (t := i32) [0#32, 0#32] ++
  bytes64 [0#64, 0#64, 0#64, sfuWitHooks, 1024#64]
private def witCbEnvBytes : List UInt8 :=
  bytes64 [0#64, 0#64, 0#64, 0#64] ++ bytesOf (t := i32) [0#32, 0#32] ++
  bytes64 [0#64, 0#64, 0#64]
private def witCbHooksBytes : List UInt8 :=
  bytes64 [0x90000#64, 0#64] ++ bytesOf (t := i32) [0#32, 1#32] ++ bytes64 [0#64, 0#64, 0#64]

private theorem witCb_mapBuf_mem (pMapBuf : BitVec 64) (hM0 : pMapBuf ≠ 0#64) :
    ∃ mM, lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 mM ∧
      region pMapBuf 96 mM := by
  let slotBs : List UInt8 := bytes64 [0#64, 0#64] ++ bytesOf (t := i32) [0#32, 0#32]
  have hSlen : slotBs.length = 24 := by
    simp [slotBs, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have hSlot : ∀ p : BitVec 64, LkExprMapEntryVal.empty.atPtr p (slotBs.At p) := fun p => by
    have h1 := array64_2_cb p 0#64 0#64
    have h2 := i32_pair_cb (p + 16#64) 0#32 0#32
    have s := at_append_sep_cb (n1 := 16) (n2 := 8) (by simp [bytes64_length])
      (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by decide) rfl h1 h2
    unfold LkExprMapEntryVal.atPtr LkExprMapEntryVal.empty
    rw [show p + 16#64 + 4#64 = p + 20#64 by rw [BitVec.add_assoc]; rfl] at s
    dsimp only [slotBs]; fperm s
  let bs : List UInt8 := slotBs ++ slotBs ++ slotBs ++ slotBs
  refine ⟨bs.At pMapBuf, ?_, ⟨bs, by simp [bs, hSlen], rfl⟩⟩
  have s3 := at_append_sep_cb (n1 := 24) (n2 := 24) hSlen hSlen (by decide) rfl
    (hSlot (pMapBuf + 48#64)) (hSlot (pMapBuf + 48#64 + 24#64))
  have s2 := at_append_sep_cb (n1 := 24) (n2 := 48) hSlen (by simp [hSlen]) (by decide)
    (by rw [BitVec.add_assoc]; rfl) (hSlot (pMapBuf + 24#64)) s3
  have s1 := at_append_sep_cb (n1 := 24) (n2 := 72) hSlen (by simp [hSlen]) (by decide) rfl
    (hSlot pMapBuf) s2
  unfold lkExprMapBufFoot; rw [ite_eq_right hM0]
  rw [show (96 : Nat) - (4#64 : BitVec 64).toNat * 24 = 0 from rfl, region_zero, sep_emp]
  simp only [List.replicate_succ, List.replicate_zero, lkExprMapEntriesMem, sep_emp,
    BitVec.add_assoc] at s1 ⊢
  dsimp only [bs]; simp only [List.append_assoc]; fperm s1

private theorem witCb_psetBuf_mem (pPsetBuf : BitVec 64) (hQ0 : pPsetBuf ≠ 0#64) :
    ∃ mP, lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 mP ∧
      region pPsetBuf 128 mP := by
  let slotBs : List UInt8 :=
    bytes64 [0#64, 0#64] ++ bytesOf (t := i32) [0#32, 0#32] ++ bytes64 [0#64]
  have hSlen : slotBs.length = 32 := by
    simp [slotBs, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have hSlot : ∀ p : BitVec 64, LkExprPairEntryVal.empty.atPtr p (slotBs.At p) := fun p => by
    have h1 := array64_2_cb p 0#64 0#64
    have h2 := i32_pair_cb (p + 16#64) 0#32 0#32
    have h3 : cell64 (p + 24#64) 0#64 ((bytes64 [0#64]).At (p + 24#64)) := by
      have h := array64_bytes (p + 24#64) [0#64] (by simp)
      rw [array64_cons, array64_nil, sep_emp] at h; exact h
    have s2 := at_append_sep_cb (n1 := 8) (n2 := 8) (by simp [bytesOf_length, Ty.bytes, Ty.size])
      (by simp [bytes64_length]) (by decide) (by rw [BitVec.add_assoc]; rfl) h2 h3
    have s1 := at_append_sep_cb (n1 := 16) (n2 := 16) (by simp [bytes64_length])
      (by simp [bytesOf_length, bytes64_length, Ty.bytes, Ty.size]) (by decide) rfl h1 s2
    unfold LkExprPairEntryVal.atPtr LkExprPairEntryVal.empty
    rw [show p + 16#64 + 4#64 = p + 20#64 by rw [BitVec.add_assoc]; rfl] at s1
    dsimp only [slotBs]; simp only [List.append_assoc]; fperm s1
  let bs : List UInt8 := slotBs ++ slotBs ++ slotBs ++ slotBs
  refine ⟨bs.At pPsetBuf, ?_, ⟨bs, by simp [bs, hSlen], rfl⟩⟩
  have s3 := at_append_sep_cb (n1 := 32) (n2 := 32) hSlen hSlen (by decide) rfl
    (hSlot (pPsetBuf + 64#64)) (hSlot (pPsetBuf + 64#64 + 32#64))
  have s2 := at_append_sep_cb (n1 := 32) (n2 := 64) hSlen (by simp [hSlen]) (by decide)
    (by rw [BitVec.add_assoc]; rfl) (hSlot (pPsetBuf + 32#64)) s3
  have s1 := at_append_sep_cb (n1 := 32) (n2 := 96) hSlen (by simp [hSlen]) (by decide) rfl
    (hSlot pPsetBuf) s2
  unfold lkExprPsetBufFoot; rw [ite_eq_right hQ0]
  rw [show (128 : Nat) - (4#64 : BitVec 64).toNat * 32 = 0 from rfl, region_zero, sep_emp]
  simp only [List.replicate_succ, List.replicate_zero, lkExprPsetEntriesMem, sep_emp,
    BitVec.add_assoc] at s1 ⊢
  dsimp only [bs]; simp only [List.append_assoc]; fperm s1

private theorem witCbSt_ok (pMapBuf pIoBuf pPsetBuf : BitVec 64) :
    (cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
     cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
     lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
     lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
     sfuWitEmptyMap.mem (sfuWitSt + 88#64) ⋆
     sfuWitEmptyMap.mem (sfuWitSt + 112#64) ⋆ sfuWitEmptyMap.mem (sfuWitSt + 136#64) ⋆
     lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
     sfuWitEmptyPset.mem (sfuWitSt + 184#64) ⋆
     cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64))
      ((witCbStBytes pMapBuf pIoBuf pPsetBuf).At sfuWitSt) := by
  have hA := array64_bytes sfuWitSt
    ([sfuWitRt, 0#64, sfuWitEnvP, 1#64, 0#64, pMapBuf, 4#64, 0#64, pIoBuf, 4#64, 0#64] ++
      List.replicate 9 0#64 ++ [pPsetBuf, 4#64, 0#64, 0#64, 0#64, 0#64,
      lkTcEnvVerTag sfuWitEnvP 0#64]) (by simp)
  simp only [List.cons_append, List.nil_append, List.replicate_succ,
    List.replicate_zero, array64_cons, array64_nil, sep_emp] at hA
  have hreg : ∀ a v1 v2 (R : Mem 64 → Prop) m',
      (cell64 a v1 ⋆ cell64 (a + 8#64) v2 ⋆ R) m' → (region a 16 ⋆ R) m' := fun a v1 v2 R m' h => by
    have h1 := sep_mono (P := cell64 a v1) (fun _ => cell64_to_region8)
      (by fperm h : (cell64 a v1 ⋆ (cell64 (a + 8#64) v2 ⋆ R)) m')
    have h2 := sep_mono (P := cell64 (a + 8#64) v2) (fun _ => cell64_to_region8)
      (by fperm h1 : (cell64 (a + 8#64) v2 ⋆ (region a 8 ⋆ R)) m')
    have h3 : ((region a 8 ⋆ region (a + 8#64) 8) ⋆ R) m' := by fperm h2
    rw [region_merge_eq (by decide : 8 + 8 = 16) (by decide)] at h3; exact h3
  unfold witCbStBytes sfuWitEmptyMap sfuWitEmptyPset SfMapState.mem SfPsetState.mem
    lkExprMapHdrMem lkExprPsetHdrMem lkExprMapBufFoot lkExprPsetBufFoot
  simp only [↓reduceIte, sep_emp, List.cons_append, List.nil_append, List.replicate_succ,
    List.replicate_zero]
  have hr := hreg (sfuWitSt + 24#64) 1#64 0#64 _ _ (by
    simp only [BitVec.add_assoc] at hA ⊢; fperm hA)
  simp only [BitVec.add_assoc] at hr ⊢; fperm hr

private theorem witCbTc_ok :
    lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
      0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 (witCbTcBytes.At sfuWitTc) := by
  have h1 := array64_4_cb sfuWitTc sfuWitSt 1#64 0#64 0#64
  have h2 := i32_pair_cb (sfuWitTc + 32#64) 0#32 0#32
  have h3 := array64_4_cb (sfuWitTc + 40#64) 1#64 0#64 100#64 100#64
  have h4 := i32_pair_cb (sfuWitTc + 72#64) 0#32 0#32
  have h5 := array64_4_cb (sfuWitTc + 80#64) 0#64 0#64 0#64 sfuWitHooks
  have h6 : cell64 (sfuWitTc + 112#64) 1024#64 ((bytes64 [1024#64]).At (sfuWitTc + 112#64)) := by
    have h := array64_bytes (sfuWitTc + 112#64) [1024#64] (by simp)
    rw [array64_cons, array64_nil, sep_emp] at h; exact h
  have s56 := at_append_sep_cb (n1 := 32) (n2 := 8) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) h5 h6
  have s456 := at_append_sep_cb (n1 := 8) (n2 := 40) (by simp [bytesOf_length, Ty.bytes, Ty.size])
    (by simp [bytes64_length]) (by decide) (by decide) h4 s56
  have s36 := at_append_sep_cb (n1 := 32) (n2 := 48) (by simp [bytes64_length])
    (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h3 s456
  have s26 := at_append_sep_cb (n1 := 8) (n2 := 80) (by simp [bytesOf_length, Ty.bytes, Ty.size])
    (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h2 s36
  have s16 := at_append_sep_cb (n1 := 32) (n2 := 88) (by simp [bytes64_length])
    (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h1 s26
  have h56eq : bytes64 [0#64, 0#64, 0#64, sfuWitHooks] ++ bytes64 [1024#64] =
      bytes64 [0#64, 0#64, 0#64, sfuWitHooks, 1024#64] := by
    simp [bytes64, List.append_assoc]
  rw [h56eq] at s16
  unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem
  simp only [BitVec.add_assoc] at s16 ⊢
  dsimp only [witCbTcBytes]; simp only [List.append_assoc]; fperm s16

private theorem witCbEnv_ok :
    (lkEnvFullMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64)
      (witCbEnvBytes.At sfuWitEnvP) := by
  have h1 := array64_4_cb sfuWitEnvP 0#64 0#64 0#64 0#64
  have h2 := i32_pair_cb (sfuWitEnvP + 32#64) 0#32 0#32
  have h3 := array64_3_cb (sfuWitEnvP + 40#64) 0#64 0#64 0#64
  have s2 := at_append_sep_cb (n1 := 8) (n2 := 24) (by simp [bytesOf_length, Ty.bytes, Ty.size])
    (by simp [bytes64_length]) (by decide) (by decide) h2 h3
  have s1 := at_append_sep_cb (n1 := 32) (n2 := 32) (by simp [bytes64_length])
    (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h1 s2
  unfold lkEnvFullMem lkEnvStructMem; simp only [BitVec.add_assoc] at s1 ⊢
  dsimp only [witCbEnvBytes]; simp only [List.append_assoc]; fperm s1

private theorem witCbHooks_ok :
    lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64
      (witCbHooksBytes.At sfuWitHooks) := by
  have h1 := array64_2_cb sfuWitHooks 0x90000#64 0#64
  have h2 := i32_pair_cb (sfuWitHooks + 16#64) 0#32 1#32
  have h3 := array64_3_cb (sfuWitHooks + 24#64) 0#64 0#64 0#64
  have s2 := at_append_sep_cb (n1 := 8) (n2 := 24) (by simp [bytesOf_length, Ty.bytes, Ty.size])
    (by simp [bytes64_length]) (by decide) (by decide) h2 h3
  have s1 := at_append_sep_cb (n1 := 16) (n2 := 32) (by simp [bytes64_length])
    (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h1 s2
  unfold lkAccelHooksMem; simp only [BitVec.add_assoc] at s1 ⊢
  dsimp only [witCbHooksBytes]; simp only [List.append_assoc]; fperm s1

public section

/-- Empty external environment (`0` mocks, `0` external assumptions!): ALL calls execute strictly
inside our compiled `sfCbWrapperFns` + `438 + 804`-fn TypeChecker! -/
@[expose] def witCbBotAlgEnv : Env := fun _ _ _ _ _ _ _ => False

/-- Non-vacuous Mode-V miss callback on 4-arg accel calls (`False` everywhere else). -/
@[expose] def witCbMissAt90000 : CodeSpecEnv :=
  fun p as bs xs m Q X =>
    as = [i64, i64, i64, i64] ∧ bs = [i64] ∧ sfMissCodeSpecEnv p as bs xs m Q X

/-- Guarded compiled callback environment refining `sfCbFullEnv sfCbWitRo Ψ witCbBotAlgEnv`
uniformly across every indirect-call environment `Ψ` (`0` mocks, `0` external assumptions!). -/
@[expose] def witCbGuardedEnv (G : Sym → (as bs : List Ty) → Tup Val as → Mem 64 → Prop) : Env :=
  fun f as bs xs m Q X =>
    as ≠ [i64, i64, i64, i64] ∧ G f as bs xs m ∧
    ∀ Ψ0 : CodeSpecEnv, sfCbFullEnv sfCbWitRo Ψ0 witCbBotAlgEnv f as bs xs m Q X

/-- Non-vacuous `CodeSpecEnv`: `sfMissCodeSpecEnv` on Mode-V 4-arg accel calls
(`[i64, i64, i64, i64] → [i64]`), `CodeSpecAll`-closed real compiled
`sfCbFullEnv ... witCbBotAlgEnv` on the `5` mapped callback addresses in `sfCbWitRo`,
and `False` everywhere else! -/
@[expose] def witCbRealPsi (G : Sym → (as bs : List Ty) → Tup Val as → Mem 64 → Prop) :
    CodeSpecEnv :=
  fun p as bs xs m Q X =>
    witCbMissAt90000 p as bs xs m Q X ∨
    (as ≠ [i64, i64, i64, i64] ∧ ∃ f, sfCbWitRo.codeAddr f = some p ∧ G f as bs xs m ∧
      ∀ (r : Tup Val bs) (m' : Mem 64),
        (∀ (Ψ0 : CodeSpecEnv) Q',
          sfCbFullEnv sfCbWitRo Ψ0 witCbBotAlgEnv f as bs xs m Q' X → Q' r m') →
        Q r m')

theorem witCbRo_ne_90000 {f : Sym} {p : BitVec 64}
    (hp : sfCbWitRo.codeAddr f = some p) : p ≠ 0x90000#64 := by
  dsimp only [sfCbWitRo] at hp
  by_cases h1 : f = "lk_sf_ad_check"
  · rw [ite_eq_left h1] at hp; injection hp with e; rw [← e]; decide
  · rw [ite_eq_right h1] at hp
    by_cases h2 : f = "lk_sf_ad_ensure_sort"
    · rw [ite_eq_left h2] at hp; injection hp with e; rw [← e]; decide
    · rw [ite_eq_right h2] at hp
      by_cases h3 : f = "lk_sf_ad_is_prop"
      · rw [ite_eq_left h3] at hp; injection hp with e; rw [← e]; decide
      · rw [ite_eq_right h3] at hp
        by_cases h4 : f = "lk_sf_ad_is_def_eq"
        · rw [ite_eq_left h4] at hp; injection hp with e; rw [← e]; decide
        · rw [ite_eq_right h4] at hp
          by_cases h5 : f = "lk_sf_ind_is_def_eq"
          · rw [ite_eq_left h5] at hp; injection hp with e; rw [← e]; decide
          · rw [ite_eq_right h5] at hp; cases hp

theorem witCbRo_inj {f1 f2 : Sym} {p : BitVec 64}
    (h1 : sfCbWitRo.codeAddr f1 = some p) (h2 : sfCbWitRo.codeAddr f2 = some p) : f1 = f2 := by
  have hCases : ∀ f, sfCbWitRo.codeAddr f = some p →
      (f = "lk_sf_ad_check" ∧ p = sfCbWitAddrs.checkFn) ∨
      (f = "lk_sf_ad_ensure_sort" ∧ p = sfCbWitAddrs.ensureSortFn) ∨
      (f = "lk_sf_ad_is_prop" ∧ p = sfCbWitAddrs.isPropFn) ∨
      (f = "lk_sf_ad_is_def_eq" ∧ p = sfCbWitAddrs.isDefEqFn) ∨
      (f = "lk_sf_ind_is_def_eq" ∧ p = 0x91050#64) := by
    intro f hf; dsimp only [sfCbWitRo] at hf
    by_cases c1 : f = "lk_sf_ad_check"
    · rw [ite_eq_left c1] at hf; injection hf with e; exact Or.inl ⟨c1, e.symm⟩
    rw [ite_eq_right c1] at hf
    by_cases c2 : f = "lk_sf_ad_ensure_sort"
    · rw [ite_eq_left c2] at hf; injection hf with e; exact Or.inr (Or.inl ⟨c2, e.symm⟩)
    rw [ite_eq_right c2] at hf
    by_cases c3 : f = "lk_sf_ad_is_prop"
    · rw [ite_eq_left c3] at hf; injection hf with e; exact Or.inr (Or.inr (Or.inl ⟨c3, e.symm⟩))
    rw [ite_eq_right c3] at hf
    by_cases c4 : f = "lk_sf_ad_is_def_eq"
    · rw [ite_eq_left c4] at hf; injection hf with e
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c4, e.symm⟩)))
    rw [ite_eq_right c4] at hf
    by_cases c5 : f = "lk_sf_ind_is_def_eq"
    · rw [ite_eq_left c5] at hf; injection hf with e
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c5, e.symm⟩)))
    rw [ite_eq_right c5] at hf; cases hf
  rcases hCases f1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hCases f2 h2 with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;>
    first | rfl | (simp [sfCbWitAddrs] at hp)

theorem witCbRealPsi_mono (G) : CodeSpecMono (witCbRealPsi G) := by
  intro p as bs xs m Q1 Q2 h himp
  rcases h with ⟨has, hbs, hm⟩ | ⟨hnas, f, hf, hG, hAll⟩
  · left; refine ⟨has, hbs, ?_⟩
    subst hbs; dsimp only [sfMissCodeSpecEnv] at hm ⊢
    simp only [↓reduceDIte] at hm ⊢; exact himp _ _ hm
  · exact Or.inr ⟨hnas, f, hf, hG, fun r m' hS => himp r m' (hAll r m' hS)⟩

theorem witCbRealPsi_all (G) : CodeSpecAll (witCbRealPsi G) := by
  intro ι hne p as bs xs m Qs X hAll
  obtain ⟨i0⟩ := hne
  rcases hAll i0 with ⟨has, hbs, hm0⟩ | ⟨hnas, f0, hf0, hG0, _⟩
  · left; refine ⟨has, hbs, ?_⟩
    subst hbs; dsimp only [sfMissCodeSpecEnv] at hm0 ⊢
    simp only [↓reduceDIte] at hm0 ⊢
    intro i
    rcases hAll i with ⟨_, _, hmi⟩ | ⟨hnas, _⟩
    · simp only [sfMissCodeSpecEnv, ↓reduceDIte] at hmi; exact hmi
    · exact absurd has hnas
  · right; refine ⟨hnas, f0, hf0, hG0, fun r m' hS i => ?_⟩
    rcases hAll i with ⟨has, _, _⟩ | ⟨_, fi, hfi, _, hAi⟩
    · exact absurd has hnas
    · have hfeq : fi = f0 := witCbRo_inj hfi hf0
      subst hfeq; exact hAi r m' hS

theorem witCbRealPsi_conforms (G) :
    CodeSpec.Conforms sfCbWitRo (witCbGuardedEnv G) (witCbRealPsi G) :=
  fun f _ hp _ _ _ _ Q _ ⟨hnas, hG, hAllΨ⟩ =>
    Or.inr ⟨hnas, f, hp, hG, fun _ _ hS => hS (witCbRealPsi G) Q (hAllΨ _)⟩

theorem witCbGuardedEnv_sub_compiled (G) :
    ∀ f as bs xs m Q X, witCbGuardedEnv G f as bs xs m Q X →
      sfCbFullEnv sfCbWitRo (witCbRealPsi G) witCbBotAlgEnv f as bs xs m Q X :=
  fun _ _ _ _ _ _ _ ⟨_, _, hAllΨ⟩ => hAllΨ (witCbRealPsi G)

theorem witCb_malloc120_of_noOom {regs : List RegionEntry} {live : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hNoOom : ¬ MultiMayOom regs 120)
    (hm : (MultiHeapInv sfuWitRt regs live ⋆ F) m) :
    ∃ (tc : BitVec 64) (regs' : List RegionEntry) (m1 : Mem 64),
      tc ≠ 0#64 ∧ tc.toNat % 16 = 0 ∧ live tc = none ∧ SameRegionsGeom regs regs' ∧
      (MultiHeapInv sfuWitRt regs' (live.insert tc 128) ⋆ region tc 128 ⋆ F) m1 := by
  have hSat := c0MultiHeapEnv_sat.right
  have hac120 : allocCap (120#64 : BitVec 64).toNat = 128 := by decide
  obtain ⟨⟨tc, ⟨⟩⟩, m1, htc0, htcAl, hnone, regs', hgeom, hm1⟩ :=
    mheap_run_cb (fn := c0_mheap_malloc) (mem_c0Mheap_cb (by simp [c0_mheap_fns]))
      (has_c0_mheap_malloc hSat (sfuWitRt, 120#64, ()) m
        (fun (p, ()) m1 => p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ live p = none ∧
          ∃ regs', SameRegionsGeom regs regs' ∧
            (MultiHeapInv sfuWitRt regs' (live.insert p 128) ⋆ region p 128 ⋆ F) m1) _
        ⟨regs, live, F, hm, fun p m1 hres => by
          rcases hres with ⟨_, hoom, _⟩ |
              ⟨regs', cap', hgeom, hp0, hpal, _, hcapAc, _, _, _, hnone, hm1⟩
          · exact False.elim (hNoOom hoom)
          · subst hcapAc; rw [hac120] at hm1
            exact ⟨hp0, hpal, hnone, regs', hgeom, hm1⟩⟩)
  exact ⟨tc, regs', m1, htc0, htcAl, hnone, hgeom, hm1⟩

theorem witCb_9reg_state_with_mh :
    ∃ (pStr pNm pLp pSort pPi pMapBuf pIoBuf pPsetBuf : BitVec 64)
      (H : LkHeapMap) (regs : List RegionEntry) (m0 : Mem 64),
      pStr ≠ 0#64 ∧ isTaggedScalar pStr = false ∧
      pNm ≠ 0#64 ∧ isTaggedScalar pNm = false ∧ pNm ≠ pStr ∧
      pLp ≠ 0#64 ∧ isTaggedScalar pLp = false ∧ pLp ≠ pStr ∧ pLp ≠ pNm ∧
      pSort ≠ 0#64 ∧ isTaggedScalar pSort = false ∧ pSort.toNat < 2 ^ 56 ∧
      pSort ≠ pStr ∧ pSort ≠ pNm ∧ pSort ≠ pLp ∧
      pPi ≠ 0#64 ∧ isTaggedScalar pPi = false ∧
      pPi ≠ pStr ∧ pPi ≠ pNm ∧ pPi ≠ pLp ∧ pPi ≠ pSort ∧
      pMapBuf ≠ 0#64 ∧ pMapBuf ≠ pStr ∧ pMapBuf ≠ pNm ∧ pMapBuf ≠ pLp ∧
      pMapBuf ≠ pSort ∧ pMapBuf ≠ pPi ∧
      pIoBuf ≠ 0#64 ∧ pIoBuf ≠ pStr ∧ pIoBuf ≠ pNm ∧ pIoBuf ≠ pLp ∧
      pIoBuf ≠ pSort ∧ pIoBuf ≠ pPi ∧ pIoBuf ≠ pMapBuf ∧
      pPsetBuf ≠ 0#64 ∧ pPsetBuf ≠ pStr ∧ pPsetBuf ≠ pNm ∧ pPsetBuf ≠ pLp ∧
      pPsetBuf ≠ pSort ∧ pPsetBuf ≠ pPi ∧ pPsetBuf ≠ pMapBuf ∧ pPsetBuf ≠ pIoBuf ∧
      ¬ MultiMayOom regs 120 ∧
      H pPi = some (witCbPropPiObj pSort) ∧ H pSort = some witCbSort0Obj ∧
      H pLp = some (witCbLpObj pNm) ∧ H pNm = some (witCbNmObj pStr) ∧ H pStr = some witCbStrObj ∧
      (∀ q o, H q = some o →
        (q = pPi ∧ o = witCbPropPiObj pSort) ∨ (q = pSort ∧ o = witCbSort0Obj) ∨
        (q = pLp ∧ o = witCbLpObj pNm) ∨ (q = pNm ∧ o = witCbNmObj pStr) ∨
        (q = pStr ∧ o = witCbStrObj)) ∧
      LkHeapWf H ∧
      (∃ Rd, (cell64 (sfuWitRt + 1568#64) 0#64 ⋆ Rd) m0) ∧
      (∃ live0 Rmh, (MultiHeapInv sfuWitRt regs live0 ⋆ Rmh) m0) ∧
      (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
         (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128) ⋆
       lkEnvFullMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
       lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
         sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
         sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
       cell (t := i32) sfCbWitErr 0#32 ⋆
       lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
         0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
       (witCbInitCaches pMapBuf pIoBuf pPsetBuf).mem sfuWitSt ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64) m0 := by
  obtain ⟨pStr, pNm, pLp, pSort, pPi, pMapBuf, pIoBuf, pPsetBuf, regs, mRaw,
    hS0, hSal, hSns, hN0, hNal, hNns, hNS, hL0, hLal, hLns, hLS, hLN,
    hE0, hEal, hEns, hELt, hES, hEN, hEL, hP0, hPal, hPns, hPS, hPN, hPL, hPE,
    hM0, _, hMS, hMN, hML, hME, hMP, hI0, _, hIS, hIN, hIL, hIE, hIP, hIM,
    hQ0, _, hQS, hQN, hQL, hQE, hQP, hQM, hQI, hNoOom, hmRaw⟩ :=
    wit_cb_9reg_8blocks
  dsimp only at hmRaw
  let live8 :=
    (((((((AllocMap.empty.insert pStr 48).insert pNm 32).insert pLp 32).insert pSort 32).insert
      pPi 48).insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128
  let buf3 : AllocMap :=
    ((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128
  let H : LkHeapMap :=
    ((((LkHeapMap.empty.insert pStr witCbStrObj).insert pNm (witCbNmObj pStr)).insert
      pLp (witCbLpObj pNm)).insert pSort witCbSort0Obj).insert pPi (witCbPropPiObj pSort)
  obtain ⟨⟨mS, hSm, hSreg⟩, ⟨mN, hNm, hNreg⟩, ⟨mL, hLm, hLreg⟩,
      ⟨mE, hEm, hEreg⟩, ⟨mP, hPm, hPreg⟩⟩ :=
    witCb_obj_mems pStr pNm pLp pSort pPi
  obtain ⟨mCtx, hCtxm, hCtxReg⟩ := witCb_ctx_mem
  obtain ⟨mOps, hOpsm, hOpsReg⟩ := witCb_ops_mem
  obtain ⟨mMap, hMapm, hMapReg⟩ := witCb_mapBuf_mem pMapBuf hM0
  obtain ⟨mIo, hIom, hIoReg⟩ := witCb_mapBuf_mem pIoBuf hI0
  obtain ⟨mPset, hPsetm, hPsetReg⟩ := witCb_psetBuf_mem pPsetBuf hQ0
  have hErr4 : cell (t := i32) sfCbWitErr 0#32 ((scalarToBytes i32 0#32).At sfCbWitErr) ∧
      region sfCbWitErr 4 ((scalarToBytes i32 0#32).At sfCbWitErr) :=
    ⟨rfl, ⟨scalarToBytes i32 0#32, scalarToBytes_length i32 0#32, rfl⟩⟩
  obtain ⟨m1, hm1⟩ := region_replace_cb (by fperm hmRaw) mS hSm hSreg
  obtain ⟨m2, hm2⟩ := region_replace_cb (by fperm hm1) mN hNm hNreg
  obtain ⟨m3, hm3⟩ := region_replace_cb (by fperm hm2) mL hLm hLreg
  obtain ⟨m4, hm4⟩ := region_replace_cb (by fperm hm3) mE hEm hEreg
  obtain ⟨m5, hm5⟩ := region_replace_cb (by fperm hm4) mP hPm hPreg
  obtain ⟨m6, hm6⟩ := region_replace_cb (by fperm hm5) mCtx hCtxm hCtxReg
  obtain ⟨m7, hm7⟩ := region_replace_cb (by fperm hm6) mOps hOpsm hOpsReg
  obtain ⟨m7b, hm7b⟩ := region_replace_cb (by fperm hm7) mMap hMapm hMapReg
  obtain ⟨m7b2, hm7b2⟩ := region_replace_cb (by fperm hm7b) mIo hIom hIoReg
  obtain ⟨m7c, hm7c⟩ := region_replace_cb (by fperm hm7b2) mPset hPsetm hPsetReg
  obtain ⟨m7d, hm7d⟩ := region_replace_cb (by fperm hm7c) ((scalarToBytes i32 0#32).At sfCbWitErr)
    hErr4.1 hErr4.2
  let rm5 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 5, liveMpzLimbs := 0, oomDrops := 0 }
  let metaBytes5 : List UInt8 := bytes64 [0#64, 0#64, 0#64, 5#64, 0#64, 0#64]
  let tail496 : List UInt8 :=
    metaBytes5 ++ witCbStBytes pMapBuf pIoBuf pPsetBuf ++ witCbTcBytes ++
      witCbEnvBytes ++ witCbHooksBytes
  have hMeta5 : lkRtMetaMem sfuWitRt rm5 (metaBytes5.At (sfuWitRt + 1552#64)) := by
    unfold lkRtMetaMem; dsimp only [rm5, metaBytes5]
    have h := array64_6_cb (sfuWitRt + 1552#64) 0#64 0#64 0#64 5#64 0#64 0#64
    simp only [BitVec.add_assoc] at h ⊢; fperm h
  have hLenSt : (witCbStBytes pMapBuf pIoBuf pPsetBuf).length = 216 := by
    simp [witCbStBytes, bytes64_length]
  have hLenTc : witCbTcBytes.length = 120 := by
    simp [witCbTcBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have hLenEnv : witCbEnvBytes.length = 64 := by
    simp [witCbEnvBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have hLenHk : witCbHooksBytes.length = 48 := by
    simp [witCbHooksBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have h45 := at_append_sep_cb (n1 := 64) (n2 := 48) hLenEnv hLenHk (by decide) (by decide)
    witCbEnv_ok witCbHooks_ok
  have h345 := at_append_sep_cb (n1 := 120) (n2 := 112) hLenTc
    (by rw [List.length_append, hLenEnv, hLenHk]) (by decide) (by decide) witCbTc_ok h45
  have h2345 := at_append_sep_cb (n1 := 216) (n2 := 232) hLenSt
    (by rw [List.length_append, List.length_append, hLenTc, hLenEnv, hLenHk])
    (by decide) (by decide) (witCbSt_ok pMapBuf pIoBuf pPsetBuf) h345
  have h12345 := at_append_sep_cb (n1 := 48) (n2 := 448) (by simp [metaBytes5, bytes64_length])
    (by rw [List.length_append, List.length_append, List.length_append, hLenSt, hLenTc, hLenEnv,
      hLenHk]) (by decide) (by decide) hMeta5 h2345
  have hlen496 : tail496.length = 496 := by
    simp [tail496, metaBytes5, bytes64_length, hLenSt, hLenTc, hLenEnv, hLenHk]
  obtain ⟨m8, hm8⟩ := region_replace_cb (by fperm hm7d) (tail496.At (sfuWitRt + 1552#64))
    (by dsimp only [tail496]; simp only [List.append_assoc]; fperm h12345 :
      (lkRtMetaMem sfuWitRt rm5 ⋆ cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
       lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
       lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
       sfuWitEmptyMap.mem (sfuWitSt + 88#64) ⋆
       sfuWitEmptyMap.mem (sfuWitSt + 112#64) ⋆ sfuWitEmptyMap.mem (sfuWitSt + 136#64) ⋆
       lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
       sfuWitEmptyPset.mem (sfuWitSt + 184#64) ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
         0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
       lkEnvFullMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
       lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64) _)
    ⟨tail496, hlen496, rfl⟩
  have hng16 : lkNameGenMem (sfuWitSt + 24#64) pNm 0#64
      ((bytes64 [pNm, 0#64]).At (sfuWitSt + 24#64)) := by
    unfold lkNameGenMem; have h := array64_2_cb (sfuWitSt + 24#64) pNm 0#64
    rwa [show sfuWitSt + 24#64 + 8#64 = sfuWitSt + 32#64 by decide] at h
  obtain ⟨m0, hm0⟩ := region_replace_cb (by fperm hm8) ((bytes64 [pNm, 0#64]).At (sfuWitSt + 24#64))
    hng16 ⟨bytes64 [pNm, 0#64], by simp [bytes64_length], rfl⟩
  have hDel0 : ∃ Rd, (cell64 (sfuWitRt + 1568#64) 0#64 ⋆ Rd) m0 := by
    unfold lkRtMetaMem at hm0; dsimp only [rm5] at hm0
    exact ⟨_, by fperm hm0⟩
  have hH_pPi : H pPi = some (witCbPropPiObj pSort) := by simp [H, LkHeapMap.insert]
  have hH_pSort : H pSort = some witCbSort0Obj := by simp [H, LkHeapMap.insert, Ne.symm hPE]
  have hH_pLp : H pLp = some (witCbLpObj pNm) := by
    simp [H, LkHeapMap.insert, Ne.symm hPL, Ne.symm hEL]
  have hH_pNm : H pNm = some (witCbNmObj pStr) := by
    simp [H, LkHeapMap.insert, Ne.symm hPN, Ne.symm hEN, Ne.symm hLN]
  have hH_pStr : H pStr = some witCbStrObj := by
    simp [H, LkHeapMap.insert, Ne.symm hPS, Ne.symm hES, Ne.symm hLS, Ne.symm hNS]
  have hH_cases : ∀ q o, H q = some o →
      (q = pPi ∧ o = witCbPropPiObj pSort) ∨ (q = pSort ∧ o = witCbSort0Obj) ∨
      (q = pLp ∧ o = witCbLpObj pNm) ∨ (q = pNm ∧ o = witCbNmObj pStr) ∨
      (q = pStr ∧ o = witCbStrObj) := by
    intro q o hq
    by_cases h1 : q = pPi; · subst h1; rw [hH_pPi] at hq; cases hq; exact Or.inl ⟨rfl, rfl⟩
    by_cases h2 : q = pSort
    · subst h2; rw [hH_pSort] at hq; cases hq; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    by_cases h3 : q = pLp
    · subst h3; rw [hH_pLp] at hq; cases hq; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    by_cases h4 : q = pNm
    · subst h4; rw [hH_pNm] at hq; cases hq; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    by_cases h5 : q = pStr
    · subst h5; rw [hH_pStr] at hq; cases hq; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    simp [H, LkHeapMap.insert, LkHeapMap.empty, h1, h2, h3, h4, h5] at hq
  have hwfH : LkHeapWf H := fun q o hq => by
    rcases hH_cases q o hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨hP0, hPns⟩
    · exact ⟨hE0, hEns⟩
    · exact ⟨hL0, hLns⟩
    · exact ⟨hN0, hNns⟩
    · exact ⟨hS0, hSns⟩
  let addrs : List (BitVec 64) := [pStr, pNm, pLp, pSort, pPi]
  have hnd : addrs.Nodup := by
    simp [addrs, Ne.symm hNS, Ne.symm hLS, Ne.symm hES, Ne.symm hPS,
      Ne.symm hLN, Ne.symm hEN, Ne.symm hPN, Ne.symm hEL, Ne.symm hPL, Ne.symm hPE]
  have hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs := fun q => by
    constructor
    · rintro ⟨o, ho⟩
      rcases hH_cases q o ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        simp [addrs]
    · intro hq; simp only [addrs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, hH_pStr⟩
      · exact ⟨_, hH_pNm⟩
      · exact ⟨_, hH_pLp⟩
      · exact ⟨_, hH_pSort⟩
      · exact ⟨_, hH_pPi⟩
  have hscNm : (scalarToBytes i64 (LkName.str .anonymous [117]).hash).length = 8 :=
    scalarToBytes_length i64 _
  have hscSort : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 :=
    scalarToBytes_length i64 _
  have hscPi : (scalarToBytes i64 sfAsmPropPiExpr.data).length = 8 :=
    scalarToBytes_length i64 _
  have hObjsEq : (witCbStrObj.atPtr pStr ⋆ (witCbNmObj pStr).atPtr pNm ⋆
      (witCbLpObj pNm).atPtr pLp ⋆ witCbSort0Obj.atPtr pSort ⋆
      (witCbPropPiObj pSort).atPtr pPi) = lkHeapObjsMem H addrs := by
    simp only [addrs, lkHeapObjsMem, hH_pStr, hH_pNm, hH_pLp, hH_pSort, hH_pPi, sep_emp]; ac_rfl
  have hCsMem : (lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      sfuWitEmptyMap.mem (sfuWitSt + 88#64) ⋆
      sfuWitEmptyMap.mem (sfuWitSt + 112#64) ⋆ sfuWitEmptyMap.mem (sfuWitSt + 136#64) ⋆
      lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
      lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
      sfuWitEmptyPset.mem (sfuWitSt + 184#64)) =
      (witCbInitCaches pMapBuf pIoBuf pPsetBuf).mem sfuWitSt := by
    unfold witCbInitCaches SfTcCaches.mem; dsimp only [witCbInitMap, witCbInitPset]
    unfold SfMapState.mem SfPsetState.mem; dsimp only; ac_rfl
  have hCorePack : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty buf3 ⋆
      lkEnvFullMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
      lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
        sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
        sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
      cell (t := i32) sfCbWitErr 0#32 ⋆
      lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
        0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
      (witCbInitCaches pMapBuf pIoBuf pPsetBuf).mem sfuWitSt ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64) m0 := by
    let Tail : Mem 64 → Prop :=
      lkEnvFullMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
      lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
        sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
        sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
      cell (t := i32) sfCbWitErr 0#32 ⋆
      lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
        0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
      (witCbInitCaches pMapBuf pIoBuf pPsetBuf).mem sfuWitSt ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64
    have hP0_emp : (LkPersistMem LkPersistMap.empty ⋆
        (lkHeapObjsMem LkHeapMap.empty [] ⋆ lkDelStackMem rm5 [] [] 0 ⋆
          (MultiHeapInv sfuWitRt regs live8 ⋆ lkRtMetaMem sfuWitRt rm5 ⋆ lkHeapObjsMem H addrs ⋆
            Tail))) m0 := by
      refine sep_mono (P := emp) (fun m' hm' => ⟨[], List.nodup_nil,
        fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by cases h)⟩,
        (fun _ _ h => by cases h), hm'⟩) ?_
      rw [sep_comm emp, sep_emp]
      dsimp only [lkHeapObjsMem]; rw [sep_comm emp, sep_emp]
      dsimp only [lkDelStackMem, rm5]; rw [ite_eq_left rfl, sep_comm emp, sep_emp]
      rw [← hObjsEq]; dsimp only [Tail]; rw [← hCsMem]; fperm hm0
    have hExtraLive : ∀ q c, buf3 q = some c → live8 q = some c := by
      intro q c hq
      by_cases h1 : q = pPsetBuf
      · subst h1; simp [buf3] at hq; subst hq; simp [live8]
      · by_cases h2 : q = pIoBuf
        · subst h2; simp [buf3, AllocMap.insert, Ne.symm hQI] at hq; subst hq
          simp [live8, AllocMap.insert, Ne.symm hQI]
        · by_cases h3 : q = pMapBuf
          · subst h3; simp [buf3, AllocMap.insert, Ne.symm hQM, Ne.symm hIM] at hq; subst hq
            simp [live8, AllocMap.insert, Ne.symm hQM, Ne.symm hIM]
          · simp [buf3, AllocMap.insert, AllocMap.empty, h1, h2, h3] at hq
    have hObjWf : ∀ q o, H q = some o ∨ LkHeapMap.empty q = some o →
        q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
        live8 q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
        ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
          mpD ≠ 0#64 ∧ mpD ≠ q ∧ live8 mpD = some lcap := by
      intro q o hqo
      rcases hqo with hq | hq
      · rcases hH_cases q o hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hP0, hPns, hPal, by simp [witCbPropPiObj],
            by simp [witCbPropPiObj, live8, AllocMap.insert, Ne.symm hMP, Ne.symm hIP, Ne.symm hQP],
            ⟨by dsimp only [witCbPropPiObj]; decide, by simp [witCbPropPiObj],
              by simp only [List.length_cons, List.length_nil]; decide,
              by simp only [witCbPropPiObj, List.length_cons, List.length_nil, List.length_append,
                hscPi]; decide, by dsimp only [witCbPropPiObj]; decide⟩,
            fun _ _ h => by cases h⟩
        · exact ⟨hE0, hEns, hEal, by decide,
            by simp [witCbSort0Obj, live8, AllocMap.insert, Ne.symm hPE, Ne.symm hME, Ne.symm hIE,
              Ne.symm hQE],
            ⟨by decide, by decide, by decide,
              by simp only [witCbSort0Obj, List.length_cons, List.length_nil, hscSort]; decide,
              by decide⟩,
            fun _ _ h => by cases h⟩
        · exact ⟨hL0, hLns, hLal, by simp [witCbLpObj],
            by simp [witCbLpObj, live8, AllocMap.insert, Ne.symm hPL, Ne.symm hEL, Ne.symm hML,
              Ne.symm hIL, Ne.symm hQL],
            ⟨by dsimp only [witCbLpObj]; decide, by simp [witCbLpObj],
              by simp only [List.length_cons, List.length_nil]; decide, by simp [witCbLpObj],
              by dsimp only [witCbLpObj]; decide⟩,
            fun _ _ h => by cases h⟩
        · exact ⟨hN0, hNns, hNal, by simp [witCbNmObj],
            by simp [witCbNmObj, live8, AllocMap.insert, Ne.symm hPN, Ne.symm hEN, Ne.symm hLN,
              Ne.symm hMN, Ne.symm hIN, Ne.symm hQN],
            ⟨by dsimp only [witCbNmObj]; decide, by simp [witCbNmObj],
              by simp only [List.length_cons, List.length_nil]; decide,
              by simp only [witCbNmObj, List.length_cons, List.length_nil, hscNm]; decide,
              by dsimp only [witCbNmObj]; decide⟩,
            fun _ _ h => by cases h⟩
        · exact ⟨hS0, hSns, hSal, by decide,
            by simp [witCbStrObj, live8, AllocMap.insert, Ne.symm hPS, Ne.symm hES, Ne.symm hLS,
              Ne.symm hNS, Ne.symm hMS, Ne.symm hIS, Ne.symm hQS],
            ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
            fun _ _ h => by cases h⟩
      · cases hq
    have hLiveDom : ∀ q, (∃ c, live8 q = some c) ↔
        q ∈ addrs ∨ q ∈ ([] : List (BitVec 64)) ∨ (0 < rm5.delCap ∧ q = rm5.delStack) ∨
        (∃ c, buf3 q = some c) ∨
        (∃ p0 o0 lcap, (H p0 = some o0 ∨ LkHeapMap.empty p0 = some o0) ∧
          o0.pay.mpzBuf? = some (q, lcap)) := by
      intro q; constructor
      · rintro ⟨c, hc⟩
        by_cases h0 : q = pPsetBuf
        · subst h0; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨128, by simp [buf3]⟩)))
        by_cases h0i : q = pIoBuf
        · subst h0i
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨96, by simp [buf3, AllocMap.insert, Ne.symm hQI]⟩)))
        by_cases h0b : q = pMapBuf
        · subst h0b
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨96,
            by simp [buf3, AllocMap.insert, Ne.symm hQM, Ne.symm hIM]⟩)))
        by_cases h1 : q = pPi; · subst h1; exact Or.inl (by simp [addrs])
        by_cases h2 : q = pSort; · subst h2; exact Or.inl (by simp [addrs])
        by_cases h3 : q = pLp; · subst h3; exact Or.inl (by simp [addrs])
        by_cases h4 : q = pNm; · subst h4; exact Or.inl (by simp [addrs])
        by_cases h5 : q = pStr; · subst h5; exact Or.inl (by simp [addrs])
        simp [live8, AllocMap.insert, AllocMap.empty, h0, h0i, h0b, h1, h2, h3, h4, h5] at hc
      · rintro (hqA | hq | ⟨h0, _⟩ | ⟨c, h⟩ | ⟨_, _, _, ho, hmp⟩)
        · simp only [addrs, List.mem_cons, List.not_mem_nil, or_false] at hqA
          rcases hqA with rfl | rfl | rfl | rfl | rfl
          · exact ⟨48, by simp [live8, AllocMap.insert, Ne.symm hPS, Ne.symm hES, Ne.symm hLS,
              Ne.symm hNS, Ne.symm hMS, Ne.symm hIS, Ne.symm hQS]⟩
          · exact ⟨32, by simp [live8, AllocMap.insert, Ne.symm hPN, Ne.symm hEN, Ne.symm hLN,
              Ne.symm hMN, Ne.symm hIN, Ne.symm hQN]⟩
          · exact ⟨32, by simp [live8, AllocMap.insert, Ne.symm hPL, Ne.symm hEL, Ne.symm hML,
              Ne.symm hIL, Ne.symm hQL]⟩
          · exact ⟨32, by simp [live8, AllocMap.insert, Ne.symm hPE, Ne.symm hME, Ne.symm hIE,
              Ne.symm hQE]⟩
          · exact ⟨48, by simp [live8, AllocMap.insert, Ne.symm hMP, Ne.symm hIP, Ne.symm hQP]⟩
        · cases hq
        · cases h0
        · exact ⟨c, hExtraLive q c h⟩
        · rcases ho with ho | ho
          · rcases hH_cases _ _ ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
              simp [witCbPropPiObj, witCbSort0Obj, witCbLpObj, witCbNmObj, witCbStrObj,
                LkObjPayload.mpzBuf?] at hmp
          · cases ho
    have hCore : (LkZoneCoreInv sfuWitRt H [] LkHeapMap.empty 0 buf3 0 ⋆
        (LkPersistMem LkPersistMap.empty ⋆ Tail)) m0 := by
      refine sep_mono (P := MultiHeapInv sfuWitRt regs live8 ⋆ lkRtMetaMem sfuWitRt rm5 ⋆
          lkHeapObjsMem H addrs ⋆ lkDelStackMem rm5 [] [] 0 ⋆ lkHeapObjsMem LkHeapMap.empty [])
        (fun mC hmC => ⟨regs, live8, rm5, addrs, [], 0, hnd, List.nodup_nil,
          fun _ => Or.inr rfl, hdom,
          fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by cases h)⟩,
          rfl, Nat.zero_le _, Nat.zero_le _, rfl, fun _ => ⟨rfl, rfl, rfl⟩,
          (fun h => by cases h), hExtraLive, hObjWf, hLiveDom, by fperm hmC⟩) (by fperm hP0_emp)
    have hExt : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty buf3 ⋆ Tail) m0 :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hCore⟩
    dsimp only [Tail] at hExt; fperm hExt
  exact ⟨pStr, pNm, pLp, pSort, pPi, pMapBuf, pIoBuf, pPsetBuf, H, regs, m0,
    hS0, hSns, hN0, hNns, hNS, hL0, hLns, hLS, hLN, hE0, hEns, hELt, hES, hEN, hEL,
    hP0, hPns, hPS, hPN, hPL, hPE, hM0, hMS, hMN, hML, hME, hMP,
    hI0, hIS, hIN, hIL, hIE, hIP, hIM,
    hQ0, hQS, hQN, hQL, hQE, hQP, hQM, hQI, hNoOom, hH_pPi, hH_pSort, hH_pLp,
    hH_pNm, hH_pStr, hH_cases, hwfH, hDel0, ⟨live8, _, by fperm hm0⟩, hCorePack⟩

theorem witCb_9reg_state :
    ∃ (pStr pNm pLp pSort pPi pMapBuf pIoBuf pPsetBuf : BitVec 64)
      (H : LkHeapMap) (regs : List RegionEntry) (m0 : Mem 64),
      pStr ≠ 0#64 ∧ isTaggedScalar pStr = false ∧
      pNm ≠ 0#64 ∧ isTaggedScalar pNm = false ∧ pNm ≠ pStr ∧
      pLp ≠ 0#64 ∧ isTaggedScalar pLp = false ∧ pLp ≠ pStr ∧ pLp ≠ pNm ∧
      pSort ≠ 0#64 ∧ isTaggedScalar pSort = false ∧ pSort.toNat < 2 ^ 56 ∧
      pSort ≠ pStr ∧ pSort ≠ pNm ∧ pSort ≠ pLp ∧
      pPi ≠ 0#64 ∧ isTaggedScalar pPi = false ∧
      pPi ≠ pStr ∧ pPi ≠ pNm ∧ pPi ≠ pLp ∧ pPi ≠ pSort ∧
      pMapBuf ≠ 0#64 ∧ pMapBuf ≠ pStr ∧ pMapBuf ≠ pNm ∧ pMapBuf ≠ pLp ∧
      pMapBuf ≠ pSort ∧ pMapBuf ≠ pPi ∧
      pIoBuf ≠ 0#64 ∧ pIoBuf ≠ pStr ∧ pIoBuf ≠ pNm ∧ pIoBuf ≠ pLp ∧
      pIoBuf ≠ pSort ∧ pIoBuf ≠ pPi ∧ pIoBuf ≠ pMapBuf ∧
      pPsetBuf ≠ 0#64 ∧ pPsetBuf ≠ pStr ∧ pPsetBuf ≠ pNm ∧ pPsetBuf ≠ pLp ∧
      pPsetBuf ≠ pSort ∧ pPsetBuf ≠ pPi ∧ pPsetBuf ≠ pMapBuf ∧ pPsetBuf ≠ pIoBuf ∧
      ¬ MultiMayOom regs 120 ∧
      H pPi = some (witCbPropPiObj pSort) ∧ H pSort = some witCbSort0Obj ∧
      H pLp = some (witCbLpObj pNm) ∧ H pNm = some (witCbNmObj pStr) ∧ H pStr = some witCbStrObj ∧
      (∀ q o, H q = some o →
        (q = pPi ∧ o = witCbPropPiObj pSort) ∨ (q = pSort ∧ o = witCbSort0Obj) ∨
        (q = pLp ∧ o = witCbLpObj pNm) ∨ (q = pNm ∧ o = witCbNmObj pStr) ∨
        (q = pStr ∧ o = witCbStrObj)) ∧
      LkHeapWf H ∧
      (∃ Rd, (cell64 (sfuWitRt + 1568#64) 0#64 ⋆ Rd) m0) ∧
      (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
         (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128) ⋆
       lkEnvFullMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
       lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
         sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
         sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
       cell (t := i32) sfCbWitErr 0#32 ⋆
       lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
         0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
       (witCbInitCaches pMapBuf pIoBuf pPsetBuf).mem sfuWitSt ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64) m0 := by
  obtain ⟨pStr, pNm, pLp, pSort, pPi, pMapBuf, pIoBuf, pPsetBuf, H, regs, m0,
    hS0, hSns, hN0, hNns, hNS, hL0, hLns, hLS, hLN, hE0, hEns, hELt, hES, hEN, hEL,
    hP0, hPns, hPS, hPN, hPL, hPE, hM0, hMS, hMN, hML, hME, hMP,
    hI0, hIS, hIN, hIL, hIE, hIP, hIM,
    hQ0, hQS, hQN, hQL, hQE, hQP, hQM, hQI, hNoOom, hH_pPi, hH_pSort, hH_pLp,
    hH_pNm, hH_pStr, hH_cases, hwfH, hDel0, _, hCorePack⟩ := witCb_9reg_state_with_mh
  exact ⟨pStr, pNm, pLp, pSort, pPi, pMapBuf, pIoBuf, pPsetBuf, H, regs, m0,
    hS0, hSns, hN0, hNns, hNS, hL0, hLns, hLS, hLN, hE0, hEns, hELt, hES, hEN, hEL,
    hP0, hPns, hPS, hPN, hPL, hPE, hM0, hMS, hMN, hML, hME, hMP,
    hI0, hIS, hIN, hIL, hIE, hIP, hIM,
    hQ0, hQS, hQN, hQL, hQE, hQP, hQM, hQI, hNoOom, hH_pPi, hH_pSort, hH_pLp,
    hH_pNm, hH_pStr, hH_cases, hwfH, hDel0, hCorePack⟩

private theorem witCb_hdr_atPtr_eq_cell64 (p : BitVec 64) (h : LeanObjHdr) :
    LeanObjHdr.bytesRep.atPtr p h = cell64 p h.toWord := rfl

private theorem witCb_hdr_eq_of_toWord {h1 h2 : LeanObjHdr} (heq : h1.toWord = h2.toWord) :
    h1 = h2 := by
  rw [← LeanObjHdr.fromWord_toWord h1, ← LeanObjHdr.fromWord_toWord h2, heq]

private theorem witCb_hdr_of_word_safe {hdr : LeanObjHdr} {w : BitVec 64}
    (heq : hdr.toWord = w) (hw : w = 0#64 ∨ w.toNat < 2 ^ 56) (hrc : hdr.rc ≠ 0#32) :
    hdr.tag.toNat ≤ lkMaxCtorTag := by
  rcases hw with rfl | hlt
  · have hlow := leanObjHdr_toWord_low32 hdr
    rw [heq] at hlow
    have h0 : hdr.rc.toNat = 0 := by
      have h1 := congrArg BitVec.toNat hlow; simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
        Nat.zero_mod, Nat.zero_and, BitVec.toNat_setWidth] at h1
      have hlt32 := hdr.rc.isLt; rw [Nat.mod_eq_of_lt (by omega)] at h1; exact h1.symm
    exact absurd (BitVec.eq_of_toNat_eq h0) hrc
  · have htg := leanObjHdr_toWord_tag hdr
    rw [heq] at htg
    have hsh : (w >>> (56 : Nat)) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hlt
    rw [hsh] at htg
    have h0 : hdr.tag.toNat = 0 := by
      have h1 := congrArg BitVec.toNat htg; simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
        Nat.zero_mod, Nat.zero_and, BitVec.toNat_setWidth] at h1
      have hlt8 := hdr.tag.isLt; rw [Nat.mod_eq_of_lt (by omega)] at h1; exact h1.symm
    rw [h0]; decide

theorem witCb_extraLive_pinSafe_3buf {H : LkHeapMap} {pMapBuf pIoBuf pPsetBuf : BitVec 64}
    {wM wI wP : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hwM : wM = 0#64 ∨ wM.toNat < 2 ^ 56) (hwI : wI = 0#64 ∨ wI.toNat < 2 ^ 56)
    (hwP : wP = 0#64 ∨ wP.toNat < 2 ^ 56)
    (hNoMpz : ∀ q o, H q = some o → o.pay.mpzBuf? = none)
    (hZone : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
      (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128) ⋆ F) m)
    (hCellM : ∃ RM, (cell64 pMapBuf wM ⋆ RM) m)
    (hCellI : ∃ RI, (cell64 pIoBuf wI ⋆ RI) m)
    (hCellP : ∃ RP, (cell64 pPsetBuf wP ⋆ RP) m) :
    ∀ regs1 live1 rm1 R1, rm1.delCap < 2 ^ 64 →
      (MultiHeapInv sfuWitRt regs1 live1 ⋆ lkRtMetaMem sfuWitRt rm1 ⋆ R1) m →
      ExtraLivePinSafe sfuWitRt H rm1 live1 m := by
  intro regs1 live1 rm1 R1 hcapLt hm1
  rcases sep_pure_l.mp hZone with ⟨_, h1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm h1 :
    (LkZoneCoreInv sfuWitRt H [] LkHeapMap.empty 0
      (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128) 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  obtain ⟨_, hMH0, _⟩ := sep_tighten_r (by
    dsimp only [Runtime.ProofsLeanObjDec.LkZoneCoreData.mem] at hmW; fperm hmW :
    (MultiHeapInv sfuWitRt w.regs w.live ⋆ _) m)
  obtain ⟨_, hMH1, _⟩ := sep_tighten_r (by fperm hm1 : (MultiHeapInv sfuWitRt regs1 live1 ⋆ _) m)
  obtain ⟨_, rfl, _⟩ := multiHeapInv_det_split hMH1 hMH0
  refine ⟨fun q c hEx hdr _ _ _ hHdr hrc => ?_, fun p o _ _ hp hmp => by
      rw [hNoMpz p o hp] at hmp; cases hmp⟩
  rcases (w.liveDom q).mp ⟨c, hEx.1⟩ with hqA | hqN | hdel | ⟨c', hex⟩ | ⟨p0, o0, _, hmp⟩
  · obtain ⟨o, ho⟩ := (w.domH q).mpr hqA; rw [hEx.2.1] at ho; cases ho
  · cases hqN
  · exfalso
    obtain ⟨Rrm0, hrm0⟩ : ∃ R, (lkRtMetaMem sfuWitRt w.rm ⋆ R) m :=
      ⟨_, by dsimp only [Runtime.ProofsLeanObjDec.LkZoneCoreData.mem] at hmW; fperm hmW⟩
    have hdsEq : w.rm.delStack = rm1.delStack := by
      unfold lkRtMetaMem at hrm0 hm1
      exact Option.some.inj ((loadVal_cell64 (a := sfuWitRt + 1552#64) (by fperm hrm0)).symm.trans
        (loadVal_cell64 (a := sfuWitRt + 1552#64) (by fperm hm1)))
    have hdcEq : w.rm.delCap = rm1.delCap := by
      unfold lkRtMetaMem at hrm0 hm1
      have hbv := Option.some.inj
        ((loadVal_cell64 (a := sfuWitRt + 1568#64) (by fperm hrm0)).symm.trans
         (loadVal_cell64 (a := sfuWitRt + 1568#64) (by fperm hm1)))
      have hwlt : w.rm.delCap < 2 ^ 64 := by
        have h1 := (w.capPos hdel.1).2.2.1; have h2 := (w.capPos hdel.1).2.2.2.1; omega
      have := congrArg BitVec.toNat hbv
      simpa [Nat.mod_eq_of_lt hwlt, Nat.mod_eq_of_lt hcapLt] using this
    exact hEx.2.2.1 (hdcEq ▸ hdel.1) (hdel.2.trans hdsEq)
  · obtain ⟨Rhdr, hHdrC⟩ : ∃ R, (cell64 q hdr.toWord ⋆ R) m := by
      rw [witCb_hdr_atPtr_eq_cell64] at hHdr; exact ⟨_, by fperm hHdr⟩
    by_cases hqP : q = pPsetBuf
    · subst hqP; obtain ⟨RP, hRP⟩ := hCellP
      have heq : hdr.toWord = wP :=
        Option.some.inj ((loadVal_cell64 hHdrC).symm.trans (loadVal_cell64 hRP))
      exact Or.inl (witCb_hdr_of_word_safe heq hwP hrc)
    · by_cases hqI : q = pIoBuf
      · subst hqI; obtain ⟨RI, hRI⟩ := hCellI
        have heq : hdr.toWord = wI :=
          Option.some.inj ((loadVal_cell64 hHdrC).symm.trans (loadVal_cell64 hRI))
        exact Or.inl (witCb_hdr_of_word_safe heq hwI hrc)
      · by_cases hqM : q = pMapBuf
        · subst hqM; obtain ⟨RM, hRM⟩ := hCellM
          have heq : hdr.toWord = wM :=
            Option.some.inj ((loadVal_cell64 hHdrC).symm.trans (loadVal_cell64 hRM))
          exact Or.inl (witCb_hdr_of_word_safe heq hwM hrc)
        · simp [AllocMap.insert, AllocMap.empty, hqP, hqI, hqM] at hex
  · exfalso
    rcases hmp.1 with hmp1 | hmp1
    · rw [hNoMpz p0 o0 hmp1] at hmp; cases hmp.2
    · cases hmp1

theorem witCb_initCaches_wf {pMapBuf pIoBuf pPsetBuf : BitVec 64} {H' : LkHeapMap} {v : Nat → Nat}
    (hM0 : pMapBuf ≠ 0#64) (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64) :
    SfUnifiedCachesWf (fun k => k ≤ 8) VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False)
      lkEnvEmpty [] v (fun _ => none) H' (fun _ => 0)
      (witCbInitCaches pMapBuf pIoBuf pPsetBuf) := by
  have hMapW : ∀ (pB : BitVec 64), pB ≠ 0#64 → (witCbInitMap pB).Wf := fun pB hB0 =>
    ⟨by dsimp only [witCbInitMap]; decide,
     ⟨fun h => absurd h hB0, fun h => by cases h⟩, fun h => absurd h hB0,
     fun _ => ⟨by simp [witCbInitMap], by dsimp only [witCbInitMap]; decide,
       by simp [witCbInitMap, lkExprMapCountUsed, LkExprMapEntryVal.empty],
       by dsimp only [witCbInitMap]; decide, by dsimp only [witCbInitMap]; decide,
       by dsimp only [witCbInitMap]; decide⟩⟩
  have hMap01 : ∀ pB, SfMapState01 (witCbInitMap pB).es := fun pB e he => by
    simp [witCbInitMap, LkExprMapEntryVal.empty] at he; subst he; exact Or.inl rfl
  have hMapNo1 : ∀ pB e, e ∈ (witCbInitMap pB).es → e.state ≠ 0#32 → False := fun pB e he h1 => by
    simp [witCbInitMap, LkExprMapEntryVal.empty] at he; subst he; exact h1 rfl
  have hPsetW : (witCbInitPset pPsetBuf).Wf :=
    ⟨by dsimp only [witCbInitPset]; decide,
     ⟨fun h => absurd h hQ0, fun h => by cases h⟩, fun h => absurd h hQ0,
     fun _ => ⟨by simp [witCbInitPset], by dsimp only [witCbInitPset]; decide,
       by simp [witCbInitPset, lkExprPsetCountUsed, LkExprPairEntryVal.empty],
       by dsimp only [witCbInitPset]; decide, by dsimp only [witCbInitPset]; decide,
       by dsimp only [witCbInitPset]; decide⟩⟩
  have hPset01 : SfPsetState01 (witCbInitPset pPsetBuf).es := fun e he => by
    simp [witCbInitPset, LkExprPairEntryVal.empty] at he; subst he; exact Or.inl rfl
  have hPsetNo1 : ∀ e, e ∈ (witCbInitPset pPsetBuf).es → e.state ≠ 0#64 → False :=
    fun e he h1 => by simp [witCbInitPset, LkExprPairEntryVal.empty] at he; subst he; exact h1 rfl
  have hME : sfuWitEmptyMap.Wf := ⟨Nat.zero_le _, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl,
    fun h => absurd rfl h⟩
  have hPE' : sfuWitEmptyPset.Wf := ⟨Nat.zero_le _, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl,
    fun h => absurd rfl h⟩
  exact ⟨hMapW pMapBuf hM0, hMap01 pMapBuf, (fun e he h1 => False.elim (hMapNo1 pMapBuf e he h1)),
    hMapW pIoBuf hI0, hMap01 pIoBuf, (fun e he h1 => False.elim (hMapNo1 pIoBuf e he h1)),
    hME, (fun _ h => by cases h), (fun _ h _ => by cases h),
    hME, (fun _ h => by cases h), (fun _ h _ => by cases h),
    hME, (fun _ h => by cases h), (fun _ h _ => by cases h),
    hPsetW, hPset01, (fun e he h1 => False.elim (hPsetNo1 e he h1)),
    (fun e he h1 => False.elim (hPsetNo1 e he h1)),
    hPE', (fun _ h => by cases h), (fun _ h _ => by cases h), (fun _ h _ => by cases h)⟩

theorem witCb_base_rc_and_nm
    {pStr pNm pLp pSort pPi pMapBuf pIoBuf pPsetBuf : BitVec 64} {H : LkHeapMap}
    (hS0 : pStr ≠ 0#64) (hSns : isTaggedScalar pStr = false)
    (hN0 : pNm ≠ 0#64) (hNns : isTaggedScalar pNm = false) (hNS : pNm ≠ pStr)
    (hL0 : pLp ≠ 0#64) (hLns : isTaggedScalar pLp = false) (hLS : pLp ≠ pStr) (hLN : pLp ≠ pNm)
    (hE0 : pSort ≠ 0#64) (hEns : isTaggedScalar pSort = false)
    (hES : pSort ≠ pStr) (hEN : pSort ≠ pNm) (hEL : pSort ≠ pLp)
    (hP0 : pPi ≠ 0#64) (hPns : isTaggedScalar pPi = false)
    (hPS : pPi ≠ pStr) (hPN : pPi ≠ pNm) (hPL : pPi ≠ pLp) (hPE : pPi ≠ pSort)
    (hH_pPi : H pPi = some (witCbPropPiObj pSort)) (hH_pSort : H pSort = some witCbSort0Obj)
    (hH_pLp : H pLp = some (witCbLpObj pNm)) (hH_pNm : H pNm = some (witCbNmObj pStr))
    (hH_pStr : H pStr = some witCbStrObj)
    (hH_cases : ∀ q o, H q = some o →
      (q = pPi ∧ o = witCbPropPiObj pSort) ∨ (q = pSort ∧ o = witCbSort0Obj) ∨
      (q = pLp ∧ o = witCbLpObj pNm) ∨ (q = pNm ∧ o = witCbNmObj pStr) ∨
      (q = pStr ∧ o = witCbStrObj)) :
    let cs0 := witCbInitCaches pMapBuf pIoBuf pPsetBuf
    LkRcInv H (fun p => (sfTcCachesMapRc cs0 p + 0 + rcUnit pNm p) +
      rcFull (rcUnit pLp) (rcAdd1 (rcUnit pPi) pSort) p) ∧
    (∀ p, rcSupp (fun q => (sfTcCachesMapRc cs0 q + 0 + rcUnit pNm q) +
      rcFull (rcUnit pLp) (rcAdd1 (rcUnit pPi) pSort) q) p → LkLiveObjAtH H p) ∧
    LiveNameIn H pNm (.str .anonymous [117]) := by
  let cs0 := witCbInitCaches pMapBuf pIoBuf pPsetBuf
  let addrs : List (BitVec 64) := [pStr, pNm, pLp, pSort, pPi]
  have hndA : addrs.Nodup := by
    simp [addrs, Ne.symm hNS, Ne.symm hLS, Ne.symm hES, Ne.symm hPS,
      Ne.symm hLN, Ne.symm hEN, Ne.symm hPN, Ne.symm hEL, Ne.symm hPL, Ne.symm hPE]
  have hdomA : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs := fun q => by
    constructor
    · rintro ⟨o, ho⟩
      rcases hH_cases q o ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        simp [addrs]
    · intro hq; simp only [addrs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, hH_pStr⟩
      · exact ⟨_, hH_pNm⟩
      · exact ⟨_, hH_pLp⟩
      · exact ⟨_, hH_pSort⟩
      · exact ⟨_, hH_pPi⟩
  have hCsRc0 : ∀ q, sfTcCachesMapRc cs0 q = 0 := fun q => by
    unfold sfTcCachesMapRc; dsimp only [cs0, witCbInitCaches, witCbInitMap, sfuWitEmptyMap]
    simp only [sfMapSlotRc_empty_list, sfMapSlotRc, Nat.add_zero]
  have h1Ne : ∀ x, isTaggedScalar x = false → x ≠ 1#64 := fun x hx h1 => by
    subst h1; exact absurd hx (by decide)
  have hrcInv : LkRcInv H (fun p => (sfTcCachesMapRc cs0 p + 0 + rcUnit pNm p) +
      rcFull (rcUnit pLp) (rcAdd1 (rcUnit pPi) pSort) p) := by
    refine ⟨addrs, hndA, hdomA, fun q o hq => Or.inr ⟨?_,
      by rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
           simp [witCbPropPiObj, witCbSort0Obj, witCbLpObj, witCbNmObj, witCbStrObj],
      by rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
           simp [witCbPropPiObj, witCbSort0Obj, witCbLpObj, witCbNmObj, witCbStrObj]⟩⟩
    rcases hH_cases q o hq with ⟨hqEq, rfl⟩ | ⟨hqEq, rfl⟩ | ⟨hqEq, rfl⟩ | ⟨hqEq, rfl⟩ | ⟨hqEq, rfl⟩
    · rw [hqEq]
      simp only [UnivTcWhnfDeepWpBase.lkInDeg, addrs, hH_pStr, hH_pNm, hH_pLp, hH_pSort, hH_pPi,
        witCbStrObj, witCbNmObj, witCbLpObj, witCbSort0Obj, witCbPropPiObj, LkObjPayload.children,
        List.count_cons, List.count_nil, hCsRc0, rcUnit, rcAdd1, rcFull,
        beq_eq_false_iff_ne.mpr (h1Ne pPi hPns).symm, beq_eq_false_iff_ne.mpr hPS.symm,
        beq_eq_false_iff_ne.mpr hPN.symm, beq_eq_false_iff_ne.mpr hPE.symm,
        ite_eq_right hPN, ite_eq_right hPL, ite_eq_right hPE, ↓reduceIte]; decide
    · rw [hqEq]
      simp only [UnivTcWhnfDeepWpBase.lkInDeg, addrs, hH_pStr, hH_pNm, hH_pLp, hH_pSort, hH_pPi,
        witCbStrObj, witCbNmObj, witCbLpObj, witCbSort0Obj, witCbPropPiObj, LkObjPayload.children,
        List.count_cons, List.count_nil, hCsRc0, rcUnit, rcAdd1, rcFull, beq_self_eq_true,
        beq_eq_false_iff_ne.mpr (h1Ne pSort hEns).symm, beq_eq_false_iff_ne.mpr hES.symm,
        beq_eq_false_iff_ne.mpr hEN.symm, ite_eq_right hEN, ite_eq_right hEL,
        ite_eq_right hPE.symm, ↓reduceIte]; decide
    · rw [hqEq]
      simp only [UnivTcWhnfDeepWpBase.lkInDeg, addrs, hH_pStr, hH_pNm, hH_pLp, hH_pSort, hH_pPi,
        witCbStrObj, witCbNmObj, witCbLpObj, witCbSort0Obj, witCbPropPiObj, LkObjPayload.children,
        List.count_cons, List.count_nil, hCsRc0, rcUnit, rcAdd1, rcFull,
        beq_eq_false_iff_ne.mpr (h1Ne pLp hLns).symm, beq_eq_false_iff_ne.mpr hLS.symm,
        beq_eq_false_iff_ne.mpr hLN.symm, beq_eq_false_iff_ne.mpr hEL,
        ite_eq_right hLN, ite_eq_right hPL.symm, ite_eq_right hEL.symm, ↓reduceIte]; decide
    · rw [hqEq]
      simp only [UnivTcWhnfDeepWpBase.lkInDeg, addrs, hH_pStr, hH_pNm, hH_pLp, hH_pSort, hH_pPi,
        witCbStrObj, witCbNmObj, witCbLpObj, witCbSort0Obj, witCbPropPiObj, LkObjPayload.children,
        List.count_cons, List.count_nil, hCsRc0, rcUnit, rcAdd1, rcFull, beq_self_eq_true,
        beq_eq_false_iff_ne.mpr (h1Ne pNm hNns).symm, beq_eq_false_iff_ne.mpr hNS.symm,
        beq_eq_false_iff_ne.mpr hEN, ite_eq_right hLN.symm, ite_eq_right hPN.symm,
        ite_eq_right hEN.symm, ↓reduceIte]; decide
    · rw [hqEq]
      simp only [UnivTcWhnfDeepWpBase.lkInDeg, addrs, hH_pStr, hH_pNm, hH_pLp, hH_pSort, hH_pPi,
        witCbStrObj, witCbNmObj, witCbLpObj, witCbSort0Obj, witCbPropPiObj, LkObjPayload.children,
        List.count_cons, List.count_nil, hCsRc0, rcUnit, rcAdd1, rcFull, beq_self_eq_true,
        beq_eq_false_iff_ne.mpr (h1Ne pStr hSns).symm, beq_eq_false_iff_ne.mpr hNS,
        beq_eq_false_iff_ne.mpr hES, ite_eq_right hNS.symm, ite_eq_right hLS.symm,
        ite_eq_right hPS.symm, ite_eq_right hES.symm, ↓reduceIte]; decide
  have hRlive : ∀ p, rcSupp (fun q => (sfTcCachesMapRc cs0 q + 0 + rcUnit pNm q) +
      rcFull (rcUnit pLp) (rcAdd1 (rcUnit pPi) pSort) q) p → LkLiveObjAtH H p := by
    intro p hp; unfold rcSupp at hp; simp only [hCsRc0, rcFull, rcAdd1, rcUnit] at hp
    by_cases h1 : p = pNm; · subst h1; exact Or.inr (Or.inr ⟨_, hH_pNm⟩)
    by_cases h2 : p = pLp; · subst h2; exact Or.inr (Or.inr ⟨_, hH_pLp⟩)
    by_cases h3 : p = pPi; · subst h3; exact Or.inr (Or.inr ⟨_, hH_pPi⟩)
    by_cases h4 : p = pSort; · subst h4; exact Or.inr (Or.inr ⟨_, hH_pSort⟩)
    simp [h1, h2, h3, h4] at hp
  have hLiveNm : LiveNameIn H pNm (.str .anonymous [117]) :=
    ⟨1#64, pStr, ⟨hN0, hNns, Or.inl ⟨witCbNmObj pStr, hH_pNm, rfl, rfl, rfl⟩⟩, rfl,
      ⟨hS0, hSns, by decide, Or.inl ⟨witCbStrObj, 2, 2, 1, hH_pStr, rfl, rfl, rfl⟩⟩⟩
  exact ⟨hrcInv, hRlive, hLiveNm⟩

theorem witCb_assembly_inv_of_state
    {pStr pNm pLp pSort pPi pMapBuf pIoBuf pPsetBuf : BitVec 64}
    {H : LkHeapMap} {m0 : Mem 64}
    (hS0 : pStr ≠ 0#64) (hSns : isTaggedScalar pStr = false)
    (hN0 : pNm ≠ 0#64) (hNns : isTaggedScalar pNm = false) (hNS : pNm ≠ pStr)
    (hL0 : pLp ≠ 0#64) (hLns : isTaggedScalar pLp = false) (hLS : pLp ≠ pStr) (hLN : pLp ≠ pNm)
    (hE0 : pSort ≠ 0#64) (hEns : isTaggedScalar pSort = false)
    (hES : pSort ≠ pStr) (hEN : pSort ≠ pNm) (hEL : pSort ≠ pLp)
    (hP0 : pPi ≠ 0#64) (hPns : isTaggedScalar pPi = false)
    (hPS : pPi ≠ pStr) (hPN : pPi ≠ pNm) (hPL : pPi ≠ pLp) (hPE : pPi ≠ pSort)
    (hM0 : pMapBuf ≠ 0#64) (hMS : pMapBuf ≠ pStr) (hMN : pMapBuf ≠ pNm) (hML : pMapBuf ≠ pLp)
    (hME : pMapBuf ≠ pSort) (hMP : pMapBuf ≠ pPi)
    (hI0 : pIoBuf ≠ 0#64) (hIS : pIoBuf ≠ pStr) (hIN : pIoBuf ≠ pNm) (hIL : pIoBuf ≠ pLp)
    (hIE : pIoBuf ≠ pSort) (hIP : pIoBuf ≠ pPi) (hIM : pIoBuf ≠ pMapBuf)
    (hQ0 : pPsetBuf ≠ 0#64) (hQS : pPsetBuf ≠ pStr) (hQN : pPsetBuf ≠ pNm) (hQL : pPsetBuf ≠ pLp)
    (hQE : pPsetBuf ≠ pSort) (hQP : pPsetBuf ≠ pPi)
    (hQM : pPsetBuf ≠ pMapBuf) (hQI : pPsetBuf ≠ pIoBuf)
    (hH_pPi : H pPi = some (witCbPropPiObj pSort)) (hH_pSort : H pSort = some witCbSort0Obj)
    (hH_pLp : H pLp = some (witCbLpObj pNm)) (hH_pNm : H pNm = some (witCbNmObj pStr))
    (hH_pStr : H pStr = some witCbStrObj)
    (hH_cases : ∀ q o, H q = some o →
      (q = pPi ∧ o = witCbPropPiObj pSort) ∨ (q = pSort ∧ o = witCbSort0Obj) ∨
      (q = pLp ∧ o = witCbLpObj pNm) ∨ (q = pNm ∧ o = witCbNmObj pStr) ∨
      (q = pStr ∧ o = witCbStrObj))
    (hwfH : LkHeapWf H)
    {Ψ : CodeSpecEnv} {Ffr : Mem 64 → Prop} {v : Nat → Nat} {okV : List LkName → Prop}
    (hHooks : ∀ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty
        (fun _ _ _ _ _ _ => False) lkEnvEmpty v okV,
      cfg.base.hooks = sfuWitHooks →
      ∀ mH, lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 mH →
        SfUnifiedHooksMem cfg Ψ mH)
    (hm : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
         (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128) ⋆
       lkEnvFullMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
       lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
         0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
       (witCbInitCaches pMapBuf pIoBuf pPsetBuf).mem sfuWitSt ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ Ffr) m0) :
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty v okV :=
      { base :=
          { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
            envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
            rtNe := by decide, tc8Ne := by decide }
        R_env := rcUnit pLp
        envPNe := by decide }
    SfAssemblyInvH cfg Ψ H ⟨⟨AllocMap.empty, Ffr⟩, none⟩ .empty [] 100 m0 := by
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty v okV :=
    { base :=
        { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
          rtNe := by decide, tc8Ne := by decide }
      R_env := rcUnit pLp
      envPNe := by decide }
  let cs0 := witCbInitCaches pMapBuf pIoBuf pPsetBuf
  have hscNm : (scalarToBytes i64 (LkName.str .anonymous [117]).hash).length = 8 :=
    scalarToBytes_length i64 _
  have hscSort : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 :=
    scalarToBytes_length i64 _
  have hscPi : (scalarToBytes i64 sfAsmPropPiExpr.data).length = 8 :=
    scalarToBytes_length i64 _
  have hndH : LkHeapNoDanglingH H := fun q o hq c hc => by
    rcases hH_cases q o hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [witCbPropPiObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨_, hH_pSort⟩)
      · exact Or.inr (Or.inr ⟨_, hH_pSort⟩)
    · simp only [witCbSort0Obj, LkObjPayload.children, List.mem_singleton] at hc
      subst hc; exact Or.inr (Or.inl (by decide))
    · simp only [witCbLpObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inr ⟨_, hH_pNm⟩)
      · exact Or.inr (Or.inl (by decide))
    · simp only [witCbNmObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨_, hH_pStr⟩)
    · simp [witCbStrObj, LkObjPayload.children] at hc
  have hBadTag : ∀ {q tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty q tag objs sc →
      tag ≠ 1 → tag ≠ 3 → tag ≠ 7 → False := fun {q tag _ _} hc ht1 ht3 ht7 => by
    rcases hc with ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · rcases hH_cases q o ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ht7 (by simp [witCbPropPiObj] at ht; omega)
      · exact ht3 (by simp [witCbSort0Obj] at ht; omega)
      · exact ht1 (by simp [witCbLpObj] at ht; omega)
      · exact ht1 (by simp [witCbNmObj] at ht; omega)
      · cases hpay
    · simp [LkPersistMap.empty] at hp
  have htcH : LkHeapTcWf 16 H := by
    refine ⟨(fun q o _ _ _ _ _ hq hpy => by
        rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          cases hpy), hndH, ?_⟩
    have hgo : ∀ (e : LkExpr) (q : BitVec 64), LiveExprIn H q e →
        lkMDataDepth e ≤ 16 ∧ LkExprEmptyMData e := by
      intro e; induction e with
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
        intro q _; exact ⟨Nat.zero_le _, trivial⟩
      | forallE _ d b _ ihd ihb =>
        intro q ⟨_, dp, bp, hc, _, hd, hb⟩; exact ⟨Nat.zero_le _, ⟨(ihd dp hd).2, (ihb bp hb).2⟩⟩
      | app _ _ =>
        intro _ ⟨_, _, hc, _⟩; exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
      | lam _ _ _ _ | proj _ _ _ =>
        intro _ ⟨_, _, _, hc, _⟩; exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
      | letE _ _ _ _ _ =>
        intro _ ⟨_, _, _, _, hc, _⟩
        exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
      | mdata _ _ =>
        intro _ ⟨_, _, hc, _⟩; exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
    intro q e he; exact hgo e q he
  have hmpzH : UnivTcWhnfDeepWpBase.LkHeapMpzWf H := fun q o _ _ _ _ _ hq hpy => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy
  have hmpzBH : LkHeapMpzBoundWf H := fun q o _ _ _ _ _ hq hpy => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy
  have hcs0H : ∀ q o, H q = some o → LkObjCsSzWf o := fun q o hq objs sc hpy => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [witCbPropPiObj, hscPi], by simp [witCbPropPiObj]⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [witCbSort0Obj, hscSort], by decide⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [witCbLpObj], by simp [witCbLpObj]⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [witCbNmObj, hscNm], by simp [witCbNmObj]⟩
    · cases hpy
  obtain ⟨hrcInv, hRlive, hLiveNm⟩ := witCb_base_rc_and_nm (pMapBuf := pMapBuf)
    (pIoBuf := pIoBuf) (pPsetBuf := pPsetBuf) hS0 hSns hN0 hNns hNS hL0 hLns hLS hLN hE0 hEns hES
    hEN hEL hP0 hPns hPS hPN hPL hPE hH_pPi hH_pSort hH_pLp hH_pNm hH_pStr hH_cases
  have hbuf3Eq : allocMapUnion cs0.bufLive AllocMap.empty =
      ((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128 := by
    funext q; simp [allocMapUnion, cs0, witCbInitCaches, witCbInitMap, witCbInitPset,
      sfuWitEmptyMap, sfuWitEmptyPset, SfTcCaches.bufLive, hM0, hI0, hQ0, AllocMap.empty]
    by_cases h1 : q = pPsetBuf
    · subst h1; simp [AllocMap.insert]
    · by_cases h2 : q = pIoBuf
      · subst h2; simp [AllocMap.insert, h1]
      · by_cases h3 : q = pMapBuf
        · subst h3; simp [AllocMap.insert, h1, h2]
        · simp [AllocMap.insert, AllocMap.empty, h1, h2, h3]
  have hEnvCov : ∀ mE, lkEnvFullMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 mE →
      lkEnvLiveMemVerCov H cfg.R_env sfuWitEnvP 0#64 lkEnvEmpty mE := fun mE hmE => by
    have h1 := sfCb_lkEnvBlock_to_verCov (H := H) (R_env := cfg.R_env) (envPtr := sfuWitEnvP)
      (es := 0#64) (cap := 0#64) (len := 0#64) (tomb := 0#64) (ver := 0#64) (upGen := 0#64)
      (qi := 0#32) (tl := 0#32) (slots := []) (lkenv := lkEnvEmpty)
      (by decide) rfl rfl rfl (fun h => absurd rfl h) (fun _ h => by cases h)
      (fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h) (fun _ h => by cases h)
      (by rw [ite_eq_left rfl, sep_emp]; exact hmE)
    rw [ite_eq_left rfl, sep_emp] at h1; exact h1
  have hMemA : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
        (allocMapUnion cs0.bufLive AllocMap.empty) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st 1#64 0#64 cfg.base.pool cfg.base.defSafety 0#32
        1#64 0#64 100#64 100#64 0#32 0#32 0#64 0#64 0#64 cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) pNm 0#64 ⋆ cs0.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkEnvEmpty ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Ffr) m0 := by
    rw [hbuf3Eq]
    have h1 := sep_mono hEnvCov (by fperm hm :
      (lkEnvFullMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆ _) m0)
    have h2 := sep_mono (hHooks cfg rfl) (by fperm h1 :
      (lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ _) m0)
    dsimp only [cfg, cs0]; fperm h2
  have hNoNil : ∀ (Δ0 : VLCtx) (p : BitVec 64),
      LiveVLCtxChainWfCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty [] v H p
        Δ0.entries → Δ0.entries = [] ∧ p = 1#64 := by
    intro Δ0 p hch
    cases he : Δ0.entries with
    | nil => rw [he] at hch; exact ⟨rfl, hch⟩
    | cons entry _ =>
      rw [he] at hch; rcases entry with ⟨_, decl⟩
      cases decl with
      | vlam _ =>
        rcases hch with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩
        exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
      | vlet _ _ =>
        rcases hch with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩
        exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
  have hHw : SfAssemblyHeapWf H := by
    have hLvl0 : ∀ q u, LiveLevelIn H q u → u = .zero := by
      intro q u hu; cases u with
      | zero => rfl
      | succ _ =>
        rcases hu with ⟨_, ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _⟩
        · rcases hH_cases q o ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            first | cases hpay | simp [witCbSort0Obj] at ht
        · cases hp
      | max _ _ | imax _ _ =>
        rcases hu with ⟨_, _, ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _⟩
        · rcases hH_cases q o ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            first | cases hpay | simp [witCbNmObj] at ht
        · cases hp
      | param _ | mvar _ =>
        rcases hu with ⟨_, ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _⟩
        · rcases hH_cases q o ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            first | cases hpay | simp [witCbSort0Obj] at ht
        · cases hp
    refine ⟨fun q u hu => by rw [hLvl0 q u hu]; decide,
      (fun q e he => by
        cases e with
        | app _ _ =>
          rcases he with ⟨_, _, hc, _⟩
          exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
        | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => simp [lkExprAppNumArgs]),
      (fun q ci hci => by
        obtain ⟨tag, vp, hc, _⟩ := liveCInfoIn_tag_d hci
        rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
        · rcases hH_cases q o ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · cases hpay
          · injection hpay with _ hsc
            have h0 := congrArg List.length hsc; rw [hscSort] at h0; cases h0
          · cases hpay
          · cases hpay
          · cases hpay
        · cases hp),
      (fun q ls hls u hu => by
        cases ls with
        | nil => cases hu
        | cons u0 rest =>
          rcases hls with ⟨hd, tl, hc, hu0, _⟩
          have h0 := hLvl0 hd u0 hu0; subst h0
          rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
          · rcases hH_cases q o ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · cases hpay
            · cases hpay
            · injection hpay with hO _; simp only [List.cons.injEq, and_true] at hO
              rw [← hO.1] at hu0; dsimp only [LiveLevelIn, LkLevel.Realizes] at hu0
              exact absurd hu0 (fun hEq => by rw [hEq] at hNns; cases hNns)
            · injection hpay with _ hsc
              have h8 := congrArg List.length hsc; rw [hscNm] at h8; cases h8
            · cases hpay
          · cases hp)⟩
  have hCsWf : SfUnifiedCachesWf (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty [] v
      (fun _ => none) H (fun _ => 0) cs0 := witCb_initCaches_wf hM0 hI0 hQ0
  have hNoNilCompat : ∀ (Δ0 : VLCtx) (p : BitVec 64),
      LiveVLCtxChainWfCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty [] v H p
        Δ0.entries → SfCtxCompatCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty [] v
        (fun _ => none) Δ0 := by
    intro Δ0 p hch
    rcases Δ0 with ⟨es⟩
    have ⟨h0, _⟩ := hNoNil ⟨es⟩ p hch
    dsimp only at h0; subst h0; exact sfCtxCompatCastB_empty
  exact sfAssemblyInvH_of_body
    ⟨⟨1#64, 0#64, 0#32, 1#64, 0#64, 100#64, 100#64, 0#32, 0#32, 0#64, 0#64, 0#64⟩,
     cs0, fun _ => 0, pNm, 0#64, .str .anonymous [117],
     fun _ => Or.inr rfl, hwfH, hndH, htcH, hmpzH, hmpzBH, hcs0H, hrcInv, hRlive, hCsWf,
     by decide, sfCtxCompatCastB_empty, trivial, rfl,
     hNoNilCompat,
     fun Δ0 p1 p2 h1 h2 => (hNoNil Δ0 p1 h1).2.trans (hNoNil Δ0 p2 h2).2.symm,
     rfl, hLiveNm, hMemA⟩
    hHw (fun _ h => by cases h)

private theorem witCb_liveCtor_hdr_cell {rt p : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag.toNat = tag ∧ (cell64 p hdr.toWord ⋆ array64 (p + 8#64) objs ⋆ R) m := by
  rcases hc with ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · rcases hinv with ⟨Rinv, hinv'⟩
    obtain ⟨mH, mR, huH, hdH, ⟨regs, live, rm, addrs, _, hdom, _, hmH⟩, _⟩ := sep_iff.mp hinv'
    have hm : (lkHeapObjsMem H addrs ⋆
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Eq mR)) m := by
      have h0 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
          lkHeapObjsMem H addrs) ⋆ Eq mR) m :=
        sep_iff.mpr ⟨mH, mR, huH, hdH, hmH, rfl⟩
      fperm h0
    have hmem : p ∈ addrs := (hdom p).mp ⟨o, ho⟩
    have hEx : ∀ (as : List (BitVec 64)) (mO : Mem 64), p ∈ as → lkHeapObjsMem H as mO →
        ∃ R, (o.atPtr p ⋆ R) mO := by
      intro as; induction as with
      | nil => intro _ h; cases h
      | cons a rest ih =>
        intro mO hmA hO; dsimp only [lkHeapObjsMem] at hO
        rcases List.mem_cons.mp hmA with rfl | hrest
        · rw [ho] at hO; exact ⟨_, hO⟩
        · obtain ⟨m1, m2, hu, hd, _, h2⟩ := sep_iff.mp hO
          obtain ⟨R, hR⟩ := ih m2 hrest h2
          have h0 : (Eq m1 ⋆ (o.atPtr p ⋆ R)) mO := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩
          exact ⟨Eq m1 ⋆ R, by fperm h0⟩
    obtain ⟨mO, mF, hu, hd, hO, _⟩ := sep_iff.mp hm
    obtain ⟨R1, hR1⟩ := hEx addrs mO hmem hO
    have h1 : (o.atPtr p ⋆ (R1 ⋆ Eq mF)) m := by
      have h0 : ((o.atPtr p ⋆ R1) ⋆ Eq mF) m := sep_iff.mpr ⟨mO, mF, hu, hd, hR1, rfl⟩; fperm h0
    unfold LkHeapObj.atPtr at h1; rw [hpay] at h1; unfold LkObjPayload.atPtr at h1
    rw [witCb_hdr_atPtr_eq_cell64] at h1
    exact ⟨o.hdr, _, ht, by fperm h1⟩
  · cases hp

theorem witCb_liveExpr_sort0_det {rt pSort : BitVec 64} {hdr0 : LeanObjHdr}
    {He : LkHeapMap} {m : Mem 64} {eE : LkExpr} (hinv : LkLiveHeapInv rt He m)
    (htag0 : hdr0.tag = 3#8)
    (hHdr : ∃ R, (cell64 pSort hdr0.toWord ⋆ cell64 (pSort + 8#64) 1#64 ⋆ R) m)
    (he : LiveExprIn He pSort eE) : eE = .sort .zero := by
  obtain ⟨R0, hR0⟩ := hHdr
  have hTag3 : ∀ {tag objs sc}, LkTwoZoneCtor He LkPersistMap.empty pSort tag objs sc →
      tag = 3 ∧ (objs.head? = some 1#64 ∨ objs = []) := by
    intro tag objs sc hc
    obtain ⟨hdr, R1, ht, h1⟩ := witCb_liveCtor_hdr_cell hinv hc
    have hw : hdr.toWord = hdr0.toWord :=
      Option.some.inj ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm hR0)))
    have hEq := witCb_hdr_eq_of_toWord hw
    refine ⟨by rw [← ht, hEq, htag0]; decide, ?_⟩
    cases objs with
    | nil => exact Or.inr rfl
    | cons x _ =>
      left; rw [array64_cons] at h1
      have hx : x = 1#64 :=
        Option.some.inj ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm hR0)))
      simp [hx]
  cases eE with
  | sort u =>
    rcases he with ⟨up, hc, hu, _⟩
    have ⟨_, hhd⟩ := hTag3 hc
    rcases hhd with hhd | hnil
    · simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
      cases u with
      | zero => rfl
      | succ _ => rcases hu with ⟨_, ⟨_, hns, _⟩, _⟩; exact absurd hns (by decide)
      | max _ _ | imax _ _ => rcases hu with ⟨_, _, ⟨_, hns, _⟩, _⟩; exact absurd hns (by decide)
      | param _ | mvar _ => rcases hu with ⟨_, ⟨_, hns, _⟩, _⟩; exact absurd hns (by decide)
    · cases hnil
  | bvar _ | fvar _ | mvar _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; have ⟨ht, _⟩ := hTag3 hc; simp at ht
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; have ⟨ht, _⟩ := hTag3 hc; simp at ht
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; have ⟨ht, _⟩ := hTag3 hc; simp at ht
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; have ⟨ht, _⟩ := hTag3 hc; simp at ht

theorem witCb_liveExpr_sort1_det {rt tOk su : BitVec 64} {hdrT hdrS : LeanObjHdr}
    {He : LkHeapMap} {m : Mem 64} {eE : LkExpr} (hinv : LkLiveHeapInv rt He m) (hsu1 : su ≠ 1#64)
    (htT : hdrT.tag = 3#8) (htS : hdrS.tag = 1#8)
    (hT : ∃ R, (cell64 tOk hdrT.toWord ⋆ cell64 (tOk + 8#64) su ⋆ R) m)
    (hS : ∃ R, (cell64 su hdrS.toWord ⋆ cell64 (su + 8#64) 1#64 ⋆ R) m)
    (he : LiveExprIn He tOk eE) : eE = .sort (.succ .zero) := by
  have hRead : ∀ {q expectedChild : BitVec 64} {hdrE : LeanObjHdr} {expectedTag tag : Nat}
      {objs : List (BitVec 64)} {sc : List UInt8},
      hdrE.tag.toNat = expectedTag →
      (∃ R, (cell64 q hdrE.toWord ⋆ cell64 (q + 8#64) expectedChild ⋆ R) m) →
      LkTwoZoneCtor He LkPersistMap.empty q tag objs sc →
      tag = expectedTag ∧ (objs.head? = some expectedChild ∨ objs = []) := by
    intro q expectedChild hdrE expectedTag tag objs sc htgE ⟨Rq, hRq⟩ hc
    obtain ⟨hdr, R1, ht, h1⟩ := witCb_liveCtor_hdr_cell hinv hc
    have hw : hdr.toWord = hdrE.toWord :=
      Option.some.inj ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm hRq)))
    have hEq := witCb_hdr_eq_of_toWord hw
    refine ⟨by rw [← ht, hEq, htgE], ?_⟩
    cases objs with
    | nil => exact Or.inr rfl
    | cons x _ =>
      left; rw [array64_cons] at h1
      have hx : x = expectedChild :=
        Option.some.inj ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm hRq)))
      simp [hx]
  have hT3 : ∀ {tag objs sc}, LkTwoZoneCtor He LkPersistMap.empty tOk tag objs sc →
      tag = 3 ∧ (objs.head? = some su ∨ objs = []) :=
    fun hc => hRead (by rw [htT]; decide) hT hc
  cases eE with
  | sort u =>
    rcases he with ⟨up, hc, hu, _⟩
    have ⟨_, hh⟩ := hT3 hc
    rcases hh with hh | hnil
    · simp only [List.head?_cons, Option.some.injEq] at hh; subst up
      have hS1 : ∀ {tag objs sc}, LkTwoZoneCtor He LkPersistMap.empty su tag objs sc →
          tag = 1 ∧ (objs.head? = some 1#64 ∨ objs = []) :=
        fun hc' => hRead (by rw [htS]; decide) hS hc'
      cases u with
      | zero => exact False.elim (hsu1 hu)
      | succ u0 =>
        rcases hu with ⟨u0p, hc', hu0⟩
        have ⟨_, hh'⟩ := hS1 hc'
        rcases hh' with hh' | hnil'
        · simp only [List.head?_cons, Option.some.injEq] at hh'; subst u0p
          cases u0 with
          | zero => rfl
          | succ _ => rcases hu0 with ⟨_, ⟨_, hns, _⟩, _⟩; exact absurd hns (by decide)
          | max _ _ | imax _ _ =>
            rcases hu0 with ⟨_, _, ⟨_, hns, _⟩, _⟩; exact absurd hns (by decide)
          | param _ | mvar _ => rcases hu0 with ⟨_, ⟨_, hns, _⟩, _⟩; exact absurd hns (by decide)
        · cases hnil'
      | max _ _ | imax _ _ => rcases hu with ⟨_, _, hc', _⟩; have ⟨ht, _⟩ := hS1 hc'; omega
      | param _ | mvar _ => rcases hu with ⟨_, hc', _⟩; have ⟨ht, _⟩ := hS1 hc'; omega
    · cases hnil
  | bvar _ | fvar _ | mvar _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; have ⟨ht, _⟩ := hT3 hc; simp at ht
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; have ⟨ht, _⟩ := hT3 hc; simp at ht
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; have ⟨ht, _⟩ := hT3 hc; simp at ht
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; have ⟨ht, _⟩ := hT3 hc; simp at ht

theorem witCb_he_rc_match {pMapBuf pIoBuf pPsetBuf : BitVec 64} {H He : LkHeapMap}
    {m0 : Mem 64} {F : Mem 64 → Prop}
    (hZone : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
      (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128) ⋆ F) m0)
    (hInvE : LkLiveHeapInv sfuWitRt He m0)
    (hDel0 : ∃ Rd, (cell64 (sfuWitRt + 1568#64) 0#64 ⋆ Rd) m0)
    (hNoMpz : ∀ q o, H q = some o → o.pay.mpzBuf? = none)
    (hCellM : ∃ RM, (cell64 pMapBuf 0#64 ⋆ RM) m0)
    (hCellI : ∃ RI, (cell64 pIoBuf 0#64 ⋆ RI) m0)
    (hCellP : ∃ RP, (cell64 pPsetBuf 0#64 ⋆ RP) m0)
    (hBndH : ∀ q o, H q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100) :
    ∀ q o1, He q = some o1 →
      ∃ o2, H q = some o2 ∧ o1.hdr.rc.toNat = o2.hdr.rc.toNat ∧
        0 < o1.hdr.rc.toNat ∧ o1.hdr.rc.toNat < 100 := by
  rcases sep_pure_l.mp hZone with ⟨_, h1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm h1 :
    (LkZoneCoreInv sfuWitRt H [] LkHeapMap.empty 0
      (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128) 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ F)) m0)
  rcases hInvE with ⟨Rinv, hinv'⟩
  obtain ⟨mH, mR, huH, hdH, ⟨regsE, liveE, rmE, addrsE, _, domE, objE, hmH⟩, _⟩ := sep_iff.mp hinv'
  have hmE : (MultiHeapInv sfuWitRt regsE liveE ⋆ lkRtMetaMem sfuWitRt rmE ⋆
      lkHeapObjsMem He addrsE ⋆ Eq mR) m0 := by
    have h0 : ((MultiHeapInv sfuWitRt regsE liveE ⋆ lkRtMetaMem sfuWitRt rmE ⋆
        lkHeapObjsMem He addrsE) ⋆ Eq mR) m0 := sep_iff.mpr ⟨mH, mR, huH, hdH, hmH, rfl⟩
    fperm h0
  obtain ⟨_, hMH0, _⟩ := sep_tighten_r (by
    dsimp only [Runtime.ProofsLeanObjDec.LkZoneCoreData.mem] at hmW; fperm hmW :
    (MultiHeapInv sfuWitRt w.regs w.live ⋆ _) m0)
  obtain ⟨_, hMH1, _⟩ := sep_tighten_r (by fperm hmE : (MultiHeapInv sfuWitRt regsE liveE ⋆ _) m0)
  obtain ⟨_, rfl, _⟩ := multiHeapInv_det_split hMH1 hMH0
  have hObjCell : ∀ {Ha : LkHeapMap} {as : List (BitVec 64)} {R : Mem 64 → Prop} {q : BitVec 64}
      {o : LkHeapObj}, (∀ p, (∃ x, Ha p = some x) ↔ p ∈ as) → Ha q = some o →
      (lkHeapObjsMem Ha as ⋆ R) m0 → ∃ R', (cell64 q o.hdr.toWord ⋆ R') m0 := by
    intro Ha as R q o hdom hq hm
    have hmem : q ∈ as := (hdom q).mp ⟨o, hq⟩
    have hEx : ∀ (xs : List (BitVec 64)) (mO : Mem 64), q ∈ xs → lkHeapObjsMem Ha xs mO →
        ∃ R1, (o.atPtr q ⋆ R1) mO := by
      intro xs; induction xs with
      | nil => intro _ h; cases h
      | cons a rest ih =>
        intro mO hmA hO; dsimp only [lkHeapObjsMem] at hO
        rcases List.mem_cons.mp hmA with rfl | hrest
        · rw [hq] at hO; exact ⟨_, hO⟩
        · obtain ⟨m1, m2, hu, hd, _, h2⟩ := sep_iff.mp hO
          obtain ⟨R1, hR1⟩ := ih m2 hrest h2
          have h0 : (Eq m1 ⋆ (o.atPtr q ⋆ R1)) mO := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR1⟩
          exact ⟨Eq m1 ⋆ R1, by fperm h0⟩
    obtain ⟨mO, mF, hu, hd, hO, _⟩ := sep_iff.mp hm
    obtain ⟨R1, hR1⟩ := hEx as mO hmem hO
    have h2 : (o.atPtr q ⋆ (R1 ⋆ Eq mF)) m0 := by
      have h0 : ((o.atPtr q ⋆ R1) ⋆ Eq mF) m0 := sep_iff.mpr ⟨mO, mF, hu, hd, hR1, rfl⟩; fperm h0
    unfold LkHeapObj.atPtr at h2; rw [witCb_hdr_atPtr_eq_cell64] at h2
    exact ⟨_, by fperm h2⟩
  intro q o1 hq1
  have hObj1 := objE q o1 hq1
  obtain ⟨R1, hC1⟩ := hObjCell domE hq1 (by fperm hmE)
  rcases (w.liveDom q).mp ⟨o1.cap, hObj1.2.2.2.2.1⟩ with
    hqA | hqN | hdel | ⟨_, hex⟩ | ⟨p0, o0, _, hmp⟩
  · obtain ⟨o2, ho2⟩ := (w.domH q).mpr hqA
    obtain ⟨R2, hC2⟩ := hObjCell w.domH ho2 (by
      dsimp only [Runtime.ProofsLeanObjDec.LkZoneCoreData.mem] at hmW; fperm hmW)
    have hwEq : o1.hdr.toWord = o2.hdr.toWord :=
      Option.some.inj ((loadVal_cell64 hC1).symm.trans (loadVal_cell64 hC2))
    have hEq := witCb_hdr_eq_of_toWord hwEq
    obtain ⟨hp2, hl2⟩ := hBndH q o2 ho2
    exact ⟨o2, ho2, by rw [hEq], by rw [hEq]; exact hp2, by rw [hEq]; exact hl2⟩
  · cases hqN
  · exfalso
    obtain ⟨Rd, hRd⟩ := hDel0
    obtain ⟨Rrm0, hrm0⟩ : ∃ R, (lkRtMetaMem sfuWitRt w.rm ⋆ R) m0 :=
      ⟨_, by dsimp only [Runtime.ProofsLeanObjDec.LkZoneCoreData.mem] at hmW; fperm hmW⟩
    unfold lkRtMetaMem at hrm0
    have hbv := Option.some.inj
      ((loadVal_cell64 (a := sfuWitRt + 1568#64) (by fperm hrm0)).symm.trans (loadVal_cell64 hRd))
    have hwlt : w.rm.delCap < 2 ^ 64 := by
      have h1 := (w.capPos hdel.1).2.2.1; have h2 := (w.capPos hdel.1).2.2.2.1; omega
    have h0 : w.rm.delCap = 0 := by
      have := congrArg BitVec.toNat hbv
      simpa [Nat.mod_eq_of_lt hwlt] using this
    have := hdel.1; omega
  · exfalso
    have hrc0 : o1.hdr.rc = 0#32 := by
      have hOf0 : ∀ (Rp : Mem 64 → Prop), (cell64 q 0#64 ⋆ Rp) m0 → o1.hdr.rc = 0#32 :=
        fun Rp hRp => by
        have hw : o1.hdr.toWord = 0#64 :=
          Option.some.inj ((loadVal_cell64 hC1).symm.trans (loadVal_cell64 hRp))
        have hlow := leanObjHdr_toWord_low32 o1.hdr; rw [hw] at hlow
        exact BitVec.eq_of_toNat_eq (by
          have h1 := congrArg BitVec.toNat hlow; simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
            Nat.zero_mod, Nat.zero_and, BitVec.toNat_setWidth] at h1
          have hlt32 := o1.hdr.rc.isLt; rw [Nat.mod_eq_of_lt (by omega)] at h1; exact h1.symm)
      by_cases hqP : q = pPsetBuf
      · subst hqP; obtain ⟨RP, hRP⟩ := hCellP; exact hOf0 RP hRP
      · by_cases hqI : q = pIoBuf
        · subst hqI; obtain ⟨RI, hRI⟩ := hCellI; exact hOf0 RI hRI
        · by_cases hqM : q = pMapBuf
          · subst hqM; obtain ⟨RM, hRM⟩ := hCellM; exact hOf0 RM hRM
          · simp [AllocMap.insert, AllocMap.empty, hqP, hqI, hqM] at hex
    exact hObj1.2.2.2.1 hrc0
  · exfalso; rcases hmp.1 with hmp1 | hmp1
    · rw [hNoMpz p0 o0 hmp1] at hmp; cases hmp.2
    · cases hmp1

theorem witCb_he_liveExpr_in_H
    {pStr pNm pLp pSort pPi pMapBuf pIoBuf pPsetBuf : BitVec 64} {H He : LkHeapMap}
    {m0 : Mem 64} {F : Mem 64 → Prop}
    (hE0 : pSort ≠ 0#64) (hEns : isTaggedScalar pSort = false)
    (hP0 : pPi ≠ 0#64) (hPns : isTaggedScalar pPi = false)
    (hH_pPi : H pPi = some (witCbPropPiObj pSort)) (hH_pSort : H pSort = some witCbSort0Obj)
    (hH_cases : ∀ q o, H q = some o →
      (q = pPi ∧ o = witCbPropPiObj pSort) ∨ (q = pSort ∧ o = witCbSort0Obj) ∨
      (q = pLp ∧ o = witCbLpObj pNm) ∨ (q = pNm ∧ o = witCbNmObj pStr) ∨
      (q = pStr ∧ o = witCbStrObj))
    (hZone : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
      (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128) ⋆ F) m0)
    (hCval : (lkConcreteHeapDen sfuWitRt).cvalHeapOf sfCbWitOps m0 He)
    (hDel0 : ∃ Rd, (cell64 (sfuWitRt + 1568#64) 0#64 ⋆ Rd) m0)
    (hNoMpz : ∀ q o, H q = some o → o.pay.mpzBuf? = none)
    (hCellM : ∃ RM, (cell64 pMapBuf 0#64 ⋆ RM) m0)
    (hCellI : ∃ RI, (cell64 pIoBuf 0#64 ⋆ RI) m0)
    (hCellP : ∃ RP, (cell64 pPsetBuf 0#64 ⋆ RP) m0)
    (hBndH : ∀ q o, H q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100)
    {p : BitVec 64} {eE : LkExpr} (he : LiveExprIn He p eE) :
    LiveExprIn H p eE := by
  have hInvE : LkLiveHeapInv sfuWitRt He m0 := by
    dsimp only [LkConcreteHeapDen.cvalHeapOf, lkConcreteHeapDen] at hCval
    rcases hCval with ⟨_, _, hm⟩; exact ⟨_, by fperm hm⟩
  have hMatch := witCb_he_rc_match hZone hInvE hDel0 hNoMpz hCellM hCellI hCellP hBndH
  have hLiveSort : LiveExprIn H pSort (.sort .zero) :=
    ⟨1#64, ⟨hE0, hEns, Or.inl ⟨witCbSort0Obj, hH_pSort, rfl, rfl, rfl⟩⟩, rfl,
      by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hLivePi : LiveExprIn H pPi sfAsmPropPiExpr :=
    ⟨1#64, pSort, pSort,
      ⟨hP0, hPns, Or.inl ⟨witCbPropPiObj pSort, hH_pPi, rfl, rfl, rfl⟩⟩,
      rfl, hLiveSort, hLiveSort⟩
  have hSortHdr : ∃ R,
      (cell64 pSort witCbSort0Obj.hdr.toWord ⋆ cell64 (pSort + 8#64) 1#64 ⋆ R) m0 := by
    obtain ⟨Ro, hRo⟩ := sfCb_twoZoneExt_extract_obj hH_pSort hZone
    unfold LkHeapObj.atPtr LkObjPayload.atPtr at hRo
    simp only [witCbSort0Obj, array64_cons, array64_nil, sep_emp] at hRo
    rw [witCb_hdr_atPtr_eq_cell64] at hRo; exact ⟨_, by fperm hRo⟩
  have hTagC : ∀ {tag objs sc}, LkTwoZoneCtor He LkPersistMap.empty p tag objs sc →
      ∃ o1 o2, He p = some o1 ∧ H p = some o2 ∧ o1.hdr.tag.toNat = tag ∧
        o1.hdr.tag = o2.hdr.tag ∧ o1.hdr.other = o2.hdr.other ∧ o1.pay = .ctor objs sc ∧
        o1.pay.Wf o1.hdr o1.cap := by
    intro tag objs sc hc
    rcases hc with ⟨_, _, ⟨o1, ho1, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · obtain ⟨o2, ho2, _, _, _⟩ := hMatch p o1 ho1
      obtain ⟨Ro2, hRo2⟩ := sfCb_twoZoneExt_extract_obj ho2 hZone
      unfold LkHeapObj.atPtr at hRo2; rw [witCb_hdr_atPtr_eq_cell64] at hRo2
      rcases hInvE with ⟨_, hinv'⟩
      obtain ⟨mH, mR, huH, hdH, ⟨regsE, liveE, rmE, addrsE, _, domE, objE, hmH⟩, _⟩ :=
        sep_iff.mp hinv'
      obtain ⟨RhmE, hmE⟩ : ∃ R, (lkHeapObjsMem He addrsE ⋆ R) m0 := by
        have h0 : ((MultiHeapInv sfuWitRt regsE liveE ⋆ lkRtMetaMem sfuWitRt rmE ⋆
            lkHeapObjsMem He addrsE) ⋆ Eq mR) m0 := sep_iff.mpr ⟨mH, mR, huH, hdH, hmH, rfl⟩
        exact ⟨_, by fperm h0⟩
      have hEx : ∀ (xs : List (BitVec 64)) (mO : Mem 64), p ∈ xs → lkHeapObjsMem He xs mO →
          ∃ R', (o1.atPtr p ⋆ R') mO := by
        intro xs; induction xs with
        | nil => intro _ h; cases h
        | cons a rest ih =>
          intro mO hmA hO; dsimp only [lkHeapObjsMem] at hO
          rcases List.mem_cons.mp hmA with rfl | hrest
          · rw [ho1] at hO; exact ⟨_, hO⟩
          · obtain ⟨m1, m2, hu, hd, _, h2⟩ := sep_iff.mp hO
            obtain ⟨R', hR'⟩ := ih m2 hrest h2
            have h0 : (Eq m1 ⋆ (o1.atPtr p ⋆ R')) mO := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR'⟩
            exact ⟨Eq m1 ⋆ R', by fperm h0⟩
      obtain ⟨mO, mF, hu, hd, hO, _⟩ := sep_iff.mp hmE
      obtain ⟨R', hR'⟩ := hEx addrsE mO ((domE p).mp ⟨o1, ho1⟩) hO
      have h2 : (o1.atPtr p ⋆ (R' ⋆ Eq mF)) m0 := by
        have h0 : ((o1.atPtr p ⋆ R') ⋆ Eq mF) m0 := sep_iff.mpr ⟨mO, mF, hu, hd, hR', rfl⟩
        fperm h0
      unfold LkHeapObj.atPtr at h2; rw [witCb_hdr_atPtr_eq_cell64] at h2
      have hw12 : o1.hdr.toWord = o2.hdr.toWord :=
        Option.some.inj ((loadVal_cell64 (by fperm h2)).symm.trans (loadVal_cell64 (by fperm hRo2)))
      have hEq := witCb_hdr_eq_of_toWord hw12
      exact ⟨o1, o2, ho1, ho2, ht, congrArg LeanObjHdr.tag hEq, congrArg LeanObjHdr.other hEq,
        hpay, (objE p o1 ho1).2.2.2.2.2.1⟩
    · cases hp
  have hCheck : ∀ {tag objs sc}, LkTwoZoneCtor He LkPersistMap.empty p tag objs sc →
      (p = pSort ∧ tag = 3) ∨ (p = pPi ∧ tag = 7) ∨ (tag = 1 ∧ objs.length = 2) := by
    intro tag objs sc hc
    obtain ⟨o1, o2, _, ho2, ht, htg, hoth, hpay, hwf1⟩ := hTagC hc
    rw [hpay] at hwf1
    rcases hH_cases p o2 ho2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; left; refine ⟨rfl, ?_⟩; rw [← ht, htg]; simp [witCbPropPiObj]
    · left; refine ⟨rfl, ?_⟩; rw [← ht, htg]; decide
    · right; right; refine ⟨by rw [← ht, htg]; simp [witCbLpObj], ?_⟩
      have hlen := hwf1.2.1; rw [hoth] at hlen; simpa [witCbLpObj] using hlen.symm
    · right; right; refine ⟨by rw [← ht, htg]; simp [witCbNmObj], ?_⟩
      have hlen := hwf1.2.1; rw [hoth] at hlen; simpa [witCbNmObj] using hlen.symm
    · exfalso; have hle := hwf1.1; rw [htg] at hle
      exact absurd hle (by simp [witCbStrObj, lkTagString, lkMaxCtorTag])
  cases eE with
  | sort u =>
    rcases he with ⟨up, hc, hu, hdb⟩
    rcases hCheck hc with ⟨hpEq, _⟩ | ⟨_, ht⟩ | ⟨ht, _⟩
    · subst p
      rw [witCb_liveExpr_sort0_det (eE := .sort u) hInvE rfl hSortHdr ⟨up, hc, hu, hdb⟩]
      exact hLiveSort
    · simp at ht
    · simp at ht
  | forallE nm dom body bi =>
    rcases he with ⟨np, dp, bp, hc, hnm, hdom, hbody⟩
    rcases hCheck hc with ⟨_, ht⟩ | ⟨hpEq, _⟩ | ⟨ht, _⟩
    · simp at ht
    · subst p
      obtain ⟨hdr1, R1, _, hC1⟩ := witCb_liveCtor_hdr_cell hInvE hc
      obtain ⟨RoP, hRoP⟩ := sfCb_twoZoneExt_extract_obj hH_pPi hZone
      unfold LkHeapObj.atPtr LkObjPayload.atPtr at hRoP
      simp only [witCbPropPiObj, array64_cons, array64_nil, sep_emp, List.length_cons,
        List.length_nil] at hRoP
      rw [array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at hC1
      have e16 : pPi + 8#64 + 8 = pPi + 16#64 := by rw [BitVec.add_assoc]; rfl
      have e24 : pPi + 16#64 + 8 = pPi + 24#64 := by rw [BitVec.add_assoc]; rfl
      rw [e16, e24] at hC1 hRoP
      have hnp : np = 1#64 :=
        Option.some.inj
          ((loadVal_cell64 (by fperm hC1)).symm.trans (loadVal_cell64 (by fperm hRoP)))
      have hdp : dp = pSort :=
        Option.some.inj
          ((loadVal_cell64 (by fperm hC1)).symm.trans (loadVal_cell64 (by fperm hRoP)))
      have hbp : bp = pSort :=
        Option.some.inj
          ((loadVal_cell64 (by fperm hC1)).symm.trans (loadVal_cell64 (by fperm hRoP)))
      subst hnp; subst hdp; subst hbp
      have hnmEq : nm = .anonymous := by
        cases nm with
        | anonymous => rfl
        | str _ _ | num _ _ => rcases hnm with ⟨_, _, ⟨_, hns, _⟩, _⟩; exact absurd hns (by decide)
      have hdomEq : dom = .sort .zero := witCb_liveExpr_sort0_det hInvE rfl hSortHdr hdom
      have hbodyEq : body = .sort .zero := witCb_liveExpr_sort0_det hInvE rfl hSortHdr hbody
      have hbiEq : bi = .default := by
        obtain ⟨o1, _, ho1, _, _, _, _, hpay, _⟩ := hTagC hc
        rcases hInvE with ⟨_, hinv'⟩
        obtain ⟨mH, mR, huH, hdH, ⟨regsE, liveE, rmE, addrsE, _, domE, _, hmH⟩, _⟩ :=
          sep_iff.mp hinv'
        obtain ⟨RhmE, hmE⟩ : ∃ R, (lkHeapObjsMem He addrsE ⋆ R) m0 := by
          have h0 : ((MultiHeapInv sfuWitRt regsE liveE ⋆ lkRtMetaMem sfuWitRt rmE ⋆
              lkHeapObjsMem He addrsE) ⋆ Eq mR) m0 := sep_iff.mpr ⟨mH, mR, huH, hdH, hmH, rfl⟩
          exact ⟨_, by fperm h0⟩
        have hEx : ∀ (xs : List (BitVec 64)) (mO : Mem 64), pPi ∈ xs → lkHeapObjsMem He xs mO →
            ∃ R', (o1.atPtr pPi ⋆ R') mO := by
          intro xs; induction xs with
          | nil => intro _ h; cases h
          | cons a rest ih =>
            intro mO hmA hO; dsimp only [lkHeapObjsMem] at hO
            rcases List.mem_cons.mp hmA with rfl | hrest
            · rw [ho1] at hO; exact ⟨_, hO⟩
            · obtain ⟨m1, m2, hu, hd, _, h2⟩ := sep_iff.mp hO
              obtain ⟨R', hR'⟩ := ih m2 hrest h2
              have h0 : (Eq m1 ⋆ (o1.atPtr pPi ⋆ R')) mO := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR'⟩
              exact ⟨Eq m1 ⋆ R', by fperm h0⟩
        obtain ⟨mO, mF, hu, hd, hO, _⟩ := sep_iff.mp hmE
        obtain ⟨R', hR'⟩ := hEx addrsE mO ((domE pPi).mp ⟨o1, ho1⟩) hO
        have h2 : (o1.atPtr pPi ⋆ (R' ⋆ Eq mF)) m0 := by
          have h0 : ((o1.atPtr pPi ⋆ R') ⋆ Eq mF) m0 := sep_iff.mpr ⟨mO, mF, hu, hd, hR', rfl⟩
          fperm h0
        unfold LkHeapObj.atPtr at h2; rw [hpay] at h2; unfold LkObjPayload.atPtr at h2
        simp only [List.length_cons, List.length_nil] at h2
        have hgetB : ∀ {a : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} (hlen : bs.length = 9),
            (bytes a bs ⋆ R) m0 → m0[a + 8#64]? = some (bs[8]'(by omega)) := by
          intro a bs R hlen hmB
          obtain ⟨m1, m2, rfl, hdB, h1B, _⟩ := sep_iff.mp hmB
          have hmem1 : a + 8#64 ∈ bs.At a := (mem_At_iff _ _ _).mpr ⟨8, by omega, rfl⟩
          have hnot2 : a + 8#64 ∉ m2 := fun h2m => by
            have hbad : a + 8#64 ∈ (bs.At a).inter m2 := by
              rw [inter_eq, mem_inter_iff]; exact ⟨hmem1, h2m⟩
            rw [h1B] at hbad; rw [hdB] at hbad; exact absurd hbad (by simp)
          have hnone2 : m2[a + 8#64]? = none := by
            cases h : m2[a + 8#64]? with
            | none => rfl
            | some _ =>
              exact absurd (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h]; rfl)) hnot2
          rw [← h1B, union_eq, Std.ExtHashMap.getElem?_union, hnone2]
          dsimp only [Option.or]
          have h := get?_At_idx bs a 8 (by omega) (by omega)
          rw [show a + BitVec.ofNat 64 8 = a + 8#64 from rfl,
            List.getElem?_eq_getElem (by omega)] at h
          exact h
        have hLen1 : (scalarToBytes i64 (LkExpr.forallE nm dom body bi).data ++
            [bi.toU8.toNat.toUInt8]).length = 9 := by simp [scalarToBytes_length, Ty.bytes, Ty.size]
        have hLen2 : (scalarToBytes i64 sfAsmPropPiExpr.data ++ [0]).length = 9 := by
          simp [scalarToBytes_length, Ty.bytes, Ty.size]
        have hb1 := hgetB hLen1 (by fperm h2)
        have hb2 := hgetB hLen2 (by fperm hRoP)
        have hEqU8 : (scalarToBytes i64 (LkExpr.forallE nm dom body bi).data ++
            [bi.toU8.toNat.toUInt8])[8]'(by omega) =
            (scalarToBytes i64 sfAsmPropPiExpr.data ++ [0])[8]'(by omega) :=
          Option.some.inj (hb1.symm.trans hb2)
        have hbiU8 : bi.toU8.toNat.toUInt8 = 0 := by
          have hl1 : (scalarToBytes i64 (LkExpr.forallE nm dom body bi).data).length = 8 :=
            scalarToBytes_length i64 _
          have hl2 : (scalarToBytes i64 sfAsmPropPiExpr.data).length = 8 :=
            scalarToBytes_length i64 _
          simpa [List.getElem_append_right, hl1, hl2] using hEqU8
        have hbi0 : bi.toU8 = 0#8 := by
          apply BitVec.eq_of_toNat_eq
          have h := congrArg UInt8.toNat hbiU8
          have hlt := bi.toU8.isLt
          simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hlt] using h
        cases bi <;> first | rfl | (simp [LkBinderInfo.toU8] at hbi0)
      subst hnmEq; subst hdomEq; subst hbodyEq; subst hbiEq; exact hLivePi
    · simp at ht
  | fvar _ =>
    rcases he with ⟨_, hc, _⟩
    rcases hCheck hc with ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨_, hlen⟩
    · simp at ht
    · simp at ht
    · simp at hlen
  | bvar _ | mvar _ | lit _ =>
    rcases he with ⟨_, hc, _⟩
    rcases hCheck hc with ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨ht, _⟩ <;> simp at ht
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩
    rcases hCheck hc with ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨ht, _⟩ <;> simp at ht
  | lam _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    rcases hCheck hc with ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨ht, _⟩ <;> simp at ht
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩
    rcases hCheck hc with ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨ht, _⟩ <;> simp at ht

end

/-! ## 1. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfCbWitCtx
#assert_std3 sfCbWitOps
#assert_std3 sfCbWitErr
#assert_std3 sfCbWitAddrs
#assert_std3 sfCbWitRo
#assert_std3 witCbStrObj
#assert_std3 witCbNmObj
#assert_std3 witCbLpObj
#assert_std3 witCbSort0Obj
#assert_std3 witCbPropPiObj
#assert_std3 witCbInitMap
#assert_std3 witCbInitPset
#assert_std3 witCbInitCaches
#assert_std3 witCbBotAlgEnv
#assert_std3 witCbMissAt90000
#assert_std3 witCbGuardedEnv
#assert_std3 witCbRealPsi
#assert_std3 witCbRo_ne_90000
#assert_std3 witCbRo_inj
#assert_std3 witCbRealPsi_mono
#assert_std3 witCbRealPsi_all
#assert_std3 witCbRealPsi_conforms
#assert_std3 witCbGuardedEnv_sub_compiled
#assert_std3 witCb_malloc120_of_noOom
#assert_std3 witCb_9reg_state_with_mh
#assert_std3 witCb_9reg_state
#assert_std3 witCb_extraLive_pinSafe_3buf
#assert_std3 witCb_initCaches_wf
#assert_std3 witCb_base_rc_and_nm
#assert_std3 witCb_assembly_inv_of_state
#assert_std3 witCb_liveExpr_sort0_det
#assert_std3 witCb_liveExpr_sort1_det
#assert_std3 witCb_he_rc_match
#assert_std3 witCb_he_liveExpr_in_H

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessBase
