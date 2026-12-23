/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E `0`-Hypothesis Positive Non-Empty `c0MultiHeapMod` Non-Vacuity Witness
(`SingleFile/UnivTcFullAssemblyWpWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`, `0` hypotheses!) concrete
finite-`Mem 64` non-vacuity witness for the Wave-E unified TypeChecker assembly (`SF-E1`):

1. **Genuine `5`-Object `c0MultiHeapMod` Non-Empty Live Heap (`Sort 0` + `Prop → Prop`!)**:
   - Executes REAL `c0MultiHeapMod` (`c0_mheap_init`, `c0_mheap_add_region`, `c0_mheap_malloc` via
     `envTerminates_of_moduleOk c0MultiHeapMod_moduleOk`, ZERO mocks!) to allocate 5 disjoint
     16-byte-aligned non-scalar objects across 5 registered regions (`0x20000..0x60000`):
     - `pStr` (`48` B, `rc = 1#32`): `"u"`
     - `pNm` (`32` B, `rc = 2#32`): `.str .anonymous "u"` (`inDeg = 1` from `pLp` + `1` root in
       `R_loc` backing live `lkNameGenMem (sfuWitSt + 24#64) pNm 0#64`!)
     - `pLp` (`32` B, `rc = 1#32`): `[.str .anonymous "u"]`
     - `pSort` (`32` B, `rc = 3#32`): `.sort .zero` (`Prop` / `Sort 0`, `inDeg = 2` from `pPropPi`
       + `1` external root in `R`!)
     - `pPropPi` (`48` B, `rc = 1#32`): `.forallE .anonymous (.sort .zero) (.sort .zero) .default`
       (`Prop → Prop`!)
   - Proves UNCONDITIONALLY (`0` hypotheses!) that `m0 : Mem 64` satisfies:
     - `SfUnifiedTcBodyAt` (with live `lkNameGenMem (sfuWitSt + 24#64) pNm 0#64`, `LctxCompat`,
       `LctxUnique`, and live Mode-V `SfUnifiedHooksMem`),
     - `SfUnifiedTcInvAt`,
     - `SfAssemblyHeapWf H`,
     - `SfAssemblyInvH` (ONE common invariant across all 5 Wave-D tracks!),
     - `denVOfHC` + `HasTypeCastB` for BOTH `Sort 0 : Sort 1` AND `Prop → Prop : Sort 1`,
     - `trExprCastBS_noLetProj_equiv` on BOTH `.sort .zero` AND `Prop → Prop`!
2. **Real `804 + 336`-Fn Zero-Mock Zero-Shadowing Compiled-C0 Execution**
   (`sfAsmWit_compiled804_execution_sort0_propPi`):
   - Directly executes REAL compiled C0 specs in `sfAssemblyCoreCompiledEnv sfMissCodeSpecEnv` /
     `sfAssemblyCompiledEnv sfMissCodeSpecEnv` (backed by `sfAssemblyCompiledEnv_sound`, `0` mocks,
     `0` `Env.override` shadowing!) on `m0` (`pSort` & `pPropPi`):
     `lk_obj_tag` (`3#32` & `7#32`), `lk_ctor_get` (`1#64` & `pSort`),
     `lk_expr_get_app_num_args` (`0#64`), `lk_env_find_rt` (`0#64`), `lk_tc_check_level` (`1#32`),
     `lk_expr_eqv`, `lk_expr_pset_contains` (failure cache `st + 184#64`), `lk_tc_u64_vec_alloc` +
     `lk_tc_u64_vec_free`, AND real compiled `lk_dec` via `sfAssembly_dec_drop_owned_ok` dropping
     the caller root on `pSort` (`rc = 3#32 → 2#32`, preserving `LkDecStep` + `SfAssemblyInvH`!)!
3. **Wave-E Boundary, Full Bundle & `102`-Fn Non-Vacuity Witnesses**:
   - See `SingleFile/UnivTcFullAssemblyWpWitness2` for `sfAsmWit_assembly_boundaries_inhabited`
     (`0` hyps!, jointly inhabiting ALL `5/5` Wave-E algebraic boundaries including
     `SfAssemblyStructAlgExt` & `SfAssemblyDeltaAlgExt` + ALL compiled lower layers on `m0`),
     `sfAsmWit_waveEBundle_inhabited` (FULL `SfAssemblyWaveEBundle` + `15/15 TcLowerDefEqInvH` +
     `sfUnified_lkTcFullWithLive_sound` on `m0`), and `sfAsmWit_full102_sort0_propPi`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
  (lkExprAppNumArgs lkExprGetAppNumArgsSpec)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel (lkLevelSize)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer (lk_tc_check)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase hiding lkExprLC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs (TcInferCastBLowerExt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LiveFootprint LkLiveObjAtH LkHeapNoDanglingH liveExprIn_liveObjAtH liveFootprint_reach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcFullAssemblyWpWitness leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)

/-! ## 0. Private Byte-Block & `c0MultiHeapMod` 5-Block Extraction Helpers -/

private theorem at_append_sep_w {P Q : Mem 64 → Prop} {bs1 bs2 : List UInt8}
    {p q : BitVec 64} {n1 n2 : Nat}
    (h1len : bs1.length = n1) (h2len : bs2.length = n2)
    (hle : n1 + n2 ≤ 2 ^ 64) (hq : p + BitVec.ofNat 64 n1 = q)
    (h1 : P (bs1.At p)) (h2 : Q (bs2.At q)) :
    (P ⋆ Q) ((bs1 ++ bs2).At p) := by
  have hlen : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  rw [← hq, ← h1len] at h2; rw [List.At_append bs1 bs2 p hlen]
  exact sep_iff.mpr ⟨bs1.At p, bs2.At (p + BitVec.ofNat 64 bs1.length), rfl,
    List.disjoint_At_append bs1 bs2 p hlen, h1, h2⟩

private theorem array64_2_w (p a b : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b) ((bytes64 [a, b]).At p) := by
  have h := array64_bytes p [a, b] (by simp)
  rw [array64_cons, array64_cons, array64_nil, sep_emp] at h; exact h

private theorem array64_3_w (p a b c : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) ((bytes64 [a, b, c]).At p) := by
  have h := array64_bytes p [a, b, c] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ cell64 (p + 8#64 + 8#64) c)) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_4_w (p a b c d : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆ cell64 (p + 24#64) d)
      ((bytes64 [a, b, c, d]).At p) := by
  have h := array64_bytes p [a, b, c, d] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆
    (cell64 (p + 8#64 + 8#64) c ⋆ cell64 (p + 8#64 + 8#64 + 8#64) d))) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_6_w (p a b c d e f : BitVec 64) :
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

private theorem i32_pair_w (p : BitVec 64) (a b : BitVec 32) :
    (cell (t := i32) p a ⋆ cell (t := i32) (p + 4#64) b) ((bytesOf (t := i32) [a, b]).At p) := by
  have h := array_bytes (t := i32) p [a, b] (by simp [Ty.bytes, Ty.size])
  rw [array_cons, array_cons, array_nil, sep_emp] at h; exact h

private theorem region_replace_a {a : BitVec 64} {n : Nat} {F P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ F) m) (mNew : Mem 64) (hP : P mNew) (hReg : region a n mNew) :
    ∃ m', (P ⋆ F) m' := by
  obtain ⟨m1, m2, _, hd, ⟨bs1, hl1, rfl⟩, hF⟩ := sep_iff.mp hm
  obtain ⟨bs2, hl2, rfl⟩ := hReg
  have hd' : (bs2.At a).inter m2 = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro k; rw [getElem?_empty]
    cases hk : ((bs2.At a).inter m2)[k]? with
    | none => rfl
    | some v =>
      have hmem : k ∈ (bs2.At a).inter m2 :=
        Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
      rw [inter_eq, mem_inter_iff] at hmem
      have h1 : k ∈ bs1.At a := by
        obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs2 a k).mp hmem.1
        exact (mem_At_iff bs1 a _).mpr ⟨i, by omega, rfl⟩
      have hbad : k ∈ (bs1.At a).inter m2 := by rw [inter_eq, mem_inter_iff]; exact ⟨h1, hmem.2⟩
      rw [hd] at hbad; exact absurd hbad (by simp)
  exact ⟨(bs2.At a).union m2, sep_iff.mpr ⟨bs2.At a, m2, rfl, hd', hP, hF⟩⟩

private theorem region_to_mheapSlot_a (mh : BitVec 64) {m : Mem 64} (hm : region mh 1552 m) :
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

private theorem mheap_run_a {fn : Fn} (hfn : fn ∈ c0MultiHeapMod.fns)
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

private theorem mem_c0Mheap_a {f : Fn} (hf : f ∈ c0_mheap_fns) : f ∈ c0MultiHeapMod.fns := by
  rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ hf

private theorem wit_add_and_alloc_a (regs : List RegionEntry) {live : AllocMap}
    {F : Mem 64 → Prop} {base sz : BitVec 64} {m : Mem 64}
    (hlen : regs.length < mheapMaxRegions)
    (hbaseFit : base.toNat + 33500 < 2 ^ 64) (hpad0 : initPad base = 0)
    (hdisjR : ∀ r ∈ regs,
      base.toNat + 33500 ≤ r.base.toNat ∨ r.base.toNat + r.cap ≤ base.toNat)
    (hszPos : 0 < sz.toNat) (hszLe : sz.toNat ≤ 48)
    (hm : (MultiHeapInv sfuWitRt regs live ⋆ region base 33500 ⋆ F) m) :
    ∃ (p : BitVec 64) (regs' : List RegionEntry) (m' : Mem 64),
      p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧ live p = none ∧
      (∀ r ∈ regs', (r.base = base ∧ r.cap = 33500) ∨
        ∃ r0 ∈ regs, r.base = r0.base ∧ r.cap = r0.cap) ∧
      regs'.length = regs.length + 1 ∧
      (MultiHeapInv sfuWitRt regs' (live.insert p (allocCap sz.toNat)) ⋆
       region p (allocCap sz.toNat) ⋆ F) m' := by
  have hSat := c0MultiHeapEnv_sat.right
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  let rNew : RegionEntry :=
    { h := base + BitVec.ofNat 64 (initPad base), base := base, cap := 33500
      live := AllocMap.empty }
  obtain ⟨⟨_, ⟨⟩⟩, m1, hm1⟩ := mheap_run_a (fn := c0_mheap_add_region)
    (mem_c0Mheap_a (by simp [c0_mheap_fns]))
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
  obtain ⟨⟨p, ⟨⟩⟩, m2, hp0, hpal, hnone, regs', hgeom, hm2⟩ :=
    mheap_run_a (fn := c0_mheap_malloc) (mem_c0Mheap_a (by simp [c0_mheap_fns]))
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
  have hmemR : ∀ r ∈ regs', (r.base = base ∧ r.cap = 33500) ∨
      ∃ r0 ∈ regs, r.base = r0.base ∧ r.cap = r0.cap := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi0 : i < (regs ++ [rNew]).length := by rw [← hgeom.1]; exact hi
    have hgi := hgeom.2 i hi0 hi; have hmem0 := List.getElem_mem hi0
    rcases List.mem_append.mp hmem0 with hL | hR
    · exact Or.inr ⟨_, hL, hgi.2.1, hgi.2.2⟩
    · rw [List.mem_singleton] at hR
      exact Or.inl ⟨hgi.2.1.trans (by rw [hR]), hgi.2.2.trans (by rw [hR])⟩
  exact ⟨p, regs', m2, hp0, hpal, hpNs, hnone, hmemR, hlen', hm2⟩

private theorem wit_extract_5_blocks :
    ∃ (pStr pNm pLp pSort pPi : BitVec 64) (regs : List RegionEntry) (m0 : Mem 64),
      pStr ≠ 0#64 ∧ pStr.toNat % 16 = 0 ∧ isTaggedScalar pStr = false ∧
      pNm ≠ 0#64 ∧ pNm.toNat % 16 = 0 ∧ isTaggedScalar pNm = false ∧ pNm ≠ pStr ∧
      pLp ≠ 0#64 ∧ pLp.toNat % 16 = 0 ∧ isTaggedScalar pLp = false ∧
      pLp ≠ pStr ∧ pLp ≠ pNm ∧
      pSort ≠ 0#64 ∧ pSort.toNat % 16 = 0 ∧ isTaggedScalar pSort = false ∧
      pSort ≠ pStr ∧ pSort ≠ pNm ∧ pSort ≠ pLp ∧
      pPi ≠ 0#64 ∧ pPi.toNat % 16 = 0 ∧ isTaggedScalar pPi = false ∧
      pPi ≠ pStr ∧ pPi ≠ pNm ∧ pPi ≠ pLp ∧ pPi ≠ pSort ∧
      let live5 :=
        ((((AllocMap.empty.insert pStr 48).insert pNm 32).insert pLp 32).insert pSort 32).insert
          pPi 48
      (MultiHeapInv sfuWitRt regs live5 ⋆ region pStr 48 ⋆ region pNm 32 ⋆ region pLp 32 ⋆
       region pSort 32 ⋆ region pPi 48 ⋆ region (sfuWitRt + 1552#64) 496) m0 := by
  let slab0 : Mem 64 := (List.replicate 0x70000 (0 : UInt8)).At 0#64
  have h0 : region 0#64 0x70000 slab0 := ⟨List.replicate 0x70000 0, List.length_replicate, rfl⟩
  rw [show (0x70000 : Nat) = 0x10000 + (1552 + (496 + (63488 + (33500 + (32036 +
      (33500 + (32036 + (33500 + (32036 + (33500 + (32036 + (33500 + 32036)))))))))))) from rfl]
      at h0
  rw [region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide)] at h0
  have a1 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x10000 = sfuWitRt := by decide
  have a2 : sfuWitRt + BitVec.ofNat 64 1552 + BitVec.ofNat 64 496 + BitVec.ofNat 64 63488 =
      0x20000#64 := by decide
  have a3 : 0x20000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x30000#64 := by decide
  have a4 : 0x30000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x40000#64 := by decide
  have a5 : 0x40000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x50000#64 := by decide
  have a6 : 0x50000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x60000#64 := by decide
  rw [a1, a2, a3, a4, a5, a6] at h0
  let Rsl : Mem 64 → Prop :=
    region 0#64 0x10000 ⋆ region (sfuWitRt + 1552#64 + 496#64) 63488 ⋆
    region (0x20000#64 + 33500#64) 32036 ⋆ region (0x30000#64 + 33500#64) 32036 ⋆
    region (0x40000#64 + 33500#64) 32036 ⋆ region (0x50000#64 + 33500#64) 32036 ⋆
    region (0x60000#64 + 33500#64) 32036
  have hmInit0 : (mheapSlot sfuWitRt ⋆ (region (sfuWitRt + 1552#64) 496 ⋆
      region 0x20000#64 33500 ⋆ region 0x30000#64 33500 ⋆ region 0x40000#64 33500 ⋆
      region 0x50000#64 33500 ⋆ region 0x60000#64 33500 ⋆ Rsl)) slab0 := by
    dsimp only [Rsl]; sep_frame h0; exact fun _ => region_to_mheapSlot_a sfuWitRt
  have hSat := c0MultiHeapEnv_sat.right
  obtain ⟨_, m1, hm1⟩ := mheap_run_a (fn := c0_mheap_init) (mem_c0Mheap_a (by simp [c0_mheap_fns]))
    (has_c0_mheap_init hSat (sfuWitRt, ()) slab0
      (fun () m1 => (MultiHeapInv sfuWitRt [] AllocMap.empty ⋆
        (region (sfuWitRt + 1552#64) 496 ⋆ region 0x20000#64 33500 ⋆ region 0x30000#64 33500 ⋆
         region 0x40000#64 33500 ⋆ region 0x50000#64 33500 ⋆ region 0x60000#64 33500 ⋆ Rsl)) m1) _
      ⟨_, hmInit0, fun _ h => h⟩)
  have hac48 : allocCap (48#64 : BitVec 64).toNat = 48 := by decide
  have hac32 : allocCap (32#64 : BitVec 64).toNat = 32 := by decide
  obtain ⟨pStr, regs1, m2, hS0, hSal, hSns, _, hRm1, hRl1, hm2⟩ :=
    wit_add_and_alloc_a [] (base := 0x20000#64) (sz := 48#64)
      (F := region (sfuWitRt + 1552#64) 496 ⋆ region 0x30000#64 33500 ⋆
        region 0x40000#64 33500 ⋆ region 0x50000#64 33500 ⋆ region 0x60000#64 33500 ⋆ Rsl)
      (by decide) (by decide) (by decide) (fun _ h => by cases h) (by decide) (by decide)
      (by fperm hm1)
  rw [hac48] at hm2
  obtain ⟨pNm, regs2, m3, hN0, hNal, hNns, hNnone, hRm2, hRl2, hm3⟩ :=
    wit_add_and_alloc_a regs1 (base := 0x30000#64) (sz := 32#64)
      (F := region pStr 48 ⋆ region (sfuWitRt + 1552#64) 496 ⋆ region 0x40000#64 33500 ⋆
        region 0x50000#64 33500 ⋆ region 0x60000#64 33500 ⋆ Rsl)
      (by rw [hRl1]; decide) (by decide) (by decide)
      (fun r hr => by
        rcases hRm1 r hr with ⟨hb, hc⟩ | ⟨_, h, _⟩
        · right; rw [hb, hc]; decide
        · cases h)
      (by decide) (by decide) (by fperm hm2)
  rw [hac32] at hm3
  have hNS : pNm ≠ pStr := fun h => by subst h; simp [AllocMap.insert] at hNnone
  obtain ⟨pLp, regs3, m4, hL0, hLal, hLns, hLnone, hRm3, hRl3, hm4⟩ :=
    wit_add_and_alloc_a regs2 (base := 0x40000#64) (sz := 32#64)
      (F := region pNm 32 ⋆ region pStr 48 ⋆ region (sfuWitRt + 1552#64) 496 ⋆
        region 0x50000#64 33500 ⋆ region 0x60000#64 33500 ⋆ Rsl)
      (by rw [hRl2, hRl1]; decide) (by decide) (by decide)
      (fun r hr => by
        rcases hRm2 r hr with ⟨hb, hc⟩ | ⟨r0, hr0, hb, hc⟩
        · right; rw [hb, hc]; decide
        · rcases hRm1 r0 hr0 with ⟨hb0, hc0⟩ | ⟨_, h, _⟩
          · right; rw [hb, hb0, hc, hc0]; decide
          · cases h)
      (by decide) (by decide) (by fperm hm3)
  rw [hac32] at hm4
  have hLN : pLp ≠ pNm := fun h => by subst h; simp [AllocMap.insert] at hLnone
  have hLS : pLp ≠ pStr := fun h => by
    subst h; simp only [AllocMap.insert, hLN, ↓reduceIte] at hLnone; cases hLnone
  obtain ⟨pSort, regs4, m5, hE0, hEal, hEns, hEnone, hRm4, hRl4, hm5⟩ :=
    wit_add_and_alloc_a regs3 (base := 0x50000#64) (sz := 32#64)
      (F := region pLp 32 ⋆ region pNm 32 ⋆ region pStr 48 ⋆ region (sfuWitRt + 1552#64) 496 ⋆
        region 0x60000#64 33500 ⋆ Rsl)
      (by rw [hRl3, hRl2, hRl1]; decide) (by decide) (by decide)
      (fun r hr => by
        rcases hRm3 r hr with ⟨hb, hc⟩ | ⟨r1, hr1, hb, hc⟩
        · right; rw [hb, hc]; decide
        · rcases hRm2 r1 hr1 with ⟨hb1, hc1⟩ | ⟨r0, hr0, hb1, hc1⟩
          · right; rw [hb, hb1, hc, hc1]; decide
          · rcases hRm1 r0 hr0 with ⟨hb0, hc0⟩ | ⟨_, h, _⟩
            · right; rw [hb, hb1, hb0, hc, hc1, hc0]; decide
            · cases h)
      (by decide) (by decide) (by fperm hm4)
  rw [hac32] at hm5
  have hEL : pSort ≠ pLp := fun h => by subst h; simp [AllocMap.insert] at hEnone
  have hEN : pSort ≠ pNm := fun h => by
    subst h; simp only [AllocMap.insert, hEL, ↓reduceIte] at hEnone; cases hEnone
  have hES : pSort ≠ pStr := fun h => by
    subst h; simp only [AllocMap.insert, hEL, hEN, ↓reduceIte] at hEnone; cases hEnone
  obtain ⟨pPi, regs5, m6, hP0, hPal, hPns, hPnone, _, _, hm6⟩ :=
    wit_add_and_alloc_a regs4 (base := 0x60000#64) (sz := 48#64)
      (F := region pSort 32 ⋆ region pLp 32 ⋆ region pNm 32 ⋆ region pStr 48 ⋆
        region (sfuWitRt + 1552#64) 496 ⋆ Rsl)
      (by rw [hRl4, hRl3, hRl2, hRl1]; decide) (by decide) (by decide)
      (fun r hr => by
        rcases hRm4 r hr with ⟨hb, hc⟩ | ⟨r2, hr2, hb, hc⟩
        · right; rw [hb, hc]; decide
        · rcases hRm3 r2 hr2 with ⟨hb2, hc2⟩ | ⟨r1, hr1, hb2, hc2⟩
          · right; rw [hb, hb2, hc, hc2]; decide
          · rcases hRm2 r1 hr1 with ⟨hb1, hc1⟩ | ⟨r0, hr0, hb1, hc1⟩
            · right; rw [hb, hb2, hb1, hc, hc2, hc1]; decide
            · rcases hRm1 r0 hr0 with ⟨hb0, hc0⟩ | ⟨_, h, _⟩
              · right; rw [hb, hb2, hb1, hb0, hc, hc2, hc1, hc0]; decide
              · cases h)
      (by decide) (by decide) (by fperm hm5)
  rw [hac48] at hm6
  have hPE : pPi ≠ pSort := fun h => by subst h; simp [AllocMap.insert] at hPnone
  have hPL : pPi ≠ pLp := fun h => by
    subst h; simp only [AllocMap.insert, hPE, ↓reduceIte] at hPnone; cases hPnone
  have hPN : pPi ≠ pNm := fun h => by
    subst h; simp only [AllocMap.insert, hPE, hPL, ↓reduceIte] at hPnone; cases hPnone
  have hPS : pPi ≠ pStr := fun h => by
    subst h; simp only [AllocMap.insert, hPE, hPL, hPN, ↓reduceIte] at hPnone; cases hPnone
  obtain ⟨mOut, _, _, _, hOut, _⟩ := sep_iff.mp (by fperm hm6 :
    ((MultiHeapInv sfuWitRt regs5
        (((((AllocMap.empty.insert pStr 48).insert pNm 32).insert pLp 32).insert pSort 32).insert
          pPi 48) ⋆
      region pStr 48 ⋆ region pNm 32 ⋆ region pLp 32 ⋆ region pSort 32 ⋆ region pPi 48 ⋆
      region (sfuWitRt + 1552#64) 496) ⋆ Rsl) m6)
  exact ⟨pStr, pNm, pLp, pSort, pPi, regs5, mOut, hS0, hSal, hSns, hN0, hNal, hNns, hNS,
    hL0, hLal, hLns, hLS, hLN, hE0, hEal, hEns, hES, hEN, hEL,
    hP0, hPal, hPns, hPS, hPN, hPL, hPE, hOut⟩

/-! ## 1. Concrete `5`-Object `Sort 0` + `Prop → Prop` Heap Objects & `SfAssemblyInvH` -/

public section

/-- Canonical `Prop → Prop` expression (`∀ (_ : Sort 0), Sort 0`) used throughout the witness! -/
@[expose] def sfAsmPropPiExpr : LkExpr :=
  .forallE .anonymous (.sort .zero) (.sort .zero) .default

end

private def wit5StrObj : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 0#16, other := 0#8, tag := BitVec.ofNat 8 lkTagString }
    pay := .string 2 2 1 [117, 0]
    cap := 48 }

private def wit5NmObj (pStr : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 2#32, csSz := 32#16, other := 2#8, tag := 1#8 }
    pay := .ctor [1#64, pStr] (scalarToBytes i64 (LkName.str .anonymous [117]).hash)
    cap := 32 }

private def wit5LpObj (pNm : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 24#16, other := 2#8, tag := 1#8 }
    pay := .ctor [pNm, 1#64] []
    cap := 32 }

/-- `Sort 0` (`Prop`) with exact `rc = 3#32` (`inDeg = 2` from `pPropPi` + `1` root in `R`!). -/
private def wit5Sort0Obj : LkHeapObj :=
  { hdr := { rc := 3#32, csSz := 24#16, other := 1#8, tag := 3#8 }
    pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data)
    cap := 32 }

/-- `Prop → Prop` (`48` B slab, `rc = 1#32`, `tag = 7#8`, `objs = [1#64, pSort, pSort]`,
`sc = scalarToBytes i64 data ++ [0]`). -/
private def wit5PropPiObj (pSort : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 41#16, other := 3#8, tag := 7#8 }
    pay := .ctor [1#64, pSort, pSort] (scalarToBytes i64 sfAsmPropPiExpr.data ++ [0])
    cap := 48 }

private theorem wit5StrObj_mem (p : BitVec 64) :
    ∃ mObj, wit5StrObj.atPtr p mObj ∧ region p 48 mObj := by
  let bs : List UInt8 :=
    bytes64 [wit5StrObj.hdr.toWord, 2#64, 2#64, 1#64] ++ [117, 0] ++ List.replicate 14 0
  have hlen : bs.length = 48 := by simp [bs, bytes64_length]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_4_w p wit5StrObj.hdr.toWord 2#64 2#64 1#64
  have h2 : bytes (p + 32#64) [117, 0] (([117, 0] : List UInt8).At (p + 32#64)) := rfl
  have h3 : region (p + 34#64) 14 ((List.replicate 14 0).At (p + 34#64)) :=
    ⟨List.replicate 14 0, List.length_replicate, rfl⟩
  have s2 := at_append_sep_w (n1 := 2) (n2 := 14) rfl List.length_replicate (by decide)
    (by rw [BitVec.add_assoc]; rfl) h2 h3
  have s1 := at_append_sep_w (n1 := 32) (n2 := 16) (by simp [bytes64_length])
    (by simp) (by decide) rfl h1 s2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [wit5StrObj, bs] at s1 ⊢
  change (cell64 p _ ⋆ _) _; simp only [List.append_assoc]; fperm s1

private theorem wit5NmObj_mem (p pStr : BitVec 64) :
    ∃ mObj, (wit5NmObj pStr).atPtr p mObj ∧ region p 32 mObj := by
  let bs : List UInt8 :=
    bytes64 [(wit5NmObj pStr).hdr.toWord, 1#64, pStr] ++
    scalarToBytes i64 (LkName.str .anonymous [117]).hash
  have hsc : (scalarToBytes i64 (LkName.str .anonymous [117]).hash).length = 8 :=
    scalarToBytes_length i64 _
  have hlen : bs.length = 32 := by simp [bs, bytes64_length, hsc]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_3_w p (wit5NmObj pStr).hdr.toWord 1#64 pStr
  have h2 : bytes (p + 24#64) (scalarToBytes i64 (LkName.str .anonymous [117]).hash)
      ((scalarToBytes i64 (LkName.str .anonymous [117]).hash).At (p + 24#64)) := rfl
  have s1 := at_append_sep_w (n1 := 24) (n2 := 8) (by simp [bytes64_length]) hsc (by decide)
    rfl h1 h2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [wit5NmObj, bs] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil, hsc,
    show (32 : Nat) - (8 + (0 + 1 + 1) * 8 + 8) = 0 from rfl, region_zero,
    show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
  fperm s1

private theorem wit5LpObj_mem (p pNm : BitVec 64) :
    ∃ mObj, (wit5LpObj pNm).atPtr p mObj ∧ region p 32 mObj := by
  let bs : List UInt8 := bytes64 [(wit5LpObj pNm).hdr.toWord, pNm, 1#64] ++ List.replicate 8 0
  have hlen : bs.length = 32 := by simp [bs, bytes64_length]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_3_w p (wit5LpObj pNm).hdr.toWord pNm 1#64
  have h2 : region (p + 24#64) 8 ((List.replicate 8 0).At (p + 24#64)) :=
    ⟨List.replicate 8 0, List.length_replicate, rfl⟩
  have s1 := at_append_sep_w (n1 := 24) (n2 := 8) (by simp [bytes64_length])
    List.length_replicate (by decide) rfl h1 h2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [wit5LpObj, bs] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  simp only [array64_cons, array64_nil, sep_emp, bytes_nil, List.length_cons, List.length_nil,
    show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
  fperm s1

private theorem wit5Sort0Obj_mem (p : BitVec 64) :
    ∃ mObj, wit5Sort0Obj.atPtr p mObj ∧ region p 32 mObj := by
  let bs : List UInt8 :=
    bytes64 [wit5Sort0Obj.hdr.toWord, 1#64] ++
    scalarToBytes i64 (LkExpr.sort .zero).data ++ List.replicate 8 0
  have hsc : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 := scalarToBytes_length i64 _
  have hlen : bs.length = 32 := by simp [bs, bytes64_length, hsc]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_2_w p wit5Sort0Obj.hdr.toWord 1#64
  have h2 : bytes (p + 16#64) (scalarToBytes i64 (LkExpr.sort .zero).data)
      ((scalarToBytes i64 (LkExpr.sort .zero).data).At (p + 16#64)) := rfl
  have h3 : region (p + 24#64) 8 ((List.replicate 8 0).At (p + 24#64)) :=
    ⟨List.replicate 8 0, List.length_replicate, rfl⟩
  have s2 := at_append_sep_w (n1 := 8) (n2 := 8) hsc List.length_replicate (by decide)
    (by rw [BitVec.add_assoc]; rfl) h2 h3
  have s1 := at_append_sep_w (n1 := 16) (n2 := 16) (by simp [bytes64_length])
    (by simp [hsc]) (by decide) rfl h1 s2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [wit5Sort0Obj, bs] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil, hsc,
    List.append_assoc]
  fperm s1

private theorem wit5PropPiObj_mem (p pSort : BitVec 64) :
    ∃ mObj, (wit5PropPiObj pSort).atPtr p mObj ∧ region p 48 mObj := by
  let sc : List UInt8 := scalarToBytes i64 sfAsmPropPiExpr.data ++ [0]
  let bs : List UInt8 :=
    bytes64 [(wit5PropPiObj pSort).hdr.toWord, 1#64, pSort, pSort] ++ sc ++ List.replicate 7 0
  have hsc8 : (scalarToBytes i64 sfAsmPropPiExpr.data).length = 8 := scalarToBytes_length i64 _
  have hsc : sc.length = 9 := by simp [sc, hsc8]
  have hlen : bs.length = 48 := by simp [bs, bytes64_length, hsc]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_4_w p (wit5PropPiObj pSort).hdr.toWord 1#64 pSort pSort
  have h2 : bytes (p + 32#64) sc (sc.At (p + 32#64)) := rfl
  have h3 : region (p + 41#64) 7 ((List.replicate 7 0).At (p + 41#64)) :=
    ⟨List.replicate 7 0, List.length_replicate, rfl⟩
  have s2 := at_append_sep_w (n1 := 9) (n2 := 7) hsc List.length_replicate (by decide)
    (by rw [BitVec.add_assoc]; rfl) h2 h3
  have s1 := at_append_sep_w (n1 := 32) (n2 := 16) (by simp [bytes64_length])
    (by simp [hsc]) (by decide) rfl h1 s2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [wit5PropPiObj, bs, sc] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  have e16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have e24 : p + 16#64 + 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil,
    List.length_append, hsc8, e16, e24,
    show (48 : Nat) - (8 + (0 + 1 + 1 + 1) * 8 + (8 + 1)) = 7 from rfl]
  simp only [List.append_assoc] at s1 ⊢
  fperm s1

private theorem sfuWitSt_ok_a :
    (cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
     cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
     sfuWitEmptyCaches.mem sfuWitSt ⋆
     cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64))
      (sfuWitStBytes.At sfuWitSt) := by
  have h1 := array64_3_w sfuWitSt sfuWitRt 0#64 sfuWitEnvP
  have h2 : region (sfuWitSt + 24#64) 16 ((bytes64 [0#64, 0#64]).At (sfuWitSt + 24#64)) :=
    ⟨bytes64 [0#64, 0#64], by simp [bytes64_length], rfl⟩
  have hM : ∀ p : BitVec 64, lkExprMapHdrMem p 0#64 0#64 0#64 ((bytes64 [0#64, 0#64, 0#64]).At p) :=
    fun p => by unfold lkExprMapHdrMem; exact array64_3_w p 0#64 0#64 0#64
  have hP : ∀ p : BitVec 64,
      lkExprPsetHdrMem p 0#64 0#64 0#64 ((bytes64 [0#64, 0#64, 0#64]).At p) :=
    fun p => by unfold lkExprPsetHdrMem; exact array64_3_w p 0#64 0#64 0#64
  have hver : cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64)
      ((bytes64 [lkTcEnvVerTag sfuWitEnvP 0#64]).At (sfuWitSt + 208#64)) := by
    have h := array64_bytes (sfuWitSt + 208#64) [lkTcEnvVerTag sfuWitEnvP 0#64] (by simp)
    rw [array64_cons, array64_nil, sep_emp] at h; exact h
  have s8 := at_append_sep_w (n1 := 24) (n2 := 8) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) (hP (sfuWitSt + 184#64)) hver
  have s7 := at_append_sep_w (n1 := 24) (n2 := 32) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) (hP (sfuWitSt + 160#64)) s8
  have s6 := at_append_sep_w (n1 := 24) (n2 := 56) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) (hM (sfuWitSt + 136#64)) s7
  have s5 := at_append_sep_w (n1 := 24) (n2 := 80) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) (hM (sfuWitSt + 112#64)) s6
  have s4 := at_append_sep_w (n1 := 24) (n2 := 104) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) (hM (sfuWitSt + 88#64)) s5
  have s3 := at_append_sep_w (n1 := 24) (n2 := 128) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) (hM (sfuWitSt + 64#64)) s4
  have s2 := at_append_sep_w (n1 := 24) (n2 := 152) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) (hM (sfuWitSt + 40#64)) s3
  have s1 := at_append_sep_w (n1 := 16) (n2 := 176) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) h2 s2
  have s0 := at_append_sep_w (n1 := 24) (n2 := 192) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) h1 s1
  unfold SfTcCaches.mem sfuWitEmptyCaches SfMapState.mem SfPsetState.mem
    sfuWitEmptyMap sfuWitEmptyPset lkExprMapBufFoot lkExprPsetBufFoot
  simp only [↓reduceIte, sep_emp]; dsimp only [sfuWitStBytes]
  simp only [List.append_assoc]; fperm s0

private theorem sfuWitTc_ok_a :
    lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
      0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ((sfuWitTcBytes sfuWitHooks).At sfuWitTc) := by
  have h1 := array64_4_w sfuWitTc sfuWitSt 1#64 0#64 0#64
  have h2 := i32_pair_w (sfuWitTc + 32#64) 0#32 0#32
  have h3 := array64_4_w (sfuWitTc + 40#64) 1#64 0#64 100#64 100#64
  have h4 := i32_pair_w (sfuWitTc + 72#64) 0#32 0#32
  have h5 := array64_4_w (sfuWitTc + 80#64) 0#64 0#64 0#64 sfuWitHooks
  have h6 : cell64 (sfuWitTc + 112#64) 1024#64 ((bytes64 [1024#64]).At (sfuWitTc + 112#64)) := by
    have h := array64_bytes (sfuWitTc + 112#64) [1024#64] (by simp)
    rw [array64_cons, array64_nil, sep_emp] at h; exact h
  have s5 := at_append_sep_w (n1 := 32) (n2 := 8) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) h5 h6
  have s4 := at_append_sep_w (n1 := 8) (n2 := 40) (by simp [bytesOf_length, Ty.bytes, Ty.size])
    (by simp [bytes64_length]) (by decide) (by decide) h4 s5
  have s3 := at_append_sep_w (n1 := 32) (n2 := 48) (by simp [bytes64_length])
    (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h3 s4
  have s2 := at_append_sep_w (n1 := 8) (n2 := 80) (by simp [bytesOf_length, Ty.bytes, Ty.size])
    (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h2 s3
  have s1 := at_append_sep_w (n1 := 32) (n2 := 88) (by simp [bytes64_length])
    (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h1 s2
  have e1 : sfuWitTc + 8#64 + 8#64 = sfuWitTc + 16#64 := by decide
  have e2 : sfuWitTc + 8#64 + 16#64 = sfuWitTc + 24#64 := by decide
  have e3 : sfuWitTc + 32#64 + 4#64 = sfuWitTc + 36#64 := by decide
  have e4 : sfuWitTc + 40#64 + 8#64 = sfuWitTc + 48#64 := by decide
  have e5 : sfuWitTc + 40#64 + 16#64 = sfuWitTc + 56#64 := by decide
  have e6 : sfuWitTc + 40#64 + 24#64 = sfuWitTc + 64#64 := by decide
  have e7 : sfuWitTc + 72#64 + 4#64 = sfuWitTc + 76#64 := by decide
  have e8 : sfuWitTc + 72#64 + 8#64 = sfuWitTc + 80#64 := by decide
  have e9 : sfuWitTc + 72#64 + 16#64 = sfuWitTc + 88#64 := by decide
  have e10 : sfuWitTc + 72#64 + 24#64 = sfuWitTc + 96#64 := by decide
  have e11 : sfuWitTc + 80#64 + 8#64 = sfuWitTc + 88#64 := by decide
  have e12 : sfuWitTc + 80#64 + 16#64 = sfuWitTc + 96#64 := by decide
  have e13 : sfuWitTc + 80#64 + 24#64 = sfuWitTc + 104#64 := by decide
  rw [e3, e4, e5, e6, e11, e12, e13] at s1
  unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem
  rw [e1, e2, e8, e9, e10]; dsimp only [sfuWitTcBytes]
  have h5b : bytes64 [0#64, 0#64, 0#64, sfuWitHooks, 1024#64] =
      bytes64 [0#64, 0#64, 0#64, sfuWitHooks] ++ bytes64 [1024#64] := by
    simp [bytes64, List.append_assoc]
  rw [h5b]; simp only [List.append_assoc]; fperm s1

private theorem sfuWitEnv_ok_a :
    lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty
      (sfuWitEnvBytes.At sfuWitEnvP) := by
  have h1 := array64_4_w sfuWitEnvP 0#64 0#64 0#64 0#64
  have h2 := i32_pair_w (sfuWitEnvP + 32#64) 0#32 0#32
  have h3 := array64_3_w (sfuWitEnvP + 40#64) 0#64 0#64 0#64
  have s2 := at_append_sep_w (n1 := 8) (n2 := 24) (by simp [bytesOf_length, Ty.bytes, Ty.size])
    (by simp [bytes64_length]) (by decide) (by decide) h2 h3
  have s1 := at_append_sep_w (n1 := 32) (n2 := 32) (by simp [bytes64_length])
    (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h1 s2
  have e1 : sfuWitEnvP + 32#64 + 4#64 = sfuWitEnvP + 36#64 := by decide
  have e2 : sfuWitEnvP + 40#64 + 8#64 = sfuWitEnvP + 48#64 := by decide
  have e3 : sfuWitEnvP + 40#64 + 16#64 = sfuWitEnvP + 56#64 := by decide
  rw [e1, e2, e3] at s1
  have hMem : (lkEnvStructMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
      cell64 (sfuWitEnvP + 40#64) 0#64 ⋆ cell64 (sfuWitEnvP + 48#64) 0#64 ⋆
      cell64 (sfuWitEnvP + 56#64) 0#64 ⋆
      (if (0#64 : BitVec 64) = 0#64 then emp else lkEnvEntriesMem 0#64 []))
      (sfuWitEnvBytes.At sfuWitEnvP) := by
    rw [ite_eq_left rfl, sep_emp]; unfold lkEnvStructMem; dsimp only [sfuWitEnvBytes]
    simp only [List.append_assoc]; fperm s1
  refine ⟨⟨by decide, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#32, 0#32, [],
      rfl, rfl, rfl, fun h => absurd rfl h, (fun _ h _ => by cases h),
      (fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h), hMem⟩,
    ⟨_, by fperm hMem⟩, fun cap Rc hcap hc0 => ?_⟩
  have hEq : cap = 0#64 :=
    Option.some.inj ((loadVal_cell64 hcap).symm.trans
      (loadVal_cell64 (by unfold lkEnvStructMem at hMem; fperm hMem)))
  exact absurd hEq hc0

private theorem sfuWitHooks_ok_a :
    lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64
      (sfuWitHooksBytes.At sfuWitHooks) := by
  have h1 := array64_2_w sfuWitHooks 0x90000#64 0#64
  have h2 := i32_pair_w (sfuWitHooks + 16#64) 0#32 1#32
  have h3 := array64_3_w (sfuWitHooks + 24#64) 0#64 0#64 0#64
  have s2 := at_append_sep_w (n1 := 8) (n2 := 24) (by simp [bytesOf_length, Ty.bytes, Ty.size])
    (by simp [bytes64_length]) (by decide) (by decide) h2 h3
  have s1 := at_append_sep_w (n1 := 16) (n2 := 32) (by simp [bytes64_length])
    (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h1 s2
  have e1 : sfuWitHooks + 16#64 + 4#64 = sfuWitHooks + 20#64 := by decide
  have e2 : sfuWitHooks + 24#64 + 8#64 = sfuWitHooks + 32#64 := by decide
  have e3 : sfuWitHooks + 24#64 + 16#64 = sfuWitHooks + 40#64 := by decide
  rw [e1, e2, e3] at s1
  unfold lkAccelHooksMem; dsimp only [sfuWitHooksBytes]; simp only [List.append_assoc]; fperm s1

private def sfAsmWit5Frest (pNm : BitVec 64) : Mem 64 → Prop :=
  cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
  cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
  sfuWitEmptyCaches.mem sfuWitSt ⋆
  cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
  lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
    0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
  lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
  lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64

private theorem sfAsmWit_5obj_twoZone :
    ∃ (pStr pNm pLp pSort pPi : BitVec 64) (H : LkHeapMap) (m0 : Mem 64),
      pStr ≠ 0#64 ∧ isTaggedScalar pStr = false ∧
      pNm ≠ 0#64 ∧ isTaggedScalar pNm = false ∧ pNm ≠ pStr ∧
      pLp ≠ 0#64 ∧ isTaggedScalar pLp = false ∧ pLp ≠ pStr ∧ pLp ≠ pNm ∧
      pSort ≠ 0#64 ∧ isTaggedScalar pSort = false ∧ pSort ≠ pStr ∧ pSort ≠ pNm ∧ pSort ≠ pLp ∧
      pPi ≠ 0#64 ∧ isTaggedScalar pPi = false ∧
      pPi ≠ pStr ∧ pPi ≠ pNm ∧ pPi ≠ pLp ∧ pPi ≠ pSort ∧
      H pPi = some (wit5PropPiObj pSort) ∧ H pSort = some wit5Sort0Obj ∧
      H pLp = some (wit5LpObj pNm) ∧ H pNm = some (wit5NmObj pStr) ∧ H pStr = some wit5StrObj ∧
      (∀ q o, H q = some o →
        (q = pPi ∧ o = wit5PropPiObj pSort) ∨ (q = pSort ∧ o = wit5Sort0Obj) ∨
        (q = pLp ∧ o = wit5LpObj pNm) ∨ (q = pNm ∧ o = wit5NmObj pStr) ∨
        (q = pStr ∧ o = wit5StrObj)) ∧
      LkHeapWf H ∧
      (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty AllocMap.empty ⋆ sfAsmWit5Frest pNm) m0 := by
  obtain ⟨pStr, pNm, pLp, pSort, pPi, regs, mRaw, hS0, hSal, hSns, hN0, hNal, hNns, hNS,
    hL0, hLal, hLns, hLS, hLN, hE0, hEal, hEns, hES, hEN, hEL,
    hP0, hPal, hPns, hPS, hPN, hPL, hPE, hmRaw⟩ := wit_extract_5_blocks
  dsimp only at hmRaw
  let live5 :=
    ((((AllocMap.empty.insert pStr 48).insert pNm 32).insert pLp 32).insert pSort 32).insert pPi 48
  change (MultiHeapInv sfuWitRt regs live5 ⋆ region pStr 48 ⋆ region pNm 32 ⋆ region pLp 32 ⋆
    region pSort 32 ⋆ region pPi 48 ⋆ region (sfuWitRt + 1552#64) 496) mRaw at hmRaw
  let H : LkHeapMap :=
    ((((LkHeapMap.empty.insert pStr wit5StrObj).insert pNm (wit5NmObj pStr)).insert
      pLp (wit5LpObj pNm)).insert pSort wit5Sort0Obj).insert pPi (wit5PropPiObj pSort)
  obtain ⟨mS, hSm, hSreg⟩ := wit5StrObj_mem pStr
  obtain ⟨mN, hNm, hNreg⟩ := wit5NmObj_mem pNm pStr
  obtain ⟨mL, hLm, hLreg⟩ := wit5LpObj_mem pLp pNm
  obtain ⟨mE, hEm, hEreg⟩ := wit5Sort0Obj_mem pSort
  obtain ⟨mP, hPm, hPreg⟩ := wit5PropPiObj_mem pPi pSort
  obtain ⟨m1, hm1⟩ := region_replace_a (F := MultiHeapInv sfuWitRt regs live5 ⋆ region pNm 32 ⋆
    region pLp 32 ⋆ region pSort 32 ⋆ region pPi 48 ⋆ region (sfuWitRt + 1552#64) 496)
    (by fperm hmRaw) mS hSm hSreg
  obtain ⟨m2, hm2⟩ := region_replace_a (F := MultiHeapInv sfuWitRt regs live5 ⋆
    wit5StrObj.atPtr pStr ⋆ region pLp 32 ⋆ region pSort 32 ⋆ region pPi 48 ⋆
    region (sfuWitRt + 1552#64) 496) (by fperm hm1) mN hNm hNreg
  obtain ⟨m3, hm3⟩ := region_replace_a (F := MultiHeapInv sfuWitRt regs live5 ⋆
    wit5StrObj.atPtr pStr ⋆ (wit5NmObj pStr).atPtr pNm ⋆ region pSort 32 ⋆ region pPi 48 ⋆
    region (sfuWitRt + 1552#64) 496) (by fperm hm2) mL hLm hLreg
  obtain ⟨m4, hm4⟩ := region_replace_a (F := MultiHeapInv sfuWitRt regs live5 ⋆
    wit5StrObj.atPtr pStr ⋆ (wit5NmObj pStr).atPtr pNm ⋆ (wit5LpObj pNm).atPtr pLp ⋆
    region pPi 48 ⋆ region (sfuWitRt + 1552#64) 496) (by fperm hm3) mE hEm hEreg
  obtain ⟨m5, hm5⟩ := region_replace_a (F := MultiHeapInv sfuWitRt regs live5 ⋆
    wit5StrObj.atPtr pStr ⋆ (wit5NmObj pStr).atPtr pNm ⋆ (wit5LpObj pNm).atPtr pLp ⋆
    wit5Sort0Obj.atPtr pSort ⋆ region (sfuWitRt + 1552#64) 496) (by fperm hm4) mP hPm hPreg
  let rm5 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 5, liveMpzLimbs := 0, oomDrops := 0 }
  let metaBytes5 : List UInt8 := bytes64 [0#64, 0#64, 0#64, 5#64, 0#64, 0#64]
  let tail496Bytes : List UInt8 :=
    metaBytes5 ++ sfuWitStBytes ++ sfuWitTcBytes sfuWitHooks ++ sfuWitEnvBytes ++ sfuWitHooksBytes
  have hMeta5 : lkRtMetaMem sfuWitRt rm5 (metaBytes5.At (sfuWitRt + 1552#64)) := by
    unfold lkRtMetaMem; dsimp only [rm5, metaBytes5]
    have h := array64_6_w (sfuWitRt + 1552#64) 0#64 0#64 0#64 5#64 0#64 0#64
    have e1 : sfuWitRt + 1552#64 + 8#64 = sfuWitRt + 1560#64 := by decide
    have e2 : sfuWitRt + 1552#64 + 16#64 = sfuWitRt + 1568#64 := by decide
    have e3 : sfuWitRt + 1552#64 + 24#64 = sfuWitRt + 1576#64 := by decide
    have e4 : sfuWitRt + 1552#64 + 32#64 = sfuWitRt + 1584#64 := by decide
    have e5 : sfuWitRt + 1552#64 + 40#64 = sfuWitRt + 1592#64 := by decide
    rw [e1, e2, e3, e4, e5] at h; fperm h
  have hLenSt : sfuWitStBytes.length = 216 := by simp [sfuWitStBytes, bytes64_length]
  have hLenTc : (sfuWitTcBytes sfuWitHooks).length = 120 := by
    simp [sfuWitTcBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have hLenEnv : sfuWitEnvBytes.length = 64 := by
    simp [sfuWitEnvBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have hLenHk : sfuWitHooksBytes.length = 48 := by
    simp [sfuWitHooksBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have h45 := at_append_sep_w (n1 := 64) (n2 := 48) hLenEnv hLenHk (by decide) (by decide)
    sfuWitEnv_ok_a sfuWitHooks_ok_a
  have h345 := at_append_sep_w (n1 := 120) (n2 := 112) hLenTc
    (by rw [List.length_append, hLenEnv, hLenHk]) (by decide) (by decide) sfuWitTc_ok_a h45
  have h2345 := at_append_sep_w (n1 := 216) (n2 := 232) hLenSt
    (by rw [List.length_append, List.length_append, hLenTc, hLenEnv, hLenHk])
    (by decide) (by decide) sfuWitSt_ok_a h345
  have h12345 := at_append_sep_w (n1 := 48) (n2 := 448) (by simp [metaBytes5, bytes64_length])
    (by rw [List.length_append, List.length_append, List.length_append, hLenSt, hLenTc, hLenEnv,
      hLenHk]) (by decide) (by decide) hMeta5 h2345
  have hlen496 : tail496Bytes.length = 496 := by
    simp [tail496Bytes, metaBytes5, bytes64_length, hLenSt, hLenTc, hLenEnv, hLenHk]
  have hTailOk : (lkRtMetaMem sfuWitRt rm5 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
      sfuWitEmptyCaches.mem sfuWitSt ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
        0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
      lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
      lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64)
      (tail496Bytes.At (sfuWitRt + 1552#64)) := by
    dsimp only [tail496Bytes]; simp only [List.append_assoc]; fperm h12345
  obtain ⟨m0', hm0'⟩ := region_replace_a (F := MultiHeapInv sfuWitRt regs live5 ⋆
    wit5StrObj.atPtr pStr ⋆ (wit5NmObj pStr).atPtr pNm ⋆ (wit5LpObj pNm).atPtr pLp ⋆
    wit5Sort0Obj.atPtr pSort ⋆ (wit5PropPiObj pSort).atPtr pPi) (by fperm hm5)
    (tail496Bytes.At (sfuWitRt + 1552#64)) hTailOk ⟨tail496Bytes, hlen496, rfl⟩
  have hNgMem :
      lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ((bytes64 [pNm, 0#64]).At (sfuWitSt + 24#64)) := by
    unfold lkNameGenMem; exact array64_2_w (sfuWitSt + 24#64) pNm 0#64
  obtain ⟨m0, hm0⟩ := region_replace_a
    (a := sfuWitSt + 24#64) (n := 16)
    (P := lkNameGenMem (sfuWitSt + 24#64) pNm 0#64)
    (F := MultiHeapInv sfuWitRt regs live5 ⋆ lkRtMetaMem sfuWitRt rm5 ⋆
      wit5StrObj.atPtr pStr ⋆ (wit5NmObj pStr).atPtr pNm ⋆ (wit5LpObj pNm).atPtr pLp ⋆
      wit5Sort0Obj.atPtr pSort ⋆ (wit5PropPiObj pSort).atPtr pPi ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆
      sfuWitEmptyCaches.mem sfuWitSt ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
        0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
      lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
      lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64)
    (by fperm hm0') ((bytes64 [pNm, 0#64]).At (sfuWitSt + 24#64)) hNgMem
    ⟨bytes64 [pNm, 0#64], by simp [bytes64_length], rfl⟩
  have hH_pPi : H pPi = some (wit5PropPiObj pSort) := by simp [H, LkHeapMap.insert]
  have hH_pSort : H pSort = some wit5Sort0Obj := by simp [H, LkHeapMap.insert, Ne.symm hPE]
  have hH_pLp : H pLp = some (wit5LpObj pNm) := by
    simp [H, LkHeapMap.insert, Ne.symm hPL, Ne.symm hEL]
  have hH_pNm : H pNm = some (wit5NmObj pStr) := by
    simp [H, LkHeapMap.insert, Ne.symm hPN, Ne.symm hEN, Ne.symm hLN]
  have hH_pStr : H pStr = some wit5StrObj := by
    simp [H, LkHeapMap.insert, Ne.symm hPS, Ne.symm hES, Ne.symm hLS, Ne.symm hNS]
  have hH_cases : ∀ q o, H q = some o →
      (q = pPi ∧ o = wit5PropPiObj pSort) ∨ (q = pSort ∧ o = wit5Sort0Obj) ∨
      (q = pLp ∧ o = wit5LpObj pNm) ∨ (q = pNm ∧ o = wit5NmObj pStr) ∨
      (q = pStr ∧ o = wit5StrObj) := by
    intro q o hq
    by_cases h1 : q = pPi
    · subst h1; rw [hH_pPi] at hq; injection hq with e; exact Or.inl ⟨rfl, e.symm⟩
    by_cases h2 : q = pSort
    · subst h2; rw [hH_pSort] at hq; injection hq with e; exact Or.inr (Or.inl ⟨rfl, e.symm⟩)
    by_cases h3 : q = pLp
    · subst h3; rw [hH_pLp] at hq; injection hq with e; exact Or.inr (Or.inr (Or.inl ⟨rfl, e.symm⟩))
    by_cases h4 : q = pNm
    · subst h4; rw [hH_pNm] at hq; injection hq with e
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, e.symm⟩)))
    by_cases h5 : q = pStr
    · subst h5; rw [hH_pStr] at hq; injection hq with e
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, e.symm⟩)))
    simp [H, LkHeapMap.insert, LkHeapMap.empty, h1, h2, h3, h4, h5] at hq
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
  have hscNm : (scalarToBytes i64 (LkName.str .anonymous [117]).hash).length = 8 :=
    scalarToBytes_length i64 _
  have hscSort : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 :=
    scalarToBytes_length i64 _
  have hscPi : (scalarToBytes i64 sfAsmPropPiExpr.data).length = 8 :=
    scalarToBytes_length i64 _
  have hObjWf : ∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
      live5 p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live5 mpD = some lcap := by
    intro q o hq
    rcases hH_cases q o hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hP0, hPns, hPal, by simp [wit5PropPiObj], by simp [live5, wit5PropPiObj],
        ⟨by simp [wit5PropPiObj, lkMaxCtorTag], by simp [wit5PropPiObj],
         by simp [lkMaxCtorNumObjs], by simp [wit5PropPiObj, hscPi],
         by simp [wit5PropPiObj]⟩,
        fun _ _ h => by cases h⟩
    · exact ⟨hE0, hEns, hEal, by decide,
        by simp [live5, AllocMap.insert, Ne.symm hPE, wit5Sort0Obj],
        ⟨by decide, by decide, by decide, by simp [wit5Sort0Obj, hscSort], by decide⟩,
        fun _ _ h => by cases h⟩
    · exact ⟨hL0, hLns, hLal, by simp [wit5LpObj],
        by simp [live5, AllocMap.insert, Ne.symm hPL, Ne.symm hEL, wit5LpObj],
        ⟨by simp [wit5LpObj, lkMaxCtorTag], by simp [wit5LpObj],
         by simp [lkMaxCtorNumObjs], by simp [wit5LpObj], by simp [wit5LpObj]⟩,
        fun _ _ h => by cases h⟩
    · exact ⟨hN0, hNns, hNal, by simp [wit5NmObj],
        by simp [live5, AllocMap.insert, Ne.symm hPN, Ne.symm hEN, Ne.symm hLN, wit5NmObj],
        ⟨by simp [wit5NmObj, lkMaxCtorTag], by simp [wit5NmObj],
         by simp [lkMaxCtorNumObjs], by simp [wit5NmObj, hscNm], by simp [wit5NmObj]⟩,
        fun _ _ h => by cases h⟩
    · exact ⟨hS0, hSns, hSal, by decide,
        by simp [live5, AllocMap.insert, Ne.symm hPS, Ne.symm hES, Ne.symm hLS, Ne.symm hNS,
          wit5StrObj],
        ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
        fun _ _ h => by cases h⟩
  have hObjsAt : (MultiHeapInv sfuWitRt regs live5 ⋆ lkRtMetaMem sfuWitRt rm5 ⋆
      lkDelStackMem rm5 [] [] 0 ⋆ lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ sfAsmWit5Frest pNm) m0 := by
    unfold lkDelStackMem sfAsmWit5Frest
    simp only [addrs, lkHeapObjsMem, hH_pStr, hH_pNm, hH_pLp, hH_pSort, hH_pPi, rm5,
      ↓reduceIte, sep_emp]
    have h1 : (LkPersistMem LkPersistMap.empty ⋆
        (MultiHeapInv sfuWitRt regs live5 ⋆ lkRtMetaMem sfuWitRt rm5 ⋆
         wit5StrObj.atPtr pStr ⋆ (wit5NmObj pStr).atPtr pNm ⋆ (wit5LpObj pNm).atPtr pLp ⋆
         wit5Sort0Obj.atPtr pSort ⋆ (wit5PropPiObj pSort).atPtr pPi ⋆
         cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
         cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
         sfuWitEmptyCaches.mem sfuWitSt ⋆
         cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
         lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
           0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
         lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
         lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64)) m0 := by
      refine sep_mono (fun _ h => ⟨[], List.nodup_nil, fun _ => by simp [LkPersistMap.empty],
        fun _ _ h0 => by simp [LkPersistMap.empty] at h0, h⟩) ?_
      change (emp ⋆ _) m0; rw [emp_sep]; fperm hm0
    dsimp only [rm5] at h1 ⊢; fperm h1
  have hTwoZone : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty AllocMap.empty ⋆
      sfAsmWit5Frest pNm) m0 := by
    have hCore : (LkZoneCoreInv sfuWitRt H [] LkHeapMap.empty 0 AllocMap.empty 0 ⋆
        (LkPersistMem LkPersistMap.empty ⋆ sfAsmWit5Frest pNm)) m0 := by
      refine sep_mono (P' := LkZoneCoreInv sfuWitRt H [] LkHeapMap.empty 0 AllocMap.empty 0)
        (fun _ hc =>
        ⟨regs, live5, rm5, addrs, [], 0, hndA, List.nodup_nil, (fun _ => Or.inr rfl), hdomA,
         (fun _ => by simp [LkHeapMap.empty]), rfl, Nat.le_refl 0, Nat.le_refl 0, rfl,
         (fun _ => ⟨rfl, rfl, rfl⟩), (fun h => absurd h (by decide)),
         (fun _ _ h => by simp [AllocMap.empty] at h),
         (fun q o ho => ho.elim (hObjWf q o) (fun h2 => by simp [LkHeapMap.empty] at h2)),
         (fun p => by
           constructor
           · rintro ⟨c, hlive⟩
             by_cases h1 : p = pPi; · subst h1; exact Or.inl (by simp [addrs])
             by_cases h2 : p = pSort; · subst h2; exact Or.inl (by simp [addrs])
             by_cases h3 : p = pLp; · subst h3; exact Or.inl (by simp [addrs])
             by_cases h4 : p = pNm; · subst h4; exact Or.inl (by simp [addrs])
             by_cases h5 : p = pStr; · subst h5; exact Or.inl (by simp [addrs])
             simp [live5, AllocMap.insert, AllocMap.empty, h1, h2, h3, h4, h5] at hlive
           · rintro (hp | hp | ⟨h0, _⟩ | ⟨_, h⟩ | ⟨q, o, _, ho, hmpz⟩)
             · simp only [addrs, List.mem_cons, List.not_mem_nil, or_false] at hp
               rcases hp with rfl | rfl | rfl | rfl | rfl
               · exact ⟨48, (hObjWf _ _ hH_pStr).2.2.2.2.1⟩
               · exact ⟨32, (hObjWf _ _ hH_pNm).2.2.2.2.1⟩
               · exact ⟨32, (hObjWf _ _ hH_pLp).2.2.2.2.1⟩
               · exact ⟨32, (hObjWf _ _ hH_pSort).2.2.2.2.1⟩
               · exact ⟨48, (hObjWf _ _ hH_pPi).2.2.2.2.1⟩
             · cases hp
             · exact absurd h0 (by decide)
             · simp [AllocMap.empty] at h
             · rcases ho with h1 | h2
               · rcases hH_cases q o h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
                   ⟨_, rfl⟩ <;> cases hmpz
               · simp [LkHeapMap.empty] at h2),
         hc⟩) (by fperm hObjsAt)
    have hZ : ((LkZoneCoreInv sfuWitRt H [] LkHeapMap.empty 0 AllocMap.empty 0 ⋆
        LkPersistMem LkPersistMap.empty) ⋆ sfAsmWit5Frest pNm) m0 := by fperm hCore
    exact sep_mono (fun _ hx => ⟨fun _ => Or.inr rfl, hx⟩) hZ
  exact ⟨pStr, pNm, pLp, pSort, pPi, H, m0, hS0, hSns, hN0, hNns, hNS, hL0, hLns, hLS, hLN,
    hE0, hEns, hES, hEN, hEL, hP0, hPns, hPS, hPN, hPL, hPE, hH_pPi, hH_pSort, hH_pLp, hH_pNm,
    hH_pStr, hH_cases, fun q o hq => ⟨(hObjWf q o hq).1, (hObjWf q o hq).2.1⟩, hTwoZone⟩

public section

/-- Zero-assumption concrete `(VBudget.top, oc := False)` `SfUnifiedCicMeta` witness on
`(VEnv.empty, lkEnvEmpty)` for any `InBoundWf` (shared across ALL Wave-E meta structures!). -/
theorem sfAsmWit_empty_cicMeta_top (InBound : Nat → Prop) (hIB : InBoundWf InBound) :
    SfUnifiedCicMeta InBound VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False) lkEnvEmpty := by
  have hwf : WFStd3CastB InBound VBudget.top VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False) :=
    .empty rfl fun _ _ h => h
  have hpi : DefEqsPiInvCastB InBound VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False) :=
    fun _ _ h => False.elim h
  have happ : DefEqsAppInvCastB InBound VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False) :=
    fun _ _ h => False.elim h
  have hconst : DefEqsConstInvB VBudget.top VEnv.empty := fun _ _ h => False.elim h
  have hsort : DefEqsSortInvCastB InBound VBudget.top VEnv.empty := fun _ _ h => False.elim h
  have hcast : TcCastMeta InBound VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False) lkEnvEmpty :=
    ⟨hIB, tcEnvMetaCastB_of_wfStd3CastB_exact hwf hpi happ hconst,
      fun h => False.elim h, fun h => isDefEqCastB_sort_inv hsort h⟩
  have htrEmpty : TrEnv' lkEnvEmpty VEnv.empty :=
    { env_wf := VEnv.WFStd3.toWF .empty
      consts_tr := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h
      quot_tr := fun h => by simp [lkEnvEmpty] at h
      defns_tr := fun _ _ h _ => by simp [LkEnv.findDefn?, LkEnv.find?, lkEnvEmpty] at h }
  have hNoConst : ∀ {U v Γ c ls T},
      HasTypeCastB InBound VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False) U v Γ (.const c ls) T →
      False := fun h => by
    obtain ⟨_, hvc, _⟩ := isDefEqCastB_const_inv hconst h
    simp [VEnv.empty] at hvc
  have hNoAppNatSucc : ∀ {U v Γ a A},
      HasTypeCastB InBound VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False) U v Γ
        (.app vNatSucc a) A → False := fun h => by
    obtain ⟨_, _, hfT, _⟩ := isDefEqCastB_app_inv hwf.closed happ (fun hc => False.elim hc) h
    exact hNoConst hfT
  have hNoLitNat : ∀ {U v Γ n A},
      HasTypeCastB InBound VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False) U v Γ
        (trNatLit n) A → False := by
    intro U v Γ n A h
    cases n with
    | zero => exact hNoConst h
    | succ k => exact hNoAppNatSucc h
  exact
    { castMeta := hcast
      trEnv := htrEmpty
      defEqs_const_inv := hconst
      safe_defns := fun _ _ h => by simp [LkEnv.findDefn?, LkEnv.find?, lkEnvEmpty] at h
      nat_const_of_lit := fun h => False.elim (hNoLitNat h)
      nat_const_of_succ := fun h => False.elim (hNoAppNatSucc h)
      nat_lit_ty := fun h => absurd rfl h
      str_lit_ty := fun h => absurd rfl h
      nat_type := fun h => absurd rfl h
      str_type := fun h => absurd rfl h
      nat_succ_ty := fun h => absurd rfl h
      nat_succ_arg_ty := fun h => False.elim (hNoAppNatSucc h)
      bool_true_no_us := fun h => False.elim (hNoConst h)
      delta_defn_castB := fun h => by simp [LkEnv.find?, lkEnvEmpty] at h }

/-- Concrete `(VBudget.top, oc := False)` `5`-object witness with explicit empty caches
`sfuWitEmptyCaches` (used by both `sfAsmWit_nonempty_5obj_inv_top` and `UnivTcTotalTermWitness`).
-/
theorem sfAsmWit_nonempty_5obj_inv_top_empty_caches :
    ∃ (pNm pLp pSort pPropPi : BitVec 64) (H : LkHeapMap) (m0 : Mem 64),
      let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
      let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty (fun _ => 0)
          (fun _ => True) :=
        { base :=
            { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
              envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
              rtNe := by decide, tc8Ne := by decide }
          R_env := rcUnit pLp
          envPNe := by decide }
      SfUnifiedCicMeta (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty ∧
      LiveNameIn H pNm (.str .anonymous [117]) ∧
      LiveLpsIn H pLp [.str .anonymous [117]] ∧
      LiveExprIn H pSort (.sort .zero) ∧
      LiveExprIn H pPropPi sfAsmPropPiExpr ∧
      SfAssemblyHeapWf H ∧
      (∃ (dyn : SfTcDyn) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName),
        let cs := sfuWitEmptyCaches
        let R_pin : BitVec 64 → Nat := fun _ => 0
        (∀ p, cs.bufLive p = none ∨ AllocMap.empty p = none) ∧
        LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkHeapTcWf cfg.base.M H ∧
        UnivTcWhnfDeepWpBase.LkHeapMpzWf H ∧
        LkHeapMpzBoundWf H ∧ (∀ p o, H p = some o → LkObjCsSzWf o) ∧
        LkRcInv H (fun p => (sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
          rcFull cfg.R_env (rcAdd1 (rcUnit pPropPi) pSort) p) ∧
        (∀ p, rcSupp (fun q => (sfTcCachesMapRc cs q + R_pin q + rcUnit ngPfx q) +
          rcFull cfg.R_env (rcAdd1 (rcUnit pPropPi) pSort) q) p → LkLiveObjAtH H p) ∧
        SfUnifiedCachesWf (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty [] (fun _ => 0)
          SfFVarStore.empty H R_pin cs ∧
        dyn.fl.toNat ≤ 100 ∧ dyn.head = 1#64 ∧ dyn.lpP = 1#64 ∧ LiveNameIn H ngPfx pfxNm ∧
        (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive AllocMap.empty)
          ⋆ lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
              cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
              dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax
          ⋆ cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool
          ⋆ cell64 (cfg.base.st + 16#64) cfg.base.envP
          ⋆ lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx
          ⋆ cs.mem cfg.base.st
          ⋆ cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer)
          ⋆ lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkEnvEmpty
          ⋆ SfUnifiedHooksMem cfg sfMissCodeSpecEnv ⋆ emp) m0) ∧
      SfUnifiedTcBodyAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
        (rcAdd1 (rcUnit pPropPi) pSort) AllocMap.empty emp .empty [] 100 m0 ∧
      SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
        (rcAdd1 (rcUnit pPropPi) pSort, AllocMap.empty, emp) .empty [] 100 m0 ∧
      SfAssemblyInvH cfg sfMissCodeSpecEnv H ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m0 ∧
      (∃ eo, H pSort = some eo ∧ eo.hdr.rc = 3#32) ∧
      denVOfHC (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty [] (fun _ => 0) H .empty
        pSort (.sort .zero) ∧
      HasTypeCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc 0 (fun _ => 0) []
        (.sort .zero) (.sort (.succ .zero)) ∧
      denVOfHC (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty [] (fun _ => 0) H .empty
        pPropPi (.forallE (.sort .zero) (.sort .zero)) ∧
      HasTypeCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc 0 (fun _ => 0) []
        (.forallE (.sort .zero) (.sort .zero)) (.sort (.succ .zero)) ∧
      TrExprCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty [] (fun _ => 0) .empty
        sfAsmPropPiExpr (.forallE (.sort .zero) (.sort .zero)) := by
  let budC : VBudget := VBudget.top
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  have hMeta : SfUnifiedCicMeta (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty :=
    sfAsmWit_empty_cicMeta_top (fun k => k ≤ 8) inBoundWf_le8
  obtain ⟨pStr, pNm, pLp, pSort, pPi, H, m0, hS0, hSns, hN0, hNns, hNS, hL0, hLns, hLS, hLN,
    hE0, hEns, hES, hEN, hEL, hP0, hPns, hPS, hPN, hPL, hPE, hH_pPi, hH_pSort, hH_pLp, hH_pNm,
    hH_pStr, hH_cases, hwfH, hTwoZone⟩ := sfAsmWit_5obj_twoZone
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
  have hscNm : (scalarToBytes i64 (LkName.str .anonymous [117]).hash).length = 8 :=
    scalarToBytes_length i64 _
  have hscSort : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 :=
    scalarToBytes_length i64 _
  have hscPi : (scalarToBytes i64 sfAsmPropPiExpr.data).length = 8 :=
    scalarToBytes_length i64 _
  let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty (fun _ => 0)
      (fun _ => True) :=
    { base :=
        { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
          rtNe := by decide, tc8Ne := by decide }
      R_env := rcUnit pLp
      envPNe := by decide }
  let dyn : SfTcDyn :=
    ⟨1#64, 0#64, 0#32, 1#64, 0#64, 100#64, 100#64, 0#32, 0#32, 0#64, 0#64, 0#64⟩
  have hbufEmp : allocMapUnion sfuWitEmptyCaches.bufLive AllocMap.empty = AllocMap.empty := by
    funext q; simp [allocMapUnion, sfuWitEmptyCaches, sfuWitEmptyMap, sfuWitEmptyPset,
      SfTcCaches.bufLive, AllocMap.empty]
  have hEnvLift : lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty =
      lkEnvLiveMemVerCov H cfg.R_env sfuWitEnvP 0#64 lkEnvEmpty := by
    funext m'; apply propext; constructor <;>
    · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, sl, h10, h11, h12, h13, h14, h15, h16⟩, hv, hp⟩
      exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, sl, h10, h11, h12, h13,
        fun ent hmem hst => by
          obtain ⟨nm, ci, _, _, _, _, hf⟩ := h14 ent hmem hst; simp [LkEnv.find?, lkEnvEmpty] at hf,
        fun nm ci hf => by simp [LkEnv.find?, lkEnvEmpty] at hf, h16⟩, hv, hp⟩
  have hHooksNe : cfg.base.hooks ≠ 0#64 := show sfuWitHooks ≠ 0#64 by decide
  have hSound := sfUnifiedModeVAccelSound_miss_witness cfg hHooksNe
  have hMem0 : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
        (allocMapUnion sfuWitEmptyCaches.bufLive AllocMap.empty) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) pNm 0#64 ⋆
       sfuWitEmptyCaches.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkEnvEmpty ⋆
       SfUnifiedHooksMem cfg sfMissCodeSpecEnv ⋆ emp) m0 := by
    rw [hbufEmp, sep_emp, ← hEnvLift]
    have hH := sep_mono (P' := SfUnifiedHooksMem cfg sfMissCodeSpecEnv)
      (fun _ hx => Or.inr ⟨hHooksNe, 0x90000#64, 0#64, 0#32, 1#32, 0#64, 0#64, 0#64, hx, hSound⟩)
      (by unfold sfAsmWit5Frest at hTwoZone; fperm hTwoZone :
        (lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ _) m0)
    dsimp only [cfg, dyn]; fperm hH
  have hndH : LkHeapNoDanglingH H := fun q o hq c hc => by
    rcases hH_cases q o hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [wit5PropPiObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨_, hH_pSort⟩)
      · exact Or.inr (Or.inr ⟨_, hH_pSort⟩)
    · simp only [wit5Sort0Obj, LkObjPayload.children, List.mem_singleton] at hc
      subst hc; exact Or.inr (Or.inl (by decide))
    · simp only [wit5LpObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inr ⟨_, hH_pNm⟩)
      · exact Or.inr (Or.inl (by decide))
    · simp only [wit5NmObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨_, hH_pStr⟩)
    · simp [wit5StrObj, LkObjPayload.children] at hc
  have hBadTag : ∀ {q tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty q tag objs sc →
      tag ≠ 1 → tag ≠ 3 → tag ≠ 7 → False := fun {q tag _ _} hc ht1 ht3 ht7 => by
    rcases hc with ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · rcases hH_cases q o ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ht7 (by simp [wit5PropPiObj] at ht; omega)
      · exact ht3 (by simp [wit5Sort0Obj] at ht; omega)
      · exact ht1 (by simp [wit5LpObj] at ht; omega)
      · exact ht1 (by simp [wit5NmObj] at ht; omega)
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
        intro q ⟨_, dp, bp, hc, _, hd, hb⟩
        exact ⟨Nat.zero_le _, ⟨(ihd dp hd).2, (ihb bp hb).2⟩⟩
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
      exact ⟨by simp [wit5PropPiObj, hscPi], by simp [wit5PropPiObj]⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [wit5Sort0Obj, hscSort], by decide⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [wit5LpObj], by simp [wit5LpObj]⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [wit5NmObj, hscNm], by simp [wit5NmObj]⟩
    · cases hpy
  have hrcInv : LkRcInv H (fun p => (sfTcCachesMapRc sfuWitEmptyCaches p + 0 + rcUnit pNm p) +
      rcFull cfg.R_env (rcAdd1 (rcUnit pPi) pSort) p) := by
    refine ⟨addrs, hndA, hdomA, fun q o hq => Or.inr ⟨?_,
      by rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
           simp [wit5PropPiObj, wit5Sort0Obj, wit5LpObj, wit5NmObj, wit5StrObj],
      by rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
           simp [wit5PropPiObj, wit5Sort0Obj, wit5LpObj, wit5NmObj, wit5StrObj]⟩⟩
    have hMap0 : ∀ x, sfTcCachesMapRc sfuWitEmptyCaches x = 0 := fun x => by
      simp [sfTcCachesMapRc, sfuWitEmptyCaches, sfuWitEmptyMap, sfMapSlotRc]
    have h1Ne : ∀ x, isTaggedScalar x = false → x ≠ 1#64 := fun x hx h1 => by
      subst h1; exact absurd hx (by decide)
    rcases hH_cases q o hq with ⟨hqEq, rfl⟩ | ⟨hqEq, rfl⟩ | ⟨hqEq, rfl⟩ | ⟨hqEq, rfl⟩ | ⟨hqEq, rfl⟩
    · rw [hqEq]
      simp only [lkInDeg, addrs, hH_pStr, hH_pNm, hH_pLp, hH_pSort, hH_pPi, wit5StrObj, wit5NmObj,
        wit5LpObj, wit5Sort0Obj, wit5PropPiObj, LkObjPayload.children, List.count_cons,
        List.count_nil, hMap0, rcUnit, rcAdd1, rcFull, cfg,
        beq_eq_false_iff_ne.mpr (h1Ne pPi hPns).symm, beq_eq_false_iff_ne.mpr hPS.symm,
        beq_eq_false_iff_ne.mpr hPN.symm, beq_eq_false_iff_ne.mpr hPE.symm,
        ite_eq_right hPN, ite_eq_right hPL, ite_eq_right hPE, ↓reduceIte]; decide
    · rw [hqEq]
      simp only [lkInDeg, addrs, hH_pStr, hH_pNm, hH_pLp, hH_pSort, hH_pPi, wit5StrObj, wit5NmObj,
        wit5LpObj, wit5Sort0Obj, wit5PropPiObj, LkObjPayload.children, List.count_cons,
        List.count_nil, hMap0, rcUnit, rcAdd1, rcFull, cfg, beq_self_eq_true,
        beq_eq_false_iff_ne.mpr (h1Ne pSort hEns).symm, beq_eq_false_iff_ne.mpr hES.symm,
        beq_eq_false_iff_ne.mpr hEN.symm, ite_eq_right hEN,
        ite_eq_right hEL, ite_eq_right hPE.symm, ↓reduceIte]; decide
    · rw [hqEq]
      simp only [lkInDeg, addrs, hH_pStr, hH_pNm, hH_pLp, hH_pSort, hH_pPi, wit5StrObj, wit5NmObj,
        wit5LpObj, wit5Sort0Obj, wit5PropPiObj, LkObjPayload.children, List.count_cons,
        List.count_nil, hMap0, rcUnit, rcAdd1, rcFull, cfg,
        beq_eq_false_iff_ne.mpr (h1Ne pLp hLns).symm, beq_eq_false_iff_ne.mpr hLS.symm,
        beq_eq_false_iff_ne.mpr hLN.symm, beq_eq_false_iff_ne.mpr hEL,
        ite_eq_right hLN, ite_eq_right hPL.symm, ite_eq_right hEL.symm, ↓reduceIte]
      decide
    · rw [hqEq]
      simp only [lkInDeg, addrs, hH_pStr, hH_pNm, hH_pLp, hH_pSort, hH_pPi, wit5StrObj, wit5NmObj,
        wit5LpObj, wit5Sort0Obj, wit5PropPiObj, LkObjPayload.children, List.count_cons,
        List.count_nil, hMap0, rcUnit, rcAdd1, rcFull, cfg, beq_self_eq_true,
        beq_eq_false_iff_ne.mpr (h1Ne pNm hNns).symm, beq_eq_false_iff_ne.mpr hNS.symm,
        beq_eq_false_iff_ne.mpr hEN, ite_eq_right hLN.symm, ite_eq_right hPN.symm,
        ite_eq_right hEN.symm, ↓reduceIte]; decide
    · rw [hqEq]
      simp only [lkInDeg, addrs, hH_pStr, hH_pNm, hH_pLp, hH_pSort, hH_pPi, wit5StrObj, wit5NmObj,
        wit5LpObj, wit5Sort0Obj, wit5PropPiObj, LkObjPayload.children, List.count_cons,
        List.count_nil, hMap0, rcUnit, rcAdd1, rcFull, cfg, beq_self_eq_true,
        beq_eq_false_iff_ne.mpr (h1Ne pStr hSns).symm, beq_eq_false_iff_ne.mpr hNS,
        beq_eq_false_iff_ne.mpr hES, ite_eq_right hNS.symm,
        ite_eq_right hLS.symm, ite_eq_right hPS.symm, ite_eq_right hES.symm]; decide
  have hRlive : ∀ p, rcSupp (fun q => (sfTcCachesMapRc sfuWitEmptyCaches q + 0 + rcUnit pNm q) +
      rcFull cfg.R_env (rcAdd1 (rcUnit pPi) pSort) q) p → LkLiveObjAtH H p := by
    intro p hp; unfold rcSupp rcUnit rcAdd1 sfTcCachesMapRc sfMapSlotRc rcFull at hp
    simp only [sfuWitEmptyCaches, sfuWitEmptyMap, cfg] at hp
    by_cases h1 : p = pNm; · subst h1; exact Or.inr (Or.inr ⟨_, hH_pNm⟩)
    by_cases h2 : p = pLp; · subst h2; exact Or.inr (Or.inr ⟨_, hH_pLp⟩)
    by_cases h3 : p = pPi; · subst h3; exact Or.inr (Or.inr ⟨_, hH_pPi⟩)
    by_cases h4 : p = pSort; · subst h4; exact Or.inr (Or.inr ⟨_, hH_pSort⟩)
    simp only [rcUnit, h1, h2, h3, h4, ↓reduceIte] at hp; omega
  have hCachesWfH : SfUnifiedCachesWf (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty [] (fun _ => 0)
      SfFVarStore.empty H (fun _ => 0) sfuWitEmptyCaches := by
    have hM : sfuWitEmptyMap.Wf := ⟨Nat.zero_le _, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl,
      fun h => absurd rfl h⟩
    have hP : sfuWitEmptyPset.Wf := ⟨Nat.zero_le _, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl,
      fun h => absurd rfl h⟩
    refine ⟨hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
      hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
      hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
      hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
      hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
      hP, (fun _ h => by cases h), (fun _ h _ => by cases h), (fun _ h _ => by cases h),
      hP, (fun _ h => by cases h), (fun _ h _ => by cases h), (fun _ h _ => by cases h)⟩
  have hLiveNm : LiveNameIn H pNm (.str .anonymous [117]) :=
    ⟨1#64, pStr, ⟨hN0, hNns, Or.inl ⟨wit5NmObj pStr, hH_pNm, rfl, rfl, rfl⟩⟩, rfl,
      ⟨hS0, hSns, by decide, Or.inl ⟨wit5StrObj, 2, 2, 1, hH_pStr, rfl, rfl, rfl⟩⟩⟩
  have hLiveLp : LiveLpsIn H pLp [.str .anonymous [117]] :=
    ⟨pNm, 1#64, ⟨hL0, hLns, Or.inl ⟨wit5LpObj pNm, hH_pLp, rfl, rfl, rfl⟩⟩, hLiveNm, rfl⟩
  have hLiveSort : LiveExprIn H pSort (.sort .zero) :=
    ⟨1#64, ⟨hE0, hEns, Or.inl ⟨wit5Sort0Obj, hH_pSort, rfl, rfl, rfl⟩⟩, rfl,
      by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hLivePi : LiveExprIn H pPi sfAsmPropPiExpr :=
    ⟨1#64, pSort, pSort, ⟨hP0, hPns, Or.inl ⟨wit5PropPiObj pSort, hH_pPi, rfl, rfl, rfl⟩⟩,
      rfl, hLiveSort, hLiveSort⟩
  have hAsmWf : SfAssemblyHeapWf H := by
    have hLvl0 : ∀ q u, LiveLevelIn H q u → u = .zero := by
      intro q u hu; cases u with
      | zero => rfl
      | succ _ =>
        rcases hu with ⟨_, ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _⟩
        · rcases hH_cases q o ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · cases hpay
          · simp [wit5Sort0Obj] at ht
          · cases hpay
          · cases hpay
          · cases hpay
        · cases hp
      | max _ _ =>
        rcases hu with ⟨_, _, ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _⟩
        · rcases hH_cases q o ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            first | cases hpay | simp [wit5NmObj] at ht
        · cases hp
      | imax _ _ =>
        rcases hu with ⟨_, _, ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _⟩
        · rcases hH_cases q o ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            first | cases hpay | simp [wit5NmObj] at ht
        · cases hp
      | param _ =>
        rcases hu with ⟨_, ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _⟩
        · rcases hH_cases q o ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            first | cases hpay | simp [wit5Sort0Obj] at ht
        · cases hp
      | mvar _ =>
        rcases hu with ⟨_, ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _⟩
        · rcases hH_cases q o ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            first | cases hpay | simp [wit5Sort0Obj] at ht
        · cases hp
    refine ⟨fun q u hu => by rw [hLvl0 q u hu]; decide,
      fun q e he => by
        cases e with
        | app _ _ =>
          rcases he with ⟨_, _, hc, _⟩
          exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
        | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => simp [lkExprAppNumArgs],
      fun q ci hci => by
        obtain ⟨tag, vp, hc, _⟩ := liveCInfoIn_tag_d hci
        rcases hc with ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩
        · rcases hH_cases q o ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · cases hpay
          · injection hpay with _ hsc
            have h0 := congrArg List.length hsc; rw [hscSort] at h0; cases h0
          · cases hpay
          · cases hpay
          · cases hpay
        · simp [LkPersistMap.empty] at hp,
      fun q ls hls u hu => by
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
          · cases hp⟩
  have hNoNonEmptyCtx : ∀ (Δ0 : VLCtx) p,
      LiveVLCtxChainWfCastB (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty [] (fun _ => 0) H p
        Δ0.entries → Δ0 = .empty ∧ p = 1#64 := fun Δ0 p h => by
    rcases Δ0 with ⟨es⟩
    cases es with
    | nil => exact ⟨rfl, h⟩
    | cons e0 _ =>
      rcases e0 with ⟨_, decl⟩
      cases decl with
      | vlam _ =>
        rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩
        exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
      | vlet _ _ =>
        rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩
        exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
  have hBody : SfUnifiedTcBodyAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
      (rcAdd1 (rcUnit pPi) pSort) AllocMap.empty emp .empty [] 100 m0 :=
    ⟨dyn, sfuWitEmptyCaches, fun _ => 0, pNm, 0#64, .str .anonymous [117], fun _ => Or.inr rfl,
      hwfH, hndH, htcH, hmpzH, hmpzBH, hcs0H, hrcInv, hRlive, hCachesWfH, by decide,
      sfCtxCompatCastB_empty, trivial, rfl,
      fun Δ0 p h => (hNoNonEmptyCtx Δ0 p h).1 ▸ sfCtxCompatCastB_empty,
      fun Δ0 p1 p2 h1 h2 => (hNoNonEmptyCtx Δ0 p1 h1).2.trans (hNoNonEmptyCtx Δ0 p2 h2).2.symm,
      rfl, hLiveNm, hMem0⟩
  have hInvU : SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
      (rcAdd1 (rcUnit pPi) pSort, AllocMap.empty, emp) .empty [] 100 m0 :=
    sfUnifiedTcBodyAt_to_sfUnifiedInvAt_empty (lkExtFramed_empty emp) (fun _ h => Or.inl h) hBody
  have hInvA :
      SfAssemblyInvH cfg sfMissCodeSpecEnv H ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m0 :=
    sfAssemblyInvH_of_body hBody hAsmWf (fun _ h => by cases h)
  have hSortTy : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
      (.sort .zero) (.sort (.succ .zero)) :=
    IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide)
  have hPiTy : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
      (.forallE (.sort .zero) (.sort .zero)) (.sort (.succ .zero)) := by
    have hB : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) [.sort .zero]
        (.sort .zero) (.sort (.succ .zero)) :=
      IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide)
    have hSortEq : IsDefEqCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
        (.sort (.imax (.succ .zero) (.succ .zero))) (.sort (.succ .zero))
        (.sort (.succ (.imax (.succ .zero) (.succ .zero)))) :=
      IsDefEqCastB.sortDF ⟨trivial, trivial⟩ trivial (fun _ => rfl) (by decide)
    exact IsDefEqCastB.defeq (by decide) hSortEq
      (IsDefEqCastB.forallEDF (by decide) (by decide) hSortTy hB)
  have hTrPiS : TrExprS VEnv.empty lkEnvEmpty [] .empty sfAsmPropPiExpr
      (.forallE (.sort .zero) (.sort .zero)) := .forallE (.sort rfl) (.sort rfl)
  have hEqvPi := trExprCastBS_noLetProj_equiv (InBound := fun k => k ≤ 8) (bud := budC)
    (env := VEnv.empty) (oc := oc) (lkenv := lkEnvEmpty) (lps := []) (v := fun _ => 0)
    (Δ := .empty) (eE := sfAsmPropPiExpr) (e' := .forallE (.sort .zero) (.sort .zero))
    (by simp [sfAsmPropPiExpr, lkExprNoLetProj])
  exact ⟨pNm, pLp, pSort, pPi, H, m0, hMeta, hLiveNm, hLiveLp, hLiveSort, hLivePi,
    hAsmWf,
    ⟨dyn, pNm, 0#64, .str .anonymous [117], fun _ => Or.inr rfl, hwfH, hndH, htcH, hmpzH, hmpzBH,
      hcs0H, hrcInv, hRlive, hCachesWfH, by decide, rfl, rfl, hLiveNm, hMem0⟩,
    hBody, hInvU, hInvA, ⟨wit5Sort0Obj, hH_pSort, rfl⟩,
    ⟨.sort .zero, hLiveSort, rfl, ⟨fun _ _ _ _ => .sort, trivial⟩, .sort rfl⟩,
    hSortTy,
    ⟨sfAsmPropPiExpr, hLivePi, rfl, hEqvPi.2, hTrPiS⟩,
    hPiTy,
    hEqvPi.1.mpr hTrPiS⟩

/-- Concrete `(VBudget.top, oc := False)` version of `sfAsmWit_nonempty_5obj_inv` so every
Wave-E meta structure and boundary in `UnivTcFullAssemblyWpWitness2` shares ONE exact
`(VBudget.top, fun _ _ _ _ _ _ => False, H, m0)`! -/
theorem sfAsmWit_nonempty_5obj_inv_top :
    ∃ (pNm pLp pSort pPropPi : BitVec 64) (H : LkHeapMap) (m0 : Mem 64),
      let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
      let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty (fun _ => 0)
          (fun _ => True) :=
        { base :=
            { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
              envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
              rtNe := by decide, tc8Ne := by decide }
          R_env := rcUnit pLp
          envPNe := by decide }
      SfUnifiedCicMeta (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty ∧
      LiveNameIn H pNm (.str .anonymous [117]) ∧
      LiveLpsIn H pLp [.str .anonymous [117]] ∧
      LiveExprIn H pSort (.sort .zero) ∧
      LiveExprIn H pPropPi sfAsmPropPiExpr ∧
      SfAssemblyHeapWf H ∧
      SfUnifiedTcBodyAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
        (rcAdd1 (rcUnit pPropPi) pSort) AllocMap.empty emp .empty [] 100 m0 ∧
      SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
        (rcAdd1 (rcUnit pPropPi) pSort, AllocMap.empty, emp) .empty [] 100 m0 ∧
      SfAssemblyInvH cfg sfMissCodeSpecEnv H ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m0 ∧
      (∃ eo, H pSort = some eo ∧ eo.hdr.rc = 3#32) ∧
      denVOfHC (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty [] (fun _ => 0) H .empty
        pSort (.sort .zero) ∧
      HasTypeCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc 0 (fun _ => 0) []
        (.sort .zero) (.sort (.succ .zero)) ∧
      denVOfHC (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty [] (fun _ => 0) H .empty
        pPropPi (.forallE (.sort .zero) (.sort .zero)) ∧
      HasTypeCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc 0 (fun _ => 0) []
        (.forallE (.sort .zero) (.sort .zero)) (.sort (.succ .zero)) ∧
      TrExprCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty [] (fun _ => 0) .empty
        sfAsmPropPiExpr (.forallE (.sort .zero) (.sort .zero)) :=
  let ⟨pNm, pLp, pSort, pPi, H, m0, h1, h2, h3, h4, h5, h6, _, hRest⟩ :=
    sfAsmWit_nonempty_5obj_inv_top_empty_caches
  ⟨pNm, pLp, pSort, pPi, H, m0, h1, h2, h3, h4, h5, h6, hRest⟩

/-- **Genuine `0`-Hypothesis `5`-Object `c0MultiHeapMod` Non-Empty Live Heap (`Sort 0` +
`Prop → Prop`!)**:
Constructs a real finite `Mem 64` via the verified `c0MultiHeapMod` allocator holding `pStr = "u"`,
`pNm = .str .anonymous "u"`, `pLp = [u]`, `pSort = .sort .zero` (`rc = 3#32`), and
`pPropPi = Prop → Prop` (`rc = 1#32`), and proves ALL unified invariants simultaneously! -/
theorem sfAsmWit_nonempty_5obj_inv :
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pNm pLp pSort pPropPi : BitVec 64) (H : LkHeapMap) (m0 : Mem 64),
      let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty (fun _ => 0)
          (fun _ => True) :=
        { base :=
            { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
              envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
              rtNe := by decide, tc8Ne := by decide }
          R_env := rcUnit pLp
          envPNe := by decide }
      SfUnifiedCicMeta (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty ∧
      LiveNameIn H pNm (.str .anonymous [117]) ∧
      LiveLpsIn H pLp [.str .anonymous [117]] ∧
      LiveExprIn H pSort (.sort .zero) ∧
      LiveExprIn H pPropPi sfAsmPropPiExpr ∧
      SfAssemblyHeapWf H ∧
      SfUnifiedTcBodyAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
        (rcAdd1 (rcUnit pPropPi) pSort) AllocMap.empty emp .empty [] 100 m0 ∧
      SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
        (rcAdd1 (rcUnit pPropPi) pSort, AllocMap.empty, emp) .empty [] 100 m0 ∧
      SfAssemblyInvH cfg sfMissCodeSpecEnv H ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m0 ∧
      (∃ eo, H pSort = some eo ∧ eo.hdr.rc = 3#32) ∧
      denVOfHC (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty [] (fun _ => 0) H .empty
        pSort (.sort .zero) ∧
      HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
        (.sort .zero) (.sort (.succ .zero)) ∧
      denVOfHC (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty [] (fun _ => 0) H .empty
        pPropPi (.forallE (.sort .zero) (.sort .zero)) ∧
      HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
        (.forallE (.sort .zero) (.sort .zero)) (.sort (.succ .zero)) ∧
      TrExprCastB (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty [] (fun _ => 0) .empty
        sfAsmPropPiExpr (.forallE (.sort .zero) (.sort .zero)) :=
  let ⟨pNm, pLp, pSort, pPi, H, m0, h⟩ := sfAsmWit_nonempty_5obj_inv_top
  ⟨VBudget.top, fun _ _ _ _ _ _ => False, pNm, pLp, pSort, pPi, H, m0, h⟩

/-! ## 2. Real `804 + 336`-Fn Zero-Mock Compiled Execution (`Sort 0` + `Prop → Prop`, `0` Hyps!) -/

/-- **Zero-Hypothesis Concrete `804 + 336`-Fn Compiled-C0 Execution Witness on `Sort 0` +
`Prop → Prop`**:
Directly executes REAL compiled C0 functions inside zero-shadowing `sfAssemblyCompiledEnv
sfMissCodeSpecEnv` / `sfAssemblyCoreCompiledEnv sfMissCodeSpecEnv` (backed by
`sfAssemblyCompiledEnv_sound`, `0` mocks, `0` `Γalg`!) on our `5`-object `c0MultiHeapMod` memory
`m0` (with live `lkNameGenMem (sfuWitSt + 24#64) pNm 0#64`):
- `lk_obj_tag` returning `3#32` on `pSort` and `7#32` on `pPropPi`,
- `lk_ctor_get` returning `1#64` on `pSort` (`idx = 0`) and `pSort` on `pPropPi` (`idx = 1, 2`),
- `lk_expr_get_app_num_args` returning `0#64` on `pPropPi`,
- `lk_env_find_rt` returning `0#64` on `(sfuWitEnvP, pNm)` via `sfAssembly_envFindRt_local_ok`,
- `lk_tc_check_level` returning `1#32` on `1#64` (`.zero`) via `sfu_checkLevel_ext_ok`,
- `lk_expr_eqv` on `(pPropPi, pPropPi)`,
- `lk_expr_pset_contains` on the failure cache `st + 184#64` via `sfAssembly_psetContains_fail_ok`,
- `lk_tc_u64_vec_alloc` + `lk_tc_u64_vec_free`,
- AND **real compiled `lk_dec` via `sfAssembly_dec_drop_owned_ok` dropping our caller root on
  `pSort` (`rc = 3#32 → 2#32`), returning BOTH `LkDecStep` AND `SfAssemblyInvH`!** -/
theorem sfAsmWit_compiled804_execution_sort0_propPi :
    let Γ := sfAssemblyCoreCompiledEnv sfMissCodeSpecEnv
    let Γext0 := sfAssemblyExtEnv sfMissCodeSpecEnv (fun _ _ _ _ _ _ _ => False)
    (∀ nm as bs xs m Q X, sfAssemblyCompiledEnv sfMissCodeSpecEnv nm as bs xs m Q X →
      ∃ f ∈ sfAssemblyCoreMod.fns ++ lkTcStateLiveCertMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd RoState.empty (sfAssemblyCompiledEnv sfMissCodeSpecEnv) sfMissCodeSpecEnv
          f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pNm pLp pSort pPropPi : BitVec 64) (H : LkHeapMap) (m0 : Mem 64),
      let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty (fun _ => 0)
          (fun _ => True) :=
        { base :=
            { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
              envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
              rtNe := by decide, tc8Ne := by decide }
          R_env := rcUnit pLp
          envPNe := by decide }
      SfUnifiedTcLowerCicBundle cfg sfMissCodeSpecEnv Γ ∧
      Γ "lk_obj_tag" t1 [i32] (pSort, ()) m0 (fun (t, ()) _ => t = 3#32) (fun _ _ _ _ => False) ∧
      Γ "lk_obj_tag" t1 [i32] (pPropPi, ()) m0 (fun (t, ()) _ => t = 7#32) (fun _ _ _ _ => False) ∧
      Γ "lk_ctor_get" [i64, i32] t1 (pSort, 0#32, ()) m0 (fun (v, ()) _ => v = 1#64)
        (fun _ _ _ _ => False) ∧
      Γ "lk_ctor_get" [i64, i32] t1 (pPropPi, 1#32, ()) m0
        (fun (v, ()) _ => LiveExprIn H v (.sort .zero)) (fun _ _ _ _ => False) ∧
      Γ "lk_ctor_get" [i64, i32] t1 (pPropPi, 2#32, ()) m0
        (fun (v, ()) _ => LiveExprIn H v (.sort .zero)) (fun _ _ _ _ => False) ∧
      Γ "lk_expr_get_app_num_args" t1 t1 (pPropPi, ()) m0 (fun (n, ()) _ => n = 0#64)
        (fun _ _ _ _ => False) ∧
      Γ "lk_env_find_rt" [i64, i64, i64, i64] t1 (sfuWitRt, 0#64, sfuWitEnvP, pNm, ()) m0
        (fun (ci, ()) _ => ci = 0#64) (fun _ _ _ _ => False) ∧
      Γ "lk_tc_check_level" t2 [i32] (sfuWitTc, 1#64, ()) m0
        (fun (ok, ()) _ => ok ≠ 0#32 → ∃ u', lkLevelToVLevel [] .zero = some u')
        (fun _ _ _ _ => False) ∧
      Γ "lk_expr_eqv" [i64, i64, i64, i64] [i32] (sfuWitRt, 0#64, pPropPi, pPropPi, ()) m0
        (fun (r, ()) _ => r ≠ 2#32 → r ≠ 0#32 → sfAsmPropPiExpr.eqv sfAsmPropPiExpr = true)
        (fun _ _ _ _ => False) ∧
      Γext0 "lk_expr_pset_contains" [i64, i64, i64, i64, i64] [i32]
        (sfuWitRt, 0#64, sfuWitSt + 184#64, pPropPi, pPropPi, ()) m0
        (fun (_, ()) m1 =>
          SfAssemblyInvH cfg sfMissCodeSpecEnv H ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m1)
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_u64_vec_alloc" t3 t1 (sfuWitRt, 0#64, 1#64, ()) m0
        (fun (raw, ()) m1 =>
          raw = 0#64 ∨
          Γ "lk_tc_u64_vec_free" t2 [] (sfuWitRt, raw, ()) m1
            (fun () m2 =>
              SfAssemblyInvH cfg sfMissCodeSpecEnv H ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m2)
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) ∧
      Γext0 "lk_dec" t2 [i32] (sfuWitRt, pSort, ()) m0
        (fun (_, ()) m1 => ∃ H',
          LkDecStep (HeapReach H (fun p => p = pPropPi)) pSort H H' ∧
          SfAssemblyInvH cfg sfMissCodeSpecEnv H' ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m1)
        (fun _ _ _ _ => False) := by
  have hMissM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (sfMissCodeSpecEnv p as bs) := by
    intro _ _ bs xs m Q1 Q2 X1 X2 h hQ; unfold sfMissCodeSpecEnv at h ⊢
    split at h
    · subst_vars; exact hQ _ _ h
    · exact False.elim h
  refine ⟨sfAssemblyCompiledEnv_sound RoState.empty sfMissCodeSpecEnv hMissM, ?_⟩
  obtain ⟨budC, oc, pNm, pLp, pSort, pPropPi, H, m0, hMeta, hLiveNm, hLiveLp, hLiveSort, hLivePi,
    hAsmWf, hBody, hInvU, hInvA, ⟨eoS, hHSort, hRcSort⟩, _, _, _, _, _⟩ :=
    sfAsmWit_nonempty_5obj_inv
  let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty (fun _ => 0)
      (fun _ => True) :=
    { base :=
        { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
          rtNe := by decide, tc8Ne := by decide }
      R_env := rcUnit pLp
      envPNe := by decide }
  have hB := sfAssembly_sfUnifiedBundle_compiled (cfg := cfg) (Ψ := sfMissCodeSpecEnv) hMeta
  have hW := sfAssemblyCore_whnfRecCompiledSpecs sfMissCodeSpecEnv
  have hEx := sfAssemblyCore_extraCompiledSpecs sfMissCodeSpecEnv
  have hLH := sfAssemblyInvH_to_liveHeapInv hInvA
  have hTagSort : sfAssemblyCoreCompiledEnv sfMissCodeSpecEnv "lk_obj_tag" t1 [i32] (pSort, ()) m0
      (fun (t, ()) _ => t = 3#32) (fun _ _ _ _ => False) := by
    apply hW.has_tag; dsimp only [lkObjTagSpec]
    rcases hLiveSort with ⟨_, hc, _, _⟩
    obtain ⟨hdr, R0, htag, _, _, hhdr⟩ := liveCtor_sep hLH hc
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    refine ⟨hdr, _, by fperm hhdr, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega), htag]; rfl
  have hTagPi : sfAssemblyCoreCompiledEnv sfMissCodeSpecEnv "lk_obj_tag" t1 [i32] (pPropPi, ()) m0
      (fun (t, ()) _ => t = 7#32) (fun _ _ _ _ => False) := by
    apply hW.has_tag; dsimp only [lkObjTagSpec]
    rcases hLivePi with ⟨_, _, _, hc, _, _, _⟩
    obtain ⟨hdr, R0, htag, _, _, hhdr⟩ := liveCtor_sep hLH hc
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    refine ⟨hdr, _, by fperm hhdr, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega), htag]; rfl
  have hGetSort : sfAssemblyCoreCompiledEnv sfMissCodeSpecEnv "lk_ctor_get" [i64, i32] t1
      (pSort, 0#32, ()) m0 (fun (v, ()) _ => v = 1#64) (fun _ _ _ _ => False) := by
    apply hW.has_ctorGet; dsimp only [lkCtorGetSpec]
    rcases hLiveSort with ⟨lp0, hc, hlp0, _⟩
    obtain ⟨R0, h0⟩ := liveCtor_field_cell64 hLH hc (i := 0) (by simp)
    exact ⟨lp0, R0, by simpa using h0, hlp0⟩
  have hGetPi1 : sfAssemblyCoreCompiledEnv sfMissCodeSpecEnv "lk_ctor_get" [i64, i32] t1
      (pPropPi, 1#32, ()) m0 (fun (v, ()) _ => LiveExprIn H v (.sort .zero))
      (fun _ _ _ _ => False) := by
    apply hW.has_ctorGet; dsimp only [lkCtorGetSpec]
    rcases hLivePi with ⟨_, dp, _, hc, _, hdp, _⟩
    obtain ⟨R1, h1⟩ := liveCtor_field_cell64 hLH hc (i := 1) (by simp)
    have h16 : pPropPi + 8#64 + 8#64 = pPropPi + 16#64 := by rw [BitVec.add_assoc]; rfl
    exact ⟨dp, R1, by simpa [h16] using h1, hdp⟩
  have hGetPi2 : sfAssemblyCoreCompiledEnv sfMissCodeSpecEnv "lk_ctor_get" [i64, i32] t1
      (pPropPi, 2#32, ()) m0 (fun (v, ()) _ => LiveExprIn H v (.sort .zero))
      (fun _ _ _ _ => False) := by
    apply hW.has_ctorGet; dsimp only [lkCtorGetSpec]
    rcases hLivePi with ⟨_, _, bp, hc, _, _, hbp⟩
    obtain ⟨R2, h2⟩ := liveCtor_field_cell64 hLH hc (i := 2) (by simp)
    have h24 : pPropPi + 8#64 + BitVec.ofNat 64 (8 * 2) = pPropPi + 24#64 := by
      rw [BitVec.add_assoc]; rfl
    exact ⟨bp, R2, by simpa [h24] using h2, hbp⟩
  have hNumArgsPi : sfAssemblyCoreCompiledEnv sfMissCodeSpecEnv "lk_expr_get_app_num_args" t1 t1
      (pPropPi, ()) m0 (fun (n, ()) _ => n = 0#64) (fun _ _ _ _ => False) := by
    apply hW.has_getAppNumArgs; dsimp only [lkExprGetAppNumArgsSpec]
    obtain ⟨hd, _, args, _, _, heq, hna, _, _, hsp, _, hnaE, _⟩ :=
      lkAppSpineMem_of_liveExpr_d hLH pPropPi sfAsmPropPiExpr hLivePi
    have hlen0 : args.length = 0 := by rw [← hnaE]; rfl
    rw [hlen0] at hsp; exact ⟨hd, 0, hsp, rfl⟩
  have hEnvFind : sfAssemblyCoreCompiledEnv sfMissCodeSpecEnv "lk_env_find_rt"
      [i64, i64, i64, i64] t1 (sfuWitRt, 0#64, sfuWitEnvP, pNm, ()) m0
      (fun (ci, ()) _ => ci = 0#64) (fun _ _ _ _ => False) := by
    apply hEx.has_envFindRt
    have henvP : ∃ R4, (cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ R4) m0 := by
      rcases hInvA with
        ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, _, _⟩
      exact ⟨_, by fperm hmem⟩
    exact sfAssembly_envFindRt_local_ok hInvA henvP hLiveNm fun ci hci => by
      by_cases h0 : ci = 0#64
      · exact h0
      · obtain ⟨ciV, _, _, hfind⟩ := hci h0; simp [LkEnv.find?, lkEnvEmpty] at hfind
  have hChkLvl : sfAssemblyCoreCompiledEnv sfMissCodeSpecEnv "lk_tc_check_level" t2 [i32]
      (sfuWitTc, 1#64, ()) m0
      (fun (ok, ()) _ => ok ≠ 0#32 → ∃ u', lkLevelToVLevel [] .zero = some u')
      (fun _ _ _ _ => False) :=
    sfu_checkLevel_ext_ok (sfAssemblyCore_compiledCalleeEnv sfMissCodeSpecEnv).hLower
      (lkExtFramed_empty emp) hBody hAsmWf (uE := .zero) rfl fun _ _ _ _ _ _ _ h => h
  have hEqvPi : sfAssemblyCoreCompiledEnv sfMissCodeSpecEnv "lk_expr_eqv"
      [i64, i64, i64, i64] [i32] (sfuWitRt, 0#64, pPropPi, pPropPi, ()) m0
      (fun (r, ()) _ => r ≠ 2#32 → r ≠ 0#32 → sfAsmPropPiExpr.eqv sfAsmPropPiExpr = true)
      (fun _ _ _ _ => False) :=
    hB.exprEqv_ok hInvU hLivePi hLivePi fun _ _ _ hr h2 h0 => (hr h2 h0).1
  have hPsetFail : sfAssemblyExtEnv sfMissCodeSpecEnv (fun _ _ _ _ _ _ _ => False)
      "lk_expr_pset_contains" [i64, i64, i64, i64, i64] [i32]
      (sfuWitRt, 0#64, sfuWitSt + 184#64, pPropPi, pPropPi, ()) m0
      (fun (_, ()) m1 =>
        SfAssemblyInvH cfg sfMissCodeSpecEnv H ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m1)
      (fun _ _ _ _ => False) :=
    sfAssembly_psetContains_fail_ok hInvA hLivePi hLivePi fun _ m1 hm1 => hm1
  have hVecAllocFree : sfAssemblyCoreCompiledEnv sfMissCodeSpecEnv "lk_tc_u64_vec_alloc" t3 t1
      (sfuWitRt, 0#64, 1#64, ()) m0
      (fun (raw, ()) m1 =>
        raw = 0#64 ∨
        sfAssemblyCoreCompiledEnv sfMissCodeSpecEnv "lk_tc_u64_vec_free" t2 []
          (sfuWitRt, raw, ()) m1
          (fun () m2 =>
            SfAssemblyInvH cfg sfMissCodeSpecEnv H ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m2)
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
    apply hW.has_u64VecAlloc
    refine sfAssembly_u64VecAlloc_raw_d hInvA fun raw m1 _ h1 => ?_
    by_cases hr0 : raw = 0#64
    · exact Or.inl hr0
    · right
      obtain ⟨_, hANone, capB, _, h16, _, _, _, _, hm1⟩ := h1 hr0
      apply hW.has_u64VecFree
      exact sfAssembly_u64VecFree_raw_d hr0 (by omega) hANone hm1 fun m2 hm2 => hm2
  have hDecSort : sfAssemblyExtEnv sfMissCodeSpecEnv (fun _ _ _ _ _ _ _ => False)
      "lk_dec" t2 [i32] (sfuWitRt, pSort, ()) m0
      (fun (_, ()) m1 => ∃ H',
        LkDecStep (HeapReach H (fun p => p = pPropPi)) pSort H H' ∧
        SfAssemblyInvH cfg sfMissCodeSpecEnv H' ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m1)
      (fun _ _ _ _ => False) := by
    have hOwned : SfAssemblyDropOwned cfg sfMissCodeSpecEnv H ⟨⟨AllocMap.empty, emp⟩, none⟩
        .empty [] 100 pSort m0 := by
      rcases hBody with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5, h6, h7, hrc, hRl,
        hcs, hfl, hcmp, hndV, hch, hLc, hLu, hlp, hng, hmem⟩
      have hRcEq : (fun p => (sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
            rcFull cfg.R_env (rcAdd1 (rcUnit pPropPi) pSort) p) =
          rcAdd1 (fun p => (sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
            rcFull cfg.R_env (rcUnit pPropPi) p) pSort := by
        funext q; unfold rcAdd1 rcFull; by_cases h : q = pSort <;> simp [h] <;> omega
      rw [hRcEq] at hrc hRl
      exact Or.inr ⟨SfFVarStore.empty, rcUnit pPropPi,
        ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5, h6, h7, hrc, hRl, hcs, hfl, hcmp,
         hndV, hch, hLc, hLu, hlp, hng, Or.inl hch, Or.inl hlp, hmem⟩, hAsmWf,
        fun _ h => by cases h⟩
    have hfpPi : LiveFootprint H (HeapReach H (fun p => p = pPropPi)) :=
      liveFootprint_reach (sfAssemblyInvH_to_noDangling hInvA) fun _ h =>
        h ▸ liveExprIn_liveObjAtH hLivePi
    have hDropS : LkDecDropSafe H (HeapReach H (fun p => p = pPropPi)) pSort :=
      Or.inr (Or.inr (Or.inl ⟨eoS, hHSort,
        Or.inl ⟨by rw [hRcSort]; decide, by rw [hRcSort]; decide⟩⟩))
    exact sfAssembly_dec_drop_owned_ok (lkExtFramed_empty emp) hOwned hfpPi hDropS
      fun _ H' m1 hSt hm1 => ⟨H', hSt, hm1⟩
  exact ⟨budC, oc, pNm, pLp, pSort, pPropPi, H, m0, hB, hTagSort, hTagPi, hGetSort, hGetPi1,
    hGetPi2, hNumArgsPi, hEnvFind, hChkLvl, hEqvPi, hPsetFail, hVecAllocFree, hDecSort⟩

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfAsmPropPiExpr
#assert_std3 sfAsmWit_empty_cicMeta_top
#assert_std3 sfAsmWit_nonempty_5obj_inv_top_empty_caches
#assert_std3 sfAsmWit_nonempty_5obj_inv_top
#assert_std3 sfAsmWit_nonempty_5obj_inv
#assert_std3 sfAsmWit_compiled804_execution_sort0_propPi

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness
