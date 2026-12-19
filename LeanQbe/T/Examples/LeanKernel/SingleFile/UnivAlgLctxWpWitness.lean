/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Zero-Hypothesis Finite-`Mem 64` Non-Vacuity Witness
(`SingleFile/UnivAlgLctxWpWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`, `0` hypotheses!) concrete positive
finite-`Mem 64` witness for the Wave-E3 LocalCtx invariant `SfAlgLctxInvAt`, `LkAllStuck`, and ALL
**5** real compiled LocalCtx C0 WPs inside the closed zero-mock compiled environment
`sfAlgLctxCompiledEnv sfMissCodeSpecEnv` (ZERO mocks, ZERO `Env.override` shadowing!):

1. **`sfaWit_base_inv` (`0` hypotheses!):** constructs a live finite `Mem 64` with initialized
   `MultiHeapInv` slab regions (so `lk_alloc_ctor` genuinely allocates live objects), `lkNameGenMem`
   at `sfuWitSt + 24#64` (`ng = ⟨.anonymous, 0⟩`), framed `fvars` array slot `cell64 sfaWitFvars`,
   and three live stuck (`rc = 0xFFFFFFFF#32`) objects (`pLvl1 = .succ .zero`, `pSort0 = Sort 0`,
   `pSort1 = Sort 1`), inhabiting BOTH `SfAlgLctxInvAt` and `LkAllStuck H0`.
2. **`sfaWit_all5_compiled_targets` (`0` hypotheses!):** on `Γ := sfAlgLctxCompiledEnv
   sfMissCodeSpecEnv` (backed by `sfAlgLctxCompiledEnv_sound` on `sfAlgLctxCompiledMod`, with all
   20 LocalCtx/Core fns verified in BOTH `lkSfRtLiveMod.fns` and `lkSfFullMod.fns`), executes ALL
   5 real compiled LocalCtx C0 WPs directly:
   - **Target 1 (`lk_lctx_mk_cdecl_fresh.body`):** pushes `(fid : Sort 0)`, returning exact
     `SfAlgLctxInvAt` + `LkLctxScopeExtH` + `LctxPushOwnedC` + `FreshOwnedH` + `BorrowStepH`, AND
     chains directly inside `fv ≠ 0#64` into:
     - **Target 3 (`lk_lctx_validate_fvars.body`, `num = 1`, `[fv]`):** returns `1#32`;
     - **Target 4 (`lk_lctx_mk_pi.body`, `num = 1`, `[fv]`, `remDead = 0#32`):** produces
       `denVOfHC ... H2 .empty res (.forallE (.sort .zero) (.sort .zero))` with ZERO callee
       assumptions via `lkAlgExprBindCallees_fast`;
     - **Target 5 (`lk_lctx_mk_lambda.body`, `num = 1`, `[fv]`, `remDead = 0#32`):** directly
       invokes `sfa_lctxMkLambda_defEq_ok` under `lkAlgExprBindCallees_fast` on `fids = [fid0]`,
       producing `denVOfHC ... H2 .empty lam (.lam (.sort .zero) (.sort .zero))`!
   - **Target 2 (`lk_lctx_mk_ldecl_fresh.body`):** pushes `(fid : Sort 1 := Sort 0)`, returning
     exact `SfAlgLctxInvAt` + `LkLctxScopeExtH` + `LctxPushOwnedC`, AND chains into:
     - **Target 4 dead-let (`lk_lctx_mk_pi.body`, `num = 1`, `[fv]`, `remDead = 1#32`):** eliminates
       the dead let binding and produces `LiveExprIn H' res (.sort .zero)`!
   - **Target 3 negative (`lk_lctx_validate_fvars.body`, `num = 1`, `[pSort0]`):** returns `0#32`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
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
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs hiding u64VecMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding
  LkLiveObjAtH LkHeapNoDanglingH LkHeapMpzWf LiveFootprint liveExprIn_liveObjAtH
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase hiding lkExprLC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFresh
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBind
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpEnv
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgLctxWpWitness leaked arch imports: {arch.toList}"

/-! ## 0. Private Byte-Block & MultiHeap Allocation Helpers -/

private theorem at_append_sep_a {P Q : Mem 64 → Prop} {bs1 bs2 : List UInt8}
    {p q : BitVec 64} {n1 n2 : Nat}
    (h1len : bs1.length = n1) (h2len : bs2.length = n2)
    (hle : n1 + n2 ≤ 2 ^ 64) (hq : p + BitVec.ofNat 64 n1 = q)
    (h1 : P (bs1.At p)) (h2 : Q (bs2.At q)) :
    (P ⋆ Q) ((bs1 ++ bs2).At p) := by
  have hlen : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  rw [← hq, ← h1len] at h2
  rw [List.At_append bs1 bs2 p hlen]
  exact sep_iff.mpr ⟨bs1.At p, bs2.At (p + BitVec.ofNat 64 bs1.length), rfl,
    List.disjoint_At_append bs1 bs2 p hlen, h1, h2⟩

private theorem i32_pair_at_a (p : BitVec 64) (a b : BitVec 32) :
    (cell (t := i32) p a ⋆ cell (t := i32) (p + 4#64) b)
      ((bytesOf (t := i32) [a, b]).At p) := by
  have h := array_bytes (t := i32) p [a, b] (by simp [Ty.bytes, Ty.size])
  rw [array_cons, array_cons, array_nil, sep_emp] at h; exact h

private theorem array64_2_cells_a (p a b : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b) ((bytes64 [a, b]).At p) := by
  have h := array64_bytes p [a, b] (by simp)
  rw [array64_cons, array64_cons, array64_nil, sep_emp] at h; exact h

private theorem array64_3_cells_a (p a b c : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) ((bytes64 [a, b, c]).At p) := by
  have h := array64_bytes p [a, b, c] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ cell64 (p + 8#64 + 8#64) c)) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_4_cells_a (p a b c d : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆ cell64 (p + 24#64) d)
      ((bytes64 [a, b, c, d]).At p) := by
  have h := array64_bytes p [a, b, c, d] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆
    (cell64 (p + 8#64 + 8#64) c ⋆ cell64 (p + 8#64 + 8#64 + 8#64) d))) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_5_cells_a (p a b c d e : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆
     cell64 (p + 24#64) d ⋆ cell64 (p + 32#64) e)
      ((bytes64 [a, b, c, d, e]).At p) := by
  have h := array64_bytes p [a, b, c, d, e] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
    sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ (cell64 (p + 8#64 + 8#64) c ⋆
    (cell64 (p + 8#64 + 8#64 + 8#64) d ⋆ cell64 (p + 8#64 + 8#64 + 8#64 + 8#64) e)))) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_6_cells_a (p a b c d e f : BitVec 64) :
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

private theorem region_replace_a {a : BitVec 64} {n : Nat} {P F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ F) m) (mNew : Mem 64) (hNew : P mNew) (hReg : region a n mNew) :
    ∃ m', (P ⋆ F) m' := by
  obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp hm
  rcases h1 with ⟨bs1, hlen1, rfl⟩; rcases hReg with ⟨bs2, hlen2, rfl⟩
  have hdisj : (bs2.At a) ∩ m2 = ∅ := by
    apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k hk
    have hki := Std.ExtHashMap.mem_inter_iff.mp hk
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs2 a k).mp hki.1
    exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd _)
      (Std.ExtHashMap.mem_inter_iff.mpr ⟨(mem_At_iff bs1 a _).mpr ⟨i, by omega, rfl⟩, hki.2⟩)
  exact ⟨bs2.At a ∪ m2, sep_iff.mpr ⟨bs2.At a, m2, rfl, hdisj, hNew, h2⟩⟩

private theorem cell64_swap_a {a0 v0 v1 : BitVec 64} {R0 : Mem 64 → Prop} {m0 : Mem 64}
    (h0 : (cell64 a0 v0 ⋆ R0) m0) : ∃ m1 : Mem 64, (cell64 a0 v1 ⋆ R0) m1 := by
  obtain ⟨mA, mB, rfl, hd, hA, hB⟩ := sep_iff.mp h0
  have hA' : mA = (Int.toBytes 8 v0.toInt).At a0 := hA.symm
  let mA1 := (Int.toBytes 8 v1.toInt).At a0
  have hdisj : mA1 ∩ mB = ∅ := by
    apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k hk
    have hki := Std.ExtHashMap.mem_inter_iff.mp hk
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ a0 k).mp hki.1
    have hi0 : i < (Int.toBytes 8 v0.toInt).length := by rw [Int.toBytes_length]; simpa using hi
    have hkA : a0 + BitVec.ofNat 64 i ∈ mA := by
      rw [hA']; exact (mem_At_iff _ a0 _).mpr ⟨i, hi0, rfl⟩
    exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd _)
      (Std.ExtHashMap.mem_inter_iff.mpr ⟨hkA, hki.2⟩)
  exact ⟨mA1 ∪ mB, sep_iff.mpr ⟨mA1, mB, rfl, hdisj, rfl, hB⟩⟩

private theorem sfaInv_swap_cell64_frame {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt ng H R Δ lps k a v0 v1 m}
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H (R, AllocMap.empty, cell64 a v0) Δ lps k m) :
    ∃ m', SfAlgLctxInvAt cfg Ψ fvSt ng H (R, AllocMap.empty, cell64 a v1) Δ lps k m' ∧
      ∀ hd, (∃ R0, (cell64 (cfg.base.tc + 8#64) hd ⋆ R0) m) →
        ∃ R1, (cell64 (cfg.base.tc + 8#64) hd ⋆ R1) m' := by
  obtain ⟨dyn, cs, R_pin, ngPfx, ngIdx, hSt⟩ := SfAlgLctxInvAt.unpack hm
  rcases hSt with ⟨_, hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr, hmem⟩
  have hmemOrig := hmem
  rw [sep_comm] at hmem
  obtain ⟨m', hm'⟩ := cell64_swap_a (v1 := v1) hmem
  rw [sep_comm] at hm'
  refine ⟨m', ⟨lkExtFramed_empty _, dyn, cs, R_pin, ngPfx, ngIdx, hdisj, hwf, hnd, htc, hmpz,
    hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat, hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx,
    hngLe, hfvFr, hvlFr, hstFr, hm'⟩, fun hd ⟨R0, hhd0⟩ => ?_⟩
  obtain ⟨Rd, hhdD⟩ : ∃ Rd, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ Rd) m :=
    ⟨_, by unfold lkTypeCheckerMem lkLocalCtxMem at hmemOrig; fperm hmemOrig⟩
  have hEq : hd = dyn.head :=
    Option.some.inj ((loadVal_cell64 hhd0).symm.trans (loadVal_cell64 hhdD))
  subst hEq
  exact ⟨_, by unfold lkTypeCheckerMem lkLocalCtxMem at hm'; fperm hm'⟩

private theorem region_to_mheapSlot_a (mh : BitVec 64) {m : Mem 64}
    (hm : region mh 1552 m) : mheapSlot mh m := by
  have h1 : region mh 1552 = (region mh 8 ⋆ region (mh + 8#64) 1544) :=
    (region_merge_eq (by decide) (by decide)).symm
  have h2 : region (mh + 8#64) 1544 = (region (mh + 8#64) 8 ⋆ region (mh + 8#64 + 8#64) 1536) :=
    (region_merge_eq (by decide) (by decide)).symm
  have h3 : region (mh + 16#64) 1536 =
      (region (mh + 16#64) 512 ⋆ region (mh + 16#64 + 512#64) 1024) :=
    (region_merge_eq (by decide) (by decide)).symm
  have h4 : region (mh + 528#64) 1024 =
      (region (mh + 528#64) 512 ⋆ region (mh + 528#64 + 512#64) 512) :=
    (region_merge_eq (by decide) (by decide)).symm
  have ha1 : mh + 8#64 + 8#64 = mh + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : mh + 16#64 + 512#64 = mh + 528#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : mh + 528#64 + 512#64 = mh + 1040#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, ha1, h3, ha2, h4, ha3] at hm
  rcases sep_iff.mp hm with ⟨m1, m2345, hu1, hd1, hm1, hm2345⟩
  rcases sep_iff.mp hm2345 with ⟨m2, m345, hu2, hd2, hm2, hm345⟩
  rcases sep_iff.mp hm345 with ⟨m3, m45, hu3, hd3, hm3, hm45⟩
  rcases sep_iff.mp hm45 with ⟨m4, m5, hu4, hd4, hm4, hm5⟩
  obtain ⟨nr, hnr⟩ := region_to_cell_bits (b := 8) hm1
  obtain ⟨act, hact⟩ := region_to_cell_bits (b := 8) hm2
  obtain ⟨hs, hhs, hmh⟩ := region_to_array64 64 (by decide) hm3
  obtain ⟨bs, hbs, hmb⟩ := region_to_array64 64 (by decide) hm4
  obtain ⟨es, hes, hme⟩ := region_to_array64 64 (by decide) hm5
  refine ⟨nr, act, hs, bs, es, hhs, hbs, hes, ?_⟩
  have hall : (cell64 mh nr ⋆ (cell64 (mh + 8#64) act ⋆
      (array64 (mh + 16#64) hs ⋆ (array64 (mh + 528#64) bs ⋆ array64 (mh + 1040#64) es)))) m :=
    sep_iff.mpr ⟨m1, m2345, hu1, hd1, hnr,
      sep_iff.mpr ⟨m2, m345, hu2, hd2, hact,
        sep_iff.mpr ⟨m3, m45, hu3, hd3, hmh,
          sep_iff.mpr ⟨m4, m5, hu4, hd4, hmb, hme⟩⟩⟩⟩
  fperm hall

private theorem mheap_run_step_a {fn : Fn} (hfn : fn ∈ c0MultiHeapMod.fns)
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
  | ub => exact False.elim hok
  | exit _ _ _ => exact False.elim hok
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
  obtain ⟨⟨_, ⟨⟩⟩, m1, hm1⟩ := mheap_run_step_a (fn := c0_mheap_add_region)
    (mem_c0Mheap_a (by simp [c0_mheap_fns]))
    (has_c0_mheap_add_region hSat (sfuWitRt, base, 33500#64, ()) m
      (fun (ok1, ()) m1 => (MultiHeapInv sfuWitRt (regs ++ [rNew]) live ⋆ F) m1) _
      ⟨regs, live, F, by rw [hcap33500]; fperm hm, fun ok1 m1 hres => by
        rcases hres with ⟨_, hbad, _⟩ | ⟨_, _, _, _, _, _, hm1⟩
        · exfalso; rcases hbad with h1 | h2 | h3 | h4 | ⟨r, hr, hnd⟩
          · omega
          · exact absurd h2 (by decide)
          · rw [hcap33500] at h3; omega
          · rw [hcap33500, hpad0] at h4; unfold heapBytes pageStride at h4; omega
          · rw [hcap33500] at hnd; exact hnd (hdisjR r hr)
        · rw [hcap33500] at hm1; exact hm1⟩)
  obtain ⟨⟨p, ⟨⟩⟩, m2, hp0, hpal, hnone, regs', hgeom, hm2⟩ :=
    mheap_run_step_a (fn := c0_mheap_malloc) (mem_c0Mheap_a (by simp [c0_mheap_fns]))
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
    have hgi := hgeom.2 i hi0 hi
    rcases List.mem_append.mp (List.getElem_mem hi0) with hL | hR
    · exact Or.inr ⟨_, hL, hgi.2.1, hgi.2.2⟩
    · rw [List.mem_singleton] at hR
      exact Or.inl ⟨hgi.2.1.trans (by rw [hR]), hgi.2.2.trans (by rw [hR])⟩
  exact ⟨p, regs', m2, hp0, hpal, hpNs, hnone, hmemR, hlen', hm2⟩

private theorem wit_extract_3_blocks_a :
    ∃ (pLvl1 pSort0 pSort1 : BitVec 64) (regs : List RegionEntry) (m0 : Mem 64),
      pLvl1 ≠ 0#64 ∧ pLvl1.toNat % 16 = 0 ∧ isTaggedScalar pLvl1 = false ∧
      pSort0 ≠ 0#64 ∧ pSort0.toNat % 16 = 0 ∧ isTaggedScalar pSort0 = false ∧ pSort0 ≠ pLvl1 ∧
      pSort1 ≠ 0#64 ∧ pSort1.toNat % 16 = 0 ∧ isTaggedScalar pSort1 = false ∧
      pSort1 ≠ pLvl1 ∧ pSort1 ≠ pSort0 ∧
      let live3 := ((AllocMap.empty.insert pLvl1 32).insert pSort0 32).insert pSort1 32
      (MultiHeapInv sfuWitRt regs live3 ⋆ region pLvl1 32 ⋆ region pSort0 32 ⋆
       region pSort1 32 ⋆ region (sfuWitRt + 1552#64) 504) m0 := by
  let slab0 : Mem 64 := (List.replicate 0x50000 (0 : UInt8)).At 0#64
  have h0 : region 0#64 0x50000 slab0 := ⟨List.replicate 0x50000 0, List.length_replicate, rfl⟩
  rw [show (0x50000 : Nat) = 0x10000 + (1552 + (504 + (63480 + (33500 + (32036 +
      (33500 + (32036 + (33500 + 32036)))))))) from rfl] at h0
  rw [region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide)] at h0
  have a1 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x10000 = sfuWitRt := by decide
  have a2 : sfuWitRt + BitVec.ofNat 64 1552 + BitVec.ofNat 64 504 + BitVec.ofNat 64 63480 =
      0x20000#64 := by decide
  have a3 : 0x20000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x30000#64 := by decide
  have a4 : 0x30000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x40000#64 := by decide
  rw [a1, a2, a3, a4] at h0
  let Rsl : Mem 64 → Prop :=
    region 0#64 0x10000 ⋆ region (sfuWitRt + 1552#64 + 504#64) 63480 ⋆
    region (0x20000#64 + 33500#64) 32036 ⋆ region (0x30000#64 + 33500#64) 32036 ⋆
    region (0x40000#64 + 33500#64) 32036
  have hmInit0 : (mheapSlot sfuWitRt ⋆ (region (sfuWitRt + 1552#64) 504 ⋆
      region 0x20000#64 33500 ⋆ region 0x30000#64 33500 ⋆
      region 0x40000#64 33500 ⋆ Rsl)) slab0 := by
    dsimp only [Rsl]; sep_frame h0; exact fun _ => region_to_mheapSlot_a sfuWitRt
  have hSat := c0MultiHeapEnv_sat.right
  obtain ⟨_, m1, hm1⟩ := mheap_run_step_a (fn := c0_mheap_init)
    (mem_c0Mheap_a (by simp [c0_mheap_fns]))
    (has_c0_mheap_init hSat (sfuWitRt, ()) slab0
      (fun () m1 => (MultiHeapInv sfuWitRt [] AllocMap.empty ⋆
        (region (sfuWitRt + 1552#64) 504 ⋆ region 0x20000#64 33500 ⋆
         region 0x30000#64 33500 ⋆ region 0x40000#64 33500 ⋆ Rsl)) m1) _ ⟨_, hmInit0, fun _ h => h⟩)
  have hac32 : allocCap (32#64 : BitVec 64).toNat = 32 := by decide
  obtain ⟨pLvl1, regs1, m2, hL0, hLal, hLns, _, hRm1, hRl1, hm2⟩ :=
    wit_add_and_alloc_a [] (base := 0x20000#64) (sz := 32#64)
      (F := region (sfuWitRt + 1552#64) 504 ⋆ region 0x30000#64 33500 ⋆
        region 0x40000#64 33500 ⋆ Rsl)
      (by decide) (by decide) (by decide) (fun _ h => by cases h) (by decide) (by decide)
      (by fperm hm1)
  rw [hac32] at hm2
  obtain ⟨pSort0, regs2, m3, h00, h0al, h0ns, h0none, hRm2, hRl2, hm3⟩ :=
    wit_add_and_alloc_a regs1 (base := 0x30000#64) (sz := 32#64)
      (F := region pLvl1 32 ⋆ region (sfuWitRt + 1552#64) 504 ⋆ region 0x40000#64 33500 ⋆ Rsl)
      (by rw [hRl1]; decide) (by decide) (by decide)
      (fun r hr => by
        rcases hRm1 r hr with ⟨hb, hc⟩ | ⟨_, h, _⟩
        · right; rw [hb, hc]; decide
        · cases h)
      (by decide) (by decide) (by fperm hm2)
  rw [hac32] at hm3
  have h0L : pSort0 ≠ pLvl1 := fun h => by subst h; simp [AllocMap.insert] at h0none
  obtain ⟨pSort1, regs3, m4, h10, h1al, h1ns, h1none, _, _, hm4⟩ :=
    wit_add_and_alloc_a regs2 (base := 0x40000#64) (sz := 32#64)
      (F := region pSort0 32 ⋆ region pLvl1 32 ⋆ region (sfuWitRt + 1552#64) 504 ⋆ Rsl)
      (by rw [hRl2, hRl1]; decide) (by decide) (by decide)
      (fun r hr => by
        rcases hRm2 r hr with ⟨hb, hc⟩ | ⟨r0, hr0, hb, hc⟩
        · right; rw [hb, hc]; decide
        · rcases hRm1 r0 hr0 with ⟨hb0, hc0⟩ | ⟨_, h, _⟩
          · right; rw [hb, hb0, hc, hc0]; decide
          · cases h)
      (by decide) (by decide) (by fperm hm3)
  rw [hac32] at hm4
  have h10Ne : pSort1 ≠ pSort0 := fun h => by subst h; simp [AllocMap.insert] at h1none
  have h1LNe : pSort1 ≠ pLvl1 := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm h0L] at h1none
  have hmDrop : (MultiHeapInv sfuWitRt regs3
      (((AllocMap.empty.insert pLvl1 32).insert pSort0 32).insert pSort1 32) ⋆
      region pLvl1 32 ⋆ region pSort0 32 ⋆ region pSort1 32 ⋆
      region (sfuWitRt + 1552#64) 504) (m4) ∨ True := Or.inr trivial
  have hEx : ∃ mFin, (MultiHeapInv sfuWitRt regs3
      (((AllocMap.empty.insert pLvl1 32).insert pSort0 32).insert pSort1 32) ⋆
      region pLvl1 32 ⋆ region pSort0 32 ⋆ region pSort1 32 ⋆
      region (sfuWitRt + 1552#64) 504) mFin := by
    have hsplit : ((MultiHeapInv sfuWitRt regs3
        (((AllocMap.empty.insert pLvl1 32).insert pSort0 32).insert pSort1 32) ⋆
        region pLvl1 32 ⋆ region pSort0 32 ⋆ region pSort1 32 ⋆
        region (sfuWitRt + 1552#64) 504) ⋆ Rsl) m4 := by fperm hm4
    rcases sep_iff.mp hsplit with ⟨mFin, _, _, _, hmFin, _⟩; exact ⟨mFin, hmFin⟩
  obtain ⟨mFin, hmFin⟩ := hEx
  exact ⟨pLvl1, pSort0, pSort1, regs3, mFin, hL0, hLal, hLns, h00, h0al, h0ns, h0L,
    h10, h1al, h1ns, h1LNe, h10Ne, hmFin⟩

public section

/-! ## 1. Concrete Witness Layout (`sfaWitFvars`, Stuck `Sort 0`/`Sort 1`/`Level.succ 0`) -/

/-- Framed 1-element `fvars` array slot at `0x10800#64` (immediately after `sfuWitHooksBytes`). -/
@[expose] def sfaWitFvars : BitVec 64 := 0x10800#64

/-- State bytes with `lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64` (`ng = ⟨.anonymous, 0⟩`). -/
@[expose] def sfaWitStBytes : List UInt8 :=
  bytes64 [sfuWitRt, 0#64, sfuWitEnvP] ++
  bytes64 [1#64, 0#64] ++
  bytes64 [0#64, 0#64, 0#64] ++ bytes64 [0#64, 0#64, 0#64] ++ bytes64 [0#64, 0#64, 0#64] ++
  bytes64 [0#64, 0#64, 0#64] ++ bytes64 [0#64, 0#64, 0#64] ++ bytes64 [0#64, 0#64, 0#64] ++
  bytes64 [0#64, 0#64, 0#64] ++
  bytes64 [lkTcEnvVerTag sfuWitEnvP 0#64]

/-- Stuck (`rc = lkRcStuckSt`) `LkLevel.succ .zero` object (`32`-byte slab block). -/
@[expose] def sfaWitLvl1Obj : LkHeapObj :=
  { hdr := { lkMkCtorHdr 1 1 8 with rc := lkRcStuckSt }
    cap := 32
    pay := .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data) }

/-- Stuck (`rc = lkRcStuckSt`) `LkExpr.sort .zero` (`Prop`) object (`32`-byte slab block). -/
@[expose] def sfaWitSort0Obj : LkHeapObj :=
  { hdr := { lkMkCtorHdr 3 1 8 with rc := lkRcStuckSt }
    cap := 32
    pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data) }

/-- Stuck (`rc = lkRcStuckSt`) `LkExpr.sort (.succ .zero)` (`Type 0`) object (`32`-byte block). -/
@[expose] def sfaWitSort1Obj (pLvl1 : BitVec 64) : LkHeapObj :=
  { hdr := { lkMkCtorHdr 3 1 8 with rc := lkRcStuckSt }
    cap := 32
    pay := .ctor [pLvl1] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data) }

end

/-! ## 2. Private Block-Satisfiability & Base Invariant Construction -/

private theorem sfaWitObj32_mem (hdr : LeanObjHdr) (c0 v : BitVec 64) (p : BitVec 64) :
    let obj : LkHeapObj := { hdr := hdr, cap := 32, pay := .ctor [c0] (scalarToBytes i64 v) }
    ∃ mObj, obj.atPtr p mObj ∧ region p 32 mObj := by
  intro obj
  let bs : List UInt8 := bytes64 [hdr.toWord, c0] ++ scalarToBytes i64 v ++ List.replicate 8 0
  have hsc : (scalarToBytes i64 v).length = 8 := scalarToBytes_length i64 v
  have hlen : bs.length = 32 := by simp [bs, bytes64_length, hsc]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_2_cells_a p hdr.toWord c0
  have h2 : bytes (p + 16#64) (scalarToBytes i64 v) ((scalarToBytes i64 v).At (p + 16#64)) := rfl
  have h3 : region (p + 24#64) 8 ((List.replicate 8 0).At (p + 24#64)) :=
    ⟨List.replicate 8 0, List.length_replicate, rfl⟩
  have s2 := at_append_sep_a (n1 := 8) (n2 := 8) hsc List.length_replicate (by decide)
    (by rw [BitVec.add_assoc]; rfl) h2 h3
  have s1 := at_append_sep_a (n1 := 16) (n2 := 16) (by simp [bytes64_length])
    (by simp [hsc]) (by decide) rfl h1 s2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [obj, bs] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil, hsc,
    List.append_assoc]
  fperm s1

private theorem sfaWitEmptyMap_at (p : BitVec 64) :
    sfuWitEmptyMap.mem p ((bytes64 [0#64, 0#64, 0#64]).At p) := by
  unfold SfMapState.mem sfuWitEmptyMap lkExprMapHdrMem lkExprMapBufFoot
  simp only [↓reduceIte, sep_emp]; exact array64_3_cells_a p 0#64 0#64 0#64

private theorem sfaWitEmptyPset_at (p : BitVec 64) :
    sfuWitEmptyPset.mem p ((bytes64 [0#64, 0#64, 0#64]).At p) := by
  unfold SfPsetState.mem sfuWitEmptyPset lkExprPsetHdrMem lkExprPsetBufFoot
  simp only [↓reduceIte, sep_emp]; exact array64_3_cells_a p 0#64 0#64 0#64

private theorem sfaWitSt_ok :
    (cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
     cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
     sfuWitEmptyCaches.mem sfuWitSt ⋆
     cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64)) (sfaWitStBytes.At sfuWitSt) := by
  have h0 := array64_3_cells_a sfuWitSt sfuWitRt 0#64 sfuWitEnvP
  have hNg : lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64
      ((bytes64 [1#64, 0#64]).At (sfuWitSt + 24#64)) := by
    unfold lkNameGenMem
    have h := array64_2_cells_a (sfuWitSt + 24#64) 1#64 0#64
    fperm h
  have hM1 := sfaWitEmptyMap_at (sfuWitSt + 40#64)
  have hM2 := sfaWitEmptyMap_at (sfuWitSt + 64#64)
  have hM3 := sfaWitEmptyMap_at (sfuWitSt + 88#64)
  have hM4 := sfaWitEmptyMap_at (sfuWitSt + 112#64)
  have hM5 := sfaWitEmptyMap_at (sfuWitSt + 136#64)
  have hP1 := sfaWitEmptyPset_at (sfuWitSt + 160#64)
  have hP2 := sfaWitEmptyPset_at (sfuWitSt + 184#64)
  have hVer : cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64)
      ((bytes64 [lkTcEnvVerTag sfuWitEnvP 0#64]).At (sfuWitSt + 208#64)) := by
    have h := array64_bytes (sfuWitSt + 208#64) [lkTcEnvVerTag sfuWitEnvP 0#64] (by simp)
    rw [array64_cons, array64_nil, sep_emp] at h; exact h
  have r8 := at_append_sep_a (n1 := 24) (n2 := 8) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) hP2 hVer
  have r7 := at_append_sep_a (n1 := 24) (n2 := 32) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) hP1 r8
  have r6 := at_append_sep_a (n1 := 24) (n2 := 56) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) hM5 r7
  have r5 := at_append_sep_a (n1 := 24) (n2 := 80) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) hM4 r6
  have r4 := at_append_sep_a (n1 := 24) (n2 := 104) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) hM3 r5
  have r3 := at_append_sep_a (n1 := 24) (n2 := 128) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) hM2 r4
  have r2 := at_append_sep_a (n1 := 24) (n2 := 152) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) hM1 r3
  have r1 := at_append_sep_a (n1 := 16) (n2 := 176) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) hNg r2
  have r0 := at_append_sep_a (n1 := 24) (n2 := 192) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) h0 r1
  unfold SfTcCaches.mem sfuWitEmptyCaches; dsimp only [sfaWitStBytes]
  simp only [List.append_assoc]; fperm r0

private theorem sfaWitTc_ok :
    lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
      0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ((sfuWitTcBytes sfuWitHooks).At sfuWitTc) := by
  have h1 := array64_4_cells_a sfuWitTc sfuWitSt 1#64 0#64 0#64
  have h2 := i32_pair_at_a (sfuWitTc + 32#64) 0#32 0#32
  have h3 := array64_4_cells_a (sfuWitTc + 40#64) 1#64 0#64 100#64 100#64
  have h4 := i32_pair_at_a (sfuWitTc + 72#64) 0#32 0#32
  have h5 := array64_5_cells_a (sfuWitTc + 80#64) 0#64 0#64 0#64 sfuWitHooks 1024#64
  have s4 := at_append_sep_a (n1 := 8) (n2 := 40)
    (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length])
    (by decide) (by decide) h4 h5
  have s3 := at_append_sep_a (n1 := 32) (n2 := 48)
    (by simp [bytes64_length]) (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by decide) h3 s4
  have s2 := at_append_sep_a (n1 := 8) (n2 := 80)
    (by simp [bytesOf_length, Ty.bytes, Ty.size])
    (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by decide) h2 s3
  have s1 := at_append_sep_a (n1 := 32) (n2 := 88)
    (by simp [bytes64_length]) (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by decide) h1 s2
  unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem; dsimp only [sfuWitTcBytes]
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
  have e14 : sfuWitTc + 80#64 + 32#64 = sfuWitTc + 112#64 := by decide
  rw [e1, e2, e8, e9, e10]; rw [e3, e4, e5, e6, e7, e11, e12, e13, e14] at s1
  simp only [List.append_assoc]; fperm s1

private theorem sfaWitEnv_ok :
    lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty
      (sfuWitEnvBytes.At sfuWitEnvP) := by
  have h1 := array64_4_cells_a sfuWitEnvP 0#64 0#64 0#64 0#64
  have h2 := i32_pair_at_a (sfuWitEnvP + 32#64) 0#32 0#32
  have h3 := array64_3_cells_a (sfuWitEnvP + 40#64) 0#64 0#64 0#64
  have s2 := at_append_sep_a (n1 := 8) (n2 := 24)
    (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length])
    (by decide) (by decide) h2 h3
  have s1 := at_append_sep_a (n1 := 32) (n2 := 32)
    (by simp [bytes64_length]) (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by decide) h1 s2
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

private theorem sfaWitHooks_ok :
    lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64
      (sfuWitHooksBytes.At sfuWitHooks) := by
  have h1 := array64_2_cells_a sfuWitHooks 0x90000#64 0#64
  have h2 := i32_pair_at_a (sfuWitHooks + 16#64) 0#32 1#32
  have h3 := array64_3_cells_a (sfuWitHooks + 24#64) 0#64 0#64 0#64
  have s2 := at_append_sep_a (n1 := 8) (n2 := 24)
    (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length])
    (by decide) (by decide) h2 h3
  have s1 := at_append_sep_a (n1 := 16) (n2 := 32)
    (by simp [bytes64_length]) (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by decide) h1 s2
  have e1 : sfuWitHooks + 16#64 + 4#64 = sfuWitHooks + 20#64 := by decide
  have e2 : sfuWitHooks + 24#64 + 8#64 = sfuWitHooks + 32#64 := by decide
  have e3 : sfuWitHooks + 24#64 + 16#64 = sfuWitHooks + 40#64 := by decide
  rw [e1, e2, e3] at s1
  unfold lkAccelHooksMem; dsimp only [sfuWitHooksBytes]; simp only [List.append_assoc]; fperm s1

private theorem not_liveExprIn_witLvl1 {H : LkHeapMap} {p : BitVec 64}
    (hp : H p = some sfaWitLvl1Obj) (e : LkExpr) : ¬ LiveExprIn H p e := by
  intro he
  cases e with
  | fvar id =>
    rcases he with ⟨fidp, hc, hfid⟩
    rcases hc.2.2 with ⟨o', ho', _, _, hpay⟩ | ⟨_, h, _⟩
    · rw [hp] at ho'; cases ho'
      simp only [sfaWitLvl1Obj, LkObjPayload.ctor.injEq, List.cons.injEq, and_true] at hpay
      rcases hpay with ⟨rfl, hscEq⟩
      have hidA : id = .anonymous := by
        cases id with
        | anonymous => rfl
        | str _ _ | num _ _ =>
          rcases hfid with ⟨_, _, hcN, _, _⟩; exact absurd hcN.2.1 (by decide)
      subst hidA; exact absurd hscEq (by decide)
    · simp [LkPersistMap.empty] at h
  | bvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩
    rcases hc.2.2 with ⟨o', ho', htag, _, _⟩ | ⟨_, h, _⟩
    · rw [hp] at ho'; cases ho'; simp [sfaWitLvl1Obj, lkMkCtorHdr] at htag
    · simp [LkPersistMap.empty] at h
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩
    rcases hc.2.2 with ⟨o', ho', _, hoth, _⟩ | ⟨_, h, _⟩
    · rw [hp] at ho'; cases ho'; simp [sfaWitLvl1Obj, lkMkCtorHdr] at hoth
    · simp [LkPersistMap.empty] at h
  | proj _ _ _ | lam _ _ _ _ | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    rcases hc.2.2 with ⟨o', ho', _, hoth, _⟩ | ⟨_, h, _⟩
    · rw [hp] at ho'; cases ho'; simp [sfaWitLvl1Obj, lkMkCtorHdr] at hoth
    · simp [LkPersistMap.empty] at h
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩
    rcases hc.2.2 with ⟨o', ho', _, hoth, _⟩ | ⟨_, h, _⟩
    · rw [hp] at ho'; cases ho'; simp [sfaWitLvl1Obj, lkMkCtorHdr] at hoth
    · simp [LkPersistMap.empty] at h

private theorem sfaWit_base_inv_full :
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pLvl1 pSort0 pSort1 : BitVec 64) (H0 : LkHeapMap) (m0 : Mem 64),
      let cfg := sfuWitCfgModeV budC oc
      SfUnifiedCicMeta (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty ∧
      SfAlgLctxInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty ⟨.anonymous, 0⟩ H0
        (rcAdd1 (rcUnit pSort0) pSort1, AllocMap.empty, cell64 sfaWitFvars 0#64)
        .empty [] 100 m0 ∧
      LkAllStuck H0 ∧
      LiveExprIn H0 pSort0 (.sort .zero) ∧
      LiveExprIn H0 pSort1 (.sort (.succ .zero)) ∧
      (∀ q o, H0 q = some o →
        (q = pSort1 ∧ o = sfaWitSort1Obj pLvl1) ∨
        (q = pSort0 ∧ o = sfaWitSort0Obj) ∨
        (q = pLvl1 ∧ o = sfaWitLvl1Obj)) := by
  obtain ⟨budC, oc, hMeta⟩ := sfUnifiedCicMeta_empty
  obtain ⟨pLvl1, pSort0, pSort1, regs, mRaw, hL0, hLal, hLns, h00, h0al, h0ns, h0L,
    h10, h1al, h1ns, h1L, h10Ne, hmRaw⟩ := wit_extract_3_blocks_a
  dsimp only at hmRaw
  let live3 := ((AllocMap.empty.insert pLvl1 32).insert pSort0 32).insert pSort1 32
  change (MultiHeapInv sfuWitRt regs live3 ⋆ region pLvl1 32 ⋆ region pSort0 32 ⋆
    region pSort1 32 ⋆ region (sfuWitRt + 1552#64) 504) mRaw at hmRaw
  let H0 : LkHeapMap :=
    ((LkHeapMap.empty.insert pLvl1 sfaWitLvl1Obj).insert pSort0 sfaWitSort0Obj).insert
      pSort1 (sfaWitSort1Obj pLvl1)
  obtain ⟨mL, hLm, hLreg⟩ := sfaWitObj32_mem sfaWitLvl1Obj.hdr 1#64 (LkLevel.succ .zero).data pLvl1
  obtain ⟨mS0, hS0m, hS0reg⟩ :=
    sfaWitObj32_mem sfaWitSort0Obj.hdr 1#64 (LkExpr.sort .zero).data pSort0
  obtain ⟨mS1, hS1m, hS1reg⟩ :=
    sfaWitObj32_mem (sfaWitSort1Obj pLvl1).hdr pLvl1 (LkExpr.sort (.succ .zero)).data pSort1
  obtain ⟨m1, hm1⟩ := region_replace_a (F := MultiHeapInv sfuWitRt regs live3 ⋆ region pSort0 32 ⋆
    region pSort1 32 ⋆ region (sfuWitRt + 1552#64) 504) (by fperm hmRaw) mL hLm hLreg
  obtain ⟨m2, hm2⟩ := region_replace_a (F := MultiHeapInv sfuWitRt regs live3 ⋆
    sfaWitLvl1Obj.atPtr pLvl1 ⋆ region pSort1 32 ⋆ region (sfuWitRt + 1552#64) 504)
    (by fperm hm1) mS0 hS0m hS0reg
  obtain ⟨m3, hm3⟩ := region_replace_a (F := MultiHeapInv sfuWitRt regs live3 ⋆
    sfaWitLvl1Obj.atPtr pLvl1 ⋆ sfaWitSort0Obj.atPtr pSort0 ⋆
    region (sfuWitRt + 1552#64) 504) (by fperm hm2) mS1 hS1m hS1reg
  let rm3 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 3, liveMpzLimbs := 0, oomDrops := 0 }
  let metaBytes3 : List UInt8 := bytes64 [0#64, 0#64, 0#64, 3#64, 0#64, 0#64]
  let fvBytes : List UInt8 := bytes64 [0#64]
  let tail504Bytes : List UInt8 :=
    metaBytes3 ++ sfaWitStBytes ++ sfuWitTcBytes sfuWitHooks ++ sfuWitEnvBytes ++
      sfuWitHooksBytes ++ fvBytes
  have hMeta3 : lkRtMetaMem sfuWitRt rm3 (metaBytes3.At (sfuWitRt + 1552#64)) := by
    unfold lkRtMetaMem; dsimp only [rm3, metaBytes3]
    have h := array64_6_cells_a (sfuWitRt + 1552#64) 0#64 0#64 0#64 3#64 0#64 0#64
    have e1 : sfuWitRt + 1552#64 + 8#64 = sfuWitRt + 1560#64 := by decide
    have e2 : sfuWitRt + 1552#64 + 16#64 = sfuWitRt + 1568#64 := by decide
    have e3 : sfuWitRt + 1552#64 + 24#64 = sfuWitRt + 1576#64 := by decide
    have e4 : sfuWitRt + 1552#64 + 32#64 = sfuWitRt + 1584#64 := by decide
    have e5 : sfuWitRt + 1552#64 + 40#64 = sfuWitRt + 1592#64 := by decide
    rw [e1, e2, e3, e4, e5] at h; fperm h
  have hFvCell : cell64 sfaWitFvars 0#64 (fvBytes.At sfaWitFvars) := by
    have h := array64_bytes sfaWitFvars [0#64] (by simp)
    rw [array64_cons, array64_nil, sep_emp] at h; exact h
  have hStLen : sfaWitStBytes.length = 216 := by simp [sfaWitStBytes, bytes64_length]
  have hTcLen : (sfuWitTcBytes sfuWitHooks).length = 120 := by
    simp [sfuWitTcBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have hEnvLen : sfuWitEnvBytes.length = 64 := by
    simp [sfuWitEnvBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have hHkLen : sfuWitHooksBytes.length = 48 := by
    simp [sfuWitHooksBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have h56 := at_append_sep_a (n1 := 48) (n2 := 8) hHkLen (by simp [fvBytes, bytes64_length])
    (by decide) (by decide) sfaWitHooks_ok hFvCell
  have h456 := at_append_sep_a (n1 := 64) (n2 := 56) hEnvLen
    (by rw [List.length_append, hHkLen]; simp [fvBytes, bytes64_length])
    (by decide) (by decide) sfaWitEnv_ok h56
  have h3456 := at_append_sep_a (n1 := 120) (n2 := 120) hTcLen
    (by rw [List.length_append, List.length_append, hEnvLen, hHkLen]
        simp [fvBytes, bytes64_length])
    (by decide) (by decide) sfaWitTc_ok h456
  have h23456 := at_append_sep_a (n1 := 216) (n2 := 240) hStLen
    (by rw [List.length_append, List.length_append, List.length_append, hTcLen, hEnvLen, hHkLen]
        simp [fvBytes, bytes64_length])
    (by decide) (by decide) sfaWitSt_ok h3456
  have h123456 := at_append_sep_a (n1 := 48) (n2 := 456)
    (by simp [metaBytes3, bytes64_length])
    (by rw [List.length_append, List.length_append, List.length_append, List.length_append,
          hStLen, hTcLen, hEnvLen, hHkLen]; simp [fvBytes, bytes64_length])
    (by decide) (by decide) hMeta3 h23456
  have hlen504 : tail504Bytes.length = 504 := by
    simp [tail504Bytes, metaBytes3, fvBytes, bytes64_length, hStLen, hTcLen, hEnvLen, hHkLen]
  have hTailOk : (lkRtMetaMem sfuWitRt rm3 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
      sfuWitEmptyCaches.mem sfuWitSt ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
        0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
      lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
      lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆
      cell64 sfaWitFvars 0#64) (tail504Bytes.At (sfuWitRt + 1552#64)) := by
    dsimp only [tail504Bytes]; simp only [List.append_assoc]; fperm h123456
  obtain ⟨m0, hm0⟩ := region_replace_a (F := MultiHeapInv sfuWitRt regs live3 ⋆
    sfaWitLvl1Obj.atPtr pLvl1 ⋆ sfaWitSort0Obj.atPtr pSort0 ⋆
    (sfaWitSort1Obj pLvl1).atPtr pSort1) (by fperm hm3)
    (tail504Bytes.At (sfuWitRt + 1552#64)) hTailOk ⟨tail504Bytes, hlen504, rfl⟩
  have hH_1 : H0 pSort1 = some (sfaWitSort1Obj pLvl1) := by simp [H0, LkHeapMap.insert]
  have hH_0 : H0 pSort0 = some sfaWitSort0Obj := by simp [H0, LkHeapMap.insert, Ne.symm h10Ne]
  have hH_L : H0 pLvl1 = some sfaWitLvl1Obj := by
    simp [H0, LkHeapMap.insert, Ne.symm h1L, Ne.symm h0L]
  have hH_cases : ∀ q o, H0 q = some o →
      (q = pSort1 ∧ o = sfaWitSort1Obj pLvl1) ∨
      (q = pSort0 ∧ o = sfaWitSort0Obj) ∨
      (q = pLvl1 ∧ o = sfaWitLvl1Obj) := by
    intro q o hq
    by_cases h1 : q = pSort1
    · subst h1; rw [hH_1] at hq; injection hq with e; exact Or.inl ⟨rfl, e.symm⟩
    by_cases h2 : q = pSort0
    · subst h2; rw [hH_0] at hq; injection hq with e; exact Or.inr (Or.inl ⟨rfl, e.symm⟩)
    by_cases h3 : q = pLvl1
    · subst h3; rw [hH_L] at hq; injection hq with e; exact Or.inr (Or.inr ⟨rfl, e.symm⟩)
    simp [H0, LkHeapMap.insert, LkHeapMap.empty, h1, h2, h3] at hq
  let addrs : List (BitVec 64) := [pLvl1, pSort0, pSort1]
  have hndA : addrs.Nodup := by simp [addrs, Ne.symm h0L, Ne.symm h1L, Ne.symm h10Ne]
  have hdomA : ∀ q, (∃ o, H0 q = some o) ↔ q ∈ addrs := fun q => by
    constructor
    · rintro ⟨o, ho⟩; rcases hH_cases q o ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [addrs]
    · intro hq; simp only [addrs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨_, hH_L⟩
      · exact ⟨_, hH_0⟩
      · exact ⟨_, hH_1⟩
  have hObjsAt : (MultiHeapInv sfuWitRt regs live3 ⋆ lkRtMetaMem sfuWitRt rm3 ⋆
      lkDelStackMem rm3 [] [] 0 ⋆ lkHeapObjsMem H0 addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
      sfuWitEmptyCaches.mem sfuWitSt ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
        0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
      lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
      lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆
      cell64 sfaWitFvars 0#64) m0 := by
    unfold lkDelStackMem
    simp only [addrs, lkHeapObjsMem, hH_L, hH_0, hH_1, rm3, ↓reduceIte, sep_emp]
    have h1 : (LkPersistMem LkPersistMap.empty ⋆
        (MultiHeapInv sfuWitRt regs live3 ⋆ lkRtMetaMem sfuWitRt rm3 ⋆
         sfaWitLvl1Obj.atPtr pLvl1 ⋆ sfaWitSort0Obj.atPtr pSort0 ⋆
         (sfaWitSort1Obj pLvl1).atPtr pSort1 ⋆
         cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
         cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
         sfuWitEmptyCaches.mem sfuWitSt ⋆
         cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
         lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
           0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
         lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
         lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆
         cell64 sfaWitFvars 0#64)) m0 := by
      refine sep_mono (fun _ h => ⟨[], List.nodup_nil, fun _ => by simp [LkPersistMap.empty],
        fun _ _ h0 => by simp [LkPersistMap.empty] at h0, h⟩) ?_
      change (emp ⋆ _) m0; rw [emp_sep]; fperm hm0
    dsimp only [rm3] at h1 ⊢; fperm h1
  have hscL : (scalarToBytes i64 (LkLevel.succ .zero).data).length = 8 := scalarToBytes_length i64 _
  have hsc0 : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 := scalarToBytes_length i64 _
  have hsc1 : (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data).length = 8 :=
    scalarToBytes_length i64 _
  have hObjWf : ∀ p o, H0 p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
      live3 p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live3 mpD = some lcap := by
    intro q o hq
    rcases hH_cases q o hq with ⟨hqE, hoE⟩ | ⟨hqE, hoE⟩ | ⟨hqE, hoE⟩ <;> rw [hqE, hoE]
    · exact ⟨h10, h1ns, h1al,
        by dsimp only [sfaWitSort1Obj]; decide,
        by simp [live3, sfaWitSort1Obj],
        ⟨by dsimp only [sfaWitSort1Obj]; decide,
         by dsimp only [sfaWitSort1Obj, List.length_cons, List.length_nil]; decide,
         by dsimp only [List.length_cons, List.length_nil]; decide,
         by simp [sfaWitSort1Obj, hsc1],
         by dsimp only [sfaWitSort1Obj]; decide⟩,
        fun _ _ h => by cases h⟩
    · exact ⟨h00, h0ns, h0al, by decide,
        by simp [live3, AllocMap.insert, Ne.symm h10Ne, sfaWitSort0Obj],
        ⟨by decide, by decide, by decide, by simp [sfaWitSort0Obj, hsc0], by decide⟩,
        fun _ _ h => by cases h⟩
    · exact ⟨hL0, hLns, hLal, by decide,
        by simp [live3, AllocMap.insert, Ne.symm h1L, Ne.symm h0L, sfaWitLvl1Obj],
        ⟨by decide, by decide, by decide, by simp [sfaWitLvl1Obj, hscL], by decide⟩,
        fun _ _ h => by cases h⟩
  have hTwoZone : (LkTwoZoneExtInv sfuWitRt H0 LkPersistMap.empty AllocMap.empty ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
      sfuWitEmptyCaches.mem sfuWitSt ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
        0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
      lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
      lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆
      cell64 sfaWitFvars 0#64) m0 := by
    let Frest : Mem 64 → Prop :=
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
      sfuWitEmptyCaches.mem sfuWitSt ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
        0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
      lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
      lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆
      cell64 sfaWitFvars 0#64
    have hCore : (LkZoneCoreInv sfuWitRt H0 [] LkHeapMap.empty 0 AllocMap.empty 0 ⋆
        (LkPersistMem LkPersistMap.empty ⋆ Frest)) m0 :=
      sep_mono (fun _ hc =>
        ⟨regs, live3, rm3, addrs, [], 0, hndA, List.nodup_nil, (fun _ => Or.inr rfl), hdomA,
         (fun _ => by simp [LkHeapMap.empty]), rfl, Nat.le_refl 0, Nat.le_refl 0, rfl,
         (fun _ => ⟨rfl, rfl, rfl⟩), (fun h => absurd h (by decide)),
         (fun _ _ h => by simp [AllocMap.empty] at h),
         (fun q o ho => by
           rcases ho with h1 | h2
           · exact hObjWf q o h1
           · simp [LkHeapMap.empty] at h2),
         (fun q => by
           simp only [live3, AllocMap.insert, AllocMap.empty, rm3]
           constructor
           · rintro ⟨c, hq⟩
             by_cases h1 : q = pSort1; · subst h1; exact Or.inl (by simp [addrs])
             by_cases h2 : q = pSort0; · subst h2; exact Or.inl (by simp [addrs])
             by_cases h3 : q = pLvl1; · subst h3; exact Or.inl (by simp [addrs])
             simp [h1, h2, h3] at hq
           · rintro (hq | hq | ⟨h0, _⟩ | ⟨_, hq⟩ | ⟨r, o, lc, hr, hmp⟩)
             · simp only [addrs, List.mem_cons, List.not_mem_nil, or_false] at hq
               rcases hq with rfl | rfl | rfl
               · exact ⟨32, by simp [Ne.symm h0L, Ne.symm h1L]⟩
               · exact ⟨32, by simp [Ne.symm h10Ne]⟩
               · exact ⟨32, by simp⟩
             · cases hq
             · cases h0
             · cases hq
             · rcases hr with h1 | h2
               · rcases hH_cases r o h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                   simp [sfaWitSort1Obj, sfaWitSort0Obj, sfaWitLvl1Obj, LkObjPayload.mpzBuf?] at hmp
               · simp [LkHeapMap.empty] at h2),
         hc⟩) (by dsimp only [Frest]; fperm hObjsAt)
    have hExt : (LkTwoZoneExtInv sfuWitRt H0 LkPersistMap.empty AllocMap.empty ⋆ Frest) m0 :=
      sep_mono (fun _ h => ⟨fun _ => Or.inr rfl, h⟩) (by fperm hCore)
    dsimp only [Frest] at hExt; fperm hExt
  let cfg := sfuWitCfgModeV budC oc
  have hHooksNe : cfg.base.hooks ≠ 0#64 := show sfuWitHooks ≠ 0#64 by decide
  have hSound := sfUnifiedModeVAccelSound_miss_witness cfg hHooksNe
  have hEnvLift : lkEnvLiveMemVerCov H0 cfg.R_env sfuWitEnvP 0#64 lkEnvEmpty =
      lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty := by
    funext mE; apply propext
    have go : ∀ (Ha Hb : LkHeapMap) (Ra Rb : BitVec 64 → Nat),
        lkEnvLiveMemVerCov Ha Ra sfuWitEnvP 0#64 lkEnvEmpty mE →
        lkEnvLiveMemVerCov Hb Rb sfuWitEnvP 0#64 lkEnvEmpty mE := fun _ _ _ _ h => by
      rcases h with ⟨⟨h1, e, cap, len, t, ver, up, qi, tl, sl, h2, h3, h4, h5, h6, _, hm⟩, h8, h9⟩
      refine ⟨⟨h1, e, cap, len, t, ver, up, qi, tl, sl, h2, h3, h4, h5, fun ent hmE hsE => ?_,
        fun _ _ hci => by simp [LkEnv.find?, lkEnvEmpty] at hci, hm⟩, h8, h9⟩
      obtain ⟨_, _, _, _, _, _, _, _, hfi⟩ := h6 ent hmE hsE
      simp [LkEnv.find?, lkEnvEmpty] at hfi
    exact ⟨go _ _ _ _, go _ _ _ _⟩
  have hbufEmp : allocMapUnion sfuWitEmptyCaches.bufLive AllocMap.empty = AllocMap.empty := by
    funext q; simp [allocMapUnion, sfuWitEmptyCaches, sfuWitEmptyMap, sfuWitEmptyPset,
      SfTcCaches.bufLive, AllocMap.empty]
  have hwfH : LkHeapWf H0 := fun q o hq =>
    let hw := hObjWf q o hq; ⟨hw.1, hw.2.1⟩
  have hndH : LkHeapNoDanglingH H0 := fun q o hq c hc => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp only [sfaWitSort1Obj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc; subst hc; exact Or.inr (Or.inr ⟨_, hH_L⟩)
    · simp only [sfaWitSort0Obj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc; subst hc; exact Or.inr (Or.inl (by decide))
    · simp only [sfaWitLvl1Obj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc; subst hc; exact Or.inr (Or.inl (by decide))
  have hLiveLvl1 : LiveLevelIn H0 pLvl1 (.succ .zero) :=
    ⟨1#64, ⟨hL0, hLns, Or.inl ⟨sfaWitLvl1Obj, hH_L, rfl, rfl, rfl⟩⟩, rfl⟩
  have hLiveSort0 : LiveExprIn H0 pSort0 (.sort .zero) :=
    ⟨1#64, ⟨h00, h0ns, Or.inl ⟨sfaWitSort0Obj, hH_0, rfl, rfl, rfl⟩⟩, rfl,
      by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hLiveSort1 : LiveExprIn H0 pSort1 (.sort (.succ .zero)) :=
    ⟨pLvl1, ⟨h10, h1ns, Or.inl ⟨sfaWitSort1Obj pLvl1, hH_1, rfl, rfl, rfl⟩⟩, hLiveLvl1,
      by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hExprOnly : ∀ p e, LiveExprIn H0 p e →
      (p = pSort0 ∧ e = .sort .zero) ∨ (p = pSort1 ∧ e = .sort (.succ .zero)) := by
    intro p e he
    obtain ⟨o, ho⟩ := UnivTcWhnfDeepWpBase.liveExprIn_heap_some he
    rcases hH_cases p o ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inr ⟨rfl, liveExprIn_func hwfH he hLiveSort1⟩
    · exact Or.inl ⟨rfl, liveExprIn_func hwfH he hLiveSort0⟩
    · exact False.elim (not_liveExprIn_witLvl1 hH_L e he)
  have htcH : LkHeapTcWf 16 H0 :=
    ⟨(fun q o _ _ _ _ _ hq hpy => by
       rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy),
     hndH,
     (fun p e he => by
       rcases hExprOnly p e he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨by decide, trivial⟩)⟩
  have hmpzH : LkHeapMpzWf H0 := fun q o _ _ _ _ _ hq hpy => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy
  have hmpzBH : LkHeapMpzBoundWf H0 := fun q o _ _ _ _ _ hq hpy => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy
  have hcs0H : ∀ q o, H0 q = some o → LkObjCsSzWf o := fun q o hq objs sc hpy => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · injection hpy with h1 h2; subst h1; subst h2
      dsimp only [sfaWitSort1Obj, lkMkCtorHdr, lkCtorAlignedSize, lkAlign8, lkCtorRawSize,
        List.length_cons, List.length_nil]
      rw [hsc1]; exact ⟨by decide, by decide⟩
    · injection hpy with h1 h2; subst h1; subst h2
      dsimp only [sfaWitSort0Obj, lkMkCtorHdr, lkCtorAlignedSize, lkAlign8, lkCtorRawSize]
      rw [hsc0]; exact ⟨by decide, by decide⟩
    · injection hpy with h1 h2; subst h1; subst h2
      dsimp only [sfaWitLvl1Obj, lkMkCtorHdr, lkCtorAlignedSize, lkAlign8, lkCtorRawSize]
      rw [hscL]; exact ⟨by decide, by decide⟩
  have hStuckH : LkAllStuck H0 := fun q o _ hq => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hrcInv : LkRcInv H0
      (fun p => (rcUnit 1#64 p + rcUnit 1#64 p + sfTcCachesMapRc sfuWitEmptyCaches p + 0) +
        rcFull cfg.R_env (rcAdd1 (rcUnit pSort0) pSort1) p) :=
    ⟨addrs, hndA, hdomA, fun q o hq => Or.inl (hStuckH q o trivial hq)⟩
  have hRlive : ∀ p, rcSupp
      (fun q => (rcUnit 1#64 q + rcUnit 1#64 q + sfTcCachesMapRc sfuWitEmptyCaches q + 0) +
        rcFull cfg.R_env (rcAdd1 (rcUnit pSort0) pSort1) q) p → LkLiveObjAtH H0 p := by
    intro p hp; unfold rcSupp rcUnit sfTcCachesMapRc sfMapSlotRc rcFull rcAdd1 at hp
    simp only [sfuWitEmptyCaches, sfuWitEmptyMap, cfg, sfuWitCfgModeV] at hp
    by_cases h1 : p = 1#64; · subst h1; exact Or.inr (Or.inl (by decide))
    by_cases h2 : p = pSort0; · subst h2; exact Or.inr (Or.inr ⟨_, hH_0⟩)
    by_cases h3 : p = pSort1; · subst h3; exact Or.inr (Or.inr ⟨_, hH_1⟩)
    simp only [h1, h2, h3, ↓reduceIte] at hp; omega
  have hCachesWfH : SfUnifiedCachesWf (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty []
      (fun _ => 0) SfFVarStore.empty H0 (fun _ => 0) sfuWitEmptyCaches := by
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
  have hMem0 : (LkTwoZoneExtInv cfg.base.rt H0 LkPersistMap.empty
        (allocMapUnion sfuWitEmptyCaches.bufLive AllocMap.empty) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st 1#64 0#64 cfg.base.pool cfg.base.defSafety
         0#32 1#64 0#64 100#64 100#64 0#32 0#32 0#64 0#64 0#64 cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) 1#64 0#64 ⋆
       sfuWitEmptyCaches.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov H0 cfg.R_env cfg.base.envP cfg.base.envVer lkEnvEmpty ⋆
       SfUnifiedHooksMem cfg sfMissCodeSpecEnv ⋆ cell64 sfaWitFvars 0#64) m0 := by
    rw [hbufEmp]
    have hH := sep_mono (P' := SfUnifiedHooksMem cfg sfMissCodeSpecEnv)
      (fun _ hx => Or.inr ⟨hHooksNe, 0x90000#64, 0#64, 0#32, 1#32, 0#64, 0#64, 0#64, hx, hSound⟩)
      (by fperm hTwoZone :
        (lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ _) m0)
    dsimp only [cfg, sfuWitCfgModeV] at hEnvLift ⊢; rw [hEnvLift]; fperm hH
  have hfvFr : LkHeapFVarsFreshForGen ⟨.anonymous, 0⟩ H0 := fun p e he _ => by
    rcases hExprOnly p e he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
  have hInv0 : SfAlgLctxInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty ⟨.anonymous, 0⟩ H0
      (rcAdd1 (rcUnit pSort0) pSort1, AllocMap.empty, cell64 sfaWitFvars 0#64)
      .empty [] 100 m0 :=
    ⟨lkExtFramed_empty _,
     ⟨1#64, 0#64, 0#32, 1#64, 0#64, 100#64, 100#64, 0#32, 0#32, 0#64, 0#64, 0#64⟩,
     sfuWitEmptyCaches, fun _ => 0, 1#64, 0#64,
     (fun _ => Or.inr rfl), hwfH, hndH, htcH, hmpzH, hmpzBH, hcs0H, hrcInv, hRlive,
     hCachesWfH, (by decide), sfCtxCompatCastB_empty, (fun _ _ h => by cases h), trivial,
     rfl, rfl, Or.inl rfl, rfl, rfl, (by decide), hfvFr, (fun _ h => by cases h),
     (fun _ _ h => by cases h), hMem0⟩
  exact ⟨budC, oc, pLvl1, pSort0, pSort1, H0, m0, hMeta, hInv0, hStuckH, hLiveSort0, hLiveSort1,
    hH_cases⟩

public section

/-! ## 3. Unconditional (`0`-Hypothesis) Finite-`Mem 64` Non-Vacuity & Execution Witnesses -/

/-- **Unconditional (`0`-Hypothesis!) Base Witness for `SfAlgLctxInvAt` + `LkAllStuck`:**
constructs a live initialized `MultiHeapInv` slab with three stuck objects (`pLvl1`, `pSort0`,
`pSort1`), initialized `lkNameGenMem` at `sfuWitSt + 24#64` (`ng = ⟨.anonymous, 0⟩`), and framed
`fvars` cell `cell64 sfaWitFvars 0#64`! -/
theorem sfaWit_base_inv :
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pSort0 pSort1 : BitVec 64) (H0 : LkHeapMap) (m0 : Mem 64),
      let cfg := sfuWitCfgModeV budC oc
      SfUnifiedCicMeta (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty ∧
      SfAlgLctxInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty ⟨.anonymous, 0⟩ H0
        (rcAdd1 (rcUnit pSort0) pSort1, AllocMap.empty, cell64 sfaWitFvars 0#64)
        .empty [] 100 m0 ∧
      LkAllStuck H0 ∧
      LiveExprIn H0 pSort0 (.sort .zero) ∧
      LiveExprIn H0 pSort1 (.sort (.succ .zero)) ∧
      (∀ p e, LiveExprIn H0 p e → LkExprBindFastOk e ∧ lkExprNoProj e) := by
  obtain ⟨budC, oc, pLvl1, pSort0, pSort1, H0, m0, hMeta, hInv0, hStuckH, hS0, hS1, hCases⟩ :=
    sfaWit_base_inv_full
  refine ⟨budC, oc, pSort0, pSort1, H0, m0, hMeta, hInv0, hStuckH, hS0, hS1, fun p e he => ?_⟩
  obtain ⟨o, ho⟩ := UnivTcWhnfDeepWpBase.liveExprIn_heap_some he
  rcases hCases p o ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, hEq⟩
  · rw [liveExprIn_func hInv0.to_heapWf he hS1]
    exact ⟨lkExprBindFastOk_sort (.succ .zero), trivial⟩
  · rw [liveExprIn_func hInv0.to_heapWf he hS0]
    exact ⟨lkExprBindFastOk_sort .zero, trivial⟩
  · exact False.elim (not_liveExprIn_witLvl1 (hEq ▸ ho) e he)

private theorem wit_rc_inc_1_eq_2 {h : LeanObjHdr} (h1 : h.rc = 1#32) :
    (lkIncRcN h 1).rc = 2#32 := by
  unfold lkIncRcN; rw [h1, ite_eq_right (by decide), ite_eq_left (by decide),
    ite_eq_left (by decide)]; rfl

private theorem wit_rc_inc_2_eq_3 {h : LeanObjHdr} (h2 : h.rc = 2#32) :
    (lkIncRcN h 1).rc = 3#32 := by
  unfold lkIncRcN; rw [h2, ite_eq_right (by decide), ite_eq_left (by decide),
    ite_eq_left (by decide)]; rfl

private theorem wit_decSharedAt_ne {H : LkHeapMap} {o q : BitVec 64} (hne : q ≠ o) :
    (H.decSharedAt o) q = H q := by
  unfold LkHeapMap.decSharedAt; cases H o <;> simp [LkHeapMap.insert, hne]

private theorem wit_not_liveExprIn_of_ctor {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (ht : (tag = 0 ∨ tag = 2) ∧ objs.length ≠ 1) (e : LkExpr) : ¬ LiveExprIn H p e := by
  rcases hc.2.2 with ⟨eo, ho, htag, hoth, _⟩ | ⟨_, hp, _⟩
  · refine not_liveExprIn_of_other_ne ho (fun eE hte => ?_) e
    rw [htag] at hte; rw [hoth]
    cases eE <;> simp [Core.ProofsCoreAlgCommon.lkExprTag, lkExprNumObjFields] at hte ⊢ <;>
      rcases ht with ⟨h0 | h2, hne⟩ <;> omega
  · simp [LkPersistMap.empty] at hp

private theorem sfaWit_mkCdeclFresh_chain {budC : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {pLvl1 pSort0 pSort1 : BitVec 64}
    {H0 : LkHeapMap} {m0 : Mem 64}
    (hMeta : SfUnifiedCicMeta (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty)
    (hm0 : SfAlgLctxInvAt (sfuWitCfgModeV budC oc) sfMissCodeSpecEnv SfFVarStore.empty
      ⟨.anonymous, 0⟩ H0 (rcAdd1 (rcUnit pSort0) pSort1, AllocMap.empty, cell64 sfaWitFvars 0#64)
      .empty [] 100 m0)
    (hS0 : LiveExprIn H0 pSort0 (.sort .zero))
    (hS1 : LiveExprIn H0 pSort1 (.sort (.succ .zero)))
    (hH0Cases : ∀ q o, H0 q = some o →
      (q = pSort1 ∧ o = sfaWitSort1Obj pLvl1) ∨
      (q = pSort0 ∧ o = sfaWitSort0Obj) ∨
      (q = pLvl1 ∧ o = sfaWitLvl1Obj))
    {Q : Post [i64]} {X : XPost}
    (hQ : ∀ fv H1 m1,
      let cfg := sfuWitCfgModeV budC oc
      let R0 := rcAdd1 (rcUnit pSort0) pSort1
      let fid0 := (lkNgenNextPure ⟨.anonymous, 0⟩).1
      let fvSt1 := fun id => if id = fid0 then some (.cdecl (.sort .zero)) else none
      (fv = 0#64 → ∃ ng', SfAlgLctxInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty ng' H1
        (R0, AllocMap.empty, cell64 sfaWitFvars 0#64) .empty [] 100 m1) →
      (fv ≠ 0#64 → ∃ head1,
        SfAlgLctxInvAt cfg sfMissCodeSpecEnv fvSt1 ⟨.anonymous, 1⟩ H1
          (rcAdd1 R0 fv, AllocMap.empty, cell64 sfaWitFvars 0#64)
          (VLCtx.empty.pushLam (some fid0) (.sort .zero)) [] 100 m1 ∧
        (∃ R, (cell64 (sfuWitTc + 8#64) head1 ⋆ R) m1) ∧
        LkChainPrefixH H1 head1 [(fid0, .cdecl .anonymous (.sort .zero) .default)] ∧
        LiveExprIn H1 fv (.fvar fid0) ∧ LiveExprIn H1 pSort0 (.sort .zero) ∧
        (∀ p e, LiveExprIn H1 p e →
          (∃ dp idxp fidp unp bi fid, fid ∈ [fid0] ∧
            LkTwoZoneCtor H1 LkPersistMap.empty dp 0 [idxp, fidp, unp, p] [bi] ∧
            LiveNameIn H1 fidp fid) → LkExprBindFastOk e) ∧
        (∀ p e, LiveExprIn H1 p e → lkExprNoProj e)) →
      Q (fv, ()) m1) :
    lkLctxMkCdeclFreshExtSpec
      (sfuWitRt, sfuWitTc + 8#64, sfuWitSt + 24#64, 1#64, pSort0, 0#32, ()) m0 Q X := by
  let cfg := sfuWitCfgModeV budC oc
  let R0 := rcAdd1 (rcUnit pSort0) pSort1
  let fid0 := (lkNgenNextPure ⟨.anonymous, 0⟩).1
  obtain ⟨dyn0, cs0, R_pin0, ngPfx0, ngIdx0, hSt0⟩ := SfAlgLctxInvAt.unpack hm0
  have hwf0 := hSt0.2.2.1
  have hngPfx0 : ngPfx0 = 1#64 := hSt0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hngIdx0 : ngIdx0 = 0#64 := BitVec.eq_of_toNat_eq
    hSt0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [lkLctxMkCdeclFreshExtSpec]
  rw [ite_eq_right (by decide)]
  -- Step 1 (`lk_ngen_next` non-rotating branch: `ngPfx0 = 1#64`, `ngIdx0 = 0#64`)
  dsimp only [lkNgenNextExtSpec]
  refine ⟨ngPfx0, ngIdx0, _, by
    have hmem0 := hSt0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    dsimp only [cfg, sfuWitCfgModeV] at hmem0; fperm hmem0, ?_⟩
  rw [ite_eq_right (by rw [hngIdx0]; decide)]
  refine sfaSt_inc_spec hSt0 (Or.inr (Or.inl (by rw [hngPfx0]; decide))) fun m0a hext0a hSt0a => ?_
  have hInc0aEq : H0.incAtN ngPfx0 1 = H0 := by
    unfold LkHeapMap.incAtN; cases h0 : H0 ngPfx0 with
    | none => rfl
    | some o0 =>
      have := (hwf0 ngPfx0 o0 h0).2; rw [hngPfx0] at this; exact absurd this (by decide)
  have hngPfx0a : LiveNameIn (H0.incAtN ngPfx0 1) ngPfx0 .anonymous := hngPfx0
  refine sfaSt_nameMkNum_box_spec hSt0a hngPfx0a (by rw [hngIdx0]; decide)
    fun fidp H1 m1 _ hSt1Raw hOk1 => ?_
  dsimp only
  by_cases hf0 : fidp = 0#64
  · rw [ite_eq_left hf0] at hSt1Raw ⊢
    exact hQ 0#64 H1 m1 (fun _ => ⟨⟨.anonymous, 0⟩, hSt1Raw.pack⟩) (fun h => absurd rfl h)
  · rw [ite_eq_right hf0] at hSt1Raw ⊢
    obtain ⟨hfr1a, hext1a, hfid1a, eoF, hH1fid, hFrc1, hFch1, hH1oth⟩ := hOk1 hf0
    have hfr1 : H0 fidp = none := hInc0aEq ▸ hfr1a
    have hext1 : LkHeapExt H0 H1 := LkHeapExt.trans hext0a hext1a
    have hfid1 : LiveNameIn H1 fidp fid0 := by
      simpa [fid0, lkNgenNextPure, lkNgenUintMax, hngIdx0] using hfid1a
    rcases hSt1Raw with ⟨hFr1, hdisj1, hwf1, hnd1, htc1, hmpz1, hmpzB1, hcs01, hrc1, hRlive1,
      hcs1, hfl1, hcompat1, hpref1, hndV1, hch1, hlp1, hrlp1, hngPfx1, hngIdx1, hngLe1, hfvFr1,
      hvlFr1, hstFr1, hmem1⟩
    refine ⟨ngPfx0, ngIdx0, _, by
      dsimp only [cfg, sfuWitCfgModeV] at hmem1; fperm hmem1, fun m1b hm1b => ?_⟩
    rw [ite_eq_right hf0]
    have hSt1 : SfAlgLctxStateAt cfg sfMissCodeSpecEnv SfFVarStore.empty ⟨.anonymous, 1⟩
        dyn0 cs0 R_pin0 ngPfx0 (ngIdx0 + 1#64) H1 (rcAdd1 R0 fidp) AllocMap.empty
        (cell64 sfaWitFvars 0#64) .empty [] 100 m1b :=
      ⟨hFr1, hdisj1, hwf1, hnd1, htc1, hmpz1, hmpzB1, hcs01, hrc1, hRlive1, hcs1, hfl1,
        hcompat1, hpref1, hndV1, hch1, hlp1, hrlp1, hngPfx1, by rw [hngIdx0]; decide, by decide,
        lkHeapFVarsFreshForGen_step hfvFr1, lkVLCtxFreshForGen_step hvlFr1,
        fun id d hd => lkNameFreshForGen_step (hstFr1 id d hd), by
          dsimp only [cfg, sfuWitCfgModeV]; fperm hm1b⟩
    have hS0_1 : LiveExprIn H1 pSort0 (.sort .zero) := liveExprIn_mono hext1.1 hS0
    have hS1_1 : LiveExprIn H1 pSort1 (.sort (.succ .zero)) := liveExprIn_mono hext1.1 hS1
    have hfidNeBn : fidp ≠ 1#64 := fun h => by
      subst h; rcases hfid1 with ⟨_, _, hc, _, _⟩; exact absurd hc.2.1 (by decide)
    have hfidNeS0 : fidp ≠ pSort0 := fun heq => by
      subst heq; obtain ⟨o, ho⟩ := UnivTcWhnfDeepWpBase.liveExprIn_heap_some hS0
      rw [hfr1] at ho; cases ho
    refine sfaSt_inc_spec hSt1 (liveNameIn_liveObjAt_f hfid1) fun m2 hext2 hSt2 => ?_
    have hH2fid : (H1.incAtN fidp 1) fidp = some { eoF with hdr := lkIncRcN eoF.hdr 1 } := by
      simp [LkHeapMap.incAtN, hH1fid, LkHeapMap.insert]
    have hFrc2 : (lkIncRcN eoF.hdr 1).rc = 2#32 := wit_rc_inc_1_eq_2 hFrc1
    have hfid2 : LiveNameIn (H1.incAtN fidp 1) fidp fid0 := liveNameIn_mono hext2.1 hfid1
    have hS0_2 : LiveExprIn (H1.incAtN fidp 1) pSort0 (.sort .zero) :=
      liveExprIn_mono hext2.1 hS0_1
    have hS1_2 : LiveExprIn (H1.incAtN fidp 1) pSort1 (.sort (.succ .zero)) :=
      liveExprIn_mono hext2.1 hS1_1
    have hfrGen : LkNameFreshForGen ⟨.anonymous, 1⟩ fid0 := lkNameFreshForGen_self (by decide)
    refine sfaSt_exprMkFVar_spec hSt2 hfid2 hfrGen fun fv H3 m3 _ hSt3 hOk3 => ?_
    by_cases hfv0 : fv = 0#64
    · rw [ite_eq_left hfv0] at hSt3 ⊢
      exact sfaSt_dec_spec hSt3 fun _ H4 m4 _ hSt4 =>
        hQ 0#64 H4 m4 (fun _ => ⟨⟨.anonymous, 1⟩, hSt4.pack⟩) (fun h => absurd rfl h)
    · rw [ite_eq_right hfv0] at hSt3 ⊢
      obtain ⟨hfr3, hext3, hFv3, eoFv, hH3fv, _, hFvCh, hH3oth⟩ := hOk3 hfv0
      have hfvNeFid : fv ≠ fidp := fun h => by subst h; rw [hfr3] at hH2fid; cases hH2fid
      have hH3fid : H3 fidp = some { eoF with hdr := lkIncRcN eoF.hdr 1 } :=
        (hH3oth fidp (Ne.symm hfvNeFid)).trans hH2fid
      have hfid3 : LiveNameIn H3 fidp fid0 := liveNameIn_mono hext3.1 hfid2
      have hS0_3 : LiveExprIn H3 pSort0 (.sort .zero) := liveExprIn_mono hext3.1 hS0_2
      have hS1_3 : LiveExprIn H3 pSort1 (.sort (.succ .zero)) := liveExprIn_mono hext3.1 hS1_2
      have hSortTy : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
          (.sort .zero) (.sort (.succ .zero)) :=
        IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide)
      refine sfaSt_lctxMkCdecl_spec hMeta hSt3 hfid3 (nm := .anonymous) rfl hS0_3 hfidNeBn hfidNeS0
        (bi := .default) rfl hfrGen (fun _ h => by cases h) rfl rfl
        (fun _ _ => trExprCohSub_of_noProj trivial) (.sort rfl) (by decide) hSortTy
        fun dp H4 m4 _ hOom4 hOk4 => ?_
      by_cases hd0 : dp = 0#64
      · rw [ite_eq_left hd0]
        exact sfaSt_dec_spec (hOom4 hd0) fun _ H5 m5 _ hSt5 =>
          sfaSt_dec_spec hSt5 fun _ H6 m6 _ hSt6 =>
            hQ 0#64 H6 m6 (fun _ => ⟨⟨.anonymous, 1⟩, hSt6.pack⟩) (fun h => absurd rfl h)
      · rw [ite_eq_right hd0]
        obtain ⟨head1, _, hdpFr3, hheadNeDp, hext4, hCH4, hCD4, _, hSt4,
          ⟨eoN, hH4head, _, hNch⟩, ⟨eoD, hH4dp, hDrc2, hDch⟩, hH4fidFn, hH4oth, hH4stuck⟩ :=
          hOk4 hd0
        have hDnl : LkDecNonFreeAt H4 dp := Or.inr (Or.inr ⟨eoD, hH4dp, by rw [hDrc2]; decide⟩)
        refine sfaSt_dec_nonfree_spec hSt4 hDnl fun m5 hSt5 => ?_
        let H5 := H4.decSharedAt dp
        have hdpNeFid : dp ≠ fidp := fun h => by subst h; rw [hdpFr3] at hH3fid; cases hH3fid
        have hH5fid : H5 fidp = some { eoF with hdr := lkIncRcN (lkIncRcN eoF.hdr 1) 1 } :=
          (wit_decSharedAt_ne (Ne.symm hdpNeFid)).trans (hH4fidFn _ hH3fid)
        have hFrc3 : (lkIncRcN (lkIncRcN eoF.hdr 1) 1).rc = 3#32 := wit_rc_inc_2_eq_3 hFrc2
        have hFnl : LkDecNonFreeAt H5 fidp := Or.inr (Or.inr ⟨_, hH5fid, by rw [hFrc3]; decide⟩)
        have hSt5Sw : SfAlgLctxStateAt cfg sfMissCodeSpecEnv
            (fun id => if id = fid0 then some (.cdecl (.sort .zero)) else none)
            ⟨.anonymous, 1⟩ { dyn0 with head := head1, numIdx := dyn0.numIdx + 1#64 }
            cs0 R_pin0 ngPfx0 (ngIdx0 + 1#64) H5 (rcAdd1 (rcAdd1 R0 fv) fidp) AllocMap.empty
            (cell64 sfaWitFvars 0#64)
            (VLCtx.empty.pushLam (some fid0) (.sort .zero)) [] 100 m5 := by
          have hsw : rcAdd1 (rcAdd1 R0 fidp) fv = rcAdd1 (rcAdd1 R0 fv) fidp := by
            funext q; unfold rcAdd1; omega
          rwa [hsw] at hSt5
        refine sfaSt_dec_nonfree_spec hSt5Sw hFnl fun m6 hSt6 => ?_
        let H6 := H5.decSharedAt fidp
        have hle46 : H4 ⊆_heap H6 :=
          LkHeapLe.trans (lkHeapLe_of_decSharedAt H4 dp) (lkHeapLe_of_decSharedAt H5 fidp)
        have hle36 : H3 ⊆_heap H6 := LkHeapLe.trans hext4.1 hle46
        have hwf6 := hSt6.2.2.1
        have hFv6 : LiveExprIn H6 fv (.fvar fid0) := liveExprIn_mono hle36 hFv3
        have hS0_6 : LiveExprIn H6 pSort0 (.sort .zero) := liveExprIn_mono hle36 hS0_3
        have hS1_6 : LiveExprIn H6 pSort1 (.sort (.succ .zero)) := liveExprIn_mono hle36 hS1_3
        have hFid6 : LiveNameIn H6 fidp fid0 := liveNameIn_mono hle36 hfid3
        have hCH6 : LkTwoZoneCtor H6 LkPersistMap.empty head1 0 [dp, dyn0.head]
            (scalarToBytes i64 fid0.hash) :=
          lkTwoZoneCtor_monoOn (S := fun _ => True) hle46.to_on.to_lkHeapMonoOn trivial hCH4
        have hCD6 : LkTwoZoneCtor H6 LkPersistMap.empty dp 0
            [lkBox dyn0.numIdx, fidp, 1#64, pSort0] [0] :=
          lkTwoZoneCtor_monoOn (S := fun _ => True) hle46.to_on.to_lkHeapMonoOn trivial hCD4
        -- Exact domain characterization of `H6` (7 objects total!)
        have hH6Cases : ∀ q o, H6 q = some o →
            (q = head1 ∧ o.pay.children = [dp, dyn0.head]) ∨
            (q = dp ∧ o.pay.children = [lkBox dyn0.numIdx, fidp, 1#64, pSort0]) ∨
            (q = fidp ∧ o.pay.children = [ngPfx0, lkBox ngIdx0]) ∨
            (q = fv ∧ o.pay.children = [fidp]) ∨
            (q = pSort1 ∧ o = sfaWitSort1Obj pLvl1) ∨
            (q = pSort0 ∧ o = sfaWitSort0Obj) ∨
            (q = pLvl1 ∧ o = sfaWitLvl1Obj) := by
          intro q o hq
          by_cases hqf : q = fidp
          · subst q
            have hEq : H6 fidp =
                some { eoF with hdr := lkDecRc1 (lkIncRcN (lkIncRcN eoF.hdr 1) 1) } := by
              unfold H6 LkHeapMap.decSharedAt; rw [hH5fid]; simp [LkHeapMap.insert]
            rw [hEq, Option.some.injEq] at hq; subst hq; exact Or.inr (Or.inr (Or.inl ⟨rfl, hFch1⟩))
          · dsimp only [H6] at hq; rw [wit_decSharedAt_ne hqf] at hq
            by_cases hqd : q = dp
            · subst q
              have hEq : H5 dp = some { eoD with hdr := lkDecRc1 eoD.hdr } := by
                unfold H5 LkHeapMap.decSharedAt; rw [hH4dp]; simp [LkHeapMap.insert]
              rw [hEq, Option.some.injEq] at hq; subst hq; exact Or.inr (Or.inl ⟨rfl, hDch⟩)
            · dsimp only [H5] at hq; rw [wit_decSharedAt_ne hqd] at hq
              by_cases hqh : q = head1
              · subst q; rw [hH4head, Option.some.injEq] at hq; subst hq
                exact Or.inl ⟨rfl, hNch⟩
              · by_cases hq1 : q = 1#64
                · subst q
                  have hns := (hwf6 1#64 o (by
                    dsimp only [H6, H5]
                    rw [wit_decSharedAt_ne hqf, wit_decSharedAt_ne hqd]; exact hq)).2
                  exact absurd hns (by decide)
                · by_cases hqs0 : q = pSort0
                  · subst q
                    obtain ⟨o0, ho0⟩ := UnivTcWhnfDeepWpBase.liveExprIn_heap_some hS0
                    have ho0Eq : o0 = sfaWitSort0Obj := by
                      rcases hH0Cases pSort0 o0 ho0 with ⟨heq, _⟩ | ⟨_, rfl⟩ | ⟨heq, hoEq⟩
                      · exact False.elim (by
                          have := liveExprIn_func hwf0 hS0 (heq ▸ hS1); cases this)
                      · rfl
                      · exact False.elim (not_liveExprIn_witLvl1 (hoEq ▸ ho0) _ hS0)
                    subst ho0Eq
                    have h2s0 : (H1.incAtN fidp 1) pSort0 = some sfaWitSort0Obj := by
                      unfold LkHeapMap.incAtN; rw [hH1fid]
                      simp [LkHeapMap.insert, Ne.symm hfidNeS0,
                        hH1oth pSort0 (Ne.symm hfidNeS0), hInc0aEq, ho0]
                    have hpNeFv : pSort0 ≠ fv := fun heq => by
                      rw [heq, hfr3] at h2s0; cases h2s0
                    have h3s0 : H3 pSort0 = some sfaWitSort0Obj :=
                      (hH3oth pSort0 hpNeFv).trans h2s0
                    have h4s0 : H4 pSort0 = some sfaWitSort0Obj := hH4stuck pSort0 _ h3s0 rfl
                    rw [h4s0, Option.some.injEq] at hq; subst hq
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
                  · rw [hH4oth q hqh hqd hqf hq1 hqs0] at hq
                    by_cases hqfv : q = fv
                    · subst q; rw [hH3fv, Option.some.injEq] at hq; subst hq
                      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hFvCh⟩)))
                    · rw [hH3oth q hqfv] at hq
                      have h2q : (H1.incAtN fidp 1) q = H1 q := by
                        unfold LkHeapMap.incAtN; rw [hH1fid]; simp [LkHeapMap.insert, hqf]
                      rw [h2q, hH1oth q hqf, hInc0aEq] at hq
                      rcases hH0Cases q o hq with h1 | h2 | h3
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2)))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3)))))
        have hDomAll6 : ∀ p e, LiveExprIn H6 p e →
            (∃ dp' idxp' fidp' unp' bi' fid', fid' ∈ [fid0] ∧
              LkTwoZoneCtor H6 LkPersistMap.empty dp' 0 [idxp', fidp', unp', p] [bi'] ∧
              LiveNameIn H6 fidp' fid') → LkExprBindFastOk e := by
          intro p e he ⟨dp', idxp', fidp', unp', bi', _, _, hcd', _⟩
          rcases hcd'.2.2 with ⟨o', ho', _, _, hpay'⟩ | ⟨_, hp', _⟩
          · have hch' : o'.pay.children = [idxp', fidp', unp', p] := by rw [hpay']; rfl
            rcases hH6Cases dp' o' ho' with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ |
              ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · rw [hc] at hch'; cases hch'
            · rw [hc] at hch'
              injection hch' with _ h2; injection h2 with _ h3; injection h3 with _ h4
              injection h4 with hpEq _; subst hpEq
              rw [liveExprIn_func hwf6 he hS0_6]; exact lkExprBindFastOk_sort .zero
            · rw [hc] at hch'; cases hch'
            · rw [hc] at hch'; cases hch'
            · simp [sfaWitSort1Obj, LkObjPayload.children] at hch'
            · simp [sfaWitSort0Obj, LkObjPayload.children] at hch'
            · simp [sfaWitLvl1Obj, LkObjPayload.children] at hch'
          · simp [LkPersistMap.empty] at hp'
        have hNoProj6 : ∀ p e, LiveExprIn H6 p e → lkExprNoProj e := by
          intro p e he
          obtain ⟨o, ho⟩ := UnivTcWhnfDeepWpBase.liveExprIn_heap_some he
          rcases hH6Cases p o ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
            ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, hoEq⟩
          · exact False.elim (wit_not_liveExprIn_of_ctor hCH6 ⟨Or.inl rfl, by simp⟩ e he)
          · exact False.elim (wit_not_liveExprIn_of_ctor hCD6 ⟨Or.inl rfl, by simp⟩ e he)
          · rcases hFid6 with ⟨_, _, hcF, _, _⟩
            exact False.elim (wit_not_liveExprIn_of_ctor hcF ⟨Or.inr rfl, by simp⟩ e he)
          · rw [liveExprIn_func hwf6 he hFv6]; trivial
          · rw [liveExprIn_func hwf6 he hS1_6]; trivial
          · rw [liveExprIn_func hwf6 he hS0_6]; trivial
          · exact False.elim (not_liveExprIn_witLvl1 (hoEq ▸ ho) e he)
        have hmem6 := hSt6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have hhd6 : ∃ R, (cell64 (sfuWitTc + 8#64) head1 ⋆ R) m6 :=
          ⟨_, by unfold lkTypeCheckerMem lkLocalCtxMem at hmem6
                 dsimp only [cfg, sfuWitCfgModeV] at hmem6; fperm hmem6⟩
        have hpref4 : LkChainPrefixH H4 head1
            [(fid0, .cdecl .anonymous (.sort .zero) .default)] :=
          ⟨dp, dyn0.head, lkBox dyn0.numIdx, fidp, 1#64, pSort0, hCH4,
            liveNameIn_mono hext4.1 hfid3, ⟨hCD4, rfl, liveExprIn_mono hext4.1 hS0_3⟩, trivial⟩
        exact hQ fv H6 m6 (fun h => absurd h hfv0) fun _ =>
          ⟨head1, hSt6.pack, hhd6,
            lkChainPrefixH_mono_on hle46.to_on (heapClosed_true H4) trivial hpref4,
            hFv6, hS0_6, hDomAll6, hNoProj6⟩

private theorem sfaWit_mkLdeclFresh_chain {budC : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {pSort0 pSort1 : BitVec 64}
    {H0 : LkHeapMap} {m0 : Mem 64}
    (hMeta : SfUnifiedCicMeta (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty)
    (hm0 : SfAlgLctxInvAt (sfuWitCfgModeV budC oc) sfMissCodeSpecEnv SfFVarStore.empty
      ⟨.anonymous, 0⟩ H0 (rcAdd1 (rcUnit pSort0) pSort1, AllocMap.empty, cell64 sfaWitFvars 0#64)
      .empty [] 100 m0)
    (hS0 : LiveExprIn H0 pSort0 (.sort .zero))
    (hS1 : LiveExprIn H0 pSort1 (.sort (.succ .zero)))
    {Q : Post [i64]} {X : XPost}
    (hQ : ∀ fv H1 m1,
      let cfg := sfuWitCfgModeV budC oc
      let R0 := rcAdd1 (rcUnit pSort0) pSort1
      let fid0 := (lkNgenNextPure ⟨.anonymous, 0⟩).1
      let fvSt1 := fun id => if id = fid0 then some (.ldecl (.sort (.succ .zero)) (.sort .zero))
        else none
      (fv = 0#64 → ∃ ng', SfAlgLctxInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty ng' H1
        (R0, AllocMap.empty, cell64 sfaWitFvars 0#64) .empty [] 100 m1) →
      (fv ≠ 0#64 → ∃ head1,
        SfAlgLctxInvAt cfg sfMissCodeSpecEnv fvSt1 ⟨.anonymous, 1⟩ H1
          (rcAdd1 R0 fv, AllocMap.empty, cell64 sfaWitFvars 0#64)
          (VLCtx.empty.pushLet (some fid0) (.sort (.succ .zero)) (.sort .zero)) [] 100 m1 ∧
        (∃ R, (cell64 (sfuWitTc + 8#64) head1 ⋆ R) m1) ∧
        LkChainPrefixH H1 head1 [(fid0, .ldecl .anonymous (.sort (.succ .zero)) (.sort .zero))] ∧
        LiveExprIn H1 fv (.fvar fid0) ∧ LiveExprIn H1 pSort0 (.sort .zero)) →
      Q (fv, ()) m1) :
    lkLctxMkLdeclFreshExtSpec
      (sfuWitRt, sfuWitTc + 8#64, sfuWitSt + 24#64, 1#64, pSort1, pSort0, ()) m0 Q X := by
  let cfg := sfuWitCfgModeV budC oc
  let R0 := rcAdd1 (rcUnit pSort0) pSort1
  let fid0 := (lkNgenNextPure ⟨.anonymous, 0⟩).1
  obtain ⟨dyn0, cs0, R_pin0, ngPfx0, ngIdx0, hSt0⟩ := SfAlgLctxInvAt.unpack hm0
  dsimp only [lkLctxMkLdeclFreshExtSpec]
  rw [ite_eq_right (by decide)]
  refine sfaSt_ngenNext_spec hSt0 fun fidp H1 m1 _ hOom1 hOk1 => ?_
  by_cases hf0 : fidp = 0#64
  · rw [ite_eq_left hf0]
    exact hQ 0#64 H1 m1 (fun _ => ⟨⟨.anonymous, 0⟩, (hOom1 hf0).pack⟩) (fun h => absurd rfl h)
  · rw [ite_eq_right hf0]
    obtain ⟨ngPfx1, ngIdx1, hfr1, hext1, hfid1, hSt1, eoF, _, hH1fid, hFrc1, _⟩ := hOk1 hf0
    have hS0_1 : LiveExprIn H1 pSort0 (.sort .zero) := liveExprIn_mono hext1.1 hS0
    have hS1_1 : LiveExprIn H1 pSort1 (.sort (.succ .zero)) := liveExprIn_mono hext1.1 hS1
    have hfidNeLn : fidp ≠ 1#64 := fun h => by
      subst h; rcases hfid1 with ⟨_, _, hc, _, _⟩; exact absurd hc.2.1 (by decide)
    have hfidNeS0 : fidp ≠ pSort0 := fun heq => by
      subst heq; obtain ⟨o, ho⟩ := UnivTcWhnfDeepWpBase.liveExprIn_heap_some hS0
      rw [hfr1] at ho; cases ho
    have hfidNeS1 : fidp ≠ pSort1 := fun heq => by
      subst heq; obtain ⟨o, ho⟩ := UnivTcWhnfDeepWpBase.liveExprIn_heap_some hS1
      rw [hfr1] at ho; cases ho
    refine sfaSt_inc_spec hSt1 (liveNameIn_liveObjAt_f hfid1) fun m2 hext2 hSt2 => ?_
    have hH2fid : (H1.incAtN fidp 1) fidp = some { eoF with hdr := lkIncRcN eoF.hdr 1 } := by
      simp [LkHeapMap.incAtN, hH1fid, LkHeapMap.insert]
    have hFrc2 : (lkIncRcN eoF.hdr 1).rc = 2#32 := wit_rc_inc_1_eq_2 hFrc1
    have hfid2 : LiveNameIn (H1.incAtN fidp 1) fidp fid0 := liveNameIn_mono hext2.1 hfid1
    have hS0_2 : LiveExprIn (H1.incAtN fidp 1) pSort0 (.sort .zero) :=
      liveExprIn_mono hext2.1 hS0_1
    have hS1_2 : LiveExprIn (H1.incAtN fidp 1) pSort1 (.sort (.succ .zero)) :=
      liveExprIn_mono hext2.1 hS1_1
    have hfrGen : LkNameFreshForGen ⟨.anonymous, 1⟩ fid0 := lkNameFreshForGen_self (by decide)
    refine sfaSt_exprMkFVar_spec hSt2 hfid2 hfrGen fun fv H3 m3 _ hSt3 hOk3 => ?_
    by_cases hfv0 : fv = 0#64
    · rw [ite_eq_left hfv0] at hSt3 ⊢
      exact sfaSt_dec_spec hSt3 fun _ H4 m4 _ hSt4 =>
        hQ 0#64 H4 m4 (fun _ => ⟨⟨.anonymous, 1⟩, hSt4.pack⟩) (fun h => absurd rfl h)
    · rw [ite_eq_right hfv0] at hSt3 ⊢
      obtain ⟨hfr3, hext3, hFv3, _, _, _, _, hH3oth⟩ := hOk3 hfv0
      have hfvNeFid : fv ≠ fidp := fun h => by subst h; rw [hfr3] at hH2fid; cases hH2fid
      have hH3fid : H3 fidp = some { eoF with hdr := lkIncRcN eoF.hdr 1 } :=
        (hH3oth fidp (Ne.symm hfvNeFid)).trans hH2fid
      have hfid3 : LiveNameIn H3 fidp fid0 := liveNameIn_mono hext3.1 hfid2
      have hS0_3 : LiveExprIn H3 pSort0 (.sort .zero) := liveExprIn_mono hext3.1 hS0_2
      have hS1_3 : LiveExprIn H3 pSort1 (.sort (.succ .zero)) := liveExprIn_mono hext3.1 hS1_2
      have hTy0 : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
          (.sort .zero) (.sort (.succ .zero)) :=
        IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide)
      have hTy1 : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
          (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) :=
        IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide)
      refine sfaSt_lctxMkLdecl_spec hMeta hSt3 hfid3 (nm := .anonymous) rfl hS1_3 hS0_3
        hfidNeLn hfidNeS1 hfidNeS0 hfrGen (fun _ h => by cases h) rfl rfl rfl
        (fun _ _ => trExprCohSub_of_noProj trivial) (fun _ _ => trExprCohSub_of_noProj trivial)
        (.sort rfl) (.sort rfl) (by decide) hTy1 hTy0 fun dp H4 m4 _ hOom4 hOk4 => ?_
      by_cases hd0 : dp = 0#64
      · rw [ite_eq_left hd0]
        exact sfaSt_dec_spec (hOom4 hd0) fun _ H5 m5 _ hSt5 =>
          sfaSt_dec_spec hSt5 fun _ H6 m6 _ hSt6 =>
            hQ 0#64 H6 m6 (fun _ => ⟨⟨.anonymous, 1⟩, hSt6.pack⟩) (fun h => absurd rfl h)
      · rw [ite_eq_right hd0]
        obtain ⟨head1, _, hdpFr3, _, hext4, hCH4, hCD4, _, hSt4, _, ⟨eoD, hH4dp, hDrc2, _⟩,
          hH4fidFn, _, _⟩ := hOk4 hd0
        have hDnl : LkDecNonFreeAt H4 dp := Or.inr (Or.inr ⟨eoD, hH4dp, by rw [hDrc2]; decide⟩)
        refine sfaSt_dec_nonfree_spec hSt4 hDnl fun m5 hSt5 => ?_
        let H5 := H4.decSharedAt dp
        have hdpNeFid : dp ≠ fidp := fun h => by subst h; rw [hdpFr3] at hH3fid; cases hH3fid
        have hH5fid : H5 fidp = some { eoF with hdr := lkIncRcN (lkIncRcN eoF.hdr 1) 1 } :=
          (wit_decSharedAt_ne (Ne.symm hdpNeFid)).trans (hH4fidFn _ hH3fid)
        have hFrc3 : (lkIncRcN (lkIncRcN eoF.hdr 1) 1).rc = 3#32 := wit_rc_inc_2_eq_3 hFrc2
        have hFnl : LkDecNonFreeAt H5 fidp := Or.inr (Or.inr ⟨_, hH5fid, by rw [hFrc3]; decide⟩)
        have hSt5Sw : SfAlgLctxStateAt cfg sfMissCodeSpecEnv
            (fun id => if id = fid0 then some (.ldecl (.sort (.succ .zero)) (.sort .zero))
              else none)
            ⟨.anonymous, 1⟩ { dyn0 with head := head1, numIdx := dyn0.numIdx + 1#64 }
            cs0 R_pin0 ngPfx1 ngIdx1 H5 (rcAdd1 (rcAdd1 R0 fv) fidp) AllocMap.empty
            (cell64 sfaWitFvars 0#64)
            (VLCtx.empty.pushLet (some fid0) (.sort (.succ .zero)) (.sort .zero)) [] 100 m5 := by
          have hsw : rcAdd1 (rcAdd1 R0 fidp) fv = rcAdd1 (rcAdd1 R0 fv) fidp := by
            funext q; unfold rcAdd1; omega
          rwa [hsw] at hSt5
        refine sfaSt_dec_nonfree_spec hSt5Sw hFnl fun m6 hSt6 => ?_
        let H6 := H5.decSharedAt fidp
        have hle46 : H4 ⊆_heap H6 :=
          LkHeapLe.trans (lkHeapLe_of_decSharedAt H4 dp) (lkHeapLe_of_decSharedAt H5 fidp)
        have hmem6 := hSt6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have hhd6 : ∃ R, (cell64 (sfuWitTc + 8#64) head1 ⋆ R) m6 :=
          ⟨_, by unfold lkTypeCheckerMem lkLocalCtxMem at hmem6
                 dsimp only [cfg, sfuWitCfgModeV] at hmem6; fperm hmem6⟩
        have hpref4 : LkChainPrefixH H4 head1
            [(fid0, .ldecl .anonymous (.sort (.succ .zero)) (.sort .zero))] :=
          ⟨dp, dyn0.head, lkBox dyn0.numIdx, fidp, 1#64, pSort1, hCH4,
            liveNameIn_mono hext4.1 hfid3,
            ⟨pSort0, hCD4, rfl, liveExprIn_mono hext4.1 hS1_3, liveExprIn_mono hext4.1 hS0_3⟩,
            trivial⟩
        exact hQ fv H6 m6 (fun h => absurd h hfv0) fun _ =>
          ⟨head1, hSt6.pack, hhd6,
            lkChainPrefixH_mono_on hle46.to_on (heapClosed_true H4) trivial hpref4,
            liveExprIn_mono (LkHeapLe.trans hext4.1 hle46) hFv3,
            liveExprIn_mono (LkHeapLe.trans hext4.1 hle46) hS0_3⟩

/-- **Master `0`-Hypothesis All-5-Target Non-Vacuity Witness (`sfaWit_all5_compiled_targets`):**
On the closed zero-mock compiled environment `Γ := sfAlgLctxCompiledEnv sfMissCodeSpecEnv`
(backed by `sfAlgLctxCompiledEnv_sound` on `sfAlgLctxCompiledMod`, with all 20 LocalCtx/Core fns
verified in BOTH `lkSfRtLiveMod.fns` and `lkSfFullMod.fns`), unconditionally executes ALL **5**
real compiled LocalCtx C0 WPs directly on real finite `Mem 64` (`0` hypotheses, `0` mocks!):
1. `lk_lctx_mk_cdecl_fresh.body` (both bundled `LkLctxScopeExtH` / `LctxPushOwnedC` / `FreshOwnedH`
   / `BorrowStepH` AND chained into `lk_lctx_validate_fvars.body` → `1#32`, `lk_lctx_mk_pi.body`
   → `Prop → Prop`, and `lk_lctx_mk_lambda.body` → `fun _ : Prop => Prop`)!
2. `lk_lctx_mk_ldecl_fresh.body` (both bundled `LkLctxScopeExtH` / `LctxPushOwnedC` AND chained into
   dead-let `lk_lctx_mk_pi.body(..., remDead = 1#32)` → `Prop`)!
3. `lk_lctx_validate_fvars.body` negative case (`[pSort0]` → `0#32`)! -/
theorem sfaWit_all5_compiled_targets :
    let Γ := sfAlgLctxCompiledEnv sfMissCodeSpecEnv
    (∀ ro nm as bs xs m Q X, Γ nm as bs xs m Q X →
      ∃ f ∈ sfAlgLctxCompiledMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro Γ sfMissCodeSpecEnv f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    (∀ f ∈ sfAlgLctxExtraFns, f ∈ lkSfRtLiveMod.fns ∧ f ∈ lkSfFullMod.fns) ∧
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pSort0 pSort1 : BitVec 64) (H0 : LkHeapMap) (m0 m0Neg : Mem 64),
      let cfg := sfuWitCfgModeV budC oc
      let R0 := rcAdd1 (rcUnit pSort0) pSort1
      let S0 := LkLiveObjAtH H0
      let fid0 := (lkNgenNextPure ⟨.anonymous, 0⟩).1
      SfAlgLctxInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty ⟨.anonymous, 0⟩ H0
        (R0, AllocMap.empty, cell64 sfaWitFvars 0#64) .empty [] 100 m0 ∧
      LkAllStuck H0 ∧
      -- Target 3 (negative: `[pSort0]` rejected with `0#32`)
      Func.wp Γ lk_lctx_validate_fvars.body (sfuWitTc + 8#64, 1#64, sfaWitFvars, ()) m0Neg
        (fun (r, ()) m' => r = 0#32 ∧ m' = m0Neg) (fun _ _ _ _ => False) ∧
      -- Target 1 (`lk_lctx_mk_cdecl_fresh.body`) with bundled `LkLctxScopeExtH` + `LctxPushOwnedC`
      Func.wp Γ lk_lctx_mk_cdecl_fresh.body
        (sfuWitRt, sfuWitTc + 8#64, sfuWitSt + 24#64, 1#64, pSort0, 0#32, ()) m0
        (fun (fv, ()) m1 => ∃ H1,
          (fv = 0#64 → ∃ ng', SfAlgLctxInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty ng' H1
            (R0, AllocMap.empty, cell64 sfaWitFvars 0#64) .empty [] 100 m1) ∧
          (fv ≠ 0#64 → ∃ head head1,
            BorrowStepH S0 H0 H1 ∧ LkLctxScopeExtH H1 S0 head head1 ∧
            FreshOwnedH H0 H1 S0 fv ∧
            UnivTcInferCastBWpDefs.LctxPushOwnedC H0 H1 S0 head fv head1 ∧
            SfAlgLctxInvAt cfg sfMissCodeSpecEnv
              (fun id => if id = fid0 then some (.cdecl (.sort .zero)) else none)
              ⟨.anonymous, 1⟩ H1 (rcAdd1 R0 fv, AllocMap.empty, cell64 sfaWitFvars 0#64)
              (VLCtx.empty.pushLam (some fid0) (.sort .zero)) [] 100 m1))
        (fun _ _ _ _ => False) ∧
      -- Target 1 chained into Targets 3 (`1#32`), 4 (`Prop → Prop`), 5 (`fun _ : Prop => Prop`)
      Func.wp Γ lk_lctx_mk_cdecl_fresh.body
        (sfuWitRt, sfuWitTc + 8#64, sfuWitSt + 24#64, 1#64, pSort0, 0#32, ()) m0
        (fun (fv, ()) m1 => ∃ H1,
          (fv = 0#64 → ∃ ng', SfAlgLctxInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty ng' H1
            (R0, AllocMap.empty, cell64 sfaWitFvars 0#64) .empty [] 100 m1) ∧
          (fv ≠ 0#64 → ∃ m1',
            Func.wp Γ lk_lctx_validate_fvars.body (sfuWitTc + 8#64, 1#64, sfaWitFvars, ()) m1'
              (fun (r, ()) m' => r = 1#32 ∧ m' = m1') (fun _ _ _ _ => False) ∧
            Func.wp Γ lk_lctx_mk_pi.body
              (sfuWitRt, sfuWitTc + 8#64, 1#64, sfaWitFvars, pSort0, 0#32, ()) m1'
              (fun (res, ()) m2 => ∃ H2,
                SfAlgLctxInvAt cfg sfMissCodeSpecEnv
                  (fun id => if id = fid0 then some (.cdecl (.sort .zero)) else none)
                  ⟨.anonymous, 1⟩ H2
                  (if res = 0#64 then rcAdd1 R0 fv else rcAdd1 (rcAdd1 R0 fv) res,
                    AllocMap.empty, cell64 sfaWitFvars fv)
                  (VLCtx.empty.pushLam (some fid0) (.sort .zero)) [] 100 m2 ∧
                (res ≠ 0#64 → denVOfHC (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty []
                  (fun _ => 0) H2 .empty res (.forallE (.sort .zero) (.sort .zero))))
              (fun _ _ _ _ => False) ∧
            Func.wp Γ lk_lctx_mk_lambda.body
              (sfuWitRt, sfuWitTc + 8#64, 1#64, sfaWitFvars, pSort0, 0#32, ()) m1'
              (fun (lam, ()) m2 => ∃ H2,
                SfAlgLctxInvAt cfg sfMissCodeSpecEnv
                  (fun id => if id = fid0 then some (.cdecl (.sort .zero)) else none)
                  ⟨.anonymous, 1⟩ H2
                  (if lam = 0#64 then rcAdd1 R0 fv else rcAdd1 (rcAdd1 R0 fv) lam,
                    AllocMap.empty, cell64 sfaWitFvars fv)
                  (VLCtx.empty.pushLam (some fid0) (.sort .zero)) [] 100 m2 ∧
                (lam ≠ 0#64 → denVOfHC (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty []
                  (fun _ => 0) H2 .empty lam (.lam (.sort .zero) (.sort .zero))))
              (fun _ _ _ _ => False)))
        (fun _ _ _ _ => False) ∧
      -- Target 2 (`lk_lctx_mk_ldecl_fresh.body`) with bundled `LkLctxScopeExtH` + `LctxPushOwnedC`
      Func.wp Γ lk_lctx_mk_ldecl_fresh.body
        (sfuWitRt, sfuWitTc + 8#64, sfuWitSt + 24#64, 1#64, pSort1, pSort0, ()) m0
        (fun (fv, ()) m1 => ∃ H1,
          (fv = 0#64 → ∃ ng', SfAlgLctxInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty ng' H1
            (R0, AllocMap.empty, cell64 sfaWitFvars 0#64) .empty [] 100 m1) ∧
          (fv ≠ 0#64 → ∃ head head1,
            BorrowStepH S0 H0 H1 ∧ LkLctxScopeExtH H1 S0 head head1 ∧
            FreshOwnedH H0 H1 S0 fv ∧
            UnivTcInferCastBWpDefs.LctxPushOwnedC H0 H1 S0 head fv head1 ∧
            SfAlgLctxInvAt cfg sfMissCodeSpecEnv
              (fun id => if id = fid0 then some (.ldecl (.sort (.succ .zero)) (.sort .zero))
                else none)
              ⟨.anonymous, 1⟩ H1 (rcAdd1 R0 fv, AllocMap.empty, cell64 sfaWitFvars 0#64)
              (VLCtx.empty.pushLet (some fid0) (.sort (.succ .zero)) (.sort .zero)) [] 100 m1))
        (fun _ _ _ _ => False) ∧
      -- Target 2 chained into Target 4 dead-let (`remDead = 1` → `Prop`)
      Func.wp Γ lk_lctx_mk_ldecl_fresh.body
        (sfuWitRt, sfuWitTc + 8#64, sfuWitSt + 24#64, 1#64, pSort1, pSort0, ()) m0
        (fun (fv, ()) m1 => ∃ H1,
          (fv = 0#64 → ∃ ng', SfAlgLctxInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty ng' H1
            (R0, AllocMap.empty, cell64 sfaWitFvars 0#64) .empty [] 100 m1) ∧
          (fv ≠ 0#64 → ∃ m1',
            Func.wp Γ lk_lctx_mk_pi.body
              (sfuWitRt, sfuWitTc + 8#64, 1#64, sfaWitFvars, pSort0, 1#32, ()) m1'
              (fun (res, ()) m2 => ∃ H2,
                SfAlgLctxInvAt cfg sfMissCodeSpecEnv
                  (fun id => if id = fid0 then some (.ldecl (.sort (.succ .zero)) (.sort .zero))
                    else none)
                  ⟨.anonymous, 1⟩ H2
                  (if res = 0#64 then rcAdd1 R0 fv else rcAdd1 (rcAdd1 R0 fv) res,
                    AllocMap.empty, cell64 sfaWitFvars fv)
                  (VLCtx.empty.pushLet (some fid0) (.sort (.succ .zero)) (.sort .zero)) [] 100 m2 ∧
                (res ≠ 0#64 → LiveExprIn H2 res (.sort .zero)))
              (fun _ _ _ _ => False)))
        (fun _ _ _ _ => False) := by
  let Γ := sfAlgLctxCompiledEnv sfMissCodeSpecEnv
  have hSnd : ∀ ro nm as bs xs m Q X, Γ nm as bs xs m Q X →
      ∃ f ∈ sfAlgLctxCompiledMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro Γ sfMissCodeSpecEnv f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X :=
    fun ro => sfAlgLctxCompiledEnv_sound ro sfMissCodeSpecEnv sfMissCodeSpecEnv_mono
  have hMem20 : ∀ f ∈ sfAlgLctxExtraFns, f ∈ lkSfRtLiveMod.fns ∧ f ∈ lkSfFullMod.fns :=
    fun f hf => ⟨sfAlgLctxExtraFns_mem_rtLiveMod f hf, sfAlgLctxExtraFns_mem_fullMod f hf⟩
  have hTgts := sfAlgLctxCompiledEnv_has_targets sfMissCodeSpecEnv
  have hBindHas := hTgts.2.2.2.1
  have hUCal := sfUnifiedCompiledCalleeEnv_compiled sfMissCodeSpecEnv
  have hLUni : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfUnifiedCompiledEnv sfMissCodeSpecEnv).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inl (h xs m Q X hs)
  have hLEx : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfAlgLctxExtraSpecs).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  have hSatEx : (Env.ofTable sfAlgLctxExtraSpecs).Sat sfAlgLctxExtraSpecs := by
    apply Env.Sat.ofTable_self
    have hEq : sfAlgLctxExtraSpecs.map SpecEntry.name =
        [ "lk_name_mk_num", "lk_expr_mk_fvar", "lk_expr_mk_lam", "lk_expr_mk_forall"
        , "lk_expr_mk_let", "lk_ngen_next", "lk_ldecl_mk_cdecl", "lk_ldecl_mk_ldecl"
        , "lk_lctx_mk_cdecl", "lk_lctx_mk_ldecl", "lk_lctx_mk_cdecl_fresh"
        , "lk_lctx_mk_ldecl_fresh", "lk_lctx_validate_fvars", "lk_expr_abstract"
        , "lk_expr_has_loose_bvar", "lk_expr_shift_loose_bvars_core"
        , "lk_expr_lower_loose_bvars", "lk_lctx_mk_binding", "lk_lctx_mk_pi"
        , "lk_lctx_mk_lambda" ] := rfl
    rw [hEq]; decide
  have hInc : Γ.Has "lk_inc" lkIncSpec := hLUni hUCal.hRtCore.inc_has
  have hDec : Γ.Has "lk_dec" lkDecExtCoreSpec := hLUni hUCal.hDecExt
  have hFindFv : Γ.Has "lk_lctx_find_decl_fvar" lkLctxFindDeclFvarSpec :=
    hLUni hUCal.hLower.hFindFvar
  have hMkFVar : Γ.Has "lk_expr_mk_fvar" lkExprMkFVarExtSpec :=
    hLEx (Env.Sat.has_of_noExit_false hSatEx
      (e := ⟨"lk_expr_mk_fvar", _, _, lkExprMkFVarExtSpec, false⟩)
      (by dsimp only [sfAlgLctxExtraSpecs]; simp) rfl)
  have hNext : Γ.Has "lk_ngen_next" lkNgenNextExtSpec :=
    hLEx (Env.Sat.has_of_noExit_false hSatEx
      (e := ⟨"lk_ngen_next", _, _, lkNgenNextExtSpec, false⟩)
      (by dsimp only [sfAlgLctxExtraSpecs]; simp) rfl)
  have hLctxC : Γ.Has "lk_lctx_mk_cdecl" lkLctxMkCdeclExtSpec :=
    hLEx (Env.Sat.has_of_noExit_false hSatEx
      (e := ⟨"lk_lctx_mk_cdecl", _, _, lkLctxMkCdeclExtSpec, false⟩)
      (by dsimp only [sfAlgLctxExtraSpecs]; simp) rfl)
  have hLctxL : Γ.Has "lk_lctx_mk_ldecl" lkLctxMkLdeclExtSpec :=
    hLEx (Env.Sat.has_of_noExit_false hSatEx
      (e := ⟨"lk_lctx_mk_ldecl", _, _, lkLctxMkLdeclExtSpec, false⟩)
      (by dsimp only [sfAlgLctxExtraSpecs]; simp) rfl)
  obtain ⟨budC, oc, pLvl1, pSort0, pSort1, H0, m0, hMeta, hm0, hStuck0, hS0, hS1, hH0Cases⟩ :=
    sfaWit_base_inv_full
  let cfg := sfuWitCfgModeV budC oc
  let R0 := rcAdd1 (rcUnit pSort0) pSort1
  let S0 := LkLiveObjAtH H0
  let fid0 := (lkNgenNextPure ⟨.anonymous, 0⟩).1
  have hfpS0 : LiveFootprint H0 S0 := ⟨fun _ h => h, fun p q _ hed => by
    rcases hed with ⟨_, _, _, hc, hq⟩ | ⟨_, ha, hq⟩
    · rcases hc.2.2 with ⟨o, ho, _, _, hpay⟩ | ⟨_, h, _⟩
      · exact hm0.to_noDangling p o ho q (by rw [hpay]; exact hq)
      · simp [LkPersistMap.empty] at h
    · rcases ha.2.2 with ⟨o, _, ho, _, hpay⟩ | ⟨_, _, _, h, _⟩
      · exact hm0.to_noDangling p o ho q (by rw [hpay]; exact hq)
      · simp [LkPersistMap.empty] at h⟩
  have hS0head : ∀ h, (∃ R, (cell64 (sfuWitTc + 8#64) h ⋆ R) m0) → S0 h := by
    intro h ⟨Rh, hmH⟩
    obtain ⟨dyn0, cs0, R_pin0, ngPfx0, ngIdx0, hSt0⟩ := SfAlgLctxInvAt.unpack hm0
    have hmem0 := hSt0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hhd1 : dyn0.head = 1#64 := hSt0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hhd1] at hmem0
    obtain ⟨R1, h1⟩ : ∃ R1, (cell64 (sfuWitTc + 8#64) 1#64 ⋆ R1) m0 :=
      ⟨_, by unfold lkTypeCheckerMem lkLocalCtxMem at hmem0
             dsimp only [cfg, sfuWitCfgModeV] at hmem0; fperm hmem0⟩
    have hEq : h = 1#64 := Option.some.inj ((loadVal_cell64 hmH).symm.trans (loadVal_cell64 h1))
    subst hEq; exact Or.inr (Or.inl (by decide))
  have hTy0 : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
      (.sort .zero) (.sort (.succ .zero)) :=
    IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide)
  have hTy1 : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
      (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) :=
    IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide)
  -- Target 3 (negative: `[pSort0]` rejected with `0#32`)
  obtain ⟨m0Neg, hm0Neg, _⟩ := sfaInv_swap_cell64_frame (v1 := pSort0) hm0
  have hValNeg : Func.wp Γ lk_lctx_validate_fvars.body (sfuWitTc + 8#64, 1#64, sfaWitFvars, ())
      m0Neg (fun (r, ()) m' => r = 0#32 ∧ m' = m0Neg) (fun _ _ _ _ => False) := by
    obtain ⟨_, _, _, _, _, hStN⟩ := SfAlgLctxInvAt.unpack hm0Neg
    have hmemN := hStN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [sep_comm] at hmemN
    have haN : array64 sfaWitFvars [pSort0] = cell64 sfaWitFvars pSort0 := by
      rw [array64_cons, array64_nil, sep_emp]
    obtain ⟨Rf, harrN⟩ : ∃ Rf, (array64 sfaWitFvars [pSort0] ⋆ Rf) m0Neg :=
      ⟨_, by rw [haN]; exact hmemN⟩
    refine sfa_validateFvars_wp hFindFv hm0Neg (fvPtrs := [pSort0]) (fvEs := [.sort .zero])
      (fun _ _ => ⟨rfl, by simp, harrN, .cons hS0 .nil⟩) fun r hr _ _ hsem => ?_
    have hne1 : r ≠ 1#32 := fun h1 => by
      obtain ⟨_, _, hEq, _⟩ := (hsem (by decide) (by decide)).mp h1 (.sort .zero) (by simp)
      cases hEq
    exact ⟨hr.resolve_right hne1, rfl⟩
  have hst24 : cfg.base.st + 24#64 ≠ 0#64 := show sfuWitSt + 24#64 ≠ 0#64 by decide
  refine ⟨hSnd, hMem20, budC, oc, pSort0, pSort1, H0, m0, m0Neg, hm0, hStuck0, hValNeg,
    ?_, ?_, ?_, ?_⟩
  · -- Target 1 (`lk_lctx_mk_cdecl_fresh.body`) with bundled `LkLctxScopeExtH` + `LctxPushOwnedC`
    refine lk_lctx_mk_cdecl_fresh_ext_wp Γ hNext hInc hDec hMkFVar hLctxC _ m0 _ _
      (sfa_mkCdeclFresh_scopeExt_ok hMeta hst24 hm0 hStuck0 hfpS0 hS0head (nm := .anonymous)
        rfl hS0 (bi := .default) rfl rfl (fun _ _ => trExprCohSub_of_noProj trivial) (.sort rfl)
        (by decide) hTy0 fun fv H1 m1 _ hOom hOk =>
          ⟨H1, fun h0 => let ⟨ng', _, hi⟩ := hOom h0; ⟨ng', hi⟩,
           fun hne => let ⟨head, head1, _, _, _, _, hBor, hSc, hFr, hPush, hInv', _⟩ := hOk hne
             ⟨head, head1, hBor, hSc, hFr, hPush, hInv'⟩⟩)
  · -- Target 1 chained into Targets 3 (`1#32`), 4 (`Prop → Prop`), 5 (`sfa_lctxMkLambda_defEq_ok`)
    refine lk_lctx_mk_cdecl_fresh_ext_wp Γ hNext hInc hDec hMkFVar hLctxC _ m0 _ _
      (sfaWit_mkCdeclFresh_chain hMeta hm0 hS0 hS1 hH0Cases fun fv H1 m1 hOom hOk =>
        ⟨H1, hOom, fun hfv0 => by
          obtain ⟨head1, hInv1, hhd1, hpref1, hFv1, hS0_1, hDomAll1, hNoProj1⟩ := hOk hfv0
          obtain ⟨m1', hm1', hPres1⟩ := sfaInv_swap_cell64_frame (v1 := fv) hInv1
          have hhdCell1' : ∃ R, (cell64 (sfuWitTc + 8#64) head1 ⋆ R) m1' := hPres1 head1 hhd1
          have hhead1Fn : ∀ dyn cs R_pin ngPfx ngIdx,
              SfAlgLctxStateAt cfg sfMissCodeSpecEnv
                (fun id => if id = fid0 then some (.cdecl (.sort .zero)) else none)
                ⟨.anonymous, 1⟩ dyn cs R_pin ngPfx ngIdx H1 (rcAdd1 R0 fv) AllocMap.empty
                (cell64 sfaWitFvars fv)
                (VLCtx.empty.pushLam (some fid0) (.sort .zero)) [] 100 m1' →
              LkChainPrefixH H1 dyn.head [(fid0, .cdecl .anonymous (.sort .zero) .default)] := by
            intro dyn cs R_pin ngPfx ngIdx hSt
            obtain ⟨R1, h1⟩ := hhdCell1'
            have hmem' := hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            obtain ⟨R2, h2⟩ : ∃ R2, (cell64 (sfuWitTc + 8#64) dyn.head ⋆ R2) m1' :=
              ⟨_, by unfold lkTypeCheckerMem lkLocalCtxMem at hmem'
                     dsimp only [cfg, sfuWitCfgModeV] at hmem'; fperm hmem'⟩
            have hEq : dyn.head = head1 :=
              Option.some.inj ((loadVal_cell64 h2).symm.trans (loadVal_cell64 h1))
            rw [hEq]; exact hpref1
          have harr1 : ∀ m', cell64 sfaWitFvars fv m' → ∃ Rf, (array64 sfaWitFvars [fv] ⋆ Rf) m' :=
            fun m' h => ⟨emp, by rw [array64_cons, array64_nil, sep_emp, sep_emp]; exact h⟩
          have hfvReach1 : ∀ p ∈ [fv], sfRcReach cfg H1 (rcAdd1 R0 fv) p := fun p hp => by
            rw [List.mem_singleton] at hp; subst hp
            exact TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
          have hvalFids1 : ∀ fid ∈ [fid0], ∃ e',
              vLCtxLookupFVar ((VLCtx.empty.pushLam (some fid0) (.sort .zero)).entries) fid =
                some e' := fun fid hf => by
            rw [List.mem_singleton] at hf; subst hf; exact ⟨.bvar 0, by simp [VLCtx.pushLam,
              vLCtxLookupFVar]⟩
          -- Target 3 positive (`[fv]` → `1#32`)
          have hValPos : Func.wp Γ lk_lctx_validate_fvars.body
              (sfuWitTc + 8#64, 1#64, sfaWitFvars, ()) m1'
              (fun (r, ()) m' => r = 1#32 ∧ m' = m1') (fun _ _ _ _ => False) := by
            obtain ⟨_, _, _, _, _, hStP⟩ := SfAlgLctxInvAt.unpack hm1'
            have hmemP := hStP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            rw [sep_comm] at hmemP
            have haP : array64 sfaWitFvars [fv] = cell64 sfaWitFvars fv := by
              rw [array64_cons, array64_nil, sep_emp]
            obtain ⟨Rf, harrP⟩ : ∃ Rf, (array64 sfaWitFvars [fv] ⋆ Rf) m1' :=
              ⟨_, by rw [haP]; exact hmemP⟩
            refine sfa_validateFvars_wp hFindFv hm1' (fvPtrs := [fv]) (fvEs := [.fvar fid0])
              (fun _ _ => ⟨rfl, by simp, harrP, .cons hFv1 .nil⟩) fun r _ _ _ hsem => ?_
            exact ⟨(hsem (by decide) (by decide)).mpr fun e he => by
              rw [List.mem_singleton] at he; subst he
              exact ⟨fid0, .bvar 0, rfl, by simp [VLCtx.pushLam, vLCtxLookupFVar, fid0]⟩, rfl⟩
          refine ⟨m1', hValPos, ?_, ?_⟩
          · -- Target 4 (`lk_lctx_mk_pi.body`, `remDead = 0` → `Prop → Prop`)
            refine sfa_mkPi_wp Γ (lkAlgExprBindCallees_fast cfg sfMissCodeSpecEnv) hBindHas
              (fids := [fid0]) (ds := [.cdecl .anonymous (.sort .zero) .default]) hm1'
              hhead1Fn harr1 (fun _ => by decide) rfl rfl rfl (by simp) (.cons hFv1 .nil)
              hfvReach1 hvalFids1 (fun i hi => by
                have hi0 : i = 0 := by simp at hi; omega
                subst hi0; simp [List.find?])
              hS0_1 (lkExprBindFastOk_sort .zero) (fun i hi => by
                have hi0 : i = 0 := by simp at hi; omega
                subst hi0; exact lkExprBindFastOk_sort .zero)
              fun res H2 m2 _ hm2 hres => ⟨H2, hm2, fun hne => by
                have hl := hres hne
                simp only [List.map_cons, List.map_nil, lkLctxMkBindingFold,
                  LkExpr.abstractPure, ↓reduceIte, Bool.false_eq_true] at hl
                exact ⟨.forallE .anonymous (.sort .zero) (.sort .zero) .default, hl, rfl,
                  trExprCohSub_of_noProj ⟨trivial, trivial⟩, .forallE (.sort rfl) (.sort rfl)⟩⟩
          · -- Target 5 (`lk_lctx_mk_lambda.body` directly via `sfa_lctxMkLambda_defEq_ok`!)
            have hPush1 : VLCtxPushFVars .empty [fid0] [.sort .zero]
                (VLCtx.empty.pushLam (some fid0) (.sort .zero)) :=
              .snoc .nil (fun _ h => by cases h)
            refine lk_lctx_mk_lambda_ext_wp Γ
              (lkAlgExprBindCallees_fast cfg sfMissCodeSpecEnv).absMono
              (lkAlgExprBindCallees_fast cfg sfMissCodeSpecEnv).hasMono
              (lkAlgExprBindCallees_fast cfg sfMissCodeSpecEnv).lowMono
              hBindHas _ m1' _ _
              (sfa_lctxMkLambda_defEq_ok (lkAlgExprBindCallees_fast cfg sfMissCodeSpecEnv)
                hm1' harr1 (fun _ => by decide) rfl (by simp) rfl
                (fun i hi => by
                  have hi0 : i = 0 := by simp at hi; omega
                  subst hi0; exact hFv1)
                hfvReach1 hPush1 hS0_1 rfl (lkExprBindFastOk_sort .zero) hDomAll1 (.sort rfl)
                fun lam H2 m2 _ hm2 hres =>
                  ⟨H2, hm2, fun hne =>
                    let ⟨_, _, _, _, hden⟩ := hres hne
                    hden hNoProj1⟩)⟩)
  · -- Target 2 (`lk_lctx_mk_ldecl_fresh.body`) with bundled `LkLctxScopeExtH` + `LctxPushOwnedC`
    refine lk_lctx_mk_ldecl_fresh_ext_wp Γ hNext hInc hDec hMkFVar hLctxL _ m0 _ _
      (sfa_mkLdeclFresh_scopeExt_ok hMeta hst24 hm0 hStuck0 hfpS0 hS0head (nm := .anonymous)
        rfl hS1 hS0 rfl rfl (fun _ _ => trExprCohSub_of_noProj trivial)
        (fun _ _ => trExprCohSub_of_noProj trivial) (.sort rfl) (.sort rfl) (by decide) hTy1 hTy0
        fun fv H1 m1 _ hOom hOk => ⟨H1, fun h0 => let ⟨ng', _, hi⟩ := hOom h0; ⟨ng', hi⟩,
          fun hne => let ⟨head, head1, _, _, _, _, hBor, hSc, hFr, hPush, hInv', _⟩ := hOk hne
            ⟨head, head1, hBor, hSc, hFr, hPush, hInv'⟩⟩)
  · -- Target 2 chained into Target 4 dead-let (`remDead = 1` → `Prop`)
    refine lk_lctx_mk_ldecl_fresh_ext_wp Γ hNext hInc hDec hMkFVar hLctxL _ m0 _ _
      (sfaWit_mkLdeclFresh_chain hMeta hm0 hS0 hS1 fun fv H1 m1 hOom hOk =>
        ⟨H1, hOom, fun hfv0 => by
          obtain ⟨head1, hInv1, hhd1, hpref1, hFv1, hS0_1⟩ := hOk hfv0
          obtain ⟨m1', hm1', hPres1⟩ := sfaInv_swap_cell64_frame (v1 := fv) hInv1
          have hhdCell1' : ∃ R, (cell64 (sfuWitTc + 8#64) head1 ⋆ R) m1' := hPres1 head1 hhd1
          have hhead1Fn : ∀ dyn cs R_pin ngPfx ngIdx,
              SfAlgLctxStateAt cfg sfMissCodeSpecEnv
                (fun id => if id = fid0 then some (.ldecl (.sort (.succ .zero)) (.sort .zero))
                  else none)
                ⟨.anonymous, 1⟩ dyn cs R_pin ngPfx ngIdx H1 (rcAdd1 R0 fv) AllocMap.empty
                (cell64 sfaWitFvars fv)
                (VLCtx.empty.pushLet (some fid0) (.sort (.succ .zero)) (.sort .zero)) [] 100 m1' →
              LkChainPrefixH H1 dyn.head
                [(fid0, .ldecl .anonymous (.sort (.succ .zero)) (.sort .zero))] := by
            intro dyn cs R_pin ngPfx ngIdx hSt
            obtain ⟨R1, h1⟩ := hhdCell1'
            have hmem' := hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            obtain ⟨R2, h2⟩ : ∃ R2, (cell64 (sfuWitTc + 8#64) dyn.head ⋆ R2) m1' :=
              ⟨_, by unfold lkTypeCheckerMem lkLocalCtxMem at hmem'
                     dsimp only [cfg, sfuWitCfgModeV] at hmem'; fperm hmem'⟩
            have hEq : dyn.head = head1 :=
              Option.some.inj ((loadVal_cell64 h2).symm.trans (loadVal_cell64 h1))
            rw [hEq]; exact hpref1
          have harr1 : ∀ m', cell64 sfaWitFvars fv m' → ∃ Rf, (array64 sfaWitFvars [fv] ⋆ Rf) m' :=
            fun m' h => ⟨emp, by rw [array64_cons, array64_nil, sep_emp, sep_emp]; exact h⟩
          have hfvReach1 : ∀ p ∈ [fv], sfRcReach cfg H1 (rcAdd1 R0 fv) p := fun p hp => by
            rw [List.mem_singleton] at hp; subst hp
            exact TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
          have hvalFids1 : ∀ fid ∈ [fid0], ∃ e',
              vLCtxLookupFVar
                ((VLCtx.empty.pushLet (some fid0) (.sort (.succ .zero)) (.sort .zero)).entries)
                fid = some e' := fun fid hf => by
            rw [List.mem_singleton] at hf; subst hf
            exact ⟨.sort .zero, by simp [VLCtx.pushLet, vLCtxLookupFVar, fid0]⟩
          refine ⟨m1', ?_⟩
          refine sfa_mkPi_wp Γ (lkAlgExprBindCallees_fast cfg sfMissCodeSpecEnv) hBindHas
            (fids := [fid0])
            (ds := [.ldecl .anonymous (.sort (.succ .zero)) (.sort .zero)])
            hm1' hhead1Fn harr1 (fun _ => by decide) rfl rfl rfl (by simp) (.cons hFv1 .nil)
            hfvReach1 hvalFids1 (fun i hi => by
              have hi0 : i = 0 := by simp at hi; omega
              subst hi0; simp [List.find?])
            hS0_1 (lkExprBindFastOk_sort .zero) (fun i hi => by
              have hi0 : i = 0 := by simp at hi; omega
              subst hi0; exact ⟨lkExprBindFastOk_sort (.succ .zero), lkExprBindFastOk_sort .zero⟩)
            fun res H2 m2 _ hm2 hres => ⟨H2, hm2, fun hne => by
              have hl := hres hne
              have hremT : decide ((1#32 : BitVec 32) ≠ 0#32) = true := by decide
              rw [hremT] at hl
              simpa [lkLctxMkBindingFold, LkExpr.abstractPure, LkExpr.hasLooseBVar,
                LkExpr.lowerLooseBVarsPure] using hl⟩⟩)

end

#assert_std3 sfaWitFvars
#assert_std3 sfaWitStBytes
#assert_std3 sfaWitLvl1Obj
#assert_std3 sfaWitSort0Obj
#assert_std3 sfaWitSort1Obj
#assert_std3 sfaWit_base_inv
#assert_std3 sfaWit_all5_compiled_targets

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpWitness
