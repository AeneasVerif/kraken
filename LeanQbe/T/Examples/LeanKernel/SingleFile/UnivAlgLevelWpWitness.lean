/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Concrete `0`-Hypothesis Finite-`Mem 64` Non-Vacuity Witness
(`SingleFile/UnivAlgLevelWpWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`, `0` hypotheses!) concrete finite
`Mem 64` non-vacuity witness built via the verified `c0MultiHeapMod` allocator:

1. Allocates `5` real `32`-byte heap objects via `c0_mheap_init` / `c0_mheap_add_region` /
   `c0_mheap_malloc` with exact `LkRcInv` (`rc = [3, 1, 2, 1, 1]`):
   - `p0`: `.succ .zero` (`rc = 3`, borrowed sub-object — NOT directly in caller root multiset!),
   - `p1`: `.max .zero (.succ .zero)` (`rc = 1`, NOT syntactically equal to `.succ .zero`!),
   - `p2`: `[.succ .zero]` (`rc = 2`, shared list tail),
   - `p3`: `[.max .zero (.succ .zero), .succ .zero]` (`rc = 1`, caller root),
   - `p4`: `[.succ .zero, .succ .zero]` (`rc = 1`, caller root).
2. Proves the exact same concrete memory `m0` simultaneously inhabits **BOTH** `SfUnifiedTcInvAt`
   AND `SfAssemblyInvHExt` (and `SfAssemblyInvH`)!
3. Concretely executes REAL COMPILED `Γ := sfAlgLevelCompiledEnv sfMissCodeSpecEnv` (ZERO mocks,
   ZERO `Env.override` shadowing, ZERO `LkBaseWorld`!):
   - `lk_level_is_equivalent(rt, 0, p1, p0)` on genuine non-trivial `max(0, succ 0) ≡ succ 0`
     (`r ≠ 2#32 → r = 1#32` AND `VLevel.Equiv` AND `H ⊆_heap H'` AND exact `R0`!),
   - `lk_level_is_equivalent(rt, 0, p0, 1#64)` on genuine inequivalent `succ 0 ≢ 0`
     (`r ≠ 2#32 → r = 0#32`!),
   - `lk_tc_level_list_equiv(tc, p3, p4)` on genuine 2-element list pair
     `[max(0, succ 0), succ 0] ≡ [succ 0, succ 0]` (`r = 1#32 → VLevel.ListEquiv`!),
   - ALL `12/12` `lkSfFullMod.fns` membership + closed `sfAlgLevelCompiledEnv_sound` +
     `15/15` `TcDeltaLowerOpsCastH` on `SfAssemblyInvHExt`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel (lkLevelSize)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase (lkLevelIsGeqBool)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
  (lkExprLevelsReduced lkExprLevelsDepthLt)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
  (lkExprMapHdrMem lkExprMapBufFoot lkExprPsetHdrMem lkExprPsetBufFoot)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase (lkLevelEquivBool_sound)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LiveFootprint LkHeapNoDanglingH LkHeapMpzWf LkLiveObjAtH
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgLevelWpWitness leaked arch imports: {arch.toList}"

/-! ## 1. Private Byte-Block & `c0MultiHeapMod` `5`-Block Allocation Helpers -/

private theorem at_append_sep_lw {P Q : Mem 64 → Prop} {bs1 bs2 : List UInt8}
    {p q : BitVec 64} {n1 n2 : Nat}
    (h1len : bs1.length = n1) (h2len : bs2.length = n2)
    (hle : n1 + n2 ≤ 2 ^ 64) (hq : p + BitVec.ofNat 64 n1 = q)
    (h1 : P (bs1.At p)) (h2 : Q (bs2.At q)) :
    (P ⋆ Q) ((bs1 ++ bs2).At p) := by
  have hlen : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  rw [← hq, ← h1len] at h2; rw [List.At_append bs1 bs2 p hlen]
  exact sep_iff.mpr ⟨bs1.At p, bs2.At (p + BitVec.ofNat 64 bs1.length), rfl,
    List.disjoint_At_append bs1 bs2 p hlen, h1, h2⟩

private theorem i32_pair_lw (p : BitVec 64) (a b : BitVec 32) :
    (cell (t := i32) p a ⋆ cell (t := i32) (p + 4#64) b) ((bytesOf (t := i32) [a, b]).At p) := by
  have h := array_bytes (t := i32) p [a, b] (by simp [Ty.bytes, Ty.size])
  rw [array_cons, array_cons, array_nil, sep_emp] at h; exact h

private theorem array64_2_lw (p a b : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b) ((bytes64 [a, b]).At p) := by
  have h := array64_bytes p [a, b] (by simp)
  rw [array64_cons, array64_cons, array64_nil, sep_emp] at h; exact h

private theorem array64_3_lw (p a b c : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) ((bytes64 [a, b, c]).At p) := by
  have h := array64_bytes p [a, b, c] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ cell64 (p + 8#64 + 8#64) c)) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_4_lw (p a b c d : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆ cell64 (p + 24#64) d)
      ((bytes64 [a, b, c, d]).At p) := by
  have h := array64_bytes p [a, b, c, d] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆
    (cell64 (p + 8#64 + 8#64) c ⋆ cell64 (p + 8#64 + 8#64 + 8#64) d))) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_5_lw (p a b c d e : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆
     cell64 (p + 24#64) d ⋆ cell64 (p + 32#64) e) ((bytes64 [a, b, c, d, e]).At p) := by
  have h := array64_bytes p [a, b, c, d, e] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
    sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ (cell64 (p + 8#64 + 8#64) c ⋆
    (cell64 (p + 8#64 + 8#64 + 8#64) d ⋆ cell64 (p + 8#64 + 8#64 + 8#64 + 8#64) e)))) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_6_lw (p a b c d e f : BitVec 64) :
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

private theorem region_replace_lw {a : BitVec 64} {n : Nat} {P F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ F) m) (mNew : Mem 64) (hNew : P mNew) (hReg : region a n mNew) :
    ∃ m', (P ⋆ F) m' := by
  obtain ⟨m1, m2, _, hd, ⟨bs1, hlen1, rfl⟩, h2⟩ := sep_iff.mp hm
  rcases hReg with ⟨bs2, hlen2, rfl⟩
  have hdisj : (bs2.At a) ∩ m2 = ∅ := by
    apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k hk
    have hki := Std.ExtHashMap.mem_inter_iff.mp hk
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs2 a k).mp hki.1
    exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd _)
      (Std.ExtHashMap.mem_inter_iff.mpr ⟨(mem_At_iff bs1 a _).mpr ⟨i, by omega, rfl⟩, hki.2⟩)
  exact ⟨bs2.At a ∪ m2, sep_iff.mpr ⟨bs2.At a, m2, rfl, hdisj, hNew, h2⟩⟩

private theorem region_to_mheapSlot_lw (mh : BitVec 64) {m : Mem 64}
    (hm : region mh 1552 m) : mheapSlot mh m := by
  rw [show (1552 : Nat) = 8 + (8 + (512 + (512 + 512))) from rfl] at hm
  rw [region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide)] at hm
  have ha1 : mh + 8#64 + 8#64 = mh + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : mh + 16#64 + 512#64 = mh + 528#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : mh + 528#64 + 512#64 = mh + 1040#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2, ha3] at hm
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

private theorem mheap_run_step_lw {fn : Fn} (hfn : fn ∈ c0MultiHeapMod.fns)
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

private theorem mem_c0Mheap_lw {f : Fn} (hf : f ∈ c0_mheap_fns) : f ∈ c0MultiHeapMod.fns := by
  rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ hf

private theorem wit_add_and_alloc32_lw (regs : List RegionEntry) {live : AllocMap}
    {F : Mem 64 → Prop} {base : BitVec 64} {m : Mem 64}
    (hlen : regs.length < mheapMaxRegions)
    (hbaseFit : base.toNat + 33500 < 2 ^ 64) (hpad0 : initPad base = 0)
    (hdisjR : ∀ r ∈ regs,
      base.toNat + 33500 ≤ r.base.toNat ∨ r.base.toNat + r.cap ≤ base.toNat)
    (hm : (MultiHeapInv sfuWitRt regs live ⋆ region base 33500 ⋆ F) m) :
    ∃ (p : BitVec 64) (regs' : List RegionEntry) (m' : Mem 64),
      p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧ live p = none ∧
      (∀ r ∈ regs', (r.base = base ∧ r.cap = 33500) ∨
        ∃ r0 ∈ regs, r.base = r0.base ∧ r.cap = r0.cap) ∧
      regs'.length = regs.length + 1 ∧
      (MultiHeapInv sfuWitRt regs' (live.insert p 32) ⋆ region p 32 ⋆ F) m' := by
  have hSat := c0MultiHeapEnv_sat.right
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  let rNew : RegionEntry :=
    { h := base + BitVec.ofNat 64 (initPad base), base := base, cap := 33500
      live := AllocMap.empty }
  obtain ⟨⟨_, ⟨⟩⟩, m1, hm1⟩ := mheap_run_step_lw (fn := c0_mheap_add_region)
    (mem_c0Mheap_lw (by simp [c0_mheap_fns]))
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
  have hac32 : allocCap (32#64 : BitVec 64).toNat = 32 := by decide
  obtain ⟨⟨p, ⟨⟩⟩, m2, hp0, hpAl, hpNone, regs', hgeom, hm2⟩ :=
    mheap_run_step_lw (fn := c0_mheap_malloc) (mem_c0Mheap_lw (by simp [c0_mheap_fns]))
      (has_c0_mheap_malloc hSat (sfuWitRt, 32#64, ()) m1
        (fun (p, ()) m2 => p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ live p = none ∧
          ∃ regs', SameRegionsGeom (regs ++ [rNew]) regs' ∧
            (MultiHeapInv sfuWitRt regs' (live.insert p 32) ⋆ region p 32 ⋆ F) m2) _
        ⟨regs ++ [rNew], live, F, hm1, fun p m2 hres => by
          rcases hres with ⟨_, hoom, _⟩ |
              ⟨regs', cap', hgeom, hp0, hpal, _, hcapAc, _, _, _, hnone, hm2⟩
          · exfalso
            have hrM : rNew ∈ regs ++ [rNew] := List.mem_append_right _ List.mem_cons_self
            exact not_mayOom_small_empty (by decide) (hoom rNew hrM)
          · rw [hac32] at hcapAc; subst hcapAc; exact ⟨hp0, hpal, hnone, regs', hgeom, hm2⟩⟩)
  have hpNs : isTaggedScalar p = false := by
    unfold isTaggedScalar; simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
    change p.toNat % 2 = 0; omega
  have hlen' : regs'.length = regs.length + 1 := by
    have := hgeom.1; simp at this; omega
  have hmemR : ∀ r ∈ regs', (r.base = base ∧ r.cap = 33500) ∨
      ∃ r0 ∈ regs, r.base = r0.base ∧ r.cap = r0.cap := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi0 : i < (regs ++ [rNew]).length := by rw [← hgeom.1]; exact hi
    have hgi := hgeom.2 i hi0 hi
    rcases List.mem_append.mp (List.getElem_mem hi0) with hL | hR
    · exact Or.inr ⟨_, hL, hgi.2.1, hgi.2.2⟩
    · rw [List.mem_singleton] at hR
      exact Or.inl ⟨hgi.2.1.trans (by rw [hR]), hgi.2.2.trans (by rw [hR])⟩
  exact ⟨p, regs', m2, hp0, hpAl, hpNs, hpNone, hmemR, hlen', hm2⟩

private def witSepReg32_lw : List (BitVec 64) → Mem 64 → Prop
  | [] => emp
  | p :: ps => region p 32 ⋆ witSepReg32_lw ps

private def witInsLive32_lw : List (BitVec 64) → AllocMap → AllocMap
  | [], live => live
  | p :: ps, live => witInsLive32_lw ps (live.insert p 32)

private def witInsHeap_lw : List (BitVec 64 × LkHeapObj) → LkHeapMap
  | [] => LkHeapMap.empty
  | (p, o) :: xs => (witInsHeap_lw xs).insert p o

private def witSepObjs_lw : List (BitVec 64 × LkHeapObj) → Mem 64 → Prop
  | [] => emp
  | (p, o) :: xs => o.atPtr p ⋆ witSepObjs_lw xs

private theorem wit_alloc_n32_lw (n : Nat) : ∀ (base : BitVec 64) (regs : List RegionEntry)
    (live : AllocMap) (F : Mem 64 → Prop) (m : Mem 64),
    regs.length + n ≤ mheapMaxRegions →
    base ≠ 0#64 → base.toNat % 16 = 0 → base.toNat + n * 0x10000 < 2 ^ 64 →
    (∀ r ∈ regs, r.base.toNat + r.cap ≤ base.toNat) →
    (MultiHeapInv sfuWitRt regs live ⋆ region base (n * 0x10000) ⋆ F) m →
    ∃ (ps : List (BitVec 64)) (regs' : List RegionEntry) (m' : Mem 64),
      ps.length = n ∧ ps.Nodup ∧ (∀ p ∈ ps, live p = none) ∧
      (∀ p ∈ ps, p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false) ∧
      (MultiHeapInv sfuWitRt regs' (witInsLive32_lw ps live) ⋆ witSepReg32_lw ps ⋆ F) m' := by
  induction n with
  | zero =>
    intro _ regs live F m _ _ _ _ _ hm
    refine ⟨[], regs, m, rfl, List.nodup_nil, (fun _ h => by cases h),
      (fun _ h => by cases h), ?_⟩
    simp only [witInsLive32_lw, witSepReg32_lw, Nat.zero_mul, region_zero] at hm ⊢; exact hm
  | succ k ih =>
    intro base regs live F m hlen hb0 hbal hbfit hdisj hm
    have hsplit1 : (k + 1) * 0x10000 = 33500 + (32036 + k * 0x10000) := by omega
    rw [hsplit1, region_split (by omega), region_split (by omega)] at hm
    have hnextEq : base + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = base + 0x10000#64 := by
      rw [BitVec.add_assoc]; congr 1
    rw [hnextEq] at hm
    have hpad0 : initPad base = 0 := by unfold initPad; rw [ite_eq_right hb0, hbal]
    obtain ⟨p, regs1, m1, hp0, hpal, hpns, hpnone, hrm1, hrl1, hm1⟩ :=
      wit_add_and_alloc32_lw regs (base := base)
        (F := region (base + BitVec.ofNat 64 33500) 32036 ⋆
          region (base + 0x10000#64) (k * 0x10000) ⋆ F)
        (by omega) (by omega) hpad0 (fun r hr => Or.inr (hdisj r hr)) (by fperm hm)
    have hbNextTo : (base + 0x10000#64).toNat = base.toNat + 0x10000 := by
      rw [BitVec.toNat_add, show (0x10000#64 : BitVec 64).toNat = 0x10000 by decide,
        Nat.mod_eq_of_lt (by omega)]
    have hbNext0 : base + 0x10000#64 ≠ 0#64 := fun h => by
      have htn := congrArg BitVec.toNat h
      rw [hbNextTo] at htn; change base.toNat + 0x10000 = 0 at htn; omega
    obtain ⟨ps, regs2, m2, hpsLen, hpsNd, hpsNone, hpsWf, hm2⟩ :=
      ih (base + 0x10000#64) regs1 (live.insert p 32)
        (region p 32 ⋆ region (base + BitVec.ofNat 64 33500) 32036 ⋆ F) m1
        (by omega) hbNext0 (by rw [hbNextTo]; omega) (by rw [hbNextTo]; omega)
        (fun r hr => by
          rcases hrm1 r hr with ⟨hb, hc⟩ | ⟨r0, hr0, hb, hc⟩
          · rw [hb, hc, hbNextTo]; omega
          · rw [hb, hc, hbNextTo]; have := hdisj r0 hr0; omega)
        (by fperm hm1)
    have hpNotMem : p ∉ ps := fun hmem => by
      have h := hpsNone p hmem; rw [AllocMap.insert_self] at h; cases h
    have hpsNone0 : ∀ q ∈ ps, live q = none := fun q hq => by
      have hne : q ≠ p := fun h => hpNotMem (h ▸ hq)
      have h := hpsNone q hq; rwa [AllocMap.insert_ne live hne] at h
    obtain ⟨mKeep, _, _, _, hKeep, _⟩ := sep_iff.mp (by
      dsimp only [witInsLive32_lw, witSepReg32_lw]; fperm hm2 :
      ((MultiHeapInv sfuWitRt regs2 (witInsLive32_lw (p :: ps) live) ⋆
        witSepReg32_lw (p :: ps) ⋆ F) ⋆ region (base + BitVec.ofNat 64 33500) 32036) m2)
    exact ⟨p :: ps, regs2, mKeep, by simp [hpsLen], List.nodup_cons.mpr ⟨hpNotMem, hpsNd⟩,
      fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ hpnone) (hpsNone0 q),
      fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ ⟨hp0, hpal, hpns⟩) (hpsWf q), hKeep⟩

private theorem wit_extract_5_blocks_lw :
    ∃ (ps : List (BitVec 64)) (regs : List RegionEntry) (m : Mem 64),
      ps.length = 5 ∧ ps.Nodup ∧
      (∀ p ∈ ps, p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false) ∧
      (MultiHeapInv sfuWitRt regs (witInsLive32_lw ps AllocMap.empty) ⋆
       witSepReg32_lw ps ⋆ region (sfuWitRt + 1552#64) 496) m := by
  let slab0 : Mem 64 := (List.replicate 0x70000 0).At 0#64
  have h0 : region 0#64 0x70000 slab0 := ⟨List.replicate 0x70000 0, List.length_replicate, rfl⟩
  rw [show (0x70000 : Nat) = 0x10000 + (1552 + (496 + (63488 + 5 * 0x10000))) from rfl] at h0
  rw [region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide)] at h0
  have a1 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x10000 = sfuWitRt := by decide
  have a2 : sfuWitRt + BitVec.ofNat 64 1552 + BitVec.ofNat 64 496 + BitVec.ofNat 64 63488 =
      0x20000#64 := by decide
  rw [a1, a2] at h0
  let Rsl : Mem 64 → Prop :=
    region 0#64 0x10000 ⋆ region (sfuWitRt + 1552#64 + 496#64) 63488
  have hmInit0 : (mheapSlot sfuWitRt ⋆ (region (sfuWitRt + 1552#64) 496 ⋆
      region 0x20000#64 (5 * 0x10000) ⋆ Rsl)) slab0 := by
    dsimp only [Rsl]; sep_frame h0; exact fun _ => region_to_mheapSlot_lw sfuWitRt
  have hSat := c0MultiHeapEnv_sat.right
  obtain ⟨_, m1, hm1⟩ := mheap_run_step_lw (fn := c0_mheap_init)
    (mem_c0Mheap_lw (by simp [c0_mheap_fns]))
    (has_c0_mheap_init hSat (sfuWitRt, ()) slab0
      (fun () m1 => (MultiHeapInv sfuWitRt [] AllocMap.empty ⋆
        (region (sfuWitRt + 1552#64) 496 ⋆ region 0x20000#64 (5 * 0x10000) ⋆ Rsl)) m1) _
      ⟨_, hmInit0, fun _ h => h⟩)
  obtain ⟨ps, regs, m2, hlen, hnd, _, hwf, hm2⟩ :=
    wit_alloc_n32_lw 5 0x20000#64 [] AllocMap.empty
      (region (sfuWitRt + 1552#64) 496 ⋆ Rsl) m1
      (by decide) (by decide) (by decide) (by decide) (fun _ h => by cases h) (by fperm hm1)
  obtain ⟨mKeep, _, _, _, hKeep, _⟩ := sep_iff.mp (by fperm hm2 :
    ((MultiHeapInv sfuWitRt regs (witInsLive32_lw ps AllocMap.empty) ⋆
      witSepReg32_lw ps ⋆ region (sfuWitRt + 1552#64) 496) ⋆ Rsl) m2)
  exact ⟨ps, regs, mKeep, hlen, hnd, hwf, hKeep⟩

private theorem witCtor32_mem_lw (p : BitVec 64) (hdr : LeanObjHdr) (objs : List (BitVec 64))
    (sc : List UInt8) (hlen : 8 + objs.length * 8 + sc.length ≤ 32) :
    ∃ mObj, ({ hdr := hdr, cap := 32, pay := .ctor objs sc } : LkHeapObj).atPtr p mObj ∧
      region p 32 mObj := by
  let endOff := 8 + objs.length * 8 + sc.length
  let bs : List UInt8 := bytes64 (hdr.toWord :: objs) ++ sc ++ List.replicate (32 - endOff) 0
  have h1len : (bytes64 (hdr.toWord :: objs)).length = 8 + objs.length * 8 := by
    simp [bytes64_length]; omega
  have hbsLen : bs.length = 32 := by simp [bs, h1len, endOff]; omega
  refine ⟨bs.At p, ?_, ⟨bs, hbsLen, rfl⟩⟩
  have hArr := array64_bytes p (hdr.toWord :: objs) (by simp; omega)
  have hSc : bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc
      (sc.At (p + BitVec.ofNat 64 (8 + objs.length * 8))) := rfl
  have hSl : region (p + BitVec.ofNat 64 endOff) (32 - endOff)
      ((List.replicate (32 - endOff) 0).At (p + BitVec.ofNat 64 endOff)) :=
    ⟨List.replicate (32 - endOff) 0, List.length_replicate, rfl⟩
  have hAdd1 : p + BitVec.ofNat 64 (8 + objs.length * 8) + BitVec.ofNat 64 sc.length =
      p + BitVec.ofNat 64 endOff := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have s2 := at_append_sep_lw (n1 := sc.length) (n2 := 32 - endOff) rfl List.length_replicate
    (by omega) hAdd1 hSc hSl
  have s1 := at_append_sep_lw (n1 := 8 + objs.length * 8) (n2 := sc.length + (32 - endOff))
    h1len (by simp) (by omega) rfl hArr s2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [bs, endOff] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  rw [array64_cons] at s1; simp only [List.append_assoc]; fperm s1

private theorem wit_replace_objs_lw :
    ∀ (xs : List (BitVec 64 × LkHeapObj)) {F : Mem 64 → Prop} {m : Mem 64},
      (∀ po ∈ xs, ∃ mO, po.2.atPtr po.1 mO ∧ region po.1 32 mO) →
      (witSepReg32_lw (xs.map Prod.fst) ⋆ F) m →
      ∃ m', (witSepObjs_lw xs ⋆ F) m'
  | [], _, m, _, hm => ⟨m, hm⟩
  | (p, o) :: tl, F, m, hall, hm => by
    obtain ⟨mO, hOm, hOreg⟩ := hall (p, o) List.mem_cons_self
    obtain ⟨m1, hm1⟩ := region_replace_lw (F := witSepReg32_lw (tl.map Prod.fst) ⋆ F)
      (by simp only [List.map_cons, witSepReg32_lw] at hm; fperm hm) mO hOm hOreg
    obtain ⟨m2, hm2⟩ := wit_replace_objs_lw tl
      (fun po hpo => hall po (List.mem_cons_of_mem _ hpo)) (by fperm hm1)
    exact ⟨m2, by dsimp only [witSepObjs_lw]; fperm hm2⟩

private theorem witInsLive32_iff_lw : ∀ (ps : List (BitVec 64)) (live : AllocMap) (q : BitVec 64)
    (c : Nat), witInsLive32_lw ps live q = some c ↔
      (q ∈ ps ∧ c = 32) ∨ (q ∉ ps ∧ live q = some c)
  | [], live, q, c => by simp [witInsLive32_lw]
  | p :: ps, live, q, c => by
    rw [witInsLive32_lw, witInsLive32_iff_lw ps (live.insert p 32) q c]
    by_cases hqp : q = p
    · subst hqp; simp only [AllocMap.insert_self, Option.some.injEq, List.mem_cons, true_or,
        true_and, not_true_eq_false, false_and, or_false]
      exact ⟨fun h => h.elim (fun h1 => h1.2) (fun h2 => h2.2.symm),
        fun h => if hm : q ∈ ps then Or.inl ⟨hm, h⟩ else Or.inr ⟨hm, h.symm⟩⟩
    · simp only [AllocMap.insert_ne live hqp, List.mem_cons, hqp, false_or]

private theorem witInsHeap_iff_lw : ∀ (xs : List (BitVec 64 × LkHeapObj)),
    (xs.map Prod.fst).Nodup →
    ∀ q o, witInsHeap_lw xs q = some o ↔ (q, o) ∈ xs
  | [], _, q, o => by simp [witInsHeap_lw, LkHeapMap.empty]
  | (p, op) :: tl, hnd, q, o => by
    obtain ⟨hpNot, hndTl⟩ := List.nodup_cons.mp hnd
    simp only [witInsHeap_lw, LkHeapMap.insert, List.mem_cons, Prod.mk.injEq]
    by_cases hqp : q = p
    · subst hqp; simp only [↓reduceIte, Option.some.injEq, true_and]
      exact ⟨fun h => Or.inl h.symm, fun h => h.elim Eq.symm fun hmem =>
        absurd (List.mem_map.mpr ⟨(q, o), hmem, rfl⟩) hpNot⟩
    · simp only [hqp, ↓reduceIte, false_and, false_or]
      exact witInsHeap_iff_lw tl hndTl q o

private theorem lkHeapObjsMem_of_sepObjs_lw : ∀ (xs : List (BitVec 64 × LkHeapObj))
    (H : LkHeapMap) {F : Mem 64 → Prop} {m : Mem 64},
    (∀ po ∈ xs, H po.1 = some po.2) →
    (witSepObjs_lw xs ⋆ F) m → (lkHeapObjsMem H (xs.map Prod.fst) ⋆ F) m
  | [], _, _, m, _, hm => hm
  | (p, o) :: tl, H, F, m, hall, hm => by
    have hp := hall (p, o) List.mem_cons_self
    simp only [List.map_cons, lkHeapObjsMem, hp]
    have h1 := lkHeapObjsMem_of_sepObjs_lw tl H (F := o.atPtr p ⋆ F)
      (fun po hpo => hall po (List.mem_cons_of_mem _ hpo))
      (by dsimp only [witSepObjs_lw] at hm; fperm hm)
    fperm h1

private def witStBytesNg1 : List UInt8 :=
  bytes64 [sfuWitRt, 0#64, sfuWitEnvP] ++
  bytes64 [1#64, 0#64] ++
  bytes64 [0#64, 0#64, 0#64] ++ bytes64 [0#64, 0#64, 0#64] ++ bytes64 [0#64, 0#64, 0#64] ++
  bytes64 [0#64, 0#64, 0#64] ++ bytes64 [0#64, 0#64, 0#64] ++ bytes64 [0#64, 0#64, 0#64] ++
  bytes64 [0#64, 0#64, 0#64] ++
  bytes64 [lkTcEnvVerTag sfuWitEnvP 0#64]

private def witEntries5_lw (p0 p1 p2 p3 p4 : BitVec 64) : List (BitVec 64 × LkHeapObj) :=
  [ (p0, { hdr := { rc := 3#32, csSz := 24#16, other := 1#8, tag := 1#8 }, cap := 32
           pay := .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data) })
  , (p1, { hdr := { rc := 1#32, csSz := 32#16, other := 2#8, tag := 2#8 }, cap := 32
           pay := .ctor [1#64, p0] (scalarToBytes i64 (LkLevel.max .zero (.succ .zero)).data) })
  , (p2, { hdr := { rc := 2#32, csSz := 24#16, other := 2#8, tag := 1#8 }, cap := 32
           pay := .ctor [p0, 1#64] [] })
  , (p3, { hdr := { rc := 1#32, csSz := 24#16, other := 2#8, tag := 1#8 }, cap := 32
           pay := .ctor [p1, p2] [] })
  , (p4, { hdr := { rc := 1#32, csSz := 24#16, other := 2#8, tag := 1#8 }, cap := 32
           pay := .ctor [p0, p2] [] }) ]

private theorem witTail496_mem_lw (H : LkHeapMap) :
    let rm5 : LkRtMeta :=
      { delStack := 0#64, delLen := 0, delCap := 0
        liveObjs := 5, liveMpzLimbs := 0, oomDrops := 0 }
    ∃ mT,
      (lkRtMetaMem sfuWitRt rm5 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
       sfuWitEmptyCaches.mem sfuWitSt ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
         0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
       lkEnvLiveMemVerCov H (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
       lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64) mT ∧
      region (sfuWitRt + 1552#64) 496 mT := by
  let rm5 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0
      liveObjs := 5, liveMpzLimbs := 0, oomDrops := 0 }
  let metaBytes5 : List UInt8 := bytes64 [0#64, 0#64, 0#64, 5#64, 0#64, 0#64]
  let tailBytes : List UInt8 :=
    metaBytes5 ++ witStBytesNg1 ++ sfuWitTcBytes sfuWitHooks ++ sfuWitEnvBytes ++ sfuWitHooksBytes
  have hMeta5 : lkRtMetaMem sfuWitRt rm5 (metaBytes5.At (sfuWitRt + 1552#64)) := by
    unfold lkRtMetaMem; dsimp only [rm5, metaBytes5]
    have h := array64_6_lw (sfuWitRt + 1552#64) 0#64 0#64 0#64 5#64 0#64 0#64
    have e1 : sfuWitRt + 1552#64 + 8#64 = sfuWitRt + 1560#64 := by decide
    have e2 : sfuWitRt + 1552#64 + 16#64 = sfuWitRt + 1568#64 := by decide
    have e3 : sfuWitRt + 1552#64 + 24#64 = sfuWitRt + 1576#64 := by decide
    have e4 : sfuWitRt + 1552#64 + 32#64 = sfuWitRt + 1584#64 := by decide
    have e5 : sfuWitRt + 1552#64 + 40#64 = sfuWitRt + 1592#64 := by decide
    rw [e1, e2, e3, e4, e5] at h; fperm h
  have hSt : (cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
      sfuWitEmptyCaches.mem sfuWitSt ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64)) (witStBytesNg1.At sfuWitSt) := by
    have h0 := array64_3_lw sfuWitSt sfuWitRt 0#64 sfuWitEnvP
    have hNg : lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64
        ((bytes64 [1#64, 0#64]).At (sfuWitSt + 24#64)) := array64_2_lw (sfuWitSt + 24#64) 1#64 0#64
    have mkMap : ∀ p : BitVec 64, sfuWitEmptyMap.mem p ((bytes64 [0#64, 0#64, 0#64]).At p) :=
      fun p => by
        unfold SfMapState.mem sfuWitEmptyMap lkExprMapHdrMem lkExprMapBufFoot
        simp only [↓reduceIte, sep_emp]; exact array64_3_lw p 0#64 0#64 0#64
    have mkPset : ∀ p : BitVec 64, sfuWitEmptyPset.mem p ((bytes64 [0#64, 0#64, 0#64]).At p) :=
      fun p => by
        unfold SfPsetState.mem sfuWitEmptyPset lkExprPsetHdrMem lkExprPsetBufFoot
        simp only [↓reduceIte, sep_emp]; exact array64_3_lw p 0#64 0#64 0#64
    have hVer : cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64)
        ((bytes64 [lkTcEnvVerTag sfuWitEnvP 0#64]).At (sfuWitSt + 208#64)) := by
      have h := array64_bytes (sfuWitSt + 208#64) [lkTcEnvVerTag sfuWitEnvP 0#64] (by decide)
      rw [array64_cons, array64_nil, sep_emp] at h; exact h
    have r8 := at_append_sep_lw (n1 := 24) (n2 := 8) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkPset (sfuWitSt + 184#64)) hVer
    have r7 := at_append_sep_lw (n1 := 24) (n2 := 32) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkPset (sfuWitSt + 160#64)) r8
    have r6 := at_append_sep_lw (n1 := 24) (n2 := 56) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 136#64)) r7
    have r5 := at_append_sep_lw (n1 := 24) (n2 := 80) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 112#64)) r6
    have r4 := at_append_sep_lw (n1 := 24) (n2 := 104) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 88#64)) r5
    have r3 := at_append_sep_lw (n1 := 24) (n2 := 128) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 64#64)) r4
    have r2 := at_append_sep_lw (n1 := 24) (n2 := 152) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 40#64)) r3
    have r1 := at_append_sep_lw (n1 := 16) (n2 := 176) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) hNg r2
    have r0 := at_append_sep_lw (n1 := 24) (n2 := 192) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) h0 r1
    unfold SfTcCaches.mem sfuWitEmptyCaches; dsimp only [witStBytesNg1]
    simp only [List.append_assoc]; fperm r0
  have hTc : lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
      0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ((sfuWitTcBytes sfuWitHooks).At sfuWitTc) := by
    have h1 := array64_4_lw sfuWitTc sfuWitSt 1#64 0#64 0#64
    have h2 := i32_pair_lw (sfuWitTc + 32#64) 0#32 0#32
    have h3 := array64_4_lw (sfuWitTc + 40#64) 1#64 0#64 100#64 100#64
    have h4 := i32_pair_lw (sfuWitTc + 72#64) 0#32 0#32
    have h5 := array64_5_lw (sfuWitTc + 80#64) 0#64 0#64 0#64 sfuWitHooks 1024#64
    have s4 := at_append_sep_lw (n1 := 8) (n2 := 40)
      (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length])
      (by decide) (by decide) h4 h5
    have s3 := at_append_sep_lw (n1 := 32) (n2 := 48) (by simp [bytes64_length])
      (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h3 s4
    have s2 := at_append_sep_lw (n1 := 8) (n2 := 80)
      (by simp [bytesOf_length, Ty.bytes, Ty.size])
      (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h2 s3
    have s1 := at_append_sep_lw (n1 := 32) (n2 := 88) (by simp [bytes64_length])
      (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h1 s2
    unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem sfuWitTcBytes
    simp only [List.append_assoc] at s1 ⊢
    have e1 : sfuWitTc + 8#64 + 8#64 = sfuWitTc + 16#64 := by decide
    have e2 : sfuWitTc + 8#64 + 16#64 = sfuWitTc + 24#64 := by decide
    have e3 : sfuWitTc + 72#64 + 4#64 = sfuWitTc + 76#64 := by decide
    have e4 : sfuWitTc + 72#64 + 8#64 = sfuWitTc + 80#64 := by decide
    have e5 : sfuWitTc + 72#64 + 16#64 = sfuWitTc + 88#64 := by decide
    have e6 : sfuWitTc + 72#64 + 24#64 = sfuWitTc + 96#64 := by decide
    have e7 : sfuWitTc + 32#64 + 4#64 = sfuWitTc + 36#64 := by decide
    rw [e1, e2, e3, e4, e5, e6]; rw [e7] at s1; fperm s1
  have hEnv : lkEnvLiveMemVerCov H (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty
      (sfuWitEnvBytes.At sfuWitEnvP) := by
    have h1 := array64_4_lw sfuWitEnvP 0#64 0#64 0#64 0#64
    have h2 := i32_pair_lw (sfuWitEnvP + 32#64) 0#32 0#32
    have h3 := array64_3_lw (sfuWitEnvP + 40#64) 0#64 0#64 0#64
    have s2 := at_append_sep_lw (n1 := 8) (n2 := 24)
      (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length])
      (by decide) (by decide) h2 h3
    have s1 := at_append_sep_lw (n1 := 32) (n2 := 32) (by simp [bytes64_length])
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
      ⟨_, by fperm hMem⟩, fun cap _ hcap hc0 => ?_⟩
    have hEq : cap = 0#64 :=
      Option.some.inj ((loadVal_cell64 hcap).symm.trans
        (loadVal_cell64 (by unfold lkEnvStructMem at hMem; fperm hMem)))
    exact absurd hEq hc0
  have hHooks : lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64
      (sfuWitHooksBytes.At sfuWitHooks) := by
    have h1 := array64_2_lw sfuWitHooks 0x90000#64 0#64
    have h2 := i32_pair_lw (sfuWitHooks + 16#64) 0#32 1#32
    have h3 := array64_3_lw (sfuWitHooks + 24#64) 0#64 0#64 0#64
    have s2 := at_append_sep_lw (n1 := 8) (n2 := 24)
      (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length])
      (by decide) (by decide) h2 h3
    have s1 := at_append_sep_lw (n1 := 16) (n2 := 32) (by simp [bytes64_length])
      (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h1 s2
    unfold lkAccelHooksMem sfuWitHooksBytes; simp only [List.append_assoc] at s1 ⊢
    have e1 : sfuWitHooks + 16#64 + 4#64 = sfuWitHooks + 20#64 := by decide
    have e2 : sfuWitHooks + 24#64 + 8#64 = sfuWitHooks + 32#64 := by decide
    have e3 : sfuWitHooks + 24#64 + 16#64 = sfuWitHooks + 40#64 := by decide
    rw [e1, e2, e3] at s1; fperm s1
  have t3 := at_append_sep_lw (n1 := 64) (n2 := 48)
    (by simp [sfuWitEnvBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by simp [sfuWitHooksBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by decide) hEnv hHooks
  have t2 := at_append_sep_lw (n1 := 120) (n2 := 112)
    (by simp [sfuWitTcBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by simp [sfuWitEnvBytes, sfuWitHooksBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by decide) hTc t3
  have t1 := at_append_sep_lw (n1 := 216) (n2 := 232)
    (by simp [witStBytesNg1, bytes64_length])
    (by simp [sfuWitTcBytes, sfuWitEnvBytes, sfuWitHooksBytes, bytes64_length, bytesOf_length,
      Ty.bytes, Ty.size]) (by decide) (by decide) hSt t2
  have t0 := at_append_sep_lw (n1 := 48) (n2 := 448)
    (by simp [metaBytes5, bytes64_length])
    (by simp [witStBytesNg1, sfuWitTcBytes, sfuWitEnvBytes, sfuWitHooksBytes, bytes64_length,
      bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) hMeta5 t1
  have hlenT : tailBytes.length = 496 := by
    simp [tailBytes, metaBytes5, witStBytesNg1, sfuWitTcBytes, sfuWitEnvBytes, sfuWitHooksBytes,
      bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  refine ⟨tailBytes.At (sfuWitRt + 1552#64), ?_, ⟨tailBytes, hlenT, rfl⟩⟩
  dsimp only [tailBytes]; simp only [List.append_assoc] at t0 ⊢; fperm t0

private theorem wit_heap5_asmWf_lw (p0 p1 p2 p3 p4 : BitVec 64)
    (hnd : [p0, p1, p2, p3, p4].Nodup)
    (hwfH : LkHeapWf (witInsHeap_lw (witEntries5_lw p0 p1 p2 p3 p4)))
    (hL0 : LiveLevelIn (witInsHeap_lw (witEntries5_lw p0 p1 p2 p3 p4)) p0 (.succ .zero))
    (hnoExpr : ∀ q e,
      LiveExprIn (witInsHeap_lw (witEntries5_lw p0 p1 p2 p3 p4)) q e → e = .fvar .anonymous) :
    SfAssemblyHeapWf (witInsHeap_lw (witEntries5_lw p0 p1 p2 p3 p4)) := by
  let xs := witEntries5_lw p0 p1 p2 p3 p4
  let H := witInsHeap_lw xs
  have hMapFst : xs.map Prod.fst = [p0, p1, p2, p3, p4] := rfl
  have hNoCInfo : ∀ ci cinfo, ¬ LiveCInfoIn H ci cinfo := by
    intro ci cinfo hci
    cases cinfo <;> (
      rcases hci with ⟨_, ⟨_, _, ⟨o, ho, ht, _, hpy⟩ | ⟨_, hp, _⟩⟩, _⟩
      · have hm := (witInsHeap_iff_lw xs (hMapFst ▸ hnd) ci o).mp ho
        simp only [xs, witEntries5_lw, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hm
        have hlenS := congrArg (fun p => match p with | .ctor _ sc => sc.length | _ => 99) hpy
        have hlenO := congrArg (fun p => match p with | .ctor os _ => os.length | _ => 99) hpy
        rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          (simp only [List.length_cons, List.length_nil, scalarToBytes_length, Ty.bytes,
            Ty.size] at hlenS hlenO; first | omega | (simp at ht))
      · cases hp)
  have hbd : ∀ q u, LiveLevelIn H q u → u = .zero ∨ u = .succ .zero ∨
      u = .max .zero (.succ .zero) := by
    intro q u hu
    cases u with
    | zero => exact Or.inl rfl
    | succ u1 =>
      rcases hu with ⟨up, ⟨_, _, ⟨o, ho, ht, _, hpy⟩ | ⟨_, hp, _⟩⟩, hu1⟩
      · have hm := (witInsHeap_iff_lw xs (hMapFst ▸ hnd) q o).mp ho
        simp only [xs, witEntries5_lw, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hm
        have hlenO := congrArg (fun p => match p with | .ctor os _ => os.length | _ => 99) hpy
        rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · have h1 := congrArg (fun p => match p with | .ctor os _ => os | _ => []) hpy
          dsimp only at h1; injection h1 with hup; subst hup
          have hu1z : u1 = .zero := by
            cases u1 with
            | zero => rfl
            | succ _ | param _ | mvar _ =>
              rcases hu1 with ⟨_, hc, _⟩; exact absurd hc.2.1 (by decide)
            | max _ _ | imax _ _ =>
              rcases hu1 with ⟨_, _, hc, _⟩; exact absurd hc.2.1 (by decide)
          subst hu1z; exact Or.inr (Or.inl rfl)
        · simp at hlenO
        · simp at hlenO
        · simp at hlenO
        · simp at hlenO
      · cases hp
    | max u1 u2 =>
      rcases hu with ⟨up, vp, ⟨_, _, ⟨o, ho, ht, _, hpy⟩ | ⟨_, hp, _⟩⟩, hu1, hu2⟩
      · have hm := (witInsHeap_iff_lw xs (hMapFst ▸ hnd) q o).mp ho
        simp only [xs, witEntries5_lw, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · simp at ht
        · have h1 := congrArg (fun p => match p with | .ctor os _ => os | _ => []) hpy
          dsimp only at h1; injection h1 with hup htl; injection htl with hvp
          subst hup; subst hvp
          have hu1z : u1 = .zero := by
            cases u1 with
            | zero => rfl
            | succ _ | param _ | mvar _ =>
              rcases hu1 with ⟨_, hc, _⟩; exact absurd hc.2.1 (by decide)
            | max _ _ | imax _ _ =>
              rcases hu1 with ⟨_, _, hc, _⟩; exact absurd hc.2.1 (by decide)
          have hu2s : u2 = .succ .zero := liveLevelIn_func hwfH hu2 hL0
          subst hu1z; subst hu2s; exact Or.inr (Or.inr rfl)
        · simp at ht
        · simp at ht
        · simp at ht
      · cases hp
    | imax _ _ =>
      rcases hu with ⟨_, _, ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
      · have hm := (witInsHeap_iff_lw xs (hMapFst ▸ hnd) q o).mp ho
        simp only [xs, witEntries5_lw, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at ht
      · cases hp
    | param _ | mvar _ =>
      rcases hu with ⟨_, ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · have hm := (witInsHeap_iff_lw xs (hMapFst ▸ hnd) q o).mp ho
        simp only [xs, witEntries5_lw, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at ht
      · cases hp
  exact ⟨fun q u hu => by rcases hbd q u hu with rfl | rfl | rfl <;> decide,
    fun q e he => by rw [hnoExpr q e he]; simp [lkExprAppNumArgs],
    fun ci cinfo hci => False.elim (hNoCInfo ci cinfo hci),
    fun lsP lvls hls u hu => by
      have hl : ∀ lsP lvls, LiveLevelsIn H lsP lvls → ∀ u ∈ lvls, ∃ q, LiveLevelIn H q u := by
        intro lsP lvls; induction lvls generalizing lsP with
        | nil => intro _ _ h; cases h
        | cons a tl ih =>
          rintro ⟨hp, tp, _, ha, ht⟩ u hu
          rcases List.mem_cons.mp hu with rfl | htl
          · exact ⟨hp, ha⟩
          · exact ih tp ht u htl
      obtain ⟨q, hqu⟩ := hl lsP lvls hls u hu
      rcases hbd q u hqu with rfl | rfl | rfl <;> decide⟩

private theorem wit_heap5_base :
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (p0 p1 p3 p4 : BitVec 64) (H : LkHeapMap) (m0 : Mem 64),
      let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty
          (fun _ => 0) (fun _ => True) := sfuWitCfgModeV budC oc
      let R0 : BitVec 64 → Nat := rcAdd1 (rcUnit p3) p4
      LiveLevelIn H p0 (.succ .zero) ∧
      LiveLevelIn H p1 (.max .zero (.succ .zero)) ∧
      LiveLevelsIn H p3 [.max .zero (.succ .zero), .succ .zero] ∧
      LiveLevelsIn H p4 [.succ .zero, .succ .zero] ∧
      SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H (R0, AllocMap.empty, emp)
        .empty [] 100 m0 ∧
      SfAssemblyInvH cfg sfMissCodeSpecEnv H ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m0 ∧
      SfAssemblyInvHExt cfg sfMissCodeSpecEnv H ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m0 := by
  let budC : VBudget := VBudget.top
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  obtain ⟨ps, regs, mB, hpsLen, hpsNd, hpsWf, hmB⟩ := wit_extract_5_blocks_lw
  rcases ps with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩⟩ <;> try cases hpsLen
  let addrs : List (BitVec 64) := [p0, p1, p2, p3, p4]
  let xs := witEntries5_lw p0 p1 p2 p3 p4
  let H := witInsHeap_lw xs
  let live5 := witInsLive32_lw addrs AllocMap.empty
  have hMapFst : xs.map Prod.fst = addrs := rfl
  have hAt : ∀ po ∈ xs, H po.1 = some po.2 := fun po hpo =>
    (witInsHeap_iff_lw xs (hMapFst ▸ hpsNd) po.1 po.2).mpr hpo
  have hDom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs := fun q => by
    constructor
    · rintro ⟨o, ho⟩; have hm := (witInsHeap_iff_lw xs (hMapFst ▸ hpsNd) q o).mp ho
      exact hMapFst ▸ List.mem_map.mpr ⟨(q, o), hm, rfl⟩
    · intro hq; rw [← hMapFst] at hq; obtain ⟨po, hpo, rfl⟩ := List.mem_map.mp hq
      exact ⟨po.2, hAt po hpo⟩
  have hpw : ∀ q ∈ addrs, q ≠ 0#64 ∧ q.toNat % 16 = 0 ∧ isTaggedScalar q = false := hpsWf
  have hwf0 := hpw p0 (by simp [addrs]); have hwf1 := hpw p1 (by simp [addrs])
  have hwf2 := hpw p2 (by simp [addrs]); have hwf3 := hpw p3 (by simp [addrs])
  have hwf4 := hpw p4 (by simp [addrs])
  have hH0 : H p0 = some (xs[0]'(by simp [xs, witEntries5_lw])).2 := hAt _ List.mem_cons_self
  have hH1 : H p1 = some (xs[1]'(by simp [xs, witEntries5_lw])).2 :=
    hAt _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hH2 : H p2 = some (xs[2]'(by simp [xs, witEntries5_lw])).2 :=
    hAt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hH3 : H p3 = some (xs[3]'(by simp [xs, witEntries5_lw])).2 :=
    hAt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))
  have hH4 : H p4 = some (xs[4]'(by simp [xs, witEntries5_lw])).2 :=
    hAt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hL0 : LiveLevelIn H p0 (.succ .zero) :=
    ⟨1#64, ⟨hwf0.1, hwf0.2.2, Or.inl ⟨_, hH0, rfl, rfl, rfl⟩⟩, rfl⟩
  have hL1 : LiveLevelIn H p1 (.max .zero (.succ .zero)) :=
    ⟨1#64, p0, ⟨hwf1.1, hwf1.2.2, Or.inl ⟨_, hH1, rfl, rfl, rfl⟩⟩, rfl, hL0⟩
  have hL2 : LiveLevelsIn H p2 [.succ .zero] :=
    ⟨p0, 1#64, ⟨hwf2.1, hwf2.2.2, Or.inl ⟨_, hH2, rfl, rfl, rfl⟩⟩, hL0, rfl⟩
  have hL3 : LiveLevelsIn H p3 [.max .zero (.succ .zero), .succ .zero] :=
    ⟨p1, p2, ⟨hwf3.1, hwf3.2.2, Or.inl ⟨_, hH3, rfl, rfl, rfl⟩⟩, hL1, hL2⟩
  have hL4 : LiveLevelsIn H p4 [.succ .zero, .succ .zero] :=
    ⟨p0, p2, ⟨hwf4.1, hwf4.2.2, Or.inl ⟨_, hH4, rfl, rfl, rfl⟩⟩, hL0, hL2⟩
  have hallMem : ∀ po ∈ xs, ∃ mO, po.2.atPtr po.1 mO ∧ region po.1 32 mO := by
    intro po hpo
    simp only [xs, witEntries5_lw, List.mem_cons, List.not_mem_nil, or_false] at hpo
    rcases hpo with rfl | rfl | rfl | rfl | rfl
    · exact witCtor32_mem_lw _ _ _ _ (by simp [scalarToBytes_length, Ty.bytes, Ty.size])
    · exact witCtor32_mem_lw _ _ _ _ (by simp [scalarToBytes_length, Ty.bytes, Ty.size])
    · exact witCtor32_mem_lw _ _ _ _ (by simp)
    · exact witCtor32_mem_lw _ _ _ _ (by simp)
    · exact witCtor32_mem_lw _ _ _ _ (by simp)
  obtain ⟨mObjs, hmObjs⟩ := wit_replace_objs_lw xs
    (F := MultiHeapInv sfuWitRt regs live5 ⋆ region (sfuWitRt + 1552#64) 496) hallMem
    (by dsimp only [addrs, live5] at hmB ⊢; rw [hMapFst]; fperm hmB)
  obtain ⟨mT, hTm, hTreg⟩ := witTail496_mem_lw H
  obtain ⟨m0, hm0⟩ := region_replace_lw
    (F := MultiHeapInv sfuWitRt regs live5 ⋆ witSepObjs_lw xs) (by fperm hmObjs) mT hTm hTreg
  -- Pairwise distinctness of `p0..p4`
  have hpsNd' : addrs.Nodup := hpsNd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hpsNd
  obtain ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, _⟩ := hpsNd
  -- Heap invariants
  have hwfH : LkHeapWf H := fun q o hq => by
    have hm := (witInsHeap_iff_lw xs (hMapFst ▸ hpsNd') q o).mp hq
    have hin : q ∈ addrs := hMapFst ▸ List.mem_map.mpr ⟨(q, o), hm, rfl⟩
    exact ⟨(hpw q hin).1, (hpw q hin).2.2⟩
  have hObjWf : ∀ q o, H q = some o →
      q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
      live5 q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ q ∧ live5 mpD = some lcap) := by
    intro q o hq
    have hm := (witInsHeap_iff_lw xs (hMapFst ▸ hpsNd') q o).mp hq
    have hin : q ∈ addrs := hMapFst ▸ List.mem_map.mpr ⟨(q, o), hm, rfl⟩
    have hlv : live5 q = some 32 :=
      (witInsLive32_iff_lw addrs AllocMap.empty q 32).mpr (Or.inl ⟨hin, rfl⟩)
    simp only [xs, witEntries5_lw, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨(hpw _ hin).1, (hpw _ hin).2.2, (hpw _ hin).2.1, (by dsimp; decide), hlv, ?_,
        fun _ _ h => by simp [LkObjPayload.mpzBuf?] at h⟩
    · refine ⟨by dsimp; decide, by simp, by simp; decide,
        by simp [scalarToBytes_length, Ty.bytes, Ty.size]⟩
    · refine ⟨by dsimp; decide, by simp, by simp; decide,
        by simp [scalarToBytes_length, Ty.bytes, Ty.size]⟩
    · refine ⟨by dsimp; decide, by simp, by simp; decide, by simp⟩
    · refine ⟨by dsimp; decide, by simp, by simp; decide, by simp⟩
    · refine ⟨by dsimp; decide, by simp, by simp; decide, by simp⟩
  have hndH : LkHeapNoDanglingH H := fun q o hq c hc => by
    have hm := (witInsHeap_iff_lw xs (hMapFst ▸ hpsNd') q o).mp hq
    simp only [xs, witEntries5_lw, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
    · subst hc; exact Or.inr (Or.inl (by decide))
    · rcases hc with rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨_, hH0⟩)
    · rcases hc with rfl | rfl
      · exact Or.inr (Or.inr ⟨_, hH0⟩)
      · exact Or.inr (Or.inl (by decide))
    · rcases hc with rfl | rfl
      · exact Or.inr (Or.inr ⟨_, hH1⟩)
      · exact Or.inr (Or.inr ⟨_, hH2⟩)
    · rcases hc with rfl | rfl
      · exact Or.inr (Or.inr ⟨_, hH0⟩)
      · exact Or.inr (Or.inr ⟨_, hH2⟩)
  have hnoMpz : ∀ q o a s d ls c, H q = some o → o.pay = .mpz a s d ls c → False := by
    intro q o a s d ls c hq hpay
    have hm := (witInsHeap_iff_lw xs (hMapFst ▸ hpsNd') q o).mp hq
    simp only [xs, witEntries5_lw, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpay
  have hmpzH : UnivTcWhnfDeepWpBase.LkHeapMpzWf H := fun q o a s d ls c hq hp =>
    False.elim (hnoMpz q o a s d ls c hq hp)
  have hmpzBH : LkHeapMpzBoundWf H := fun q o a s d ls c hq hp =>
    False.elim (hnoMpz q o a s d ls c hq hp)
  have hcs0H : ∀ q o, H q = some o → LkObjCsSzWf o := fun q o hq => by
    have hm := (witInsHeap_iff_lw xs (hMapFst ▸ hpsNd') q o).mp hq
    simp only [xs, witEntries5_lw, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      (unfold LkObjCsSzWf; simp [scalarToBytes_length, Ty.bytes, Ty.size])
  have hnoExpr : ∀ q e, LiveExprIn H q e → e = .fvar .anonymous := by
    intro q e he
    have htag0 : ∀ {tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty q tag objs sc →
        (tag = 1 ∧ objs.length = 1 ∧ sc.length = 8) ∨
        (tag = 2 ∧ objs.length = 2 ∧ sc.length = 8) ∨
        (tag = 1 ∧ objs.length = 2 ∧ sc.length = 0) := by
      intro tag objs sc ⟨_, _, hbr⟩
      rcases hbr with ⟨o, ho, ht, _, hpy⟩ | ⟨_, hp, _⟩
      · have hm := (witInsHeap_iff_lw xs (hMapFst ▸ hpsNd') q o).mp ho
        simp only [xs, witEntries5_lw, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          (cases hpy; simp only [BitVec.toNat_ofNat] at ht; subst ht)
        · exact Or.inl ⟨rfl, rfl, by simp [scalarToBytes_length, Ty.bytes, Ty.size]⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, by simp [scalarToBytes_length, Ty.bytes, Ty.size]⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
      · cases hp
    cases e with
    | fvar nm =>
      rcases he with ⟨np, hc, hnm⟩
      rcases hc with ⟨_, _, ⟨o, ho, ht, _, hpy⟩ | ⟨_, hp, _⟩⟩
      · have hm := (witInsHeap_iff_lw xs (hMapFst ▸ hpsNd') q o).mp ho
        simp only [xs, witEntries5_lw, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · have h1 := congrArg (fun p => match p with | .ctor os _ => os | _ => []) hpy
          dsimp only at h1; injection h1 with hnp; subst hnp
          cases nm with
          | anonymous => rfl
          | str _ _ | num _ _ =>
            rcases hnm with ⟨_, _, hcN, _⟩; exact absurd hcN.2.1 (by decide)
        · have h1 := congrArg (fun p => match p with | .ctor os _ => os.length | _ => 0) hpy
          simp at h1
        · have h1 := congrArg (fun p => match p with | .ctor os _ => os.length | _ => 0) hpy
          simp at h1
        · have h1 := congrArg (fun p => match p with | .ctor os _ => os.length | _ => 0) hpy
          simp at h1
        · have h1 := congrArg (fun p => match p with | .ctor os _ => os.length | _ => 0) hpy
          simp at h1
      · cases hp
    | bvar _ | mvar _ | sort _ | lit _ =>
      rcases he with ⟨_, hc, _⟩
      rcases htag0 hc with ⟨ht, hl, _⟩ | ⟨ht, hl, _⟩ | ⟨ht, hl, _⟩ <;> simp at ht hl
    | const _ _ | app _ _ | mdata _ _ =>
      rcases he with ⟨_, _, hc, _⟩
      rcases htag0 hc with ⟨ht, hl, _⟩ | ⟨ht, hl, _⟩ | ⟨ht, hl, _⟩ <;> simp at ht hl
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩
      rcases htag0 hc with ⟨_, hl, _⟩ | ⟨_, hl, _⟩ | ⟨_, hl, _⟩ <;> simp at hl
    | letE _ _ _ _ _ =>
      rcases he with ⟨_, _, _, _, hc, _⟩
      rcases htag0 hc with ⟨_, hl, _⟩ | ⟨_, hl, _⟩ | ⟨_, hl, _⟩ <;> simp at hl
  have htcH : LkHeapTcWf 16 H :=
    ⟨fun q o a s d ls c hq hp => False.elim (hnoMpz q o a s d ls c hq hp), hndH,
     fun q e he => by rw [hnoExpr q e he]; exact ⟨Nat.zero_le _, trivial⟩⟩
  -- Exact `LkRcInv` on `R0 := rcAdd1 (rcUnit p3) p4`
  let R0 : BitVec 64 → Nat := rcAdd1 (rcUnit p3) p4
  have hInDegEq : ∀ q, lkInDeg H addrs q =
      [1#64].count q + [1#64, p0].count q + [p0, 1#64].count q + [p1, p2].count q +
      [p0, p2].count q := fun q => by
    simp only [addrs, lkInDeg, hH0, hH1, hH2, hH3, hH4, xs, witEntries5_lw, LkObjPayload.children,
      List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero]
    omega
  have hrcInv : LkRcInv H R0 := by
    refine ⟨addrs, hpsNd', hDom, fun q o hq => ?_⟩
    have hm := (witInsHeap_iff_lw xs (hMapFst ▸ hpsNd') q o).mp hq
    simp only [xs, witEntries5_lw, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    have h10 : p0 ≠ 1#64 := fun h => by rw [h] at hwf0; exact absurd hwf0.2.2 (by decide)
    have h11 : p1 ≠ 1#64 := fun h => by rw [h] at hwf1; exact absurd hwf1.2.2 (by decide)
    have h12' : p2 ≠ 1#64 := fun h => by rw [h] at hwf2; exact absurd hwf2.2.2 (by decide)
    have h13' : p3 ≠ 1#64 := fun h => by rw [h] at hwf3; exact absurd hwf3.2.2 (by decide)
    have h14' : p4 ≠ 1#64 := fun h => by rw [h] at hwf4; exact absurd hwf4.2.2 (by decide)
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; rw [hInDegEq]
      simp [R0, rcAdd1, rcUnit, h03, h04, Ne.symm h01, Ne.symm h02, Ne.symm h10]
    · right; rw [hInDegEq]
      simp [R0, rcAdd1, rcUnit, h01, h13, h14, Ne.symm h12, Ne.symm h11]
    · right; rw [hInDegEq]
      simp [R0, rcAdd1, rcUnit, h02, h12, h23, h24, Ne.symm h12']
    · right; rw [hInDegEq]
      simp [R0, rcAdd1, rcUnit, h03, h13, h23, h34, Ne.symm h13']
    · right; rw [hInDegEq]
      simp [R0, rcAdd1, rcUnit, h04, h14, h24, Ne.symm h34, Ne.symm h14']
  have hR0live : ∀ q, rcSupp R0 q → LkLiveObjAtH H q := fun q hq => by
    unfold rcSupp R0 rcAdd1 rcUnit at hq
    by_cases hq4 : q = p4
    · subst hq4; exact Or.inr (Or.inr ⟨_, hH4⟩)
    · rw [ite_eq_right hq4, Nat.add_zero] at hq
      by_cases hq3 : q = p3
      · subst hq3; exact Or.inr (Or.inr ⟨_, hH3⟩)
      · rw [ite_eq_right hq3] at hq; omega
  -- Pack `LkTwoZoneExtInv`
  let rm5 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0
      liveObjs := 5, liveMpzLimbs := 0, oomDrops := 0 }
  let Frest : Mem 64 → Prop :=
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
    sfuWitEmptyCaches.mem sfuWitSt ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
      0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
    lkEnvLiveMemVerCov H (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
    lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64
  have hObjsAt : (MultiHeapInv sfuWitRt regs live5 ⋆ lkRtMetaMem sfuWitRt rm5 ⋆
      lkDelStackMem rm5 [] [] 0 ⋆ lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ Frest) m0 := by
    have hL := lkHeapObjsMem_of_sepObjs_lw xs H hAt
      (F := MultiHeapInv sfuWitRt regs live5 ⋆ lkRtMetaMem sfuWitRt rm5 ⋆ Frest)
      (by dsimp only [Frest, rm5]; fperm hm0)
    rw [hMapFst] at hL
    have hP : (LkPersistMem LkPersistMap.empty ⋆
        (lkHeapObjsMem H addrs ⋆ MultiHeapInv sfuWitRt regs live5 ⋆
          lkRtMetaMem sfuWitRt rm5 ⋆ Frest)) m0 :=
      sep_mono (fun _ h => ⟨[], List.nodup_nil, fun _ => by simp [LkPersistMap.empty],
        fun _ _ h0 => by simp [LkPersistMap.empty] at h0, h⟩)
        (by change (emp ⋆ _) _; rw [emp_sep]; fperm hL)
    unfold lkDelStackMem; simp only [rm5, lkHeapObjsMem, ↓reduceIte, sep_emp]; fperm hP
  have hCore : (LkZoneCoreInv sfuWitRt H [] LkHeapMap.empty 0 AllocMap.empty 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ Frest)) m0 := by
    refine sep_mono (fun _ hc =>
      ⟨regs, live5, rm5, addrs, [], 0, hpsNd', List.nodup_nil, (fun _ => Or.inr rfl), hDom,
       (fun _ => by simp [LkHeapMap.empty]), rfl, Nat.le_refl 0, Nat.le_refl 0, rfl,
       (fun _ => ⟨rfl, rfl, rfl⟩), (fun h => absurd h (by decide)),
       (fun _ _ h => by simp [AllocMap.empty] at h),
       (fun q o ho => ho.elim (hObjWf q o) fun h => by simp [LkHeapMap.empty] at h),
       (fun q => by
         constructor
         · rintro ⟨c, hq⟩
           rcases (witInsLive32_iff_lw addrs AllocMap.empty q c).mp hq with ⟨hIn, _⟩ | ⟨_, h0⟩
           · exact Or.inl hIn
           · simp [AllocMap.empty] at h0
         · rintro (hq | hq | ⟨h0, _⟩ | ⟨_, hq⟩ | ⟨r, o, lc, hr, hmp⟩)
           · exact ⟨32, (witInsLive32_iff_lw addrs AllocMap.empty q 32).mpr (Or.inl ⟨hq, rfl⟩)⟩
           · cases hq
           · cases h0
           · cases hq
           · rcases hr with h1 | h2
             · exact False.elim (by
                 cases hpy : o.pay with
                 | mpz a s d ls c => exact hnoMpz r o a s d ls c h1 hpy
                 | _ => rw [hpy] at hmp; simp [LkObjPayload.mpzBuf?] at hmp)
             · simp [LkHeapMap.empty] at h2),
       hc⟩) (by fperm hObjsAt)
  have hTwoZone : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty AllocMap.empty ⋆ Frest) m0 :=
    sep_mono (fun _ h => ⟨fun _ => Or.inr rfl, h⟩) (by fperm hCore)
  let cfg := sfuWitCfgModeV budC oc
  have hHooksNe : cfg.base.hooks ≠ 0#64 := show sfuWitHooks ≠ 0#64 by decide
  have hSound := sfUnifiedModeVAccelSound_miss_witness cfg hHooksNe
  have hbufEmp : allocMapUnion sfuWitEmptyCaches.bufLive AllocMap.empty = AllocMap.empty := by
    funext q; simp [allocMapUnion, sfuWitEmptyCaches, sfuWitEmptyMap, sfuWitEmptyPset,
      SfTcCaches.bufLive, AllocMap.empty]
  have hMemBody : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
        (allocMapUnion sfuWitEmptyCaches.bufLive AllocMap.empty) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st 1#64 0#64 cfg.base.pool cfg.base.defSafety
         0#32 1#64 0#64 100#64 100#64 0#32 0#32 0#64 0#64 0#64 cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) 1#64 0#64 ⋆
       sfuWitEmptyCaches.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkEnvEmpty ⋆
       SfUnifiedHooksMem cfg sfMissCodeSpecEnv ⋆ emp) m0 := by
    dsimp only [cfg, sfuWitCfgModeV]; rw [hbufEmp, sep_emp]
    have hH := sep_mono (P' := SfUnifiedHooksMem cfg sfMissCodeSpecEnv)
      (fun _ hx => Or.inr ⟨hHooksNe, 0x90000#64, 0#64, 0#32, 1#32, 0#64, 0#64, 0#64, hx, hSound⟩)
      (by dsimp only [Frest] at hTwoZone; fperm hTwoZone :
        (lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ _) m0)
    dsimp only [cfg, sfuWitCfgModeV] at hH; fperm hH
  have hCachesWfH : SfUnifiedCachesWf (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty []
      (fun _ => 0) SfFVarStore.empty H (fun _ => 0) sfuWitEmptyCaches := by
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
  have hRcBody : LkRcInv H (fun p =>
      (sfTcCachesMapRc sfuWitEmptyCaches p + 0 + rcUnit 1#64 p) + rcFull cfg.R_env R0 p) := by
    obtain ⟨as0, hnd0, hdom0, hacc0⟩ := hrcInv
    refine ⟨as0, hnd0, hdom0, fun q o hq => ?_⟩
    have hq1 : q ≠ 1#64 := fun h => by rw [h] at hq; exact absurd (hwfH 1#64 o hq).2 (by decide)
    have hEq : (sfTcCachesMapRc sfuWitEmptyCaches q + 0 + rcUnit 1#64 q) + rcFull cfg.R_env R0 q =
        R0 q := by
      simp [sfTcCachesMapRc, sfuWitEmptyCaches, sfuWitEmptyMap, sfMapSlotRc, rcUnit, hq1, rcFull,
        cfg, sfuWitCfgModeV]
    dsimp only; rw [hEq]; exact hacc0 q o hq
  have hRliveBody : ∀ q, rcSupp (fun p =>
      (sfTcCachesMapRc sfuWitEmptyCaches p + 0 + rcUnit 1#64 p) + rcFull cfg.R_env R0 p) q →
      LkLiveObjAtH H q := fun q hq => by
    by_cases hq1 : q = 1#64
    · subst hq1; exact Or.inr (Or.inl (by decide))
    · apply hR0live q; unfold rcSupp at hq ⊢
      simp only [sfTcCachesMapRc, sfuWitEmptyCaches, sfuWitEmptyMap, sfMapSlotRc, rcUnit,
        ite_eq_right hq1, rcFull, cfg, sfuWitCfgModeV, Nat.add_zero, Nat.zero_add] at hq; exact hq
  have hNoVLCtx : ∀ (Δ0 : VLCtx) p,
      LiveVLCtxChainWfCastB (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty [] (fun _ => 0)
        H p Δ0.entries → Δ0.entries = [] ∧ p = 1#64 := by
    intro Δ0 p hch
    cases he : Δ0.entries with
    | nil => rw [he] at hch; exact ⟨rfl, hch⟩
    | cons hd tl =>
      rw [he] at hch; rcases hd with ⟨fv?, vd⟩
      exfalso
      have htag0 : ∀ {objs sc}, ¬ LkTwoZoneCtor H LkPersistMap.empty p 0 objs sc := by
        intro objs sc ⟨_, _, hbr⟩
        rcases hbr with ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩
        · have hm := (witInsHeap_iff_lw xs (hMapFst ▸ hpsNd') p o).mp ho
          simp only [xs, witEntries5_lw, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at ht
        · cases hp
      cases vd with
      | vlam _ => rcases hch with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩; exact htag0 hc
      | vlet _ _ => rcases hch with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩; exact htag0 hc
  have hBody : SfUnifiedTcBodyAt cfg sfMissCodeSpecEnv SfFVarStore.empty H R0
      AllocMap.empty emp .empty [] 100 m0 :=
    ⟨⟨1#64, 0#64, 0#32, 1#64, 0#64, 100#64, 100#64, 0#32, 0#32, 0#64, 0#64, 0#64⟩,
     sfuWitEmptyCaches, fun _ => 0, 1#64, 0#64, .anonymous, fun _ => Or.inr rfl, hwfH, hndH, htcH,
     hmpzH, hmpzBH, hcs0H, hRcBody, hRliveBody, hCachesWfH, by decide, sfCtxCompatCastB_empty,
     trivial, rfl,
     fun Δ0 p hp => by
       obtain ⟨hE, _⟩ := hNoVLCtx Δ0 p hp
       cases Δ0 with | mk es => dsimp only at hE; subst hE; exact sfCtxCompatCastB_empty,
     fun Δ0 p1 p2 h1 h2 => (hNoVLCtx Δ0 p1 h1).2.trans (hNoVLCtx Δ0 p2 h2).2.symm,
     rfl, rfl, hMemBody⟩
  have hInvU : SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
      (R0, AllocMap.empty, emp) .empty [] 100 m0 :=
    sfUnifiedTcBodyAt_to_sfUnifiedInvAt_empty (lkExtFramed_empty emp)
      (fun lp hlp => Or.inl hlp) hBody
  have hAsmWf : SfAssemblyHeapWf H := wit_heap5_asmWf_lw p0 p1 p2 p3 p4 hpsNd' hwfH hL0 hnoExpr
  have hAsm : SfAssemblyInvH cfg sfMissCodeSpecEnv H ⟨⟨AllocMap.empty, emp⟩, none⟩
      .empty [] 100 m0 :=
    ⟨SfFVarStore.empty, R0, hBody, hAsmWf, fun _ h => by cases h⟩
  exact ⟨budC, oc, p0, p1, p3, p4, H, m0, hL0, hL1, hL3, hL4, hInvU, hAsm,
    sfAssemblyInvH_to_ext (lkExtFramed_empty emp) hAsm⟩

public section

/-! ## 2. Concrete `0`-Hypothesis Non-Vacuity Witness (Real Compiled `lk_level_is_equivalent` &
`lk_tc_level_list_equiv` on `SfUnifiedTcInvAt` & `SfAssemblyInvHExt`!) -/

/-- **Concrete `0`-Hypothesis Non-Vacuity Witness (`nv_algLevel_zero_hyp`)**:
Proves simultaneously with **ZERO hypotheses**:
1. Closed zero-mock compiled soundness (`sfAlgLevelCompiledEnv_sound`) + ALL `12/12` real compiled
   `Fn`s belong kernel-identically to `lkSfFullMod.fns` (`lk_alg_level_all_mem_lkSfFullMod`) +
   unconditional `SfAssemblyDeltaAlgExt.levelListEquiv_alg_ok`,
2. Concrete `5`-object finite `Mem 64` simultaneously inhabiting `SfUnifiedTcInvAt`,
   `SfAssemblyInvH`, and `SfAssemblyInvHExt`,
3. Real compiled `lk_level_is_equivalent` on genuine non-trivial `max(0, succ 0) ≡ succ 0`
   (`r ≠ 2#32 → r = 1#32` AND `VLevel.Equiv`) on BOTH `SfUnifiedTcInvAt` and `SfAssemblyInvHExt`,
4. Real compiled `lk_level_is_equivalent` on genuine inequivalent `succ 0 ≢ 0`
   (`r ≠ 2#32 → r = 0#32`),
5. Real compiled `lk_tc_level_list_equiv` on genuine 2-element list pair
   `[max(0, succ 0), succ 0] ≡ [succ 0, succ 0]` (`r = 1#32 → VLevel.ListEquiv`) on BOTH
   `SfUnifiedTcInvAt` and `SfAssemblyInvHExt`,
6. Full `15/15` `TcDeltaLowerOpsCastH` on `SfAssemblyInvHExt` + `Γ` (ZERO mock `Γalg`!). -/
theorem nv_algLevel_zero_hyp :
    let Γ := sfAlgLevelCompiledEnv sfMissCodeSpecEnv
    (∀ nm as bs xs m Q X, Γ nm as bs xs m Q X →
      ∃ f, (f ∈ sfAssemblyCoreMod.fns ++ lkTcStateLiveCertMod.fns ∨ f ∈ sfAlgLevelExtraFns) ∧
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd RoState.empty Γ sfMissCodeSpecEnv f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    (∀ f ∈ sfAlgLevelExtraFns, f ∈ lkSfFullMod.fns) ∧
    (sfAssemblyExtEnv sfMissCodeSpecEnv sfAlgLevelAlgEnv).Has "lk_tc_level_list_equiv"
      (lkTcLevelListEquivSpec (sfAssemblyLevEqvSpec sfAlgLevelAlgEnv)) ∧
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (p0 p1 p3 p4 : BitVec 64) (H : LkHeapMap) (m0 : Mem 64),
      let cfg := sfuWitCfgModeV budC oc
      let R0 : BitVec 64 → Nat := rcAdd1 (rcUnit p3) p4
      let Fr0 : SfAssemblyFrame := ⟨⟨AllocMap.empty, emp⟩, none⟩
      SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H (R0, AllocMap.empty, emp)
        .empty [] 100 m0 ∧
      SfAssemblyInvHExt cfg sfMissCodeSpecEnv H Fr0 .empty [] 100 m0 ∧
      TcDeltaLowerOpsCastH SfAssemblyFrame sfuWitRt 0#64 sfuWitSt sfuWitTc
        (SfAssemblyInvHExt cfg sfMissCodeSpecEnv) Γ ∧
      -- 1a. Non-trivial `max(0, succ 0) ≡ succ 0` on `SfUnifiedTcInvAt` (`r ≠ 2 → r = 1`)!
      Γ "lk_level_is_equivalent" [i64, i64, i64, i64] [i32] (sfuWitRt, 0#64, p1, p0, ()) m0
        (fun (r, ()) m' => (r = 1#32 ∨ r = 2#32) ∧ ∃ H', LkHeapExt H H' ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H' (R0, AllocMap.empty, emp)
            .empty [] 100 m')
        (fun _ _ _ _ => False) ∧
      -- 1b. Non-trivial `max(0, succ 0) ≡ succ 0` on `SfAssemblyInvHExt` (`BorrowStepH` + `Equiv`)!
      Γ "lk_level_is_equivalent" [i64, i64, i64, i64] [i32] (sfuWitRt, 0#64, p1, p0, ()) m0
        (fun (r, ()) m' => ∃ H', BorrowStepH (LkLiveObjAtH H) H H' ∧
          SfAssemblyInvHExt cfg sfMissCodeSpecEnv H' Fr0 .empty [] 100 m' ∧
          (r ≠ 2#32 → r ≠ 0#32 →
            (VLevel.max .zero (.succ .zero)).Equiv (.succ .zero)))
        (fun _ _ _ _ => False) ∧
      -- 2. Non-trivial inequivalent `succ 0 ≢ 0` on `SfUnifiedTcInvAt` (`r ≠ 2 → r = 0`)!
      Γ "lk_level_is_equivalent" [i64, i64, i64, i64] [i32] (sfuWitRt, 0#64, p0, 1#64, ()) m0
        (fun (r, ()) m' => (r = 0#32 ∨ r = 2#32) ∧ ∃ H', LkHeapExt H H' ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H' (R0, AllocMap.empty, emp)
            .empty [] 100 m')
        (fun _ _ _ _ => False) ∧
      -- 3a. Non-trivial 2-element list `[max(0, succ 0), succ 0] ≡ [succ 0, succ 0]` (`SfUnified`)!
      Γ "lk_tc_level_list_equiv" [i64, i64, i64] [i32] (sfuWitTc, p3, p4, ()) m0
        (fun (r, ()) m' => ∃ H', LkHeapExt H H' ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H' (R0, AllocMap.empty, emp)
            .empty [] 100 m' ∧
          (r = 1#32 → VLevel.ListEquiv [VLevel.max .zero (.succ .zero), .succ .zero]
            [.succ .zero, .succ .zero]))
        (fun _ _ _ _ => False) ∧
      -- 3b. Non-trivial 2-element list on `SfAssemblyInvHExt`!
      Γ "lk_tc_level_list_equiv" [i64, i64, i64] [i32] (sfuWitTc, p3, p4, ()) m0
        (fun (r, ()) m' => ∃ H', LkHeapExt H H' ∧
          SfAssemblyInvHExt cfg sfMissCodeSpecEnv H' Fr0 .empty [] 100 m' ∧
          (r = 1#32 → VLevel.ListEquiv [VLevel.max .zero (.succ .zero), .succ .zero]
            [.succ .zero, .succ .zero]))
        (fun _ _ _ _ => False) := by
  have hΨM : ∀ p as bs, SpecMono (sfMissCodeSpecEnv p as bs) := fun _ _ bs xs m Q1 Q2 _ _ h hQ => by
    unfold sfMissCodeSpecEnv at h ⊢
    by_cases hbs : bs = [i64]
    · subst hbs; simp only [↓reduceDIte] at h ⊢; exact hQ _ _ h
    · simp only [hbs, ↓reduceDIte] at h
  refine ⟨sfAlgLevelCompiledEnv_sound RoState.empty sfMissCodeSpecEnv hΨM,
    sfAlgLevelExtraFns_sub_lkSfFullMod, sfAssembly_levelListEquiv_alg_ok sfMissCodeSpecEnv, ?_⟩
  obtain ⟨budC, oc, p0, p1, p3, p4, H, m0, hL0, hL1, hL3, hL4, hInvU, hAsm, hExt⟩ := wit_heap5_base
  have hEqvT : ((LkLevel.max .zero (.succ .zero) == LkLevel.succ .zero) ||
      (lkLevelNormalizeLex (LkLevel.max .zero (.succ .zero)) ==
       lkLevelNormalizeLex (LkLevel.succ .zero)) ||
      (lkLevelIsGeqBool (LkLevel.max .zero (.succ .zero)) (LkLevel.succ .zero) &&
       lkLevelIsGeqBool (LkLevel.succ .zero) (LkLevel.max .zero (.succ .zero)))) = true := by
    have hnorm : lkLevelNormalizeLex (LkLevel.max .zero (.succ .zero)) =
        lkLevelNormalizeLex (LkLevel.succ .zero) := by
      rw [lkLevelNormalizeLex_of_base_max (u := .max .zero (.succ .zero)) (l1 := .zero)
          (l2 := .succ .zero) rfl]
      rw [lkLevelNormalizeLex_of_cheap (u := .zero) (by decide),
        lkLevelNormalizeLex_of_cheap (u := .succ .zero) (by decide)]
      have hlt01 : lkLevelNormLtLex .zero (.succ .zero) = true := by
        unfold lkLevelNormLtLex lkLevelNormLtLexCore
        simp only [LkLevel.getLevelOffset, beq_self_eq_true, ↓reduceIte, LkLevel.getOffset]
        decide
      have hsort : lkSortLevelsLex [.zero, .succ .zero] = [.zero, .succ .zero] := by
        simp only [lkSortLevelsLex, lkInsertSortedLex, hlt01, ↓reduceIte]
      have hdedup : lkDedupMaxArgs [.zero, .succ .zero] = [.succ .zero] := by
        unfold lkDedupMaxArgs
        simp only [LkLevel.getLevelOffset, beq_self_eq_true, ↓reduceIte]; rfl
      have hdrop : lkDropSubsumedExplicit [.succ .zero] = [.succ .zero] := by
        unfold lkDropSubsumedExplicit
        simp only [List.any_nil, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      unfold lkFinishMaxLex
      rw [show lkFlattenMax .zero = [.zero] from rfl,
        show lkFlattenMax (.succ .zero) = [.succ .zero] from rfl,
        List.cons_append, List.nil_append, hsort, hdedup, hdrop]
      rfl
    rw [hnorm, beq_self_eq_true, Bool.or_true, Bool.true_or]
  have hEqvF : ((LkLevel.succ .zero == LkLevel.zero) ||
      (lkLevelNormalizeLex (LkLevel.succ .zero) == lkLevelNormalizeLex LkLevel.zero) ||
      (lkLevelIsGeqBool (LkLevel.succ .zero) LkLevel.zero &&
       lkLevelIsGeqBool LkLevel.zero (LkLevel.succ .zero))) = false :=
    Bool.eq_false_iff.mpr fun ht => by
      have hEq := lkLevelEquivBool_sound (lps := []) ht rfl rfl
      have h0 := hEq (fun _ => 0); simp [VLevel.eval] at h0
  have hfp : LiveFootprint H (LkLiveObjAtH H) :=
    ⟨(fun p q _ he => by
      rcases he with ⟨_, objs, _, ⟨_, _, ⟨o, ho, _, _, hpy⟩ | ⟨_, hp', _⟩⟩, hm⟩ |
        ⟨elems, ⟨_, _, ⟨o, _, ho, _, hpy⟩ | ⟨_, _, _, hp', _⟩⟩, hm⟩
      · exact sfAssemblyInvH_to_noDangling hAsm p o ho q (by rw [hpy]; exact hm)
      · cases hp'
      · exact sfAssemblyInvH_to_noDangling hAsm p o ho q (by rw [hpy]; exact hm)
      · cases hp'),
     fun _ h => h⟩
  refine ⟨budC, oc, p0, p1, p3, p4, H, m0, hInvU, hExt,
    sfAssemblyExt_tcDeltaLowerOpsCastH_of_compiled (sfuWitCfgModeV budC oc) sfMissCodeSpecEnv,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine sfu_levelEquiv_twoZone_ok (sfAlgLevelCompiledEnv_has_levelEquiv sfMissCodeSpecEnv)
      hInvU hL1 hL0 fun r H' m' he' hm' hres _ => ?_
    simp only [hEqvT, ↓reduceIte] at hres; exact ⟨hres, H', he', hm'⟩
  · refine sfAssemblyExt_levelEquiv_ok hExt hfp hL1 hL0 fun r H' m' hb' hm' heqv =>
      ⟨H', hb', hm', fun h2 h0 => heqv h2 h0 _ _ rfl rfl⟩
  · refine sfu_levelEquiv_twoZone_ok (lu2 := .zero)
      (sfAlgLevelCompiledEnv_has_levelEquiv sfMissCodeSpecEnv)
      hInvU hL0 rfl fun r H' m' he' hm' hres _ => ?_
    simp only [hEqvF, Bool.false_eq_true, ↓reduceIte] at hres; exact ⟨hres, H', he', hm'⟩
  · refine sfu_levelListEquiv_twoZone_ok
      (sfAlgLevelCompiledEnv_has_levelListEquiv sfMissCodeSpecEnv)
      hInvU hL3 hL4 fun r H' m' he' hm' hle =>
      ⟨H', he', hm', fun hr1 => hle hr1 _ _ rfl rfl⟩
  · refine sfAssemblyExt_levelListEquiv_ok hExt hL3 hL4 fun r H' m' he' hm' hle =>
      ⟨H', he', hm', fun hr1 => hle hr1 _ _ rfl rfl⟩

end

/-! ## 3. Direct `#assert_std3` Audit Guards (100% of Public Declarations) -/

#assert_std3 nv_algLevel_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpWitness
