/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D Concrete Positive Finite-`Mem 64` Non-Vacuity Witness
(`SingleFile/UnivTcCicUnifiedWpWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`, `0` hypotheses!) positive finite
`Mem 64` non-vacuity witness for the Wave-D unified TypeChecker invariant `SfUnifiedTcInvAt` and
the closed `801`-fn compiled environment `sfUnifiedCompiledEnv sfMissCodeSpecEnv`:

1. Constructs EXPLICIT finite byte-level memories `sfuWitMemPlain : Mem 64` (`2,000` bytes, Plain
   `hooks = 0#64`) and `sfuWitMemModeV : Mem 64` (`2,048` bytes, Live Mode-V `hooks = 0x107D0#64`
   with `cb = 0x90000#64`, `wpMode = 1#32`, `sfMissCodeSpecEnv`).
2. Proves unconditionally (`0` hypotheses!) that BOTH `sfuWitMemPlain` and `sfuWitMemModeV`
   satisfy `SfUnifiedTcInvAt` (real `MultiHeapInv`, real `LkTwoZoneExtInv`, exact `LkRcAcc`,
   `lkTypeCheckerMem`, `SfTcCaches.empty`, `lkEnvLiveMemVerCov`, and `SfUnifiedHooksMem`).
3. Concretely fires `9` real compiled `sfUnifiedCompiledEnv sfMissCodeSpecEnv` operations directly
   on `sfuWitMemModeV` (`lk_env_is_quot_init`, `lk_sf_env_is_quot_init`, `lk_tc_sync_env`,
   `lk_tc_check_level`, `lk_level_normalizes_to_zero`, `lk_expr_mk_sort`, `lk_dec`, `lk_tc_set_err`,
   `lk_box`) AND proves the `SF-2a1` bridge `sfUnifiedTcInvAt_to_univTcZoneInv` + closed
   `801`-fn `sfUnifiedCompiledEnv_sound` on the exact same memory!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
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
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicUnifiedWpWitness leaked arch imports: {arch.toList}"

/-! ## 0. Private Byte-Block Separation Helpers -/

private theorem at_append_sep_eq {P Q : Mem 64 → Prop} {bs1 bs2 : List UInt8}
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

private theorem i32_pair_at_w (p : BitVec 64) (a b : BitVec 32) :
    (cell (t := i32) p a ⋆ cell (t := i32) (p + 4#64) b)
      ((bytesOf (t := i32) [a, b]).At p) := by
  have h := array_bytes (t := i32) p [a, b] (by simp [Ty.bytes, Ty.size])
  rw [array_cons, array_cons, array_nil, sep_emp] at h
  exact h

private theorem array64_2_cells (p a b : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b) ((bytes64 [a, b]).At p) := by
  have h := array64_bytes p [a, b] (by simp)
  rw [array64_cons, array64_cons, array64_nil, sep_emp] at h
  exact h

private theorem array64_3_cells (p a b c : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) ((bytes64 [a, b, c]).At p) := by
  have h := array64_bytes p [a, b, c] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ cell64 (p + 8#64 + 8#64) c)) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h
  fperm h

private theorem array64_4_cells (p a b c d : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆ cell64 (p + 24#64) d)
      ((bytes64 [a, b, c, d]).At p) := by
  have h := array64_bytes p [a, b, c, d] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆
    (cell64 (p + 8#64 + 8#64) c ⋆ cell64 (p + 8#64 + 8#64 + 8#64) d))) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at h
  fperm h

private theorem array64_5_cells (p a b c d e : BitVec 64) :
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
    show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl] at h
  fperm h

private theorem array64_6_cells (p a b c d e f : BitVec 64) :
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
    show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl] at h
  fperm h

public section

/-! ## 1. Concrete Finite Memory Layout (`2,000` B Plain / `2,048` B Mode-V) -/

@[expose] def sfuWitRt    : BitVec 64 := 0x10000#64
@[expose] def sfuWitSt    : BitVec 64 := 0x10640#64
@[expose] def sfuWitTc    : BitVec 64 := 0x10718#64
@[expose] def sfuWitEnvP  : BitVec 64 := 0x10790#64
@[expose] def sfuWitHooks : BitVec 64 := 0x107D0#64

@[expose] def sfuWitEmptyMap : SfMapState := ⟨0#64, 0#64, 0#64, [], 0⟩
@[expose] def sfuWitEmptyPset : SfPsetState := ⟨0#64, 0#64, 0#64, [], 0⟩
@[expose] def sfuWitEmptyCaches : SfTcCaches :=
  ⟨sfuWitEmptyMap, sfuWitEmptyMap, sfuWitEmptyMap, sfuWitEmptyMap, sfuWitEmptyMap,
   sfuWitEmptyPset, sfuWitEmptyPset⟩

@[expose] def sfuWitRtBytes : List UInt8 :=
  bytes64 [0#64, 0#64] ++
  bytes64 (List.replicate mheapMaxRegions 0#64) ++
  bytes64 (List.replicate mheapMaxRegions 0#64) ++
  bytes64 (List.replicate mheapMaxRegions 0#64) ++
  bytes64 [0#64, 0#64, 0#64, 0#64, 0#64, 0#64]

@[expose] def sfuWitStBytes : List UInt8 :=
  bytes64 [sfuWitRt, 0#64, sfuWitEnvP] ++
  bytes64 [0#64, 0#64] ++
  bytes64 [0#64, 0#64, 0#64] ++ bytes64 [0#64, 0#64, 0#64] ++ bytes64 [0#64, 0#64, 0#64] ++
  bytes64 [0#64, 0#64, 0#64] ++ bytes64 [0#64, 0#64, 0#64] ++ bytes64 [0#64, 0#64, 0#64] ++
  bytes64 [0#64, 0#64, 0#64] ++
  bytes64 [lkTcEnvVerTag sfuWitEnvP 0#64]

@[expose] def sfuWitTcBytes (hooksPtr : BitVec 64) : List UInt8 :=
  bytes64 [sfuWitSt, 1#64, 0#64, 0#64] ++
  bytesOf (t := i32) [0#32, 0#32] ++
  bytes64 [1#64, 0#64, 100#64, 100#64] ++
  bytesOf (t := i32) [0#32, 0#32] ++
  bytes64 [0#64, 0#64, 0#64, hooksPtr, 1024#64]

@[expose] def sfuWitEnvBytes : List UInt8 :=
  bytes64 [0#64, 0#64, 0#64, 0#64] ++
  bytesOf (t := i32) [0#32, 0#32] ++
  bytes64 [0#64, 0#64, 0#64]

@[expose] def sfuWitHooksBytes : List UInt8 :=
  bytes64 [0x90000#64, 0#64] ++
  bytesOf (t := i32) [0#32, 1#32] ++
  bytes64 [0#64, 0#64, 0#64]

/-- Concrete `2,000`-byte finite memory for Plain mode (`hooks = 0#64`). -/
@[expose] def sfuWitMemPlain : Mem 64 :=
  (sfuWitRtBytes ++ sfuWitStBytes ++ sfuWitTcBytes 0#64 ++ sfuWitEnvBytes).At sfuWitRt

/-- Concrete `2,048`-byte finite memory for Live Mode-V (`hooks = 0x107D0#64`, `cb = 0x90000#64`,
`wpMode = 1#32`). -/
@[expose] def sfuWitMemModeV : Mem 64 :=
  (sfuWitRtBytes ++ sfuWitStBytes ++ sfuWitTcBytes sfuWitHooks ++ sfuWitEnvBytes ++
    sfuWitHooksBytes).At sfuWitRt

/-- Unified config for Plain mode (`hooks = 0#64`) on `VEnv.empty` / `lkEnvEmpty`. -/
@[expose] def sfuWitCfgPlain (bud : VBudget)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) :
    SfUnifiedTcCfg (fun k => k ≤ 8) bud VEnv.empty oc lkEnvEmpty (fun _ => 0) (fun _ => True) where
  base :=
    { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
      envVer := 0#64, defSafety := 0#32, hooks := 0#64, natMax := 1024#64, M := 16
      rtNe := by decide, tc8Ne := by decide }
  R_env := fun _ => 0
  envPNe := by decide

/-- Unified config for Live Mode-V (`hooks = 0x107D0#64`) on `VEnv.empty` / `lkEnvEmpty`. -/
@[expose] def sfuWitCfgModeV (bud : VBudget)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) :
    SfUnifiedTcCfg (fun k => k ≤ 8) bud VEnv.empty oc lkEnvEmpty (fun _ => 0) (fun _ => True) where
  base :=
    { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
      envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
      rtNe := by decide, tc8Ne := by decide }
  R_env := fun _ => 0
  envPNe := by decide

end

/-! ## 2. Private Block-Satisfiability Proofs -/

private theorem sfuWitRtBytes_len : sfuWitRtBytes.length = 1600 := by
  simp [sfuWitRtBytes, bytes64_length, mheapMaxRegions]

private theorem sfuWitStBytes_len : sfuWitStBytes.length = 216 := by
  simp [sfuWitStBytes, bytes64_length]

private theorem sfuWitTcBytes_len (h : BitVec 64) : (sfuWitTcBytes h).length = 120 := by
  simp [sfuWitTcBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]

private theorem sfuWitEnvBytes_len : sfuWitEnvBytes.length = 64 := by
  simp [sfuWitEnvBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]

private theorem sfuWitHooksBytes_len : sfuWitHooksBytes.length = 48 := by
  simp [sfuWitHooksBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]

private theorem sfuWitRt_ok :
    LkTwoZoneExtInv sfuWitRt LkHeapMap.empty LkPersistMap.empty AllocMap.empty
      (sfuWitRtBytes.At sfuWitRt) := by
  have h1 := array64_2_cells sfuWitRt 0#64 0#64
  have h2 := array64_bytes (sfuWitRt + 16#64) (List.replicate mheapMaxRegions 0#64) (by decide)
  have h3 := array64_bytes (sfuWitRt + 528#64) (List.replicate mheapMaxRegions 0#64) (by decide)
  have h4 := array64_bytes (sfuWitRt + 1040#64) (List.replicate mheapMaxRegions 0#64) (by decide)
  have h5 := array64_6_cells (sfuWitRt + 1552#64) 0#64 0#64 0#64 0#64 0#64 0#64
  have h45 := at_append_sep_eq (n1 := 512) (n2 := 48)
    (by simp [bytes64_length, mheapMaxRegions]) (by simp [bytes64_length])
    (by decide) (by decide) h4 h5
  have h345 := at_append_sep_eq (n1 := 512) (n2 := 560)
    (by simp [bytes64_length, mheapMaxRegions]) (by simp [bytes64_length, mheapMaxRegions])
    (by decide) (by decide) h3 h45
  have h2345 := at_append_sep_eq (n1 := 512) (n2 := 1072)
    (by simp [bytes64_length, mheapMaxRegions]) (by simp [bytes64_length, mheapMaxRegions])
    (by decide) (by decide) h2 h345
  have hAll := at_append_sep_eq (n1 := 16) (n2 := 1584)
    (by simp [bytes64_length]) (by simp [bytes64_length, mheapMaxRegions])
    (by decide) (by decide) h1 h2345
  let st0 : MultiHeapState :=
    { regs := [], active := 0
      heaps := List.replicate mheapMaxRegions 0#64
      bases := List.replicate mheapMaxRegions 0#64
      ends := List.replicate mheapMaxRegions 0#64 }
  have hWf0 : st0.Wf :=
    ⟨by decide, by simp [st0], by simp [st0], by simp [st0], fun _ => rfl,
     fun h => by simp [st0] at h, fun _ _ hi => by simp [st0] at hi,
     fun _ hi => by simp [st0] at hi⟩
  have hMH : (MultiHeapInv sfuWitRt [] AllocMap.empty ⋆
      lkRtMetaMem sfuWitRt { delStack := 0#64, delLen := 0, delCap := 0,
                             liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 } ⋆ emp)
      (sfuWitRtBytes.At sfuWitRt) := by
    have hCore : (mheapMem sfuWitRt st0 ⋆
        lkRtMetaMem sfuWitRt { delStack := 0#64, delLen := 0, delCap := 0,
                               liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 })
        (sfuWitRtBytes.At sfuWitRt) := by
      unfold mheapMem lkRtMetaMem; dsimp only [st0, regionsMem]
      rw [sep_emp]; dsimp only [sfuWitRtBytes]; simp only [List.append_assoc]; fperm hAll
    rw [sep_emp]
    exact sep_mono (fun _ hm => ⟨st0, hWf0, rfl, rfl, hm⟩) hCore
  have htz := lkRtInit_to_twoZone hMH
  rw [sep_emp] at htz
  have hext := lkTwoZoneInv_to_extEmpty (F := emp) (by rw [sep_emp]; exact htz)
  rw [sep_emp] at hext; exact hext

private theorem sfuWitSt_ok :
    (cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
     cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
     sfuWitEmptyCaches.mem sfuWitSt ⋆
     cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64))
      (sfuWitStBytes.At sfuWitSt) := by
  have h0 := array64_3_cells sfuWitSt sfuWitRt 0#64 sfuWitEnvP
  have hReg : region (sfuWitSt + 24#64) 16 ((bytes64 [0#64, 0#64]).At (sfuWitSt + 24#64)) := by
    have h := array64_bytes (sfuWitSt + 24#64) [0#64, 0#64] (by decide)
    exact array64_to_region (by decide) h
  have mkMap : ∀ p : BitVec 64, sfuWitEmptyMap.mem p ((bytes64 [0#64, 0#64, 0#64]).At p) :=
    fun p => by
      unfold SfMapState.mem sfuWitEmptyMap lkExprMapHdrMem lkExprMapBufFoot
      simp only [↓reduceIte, sep_emp]; exact array64_3_cells p 0#64 0#64 0#64
  have mkPset : ∀ p : BitVec 64, sfuWitEmptyPset.mem p ((bytes64 [0#64, 0#64, 0#64]).At p) :=
    fun p => by
      unfold SfPsetState.mem sfuWitEmptyPset lkExprPsetHdrMem lkExprPsetBufFoot
      simp only [↓reduceIte, sep_emp]; exact array64_3_cells p 0#64 0#64 0#64
  have hVer : cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64)
      ((bytes64 [lkTcEnvVerTag sfuWitEnvP 0#64]).At (sfuWitSt + 208#64)) := by
    have h := array64_bytes (sfuWitSt + 208#64) [lkTcEnvVerTag sfuWitEnvP 0#64] (by decide)
    rw [array64_cons, array64_nil, sep_emp] at h; exact h
  have r8 := at_append_sep_eq (n1 := 24) (n2 := 8) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) (mkPset (sfuWitSt + 184#64)) hVer
  have r7 := at_append_sep_eq (n1 := 24) (n2 := 32) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) (mkPset (sfuWitSt + 160#64)) r8
  have r6 := at_append_sep_eq (n1 := 24) (n2 := 56) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 136#64)) r7
  have r5 := at_append_sep_eq (n1 := 24) (n2 := 80) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 112#64)) r6
  have r4 := at_append_sep_eq (n1 := 24) (n2 := 104) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 88#64)) r5
  have r3 := at_append_sep_eq (n1 := 24) (n2 := 128) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 64#64)) r4
  have r2 := at_append_sep_eq (n1 := 24) (n2 := 152) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 40#64)) r3
  have r1 := at_append_sep_eq (n1 := 16) (n2 := 176) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) hReg r2
  have r0 := at_append_sep_eq (n1 := 24) (n2 := 192) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by decide) h0 r1
  unfold SfTcCaches.mem sfuWitEmptyCaches; dsimp only [sfuWitStBytes]
  simp only [List.append_assoc]; fperm r0

private theorem sfuWitTc_ok (hooksPtr : BitVec 64) :
    lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
      0#32 0#32 0#64 0#64 0#64 hooksPtr 1024#64 ((sfuWitTcBytes hooksPtr).At sfuWitTc) := by
  have h1 := array64_4_cells sfuWitTc sfuWitSt 1#64 0#64 0#64
  have h2 := i32_pair_at_w (sfuWitTc + 32#64) 0#32 0#32
  have h3 := array64_4_cells (sfuWitTc + 40#64) 1#64 0#64 100#64 100#64
  have h4 := i32_pair_at_w (sfuWitTc + 72#64) 0#32 0#32
  have h5 := array64_5_cells (sfuWitTc + 80#64) 0#64 0#64 0#64 hooksPtr 1024#64
  have s4 := at_append_sep_eq (n1 := 8) (n2 := 40)
    (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length])
    (by decide) (by decide) h4 h5
  have s3 := at_append_sep_eq (n1 := 32) (n2 := 48)
    (by simp [bytes64_length]) (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by decide) h3 s4
  have s2 := at_append_sep_eq (n1 := 8) (n2 := 80)
    (by simp [bytesOf_length, Ty.bytes, Ty.size])
    (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by decide) h2 s3
  have s1 := at_append_sep_eq (n1 := 32) (n2 := 88)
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

private theorem sfuWitEnv_ok :
    lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty
      (sfuWitEnvBytes.At sfuWitEnvP) := by
  have h1 := array64_4_cells sfuWitEnvP 0#64 0#64 0#64 0#64
  have h2 := i32_pair_at_w (sfuWitEnvP + 32#64) 0#32 0#32
  have h3 := array64_3_cells (sfuWitEnvP + 40#64) 0#64 0#64 0#64
  have s2 := at_append_sep_eq (n1 := 8) (n2 := 24)
    (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length])
    (by decide) (by decide) h2 h3
  have s1 := at_append_sep_eq (n1 := 32) (n2 := 32)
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

private theorem sfuWitHooks_ok :
    lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64
      (sfuWitHooksBytes.At sfuWitHooks) := by
  have h1 := array64_2_cells sfuWitHooks 0x90000#64 0#64
  have h2 := i32_pair_at_w (sfuWitHooks + 16#64) 0#32 1#32
  have h3 := array64_3_cells (sfuWitHooks + 24#64) 0#64 0#64 0#64
  have s2 := at_append_sep_eq (n1 := 8) (n2 := 24)
    (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length])
    (by decide) (by decide) h2 h3
  have s1 := at_append_sep_eq (n1 := 16) (n2 := 32)
    (by simp [bytes64_length]) (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by decide) h1 s2
  have e1 : sfuWitHooks + 16#64 + 4#64 = sfuWitHooks + 20#64 := by decide
  have e2 : sfuWitHooks + 24#64 + 8#64 = sfuWitHooks + 32#64 := by decide
  have e3 : sfuWitHooks + 24#64 + 16#64 = sfuWitHooks + 40#64 := by decide
  rw [e1, e2, e3] at s1
  unfold lkAccelHooksMem; dsimp only [sfuWitHooksBytes]; simp only [List.append_assoc]; fperm s1

private theorem sfuWitCaches_wf {bud oc} :
    SfUnifiedCachesWf (fun k => k ≤ 8) bud VEnv.empty oc lkEnvEmpty [] (fun _ => 0)
      SfFVarStore.empty LkHeapMap.empty (fun _ => 0) sfuWitEmptyCaches := by
  have hM : sfuWitEmptyMap.Wf := ⟨Nat.zero_le _, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl,
    fun h => absurd rfl h⟩
  have hP : sfuWitEmptyPset.Wf := ⟨Nat.zero_le _, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl,
    fun h => absurd rfl h⟩
  refine ⟨hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
    hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
    hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
    hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
    hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
    hP, (fun _ h _ => by cases h), (fun _ h _ => by cases h),
    hP, (fun _ h _ => by cases h), (fun _ h _ => by cases h)⟩

private theorem sfuWitCore_invs :
    let dyn : SfTcDyn :=
      { head := 1#64, numIdx := 0#64, er := 0#32, lpP := 1#64, recD := 0#64, maxRecD := 100#64
        fl := 100#64, err := 0#32, pad := 0#32, d1 := 0#64, d2 := 0#64, dn := 0#64 }
    (∀ p, sfuWitEmptyCaches.bufLive p = none ∨ AllocMap.empty p = none) ∧
    LkHeapWf LkHeapMap.empty ∧ LkHeapNoDanglingH LkHeapMap.empty ∧
    LkHeapTcWf 16 LkHeapMap.empty ∧ LkHeapMpzWf LkHeapMap.empty ∧
    LkHeapMpzBoundWf LkHeapMap.empty ∧
    (∀ p o, LkHeapMap.empty p = some o → LkObjCsSzWf o) ∧
    LkRcInv LkHeapMap.empty (fun p => (rcUnit dyn.head p + sfTcCachesMapRc sfuWitEmptyCaches p +
      0) + rcFull (fun _ => 0) (fun _ => 0) p) ∧
    (∀ p, rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc sfuWitEmptyCaches q + 0) +
      rcFull (fun _ => 0) (fun _ => 0) q) p → LkLiveObjAtH LkHeapMap.empty p) := by
  refine ⟨fun _ => Or.inr rfl,
    fun _ _ h => by simp [LkHeapMap.empty] at h,
    fun _ _ h => by simp [LkHeapMap.empty] at h,
    ⟨fun _ _ _ _ _ _ _ h => by simp [LkHeapMap.empty] at h,
     fun _ _ h => by simp [LkHeapMap.empty] at h,
     fun _ e he => by
       obtain ⟨_, h⟩ := UnivTcWhnfDeepWpBase.liveExprIn_heap_some he
       simp [LkHeapMap.empty] at h⟩,
    fun _ _ _ _ _ _ _ h => by simp [LkHeapMap.empty] at h,
    fun _ _ _ _ _ _ _ h => by simp [LkHeapMap.empty] at h,
    fun _ _ h => by simp [LkHeapMap.empty] at h,
    ⟨[], List.nodup_nil, fun _ => by simp [LkHeapMap.empty],
     fun _ _ h => by simp [LkHeapMap.empty] at h⟩,
    fun p hp => by
      unfold rcSupp rcUnit sfTcCachesMapRc sfMapSlotRc rcFull at hp
      simp only [sfuWitEmptyCaches, sfuWitEmptyMap] at hp
      by_cases hp1 : p = 1#64
      · subst hp1; exact Or.inr (Or.inl (by decide))
      · rw [ite_eq_right hp1] at hp; omega⟩

public section

/-! ## 3. Unconditional (`0`-Hypothesis) Finite-`Mem 64` Non-Vacuity & Execution Witnesses -/

/-- **Concrete Positive Finite-`Mem 64` Witness (Plain Mode, `hooks = 0#64`, `0` hypotheses!)**:
`sfuWitMemPlain` (`2,000` bytes) satisfies `SfUnifiedTcInvAt` under `sfUnifiedCicMeta_empty` and
`sfMissCodeSpecEnv`! -/
theorem sfuWit_plain_inv :
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop),
      SfUnifiedCicMeta (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty ∧
      SfUnifiedTcInvAt (sfuWitCfgPlain budC oc) sfMissCodeSpecEnv SfFVarStore.empty
        LkHeapMap.empty (fun _ => 0, AllocMap.empty, emp) .empty [] 100 sfuWitMemPlain := by
  obtain ⟨budC, oc, hMeta⟩ := sfUnifiedCicMeta_empty
  have h34 := at_append_sep_eq (n1 := 120) (n2 := 64) (sfuWitTcBytes_len 0#64) sfuWitEnvBytes_len
    (by decide) (by decide) (sfuWitTc_ok 0#64) sfuWitEnv_ok
  have h234 := at_append_sep_eq (n1 := 216) (n2 := 184) sfuWitStBytes_len
    (by rw [List.length_append, sfuWitTcBytes_len, sfuWitEnvBytes_len])
    (by decide) (by decide) sfuWitSt_ok h34
  have h1234 := at_append_sep_eq (n1 := 1600) (n2 := 400) sfuWitRtBytes_len
    (by rw [List.length_append, List.length_append, sfuWitStBytes_len, sfuWitTcBytes_len,
      sfuWitEnvBytes_len])
    (by decide) (by decide) sfuWitRt_ok h234
  have hbufEmp : allocMapUnion sfuWitEmptyCaches.bufLive AllocMap.empty = AllocMap.empty := by
    funext q; simp [allocMapUnion, sfuWitEmptyCaches, sfuWitEmptyMap, sfuWitEmptyPset,
      SfTcCaches.bufLive, AllocMap.empty]
  have hCore := sfuWitCore_invs
  refine ⟨budC, oc, hMeta, lkExtFramed_empty emp,
    ⟨1#64, 0#64, 0#32, 1#64, 0#64, 100#64, 100#64, 0#32, 0#32, 0#64, 0#64, 0#64⟩,
    sfuWitEmptyCaches, fun _ => 0, hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2.1,
    hCore.2.2.2.2.1, hCore.2.2.2.2.2.1, hCore.2.2.2.2.2.2.1, hCore.2.2.2.2.2.2.2.1,
    hCore.2.2.2.2.2.2.2.2, sfuWitCaches_wf, by decide, sfCtxCompatCastB_empty, trivial,
    rfl, rfl, Or.inl rfl, ?_⟩
  rw [hbufEmp, sep_emp]
  have hWithH : (SfUnifiedHooksMem (sfuWitCfgPlain budC oc) sfMissCodeSpecEnv ⋆
      (LkTwoZoneExtInv sfuWitRt LkHeapMap.empty LkPersistMap.empty AllocMap.empty ⋆
       lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
         0#32 0#32 0#64 0#64 0#64 0#64 1024#64 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
       sfuWitEmptyCaches.mem sfuWitSt ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty))
      sfuWitMemPlain :=
    sep_mono (fun _ h => Or.inl ⟨rfl, h⟩)
      (by rw [emp_sep]; unfold sfuWitMemPlain; simp only [List.append_assoc]; fperm h1234 :
        (emp ⋆ _) sfuWitMemPlain)
  dsimp only [sfuWitCfgPlain]; fperm hWithH

private theorem sfuWit_modeV_inv_full :
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop),
      SfUnifiedCicMeta (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty ∧
      SfUnifiedTcInvAt (sfuWitCfgModeV budC oc) sfMissCodeSpecEnv SfFVarStore.empty
        LkHeapMap.empty (fun _ => 0, AllocMap.empty, emp) .empty [] 100 sfuWitMemModeV ∧
      (∃ uCfg : LkUnivTcCfg,
        uCfg.rt = sfuWitRt ∧ uCfg.st = sfuWitSt ∧ uCfg.tc = sfuWitTc ∧ uCfg.envP = sfuWitEnvP ∧
        lkUnivTcZoneInv uCfg LkHeapMap.empty .empty [] 100 sfuWitMemModeV) := by
  obtain ⟨budC, oc, hMeta⟩ := sfUnifiedCicMeta_empty
  have h45 := at_append_sep_eq (n1 := 64) (n2 := 48) sfuWitEnvBytes_len sfuWitHooksBytes_len
    (by decide) (by decide) sfuWitEnv_ok sfuWitHooks_ok
  have h345 := at_append_sep_eq (n1 := 120) (n2 := 112) (sfuWitTcBytes_len sfuWitHooks)
    (by rw [List.length_append, sfuWitEnvBytes_len, sfuWitHooksBytes_len])
    (by decide) (by decide) (sfuWitTc_ok sfuWitHooks) h45
  have h2345 := at_append_sep_eq (n1 := 216) (n2 := 232) sfuWitStBytes_len
    (by rw [List.length_append, List.length_append, sfuWitTcBytes_len, sfuWitEnvBytes_len,
      sfuWitHooksBytes_len])
    (by decide) (by decide) sfuWitSt_ok h345
  have h12345 := at_append_sep_eq (n1 := 1600) (n2 := 448) sfuWitRtBytes_len
    (by rw [List.length_append, List.length_append, List.length_append, sfuWitStBytes_len,
      sfuWitTcBytes_len, sfuWitEnvBytes_len, sfuWitHooksBytes_len])
    (by decide) (by decide) sfuWitRt_ok h2345
  have hbufEmp : allocMapUnion sfuWitEmptyCaches.bufLive AllocMap.empty = AllocMap.empty := by
    funext q; simp [allocMapUnion, sfuWitEmptyCaches, sfuWitEmptyMap, sfuWitEmptyPset,
      SfTcCaches.bufLive, AllocMap.empty]
  have hHooksNe : (sfuWitCfgModeV budC oc).base.hooks ≠ 0#64 := show sfuWitHooks ≠ 0#64 by decide
  have hSound := sfUnifiedModeVAccelSound_miss_witness (sfuWitCfgModeV budC oc) hHooksNe
  have hCore := sfuWitCore_invs
  let cfg := sfuWitCfgModeV budC oc
  let dyn : SfTcDyn :=
    ⟨1#64, 0#64, 0#32, 1#64, 0#64, 100#64, 100#64, 0#32, 0#32, 0#64, 0#64, 0#64⟩
  have hMem : (LkTwoZoneExtInv cfg.base.rt LkHeapMap.empty LkPersistMap.empty
        (allocMapUnion sfuWitEmptyCaches.bufLive AllocMap.empty) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
       sfuWitEmptyCaches.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov LkHeapMap.empty cfg.R_env cfg.base.envP cfg.base.envVer lkEnvEmpty ⋆
       SfUnifiedHooksMem cfg sfMissCodeSpecEnv ⋆ emp) sfuWitMemModeV := by
    rw [hbufEmp, sep_emp]
    have hWithH := sep_mono (P' := SfUnifiedHooksMem cfg sfMissCodeSpecEnv)
      (fun _ hx => Or.inr ⟨hHooksNe, 0x90000#64, 0#64, 0#32, 1#32, 0#64, 0#64, 0#64, hx, hSound⟩)
      (by unfold sfuWitMemModeV; simp only [List.append_assoc]; fperm h12345 :
        (lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ _) sfuWitMemModeV)
    dsimp only [cfg, sfuWitCfgModeV, dyn]; fperm hWithH
  have hInv : SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty
      LkHeapMap.empty (fun _ => 0, AllocMap.empty, emp) .empty [] 100 sfuWitMemModeV :=
    ⟨lkExtFramed_empty emp, dyn, sfuWitEmptyCaches, fun _ => 0, hCore.1, hCore.2.1, hCore.2.2.1,
      hCore.2.2.2.1, hCore.2.2.2.2.1, hCore.2.2.2.2.2.1, hCore.2.2.2.2.2.2.1,
      hCore.2.2.2.2.2.2.2.1, hCore.2.2.2.2.2.2.2.2, sfuWitCaches_wf, by decide,
      sfCtxCompatCastB_empty, trivial, rfl, rfl, Or.inl rfl, hMem⟩
  have hZone : ∃ uCfg : LkUnivTcCfg,
      uCfg.rt = sfuWitRt ∧ uCfg.st = sfuWitSt ∧ uCfg.tc = sfuWitTc ∧ uCfg.envP = sfuWitEnvP ∧
      lkUnivTcZoneInv uCfg LkHeapMap.empty .empty [] 100 sfuWitMemModeV := by
    obtain ⟨uCfg, hrt, _, hst, htc, henvP, _, _, _, hZ⟩ :=
      sfUnifiedTcInvAt_to_univTcZoneInv (cfg := cfg) (Ψ := sfMissCodeSpecEnv)
        (Δ := .empty) (k := 100) VEnv.CtxWF.nil
        ⟨dyn, sfuWitEmptyCaches, fun _ => 0, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
         hCore.2.2.2.1, hCore.2.2.2.2.2.2.1, sfuWitCaches_wf, by decide, rfl, rfl, hMem⟩
    exact ⟨uCfg, hrt, hst, htc, henvP, hZ⟩
  exact ⟨budC, oc, hMeta, hInv, hZone⟩

/-- **Concrete Positive Finite-`Mem 64` Witness (Live Mode-V, `hooks = 0x107D0#64`, `0` hyps!)**:
`sfuWitMemModeV` (`2,048` explicit bytes) satisfies `SfUnifiedTcInvAt` with live Mode-V
`SfUnifiedHooksMem` backed by `sfUnifiedModeVAccelSound_miss_witness`! -/
theorem sfuWit_modeV_inv :
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop),
      SfUnifiedCicMeta (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty ∧
      SfUnifiedTcInvAt (sfuWitCfgModeV budC oc) sfMissCodeSpecEnv SfFVarStore.empty
        LkHeapMap.empty (fun _ => 0, AllocMap.empty, emp) .empty [] 100 sfuWitMemModeV :=
  let ⟨budC, oc, hMeta, hInv, _⟩ := sfuWit_modeV_inv_full
  ⟨budC, oc, hMeta, hInv⟩

/-- **End-to-End Concrete Zero-Mock Execution Witness (`sfuWit_concrete_compiled_execution`)**:
on the concrete `2,048`-byte finite `sfuWitMemModeV : Mem 64` and the closed `801`-fn compiled
environment `Γ := sfUnifiedCompiledEnv sfMissCodeSpecEnv` (backed by `sfUnifiedCompiledEnv_sound`,
ZERO mocks, ZERO externs!), concretely fires `9` real compiled operations (`lk_env_is_quot_init`,
`lk_sf_env_is_quot_init`, `lk_tc_sync_env`, `lk_tc_check_level`, `lk_level_normalizes_to_zero`,
`lk_expr_mk_sort`, `lk_dec`, `lk_tc_set_err`, `lk_box`) and `sfUnifiedTcInvAt_to_univTcZoneInv`
(`SF-2a1` unification) on the exact same memory! -/
theorem sfuWit_concrete_compiled_execution :
    let Γ := sfUnifiedCompiledEnv sfMissCodeSpecEnv
    (∀ nm as bs xs m Q X, Γ nm as bs xs m Q X →
      ∃ f ∈ sfLowerCompiledMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd RoState.empty Γ sfMissCodeSpecEnv f.body (has ▸ xs) m
          (fun r m' => Q (hrs ▸ r) m') X) ∧
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop),
      let cfg := sfuWitCfgModeV budC oc
      SfUnifiedTcLowerCicBundle cfg sfMissCodeSpecEnv Γ ∧
      Γ "lk_env_is_quot_init" [i64] [i32] (sfuWitEnvP, ()) sfuWitMemModeV
        (fun (qi, ()) m' => qi = 0#32 ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty LkHeapMap.empty
            (fun _ => 0, AllocMap.empty, emp) .empty [] 100 m')
        (fun _ _ _ _ => False) ∧
      Γ "lk_sf_env_is_quot_init" [i64] [i32] (sfuWitEnvP, ()) sfuWitMemModeV
        (fun (qi, ()) m' => qi = 0#32 ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty LkHeapMap.empty
            (fun _ => 0, AllocMap.empty, emp) .empty [] 100 m')
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_sync_env" [i64] [] (sfuWitTc, ()) sfuWitMemModeV
        (fun () m' => SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty LkHeapMap.empty
          (fun _ => 0, AllocMap.empty, emp) .empty [] 100 m')
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_check_level" [i64, i64] [i32] (sfuWitTc, 1#64, ()) sfuWitMemModeV
        (fun (r, ()) m' => ∃ H', LkHeapMap.empty ⊆_heap H' ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H'
            (fun _ => 0, AllocMap.empty, emp) .empty [] 100 m' ∧
          (r ≠ 0#32 → ∃ u', lkLevelToVLevel [] .zero = some u'))
        (fun _ _ _ _ => False) ∧
      Γ "lk_level_normalizes_to_zero" [i64, i64] [i32] (sfuWitRt, 1#64, ()) sfuWitMemModeV
        (fun (r, ()) m' => SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty LkHeapMap.empty
          (fun _ => 0, AllocMap.empty, emp) .empty [] 100 m' ∧
          (r ≠ 2#32 → r ≠ 0#32 → ∀ u', lkLevelToVLevel [] .zero = some u' → u'.IsZero))
        (fun _ _ _ _ => False) ∧
      Γ "lk_expr_mk_sort" [i64, i64] [i64] (sfuWitRt, 1#64, ()) sfuWitMemModeV
        (fun (r, ()) m' => ∃ H',
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H'
            (if r = 0#64 then fun _ => 0 else rcAdd1 (fun _ => 0) r, AllocMap.empty, emp)
            .empty [] 100 m' ∧
          (r ≠ 0#64 → LiveExprIn H' r (.sort .zero)))
        (fun _ _ _ _ => False) ∧
      Γ "lk_dec" [i64, i64] [i32] (sfuWitRt, 1#64, ()) sfuWitMemModeV
        (fun _ m' => SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty LkHeapMap.empty
          (fun _ => 0, AllocMap.empty, emp) .empty [] 100 m')
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (sfuWitTc, 15#32, 0#64, 0#64, 0#64, ())
        sfuWitMemModeV
        (fun () m' => ∃ H', LkHeapMap.empty ⊆_heap H' ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H'
            (fun _ => 0, AllocMap.empty, emp) .empty [] 100 m')
        (fun _ _ _ _ => False) ∧
      Γ "lk_box" [i64] [i64] (42#64, ()) sfuWitMemModeV
        (fun (r, ()) m' => r = lkBox 42#64 ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty LkHeapMap.empty
            (fun _ => 0, AllocMap.empty, emp) .empty [] 100 m')
        (fun _ _ _ _ => False) ∧
      (∃ uCfg : LkUnivTcCfg,
        uCfg.rt = sfuWitRt ∧ uCfg.st = sfuWitSt ∧ uCfg.tc = sfuWitTc ∧ uCfg.envP = sfuWitEnvP ∧
        lkUnivTcZoneInv uCfg LkHeapMap.empty .empty [] 100 sfuWitMemModeV) := by
  refine ⟨sfUnifiedCompiledEnv_sound RoState.empty sfMissCodeSpecEnv sfMissCodeSpecEnv_mono, ?_⟩
  obtain ⟨budC, oc, hMeta, hInv, hZone⟩ := sfuWit_modeV_inv_full
  let cfg := sfuWitCfgModeV budC oc
  have hB : SfUnifiedTcLowerCicBundle cfg sfMissCodeSpecEnv
      (sfUnifiedCompiledEnv sfMissCodeSpecEnv) := sfUnifiedTcLowerCicBundle_compiled hMeta
  have hEnvCell : ∃ R4, (cell64 (cfg.base.st + 16#64) sfuWitEnvP ⋆ R4) sfuWitMemModeV := by
    rcases hInv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    exact ⟨_, by fperm hmem⟩
  have hQuot := hB.isQuotInit_ok
    (Q := fun (qi, ()) m' => qi = 0#32 ∧
      SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty LkHeapMap.empty
        (fun _ => 0, AllocMap.empty, emp) .empty [] 100 m')
    hInv hEnvCell (fun qi m' hm' hqi =>
      ⟨Classical.byContradiction fun hne => by
        have h := hqi hne; simp [lkEnvEmpty] at h, hm'⟩)
  have hZeroLvl : LiveLevelIn LkHeapMap.empty 1#64 .zero := rfl
  have hInvAdd1 : SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty LkHeapMap.empty
      (rcAdd1 (fun _ => 0) 1#64, AllocMap.empty, emp) .empty [] 100 sfuWitMemModeV := by
    rcases hInv with ⟨hFr, dyn, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, hrc, hRl, hcs, hfl, hc,
      hndV, hch, hlp, hrlp, hmem⟩
    have hrc' : LkRcInv LkHeapMap.empty (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p +
        R_pin p) + rcFull cfg.R_env (rcAdd1 (fun _ => 0) 1#64) p) := by
      obtain ⟨addrs, hacc⟩ := hrc
      exact ⟨addrs, hacc.1, hacc.2.1, fun _ _ h => by simp [LkHeapMap.empty] at h⟩
    have hRl' : ∀ p, rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull cfg.R_env (rcAdd1 (fun _ => 0) 1#64) q) p → LkLiveObjAtH LkHeapMap.empty p := by
      intro p hp; by_cases hp1 : p = 1#64
      · subst hp1; exact Or.inr (Or.inl (by decide))
      · exact hRl p (by unfold rcSupp rcFull rcAdd1 at hp; unfold rcSupp rcFull
                        dsimp only at hp ⊢; rw [ite_eq_right hp1] at hp; omega)
    exact ⟨hFr, dyn, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, hrc', hRl', hcs, hfl, hc, hndV,
      hch, hlp, hrlp, hmem⟩
  exact ⟨budC, oc, hB, hQuot.1, hQuot.2,
    hB.syncEnv_ok hInv (fun _ hm' => hm'),
    hB.checkLevel_ok hInv hZeroLvl (fun r H' m' hle hm' hr => ⟨H', hle, hm', hr⟩),
    hB.normZero_ok hInv hZeroLvl (fun r m' hm' hr => ⟨hm', hr⟩),
    hB.exprMkSort_ok hInvAdd1 hZeroLvl
      (by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth])
      (fun r H' m' _ hm' hr => ⟨H', hm', fun hne => (hr hne).2⟩),
    hB.dec_scalar_ok hInv (fun _ _ hm' => hm'),
    hB.setErr_ok hInv (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (fun H' m' hle hm' => ⟨H', hle, hm'⟩),
    hB.box_ok hInv (fun r m' hm' hr => ⟨hr, hm'⟩),
    hZone⟩

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfuWitRt
#assert_std3 sfuWitSt
#assert_std3 sfuWitTc
#assert_std3 sfuWitEnvP
#assert_std3 sfuWitHooks
#assert_std3 sfuWitEmptyMap
#assert_std3 sfuWitEmptyPset
#assert_std3 sfuWitEmptyCaches
#assert_std3 sfuWitRtBytes
#assert_std3 sfuWitStBytes
#assert_std3 sfuWitTcBytes
#assert_std3 sfuWitEnvBytes
#assert_std3 sfuWitHooksBytes
#assert_std3 sfuWitMemPlain
#assert_std3 sfuWitMemModeV
#assert_std3 sfuWitCfgPlain
#assert_std3 sfuWitCfgModeV
#assert_std3 sfuWit_plain_inv
#assert_std3 sfuWit_modeV_inv
#assert_std3 sfuWit_concrete_compiled_execution

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
