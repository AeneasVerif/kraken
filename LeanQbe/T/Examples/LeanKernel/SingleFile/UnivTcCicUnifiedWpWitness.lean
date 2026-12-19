/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpUnfold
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
    hP, (fun _ h => by cases h), (fun _ h _ => by cases h), (fun _ h _ => by cases h),
    hP, (fun _ h => by cases h), (fun _ h _ => by cases h), (fun _ h _ => by cases h)⟩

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

/-! ## 4. Non-Empty-Heap Concrete Witness: `inv_lparams` & `unfoldDef` (`0` `hNoSyn`) -/

private theorem cell64_swap_with_preserve {a0 v0 v1 : BitVec 64} {R0 : Mem 64 → Prop}
    {m0 : Mem 64} (h0 : (cell64 a0 v0 ⋆ R0) m0) :
    ∃ m1 : Mem 64, (cell64 a0 v1 ⋆ R0) m1 ∧
      ∀ (a v : BitVec 64), (∃ Ra, (cell64 a v ⋆ Ra) m0) →
        (∀ i j : Nat, i < 8 → j < 8 → a + BitVec.ofNat 64 i ≠ a0 + BitVec.ofNat 64 j) →
        ∃ Rb, (cell64 a v ⋆ Rb) m1 := by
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
  refine ⟨mA1 ∪ mB, sep_iff.mpr ⟨mA1, mB, rfl, hdisj, rfl, hB⟩, fun a v ⟨Ra, hRa⟩ hne => ?_⟩
  obtain ⟨mC, mD, huC, hdC, hC, _⟩ := sep_iff.mp hRa
  have hC' : mC = (Int.toBytes 8 v.toInt).At a := hC.symm
  have hCnotA : ∀ k, k ∈ mC → k ∉ mA := fun k hkC hkA => by
    rw [hC'] at hkC; rw [hA'] at hkA
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ a k).mp hkC
    obtain ⟨j, hj, heq⟩ := (mem_At_iff _ a0 _).mp hkA
    rw [Int.toBytes_length] at hi hj
    exact hne i j hi hj heq
  have hCsubB : ∀ k, k ∈ mC → mB[k]? = mC[k]? := fun k hkC => by
    have heq : (mA ∪ mB)[k]? = (mC ∪ mD)[k]? := congrArg (·[k]?) huC.symm
    rw [Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_union] at heq
    have hAn : mA[k]? = none := Std.ExtHashMap.getElem?_eq_none (hCnotA k hkC)
    have hDn : mD[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hkD =>
      (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdC k)
        (Std.ExtHashMap.mem_inter_iff.mpr ⟨hkC, hkD⟩)
    rw [hAn, hDn] at heq; simpa using heq
  let mRest := mB.filter (fun k _ => !(k ∈ mC))
  have hCdisjR : mC ∩ mRest = ∅ := by
    apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k hk
    have hki := Std.ExtHashMap.mem_inter_iff.mp hk
    have hf := (Std.ExtHashMap.mem_filter.mp hki.2).2; simp [hki.1] at hf
  have hCdisjA1 : mC ∩ mA1 = ∅ := by
    apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k hk
    have hki := Std.ExtHashMap.mem_inter_iff.mp hk
    have hkB : k ∈ mB := by
      have h1 := hCsubB k hki.1
      cases hc : mC[k]? with
      | none => exact absurd (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hki.1) (by simp [hc])
      | some b => rw [hc] at h1; exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [h1])
    exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdisj k)
      (Std.ExtHashMap.mem_inter_iff.mpr ⟨hki.2, hkB⟩)
  have hdisjAll : mC ∩ (mA1 ∪ mRest) = ∅ := by
    apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k hk
    have hki := Std.ExtHashMap.mem_inter_iff.mp hk
    rcases Std.ExtHashMap.mem_union_iff.mp hki.2 with h1 | h2
    · exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hCdisjA1 k)
        (Std.ExtHashMap.mem_inter_iff.mpr ⟨hki.1, h1⟩)
    · exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hCdisjR k)
        (Std.ExtHashMap.mem_inter_iff.mpr ⟨hki.1, h2⟩)
  have huAll : mC ∪ (mA1 ∪ mRest) = mA1 ∪ mB := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    rw [Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_union,
      Std.ExtHashMap.getElem?_union]
    by_cases hkC : k ∈ mC
    · have hA1n : mA1[k]? = none := Std.ExtHashMap.getElem?_eq_none fun h =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hCdisjA1 k)
          (Std.ExtHashMap.mem_inter_iff.mpr ⟨hkC, h⟩)
      have hRn : mRest[k]? = none := Std.ExtHashMap.getElem?_eq_none fun h => by
        have hf := (Std.ExtHashMap.mem_filter.mp h).2; simp [hkC] at hf
      rw [hA1n, hRn, hCsubB k hkC]; cases mC[k]? <;> rfl
    · have hCn : mC[k]? = none := Std.ExtHashMap.getElem?_eq_none hkC
      have hReq : mRest[k]? = mB[k]? := by
        by_cases hkB : k ∈ mB
        · simp only [mRest, Std.ExtHashMap.getElem?_filter,
            Std.ExtHashMap.getElem?_eq_some_getElem hkB, Std.ExtHashMap.getKey_eq, hkC]; rfl
        · rw [Std.ExtHashMap.getElem?_eq_none (fun h => hkB (Std.ExtHashMap.mem_filter.mp h).1),
            Std.ExtHashMap.getElem?_eq_none hkB]
      rw [hCn, hReq]; cases mB[k]? <;> cases mA1[k]? <;> rfl
  exact ⟨Eq (mA1 ∪ mRest), sep_iff.mpr ⟨mC, mA1 ∪ mRest, huAll, hdisjAll, hC, rfl⟩⟩

private theorem region_replace_w {a : BitVec 64} {n : Nat} {P F : Mem 64 → Prop} {m : Mem 64}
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

private theorem region_to_mheapSlot_w (mh : BitVec 64) {m : Mem 64}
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

private theorem mheap_run_step_w {fn : Fn} (hfn : fn ∈ c0MultiHeapMod.fns)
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

private theorem mem_c0Mheap_w {f : Fn} (hf : f ∈ c0_mheap_fns) : f ∈ c0MultiHeapMod.fns := by
  rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ hf

private theorem wit_add_and_alloc (regs : List RegionEntry) {live : AllocMap}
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
  obtain ⟨⟨_, ⟨⟩⟩, m1, hm1⟩ := mheap_run_step_w (fn := c0_mheap_add_region)
    (mem_c0Mheap_w (by simp [c0_mheap_fns]))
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
    mheap_run_step_w (fn := c0_mheap_malloc) (mem_c0Mheap_w (by simp [c0_mheap_fns]))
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
  have hlen' : regs'.length = regs.length + 1 := by
    have := hgeom.1; simp at this; omega
  have hmemR : ∀ r ∈ regs', (r.base = base ∧ r.cap = 33500) ∨
      ∃ r0 ∈ regs, r.base = r0.base ∧ r.cap = r0.cap := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi0 : i < (regs ++ [rNew]).length := by rw [← hgeom.1]; exact hi
    have hgi := hgeom.2 i hi0 hi
    have hmem0 := List.getElem_mem hi0
    rcases List.mem_append.mp hmem0 with hL | hR
    · exact Or.inr ⟨_, hL, hgi.2.1, hgi.2.2⟩
    · rw [List.mem_singleton] at hR
      exact Or.inl ⟨hgi.2.1.trans (by rw [hR]), hgi.2.2.trans (by rw [hR])⟩
  exact ⟨p, regs', m2, hp0, hpal, hpNs, hnone, hmemR, hlen', hm2⟩

private theorem wit_extract_4_blocks :
    ∃ (pStr pNm pLp pSort : BitVec 64) (regs : List RegionEntry) (m0 : Mem 64),
      pStr ≠ 0#64 ∧ pStr.toNat % 16 = 0 ∧ isTaggedScalar pStr = false ∧
      pNm ≠ 0#64 ∧ pNm.toNat % 16 = 0 ∧ isTaggedScalar pNm = false ∧ pNm ≠ pStr ∧
      pLp ≠ 0#64 ∧ pLp.toNat % 16 = 0 ∧ isTaggedScalar pLp = false ∧
      pLp ≠ pStr ∧ pLp ≠ pNm ∧
      pSort ≠ 0#64 ∧ pSort.toNat % 16 = 0 ∧ isTaggedScalar pSort = false ∧
      pSort ≠ pStr ∧ pSort ≠ pNm ∧ pSort ≠ pLp ∧
      let live4 := (((AllocMap.empty.insert pStr 48).insert pNm 32).insert pLp 32).insert pSort 32
      (MultiHeapInv sfuWitRt regs live4 ⋆ region pStr 48 ⋆ region pNm 32 ⋆ region pLp 32 ⋆
       region pSort 32 ⋆ region (sfuWitRt + 1552#64) 496) m0 := by
  let slab0 : Mem 64 := (List.replicate 0x60000 (0 : UInt8)).At 0#64
  have h0 : region 0#64 0x60000 slab0 := ⟨List.replicate 0x60000 0, List.length_replicate, rfl⟩
  rw [show (0x60000 : Nat) = 0x10000 + (1552 + (496 + (63488 + (33500 + (32036 +
      (33500 + (32036 + (33500 + (32036 + (33500 + 32036)))))))))) from rfl] at h0
  rw [region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide)] at h0
  have a1 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x10000 = sfuWitRt := by decide
  have a2 : sfuWitRt + BitVec.ofNat 64 1552 + BitVec.ofNat 64 496 + BitVec.ofNat 64 63488 =
      0x20000#64 := by decide
  have a3 : 0x20000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x30000#64 := by decide
  have a4 : 0x30000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x40000#64 := by decide
  have a5 : 0x40000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x50000#64 := by decide
  rw [a1, a2, a3, a4, a5] at h0
  let Rsl : Mem 64 → Prop :=
    region 0#64 0x10000 ⋆ region (sfuWitRt + 1552#64 + 496#64) 63488 ⋆
    region (0x20000#64 + 33500#64) 32036 ⋆ region (0x30000#64 + 33500#64) 32036 ⋆
    region (0x40000#64 + 33500#64) 32036 ⋆ region (0x50000#64 + 33500#64) 32036
  have hmInit0 : (mheapSlot sfuWitRt ⋆ (region (sfuWitRt + 1552#64) 496 ⋆
      region 0x20000#64 33500 ⋆ region 0x30000#64 33500 ⋆
      region 0x40000#64 33500 ⋆ region 0x50000#64 33500 ⋆ Rsl)) slab0 := by
    dsimp only [Rsl]; sep_frame h0; exact fun _ => region_to_mheapSlot_w sfuWitRt
  have hSat := c0MultiHeapEnv_sat.right
  obtain ⟨_, m1, hm1⟩ := mheap_run_step_w (fn := c0_mheap_init)
    (mem_c0Mheap_w (by simp [c0_mheap_fns]))
    (has_c0_mheap_init hSat (sfuWitRt, ()) slab0
      (fun () m1 => (MultiHeapInv sfuWitRt [] AllocMap.empty ⋆
        (region (sfuWitRt + 1552#64) 496 ⋆ region 0x20000#64 33500 ⋆
         region 0x30000#64 33500 ⋆ region 0x40000#64 33500 ⋆
         region 0x50000#64 33500 ⋆ Rsl)) m1) _ ⟨_, hmInit0, fun _ h => h⟩)
  obtain ⟨pStr, regs1, m2, hS0, hSal, hSns, _, hRm1, hRl1, hm2⟩ :=
    wit_add_and_alloc [] (base := 0x20000#64) (sz := 48#64)
      (F := region (sfuWitRt + 1552#64) 496 ⋆ region 0x30000#64 33500 ⋆
        region 0x40000#64 33500 ⋆ region 0x50000#64 33500 ⋆ Rsl)
      (by decide) (by decide) (by decide) (fun _ h => by cases h) (by decide) (by decide)
      (by fperm hm1)
  have hac48 : allocCap (48#64 : BitVec 64).toNat = 48 := by decide
  rw [hac48] at hm2
  obtain ⟨pNm, regs2, m3, hN0, hNal, hNns, hNnone, hRm2, hRl2, hm3⟩ :=
    wit_add_and_alloc regs1 (base := 0x30000#64) (sz := 32#64)
      (F := region pStr 48 ⋆ region (sfuWitRt + 1552#64) 496 ⋆
        region 0x40000#64 33500 ⋆ region 0x50000#64 33500 ⋆ Rsl)
      (by rw [hRl1]; decide) (by decide) (by decide)
      (fun r hr => by
        rcases hRm1 r hr with ⟨hb, hc⟩ | ⟨_, h, _⟩
        · right; rw [hb, hc]; decide
        · cases h)
      (by decide) (by decide) (by fperm hm2)
  have hac32 : allocCap (32#64 : BitVec 64).toNat = 32 := by decide
  rw [hac32] at hm3
  have hNS : pNm ≠ pStr := fun h => by subst h; simp [AllocMap.insert] at hNnone
  obtain ⟨pLp, regs3, m4, hL0, hLal, hLns, hLnone, hRm3, hRl3, hm4⟩ :=
    wit_add_and_alloc regs2 (base := 0x40000#64) (sz := 32#64)
      (F := region pNm 32 ⋆ region pStr 48 ⋆ region (sfuWitRt + 1552#64) 496 ⋆
        region 0x50000#64 33500 ⋆ Rsl)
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
  obtain ⟨pSort, regs4, m5, hE0, hEal, hEns, hEnone, _, _, hm5⟩ :=
    wit_add_and_alloc regs3 (base := 0x50000#64) (sz := 32#64)
      (F := region pLp 32 ⋆ region pNm 32 ⋆ region pStr 48 ⋆
        region (sfuWitRt + 1552#64) 496 ⋆ Rsl)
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
  obtain ⟨mOut, _, _, _, hOut, _⟩ := sep_iff.mp (by fperm hm5 :
    ((MultiHeapInv sfuWitRt regs4
        ((((AllocMap.empty.insert pStr 48).insert pNm 32).insert pLp 32).insert pSort 32) ⋆
      region pStr 48 ⋆ region pNm 32 ⋆ region pLp 32 ⋆ region pSort 32 ⋆
      region (sfuWitRt + 1552#64) 496) ⋆ Rsl) m5)
  exact ⟨pStr, pNm, pLp, pSort, regs4, mOut, hS0, hSal, hSns, hN0, hNal, hNns, hNS,
    hL0, hLal, hLns, hLS, hLN, hE0, hEal, hEns, hES, hEN, hEL, hOut⟩

private def witStrUObj : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 0#16, other := 0#8, tag := BitVec.ofNat 8 lkTagString }
    pay := .string 2 2 1 [117, 0]
    cap := 48 }

private def witNmUObj (pStr : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 32#16, other := 2#8, tag := 1#8 }
    pay := .ctor [1#64, pStr] (scalarToBytes i64 (LkName.str .anonymous [117]).hash)
    cap := 32 }

private def witLpUObj (pNm : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 24#16, other := 2#8, tag := 1#8 }
    pay := .ctor [pNm, 1#64] []
    cap := 32 }

private def witSort0Obj : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 24#16, other := 1#8, tag := 3#8 }
    pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data)
    cap := 32 }

private theorem witStrUObj_mem (p : BitVec 64) :
    ∃ mObj, witStrUObj.atPtr p mObj ∧ region p 48 mObj := by
  let bs : List UInt8 :=
    bytes64 [witStrUObj.hdr.toWord, 2#64, 2#64, 1#64] ++ [117, 0] ++ List.replicate 14 0
  have hlen : bs.length = 48 := by simp [bs, bytes64_length]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_4_cells p witStrUObj.hdr.toWord 2#64 2#64 1#64
  have h2 : bytes (p + 32#64) [117, 0] (([117, 0] : List UInt8).At (p + 32#64)) := rfl
  have h3 : region (p + 34#64) 14 ((List.replicate 14 0).At (p + 34#64)) :=
    ⟨List.replicate 14 0, List.length_replicate, rfl⟩
  have s2 := at_append_sep_eq (n1 := 2) (n2 := 14) rfl List.length_replicate (by decide)
    (by rw [BitVec.add_assoc]; rfl) h2 h3
  have s1 := at_append_sep_eq (n1 := 32) (n2 := 16) (by simp [bytes64_length])
    (by simp) (by decide) rfl h1 s2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [witStrUObj, bs] at s1 ⊢
  change (cell64 p _ ⋆ _) _; simp only [List.append_assoc]; fperm s1

private theorem witNmUObj_mem (p pStr : BitVec 64) :
    ∃ mObj, (witNmUObj pStr).atPtr p mObj ∧ region p 32 mObj := by
  let bs : List UInt8 :=
    bytes64 [(witNmUObj pStr).hdr.toWord, 1#64, pStr] ++
    scalarToBytes i64 (LkName.str .anonymous [117]).hash
  have hsc : (scalarToBytes i64 (LkName.str .anonymous [117]).hash).length = 8 :=
    scalarToBytes_length i64 _
  have hlen : bs.length = 32 := by simp [bs, bytes64_length, hsc]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_3_cells p (witNmUObj pStr).hdr.toWord 1#64 pStr
  have h2 : bytes (p + 24#64) (scalarToBytes i64 (LkName.str .anonymous [117]).hash)
      ((scalarToBytes i64 (LkName.str .anonymous [117]).hash).At (p + 24#64)) := rfl
  have s1 := at_append_sep_eq (n1 := 24) (n2 := 8) (by simp [bytes64_length]) hsc (by decide)
    rfl h1 h2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [witNmUObj, bs] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil, hsc,
    show (32 : Nat) - (8 + (0 + 1 + 1) * 8 + 8) = 0 from rfl, region_zero,
    show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
  fperm s1

private theorem witLpUObj_mem (p pNm : BitVec 64) :
    ∃ mObj, (witLpUObj pNm).atPtr p mObj ∧ region p 32 mObj := by
  let bs : List UInt8 := bytes64 [(witLpUObj pNm).hdr.toWord, pNm, 1#64] ++ List.replicate 8 0
  have hlen : bs.length = 32 := by simp [bs, bytes64_length]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_3_cells p (witLpUObj pNm).hdr.toWord pNm 1#64
  have h2 : region (p + 24#64) 8 ((List.replicate 8 0).At (p + 24#64)) :=
    ⟨List.replicate 8 0, List.length_replicate, rfl⟩
  have s1 := at_append_sep_eq (n1 := 24) (n2 := 8) (by simp [bytes64_length])
    List.length_replicate (by decide) rfl h1 h2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [witLpUObj, bs] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  simp only [array64_cons, array64_nil, sep_emp, bytes_nil, List.length_cons, List.length_nil,
    show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
  fperm s1

private theorem witSort0Obj_mem (p : BitVec 64) :
    ∃ mObj, witSort0Obj.atPtr p mObj ∧ region p 32 mObj := by
  let bs : List UInt8 :=
    bytes64 [witSort0Obj.hdr.toWord, 1#64] ++
    scalarToBytes i64 (LkExpr.sort .zero).data ++ List.replicate 8 0
  have hsc : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 := scalarToBytes_length i64 _
  have hlen : bs.length = 32 := by simp [bs, bytes64_length, hsc]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_2_cells p witSort0Obj.hdr.toWord 1#64
  have h2 : bytes (p + 16#64) (scalarToBytes i64 (LkExpr.sort .zero).data)
      ((scalarToBytes i64 (LkExpr.sort .zero).data).At (p + 16#64)) := rfl
  have h3 : region (p + 24#64) 8 ((List.replicate 8 0).At (p + 24#64)) :=
    ⟨List.replicate 8 0, List.length_replicate, rfl⟩
  have s2 := at_append_sep_eq (n1 := 8) (n2 := 8) hsc List.length_replicate (by decide)
    (by rw [BitVec.add_assoc]; rfl) h2 h3
  have s1 := at_append_sep_eq (n1 := 16) (n2 := 16) (by simp [bytes64_length])
    (by simp [hsc]) (by decide) rfl h1 s2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [witSort0Obj, bs] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil, hsc,
    List.append_assoc]
  fperm s1

private theorem sfuWit_nonempty_base :
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pLp pSort : BitVec 64) (H : LkHeapMap) (m0 : Mem 64),
      let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty (fun _ => 0)
          (fun _ => True) :=
        { base :=
            { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
              envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
              rtNe := by decide, tc8Ne := by decide }
          R_env := rcUnit pLp
          envPNe := by decide }
      SfUnifiedCicMeta (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty ∧
      LkHeapWf H ∧
      LiveLpsIn H pLp [.str .anonymous [117]] ∧
      LiveExprIn H pSort (.sort .zero) ∧
      SfUnifiedCachesEmptyAt sfuWitSt m0 ∧
      (∃ Rtc, (cell64 (sfuWitTc + 40#64) 1#64 ⋆ Rtc) m0) ∧
      SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
        (rcUnit pSort, AllocMap.empty, emp) .empty [] 100 m0 := by
  obtain ⟨budC, oc, hMeta⟩ := sfUnifiedCicMeta_empty
  obtain ⟨pStr, pNm, pLp, pSort, regs, mRaw, hS0, hSal, hSns, hN0, hNal, hNns, hNS,
    hL0, hLal, hLns, hLS, hLN, hE0, hEal, hEns, hES, hEN, hEL, hmRaw⟩ := wit_extract_4_blocks
  dsimp only at hmRaw
  let live4 := (((AllocMap.empty.insert pStr 48).insert pNm 32).insert pLp 32).insert pSort 32
  change (MultiHeapInv sfuWitRt regs live4 ⋆ region pStr 48 ⋆ region pNm 32 ⋆ region pLp 32 ⋆
    region pSort 32 ⋆ region (sfuWitRt + 1552#64) 496) mRaw at hmRaw
  let H : LkHeapMap :=
    (((LkHeapMap.empty.insert pStr witStrUObj).insert pNm (witNmUObj pStr)).insert
      pLp (witLpUObj pNm)).insert pSort witSort0Obj
  obtain ⟨mS, hSm, hSreg⟩ := witStrUObj_mem pStr
  obtain ⟨mN, hNm, hNreg⟩ := witNmUObj_mem pNm pStr
  obtain ⟨mL, hLm, hLreg⟩ := witLpUObj_mem pLp pNm
  obtain ⟨mE, hEm, hEreg⟩ := witSort0Obj_mem pSort
  obtain ⟨m1, hm1⟩ := region_replace_w (F := MultiHeapInv sfuWitRt regs live4 ⋆ region pNm 32 ⋆
    region pLp 32 ⋆ region pSort 32 ⋆ region (sfuWitRt + 1552#64) 496) (by fperm hmRaw)
    mS hSm hSreg
  obtain ⟨m2, hm2⟩ := region_replace_w (F := MultiHeapInv sfuWitRt regs live4 ⋆
    witStrUObj.atPtr pStr ⋆ region pLp 32 ⋆ region pSort 32 ⋆ region (sfuWitRt + 1552#64) 496)
    (by fperm hm1) mN hNm hNreg
  obtain ⟨m3, hm3⟩ := region_replace_w (F := MultiHeapInv sfuWitRt regs live4 ⋆
    witStrUObj.atPtr pStr ⋆ (witNmUObj pStr).atPtr pNm ⋆ region pSort 32 ⋆
    region (sfuWitRt + 1552#64) 496) (by fperm hm2) mL hLm hLreg
  obtain ⟨m4, hm4⟩ := region_replace_w (F := MultiHeapInv sfuWitRt regs live4 ⋆
    witStrUObj.atPtr pStr ⋆ (witNmUObj pStr).atPtr pNm ⋆ (witLpUObj pNm).atPtr pLp ⋆
    region (sfuWitRt + 1552#64) 496) (by fperm hm3) mE hEm hEreg
  let rm4 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 4, liveMpzLimbs := 0, oomDrops := 0 }
  let metaBytes4 : List UInt8 := bytes64 [0#64, 0#64, 0#64, 4#64, 0#64, 0#64]
  let tail496Bytes : List UInt8 :=
    metaBytes4 ++ sfuWitStBytes ++ sfuWitTcBytes sfuWitHooks ++ sfuWitEnvBytes ++ sfuWitHooksBytes
  have hMeta4 : lkRtMetaMem sfuWitRt rm4 (metaBytes4.At (sfuWitRt + 1552#64)) := by
    unfold lkRtMetaMem; dsimp only [rm4, metaBytes4]
    have h := array64_6_cells (sfuWitRt + 1552#64) 0#64 0#64 0#64 4#64 0#64 0#64
    have e1 : sfuWitRt + 1552#64 + 8#64 = sfuWitRt + 1560#64 := by decide
    have e2 : sfuWitRt + 1552#64 + 16#64 = sfuWitRt + 1568#64 := by decide
    have e3 : sfuWitRt + 1552#64 + 24#64 = sfuWitRt + 1576#64 := by decide
    have e4 : sfuWitRt + 1552#64 + 32#64 = sfuWitRt + 1584#64 := by decide
    have e5 : sfuWitRt + 1552#64 + 40#64 = sfuWitRt + 1592#64 := by decide
    rw [e1, e2, e3, e4, e5] at h; fperm h
  have h45 := at_append_sep_eq (n1 := 64) (n2 := 48) sfuWitEnvBytes_len sfuWitHooksBytes_len
    (by decide) (by decide) sfuWitEnv_ok sfuWitHooks_ok
  have h345 := at_append_sep_eq (n1 := 120) (n2 := 112) (sfuWitTcBytes_len sfuWitHooks)
    (by rw [List.length_append, sfuWitEnvBytes_len, sfuWitHooksBytes_len])
    (by decide) (by decide) (sfuWitTc_ok sfuWitHooks) h45
  have h2345 := at_append_sep_eq (n1 := 216) (n2 := 232) sfuWitStBytes_len
    (by rw [List.length_append, List.length_append, sfuWitTcBytes_len, sfuWitEnvBytes_len,
      sfuWitHooksBytes_len])
    (by decide) (by decide) sfuWitSt_ok h345
  have h12345 := at_append_sep_eq (n1 := 48) (n2 := 448)
    (by simp [metaBytes4, bytes64_length])
    (by rw [List.length_append, List.length_append, List.length_append, sfuWitStBytes_len,
      sfuWitTcBytes_len, sfuWitEnvBytes_len, sfuWitHooksBytes_len])
    (by decide) (by decide) hMeta4 h2345
  have hlen496 : tail496Bytes.length = 496 := by
    simp [tail496Bytes, metaBytes4, bytes64_length, sfuWitStBytes_len, sfuWitTcBytes_len,
      sfuWitEnvBytes_len, sfuWitHooksBytes_len]
  have hTailOk : (lkRtMetaMem sfuWitRt rm4 ⋆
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
  obtain ⟨m0, hm0⟩ := region_replace_w (F := MultiHeapInv sfuWitRt regs live4 ⋆
    witStrUObj.atPtr pStr ⋆ (witNmUObj pStr).atPtr pNm ⋆ (witLpUObj pNm).atPtr pLp ⋆
    witSort0Obj.atPtr pSort) (by fperm hm4)
    (tail496Bytes.At (sfuWitRt + 1552#64)) hTailOk ⟨tail496Bytes, hlen496, rfl⟩
  have hH_pSort : H pSort = some witSort0Obj := by simp [H, LkHeapMap.insert]
  have hH_pLp : H pLp = some (witLpUObj pNm) := by simp [H, LkHeapMap.insert, Ne.symm hEL]
  have hH_pNm : H pNm = some (witNmUObj pStr) := by
    simp [H, LkHeapMap.insert, Ne.symm hEN, Ne.symm hLN]
  have hH_pStr : H pStr = some witStrUObj := by
    simp [H, LkHeapMap.insert, Ne.symm hES, Ne.symm hLS, Ne.symm hNS]
  have hH_cases : ∀ q o, H q = some o →
      (q = pSort ∧ o = witSort0Obj) ∨ (q = pLp ∧ o = witLpUObj pNm) ∨
      (q = pNm ∧ o = witNmUObj pStr) ∨ (q = pStr ∧ o = witStrUObj) := by
    intro q o hq
    by_cases h1 : q = pSort
    · subst h1; rw [hH_pSort] at hq; injection hq with e; exact Or.inl ⟨rfl, e.symm⟩
    by_cases h2 : q = pLp
    · subst h2; rw [hH_pLp] at hq; injection hq with e; exact Or.inr (Or.inl ⟨rfl, e.symm⟩)
    by_cases h3 : q = pNm
    · subst h3; rw [hH_pNm] at hq; injection hq with e; exact Or.inr (Or.inr (Or.inl ⟨rfl, e.symm⟩))
    by_cases h4 : q = pStr
    · subst h4; rw [hH_pStr] at hq; injection hq with e
      exact Or.inr (Or.inr (Or.inr ⟨rfl, e.symm⟩))
    simp [H, LkHeapMap.insert, LkHeapMap.empty, h1, h2, h3, h4] at hq
  let addrs : List (BitVec 64) := [pStr, pNm, pLp, pSort]
  have hndA : addrs.Nodup := by
    simp [addrs, Ne.symm hNS, Ne.symm hLS, Ne.symm hES, Ne.symm hLN, Ne.symm hEN, Ne.symm hEL]
  have hdomA : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs := fun q => by
    constructor
    · rintro ⟨o, ho⟩; rcases hH_cases q o ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        simp [addrs]
    · intro hq; simp only [addrs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨_, hH_pStr⟩
      · exact ⟨_, hH_pNm⟩
      · exact ⟨_, hH_pLp⟩
      · exact ⟨_, hH_pSort⟩
  have hObjsAt : (MultiHeapInv sfuWitRt regs live4 ⋆ lkRtMetaMem sfuWitRt rm4 ⋆
      lkDelStackMem rm4 [] [] 0 ⋆ lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
      sfuWitEmptyCaches.mem sfuWitSt ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
        0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
      lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
      lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64) m0 := by
    unfold lkDelStackMem
    simp only [addrs, lkHeapObjsMem, hH_pStr, hH_pNm, hH_pLp, hH_pSort, rm4, ↓reduceIte, sep_emp]
    have h1 : (LkPersistMem LkPersistMap.empty ⋆
        (MultiHeapInv sfuWitRt regs live4 ⋆ lkRtMetaMem sfuWitRt rm4 ⋆
         witStrUObj.atPtr pStr ⋆ (witNmUObj pStr).atPtr pNm ⋆
         (witLpUObj pNm).atPtr pLp ⋆ witSort0Obj.atPtr pSort ⋆
         cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
         cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
         sfuWitEmptyCaches.mem sfuWitSt ⋆
         cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
         lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
           0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
         lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
         lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64)) m0 := by
      refine sep_mono (fun _ h => ⟨[], List.nodup_nil, fun _ => by simp [LkPersistMap.empty],
        fun _ _ h0 => by simp [LkPersistMap.empty] at h0, h⟩) ?_
      change (emp ⋆ _) m0; rw [emp_sep]; fperm hm0
    dsimp only [rm4] at h1 ⊢; fperm h1
  have hscNm : (scalarToBytes i64 (LkName.str .anonymous [117]).hash).length = 8 :=
    scalarToBytes_length i64 _
  have hscSort : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 :=
    scalarToBytes_length i64 _
  have hObjWf : ∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
      live4 p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live4 mpD = some lcap := by
    intro q o hq
    rcases hH_cases q o hq with ⟨hqE, hoE⟩ | ⟨hqE, hoE⟩ | ⟨hqE, hoE⟩ | ⟨hqE, hoE⟩ <;>
      rw [hqE, hoE]
    · exact ⟨hE0, hEns, hEal, by decide, by simp [live4, witSort0Obj],
        ⟨by decide, by decide, by decide, by simp [witSort0Obj, hscSort], by decide⟩,
        fun _ _ h => by cases h⟩
    · exact ⟨hL0, hLns, hLal, by simp [witLpUObj],
        by simp [live4, AllocMap.insert, Ne.symm hEL, witLpUObj],
        ⟨by simp [witLpUObj, lkMaxCtorTag], by simp [witLpUObj],
         by simp [lkMaxCtorNumObjs], by simp [witLpUObj], by simp [witLpUObj]⟩,
        fun _ _ h => by cases h⟩
    · exact ⟨hN0, hNns, hNal, by simp [witNmUObj],
        by simp [live4, AllocMap.insert, Ne.symm hEN, Ne.symm hLN, witNmUObj],
        ⟨by simp [witNmUObj, lkMaxCtorTag], by simp [witNmUObj],
         by simp [lkMaxCtorNumObjs], by simp [witNmUObj, hscNm], by simp [witNmUObj]⟩,
        fun _ _ h => by cases h⟩
    · exact ⟨hS0, hSns, hSal, by decide,
        by simp [live4, AllocMap.insert, Ne.symm hES, Ne.symm hLS, Ne.symm hNS, witStrUObj],
        ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
        fun _ _ h => by cases h⟩
  have hTwoZone : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty AllocMap.empty ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
      sfuWitEmptyCaches.mem sfuWitSt ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
        0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
      lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
      lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64) m0 := by
    let Frest : Mem 64 → Prop :=
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
      sfuWitEmptyCaches.mem sfuWitSt ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
        0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
      lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
      lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64
    have hCore : (LkZoneCoreInv sfuWitRt H [] LkHeapMap.empty 0 AllocMap.empty 0 ⋆
        (LkPersistMem LkPersistMap.empty ⋆ Frest)) m0 := by
      refine sep_mono (fun _ hc =>
        ⟨regs, live4, rm4, addrs, [], 0, hndA, List.nodup_nil, (fun _ => Or.inr rfl), hdomA,
         (fun _ => by simp [LkHeapMap.empty]), rfl, Nat.le_refl 0, Nat.le_refl 0, rfl,
         (fun _ => ⟨rfl, rfl, rfl⟩), (fun h => absurd h (by decide)),
         (fun _ _ h => by simp [AllocMap.empty] at h),
         (fun q o ho => by
           rcases ho with h1 | h2
           · exact hObjWf q o h1
           · simp [LkHeapMap.empty] at h2),
         (fun q => by
           simp only [live4, AllocMap.insert, AllocMap.empty, rm4]
           constructor
           · rintro ⟨c, hq⟩
             by_cases h1 : q = pSort; · subst h1; exact Or.inl (by simp [addrs])
             by_cases h2 : q = pLp; · subst h2; exact Or.inl (by simp [addrs])
             by_cases h3 : q = pNm; · subst h3; exact Or.inl (by simp [addrs])
             by_cases h4 : q = pStr; · subst h4; exact Or.inl (by simp [addrs])
             simp [h1, h2, h3, h4] at hq
           · rintro (hq | hq | ⟨h0, _⟩ | ⟨_, hq⟩ | ⟨r, o, lc, hr, hmp⟩)
             · simp only [addrs, List.mem_cons, List.not_mem_nil, or_false] at hq
               rcases hq with rfl | rfl | rfl | rfl
               · exact ⟨48, by simp [Ne.symm hNS, Ne.symm hLS, Ne.symm hES]⟩
               · exact ⟨32, by simp [Ne.symm hLN, Ne.symm hEN]⟩
               · exact ⟨32, by simp [Ne.symm hEL]⟩
               · exact ⟨32, by simp⟩
             · cases hq
             · cases h0
             · cases hq
             · rcases hr with h1 | h2
               · rcases hH_cases r o h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                   simp [witSort0Obj, witLpUObj, witNmUObj, witStrUObj, LkObjPayload.mpzBuf?] at hmp
               · simp [LkHeapMap.empty] at h2),
         hc⟩) (by dsimp only [Frest]; fperm hObjsAt)
    have hExt : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty AllocMap.empty ⋆ Frest) m0 :=
      sep_mono (fun _ h => ⟨fun _ => Or.inr rfl, h⟩) (by fperm hCore)
    dsimp only [Frest] at hExt; fperm hExt
  let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty (fun _ => 0)
      (fun _ => True) :=
    { base :=
        { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
          rtNe := by decide, tc8Ne := by decide }
      R_env := rcUnit pLp
      envPNe := by decide }
  have hHooksNe : cfg.base.hooks ≠ 0#64 := show sfuWitHooks ≠ 0#64 by decide
  have hSound := sfUnifiedModeVAccelSound_miss_witness cfg hHooksNe
  have hEnvLift : lkEnvLiveMemVerCov H cfg.R_env sfuWitEnvP 0#64 lkEnvEmpty =
      lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty := by
    funext mE; apply propext
    have go : ∀ (Ha Hb : LkHeapMap) (Ra Rb : BitVec 64 → Nat),
        lkEnvLiveMemVerCov Ha Ra sfuWitEnvP 0#64 lkEnvEmpty mE →
        lkEnvLiveMemVerCov Hb Rb sfuWitEnvP 0#64 lkEnvEmpty mE := fun Ha Hb Ra Rb h => by
      rcases h with ⟨⟨h1, e, cap, len, t, ver, up, qi, tl, sl, h2, h3, h4, h5, h6, h7, hm⟩, h8, h9⟩
      refine ⟨⟨h1, e, cap, len, t, ver, up, qi, tl, sl, h2, h3, h4, h5, fun ent hmE hsE => ?_,
        fun nm ci hci => by simp [LkEnv.find?, lkEnvEmpty] at hci, hm⟩, h8, h9⟩
      obtain ⟨_, _, _, _, _, _, _, _, hfi⟩ := h6 ent hmE hsE
      simp [LkEnv.find?, lkEnvEmpty] at hfi
    exact ⟨go _ _ _ _, go _ _ _ _⟩
  have hbufEmp : allocMapUnion sfuWitEmptyCaches.bufLive AllocMap.empty = AllocMap.empty := by
    funext q; simp [allocMapUnion, sfuWitEmptyCaches, sfuWitEmptyMap, sfuWitEmptyPset,
      SfTcCaches.bufLive, AllocMap.empty]
  have hMem0 : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
        (allocMapUnion sfuWitEmptyCaches.bufLive AllocMap.empty) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st 1#64 0#64 cfg.base.pool cfg.base.defSafety
         0#32 1#64 0#64 100#64 100#64 0#32 0#32 0#64 0#64 0#64 cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
       sfuWitEmptyCaches.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkEnvEmpty ⋆
       SfUnifiedHooksMem cfg sfMissCodeSpecEnv ⋆ emp) m0 := by
    rw [hbufEmp, sep_emp, hEnvLift]
    have hH := sep_mono (P' := SfUnifiedHooksMem cfg sfMissCodeSpecEnv)
      (fun _ hx => Or.inr ⟨hHooksNe, 0x90000#64, 0#64, 0#32, 1#32, 0#64, 0#64, 0#64, hx, hSound⟩)
      (by fperm hTwoZone :
        (lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ _) m0)
    dsimp only [cfg]; fperm hH
  have hwfH : LkHeapWf H := fun q o hq => ⟨(hObjWf q o hq).1, (hObjWf q o hq).2.1⟩
  have hndH : LkHeapNoDanglingH H := fun q o hq c hc => by
    rcases hH_cases q o hq with ⟨hqE, hoE⟩ | ⟨hqE, hoE⟩ | ⟨hqE, hoE⟩ | ⟨hqE, hoE⟩ <;>
      (subst hqE; subst hoE)
    · simp only [witSort0Obj, LkObjPayload.children, List.mem_singleton] at hc
      subst hc; exact Or.inr (Or.inl (by decide))
    · simp only [witLpUObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inr ⟨_, hH_pNm⟩)
      · exact Or.inr (Or.inl (by decide))
    · simp only [witNmUObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨_, hH_pStr⟩)
    · simp [witStrUObj, LkObjPayload.children] at hc
  have htcH : LkHeapTcWf 16 H := by
    have hBadTag : ∀ {q tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty q tag objs sc →
        tag ≠ 1 → tag ≠ 3 → False := fun {q tag _ _} hc ht1 ht3 => by
      rcases hc with ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩
      · rcases hH_cases q o ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact ht3 (by simp [witSort0Obj] at ht; omega)
        · exact ht1 (by simp [witLpUObj] at ht; omega)
        · exact ht1 (by simp [witNmUObj] at ht; omega)
        · cases hpay
      · simp [LkPersistMap.empty] at hp
    refine ⟨(fun q o _ _ _ _ _ hq hpy => by
        rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy),
      hndH, fun q e he => ?_⟩
    cases e with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => exact ⟨Nat.zero_le _, trivial⟩
    | app _ _ => rcases he with ⟨_, _, hc, _⟩; exact False.elim (hBadTag hc (by decide) (by decide))
    | lam _ _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hBadTag hc (by decide) (by decide))
    | forallE _ _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hBadTag hc (by decide) (by decide))
    | letE _ _ _ _ _ =>
      rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hBadTag hc (by decide) (by decide))
    | mdata _ _ =>
      rcases he with ⟨_, _, hc, _⟩; exact False.elim (hBadTag hc (by decide) (by decide))
    | proj _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hBadTag hc (by decide) (by decide))
  have hmpzH : LkHeapMpzWf H := fun q o _ _ _ _ _ hq hpy => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy
  have hmpzBH : LkHeapMpzBoundWf H := fun q o _ _ _ _ _ hq hpy => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy
  have hcs0H : ∀ q o, H q = some o → LkObjCsSzWf o := fun q o hq objs sc hpy => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [witSort0Obj, hscSort], by decide⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [witLpUObj], by simp [witLpUObj]⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [witNmUObj, hscNm], by simp [witNmUObj]⟩
    · cases hpy
  have hrcInv : LkRcInv H (fun p => (rcUnit 1#64 p + sfTcCachesMapRc sfuWitEmptyCaches p + 0) +
      rcFull cfg.R_env (rcUnit pSort) p) := by
    refine ⟨addrs, hndA, hdomA, fun q o hq => Or.inr ⟨?_,
      by rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
           simp [witSort0Obj, witLpUObj, witNmUObj, witStrUObj],
      by rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
           simp [witSort0Obj, witLpUObj, witNmUObj, witStrUObj]⟩⟩
    have hMap0 : ∀ x, sfTcCachesMapRc sfuWitEmptyCaches x = 0 := fun x => by
      simp [sfTcCachesMapRc, sfuWitEmptyCaches, sfuWitEmptyMap, sfMapSlotRc]
    have h1Ne : ∀ x, isTaggedScalar x = false → x ≠ 1#64 := fun x hx h1 => by
      subst h1; exact absurd hx (by decide)
    rcases hH_cases q o hq with ⟨hqE, hoE⟩ | ⟨hqE, hoE⟩ | ⟨hqE, hoE⟩ | ⟨hqE, hoE⟩ <;>
      rw [hqE, hoE]
    · simp only [lkInDeg, addrs, hH_pStr, hH_pNm, hH_pLp, hH_pSort, witStrUObj, witNmUObj,
        witLpUObj, witSort0Obj, LkObjPayload.children, List.count_cons, List.count_nil, hMap0,
        rcUnit, rcFull, cfg, beq_eq_false_iff_ne.mpr (h1Ne pSort hEns).symm,
        beq_eq_false_iff_ne.mpr hES.symm, beq_eq_false_iff_ne.mpr hEN.symm,
        ite_eq_right (h1Ne pSort hEns), ite_eq_right hEL, ↓reduceIte]; decide
    · simp only [lkInDeg, addrs, hH_pStr, hH_pNm, hH_pLp, hH_pSort, witStrUObj, witNmUObj,
        witLpUObj, witSort0Obj, LkObjPayload.children, List.count_cons, List.count_nil, hMap0,
        rcUnit, rcFull, cfg, beq_eq_false_iff_ne.mpr (h1Ne pLp hLns).symm,
        beq_eq_false_iff_ne.mpr hLS.symm, beq_eq_false_iff_ne.mpr hLN.symm,
        ite_eq_right (h1Ne pLp hLns), ite_eq_right hEL.symm, ↓reduceIte]; decide
    · simp only [lkInDeg, addrs, hH_pStr, hH_pNm, hH_pLp, hH_pSort, witStrUObj, witNmUObj,
        witLpUObj, witSort0Obj, LkObjPayload.children, List.count_cons, List.count_nil, hMap0,
        rcUnit, rcFull, cfg, beq_self_eq_true, beq_eq_false_iff_ne.mpr (h1Ne pNm hNns).symm,
        beq_eq_false_iff_ne.mpr hNS.symm,
        ite_eq_right (h1Ne pNm hNns), ite_eq_right hLN.symm, ite_eq_right hEN.symm]; decide
    · simp only [lkInDeg, addrs, hH_pStr, hH_pNm, hH_pLp, hH_pSort, witStrUObj, witNmUObj,
        witLpUObj, witSort0Obj, LkObjPayload.children, List.count_cons, List.count_nil, hMap0,
        rcUnit, rcFull, cfg, beq_self_eq_true, beq_eq_false_iff_ne.mpr (h1Ne pStr hSns).symm,
        beq_eq_false_iff_ne.mpr hNS,
        ite_eq_right (h1Ne pStr hSns), ite_eq_right hLS.symm, ite_eq_right hES.symm]; decide
  have hRlive : ∀ p, rcSupp (fun q => (rcUnit 1#64 q + sfTcCachesMapRc sfuWitEmptyCaches q + 0) +
      rcFull cfg.R_env (rcUnit pSort) q) p → LkLiveObjAtH H p := by
    intro p hp; unfold rcSupp rcUnit sfTcCachesMapRc sfMapSlotRc rcFull at hp
    simp only [sfuWitEmptyCaches, sfuWitEmptyMap, cfg] at hp
    by_cases h1 : p = 1#64; · subst h1; exact Or.inr (Or.inl (by decide))
    by_cases h2 : p = pLp; · subst h2; exact Or.inr (Or.inr ⟨_, hH_pLp⟩)
    by_cases h3 : p = pSort; · subst h3; exact Or.inr (Or.inr ⟨_, hH_pSort⟩)
    simp only [rcUnit, h1, h2, h3, ↓reduceIte] at hp; omega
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
  have hInv0 : SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
      (rcUnit pSort, AllocMap.empty, emp) .empty [] 100 m0 :=
    ⟨lkExtFramed_empty emp,
     ⟨1#64, 0#64, 0#32, 1#64, 0#64, 100#64, 100#64, 0#32, 0#32, 0#64, 0#64, 0#64⟩,
     sfuWitEmptyCaches, fun _ => 0, fun _ => Or.inr rfl, hwfH, hndH, htcH, hmpzH, hmpzBH, hcs0H,
     hrcInv, hRlive, hCachesWfH, by decide, sfCtxCompatCastB_empty, trivial, rfl, rfl, Or.inl rfl,
     hMem0⟩
  have hLiveStr : LiveStrIn H pStr [117] :=
    ⟨hS0, hSns, by decide, Or.inl ⟨witStrUObj, 2, 2, 1, hH_pStr, by decide, rfl, rfl⟩⟩
  have hLiveNm : LiveNameIn H pNm (.str .anonymous [117]) :=
    ⟨1#64, pStr, ⟨hN0, hNns, Or.inl ⟨witNmUObj pStr, hH_pNm, rfl, rfl, rfl⟩⟩, rfl, hLiveStr⟩
  have hLiveLp : LiveLpsIn H pLp [.str .anonymous [117]] :=
    ⟨pNm, 1#64, ⟨hL0, hLns, Or.inl ⟨witLpUObj pNm, hH_pLp, rfl, rfl, rfl⟩⟩, hLiveNm, rfl⟩
  have hLiveSort : LiveExprIn H pSort (.sort .zero) :=
    ⟨1#64, ⟨hE0, hEns, Or.inl ⟨witSort0Obj, hH_pSort, rfl, rfl, rfl⟩⟩, rfl,
      by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hEmpAt0 : SfUnifiedCachesEmptyAt sfuWitSt m0 := by
    obtain ⟨Rcs, hCs⟩ : ∃ Rcs, (sfuWitEmptyCaches.mem sfuWitSt ⋆ Rcs) m0 := ⟨_, by fperm hTwoZone⟩
    unfold SfTcCaches.mem sfuWitEmptyCaches SfMapState.mem SfPsetState.mem
      sfuWitEmptyMap sfuWitEmptyPset lkExprMapHdrMem lkExprPsetHdrMem at hCs
    have a1 : sfuWitSt + 40#64 + 16#64 = sfuWitSt + 56#64 := by decide
    have a2 : sfuWitSt + 64#64 + 16#64 = sfuWitSt + 80#64 := by decide
    have a3 : sfuWitSt + 88#64 + 16#64 = sfuWitSt + 104#64 := by decide
    have a4 : sfuWitSt + 112#64 + 16#64 = sfuWitSt + 128#64 := by decide
    have a5 : sfuWitSt + 136#64 + 16#64 = sfuWitSt + 152#64 := by decide
    have a6 : sfuWitSt + 160#64 + 16#64 = sfuWitSt + 176#64 := by decide
    rw [a1, a2, a3, a4, a5, a6] at hCs
    exact ⟨⟨_, by fperm hCs⟩, ⟨_, by fperm hCs⟩, ⟨_, by fperm hCs⟩,
           ⟨_, by fperm hCs⟩, ⟨_, by fperm hCs⟩, ⟨_, by fperm hCs⟩⟩
  have hTcLp : ∃ Rtc, (cell64 (sfuWitTc + 40#64) 1#64 ⋆ Rtc) m0 :=
    ⟨_, by unfold lkTypeCheckerMem at hTwoZone; fperm hTwoZone⟩
  exact ⟨budC, oc, pLp, pSort, H, m0, hMeta, hwfH, hLiveLp, hLiveSort, hEmpAt0, hTcLp, hInv0⟩

public section

/-- **Non-Empty-Heap Positive Witness (`sfuWit_nonempty_lparams_and_unfold`, `0` hypotheses!)**:
builds a genuine non-empty `4`-object finite `Mem 64` (`pStr = "u"`, `pNm = .str .anonymous "u"`,
`pLp = [.str .anonymous "u"]`, `pSort = .sort .zero`) via the verified `c0MultiHeapMod` allocator,
and concretely fires on the closed `801`-fn compiled environment `sfUnifiedCompiledEnv`:
1. **`inv_lparams` (`[P0-2]` + `[P1-2]`)**: switches `lps` from `[]` → `[.str .anonymous [117]]`
   (`lpsNew ≠ lpsOld`!) via `SfUnifiedCachesEmptyAt`, AND restores back to `[]` under a DIFFERENT
   caller frame `Fr2 ≠ Fr`!
2. **`unfoldDef_sound` (`[P0-1]` + `[P1-1]`)**: fires BOTH `lk_tc_unfold_definition` AND
   `lk_sf_tc_unfold_definition` directly on `pSort` (`.sort .zero`) with **ZERO `hNoSyn`**!
3. **`exprEqv_ok`, `mapInsert_ok`, `mapFind_whnf_sound`**: fires `lk_expr_eqv`,
   `lk_expr_map_insert` (ZERO `SfMapEvictSafe`!), and `lk_expr_map_find` on `pSort` with **ZERO
   `hNoSyn`**! -/
theorem sfuWit_nonempty_lparams_and_unfold :
    let Γ := sfUnifiedCompiledEnv sfMissCodeSpecEnv
    let lpsU : List LkName := [.str .anonymous [117]]
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pLp pSort : BitVec 64) (H : LkHeapMap) (m0 mSw mRest : Mem 64),
      let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty (fun _ => 0)
          (fun _ => True) :=
        { base :=
            { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
              envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
              rtNe := by decide, tc8Ne := by decide }
          R_env := rcUnit pLp
          envPNe := by decide }
      lpsU ≠ [] ∧
      LiveLpsIn H pLp lpsU ∧
      LiveExprIn H pSort (.sort .zero) ∧
      SfUnifiedCachesEmptyAt sfuWitSt m0 ∧
      SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
        (rcUnit pSort, AllocMap.empty, emp) .empty [] 100 m0 ∧
      SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
        (rcUnit pSort, AllocMap.empty, emp) .empty lpsU 100 mSw ∧
      SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
        (fun _ => 0, AllocMap.empty, emp) .empty [] 100 mRest ∧
      Γ "lk_tc_unfold_definition" [i64, i64] [i64] (sfuWitTc, pSort, ()) m0
        (fun (nxt, ()) m' => ∃ H', LkHeapLeOn (sfRcReach cfg H (rcUnit pSort)) H H' ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H'
            (if nxt = 0#64 then rcUnit pSort else rcAdd1 (rcUnit pSort) nxt, AllocMap.empty, emp)
            .empty [] 100 m')
        (fun _ _ _ _ => False) ∧
      Γ "lk_sf_tc_unfold_definition" [i64, i64] [i64] (sfuWitTc, pSort, ()) m0
        (fun (nxt, ()) m' => ∃ H', LkHeapLeOn (sfRcReach cfg H (rcUnit pSort)) H H' ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H'
            (if nxt = 0#64 then rcUnit pSort else rcAdd1 (rcUnit pSort) nxt, AllocMap.empty, emp)
            .empty [] 100 m')
        (fun _ _ _ _ => False) ∧
      Γ "lk_expr_eqv" [i64, i64, i64, i64] [i32] (sfuWitRt, 0#64, pSort, pSort, ()) m0
        (fun (r, ()) m' => SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
          (rcUnit pSort, AllocMap.empty, emp) .empty [] 100 m' ∧
          (r ≠ 2#32 → r ≠ 0#32 → (LkExpr.sort .zero).eqv (.sort .zero) = true))
        (fun _ _ _ _ => False) ∧
      Γ "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32]
        (sfuWitRt, 0#64, sfuWitSt + 88#64, pSort, pSort, ()) m0
        (fun _ m' => ∃ H', LkHeapLeOn (sfRcReach cfg H (rcUnit pSort)) H H' ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H'
            (rcUnit pSort, AllocMap.empty, emp) .empty [] 100 m')
        (fun _ _ _ _ => False) ∧
      Γ "lk_expr_map_find" [i64, i64, i64, i64] [i64]
        (sfuWitRt, 0#64, sfuWitSt + 88#64, pSort, ()) m0
        (fun (hit, ()) m' => SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
          (rcUnit pSort, AllocMap.empty, emp) .empty [] 100 m' ∧
          (hit ≠ 2#64 → hit ≠ 0#64 →
            ∃ r', denVOfHC (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty [] (fun _ => 0) H .empty
              hit r' ∧
              IsDefEqCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) [] (.sort .zero) r'
                (.sort (.succ .zero))))
        (fun _ _ _ _ => False) := by
  obtain ⟨budC, oc, pLp, pSort, H, m0, hMeta, hwfH, hLiveLp, hLiveSort, hEmpAt0, ⟨Rtc, hTcLp⟩,
    hInv0⟩ := sfuWit_nonempty_base
  let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty (fun _ => 0)
      (fun _ => True) :=
    { base :=
        { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
          rtNe := by decide, tc8Ne := by decide }
      R_env := rcUnit pLp
      envPNe := by decide }
  have hB : SfUnifiedTcLowerCicBundle cfg sfMissCodeSpecEnv
      (sfUnifiedCompiledEnv sfMissCodeSpecEnv) := sfUnifiedTcLowerCicBundle_compiled hMeta
  have hLpCov : pLp = 1#64 ∨ HeapReach H (rcSupp cfg.R_env) pLp :=
    Or.inr (TwoZoneReach.root (by unfold rcSupp; dsimp only [cfg]; unfold rcUnit; simp))
  obtain ⟨prevLp, Rlp, hLpCell, _, hSwFwd, hSwRest⟩ :=
    hB.inv_lparams hInv0 hLiveLp hLpCov (Or.inr ⟨rfl, hEmpAt0⟩)
  have hPrevEq : prevLp = 1#64 :=
    Option.some.inj ((loadVal_cell64 hLpCell).symm.trans (loadVal_cell64 hTcLp))
  subst hPrevEq
  obtain ⟨mSw, hmSwCell, hPresSw⟩ := cell64_swap_with_preserve (v1 := pLp) hLpCell
  have hInvSw : SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
      (rcUnit pSort, AllocMap.empty, emp) .empty [.str .anonymous [117]] 100 mSw :=
    hSwFwd mSw hmSwCell
  have hInvSwFr2 : SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
      (fun _ => 0, AllocMap.empty, emp) .empty [.str .anonymous [117]] 100 mSw := by
    rcases hInvSw with ⟨hFr, dyn, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, hrc, hRl, hcs, hfl, hc,
      hndV, hch, hlp, hrlp, hmem⟩
    have hsum : (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p +
          (fun q => R_pin q + rcUnit pSort q) p) + rcFull cfg.R_env (fun _ => 0) p) =
        (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
          rcFull cfg.R_env (rcUnit pSort) p) := by
      funext p; simp only [rcFull]; omega
    exact ⟨hFr, dyn, cs, (fun q => R_pin q + rcUnit pSort q), h1, h2, h3, h4, h5, h6, h7,
      hsum ▸ hrc, hsum ▸ hRl, sfUnifiedCachesWf_mono_Rpin (fun q => Nat.le_add_right _ _) hcs,
      hfl, hc, hndV, hch, hlp, hrlp.imp id (heapReach_mono_root
        (fun q hq => by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega) _), hmem⟩
  have hDisjCell : ∀ a : BitVec 64, a.toNat + 8 ≤ (sfuWitTc + 40#64).toNat →
      ∀ i j : Nat, i < 8 → j < 8 → a + BitVec.ofNat 64 i ≠ sfuWitTc + 40#64 + BitVec.ofNat 64 j :=
    fun a hle i j hi hj heq => by
      have h1 := congrArg BitVec.toNat heq
      have htc40 : (sfuWitTc + 40#64).toNat = 0x10740 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hEmpSw : SfUnifiedCachesEmptyAt sfuWitSt mSw :=
    ⟨hPresSw _ _ hEmpAt0.1 (hDisjCell _ (by decide)),
     hPresSw _ _ hEmpAt0.2.1 (hDisjCell _ (by decide)),
     hPresSw _ _ hEmpAt0.2.2.1 (hDisjCell _ (by decide)),
     hPresSw _ _ hEmpAt0.2.2.2.1 (hDisjCell _ (by decide)),
     hPresSw _ _ hEmpAt0.2.2.2.2.1 (hDisjCell _ (by decide)),
     hPresSw _ _ hEmpAt0.2.2.2.2.2 (hDisjCell _ (by decide))⟩
  obtain ⟨curLp, Rlp2, hLpCell2, hRestFin⟩ := hSwRest H SfFVarStore.empty
    (fun _ => 0, AllocMap.empty, emp) 100 mSw (LkHeapLeOn.refl _ H) (Or.inl rfl)
    (Or.inr hEmpSw) hInvSwFr2
  obtain ⟨mRest, hmRestCell, _⟩ := cell64_swap_with_preserve (v1 := 1#64) hLpCell2
  have hInvRest : SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
      (fun _ => 0, AllocMap.empty, emp) .empty [] 100 mRest := hRestFin mRest hmRestCell
  have hDenSort : denVOfHC (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty [] (fun _ => 0) H .empty
      pSort (.sort .zero) :=
    ⟨.sort .zero, hLiveSort, rfl, ⟨fun _ _ _ _ => .sort, trivial⟩, .sort (by rfl)⟩
  have hSortTy : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
      (.sort .zero) (.sort (.succ .zero)) :=
    IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide)
  have hPolyEmpty : SfUnifiedPolyInstBridge cfg sfMissCodeSpecEnv :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, hfind, _, _⟩ _ _ _ _ _ => by
      simp [LkEnv.find?, lkEnvEmpty] at hfind
  have hSortReach : sfRcReach cfg H (rcUnit pSort) pSort :=
    TwoZoneReach.root (by unfold rcSupp rcFull rcUnit; simp)
  have hFoldApp : ∀ (xs : List LkExpr) (f a : LkExpr),
      ∃ f' a', List.foldl LkExpr.app (LkExpr.app f a) xs = LkExpr.app f' a' := by
    intro xs; induction xs with
    | nil => intro f a; exact ⟨f, a, rfl⟩
    | cons x xs ih => intro f a; exact ih (LkExpr.app f a) x
  have hUnfoldBoth := hB.unfoldDef_sound
    (Q := fun (nxt, ()) m' => ∃ H', LkHeapLeOn (sfRcReach cfg H (rcUnit pSort)) H H' ∧
      SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H'
        (if nxt = 0#64 then rcUnit pSort else rcAdd1 (rcUnit pSort) nxt, AllocMap.empty, emp)
        .empty [] 100 m')
    trivial hInv0 hSortReach hDenSort hSortTy
    (fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h)
    (fun fn revA hsp => by
      have h0 : hDenSort.choose = .sort .zero :=
        liveExprIn_func hwfH hDenSort.choose_spec.1 hLiveSort
      rw [h0] at hsp
      cases revA with
      | nil =>
        exact ⟨by decide, fun nm us h => by simp [lkMkAppSpine] at hsp; rw [h] at hsp; cases hsp⟩
      | cons hd tl =>
        simp only [lkMkAppSpine, List.foldl_cons] at hsp
        obtain ⟨f', a', hEq⟩ := hFoldApp tl fn hd
        rw [hEq] at hsp; cases hsp)
    (fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h)
    hPolyEmpty (fun nxt H' m' hle hm' _ => ⟨H', hle, hm'⟩)
  have hWhnfEntry : SfCacheSlot.unifiedEntryOk (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty []
      (fun _ => 0) SfFVarStore.empty H .whnf pSort pSort :=
    ⟨.sort .zero, .sort .zero, hLiveSort, hLiveSort, rfl,
     fun Δ e' A _ _ htr hT => ⟨e', ⟨fun _ _ _ _ => .sort, trivial⟩, htr, hT⟩⟩
  exact ⟨budC, oc, pLp, pSort, H, m0, mSw, mRest, by decide, hLiveLp, hLiveSort, hEmpAt0,
    hInv0, hInvSw, hInvRest, hUnfoldBoth.1, hUnfoldBoth.2,
    hB.exprEqv_ok hInv0 hLiveSort hLiveSort (fun r m' hm' hr => ⟨hm', fun h2 h0 => (hr h2 h0).1⟩),
    hB.mapInsert_ok (slot := .whnf) hInv0 hWhnfEntry (fun r H' m' hle hm' => ⟨H', hle, hm'⟩),
    hB.mapFind_whnf_sound hInv0 (Or.inl rfl) hDenSort hSortTy (fun hit m' hm' h => ⟨hm', h⟩)⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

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
#assert_std3 sfuWit_nonempty_lparams_and_unfold

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
