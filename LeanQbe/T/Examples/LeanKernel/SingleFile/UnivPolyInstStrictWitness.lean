/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpWitness
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Polymorphic `instantiate_lparams`: `0`-Hypothesis (`isForall = false`) Concrete Witness
(`SingleFile/UnivPolyInstStrictWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) concrete **`0`-hypothesis**
(`isForall = false`, verified at compile time via `#eval`!) non-vacuity and execution witness on
real mapped `Mem 64` inside closed `725`-fn `sfPolyInstMasterEnv RoState.empty sfMissCodeSpecEnv`
(backed 100% by `sfMasterTcCbMod.fns`, `0` mocks, `0` `Env.override`, `0` `LkBaseWorld`!):

1. **Exact Finite Non-Stuck RC Concrete Polymorphic Heap (`9` Live 32-Byte Slab Objects):**
   - `u := LkName.num .anonymous 0`, `eSortU := .sort (.param u)` (tight `hdr.rc = 1#32`!),
     `ePoly := .app (.sort (.param u)) (.sort (.param u))` (sharing a single `rc = 2#32` DAG child
     `pSortU2`!), `lps0 := [u]`, `us1 := [.succ .zero]`, `usU := [.param u]`.
   - Verifies `ePoly.structHasLevelParam = true`, `lps0 ≠ []`, `us1 ≠ []`, and
     `ePoly.instantiateLParamsPure lps0 us1 = .app (.sort (.succ .zero)) (.sort (.succ .zero))`
     (genuinely transformed `≠ ePoly`!).
2. **Live Real Compiled Polymorphic Execution in Closed `725`-Fn `sfPolyInstMasterEnv`:**
   - Fires real compiled `lk_expr_instantiate_lparams` on compound DAG-shared `ePoly` directly on
     BOTH `SfStrictTcInvHAt` AND `SfUnifiedTcInvAt`, AND on `eSortU` on `SfStrictTcInvH`, AND
     real compiled `lk_level_instantiate` on `.param u` — preserving `LkHeapPin`, exact-RC
     `rcAdd1 R0 r`, `lkNameGenMem`, and `SfStrictWhnfPolyDischarged` (`0` bridges, `0` mocks!).
3. **`0`-Hypothesis Concrete Refutation of Legacy `LkBaseWorld` `SfStrictPolyInstBridge`:**
   - On the EXACT SAME concrete mapped `Mem 64` (`pSortU` with tight `hdr.rc = 1#32`,
     `R0 pSortU = 1`, `lps0 = [u]`, `usU = [.param u]`), proves
     `¬ UnivTcStrictBridgeWhnf.SfStrictPolyInstBridge cfg sfMissCodeSpecEnv`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
  (lkExprMapHdrMem lkExprPsetHdrMem lkExprMapBufFoot lkExprPsetBufFoot)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3 (lkExprLevelsReduced)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec (lkAccelHooksMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs (lkTypeCheckerMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (lkTcEnvVerTag)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase (SfFVarStore)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
  (SfTcCaches sfMissCodeSpecEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled (sfMissCodeSpecEnv_mono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
  (sfUnifiedCicMeta_empty lkEnvEmpty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
  (sfuWitRt sfuWitSt sfuWitTc sfuWitEnvP sfuWitHooks sfuWitCfgModeV sfuWitTcBytes sfuWitEnvBytes
   sfuWitHooksBytes sfuWitEmptyMap sfuWitEmptyPset sfuWitEmptyCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkHeapNoDanglingH LkRcInv rcAdd1 rcFull rcSupp lkInDeg)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkLiveObjAtH LiveLevelsIn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase (SfAssemblyFrame)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (LkHeapPin)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpWitness
  (sfaWitFvars sfaWitStBytes)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase (sfMasterTcCbMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeWhnf (SfStrictPolyInstBridge)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictTop
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivPolyInstStrictWitness leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t5" => ([i64, i64, i64, i64, i64] : List Ty)

/-! ## 1. Concrete Polymorphic Values & 32-Byte Slab Object Layouts -/

public section

/-- Concrete universe parameter name `u := .num .anonymous 0`. -/
@[expose] def sfPolyWitU : LkName := .num .anonymous 0

/-- Concrete polymorphic `Sort u`. -/
@[expose] def sfPolyWitSortU : LkExpr := .sort (.param sfPolyWitU)

/-- Concrete compound DAG-shared polymorphic expression `(Sort u) (Sort u)`. -/
@[expose] def sfPolyWitAppPoly : LkExpr := .app sfPolyWitSortU sfPolyWitSortU

end

private def objU : LkHeapObj :=
  { hdr := { lkMkCtorHdr 2 2 8 with rc := 3#32 }, cap := 32,
    pay := .ctor [1#64, 1#64] (scalarToBytes i64 sfPolyWitU.hash) }

private def objParamU (pU : BitVec 64) : LkHeapObj :=
  { hdr := { lkMkCtorHdr 4 1 8 with rc := 4#32 }, cap := 32,
    pay := .ctor [pU] (scalarToBytes i64 (LkLevel.param sfPolyWitU).data) }

private def objLvl1 : LkHeapObj :=
  { hdr := { lkMkCtorHdr 1 1 8 with rc := 2#32 }, cap := 32,
    pay := .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data) }

private def objSortU (pParamU : BitVec 64) : LkHeapObj :=
  { hdr := { lkMkCtorHdr 3 1 8 with rc := 1#32 }, cap := 32,
    pay := .ctor [pParamU] (scalarToBytes i64 sfPolyWitSortU.data) }

private def objSortU2 (pParamU : BitVec 64) : LkHeapObj :=
  { hdr := { lkMkCtorHdr 3 1 8 with rc := 2#32 }, cap := 32,
    pay := .ctor [pParamU] (scalarToBytes i64 sfPolyWitSortU.data) }

private def objAppPoly (pSortU2 : BitVec 64) : LkHeapObj :=
  { hdr := { lkMkCtorHdr 5 2 8 with rc := 1#32 }, cap := 32,
    pay := .ctor [pSortU2, pSortU2] (scalarToBytes i64 sfPolyWitAppPoly.data) }

private def objCons1 (hd : BitVec 64) : LkHeapObj :=
  { hdr := { lkMkCtorHdr 1 2 0 with rc := 1#32 }, cap := 32,
    pay := .ctor [hd, 1#64] [] }

/-! ## 2. Private Finite-`Mem 64` Block & MultiHeap Extraction Helpers -/

private theorem at_append_sep_w {P Q : Mem 64 → Prop} {bs1 bs2 : List UInt8}
    {p q : BitVec 64} {n1 n2 : Nat}
    (h1len : bs1.length = n1) (h2len : bs2.length = n2)
    (hle : n1 + n2 ≤ 2 ^ 64) (hq : p + BitVec.ofNat 64 n1 = q)
    (h1 : P (bs1.At p)) (h2 : Q (bs2.At q)) : (P ⋆ Q) ((bs1 ++ bs2).At p) := by
  have hlen : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  rw [← hq, ← h1len] at h2; rw [List.At_append bs1 bs2 p hlen]
  exact sep_iff.mpr ⟨bs1.At p, bs2.At (p + BitVec.ofNat 64 bs1.length), rfl,
    List.disjoint_At_append bs1 bs2 p hlen, h1, h2⟩

private theorem i32_pair_at_w (p : BitVec 64) (a b : BitVec 32) :
    (cell (t := i32) p a ⋆ cell (t := i32) (p + 4#64) b)
      ((bytesOf (t := i32) [a, b]).At p) := by
  have h := array_bytes (t := i32) p [a, b] (by simp [Ty.bytes, Ty.size])
  rw [array_cons, array_cons, array_nil, sep_emp] at h; exact h

private theorem array64_2_cells_w (p a b : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b) ((bytes64 [a, b]).At p) := by
  have h := array64_bytes p [a, b] (by simp)
  rw [array64_cons, array64_cons, array64_nil, sep_emp] at h; exact h

private theorem array64_3_cells_w (p a b c : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) ((bytes64 [a, b, c]).At p) := by
  have h := array64_bytes p [a, b, c] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ cell64 (p + 8#64 + 8#64) c)) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_4_cells_w (p a b c d : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆ cell64 (p + 24#64) d)
      ((bytes64 [a, b, c, d]).At p) := by
  have h := array64_bytes p [a, b, c, d] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ (cell64 (p + 8#64 + 8#64) c ⋆
    cell64 (p + 8#64 + 8#64 + 8#64) d))) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_5_cells_w (p a b c d e : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆
     cell64 (p + 24#64) d ⋆ cell64 (p + 32#64) e) ((bytes64 [a, b, c, d, e]).At p) := by
  have h := array64_bytes p [a, b, c, d, e] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons,
    array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ (cell64 (p + 8#64 + 8#64) c ⋆
    (cell64 (p + 8#64 + 8#64 + 8#64) d ⋆ cell64 (p + 8#64 + 8#64 + 8#64 + 8#64) e)))) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_6_cells_w (p a b c d e f : BitVec 64) :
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

private theorem obj32_1c8s_mem_w (hdr : LeanObjHdr) (c0 v : BitVec 64) (p : BitVec 64) :
    let obj : LkHeapObj := { hdr := hdr, cap := 32, pay := .ctor [c0] (scalarToBytes i64 v) }
    ∃ mObj, obj.atPtr p mObj ∧ region p 32 mObj := by
  intro obj
  let bs : List UInt8 := bytes64 [hdr.toWord, c0] ++ scalarToBytes i64 v ++ List.replicate 8 0
  have hsc : (scalarToBytes i64 v).length = 8 := scalarToBytes_length i64 v
  have hlen : bs.length = 32 := by simp [bs, bytes64_length, hsc]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h2 : bytes (p + 16#64) (scalarToBytes i64 v) ((scalarToBytes i64 v).At (p + 16#64)) := rfl
  have h3 : region (p + 24#64) 8 ((List.replicate 8 0).At (p + 24#64)) :=
    ⟨List.replicate 8 0, List.length_replicate, rfl⟩
  have s2 := at_append_sep_w (n1 := 8) (n2 := 8) hsc List.length_replicate (by decide)
    (by rw [BitVec.add_assoc]; rfl) h2 h3
  have s1 := at_append_sep_w (n1 := 16) (n2 := 16) (by simp [bytes64_length])
    (by simp [hsc]) (by decide) rfl (array64_2_cells_w p hdr.toWord c0) s2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [obj, bs] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil, hsc,
    List.append_assoc]
  fperm s1

private theorem obj32_2c8s_mem_w (hdr : LeanObjHdr) (c0 c1 v : BitVec 64) (p : BitVec 64) :
    let obj : LkHeapObj := { hdr := hdr, cap := 32, pay := .ctor [c0, c1] (scalarToBytes i64 v) }
    ∃ mObj, obj.atPtr p mObj ∧ region p 32 mObj := by
  intro obj
  let bs : List UInt8 := bytes64 [hdr.toWord, c0, c1] ++ scalarToBytes i64 v
  have hsc : (scalarToBytes i64 v).length = 8 := scalarToBytes_length i64 v
  have hlen : bs.length = 32 := by simp [bs, bytes64_length, hsc]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h2 : bytes (p + 24#64) (scalarToBytes i64 v) ((scalarToBytes i64 v).At (p + 24#64)) := rfl
  have s1 := at_append_sep_w (n1 := 24) (n2 := 8) (by simp [bytes64_length]) hsc (by decide)
    rfl (array64_3_cells_w p hdr.toWord c0 c1) h2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [obj, bs] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil, hsc,
    Nat.sub_self, region_zero]
  rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl]; fperm s1

private theorem obj32_2c0s_mem_w (hdr : LeanObjHdr) (c0 c1 : BitVec 64) (p : BitVec 64) :
    let obj : LkHeapObj := { hdr := hdr, cap := 32, pay := .ctor [c0, c1] [] }
    ∃ mObj, obj.atPtr p mObj ∧ region p 32 mObj := by
  intro obj
  let bs : List UInt8 := bytes64 [hdr.toWord, c0, c1] ++ List.replicate 8 0
  have hlen : bs.length = 32 := by simp [bs, bytes64_length]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h3 : region (p + 24#64) 8 ((List.replicate 8 0).At (p + 24#64)) :=
    ⟨List.replicate 8 0, List.length_replicate, rfl⟩
  have s1 := at_append_sep_w (n1 := 24) (n2 := 8) (by simp [bytes64_length])
    List.length_replicate (by decide) rfl (array64_3_cells_w p hdr.toWord c0 c1) h3
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [obj, bs] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  simp only [array64_cons, array64_nil, bytes_nil, sep_emp, List.length_cons, List.length_nil]
  rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl]; fperm s1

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
  rw [h1, h2, show mh + 8#64 + 8#64 = mh + 16#64 by rw [BitVec.add_assoc]; rfl,
    h3, show mh + 16#64 + 512#64 = mh + 528#64 by rw [BitVec.add_assoc]; rfl,
    h4, show mh + 528#64 + 512#64 = mh + 1040#64 by rw [BitVec.add_assoc]; rfl] at hm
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

private theorem wit_add_and_alloc32_w (regs : List RegionEntry) {live : AllocMap}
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
  obtain ⟨⟨_, ⟨⟩⟩, m1, hm1⟩ := mheap_run_step_w (fn := c0_mheap_add_region)
    (mem_c0Mheap_w (by simp [c0_mheap_fns]))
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
  have hcap32 : allocCap (32#64 : BitVec 64).toNat = 32 := by decide
  obtain ⟨⟨p, ⟨⟩⟩, m2, hp0, hpal, hnone, regs', hgeom, hm2⟩ :=
    mheap_run_step_w (fn := c0_mheap_malloc) (mem_c0Mheap_w (by simp [c0_mheap_fns]))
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
          · subst hcapAc; rw [hcap32] at hm2; exact ⟨hp0, hpal, hnone, regs', hgeom, hm2⟩⟩)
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

private def regionChainW (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => region base 33500 ⋆ regionChainW (base + 0x10000#64) n

private def ptrRegListW : List (BitVec 64) → Mem 64 → Prop
  | [] => emp
  | p :: ps => region p 32 ⋆ ptrRegListW ps

private def liveMapOfListW : List (BitVec 64) → AllocMap
  | [] => AllocMap.empty
  | p :: ps => (liveMapOfListW ps).insert p 32

private theorem liveMapOfListW_mem {p : BitVec 64} :
    ∀ {ps : List (BitVec 64)}, p ∈ ps → liveMapOfListW ps p = some 32
  | [], h => by cases h
  | q :: qs, h => by
    unfold liveMapOfListW AllocMap.insert
    by_cases hpq : p = q
    · rw [ite_eq_left hpq]
    · rw [ite_eq_right hpq]; exact liveMapOfListW_mem (by
        rcases List.mem_cons.mp h with rfl | h'; exact absurd rfl hpq; exact h')

private theorem liveMapOfListW_none {p : BitVec 64} :
    ∀ {ps : List (BitVec 64)}, p ∉ ps → liveMapOfListW ps p = none
  | [], _ => rfl
  | q :: qs, h => by
    unfold liveMapOfListW AllocMap.insert
    have hpq : p ≠ q := fun heq => h (heq ▸ List.mem_cons_self)
    rw [ite_eq_right hpq]
    exact liveMapOfListW_none (fun h' => h (List.mem_cons_of_mem q h'))

private theorem regionChainW_of_slab (base : BitVec 64) :
    ∀ n, base.toNat + n * 0x10000 < 2 ^ 64 →
      ∃ F, ∀ m, region base (n * 0x10000) m → (regionChainW base n ⋆ F) m
  | 0, _ => ⟨emp, fun _ h => by
      simpa [regionChainW, region_zero, sep_emp] using h⟩
  | n + 1, hfit => by
    have hnext : (base + 0x10000#64).toNat = base.toNat + 0x10000 := by
      rw [BitVec.toNat_add, show (0x10000#64 : BitVec 64).toNat = 0x10000 by decide,
        Nat.mod_eq_of_lt (by omega)]
    obtain ⟨F', hF'⟩ := regionChainW_of_slab (base + 0x10000#64) n (by omega)
    refine ⟨region (base + 33500#64) 32036 ⋆ F', fun m hm => ?_⟩
    rw [show (n + 1) * 0x10000 = 33500 + (32036 + n * 0x10000) by omega] at hm
    rw [region_split (by omega), region_split (by omega)] at hm
    have hadd : base + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = base + 0x10000#64 := by
      rw [BitVec.add_assoc]; congr 1
    rw [hadd] at hm
    have h1 := sep_mono (P := region (base + 0x10000#64) (n * 0x10000))
      (fun _ => hF' _) (by fperm hm :
        (region (base + 0x10000#64) (n * 0x10000) ⋆
          (region base 33500 ⋆ region (base + 33500#64) 32036)) m)
    unfold regionChainW; fperm h1

private theorem wit_extract_chain_w (n : Nat) :
    ∀ (base : BitVec 64) (regs : List RegionEntry) (ps : List (BitVec 64))
      (F : Mem 64 → Prop) (m : Mem 64),
      regs.length + n ≤ mheapMaxRegions →
      0 < base.toNat → base.toNat % 0x10000 = 0 → base.toNat + n * 0x10000 < 2 ^ 64 →
      (∀ r ∈ regs, r.base.toNat + r.cap ≤ base.toNat) →
      (MultiHeapInv sfuWitRt regs (liveMapOfListW ps) ⋆ regionChainW base n ⋆ F) m →
      ∃ (qs : List (BitVec 64)) (regs' : List RegionEntry) (m' : Mem 64),
        qs.length = n ∧ qs.Nodup ∧ (∀ q ∈ qs, q ∉ ps) ∧
        (∀ q ∈ qs, q ≠ 0#64 ∧ q.toNat % 16 = 0 ∧ isTaggedScalar q = false) ∧
        (MultiHeapInv sfuWitRt regs' (liveMapOfListW (qs ++ ps)) ⋆ ptrRegListW qs ⋆ F) m' := by
  induction n with
  | zero =>
    intro _ regs ps F m _ _ _ _ _ hm
    exact ⟨[], regs, m, rfl, List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h),
      by simpa [regionChainW, ptrRegListW] using hm⟩
  | succ k ih =>
    intro base regs ps F m hlen hpos hmod hfit hbelow hm
    unfold regionChainW at hm
    have hbaseNe0 : base ≠ 0#64 := fun h => by subst h; simp at hpos
    have hpad0 : initPad base = 0 := by
      unfold initPad; rw [ite_eq_right hbaseNe0]
      have h16 : base.toNat % 16 = 0 := by omega
      simp [h16]
    obtain ⟨p, regs1, m1, hp0, hpal, hpns, hpnone, hmem1, hlen1, hm1⟩ :=
      wit_add_and_alloc32_w regs (base := base) (F := regionChainW (base + 0x10000#64) k ⋆ F)
        (by omega) (by omega) hpad0 (fun r hr => Or.inr (hbelow r hr)) (by fperm hm)
    have hpNotIn : p ∉ ps := fun hin => by rw [liveMapOfListW_mem hin] at hpnone; cases hpnone
    have hbaseN : (base + 0x10000#64).toNat = base.toNat + 0x10000 := by
      rw [BitVec.toNat_add, show (0x10000#64 : BitVec 64).toNat = 0x10000 by decide,
        Nat.mod_eq_of_lt (by omega)]
    have hbelow1 : ∀ r ∈ regs1, r.base.toNat + r.cap ≤ (base + 0x10000#64).toNat := fun r hr => by
      rcases hmem1 r hr with ⟨hb, hc⟩ | ⟨r0, hr0, hb, hc⟩
      · rw [hb, hc, hbaseN]; omega
      · have h0 := hbelow r0 hr0; rw [hb, hc, hbaseN]; omega
    obtain ⟨qs, regs2, m2, hqLen, hqNd, hqNotIn, hqProp, hm2⟩ :=
      ih (base + 0x10000#64) regs1 (p :: ps) (region p 32 ⋆ F) m1
        (by omega) (by omega) (by omega) (by omega) hbelow1 (by fperm hm1)
    have hpNotQ : p ∉ qs := fun hq => hqNotIn p hq List.mem_cons_self
    have hliveEq : liveMapOfListW (qs ++ p :: ps) = liveMapOfListW ((qs ++ [p]) ++ ps) := by
      rw [List.append_assoc, List.singleton_append]
    have hptrEq : ∀ (G : Mem 64 → Prop) m',
        (ptrRegListW qs ⋆ region p 32 ⋆ G) m' → (ptrRegListW (qs ++ [p]) ⋆ G) m' := by
      have go : ∀ (xs : List (BitVec 64)) (G : Mem 64 → Prop) m',
          (ptrRegListW xs ⋆ region p 32 ⋆ G) m' → (ptrRegListW (xs ++ [p]) ⋆ G) m' := by
        intro xs; induction xs with
        | nil => intro G m' h; simp only [ptrRegListW, List.nil_append, emp_sep] at h ⊢; fperm h
        | cons x xt iht =>
          intro G m' h; simp only [ptrRegListW, List.cons_append] at h ⊢
          have h1 := iht (region x 32 ⋆ G) m' (by fperm h); fperm h1
      exact go qs
    refine ⟨qs ++ [p], regs2, m2, by simp [hqLen],
      List.nodup_append.mpr ⟨hqNd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
        fun a ha b hb hab => by rw [List.mem_singleton.mp hb] at hab; exact hpNotQ (hab ▸ ha)⟩,
      fun q hq => by
        rcases List.mem_append.mp hq with h1 | h2
        · exact fun hin => hqNotIn q h1 (List.mem_cons_of_mem p hin)
        · rw [List.mem_singleton.mp h2]; exact hpNotIn,
      fun q hq => by
        rcases List.mem_append.mp hq with h1 | h2
        · exact hqProp q h1
        · rw [List.mem_singleton.mp h2]; exact ⟨hp0, hpal, hpns⟩,
      ?_⟩
    rw [← hliveEq]
    have h2 := hptrEq (MultiHeapInv sfuWitRt regs2 (liveMapOfListW (qs ++ p :: ps)) ⋆ F) m2
      (by fperm hm2)
    fperm h2

private theorem wit_extract_9_blocks_w :
    ∃ (p0 p1 p2 p3 p4 p5 p6 p7 p8 : BitVec 64) (regs : List RegionEntry) (m0 : Mem 64),
      let ps := [p0, p1, p2, p3, p4, p5, p6, p7, p8]
      ps.Nodup ∧ (∀ q ∈ ps, q ≠ 0#64 ∧ q.toNat % 16 = 0 ∧ isTaggedScalar q = false) ∧
      (MultiHeapInv sfuWitRt regs (liveMapOfListW ps) ⋆
        region p0 32 ⋆ region p1 32 ⋆ region p2 32 ⋆ region p3 32 ⋆ region p4 32 ⋆
        region p5 32 ⋆ region p6 32 ⋆ region p7 32 ⋆ region p8 32 ⋆
        region (sfuWitRt + 1552#64) 504) m0 := by
  let slab0 : Mem 64 := (List.replicate 0xB0000 (0 : UInt8)).At 0#64
  have h0 : region 0#64 0xB0000 slab0 := ⟨List.replicate 0xB0000 0, List.length_replicate, rfl⟩
  have hSum : (0xB0000 : Nat) = 0x10000 + (1552 + (504 + (63480 + 9 * 0x10000))) := by omega
  rw [hSum, region_split (by omega), region_split (by omega), region_split (by omega),
    region_split (by omega)] at h0
  have a1 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x10000 = sfuWitRt := by decide
  have a2 : sfuWitRt + BitVec.ofNat 64 1552 + BitVec.ofNat 64 504 + BitVec.ofNat 64 63480 =
      0x20000#64 := by decide
  rw [a1, a2] at h0
  obtain ⟨Fch, hFch⟩ := regionChainW_of_slab 0x20000#64 9 (by decide)
  let Rsl : Mem 64 → Prop :=
    region 0#64 0x10000 ⋆ region (sfuWitRt + 1552#64 + 504#64) 63480 ⋆ Fch
  have h0' : (mheapSlot sfuWitRt ⋆ (regionChainW 0x20000#64 9 ⋆
      (region (sfuWitRt + 1552#64) 504 ⋆ Rsl))) slab0 := by
    have hstep1 := sep_mono (P := region 0x20000#64 (9 * 0x10000)) (fun _ => hFch _)
      (by fperm h0 : (region 0x20000#64 (9 * 0x10000) ⋆
        (region 0#64 0x10000 ⋆ region sfuWitRt 1552 ⋆ region (sfuWitRt + 1552#64) 504 ⋆
         region (sfuWitRt + 1552#64 + 504#64) 63480)) slab0)
    have hstep2 := sep_mono (P := region sfuWitRt 1552) (fun _ => region_to_mheapSlot_w sfuWitRt)
      (by dsimp only [Rsl]; fperm hstep1 :
        (region sfuWitRt 1552 ⋆ (regionChainW 0x20000#64 9 ⋆
          (region (sfuWitRt + 1552#64) 504 ⋆ Rsl))) slab0)
    fperm hstep2
  have hSat := c0MultiHeapEnv_sat.right
  obtain ⟨_, m1, hm1⟩ := mheap_run_step_w (fn := c0_mheap_init)
    (mem_c0Mheap_w (by simp [c0_mheap_fns]))
    (has_c0_mheap_init hSat (sfuWitRt, ()) slab0
      (fun () m1 => (MultiHeapInv sfuWitRt [] AllocMap.empty ⋆
        (regionChainW 0x20000#64 9 ⋆ (region (sfuWitRt + 1552#64) 504 ⋆ Rsl))) m1) _
      ⟨_, h0', fun _ h => h⟩)
  obtain ⟨qs, regs, m2, hqLen, hqNd, _, hqProp, hm2⟩ :=
    wit_extract_chain_w 9 0x20000#64 [] [] (region (sfuWitRt + 1552#64) 504 ⋆ Rsl) m1
      (by decide) (by decide) (by decide) (by decide) (fun _ h => by cases h) (by fperm hm1)
  match qs, hqLen, hqNd, hqProp, hm2 with
  | [p0, p1, p2, p3, p4, p5, p6, p7, p8], _, hqNd, hqProp, hm2 =>
    rw [List.append_nil] at hm2
    simp only [ptrRegListW, sep_emp] at hm2
    have hsplit : ((MultiHeapInv sfuWitRt regs
        (liveMapOfListW [p0, p1, p2, p3, p4, p5, p6, p7, p8]) ⋆
        region p0 32 ⋆ region p1 32 ⋆ region p2 32 ⋆ region p3 32 ⋆ region p4 32 ⋆
        region p5 32 ⋆ region p6 32 ⋆ region p7 32 ⋆ region p8 32 ⋆
        region (sfuWitRt + 1552#64) 504) ⋆ Rsl) m2 := by fperm hm2
    rcases sep_iff.mp hsplit with ⟨mFin, _, _, _, hmFin, _⟩
    exact ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, regs, mFin, hqNd, hqProp, hmFin⟩

private theorem witTail504_ok_w :
    let rm9 : LkRtMeta :=
      { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 9, liveMpzLimbs := 0,
        oomDrops := 0 }
    ∃ mT, (lkRtMetaMem sfuWitRt rm9 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
      sfuWitEmptyCaches.mem sfuWitSt ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
        0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
      lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
      lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆
      cell64 sfaWitFvars 0#64) mT ∧ region (sfuWitRt + 1552#64) 504 mT := by
  intro rm9
  let metaBytes9 : List UInt8 := bytes64 [0#64, 0#64, 0#64, 9#64, 0#64, 0#64]
  let fvBytes : List UInt8 := bytes64 [0#64]
  let tail504 : List UInt8 :=
    metaBytes9 ++ sfaWitStBytes ++ sfuWitTcBytes sfuWitHooks ++ sfuWitEnvBytes ++
      sfuWitHooksBytes ++ fvBytes
  have hMeta9 : lkRtMetaMem sfuWitRt rm9 (metaBytes9.At (sfuWitRt + 1552#64)) := by
    unfold lkRtMetaMem; dsimp only [rm9, metaBytes9]
    have h := array64_6_cells_w (sfuWitRt + 1552#64) 0#64 0#64 0#64 9#64 0#64 0#64
    rw [show sfuWitRt + 1552#64 + 8#64 = sfuWitRt + 1560#64 by decide,
      show sfuWitRt + 1552#64 + 16#64 = sfuWitRt + 1568#64 by decide,
      show sfuWitRt + 1552#64 + 24#64 = sfuWitRt + 1576#64 by decide,
      show sfuWitRt + 1552#64 + 32#64 = sfuWitRt + 1584#64 by decide,
      show sfuWitRt + 1552#64 + 40#64 = sfuWitRt + 1592#64 by decide] at h; fperm h
  have hSt : (cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
      sfuWitEmptyCaches.mem sfuWitSt ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64)) (sfaWitStBytes.At sfuWitSt) := by
    have hEM : ∀ p, sfuWitEmptyMap.mem p ((bytes64 [0#64, 0#64, 0#64]).At p) := fun p => by
      unfold UnivTcCicEnvWpInv.SfMapState.mem sfuWitEmptyMap lkExprMapHdrMem lkExprMapBufFoot
      simp only [↓reduceIte, sep_emp]; exact array64_3_cells_w p 0#64 0#64 0#64
    have hEP : ∀ p, sfuWitEmptyPset.mem p ((bytes64 [0#64, 0#64, 0#64]).At p) := fun p => by
      unfold UnivTcCicEnvWpInv.SfPsetState.mem sfuWitEmptyPset lkExprPsetHdrMem lkExprPsetBufFoot
      simp only [↓reduceIte, sep_emp]; exact array64_3_cells_w p 0#64 0#64 0#64
    have hNg : lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64
        ((bytes64 [1#64, 0#64]).At (sfuWitSt + 24#64)) := by
      unfold lkNameGenMem; have h := array64_2_cells_w (sfuWitSt + 24#64) 1#64 0#64; fperm h
    have hVer : cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64)
        ((bytes64 [lkTcEnvVerTag sfuWitEnvP 0#64]).At (sfuWitSt + 208#64)) := by
      have h := array64_bytes (sfuWitSt + 208#64) [lkTcEnvVerTag sfuWitEnvP 0#64] (by simp)
      rw [array64_cons, array64_nil, sep_emp] at h; exact h
    have r8 := at_append_sep_w (n1 := 24) (n2 := 8) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (hEP (sfuWitSt + 184#64)) hVer
    have r7 := at_append_sep_w (n1 := 24) (n2 := 32) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (hEP (sfuWitSt + 160#64)) r8
    have r6 := at_append_sep_w (n1 := 24) (n2 := 56) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (hEM (sfuWitSt + 136#64)) r7
    have r5 := at_append_sep_w (n1 := 24) (n2 := 80) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (hEM (sfuWitSt + 112#64)) r6
    have r4 := at_append_sep_w (n1 := 24) (n2 := 104) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (hEM (sfuWitSt + 88#64)) r5
    have r3 := at_append_sep_w (n1 := 24) (n2 := 128) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (hEM (sfuWitSt + 64#64)) r4
    have r2 := at_append_sep_w (n1 := 24) (n2 := 152) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (hEM (sfuWitSt + 40#64)) r3
    have r1 := at_append_sep_w (n1 := 16) (n2 := 176) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) hNg r2
    have r0 := at_append_sep_w (n1 := 24) (n2 := 192) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide)
      (array64_3_cells_w sfuWitSt sfuWitRt 0#64 sfuWitEnvP) r1
    unfold SfTcCaches.mem sfuWitEmptyCaches; dsimp only [sfaWitStBytes]
    simp only [List.append_assoc]; fperm r0
  have hTc : lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
      0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ((sfuWitTcBytes sfuWitHooks).At sfuWitTc) := by
    have s4 := at_append_sep_w (n1 := 8) (n2 := 40)
      (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length]) (by decide)
      (by decide) (i32_pair_at_w (sfuWitTc + 72#64) 0#32 0#32)
      (array64_5_cells_w (sfuWitTc + 80#64) 0#64 0#64 0#64 sfuWitHooks 1024#64)
    have s3 := at_append_sep_w (n1 := 32) (n2 := 48) (by simp [bytes64_length])
      (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide)
      (array64_4_cells_w (sfuWitTc + 40#64) 1#64 0#64 100#64 100#64) s4
    have s2 := at_append_sep_w (n1 := 8) (n2 := 80)
      (by simp [bytesOf_length, Ty.bytes, Ty.size])
      (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide)
      (i32_pair_at_w (sfuWitTc + 32#64) 0#32 0#32) s3
    have s1 := at_append_sep_w (n1 := 32) (n2 := 88) (by simp [bytes64_length])
      (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide)
      (array64_4_cells_w sfuWitTc sfuWitSt 1#64 0#64 0#64) s2
    unfold lkTypeCheckerMem TypeChecker.LocalCtxProofs.lkLocalCtxMem
      TypeChecker.EngineProofs.lkKernelDiagMem; dsimp only [sfuWitTcBytes]
    rw [show sfuWitTc + 8#64 + 8#64 = sfuWitTc + 16#64 by decide,
      show sfuWitTc + 8#64 + 16#64 = sfuWitTc + 24#64 by decide,
      show sfuWitTc + 72#64 + 8#64 = sfuWitTc + 80#64 by decide,
      show sfuWitTc + 72#64 + 16#64 = sfuWitTc + 88#64 by decide,
      show sfuWitTc + 72#64 + 24#64 = sfuWitTc + 96#64 by decide]
    rw [show sfuWitTc + 32#64 + 4#64 = sfuWitTc + 36#64 by decide,
      show sfuWitTc + 40#64 + 8#64 = sfuWitTc + 48#64 by decide,
      show sfuWitTc + 40#64 + 16#64 = sfuWitTc + 56#64 by decide,
      show sfuWitTc + 40#64 + 24#64 = sfuWitTc + 64#64 by decide,
      show sfuWitTc + 72#64 + 4#64 = sfuWitTc + 76#64 by decide,
      show sfuWitTc + 80#64 + 8#64 = sfuWitTc + 88#64 by decide,
      show sfuWitTc + 80#64 + 16#64 = sfuWitTc + 96#64 by decide,
      show sfuWitTc + 80#64 + 24#64 = sfuWitTc + 104#64 by decide,
      show sfuWitTc + 80#64 + 32#64 = sfuWitTc + 112#64 by decide] at s1
    simp only [List.append_assoc]; fperm s1
  have hEnv : lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty
      (sfuWitEnvBytes.At sfuWitEnvP) := by
    have s2 := at_append_sep_w (n1 := 8) (n2 := 24)
      (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length]) (by decide)
      (by decide) (i32_pair_at_w (sfuWitEnvP + 32#64) 0#32 0#32)
      (array64_3_cells_w (sfuWitEnvP + 40#64) 0#64 0#64 0#64)
    have s1 := at_append_sep_w (n1 := 32) (n2 := 32) (by simp [bytes64_length])
      (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide)
      (array64_4_cells_w sfuWitEnvP 0#64 0#64 0#64 0#64) s2
    rw [show sfuWitEnvP + 32#64 + 4#64 = sfuWitEnvP + 36#64 by decide,
      show sfuWitEnvP + 40#64 + 8#64 = sfuWitEnvP + 48#64 by decide,
      show sfuWitEnvP + 40#64 + 16#64 = sfuWitEnvP + 56#64 by decide] at s1
    have hM : (lkEnvStructMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
        cell64 (sfuWitEnvP + 40#64) 0#64 ⋆ cell64 (sfuWitEnvP + 48#64) 0#64 ⋆
        cell64 (sfuWitEnvP + 56#64) 0#64 ⋆
        (if (0#64 : BitVec 64) = 0#64 then emp else lkEnvEntriesMem 0#64 []))
        (sfuWitEnvBytes.At sfuWitEnvP) := by
      rw [ite_eq_left rfl, sep_emp]; unfold lkEnvStructMem
      dsimp only [sfuWitEnvBytes]; simp only [List.append_assoc]; fperm s1
    refine ⟨⟨by decide, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#32, 0#32, [],
        rfl, rfl, rfl, fun h => absurd rfl h, (fun _ h _ => by cases h),
        (fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h), hM⟩,
      ⟨_, by fperm hM⟩, fun cap Rc hcap hc0 => ?_⟩
    have h8 : (cell64 (sfuWitEnvP + 8#64) 0#64 ⋆
        (cell64 sfuWitEnvP 0#64 ⋆ cell64 (sfuWitEnvP + 16#64) 0#64 ⋆
         cell64 (sfuWitEnvP + 24#64) 0#64 ⋆ cell (t := i32) (sfuWitEnvP + 32#64) 0#32 ⋆
         cell (t := i32) (sfuWitEnvP + 36#64) 0#32 ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
         cell64 (sfuWitEnvP + 48#64) 0#64 ⋆ cell64 (sfuWitEnvP + 56#64) 0#64))
        (sfuWitEnvBytes.At sfuWitEnvP) := by
      rw [ite_eq_left rfl, sep_emp] at hM; unfold lkEnvStructMem at hM; fperm hM
    exact absurd (Option.some.inj ((loadVal_cell64 hcap).symm.trans (loadVal_cell64 h8))) hc0
  have hHk : lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64
      (sfuWitHooksBytes.At sfuWitHooks) := by
    have s2 := at_append_sep_w (n1 := 8) (n2 := 24)
      (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length]) (by decide)
      (by decide) (i32_pair_at_w (sfuWitHooks + 16#64) 0#32 1#32)
      (array64_3_cells_w (sfuWitHooks + 24#64) 0#64 0#64 0#64)
    have s1 := at_append_sep_w (n1 := 16) (n2 := 32) (by simp [bytes64_length])
      (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide)
      (array64_2_cells_w sfuWitHooks 0x90000#64 0#64) s2
    rw [show sfuWitHooks + 16#64 + 4#64 = sfuWitHooks + 20#64 by decide,
      show sfuWitHooks + 24#64 + 8#64 = sfuWitHooks + 32#64 by decide,
      show sfuWitHooks + 24#64 + 16#64 = sfuWitHooks + 40#64 by decide] at s1
    unfold lkAccelHooksMem; dsimp only [sfuWitHooksBytes]; simp only [List.append_assoc]; fperm s1
  have hFv : cell64 sfaWitFvars 0#64 (fvBytes.At sfaWitFvars) := by
    have h := array64_bytes sfaWitFvars [0#64] (by simp)
    rw [array64_cons, array64_nil, sep_emp] at h; exact h
  have hStL : sfaWitStBytes.length = 216 := by simp [sfaWitStBytes, bytes64_length]
  have hTcL : (sfuWitTcBytes sfuWitHooks).length = 120 := by
    simp [sfuWitTcBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have hEnL : sfuWitEnvBytes.length = 64 := by
    simp [sfuWitEnvBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have hHkL : sfuWitHooksBytes.length = 48 := by
    simp [sfuWitHooksBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have h56 := at_append_sep_w (n1 := 48) (n2 := 8) hHkL (by simp [fvBytes, bytes64_length])
    (by decide) (by decide) hHk hFv
  have h456 := at_append_sep_w (n1 := 64) (n2 := 56) hEnL
    (by rw [List.length_append, hHkL]; simp [fvBytes, bytes64_length])
    (by decide) (by decide) hEnv h56
  have h3456 := at_append_sep_w (n1 := 120) (n2 := 120) hTcL
    (by rw [List.length_append, List.length_append, hEnL, hHkL]; simp [fvBytes, bytes64_length])
    (by decide) (by decide) hTc h456
  have h23456 := at_append_sep_w (n1 := 216) (n2 := 240) hStL
    (by rw [List.length_append, List.length_append, List.length_append, hTcL, hEnL, hHkL]
        simp [fvBytes, bytes64_length]) (by decide) (by decide) hSt h3456
  have h123456 := at_append_sep_w (n1 := 48) (n2 := 456) (by simp [metaBytes9, bytes64_length])
    (by rw [List.length_append, List.length_append, List.length_append, List.length_append,
          hStL, hTcL, hEnL, hHkL]; simp [fvBytes, bytes64_length])
    (by decide) (by decide) hMeta9 h23456
  refine ⟨tail504.At (sfuWitRt + 1552#64),
    by dsimp only [tail504]; simp only [List.append_assoc]; fperm h123456,
    ⟨tail504, by simp [tail504, metaBytes9, fvBytes, bytes64_length, hStL, hTcL, hEnL, hHkL], rfl⟩⟩

private theorem not_liveExprIn_obj_w {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    (hp : H p = some o)
    (htag : o.hdr.tag.toNat = 1 ∧ o.hdr.other.toNat = 2 ∨
      o.hdr.tag.toNat = 2 ∧ o.hdr.other.toNat = 2 ∨
      o.hdr.tag.toNat = 4 ∧ o.hdr.other.toNat = 1 ∨
      o = objLvl1)
    (e : LkExpr) : ¬ LiveExprIn H p e := by
  intro he
  have hObjTag : ∀ tag objs sc, LkTwoZoneCtor H LkPersistMap.empty p tag objs sc →
      o.hdr.tag.toNat = tag ∧ o.hdr.other.toNat = objs.length ∧ o.pay = .ctor objs sc := by
    intro tag objs sc hc
    rcases hc.2.2 with ⟨o', ho', ht, ho, hpay⟩ | ⟨_, h, _⟩
    · rw [hp] at ho'; cases ho'; exact ⟨ht, ho, hpay⟩
    · simp [LkPersistMap.empty] at h
  cases e with
  | fvar id =>
    rcases he with ⟨fidp, hc, hfid⟩; obtain ⟨ht, ho, hpay⟩ := hObjTag 1 [fidp] _ hc
    rcases htag with ⟨_, h2⟩ | ⟨h2, _⟩ | ⟨h4, _⟩ | rfl
    · simp at ho; omega
    · omega
    · omega
    · simp only [objLvl1, LkObjPayload.ctor.injEq, List.cons.injEq, and_true] at hpay
      rcases hpay with ⟨rfl, hscEq⟩
      have hidA : id = .anonymous := by
        cases id with
        | anonymous => rfl
        | str _ _ | num _ _ =>
          rcases hfid with ⟨_, _, hcN, _, _⟩; exact absurd hcN.2.1 (by decide)
      subst hidA; exact absurd hscEq (by decide)
  | mvar _ =>
    rcases he with ⟨_, hc, _⟩; obtain ⟨ht, ho, _⟩ := hObjTag 2 [_] _ hc
    rcases htag with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h4, _⟩ | rfl
    · omega
    · simp at ho; omega
    · omega
    · simp [objLvl1, lkMkCtorHdr] at ht
  | const _ _ =>
    rcases he with ⟨_, _, hc, _⟩; obtain ⟨ht, ho, _⟩ := hObjTag 4 [_, _] _ hc
    rcases htag with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, h1⟩ | rfl
    · omega
    · omega
    · simp at ho; omega
    · simp [objLvl1, lkMkCtorHdr] at ht
  | bvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; obtain ⟨ht, _, _⟩ := hObjTag _ _ _ hc
    rcases htag with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h4, _⟩ | rfl <;>
      first | omega | (simp [objLvl1, lkMkCtorHdr] at ht)
  | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; obtain ⟨ht, _, _⟩ := hObjTag _ _ _ hc
    rcases htag with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h4, _⟩ | rfl <;>
      first | omega | (simp [objLvl1, lkMkCtorHdr] at ht)
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; obtain ⟨ht, _, _⟩ := hObjTag _ _ _ hc
    rcases htag with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h4, _⟩ | rfl <;>
      first | omega | (simp [objLvl1, lkMkCtorHdr] at ht)
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; obtain ⟨ht, _, _⟩ := hObjTag _ _ _ hc
    rcases htag with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h4, _⟩ | rfl <;>
      first | omega | (simp [objLvl1, lkMkCtorHdr] at ht)

private theorem sfPolyWit_base_inv :
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pU pParamU pSortU pAppPoly pLps pUs1 pUsU : BitVec 64)
      (R0 : BitVec 64 → Nat) (H0 : LkHeapMap) (oSU : LkHeapObj) (m0 : Mem 64),
      let cfg := sfuWitCfgModeV budC oc
      let Fr0 : SfAssemblyFrame := ⟨⟨AllocMap.empty, cell64 sfaWitFvars 0#64⟩, none⟩
      SfStrictTcInvHAt cfg sfMissCodeSpecEnv SfFVarStore.empty H0 R0 Fr0 .empty [] 100 m0 ∧
      LiveNameIn H0 pU sfPolyWitU ∧
      LiveLevelIn H0 pParamU (.param sfPolyWitU) ∧
      LiveExprIn H0 pAppPoly sfPolyWitAppPoly ∧
      LiveExprIn H0 pSortU sfPolyWitSortU ∧
      LiveLpsIn H0 pLps [sfPolyWitU] ∧
      LiveLevelsIn H0 pUs1 [.succ .zero] ∧
      H0 pSortU = some oSU ∧ oSU.hdr.rc = 1#32 ∧ R0 pSortU = 1 ∧
      LkTwoZoneCtor H0 LkPersistMap.empty pSortU 3 [pParamU]
        (scalarToBytes i64 sfPolyWitSortU.data) ∧
      LkTwoZoneCtor H0 LkPersistMap.empty pParamU 4 [pU]
        (scalarToBytes i64 (LkLevel.param sfPolyWitU).data) ∧
      LkTwoZoneCtor H0 LkPersistMap.empty pLps 1 [pU, 1#64] [] ∧
      LkTwoZoneCtor H0 LkPersistMap.empty pUsU 1 [pParamU, 1#64] [] := by
  obtain ⟨budC, oc, _⟩ := sfUnifiedCicMeta_empty
  obtain ⟨pU, pParamU, pLvl1, pSortU, pSortU2, pAppPoly, pLps, pUs1, pUsU, regs, mRaw,
    hNd, hProp, hmRaw⟩ := wit_extract_9_blocks_w
  let ps : List (BitVec 64) := [pU, pParamU, pLvl1, pSortU, pSortU2, pAppPoly, pLps, pUs1, pUsU]
  have hPairNe : ∀ {a b : BitVec 64}, a ∈ ps → b ∈ ps → a ≠ b → b ≠ a := fun _ _ h => Ne.symm h
  have hNdU := hNd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNdU
  obtain ⟨⟨h01, h02, h03, h04, h05, h06, h07, h08⟩,
    ⟨h12, h13, h14, h15, h16, h17, h18⟩, ⟨h23, h24, h25, h26, h27, h28⟩,
    ⟨h34, h35, h36, h37, h38⟩, ⟨h45, h46, h47, h48⟩, ⟨h56, h57, h58⟩,
    ⟨h67, h68⟩, h78, _⟩ := hNdU
  let oU := objU; let oPU := objParamU pU; let oL1 := objLvl1
  let oSU := objSortU pParamU; let oSU2 := objSortU2 pParamU; let oApp := objAppPoly pSortU2
  let oLps := objCons1 pU; let oUs1 := objCons1 pLvl1; let oUsU := objCons1 pParamU
  let H0 : LkHeapMap :=
    ((((((((LkHeapMap.empty.insert pU oU).insert pParamU oPU).insert pLvl1 oL1).insert
      pSortU oSU).insert pSortU2 oSU2).insert pAppPoly oApp).insert pLps oLps).insert
      pUs1 oUs1).insert pUsU oUsU
  obtain ⟨mU, hUm, hUr⟩ := obj32_2c8s_mem_w oU.hdr 1#64 1#64 sfPolyWitU.hash pU
  obtain ⟨mPU, hPUm, hPUr⟩ := obj32_1c8s_mem_w oPU.hdr pU (LkLevel.param sfPolyWitU).data pParamU
  obtain ⟨mL1, hL1m, hL1r⟩ := obj32_1c8s_mem_w oL1.hdr 1#64 (LkLevel.succ .zero).data pLvl1
  obtain ⟨mSU, hSUm, hSUr⟩ := obj32_1c8s_mem_w oSU.hdr pParamU sfPolyWitSortU.data pSortU
  obtain ⟨mSU2, hSU2m, hSU2r⟩ := obj32_1c8s_mem_w oSU2.hdr pParamU sfPolyWitSortU.data pSortU2
  obtain ⟨mApp, hAppm, hAppr⟩ :=
    obj32_2c8s_mem_w oApp.hdr pSortU2 pSortU2 sfPolyWitAppPoly.data pAppPoly
  obtain ⟨mLps, hLpsm, hLpsr⟩ := obj32_2c0s_mem_w oLps.hdr pU 1#64 pLps
  obtain ⟨mUs1, hUs1m, hUs1r⟩ := obj32_2c0s_mem_w oUs1.hdr pLvl1 1#64 pUs1
  obtain ⟨mUsU, hUsUm, hUsUr⟩ := obj32_2c0s_mem_w oUsU.hdr pParamU 1#64 pUsU
  obtain ⟨mT, hTm, hTr⟩ := witTail504_ok_w
  obtain ⟨m1, hm1⟩ := region_replace_w (F := MultiHeapInv sfuWitRt regs (liveMapOfListW ps) ⋆
    region pParamU 32 ⋆ region pLvl1 32 ⋆ region pSortU 32 ⋆ region pSortU2 32 ⋆
    region pAppPoly 32 ⋆ region pLps 32 ⋆ region pUs1 32 ⋆ region pUsU 32 ⋆
    region (sfuWitRt + 1552#64) 504) (by fperm hmRaw) mU hUm hUr
  obtain ⟨m2, hm2⟩ := region_replace_w (F := MultiHeapInv sfuWitRt regs (liveMapOfListW ps) ⋆
    oU.atPtr pU ⋆ region pLvl1 32 ⋆ region pSortU 32 ⋆ region pSortU2 32 ⋆
    region pAppPoly 32 ⋆ region pLps 32 ⋆ region pUs1 32 ⋆ region pUsU 32 ⋆
    region (sfuWitRt + 1552#64) 504) (by fperm hm1) mPU hPUm hPUr
  obtain ⟨m3, hm3⟩ := region_replace_w (F := MultiHeapInv sfuWitRt regs (liveMapOfListW ps) ⋆
    oU.atPtr pU ⋆ oPU.atPtr pParamU ⋆ region pSortU 32 ⋆ region pSortU2 32 ⋆
    region pAppPoly 32 ⋆ region pLps 32 ⋆ region pUs1 32 ⋆ region pUsU 32 ⋆
    region (sfuWitRt + 1552#64) 504) (by fperm hm2) mL1 hL1m hL1r
  obtain ⟨m4, hm4⟩ := region_replace_w (F := MultiHeapInv sfuWitRt regs (liveMapOfListW ps) ⋆
    oU.atPtr pU ⋆ oPU.atPtr pParamU ⋆ oL1.atPtr pLvl1 ⋆ region pSortU2 32 ⋆
    region pAppPoly 32 ⋆ region pLps 32 ⋆ region pUs1 32 ⋆ region pUsU 32 ⋆
    region (sfuWitRt + 1552#64) 504) (by fperm hm3) mSU hSUm hSUr
  obtain ⟨m5, hm5⟩ := region_replace_w (F := MultiHeapInv sfuWitRt regs (liveMapOfListW ps) ⋆
    oU.atPtr pU ⋆ oPU.atPtr pParamU ⋆ oL1.atPtr pLvl1 ⋆ oSU.atPtr pSortU ⋆
    region pAppPoly 32 ⋆ region pLps 32 ⋆ region pUs1 32 ⋆ region pUsU 32 ⋆
    region (sfuWitRt + 1552#64) 504) (by fperm hm4) mSU2 hSU2m hSU2r
  obtain ⟨m6, hm6⟩ := region_replace_w (F := MultiHeapInv sfuWitRt regs (liveMapOfListW ps) ⋆
    oU.atPtr pU ⋆ oPU.atPtr pParamU ⋆ oL1.atPtr pLvl1 ⋆ oSU.atPtr pSortU ⋆ oSU2.atPtr pSortU2 ⋆
    region pLps 32 ⋆ region pUs1 32 ⋆ region pUsU 32 ⋆
    region (sfuWitRt + 1552#64) 504) (by fperm hm5) mApp hAppm hAppr
  obtain ⟨m7, hm7⟩ := region_replace_w (F := MultiHeapInv sfuWitRt regs (liveMapOfListW ps) ⋆
    oU.atPtr pU ⋆ oPU.atPtr pParamU ⋆ oL1.atPtr pLvl1 ⋆ oSU.atPtr pSortU ⋆ oSU2.atPtr pSortU2 ⋆
    oApp.atPtr pAppPoly ⋆ region pUs1 32 ⋆ region pUsU 32 ⋆
    region (sfuWitRt + 1552#64) 504) (by fperm hm6) mLps hLpsm hLpsr
  obtain ⟨m8, hm8⟩ := region_replace_w (F := MultiHeapInv sfuWitRt regs (liveMapOfListW ps) ⋆
    oU.atPtr pU ⋆ oPU.atPtr pParamU ⋆ oL1.atPtr pLvl1 ⋆ oSU.atPtr pSortU ⋆ oSU2.atPtr pSortU2 ⋆
    oApp.atPtr pAppPoly ⋆ oLps.atPtr pLps ⋆ region pUsU 32 ⋆
    region (sfuWitRt + 1552#64) 504) (by fperm hm7) mUs1 hUs1m hUs1r
  obtain ⟨m9, hm9⟩ := region_replace_w (F := MultiHeapInv sfuWitRt regs (liveMapOfListW ps) ⋆
    oU.atPtr pU ⋆ oPU.atPtr pParamU ⋆ oL1.atPtr pLvl1 ⋆ oSU.atPtr pSortU ⋆ oSU2.atPtr pSortU2 ⋆
    oApp.atPtr pAppPoly ⋆ oLps.atPtr pLps ⋆ oUs1.atPtr pUs1 ⋆
    region (sfuWitRt + 1552#64) 504) (by fperm hm8) mUsU hUsUm hUsUr
  obtain ⟨m0, hm0⟩ := region_replace_w (F := MultiHeapInv sfuWitRt regs (liveMapOfListW ps) ⋆
    oU.atPtr pU ⋆ oPU.atPtr pParamU ⋆ oL1.atPtr pLvl1 ⋆ oSU.atPtr pSortU ⋆ oSU2.atPtr pSortU2 ⋆
    oApp.atPtr pAppPoly ⋆ oLps.atPtr pLps ⋆ oUs1.atPtr pUs1 ⋆ oUsU.atPtr pUsU)
    (by fperm hm9) mT hTm hTr
  have hH_UsU : H0 pUsU = some oUsU := by simp [H0, LkHeapMap.insert]
  have hH_Us1 : H0 pUs1 = some oUs1 := by simp [H0, LkHeapMap.insert, h78]
  have hH_Lps : H0 pLps = some oLps := by simp [H0, LkHeapMap.insert, h67, h68]
  have hH_App : H0 pAppPoly = some oApp := by simp [H0, LkHeapMap.insert, h56, h57, h58]
  have hH_SU2 : H0 pSortU2 = some oSU2 := by simp [H0, LkHeapMap.insert, h45, h46, h47, h48]
  have hH_SU : H0 pSortU = some oSU := by simp [H0, LkHeapMap.insert, h34, h35, h36, h37, h38]
  have hH_L1 : H0 pLvl1 = some oL1 := by simp [H0, LkHeapMap.insert, h23, h24, h25, h26, h27, h28]
  have hH_PU : H0 pParamU = some oPU := by
    simp [H0, LkHeapMap.insert, h12, h13, h14, h15, h16, h17, h18]
  have hH_U : H0 pU = some oU := by
    simp [H0, LkHeapMap.insert, h01, h02, h03, h04, h05, h06, h07, h08]
  have hH_cases : ∀ q o, H0 q = some o →
      (q = pU ∧ o = oU) ∨ (q = pParamU ∧ o = oPU) ∨ (q = pLvl1 ∧ o = oL1) ∨
      (q = pSortU ∧ o = oSU) ∨ (q = pSortU2 ∧ o = oSU2) ∨ (q = pAppPoly ∧ o = oApp) ∨
      (q = pLps ∧ o = oLps) ∨ (q = pUs1 ∧ o = oUs1) ∨ (q = pUsU ∧ o = oUsU) := by
    intro q o hq
    by_cases e8 : q = pUsU
    · subst e8; rw [hH_UsU] at hq; injection hq with e; exact by simp [e]
    by_cases e7 : q = pUs1
    · subst e7; rw [hH_Us1] at hq; injection hq with e; exact by simp [e]
    by_cases e6 : q = pLps
    · subst e6; rw [hH_Lps] at hq; injection hq with e; exact by simp [e]
    by_cases e5 : q = pAppPoly
    · subst e5; rw [hH_App] at hq; injection hq with e; exact by simp [e]
    by_cases e4 : q = pSortU2
    · subst e4; rw [hH_SU2] at hq; injection hq with e; exact by simp [e]
    by_cases e3 : q = pSortU
    · subst e3; rw [hH_SU] at hq; injection hq with e; exact by simp [e]
    by_cases e2 : q = pLvl1
    · subst e2; rw [hH_L1] at hq; injection hq with e; exact by simp [e]
    by_cases e1 : q = pParamU
    · subst e1; rw [hH_PU] at hq; injection hq with e; exact by simp [e]
    by_cases e0 : q = pU
    · subst e0; rw [hH_U] at hq; injection hq with e; exact by simp [e]
    simp [H0, LkHeapMap.insert, LkHeapMap.empty, e8, e7, e6, e5, e4, e3, e2, e1, e0] at hq
  have hdomA : ∀ q, (∃ o, H0 q = some o) ↔ q ∈ ps := fun q => by
    constructor
    · rintro ⟨o, ho⟩
      rcases hH_cases q o ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [ps]
    · intro hq; simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, hH_U⟩
      · exact ⟨_, hH_PU⟩
      · exact ⟨_, hH_L1⟩
      · exact ⟨_, hH_SU⟩
      · exact ⟨_, hH_SU2⟩
      · exact ⟨_, hH_App⟩
      · exact ⟨_, hH_Lps⟩
      · exact ⟨_, hH_Us1⟩
      · exact ⟨_, hH_UsU⟩
  have hscU : (scalarToBytes i64 sfPolyWitU.hash).length = 8 := scalarToBytes_length i64 _
  have hscPU : (scalarToBytes i64 (LkLevel.param sfPolyWitU).data).length = 8 :=
    scalarToBytes_length i64 _
  have hscL1 : (scalarToBytes i64 (LkLevel.succ .zero).data).length = 8 :=
    scalarToBytes_length i64 _
  have hscSU : (scalarToBytes i64 sfPolyWitSortU.data).length = 8 := scalarToBytes_length i64 _
  have hscApp : (scalarToBytes i64 sfPolyWitAppPoly.data).length = 8 := scalarToBytes_length i64 _
  have hObjWf : ∀ q o, H0 q = some o →
      q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
      liveMapOfListW ps q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ q ∧ liveMapOfListW ps mpD = some lcap := by
    intro q o hq
    have hp := hProp q ((hdomA q).mp ⟨o, hq⟩)
    have hlv := liveMapOfListW_mem ((hdomA q).mp ⟨o, hq⟩)
    rcases hH_cases q o hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨hp.1, hp.2.2, hp.2.1,
        by try dsimp only [oU, oPU, oL1, oSU, oSU2, oApp, oLps, oUs1, oUsU,
             objU, objParamU, objLvl1, objSortU, objSortU2, objAppPoly, objCons1]; decide,
        hlv,
        ⟨by try dsimp only [oU, oPU, oL1, oSU, oSU2, oApp, oLps, oUs1, oUsU,
              objU, objParamU, objLvl1, objSortU, objSortU2, objAppPoly, objCons1]; decide,
         by simp [oU, oPU, oL1, oSU, oSU2, oApp, oLps, oUs1, oUsU,
           objU, objParamU, objLvl1, objSortU, objSortU2, objAppPoly, objCons1, lkMkCtorHdr],
         by simp only [List.length_cons, List.length_nil]; decide,
         by simp [oU, oPU, oL1, oSU, oSU2, oApp, oLps, oUs1, oUsU,
           objU, objParamU, objLvl1, objSortU, objSortU2, objAppPoly, objCons1, lkMkCtorHdr,
           hscU, hscPU, hscL1, hscSU, hscApp],
         by try dsimp only [oU, oPU, oL1, oSU, oSU2, oApp, oLps, oUs1, oUsU,
              objU, objParamU, objLvl1, objSortU, objSortU2, objAppPoly, objCons1]; decide⟩,
        fun _ _ h => by cases h⟩
  let rm9 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 9, liveMpzLimbs := 0, oomDrops := 0 }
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
  have hObjsAt : (MultiHeapInv sfuWitRt regs (liveMapOfListW ps) ⋆ lkRtMetaMem sfuWitRt rm9 ⋆
      lkDelStackMem rm9 [] [] 0 ⋆ lkHeapObjsMem H0 ps ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ Frest) m0 := by
    unfold lkDelStackMem
    simp only [ps, lkHeapObjsMem, hH_U, hH_PU, hH_L1, hH_SU, hH_SU2, hH_App, hH_Lps, hH_Us1,
      hH_UsU, rm9, ↓reduceIte, sep_emp]
    have h1 : (LkPersistMem LkPersistMap.empty ⋆
        (MultiHeapInv sfuWitRt regs (liveMapOfListW ps) ⋆ lkRtMetaMem sfuWitRt rm9 ⋆
         oU.atPtr pU ⋆ oPU.atPtr pParamU ⋆ oL1.atPtr pLvl1 ⋆ oSU.atPtr pSortU ⋆
         oSU2.atPtr pSortU2 ⋆ oApp.atPtr pAppPoly ⋆ oLps.atPtr pLps ⋆ oUs1.atPtr pUs1 ⋆
         oUsU.atPtr pUsU ⋆ Frest)) m0 := by
      refine sep_mono (fun _ h => ⟨[], List.nodup_nil, fun _ => by simp [LkPersistMap.empty],
        fun _ _ h0 => by simp [LkPersistMap.empty] at h0, h⟩) ?_
      change (emp ⋆ _) m0; rw [emp_sep]; dsimp only [Frest, rm9]; fperm hm0
    dsimp only [rm9] at h1 ⊢; fperm h1
  have hTwoZone : (LkTwoZoneExtInv sfuWitRt H0 LkPersistMap.empty AllocMap.empty ⋆ Frest) m0 := by
    have hCore : (LkZoneCoreInv sfuWitRt H0 [] LkHeapMap.empty 0 AllocMap.empty 0 ⋆
        (LkPersistMem LkPersistMap.empty ⋆ Frest)) m0 :=
      sep_mono (fun _ hc =>
        ⟨regs, liveMapOfListW ps, rm9, ps, [], 0, hNd, List.nodup_nil, (fun _ => Or.inr rfl),
         hdomA, (fun _ => by simp [LkHeapMap.empty]), rfl, Nat.le_refl 0, Nat.le_refl 0, rfl,
         (fun _ => ⟨rfl, rfl, rfl⟩), (fun h => absurd h (by decide)),
         (fun _ _ h => by simp [AllocMap.empty] at h),
         (fun q o ho => by
           rcases ho with h1 | h2
           · exact hObjWf q o h1
           · simp [LkHeapMap.empty] at h2),
         (fun q => by
           constructor
           · rintro ⟨c, hq⟩
             by_cases hin : q ∈ ps
             · exact Or.inl hin
             · rw [liveMapOfListW_none hin] at hq; cases hq
           · rintro (hq | hq | ⟨h0, _⟩ | ⟨_, hq⟩ | ⟨r, o, lc, hr, hmp⟩)
             · exact ⟨32, liveMapOfListW_mem hq⟩
             · cases hq
             · cases h0
             · cases hq
             · rcases hr with h1 | h2
               · rcases hH_cases r o h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
                   ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                   simp [oU, oPU, oL1, oSU, oSU2, oApp, oLps, oUs1, oUsU,
                     objU, objParamU, objLvl1, objSortU, objSortU2, objAppPoly, objCons1,
                     LkObjPayload.mpzBuf?] at hmp
               · simp [LkHeapMap.empty] at h2),
         hc⟩) (by fperm hObjsAt)
    exact sep_mono (fun _ h => ⟨fun _ => Or.inr rfl, h⟩) (by fperm hCore)
  have hwfH : LkHeapWf H0 := fun q o hq => let hw := hObjWf q o hq; ⟨hw.1, hw.2.1⟩
  have hCtor : ∀ q o tag objs sc, H0 q = some o → o.hdr.tag.toNat = tag →
      o.hdr.other.toNat = objs.length → o.pay = .ctor objs sc →
      LkTwoZoneCtor H0 LkPersistMap.empty q tag objs sc := fun q o tag objs sc hq ht ho hp =>
    ⟨(hwfH q o hq).1, (hwfH q o hq).2, Or.inl ⟨o, hq, ht, ho, hp⟩⟩
  have hCU : LkTwoZoneCtor H0 LkPersistMap.empty pU 2 [1#64, 1#64]
      (scalarToBytes i64 sfPolyWitU.hash) := hCtor pU oU 2 [1#64, 1#64] _ hH_U rfl rfl rfl
  have hCPU : LkTwoZoneCtor H0 LkPersistMap.empty pParamU 4 [pU]
      (scalarToBytes i64 (LkLevel.param sfPolyWitU).data) :=
    hCtor pParamU oPU 4 [pU] _ hH_PU rfl rfl rfl
  have hCL1 : LkTwoZoneCtor H0 LkPersistMap.empty pLvl1 1 [1#64]
      (scalarToBytes i64 (LkLevel.succ .zero).data) :=
    hCtor pLvl1 oL1 1 [1#64] _ hH_L1 rfl rfl rfl
  have hCSU : LkTwoZoneCtor H0 LkPersistMap.empty pSortU 3 [pParamU]
      (scalarToBytes i64 sfPolyWitSortU.data) := hCtor pSortU oSU 3 [pParamU] _ hH_SU rfl rfl rfl
  have hCSU2 : LkTwoZoneCtor H0 LkPersistMap.empty pSortU2 3 [pParamU]
      (scalarToBytes i64 sfPolyWitSortU.data) := hCtor pSortU2 oSU2 3 [pParamU] _ hH_SU2 rfl rfl rfl
  have hCApp : LkTwoZoneCtor H0 LkPersistMap.empty pAppPoly 5 [pSortU2, pSortU2]
      (scalarToBytes i64 sfPolyWitAppPoly.data) :=
    hCtor pAppPoly oApp 5 [pSortU2, pSortU2] _ hH_App rfl rfl rfl
  have hCLps : LkTwoZoneCtor H0 LkPersistMap.empty pLps 1 [pU, 1#64] [] :=
    hCtor pLps oLps 1 [pU, 1#64] [] hH_Lps rfl rfl rfl
  have hCUs1 : LkTwoZoneCtor H0 LkPersistMap.empty pUs1 1 [pLvl1, 1#64] [] :=
    hCtor pUs1 oUs1 1 [pLvl1, 1#64] [] hH_Us1 rfl rfl rfl
  have hCUsU : LkTwoZoneCtor H0 LkPersistMap.empty pUsU 1 [pParamU, 1#64] [] :=
    hCtor pUsU oUsU 1 [pParamU, 1#64] [] hH_UsU rfl rfl rfl
  have hLiveU : LiveNameIn H0 pU sfPolyWitU :=
    ⟨1#64, 1#64, hCU, rfl, Or.inl (Or.inl ⟨by decide, rfl⟩)⟩
  have hLivePU : LiveLevelIn H0 pParamU (.param sfPolyWitU) := ⟨pU, hCPU, hLiveU⟩
  have hLiveL1 : LiveLevelIn H0 pLvl1 (.succ .zero) := ⟨1#64, hCL1, rfl⟩
  have hLiveSU : LiveExprIn H0 pSortU sfPolyWitSortU :=
    ⟨pParamU, hCSU, hLivePU, by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hLiveSU2 : LiveExprIn H0 pSortU2 sfPolyWitSortU :=
    ⟨pParamU, hCSU2, hLivePU, by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hLiveApp : LiveExprIn H0 pAppPoly sfPolyWitAppPoly :=
    ⟨pSortU2, pSortU2, hCApp, hLiveSU2, hLiveSU2⟩
  have hLiveLps : LiveLpsIn H0 pLps [sfPolyWitU] := ⟨pU, 1#64, hCLps, hLiveU, rfl⟩
  have hLiveUs1 : LiveLevelsIn H0 pUs1 [.succ .zero] := ⟨pLvl1, 1#64, hCUs1, hLiveL1, rfl⟩
  have hndH : LkHeapNoDanglingH H0 := fun q o hq c hc => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      (simp only [oU, oPU, oL1, oSU, oSU2, oApp, oLps, oUs1, oUsU,
        objU, objParamU, objLvl1, objSortU, objSortU2, objAppPoly, objCons1,
        LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
       rcases hc with rfl | rfl <;>
         first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr ⟨_, hH_U⟩)
               | exact Or.inr (Or.inr ⟨_, hH_PU⟩) | exact Or.inr (Or.inr ⟨_, hH_L1⟩)
               | exact Or.inr (Or.inr ⟨_, hH_SU2⟩))
  have htcH : LkHeapTcWf 16 H0 :=
    ⟨(fun q o _ _ _ _ _ hq hpy => by
       rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
         ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy),
     hndH,
     fun p e he => by
       obtain ⟨o, ho⟩ := UnivTcWhnfDeepWpBase.liveExprIn_heap_some he
       rcases hH_cases p o ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
         ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
       · exact False.elim (not_liveExprIn_obj_w hH_U (Or.inr (Or.inl ⟨rfl, rfl⟩)) e he)
       · exact False.elim (not_liveExprIn_obj_w hH_PU (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) e he)
       · exact False.elim (not_liveExprIn_obj_w hH_L1 (Or.inr (Or.inr (Or.inr rfl))) e he)
       · rw [liveExprIn_func hwfH he hLiveSU]; exact ⟨by decide, trivial⟩
       · rw [liveExprIn_func hwfH he hLiveSU2]; exact ⟨by decide, trivial⟩
       · rw [liveExprIn_func hwfH he hLiveApp]; exact ⟨by decide, ⟨trivial, trivial⟩⟩
       · exact False.elim (not_liveExprIn_obj_w hH_Lps (Or.inl ⟨rfl, rfl⟩) e he)
       · exact False.elim (not_liveExprIn_obj_w hH_Us1 (Or.inl ⟨rfl, rfl⟩) e he)
       · exact False.elim (not_liveExprIn_obj_w hH_UsU (Or.inl ⟨rfl, rfl⟩) e he)⟩
  have hmpzH : UnivTcWhnfDeepWpBase.LkHeapMpzWf H0 := fun q o _ _ _ _ _ hq hpy => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy
  have hmpzBH : LkHeapMpzBoundWf H0 := fun q o _ _ _ _ _ hq hpy => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy
  have hcs0H : ∀ q o, H0 q = some o → LkObjCsSzWf o := fun q o hq objs sc hpy => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      (injection hpy with h1 h2; subst h1; subst h2
       dsimp only [oU, oPU, oL1, oSU, oSU2, oApp, oLps, oUs1, oUsU,
         objU, objParamU, objLvl1, objSortU, objSortU2, objAppPoly, objCons1,
         lkMkCtorHdr, lkCtorAlignedSize, lkAlign8, lkCtorRawSize,
         List.length_cons, List.length_nil]
       first | (rw [hscU]; exact ⟨by decide, by decide⟩)
             | (rw [hscPU]; exact ⟨by decide, by decide⟩)
             | (rw [hscL1]; exact ⟨by decide, by decide⟩)
             | (rw [hscSU]; exact ⟨by decide, by decide⟩)
             | (rw [hscApp]; exact ⟨by decide, by decide⟩)
             | exact ⟨by decide, by decide⟩)
  let R0 : BitVec 64 → Nat := fun q =>
    rcUnit pU q + rcUnit pParamU q + rcUnit pLvl1 q + rcUnit pSortU q +
    rcUnit pAppPoly q + rcUnit pLps q + rcUnit pUs1 q + rcUnit pUsU q
  let cfg := sfuWitCfgModeV budC oc
  have hNe1 : ∀ q ∈ ps, q ≠ 1#64 := fun q hq heq => by
    have hns := (hProp q hq).2.2; subst heq; exact absurd hns (by decide)
  have hrcInvAt : LkRcInv H0 (fun q => (rcUnit 1#64 q + sfTcCachesMapRc sfuWitEmptyCaches q + 0 +
      rcUnit 1#64 q) + rcFull cfg.R_env R0 q) := by
    refine ⟨ps, hNd, hdomA, fun q o hq => Or.inr ?_⟩
    have hq1 := hNe1 q ((hdomA q).mp ⟨o, hq⟩)
    have h1q : 1#64 ≠ q := Ne.symm hq1
    simp only [ps, lkInDeg, hH_U, hH_PU, hH_L1, hH_SU, hH_SU2, hH_App, hH_Lps, hH_Us1, hH_UsU,
      oU, oPU, oL1, oSU, oSU2, oApp, oLps, oUs1, oUsU,
      objU, objParamU, objLvl1, objSortU, objSortU2, objAppPoly, objCons1,
      LkObjPayload.children, List.count_cons, List.count_nil, beq_iff_eq,
      rcUnit, sfTcCachesMapRc, sfMapSlotRc, sfuWitEmptyCaches,
      sfuWitEmptyMap, rcFull, cfg, sfuWitCfgModeV, R0, hq1, h1q, ↓reduceIte,
      Nat.add_zero, Nat.zero_add]
    rcases hH_cases q o hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (simp only [h01, h02, h03, h04, h05, h06, h07, h08,
         h12, h13, h14, h15, h16, h17, h18, h23, h24, h25, h26, h27, h28,
         h35, h36, h37, h38, h45, h46, h47, h48, h56, h57, h58, h67, h68, h78,
         Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h04, Ne.symm h05, Ne.symm h06, Ne.symm h07,
         Ne.symm h08, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15, Ne.symm h16, Ne.symm h17,
         Ne.symm h18, Ne.symm h23, Ne.symm h24, Ne.symm h25, Ne.symm h26, Ne.symm h27, Ne.symm h28,
         Ne.symm h34, Ne.symm h35, Ne.symm h36, Ne.symm h37, Ne.symm h38,
         Ne.symm h56, Ne.symm h57, Ne.symm h58, Ne.symm h67, Ne.symm h68,
         Ne.symm h78, ↓reduceIte]
       dsimp only [oU, oPU, oL1, oSU, oSU2, oApp, oLps, oUs1, oUsU,
         objU, objParamU, objLvl1, objSortU, objSortU2, objAppPoly, objCons1]
       decide)
  have hR0_SU : R0 pSortU = 1 := by
    dsimp only [R0, rcUnit]
    simp [Ne.symm h03, Ne.symm h13, Ne.symm h23, h35, h36, h37, h38]
  have hRlive : ∀ p, rcSupp (fun q => (rcUnit 1#64 q + sfTcCachesMapRc sfuWitEmptyCaches q + 0 +
      rcUnit 1#64 q) + rcFull cfg.R_env R0 q) p → LkLiveObjAtH H0 p := by
    intro p hp; unfold rcSupp rcUnit sfTcCachesMapRc sfMapSlotRc rcFull at hp
    simp only [sfuWitEmptyCaches, sfuWitEmptyMap, cfg, sfuWitCfgModeV, R0, rcUnit] at hp
    by_cases h1 : p = 1#64; · subst h1; exact Or.inr (Or.inl (by decide))
    by_cases h0 : p = pU; · subst h0; exact Or.inr (Or.inr ⟨_, hH_U⟩)
    by_cases hPU : p = pParamU; · subst hPU; exact Or.inr (Or.inr ⟨_, hH_PU⟩)
    by_cases hL1 : p = pLvl1; · subst hL1; exact Or.inr (Or.inr ⟨_, hH_L1⟩)
    by_cases hSU : p = pSortU; · subst hSU; exact Or.inr (Or.inr ⟨_, hH_SU⟩)
    by_cases hApp : p = pAppPoly; · subst hApp; exact Or.inr (Or.inr ⟨_, hH_App⟩)
    by_cases hLps : p = pLps; · subst hLps; exact Or.inr (Or.inr ⟨_, hH_Lps⟩)
    by_cases hUs1 : p = pUs1; · subst hUs1; exact Or.inr (Or.inr ⟨_, hH_Us1⟩)
    by_cases hUsU : p = pUsU; · subst hUsU; exact Or.inr (Or.inr ⟨_, hH_UsU⟩)
    simp only [h1, h0, hPU, hL1, hSU, hApp, hLps, hUs1, hUsU, ↓reduceIte] at hp; omega
  have hCachesWf : SfUnifiedCachesWf (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty []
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
      (by dsimp only [Frest] at hTwoZone; fperm hTwoZone :
        (lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ _) m0)
    dsimp only [cfg, sfuWitCfgModeV] at hEnvLift ⊢; rw [hEnvLift]; fperm hH
  let Fr0 : SfAssemblyFrame := ⟨⟨AllocMap.empty, cell64 sfaWitFvars 0#64⟩, none⟩
  have hAt0 : SfStrictTcInvHAt cfg sfMissCodeSpecEnv SfFVarStore.empty H0 R0 Fr0 .empty [] 100 m0 :=
    ⟨⟨lkExtFramed_empty _,
      ⟨1#64, 0#64, 0#32, 1#64, 0#64, 100#64, 100#64, 0#32, 0#32, 0#64, 0#64, 0#64⟩,
      sfuWitEmptyCaches, fun _ => 0, 1#64, 0#64, .anonymous,
      (fun _ => Or.inr rfl), ⟨hwfH, hndH, htcH, hmpzH, hmpzBH, hcs0H, hrcInvAt, hRlive⟩,
      hCachesWf, (by decide), sfCtxCompatCastB_empty, trivial, rfl, rfl, Or.inl rfl, rfl, hMem0⟩,
     fun _ h => by cases h⟩
  exact ⟨budC, oc, pU, pParamU, pSortU, pAppPoly, pLps, pUs1, pUsU, R0, H0, oSU, m0,
    hAt0, hLiveU, hLivePU, hLiveApp, hLiveSU, hLiveLps, hLiveUs1, hH_SU, rfl, hR0_SU,
    hCSU, hCPU, hCLps, hCUsU⟩

/-! ## 3. Concrete `0`-Hypothesis (`isForall = false`) Polymorphic Execution & Refutation -/

public section

/-- **Wave-E6 Concrete `0`-Hypothesis (`isForall = false`) Polymorphic Execution & Obstruction
Witness in Closed `725`-Fn `sfPolyInstMasterEnv`:**
1. Certifies closed `725`-fn `sfPolyInstMasterEnv_sound` (backed 100% by `sfMasterTcCbMod.fns`,
   `0` mocks, `0` `Env.override`, `0` `LkBaseWorld`!) + `sfPolyInstCoreFns ⊆ lkSfFullMod.fns`.
2. Constructs a real mapped `Mem 64` (`m0`) with `9` live exact finite non-stuck RC objects
   inhabiting BOTH `SfStrictTcInvHAt` (`SfStrictTcInvH`) AND `SfUnifiedTcInvAt` AND
   `SfStrictWhnfPolyDischarged`, with `sfPolyWitAppPoly.structHasLevelParam = true`,
   `[sfPolyWitU] ≠ []`, `[.succ .zero] ≠ []`, and
   - `sfPolyWitAppPoly.instantiateLParamsPure [sfPolyWitU] [.succ .zero] =
     .app (.sort (.succ .zero)) (.sort (.succ .zero))` (`≠ sfPolyWitAppPoly`!).
3. Executes real compiled `lk_expr_instantiate_lparams` directly inside closed `725`-fn
   `sfPolyInstMasterEnv RoState.empty sfMissCodeSpecEnv` on:
   - compound DAG-shared `sfPolyWitAppPoly` on `SfStrictTcInvHAt` (`rcAdd1 R0 r` + `LkHeapPin`),
   - compound DAG-shared `sfPolyWitAppPoly` on `SfUnifiedTcInvAt` (`rcAdd1 R0 r` + `LkHeapPin`),
   - `sfPolyWitSortU` on `SfStrictTcInvH`, AND
   - real compiled `lk_level_instantiate` on `.param sfPolyWitU` (`→ .succ .zero`)!
4. Simultaneously proves on the EXACT SAME concrete mapped `Mem 64`:
   **`¬ UnivTcStrictBridgeWhnf.SfStrictPolyInstBridge cfg sfMissCodeSpecEnv`**! -/
theorem sfPolyInst_concrete_poly_zero_hyp :
    let Γ := sfPolyInstMasterEnv RoState.empty sfMissCodeSpecEnv
    -- 0. Closed 725-fn `Func.wpRoInd` soundness (`0` mocks, `0` `LkBaseWorld`, `0` new fns):
    (∀ nm as bs xs m Q X, Γ nm as bs xs m Q X →
      ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd RoState.empty Γ sfMissCodeSpecEnv f.body
          (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    (∀ f ∈ sfPolyInstCoreFns, f ∈ lkSfFullMod.fns) ∧
    -- 1. Concrete genuine polymorphic transform properties:
    sfPolyWitAppPoly.structHasLevelParam = true ∧
    sfPolyWitSortU.structHasLevelParam = true ∧
    sfPolyWitAppPoly.instantiateLParamsPure [sfPolyWitU] [.succ .zero] =
      .app (.sort (.succ .zero)) (.sort (.succ .zero)) ∧
    sfPolyWitAppPoly.instantiateLParamsPure [sfPolyWitU] [.succ .zero] ≠ sfPolyWitAppPoly ∧
    -- 2. Concrete mapped `Mem 64` with exact finite non-stuck RCs + live compiled executions:
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pParamU pSortU pAppPoly pLps pUs1 : BitVec 64) (R0 : BitVec 64 → Nat)
      (H0 : LkHeapMap) (m0 : Mem 64),
      let cfg := sfuWitCfgModeV budC oc
      let Fr0 : SfAssemblyFrame := ⟨⟨AllocMap.empty, cell64 sfaWitFvars 0#64⟩, none⟩
      SfStrictTcInvHAt cfg sfMissCodeSpecEnv SfFVarStore.empty H0 R0 Fr0 .empty [] 100 m0 ∧
      SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H0
        (R0, AllocMap.empty, cell64 sfaWitFvars 0#64) .empty [] 100 m0 ∧
      SfStrictWhnfPolyDischarged cfg sfMissCodeSpecEnv ∧
      LiveExprIn H0 pAppPoly sfPolyWitAppPoly ∧
      LiveExprIn H0 pSortU sfPolyWitSortU ∧
      LiveLpsIn H0 pLps [sfPolyWitU] ∧
      LiveLevelsIn H0 pUs1 [.succ .zero] ∧
      -- Execution 1: Compound DAG-shared `lk_expr_instantiate_lparams` on `SfStrictTcInvHAt`:
      Γ "lk_expr_instantiate_lparams" t5 t1 (sfuWitRt, 0#64, pAppPoly, pLps, pUs1, ()) m0
        (fun (r, ()) m1 => ∃ H1, LkHeapPin H0 H1 ∧
          SfStrictTcInvHAt cfg sfMissCodeSpecEnv SfFVarStore.empty H1
            (if r = 0#64 then R0 else rcAdd1 R0 r) Fr0 .empty [] 100 m1 ∧
          (r ≠ 0#64 → LiveExprIn H1 r (.app (.sort (.succ .zero)) (.sort (.succ .zero)))))
        (fun _ _ _ _ => False) ∧
      -- Execution 2: Compound DAG-shared `lk_expr_instantiate_lparams` on `SfUnifiedTcInvAt`:
      Γ "lk_expr_instantiate_lparams" t5 t1 (sfuWitRt, 0#64, pAppPoly, pLps, pUs1, ()) m0
        (fun (r, ()) m1 => ∃ H1, LkHeapPin H0 H1 ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H1
            (if r = 0#64 then R0 else rcAdd1 R0 r, AllocMap.empty, cell64 sfaWitFvars 0#64)
            .empty [] 100 m1 ∧
          (r ≠ 0#64 → LiveExprIn H1 r (.app (.sort (.succ .zero)) (.sort (.succ .zero)))))
        (fun _ _ _ _ => False) ∧
      -- Execution 3: Polymorphic `lk_expr_instantiate_lparams` on `SfStrictTcInvH`:
      Γ "lk_expr_instantiate_lparams" t5 t1 (sfuWitRt, 0#64, pSortU, pLps, pUs1, ()) m0
        (fun (r, ()) m1 => ∃ H1, LkHeapPin H0 H1 ∧
          SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (r ≠ 0#64 → LiveExprIn H1 r (.sort (.succ .zero))))
        (fun _ _ _ _ => False) ∧
      -- Execution 4: Polymorphic `lk_level_instantiate` on `.param u`:
      Γ "lk_level_instantiate" t5 t1 (sfuWitRt, 0#64, pParamU, pLps, pUs1, ()) m0
        (fun (r, ()) m1 => ∃ H1, LkHeapPin H0 H1 ∧
          SfStrictTcInvHAt cfg sfMissCodeSpecEnv SfFVarStore.empty H1
            (if r = 0#64 then R0 else rcAdd1 R0 r) Fr0 .empty [] 100 m1 ∧
          (r ≠ 0#64 → LiveLevelIn H1 r (.succ .zero)))
        (fun _ _ _ _ => False) ∧
      -- Refutation: Legacy `LkBaseWorld`-based `SfStrictPolyInstBridge` is PROVABLY FALSE!
      ¬ SfStrictPolyInstBridge cfg sfMissCodeSpecEnv := by
  have hInstEq : sfPolyWitAppPoly.instantiateLParamsPure [sfPolyWitU] [.succ .zero] =
      .app (.sort (.succ .zero)) (.sort (.succ .zero)) := by
    simp [sfPolyWitAppPoly, sfPolyWitSortU, sfPolyWitU, LkExpr.instantiateLParamsPure,
      LkLevel.substParams, lkLookupParam, LkLevel.structHasParam]
  have hInstSU : sfPolyWitSortU.instantiateLParamsPure [sfPolyWitU] [.succ .zero] =
      .sort (.succ .zero) := by
    simp [sfPolyWitSortU, sfPolyWitU, LkExpr.instantiateLParamsPure,
      LkLevel.substParams, lkLookupParam, LkLevel.structHasParam]
  have hInstLvl : (LkLevel.param sfPolyWitU).substParams [sfPolyWitU] [.succ .zero] =
      .succ .zero := by
    simp [sfPolyWitU, LkLevel.substParams, lkLookupParam, LkLevel.structHasParam]
  have hInstNe : sfPolyWitAppPoly.instantiateLParamsPure [sfPolyWitU] [.succ .zero] ≠
      sfPolyWitAppPoly := by rw [hInstEq]; intro h; cases h
  refine ⟨sfPolyInstMasterEnv_sound RoState.empty sfMissCodeSpecEnv sfMissCodeSpecEnv_mono,
    sfPolyInstCoreFns_sub_lkSfFullMod, rfl, rfl, hInstEq, hInstNe, ?_⟩
  obtain ⟨budC, oc, pU, pParamU, pSortU, pAppPoly, pLps, pUs1, pUsU, R0, H0, oSU, m0,
    hAt0, hLiveU, hLivePU, hLiveApp, hLiveSU, hLiveLps, hLiveUs1, hH_SU, hrc1, hR0_SU,
    hCSU, hCPU, hCLps, hCUsU⟩ := sfPolyWit_base_inv
  let cfg := sfuWitCfgModeV budC oc
  have hUni0 : SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H0
      (R0, AllocMap.empty, cell64 sfaWitFvars 0#64) .empty [] 100 m0 := hAt0.to_sfUnifiedInvAt
  have hRedApp : lkExprLevelsReduced sfPolyWitAppPoly := by
    simp [sfPolyWitAppPoly, sfPolyWitSortU, lkExprLevelsReduced, LkLevel.IsReduced]
  have hRedSU : lkExprLevelsReduced sfPolyWitSortU := by
    simp [sfPolyWitSortU, lkExprLevelsReduced, LkLevel.IsReduced]
  have hDbUs1 : ∀ u ∈ ([LkLevel.succ .zero] : List LkLevel), u.DepthBounded := by
    intro u hu; rw [List.mem_singleton.mp hu]
    simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]
  refine ⟨budC, oc, pParamU, pSortU, pAppPoly, pLps, pUs1, R0, H0, m0,
    hAt0, hUni0, sfStrict_whnfPolyDischarged_of_polyInst cfg sfMissCodeSpecEnv,
    hLiveApp, hLiveSU, hLiveLps, hLiveUs1, ?_, ?_, ?_, ?_, ?_⟩
  · exact sfPolyInst_exprInstLparams_strictAt_master_ok sfMissCodeSpecEnv_mono hAt0
      hLiveApp hLiveLps hLiveUs1 hRedApp hDbUs1
      fun r H1 m1 hPin hm1 hr => ⟨H1, hPin, hm1, fun hr0 => hInstEq ▸ hr hr0⟩
  · exact sfPolyInst_exprInstLparams_unifiedAt_master_ok sfMissCodeSpecEnv_mono hUni0
      hLiveApp hLiveLps hLiveUs1 hRedApp hDbUs1
      fun r H1 m1 hPin hm1 hr => ⟨H1, hPin, hm1, fun hr0 => hInstEq ▸ hr hr0⟩
  · exact sfPolyInst_exprInstLparams_strict_master_ok sfMissCodeSpecEnv_mono hAt0.to_invH
      hLiveSU hLiveLps hLiveUs1 hRedSU hDbUs1
      fun r H1 m1 hPin hm1 hr => ⟨H1, hPin, hm1, fun hr0 => hInstSU ▸ hr hr0⟩
  · exact sfPolyInst_levelInst_strictAt_master_ok sfMissCodeSpecEnv_mono hAt0
      hLivePU hLiveLps hLiveUs1
      (by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth])
      (by simp [LkLevel.IsReduced]) hDbUs1
      fun r H1 m1 hPin hm1 hr => ⟨H1, hPin, hm1, fun hr0 => hInstLvl ▸ (hr hr0).1⟩
  · exact obstruct_legacy_sfStrictPolyInstBridge_false hAt0 hH_SU hrc1 hR0_SU
      hCSU hCPU hCLps hCUsU hLiveU

end

-- Compile-time `isForall = false` (`0`-hypothesis!) verification on our master witness!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let some info := env.find? ``sfPolyInst_concrete_poly_zero_hyp
    | throwError "missing sfPolyInst_concrete_poly_zero_hyp"
  if info.type.isForall then
    throwError "sfPolyInst_concrete_poly_zero_hyp must be 0-hypothesis (`isForall = false`)"

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfPolyWitU
#assert_std3 sfPolyWitSortU
#assert_std3 sfPolyWitAppPoly
#assert_std3 sfPolyInst_concrete_poly_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictWitness
