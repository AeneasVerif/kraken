/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.Abstract
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 `LocalCtx` Foundation: Real-C0 `Core` Ctor WPs, `LkRcInv` List-Steal, & `SfAlgLctxInvAt`
(`SingleFile/UnivAlgLctxWpBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) foundation for discharging ALL **5**
remaining `LocalCtx` C0 functions (`lk_lctx_mk_cdecl_fresh`, `lk_lctx_mk_ldecl_fresh`,
`lk_lctx_validate_fvars`, `lk_lctx_mk_pi`, `lk_lctx_mk_lambda`) against their REAL compiled C0
bodies in `lkSfRtLiveMod` / `lkSfFullMod` onto `LkTwoZoneExtInv` + `LkRcInv` +
`LiveVLCtxChainWfCastB` + `lkNameGenMem` (at `st + 24#64`):

1. **Exact Compiled Membership in `lkSfRtLiveMod` & `lkSfFullMod` (`t_kernel_rfl`):**
   Verifies direct membership of all `5` target `LocalCtx` functions and their `13` direct
   `LocalCtx`/`Core` callees inside `lkSfRtLiveMod.fns` and `lkSfFullMod.fns`.
2. **Generic `LkRcAcc` / `LkRcInv` Multi-Child Stealing & Heap Preservation:**
   - `rcAddList` and `lkRcAcc_alloc_steal_list`: steals arbitrary child lists `cs` into a fresh
     `rc = 1` ctor object `eo`, covering `Name.num`, `Expr.{fvar,lam,forallE,letE}`,
     `LocalDecl.{cdecl,ldecl}`, and `LocalCtx` cons nodes in ONE theorem!
   - Non-`Expr` / `fvar` / binder / `let` heap-WF preservation (`LkHeapWf`, `LkHeapNoDanglingH`,
     `LkHeapTcWf`, `LkHeapMpzWf`, `LkHeapMpzBoundWf`, `LkObjCsSzWf`).
3. **Real Compiled Stealing `Core` Constructor WPs over `lkDecExtCoreSpec`:**
   - `lk_name_mk_num_ext_wp`, `lk_expr_mk_fvar_ext_wp`, `lk_expr_mk_lam_ext_wp`,
     `lk_expr_mk_forall_ext_wp`, and `lk_expr_mk_let_ext_wp` directly on their real compiled C0
     bodies (ZERO mocks!).
4. **`LkNameGen` Global Freshness & `SfAlgLctxInvAt` Unified Invariant:**
   - `LkNameFreshForGen`, `lkNameFreshForGen_step`, `lkNameFreshForGen_self` (via
     `lkNgenAt_injective`), `LkHeapFVarsFreshForGen`, `LkVLCtxFreshForGen`,
     `LkFVarStoreFreshForGen`, and `SfFVarStoreMatchesChain` (proving `SfCtxCompatCastB`!).
   - `SfAlgLctxInvAt`: refines `SfUnifiedTcInvAt` with live `lkNameGenMem (st + 24#64) ngPfx ngIdx`
     counted in `LkRcInv`, plus `SfAlgLctxInvAt.to_unified` projection back to `SfUnifiedTcInvAt`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgLctxWpBase leaked arch imports: {arch.toList}"

private theorem mem_lctxCore_to_sfRtCore {f : Fn} (h : f ∈ lkLocalCtxCore_fns) :
    f ∈ lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_append_left _ h))))

private theorem mem_lctxOps_to_sfRtCore {f : Fn} (h : f ∈ lkLocalCtxOps_fns) :
    f ∈ lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_append_right _ h))))

private theorem mem_exprMod_to_sfRtCore {f : Fn} (h : f ∈ lkExprMod.fns) :
    f ∈ lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns, lkCoreFullMod, Core.ExprEq.lkExprEqMod]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ ?_)))))))))))))
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

private theorem mem_name_to_sfRtCore {f : Fn} (h : f ∈ lkName_fns) :
    f ∈ lkSfRtCoreEnv_fns :=
  mem_exprMod_to_sfRtCore (by
    dsimp only [lkExprMod, Core.Level.lkLevelMod, lkNameMod]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))

private theorem mem_expr_to_sfRtCore {f : Fn} (h : f ∈ lkExpr_fns) :
    f ∈ lkSfRtCoreEnv_fns :=
  mem_exprMod_to_sfRtCore (by
    dsimp only [lkExprMod]; exact List.mem_append_right _ h)

private theorem mem_sfRtLive_of_core {f : Fn} (hc : f ∈ lkSfRtCoreEnv_fns)
    (hl : lkSfRtLiveNames.contains f.name = true) : f ∈ lkSfRtLiveMod.fns :=
  List.mem_filter.mpr ⟨hc, hl⟩

private theorem mem_sfFull_of_rtLive {f : Fn} (h : f ∈ lkSfRtLiveMod.fns) :
    f ∈ lkSfFullMod.fns := by
  dsimp only [lkSfFullMod, lkSfRtLiveMod] at h ⊢
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

private theorem bv64_off0_l (p : BitVec 64) :
    p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
  change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]

private theorem bv64_off1_l (p : BitVec 64) :
    p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv64_off2_l (p : BitVec 64) :
    p + 8#64 + ((2 : BitVec 32).setWidth 64 <<< 3) = p + 24#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv64_off3_l (p : BitVec 64) :
    p + 8#64 + ((3 : BitVec 32).setWidth 64 <<< 3) = p + 32#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv64_sc_l (p : BitVec 64) (off : BitVec 32) :
    p + 8#64 + off.setWidth 64 = p + (8#64 + off.setWidth 64) :=
  BitVec.add_assoc p 8#64 (off.setWidth 64)

private theorem bv64_depth_lt_256_l (d : BitVec 64) : lkDataApproxDepth d < 256 := by
  unfold lkDataApproxDepth
  rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 255 from rfl]
  have := Nat.and_le_right (n := (d >>> (32 : Nat)).toNat) (m := 255); omega

private theorem bv64_depth_sw32_toNat_l (d : BitVec 64) :
    (((d >>> (32 : BitVec 64)) &&& 255#64).setWidth 32).toNat = lkDataApproxDepth d := by
  have hle := bv64_depth_lt_256_l d; unfold lkDataApproxDepth at hle ⊢
  change (((d >>> (32 : Nat)) &&& 255#64).setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_pred_toNat_l (x : BitVec 64) :
    (if 0 < x.toNat then x - 1#64 else 0#64).toNat = x.toNat - 1 := by
  by_cases hx : 0 < x.toNat
  · rw [ite_eq_left hx, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ x.toNat; omega)]
    rfl
  · rw [ite_eq_right hx]; change 0 = x.toNat - 1; omega

private theorem bv64_max_toNat_l (x y : BitVec 64) :
    (if y.toNat < x.toNat then x else y).toNat = Nat.max x.toNat y.toNat := by
  simp only [Nat.max_def]
  by_cases h : y.toNat < x.toNat
  · rw [ite_eq_left h]; split <;> omega
  · rw [ite_eq_right h]; split <;> omega

private theorem bv32_max_toNat_l (x y : BitVec 32) :
    (if y.toNat < x.toNat then x else y).toNat = Nat.max x.toNat y.toNat := by
  simp only [Nat.max_def]
  by_cases h : y.toNat < x.toNat
  · rw [ite_eq_left h]; split <;> omega
  · rw [ite_eq_right h]; split <;> omega

private theorem lkInDeg_congr_l {H1 H2 : LkHeapMap} :
    ∀ (addrs : List (BitVec 64)) (q : BitVec 64),
      (∀ p ∈ addrs, ∀ o1, H1 p = some o1 → ∃ o2, H2 p = some o2 ∧ o2.pay = o1.pay) →
      (∀ p ∈ addrs, H1 p = none → H2 p = none) →
      lkInDeg H1 addrs q = lkInDeg H2 addrs q
  | [], _, _, _ => rfl
  | p :: ps, q, hs, hn => by
    dsimp only [lkInDeg]
    rw [lkInDeg_congr_l ps q (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      (fun x hx => hn x (List.mem_cons_of_mem _ hx))]
    cases h1 : H1 p with
    | none => rw [hn p List.mem_cons_self h1]
    | some o1 =>
      obtain ⟨o2, h2, hp⟩ := hs p List.mem_cons_self o1 h1
      rw [h2]; dsimp only; rw [hp]

private theorem lkInDeg_insert_fresh_l {H : LkHeapMap} {r : BitVec 64} {eo : LkHeapObj}
    {addrs : List (BitVec 64)} (hr : r ∉ addrs) (q : BitVec 64) :
    lkInDeg (H.insert r eo) (r :: addrs) q = eo.pay.children.count q + lkInDeg H addrs q := by
  dsimp only [lkInDeg]; simp only [LkHeapMap.insert, ↓reduceIte]; congr 1
  refine lkInDeg_congr_l addrs q (fun p hp o1 h1 => ?_) (fun p hp h1 => ?_)
  · have hne : p ≠ r := fun h => hr (h ▸ hp)
    simp only [LkHeapMap.insert, hne, ↓reduceIte] at h1; exact ⟨o1, h1, rfl⟩
  · have hne : p ≠ r := fun h => hr (h ▸ hp)
    simp only [LkHeapMap.insert, hne, ↓reduceIte] at h1; exact h1

private theorem lkInDeg_zero_of_fresh_l {H : LkHeapMap} {addrs : List (BitVec 64)}
    {r : BitVec 64} (hnd : LkHeapNoDanglingH H) (hr0 : r ≠ 0#64)
    (hrns : isTaggedScalar r = false) (hfresh : H r = none) : lkInDeg H addrs r = 0 := by
  induction addrs with
  | nil => rfl
  | cons a tl ih =>
    simp only [lkInDeg]; cases ha : H a with
    | none => simp [ih]
    | some oa =>
      have hc0 : oa.pay.children.count r = 0 := List.count_eq_zero.mpr fun hmem => by
        rcases hnd a oa ha r hmem with h0 | hsc | ⟨_, hHr⟩
        · exact hr0 h0
        · rw [hrns] at hsc; exact Bool.noConfusion hsc
        · rw [hfresh] at hHr; cases hHr
      simp [hc0, ih]

private theorem bv64_bit_and1_eq_l (d : BitVec 64) (k : Nat) :
    ((((d >>> k) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) = (((d >>> k) &&& 1#64) == 1#64) := by
  have hlt : ((d >>> k) &&& 1#64).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]; omega
  by_cases h1 : ((d >>> k) &&& 1#64) = 1#64
  · rw [h1]; decide
  · have h0 : ((d >>> k) &&& 1#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      have hne1 : ((d >>> k) &&& 1#64).toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
      have hz : (0#64 : BitVec 64).toNat = 0 := rfl; omega
    rw [h0]; decide

private theorem bv64_or_bit_and1_l (u v : BitVec 64) (k : Nat) (hk : k < 64) :
    (((((u ||| v) >>> k) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) =
    ((((u >>> k) &&& 1#64) == 1#64) || (((v >>> k) &&& 1#64) == 1#64)) := by
  rw [bv64_bit_and1_eq_l (u ||| v) k]
  have bit1 : ∀ x : BitVec 64, (((x >>> k) &&& 1#64) == 1#64) = x.getLsbD k := by
    intro x; by_cases hb : x.getLsbD k = true
    · have h1 : ((x >>> k) &&& 1#64) = 1#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        cases i with
        | zero => simp [hk, hb]
        | succ _ => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
      rw [h1, hb]; rfl
    · have hbf : x.getLsbD k = false := Bool.eq_false_iff.mpr hb
      have h0 : ((x >>> k) &&& 1#64) = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        cases i with
        | zero =>
          rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.add_zero, hbf, Bool.false_and]
          rfl
        | succ _ => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
      rw [h0, hbf]; rfl
  rw [bit1 (u ||| v), bit1 u, bit1 v, BitVec.getLsbD_or]

private def pick4_l (b0 b1 b2 b3 : Bool) : Nat → Bool
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => false

private theorem lkExprFlagsWord_bits_l :
    ∀ (b0 b1 b2 b3 : Bool) (j : Fin 32),
      (lkExprFlagsWord b0 b1 b2 b3).getLsbD j.val = pick4_l b0 b1 b2 b3 j.val := by
  decide

private theorem bv64_flags_eq_word_l (d : BitVec 64) :
    (((d >>> 40) &&& 15#64).setWidth 32 &&& 15#32) =
      lkExprFlagsWord (lkDataHasFVar d) (lkDataHasExprMVar d) (lkDataHasLevelMVar d)
        (lkDataHasLevelParam d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have bit1 : ∀ k, k < 64 → (((d >>> k) &&& 1#64) == 1#64) = d.getLsbD k := by
    intro k hk; by_cases hb : d.getLsbD k = true
    · have h1 : ((d >>> k) &&& 1#64) = 1#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        cases j with
        | zero => simp [hk, hb]
        | succ _ => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
      rw [h1, hb]; rfl
    · have hbf : d.getLsbD k = false := Bool.eq_false_iff.mpr hb
      have h0 : ((d >>> k) &&& 1#64) = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        cases j with
        | zero =>
          rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.add_zero, hbf, Bool.false_and]
          rfl
        | succ _ => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
      rw [h0, hbf]; rfl
  unfold lkDataHasFVar lkDataHasExprMVar lkDataHasLevelMVar lkDataHasLevelParam
  rw [bit1 40 (by decide), bit1 41 (by decide), bit1 42 (by decide), bit1 43 (by decide)]
  have hfl := lkExprFlagsWord_bits_l (d.getLsbD 40) (d.getLsbD 41) (d.getLsbD 42)
    (d.getLsbD 43) ⟨i, hi⟩
  dsimp only at hfl; rw [hfl]
  by_cases h4 : i < 4
  · have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl <;> simp [pick4_l]
  · have h15 : (15#32 : BitVec 32).getLsbD i = false := by
      have : ∀ j : Fin 32, 4 ≤ j.val → (15#32 : BitVec 32).getLsbD j.val = false := by decide
      exact this ⟨i, hi⟩ (by dsimp only; omega)
    have hmatch :
        pick4_l (d.getLsbD 40) (d.getLsbD 41) (d.getLsbD 42) (d.getLsbD 43) i = false := by
      cases i with
      | zero => omega
      | succ i1 =>
        cases i1 with
        | zero => omega
        | succ i2 =>
          cases i2 with
          | zero => omega
          | succ i3 =>
            cases i3 with
            | zero => omega
            | succ _ => rfl
    rw [BitVec.getLsbD_and, h15, Bool.and_false, hmatch]

private theorem lkExprMkDataFlags_eq_mkData_l (h : BitVec 32) (bvr dp : Nat) (d : BitVec 64) :
    lkExprMkDataFlags h bvr dp (((d >>> 40) &&& 15#64).setWidth 32) =
      lkExprMkData h bvr dp (lkDataHasFVar d) (lkDataHasExprMVar d) (lkDataHasLevelMVar d)
        (lkDataHasLevelParam d) := by
  unfold lkExprMkData lkExprMkDataFlags; rw [bv64_flags_eq_word_l d]
  have h15 : (lkExprFlagsWord (lkDataHasFVar d) (lkDataHasExprMVar d) (lkDataHasLevelMVar d)
      (lkDataHasLevelParam d) &&& 15#32) =
      lkExprFlagsWord (lkDataHasFVar d) (lkDataHasExprMVar d) (lkDataHasLevelMVar d)
        (lkDataHasLevelParam d) := by
    unfold lkExprFlagsWord
    cases lkDataHasFVar d <;> cases lkDataHasExprMVar d <;>
      cases lkDataHasLevelMVar d <;> cases lkDataHasLevelParam d <;> decide
  rw [h15]

private theorem lkDataHas_or_l (a b : BitVec 64) :
    lkDataHasFVar (a ||| b) = (lkDataHasFVar a || lkDataHasFVar b) ∧
    lkDataHasExprMVar (a ||| b) = (lkDataHasExprMVar a || lkDataHasExprMVar b) ∧
    lkDataHasLevelMVar (a ||| b) = (lkDataHasLevelMVar a || lkDataHasLevelMVar b) ∧
    lkDataHasLevelParam (a ||| b) = (lkDataHasLevelParam a || lkDataHasLevelParam b) := by
  have aux : ∀ k, k < 64 →
      ((((a ||| b) >>> k) &&& 1#64) == 1#64) =
      ((((a >>> k) &&& 1#64) == 1#64) || (((b >>> k) &&& 1#64) == 1#64)) := fun k hk => by
    have h := bv64_or_bit_and1_l a b k hk; rwa [bv64_bit_and1_eq_l (a ||| b) k] at h
  exact ⟨aux 40 (by decide), aux 41 (by decide), aux 42 (by decide), aux 43 (by decide)⟩

public section

/-! ## 1. Exact Compiled Membership in `lkSfRtLiveMod` & `lkSfFullMod` (`t_kernel_rfl`) -/

/-- All `5` target `LocalCtx` C0 functions plus their `13` direct `LocalCtx`/`Core` callees
belong to BOTH `lkSfRtLiveMod.fns` and `lkSfFullMod.fns` (verified directly via `t_kernel_rfl`!).
-/
@[expose] def sfAlgLctxTargetFns : List Fn :=
  [ lk_lctx_mk_cdecl_fresh, lk_lctx_mk_ldecl_fresh, lk_lctx_validate_fvars
  , lk_lctx_mk_pi, lk_lctx_mk_lambda
  , lk_lctx_mk_binding, lk_ngen_next, lk_ldecl_mk_cdecl, lk_ldecl_mk_ldecl
  , lk_lctx_mk_cdecl, lk_lctx_mk_ldecl, lk_lctx_find_decl, lk_lctx_find_decl_fvar
  , lk_name_mk_num, lk_expr_mk_fvar, lk_expr_mk_lam, lk_expr_mk_forall, lk_expr_mk_let ]

theorem sfAlgLctxTargetFns_mem_rtLiveMod :
    ∀ f ∈ sfAlgLctxTargetFns, f ∈ lkSfRtLiveMod.fns := by
  have hLctxCore : ∀ {f : Fn}, f ∈ lkLocalCtxCore_fns →
      lkSfRtLiveNames.contains f.name = true → f ∈ lkSfRtLiveMod.fns :=
    fun hm hl => mem_sfRtLive_of_core (mem_lctxCore_to_sfRtCore hm) hl
  have hLctxOps : ∀ {f : Fn}, f ∈ lkLocalCtxOps_fns →
      lkSfRtLiveNames.contains f.name = true → f ∈ lkSfRtLiveMod.fns :=
    fun hm hl => mem_sfRtLive_of_core (mem_lctxOps_to_sfRtCore hm) hl
  have hCoreNm : ∀ {f : Fn}, f ∈ lkName_fns →
      lkSfRtLiveNames.contains f.name = true → f ∈ lkSfRtLiveMod.fns :=
    fun hm hl => mem_sfRtLive_of_core (mem_name_to_sfRtCore hm) hl
  have hCoreEx : ∀ {f : Fn}, f ∈ lkExpr_fns →
      lkSfRtLiveNames.contains f.name = true → f ∈ lkSfRtLiveMod.fns :=
    fun hm hl => mem_sfRtLive_of_core (mem_expr_to_sfRtCore hm) hl
  intro f hf
  dsimp only [sfAlgLctxTargetFns] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · refine hLctxCore ?_ (by t_kernel_rfl)
    dsimp only [lkLocalCtxCore_fns, lkLocalCtxCoreSrc_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  · refine hLctxCore ?_ (by t_kernel_rfl)
    dsimp only [lkLocalCtxCore_fns, lkLocalCtxCoreSrc_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  · refine hLctxOps ?_ (by t_kernel_rfl)
    dsimp only [lkLocalCtxOps_fns, lkLocalCtxOpsSrc_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  · refine hLctxOps ?_ (by t_kernel_rfl)
    dsimp only [lkLocalCtxOps_fns, lkLocalCtxOpsSrc_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  · refine hLctxOps ?_ (by t_kernel_rfl)
    dsimp only [lkLocalCtxOps_fns, lkLocalCtxOpsSrc_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  · refine hLctxOps ?_ (by t_kernel_rfl)
    dsimp only [lkLocalCtxOps_fns, lkLocalCtxOpsSrc_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  · refine hLctxCore ?_ (by t_kernel_rfl)
    dsimp only [lkLocalCtxCore_fns, lkLocalCtxCoreSrc_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  · refine hLctxCore ?_ (by t_kernel_rfl)
    dsimp only [lkLocalCtxCore_fns, lkLocalCtxCoreSrc_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  · refine hLctxCore ?_ (by t_kernel_rfl)
    dsimp only [lkLocalCtxCore_fns, lkLocalCtxCoreSrc_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  · refine hLctxCore ?_ (by t_kernel_rfl)
    dsimp only [lkLocalCtxCore_fns, lkLocalCtxCoreSrc_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  · refine hLctxCore ?_ (by t_kernel_rfl)
    dsimp only [lkLocalCtxCore_fns, lkLocalCtxCoreSrc_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  · refine hLctxOps ?_ (by t_kernel_rfl)
    dsimp only [lkLocalCtxOps_fns, lkLocalCtxOpsSrc_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  · refine hLctxOps ?_ (by t_kernel_rfl)
    dsimp only [lkLocalCtxOps_fns, lkLocalCtxOpsSrc_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  · refine hCoreNm ?_ (by t_kernel_rfl)
    dsimp only [lkName_fns, lkNameCore_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  · refine hCoreEx ?_ (by t_kernel_rfl)
    dsimp only [lkExpr_fns, lkExprCtors_fns]
    exact List.mem_append_right _ (by
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  · refine hCoreEx ?_ (by t_kernel_rfl)
    dsimp only [lkExpr_fns, lkExprCtors_fns]
    exact List.mem_append_right _ (by
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  · refine hCoreEx ?_ (by t_kernel_rfl)
    dsimp only [lkExpr_fns, lkExprCtors_fns]
    exact List.mem_append_right _ (by
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  · refine hCoreEx ?_ (by t_kernel_rfl)
    dsimp only [lkExpr_fns, lkExprCtors_fns]
    exact List.mem_append_right _ (by
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

theorem sfAlgLctxTargetFns_mem_fullMod :
    ∀ f ∈ sfAlgLctxTargetFns, f ∈ lkSfFullMod.fns :=
  fun f hf => mem_sfFull_of_rtLive (sfAlgLctxTargetFns_mem_rtLiveMod f hf)

/-! ## 2. Generic `LkRcAcc` List-Stealing Allocation & Heap Preservation -/

/-- External RC multiset extended with `+1` for each pointer in `cs`. -/
@[expose] def rcAddList (R : BitVec 64 → Nat) (cs : List (BitVec 64)) : BitVec 64 → Nat :=
  fun p => R p + cs.count p

theorem rcAddList_nil (R : BitVec 64 → Nat) : rcAddList R [] = R := by
  funext p; simp [rcAddList]

theorem rcAddList_cons (R : BitVec 64 → Nat) (x : BitVec 64) (xs : List (BitVec 64)) :
    rcAddList R (x :: xs) = rcAdd1 (rcAddList R xs) x := by
  funext p; simp only [rcAddList, rcAdd1, List.count_cons, beq_iff_eq]
  by_cases h : p = x
  · subst h; simp; omega
  · simp [h, Ne.symm h]

/-- **Generic Multi-Child Stealing Allocation under `LkRcAcc`:**
Steals caller's `+1` ref on every child in `cs` (`rcAddList R cs`) into a fresh `rc = 1#32`
object `eo` at `r` (`eo.pay.children = cs`), yielding exact `LkRcAcc (H.insert r eo) (r :: addrs)
(rcAdd1 R r)`! Covers `Name.num` (2), `Expr.fvar` (1), `Expr.{lam,forallE}` (3), `Expr.letE` (4),
`LocalDecl.cdecl` (4), `LocalDecl.ldecl` (5), and `LocalCtx` cons (2) in ONE proof! -/
theorem lkRcAcc_alloc_steal_list {H : LkHeapMap} {addrs : List (BitVec 64)} {R : BitVec 64 → Nat}
    {cs : List (BitVec 64)} {r : BitVec 64} {eo : LkHeapObj}
    (h : LkRcAcc H addrs (rcAddList R cs)) (hnd : LkHeapNoDanglingH H)
    (hRlive : ∀ p, rcSupp R p → LkLiveObjAtH H p)
    (hr0 : r ≠ 0#64) (hrns : isTaggedScalar r = false) (hfresh : H r = none)
    (hrc1 : eo.hdr.rc = 1#32) (hch : eo.pay.children = cs) (hcsNe : ∀ c ∈ cs, c ≠ r) :
    LkRcAcc (H.insert r eo) (r :: addrs) (rcAdd1 R r) := by
  have hrNotMem : r ∉ addrs := fun hm => by
    obtain ⟨o, ho⟩ := (h.2.1 r).mpr hm; rw [hfresh] at ho; cases ho
  have hRr0 : R r = 0 := by
    by_cases hz : R r = 0
    · exact hz
    · exfalso
      rcases hRlive r (Nat.pos_of_ne_zero hz) with h0 | hsc | ⟨_, hHr⟩
      · exact hr0 h0
      · rw [hrns] at hsc; exact Bool.noConfusion hsc
      · rw [hfresh] at hHr; cases hHr
  have hindR0 : lkInDeg H addrs r = 0 := lkInDeg_zero_of_fresh_l hnd hr0 hrns hfresh
  refine ⟨List.nodup_cons.mpr ⟨hrNotMem, h.1⟩, fun p => ?_, fun p o hp => ?_⟩
  · by_cases hpr : p = r
    · subst hpr; simp [LkHeapMap.insert]
    · simp only [LkHeapMap.insert, hpr, ↓reduceIte, List.mem_cons, false_or]; exact h.2.1 p
  · rw [lkInDeg_insert_fresh_l hrNotMem p, hch]
    by_cases hpr : p = r
    · subst hpr; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      right; rw [hrc1, hindR0]; unfold rcAdd1
      have hc0 : cs.count p = 0 := List.count_eq_zero.mpr fun hm => hcsNe p hm rfl
      rw [hc0, ite_eq_left rfl, hRr0]; decide
    · simp only [LkHeapMap.insert, hpr, ↓reduceIte] at hp
      rcases h.2.2 p o hp with hsk | ⟨hb, hpos, hub⟩
      · exact Or.inl hsk
      · right; unfold rcAddList at hb; unfold rcAdd1; rw [ite_eq_right hpr, Nat.add_zero]; omega

theorem lkHeapWf_insert_fresh_lctx {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hwf : LkHeapWf H) (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false) :
    LkHeapWf (H.insert p eo) := fun q o hq => by
  by_cases hqp : q = p
  · subst hqp; exact ⟨hp0, hns⟩
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwf q o hq

theorem lkHeapNoDanglingH_insert_fresh_lctx {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hnd : LkHeapNoDanglingH H) (hfresh : H p = none)
    (hch : ∀ c ∈ eo.pay.children, LkLiveObjAtH H c) :
    LkHeapNoDanglingH (H.insert p eo) := by
  have hle := lkHeapLe_of_alloc (obj := eo) hfresh
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert p eo) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
      let ⟨o', ho', _⟩ := hle q o trivial ho; Or.inr (Or.inr ⟨o', ho'⟩)
  intro q o hq c hc
  by_cases hqp : q = p
  · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
    exact hup c (hch c hc)
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hup c (hnd q o hq c hc)

theorem lkHeapMpzWf_insert_nonMpz_lctx {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hmpz : LkHeapMpzWf H) (hnm : ∀ a s d ls c, eo.pay ≠ .mpz a s d ls c) :
    LkHeapMpzWf (H.insert p eo) := fun q o a s d ls c hq hpay => by
  by_cases hqp : q = p
  · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
    exact absurd hpay (hnm a s d ls c)
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hmpz q o a s d ls c hq hpay

theorem lkHeapMpzBoundWf_insert_nonMpz_lctx {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hmpzB : LkHeapMpzBoundWf H) (hnm : ∀ a s d ls c, eo.pay ≠ .mpz a s d ls c) :
    LkHeapMpzBoundWf (H.insert p eo) := fun q o a s d ls c hq hpay => by
  by_cases hqp : q = p
  · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
    exact absurd hpay (hnm a s d ls c)
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hmpzB q o a s d ls c hq hpay

theorem lkObjCsSzWf_insert_fresh_lctx {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hcs : ∀ q o, H q = some o → LkObjCsSzWf o) (heo : LkObjCsSzWf eo) :
    ∀ q o, (H.insert p eo) q = some o → LkObjCsSzWf o := fun q o hq => by
  by_cases hqp : q = p
  · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
    exact heo
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hcs q o hq

theorem lkCtorObj_wf_cs_lctx (tag : Nat) (objs : List (BitVec 64)) (sc : List UInt8) (cap : Nat)
    (htag : tag ≤ lkMaxCtorTag) (hno : objs.length ≤ lkMaxCtorNumObjs)
    (_hss : sc.length ≤ lkMaxCtorScalarsSize)
    (hsz : lkCtorAlignedSize objs.length sc.length ≤ cap)
    (hcap : cap ≤ 2 ^ 64) (hcsCap : lkCtorAlignedSize objs.length sc.length < 65536) :
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr tag objs.length sc.length, cap := cap, pay := .ctor objs sc }
    eo.pay.Wf eo.hdr eo.cap ∧ LkObjCsSzWf eo ∧ eo.hdr.rc ≠ 0#32 ∧
      eo.hdr.tag.toNat = tag ∧ eo.hdr.other.toNat = objs.length := by
  dsimp only
  have hlt256t : tag < 256 := Nat.lt_of_le_of_lt htag (by unfold lkMaxCtorTag; decide)
  have hlt256o : objs.length < 256 :=
    Nat.lt_of_le_of_lt hno (by unfold lkMaxCtorNumObjs; decide)
  have htagN : (lkMkCtorHdr tag objs.length sc.length).tag.toNat = tag := by
    unfold lkMkCtorHdr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256t]
  have hothN : (lkMkCtorHdr tag objs.length sc.length).other.toNat = objs.length := by
    unfold lkMkCtorHdr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256o]
  have hrawLe : 8 + objs.length * 8 + sc.length ≤ cap := by
    have hge : 8 + objs.length * 8 + sc.length ≤ lkCtorAlignedSize objs.length sc.length := by
      unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; omega
    omega
  have hrcNe : (lkMkCtorHdr tag objs.length sc.length).rc ≠ 0#32 := by
    unfold lkMkCtorHdr; exact (by decide : (1#32 : BitVec 32) ≠ 0#32)
  refine ⟨⟨by rw [htagN]; exact htag, hothN, hno, hrawLe, hcap⟩,
    lkObjCsSzWf_mkCtor hcsCap hsz, hrcNe, htagN, hothN⟩

private theorem liveExprIn_insert_fresh_ne {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hnd : LkHeapNoDanglingH H) (hfresh : H p = none)
    (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false) :
    ∀ {q : BitVec 64} {eE : LkExpr}, q ≠ p → LiveExprIn (H.insert p eo) q eE →
      LiveExprIn H q eE := by
  intro q eE hne he
  have hqH : ∃ oq, H q = some oq := by
    obtain ⟨_, _, oq, hoq⟩ := UnivTcCicRuntimeWpBase.liveExprIn_heap_some he
    simp only [LkHeapMap.insert, hne, ↓reduceIte] at hoq
    exact ⟨oq, hoq⟩
  have hnotP : ¬ HeapReach H (fun r => r = q) p := fun hr => by
    have hliveR : ∀ r, HeapReach H (fun x => x = q) r → LkLiveObjAtH H r := fun r hrr => by
      induction hrr with
      | root heq => subst heq; exact Or.inr (Or.inr hqH)
      | step _ hedge ih =>
        rcases ih with rfl | hsc | ⟨oa, hoa⟩
        · rcases hedge with ⟨_, _, _, ⟨h0, _⟩, _⟩ | ⟨_, ⟨h0, _⟩, _⟩ <;> exact absurd rfl h0
        · rcases hedge with ⟨_, _, _, ⟨_, hnsA, _⟩, _⟩ | ⟨_, ⟨_, hnsA, _⟩, _⟩ <;>
            (rw [hsc] at hnsA; cases hnsA)
        · rcases hedge with ⟨_, os, sc, ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
            ⟨es, ⟨_, _, ⟨o1, ac, ho1, _, hp1⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
          · exact hnd _ o1 ho1 _ (by rw [hp1]; exact hmem)
          · cases hpe
          · exact hnd _ o1 ho1 _ (by rw [hp1]; exact hmem)
          · cases hpe
    rcases hliveR p hr with h0 | hsc | ⟨_, hHp⟩
    · exact hp0 h0
    · rw [hns] at hsc; cases hsc
    · rw [hfresh] at hHp; cases hHp
  have hleBack : LkHeapLeOn (HeapReach H (fun r => r = q)) (H.insert p eo) H := by
    intro r o' hr ho'
    have hrNe : r ≠ p := fun heq => hnotP (heq ▸ hr)
    simp only [LkHeapMap.insert, hrNe, ↓reduceIte] at ho'
    exact ⟨o', ho', rfl, rfl, rfl, rfl⟩
  have hclBack : HeapClosed (H.insert p eo) (HeapReach H (fun r => r = q)) := by
    intro a b ha hedge
    have haNe : a ≠ p := fun heq => hnotP (heq ▸ ha)
    refine TwoZoneReach.step ha ?_
    rcases hedge with ⟨t, os, sc, ⟨ha0, hans, hzone⟩, hm⟩ | ⟨es, ⟨ha0, hans, hzone⟩, hm⟩
    · rcases hzone with ⟨oa, hoa, ht, ho, hpay⟩ | ⟨_, hpe, _⟩
      · simp only [LkHeapMap.insert, haNe, ↓reduceIte] at hoa
        exact Or.inl ⟨t, os, sc, ⟨ha0, hans, Or.inl ⟨oa, hoa, ht, ho, hpay⟩⟩, hm⟩
      · cases hpe
    · rcases hzone with ⟨oa, ac, hoa, htg, hpay⟩ | ⟨_, _, _, hpe, _⟩
      · simp only [LkHeapMap.insert, haNe, ↓reduceIte] at hoa
        exact Or.inr ⟨es, ⟨ha0, hans, Or.inl ⟨oa, ac, hoa, htg, hpay⟩⟩, hm⟩
      · cases hpe
  exact liveExprIn_mono_on hleBack hclBack (TwoZoneReach.root rfl) he

/-- Any fresh constructor whose `(tag, objs.length)` matches NONE of the `12` `LkExpr` constructors
(e.g., `Name.num` `(2, 2)`, `cdecl` `(0, 4)`, `ldecl` `(1, 5)`, `lctx cons` `(0, 2)`) cannot be
parsed as `LiveExprIn`, so `LiveExprIn (H.insert p eo) q eE → LiveExprIn H q eE`! -/
theorem liveExprIn_insert_fresh_nonExpr {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hnd : LkHeapNoDanglingH H) (hfresh : H p = none)
    (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false)
    (hnotExpr : ∀ (eE : LkExpr), ¬ LiveExprIn (H.insert p eo) p eE) :
    ∀ {q : BitVec 64} {eE : LkExpr}, LiveExprIn (H.insert p eo) q eE →
      q ≠ p ∧ LiveExprIn H q eE := fun {q eE} he => by
  have hne : q ≠ p := fun h => hnotExpr eE (h ▸ he)
  exact ⟨hne, liveExprIn_insert_fresh_ne hnd hfresh hp0 hns hne he⟩

/-- Fresh non-`Expr` constructor (`Name.num` `(2, 2)`, `cdecl` `(0, 4)`, `ldecl` `(1, 5)`, `lctx`
`(0, 2)`) cannot match `LiveExprIn`. -/
theorem not_liveExprIn_of_other_ne {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hp : H p = some eo)
    (hbad : ∀ eE : LkExpr, eo.hdr.tag.toNat = (Core.ProofsCoreAlgCommon.lkExprTag eE).toNat →
      eo.hdr.other.toNat ≠ lkExprNumObjFields eE) :
    ∀ eE : LkExpr, ¬ LiveExprIn H p eE := by
  have ext : ∀ {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty p tag objs sc →
      eo.hdr.tag.toNat = tag ∧ eo.hdr.other.toNat = objs.length := fun ⟨_, _, hzone⟩ => by
    rcases hzone with ⟨o, ho, ht, hoth, hpay⟩ | ⟨_, hp', _⟩
    · rw [hp] at ho; cases ho; exact ⟨ht, hoth⟩
    · cases hp'
  intro eE he
  cases eE with
  | bvar i =>
    rcases he with ⟨_, hc, _, _⟩; obtain ⟨ht, ho⟩ := ext hc; exact hbad (.bvar i) ht ho
  | fvar id =>
    rcases he with ⟨_, hc, _⟩; obtain ⟨ht, ho⟩ := ext hc; exact hbad (.fvar id) ht ho
  | mvar id =>
    rcases he with ⟨_, hc, _⟩; obtain ⟨ht, ho⟩ := ext hc; exact hbad (.mvar id) ht ho
  | lit l =>
    rcases he with ⟨_, hc, _⟩; obtain ⟨ht, ho⟩ := ext hc; exact hbad (.lit l) ht ho
  | sort u =>
    rcases he with ⟨_, hc, _, _⟩; obtain ⟨ht, ho⟩ := ext hc; exact hbad (.sort u) ht ho
  | const nm us =>
    rcases he with ⟨_, _, hc, _, _, _⟩; obtain ⟨ht, ho⟩ := ext hc; exact hbad (.const nm us) ht ho
  | app f a =>
    rcases he with ⟨_, _, hc, _, _⟩; obtain ⟨ht, ho⟩ := ext hc; exact hbad (.app f a) ht ho
  | mdata md ch =>
    rcases he with ⟨_, _, hc, _, _⟩; obtain ⟨ht, ho⟩ := ext hc; exact hbad (.mdata md ch) ht ho
  | lam nm t b bi =>
    rcases he with ⟨_, _, _, hc, _⟩; obtain ⟨ht, ho⟩ := ext hc; exact hbad (.lam nm t b bi) ht ho
  | forallE nm t b bi =>
    rcases he with ⟨_, _, _, hc, _⟩; obtain ⟨ht, ho⟩ := ext hc
    exact hbad (.forallE nm t b bi) ht ho
  | proj sn idx pe =>
    rcases he with ⟨_, _, _, hc, _⟩; obtain ⟨ht, ho⟩ := ext hc
    exact hbad (.proj sn idx pe) ht ho
  | letE nm t v b nd =>
    rcases he with ⟨_, _, _, _, hc, _⟩; obtain ⟨ht, ho⟩ := ext hc
    exact hbad (.letE nm t v b nd) ht ho

/-- Inserting a fresh `LkExpr` node (`fvar`, `lam`, `forallE`, `letE`) at `p` preserves every
`LiveExprIn` at `q ≠ p` (as an expression already in `H`) and uniquely determines `eE` at `p`! -/
theorem liveExprIn_insert_fresh_expr {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    {eNew : LkExpr} (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H) (hfresh : H p = none)
    (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false)
    (hnew : LiveExprIn (H.insert p eo) p eNew) :
    ∀ {q : BitVec 64} {eE : LkExpr}, LiveExprIn (H.insert p eo) q eE →
      (q = p ∧ eE = eNew) ∨ (q ≠ p ∧ LiveExprIn H q eE) := by
  have hwf' : LkHeapWf (H.insert p eo) := lkHeapWf_insert_fresh_lctx hwf hp0 hns
  intro q eE he
  by_cases hqp : q = p
  · subst hqp; exact Or.inl ⟨rfl, liveExprIn_func hwf' he hnew⟩
  · exact Or.inr ⟨hqp, liveExprIn_insert_fresh_ne hnd hfresh hp0 hns hqp he⟩

theorem lkHeapTcWf_insert_nonExpr_lctx {M : Nat} {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (htc : LkHeapTcWf M H) (hfresh : H p = none) (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false)
    (hnm : ∀ a s d ls c, eo.pay ≠ .mpz a s d ls c)
    (hch : ∀ c ∈ eo.pay.children, LkLiveObjAtH H c)
    (hnotExpr : ∀ eE : LkExpr, ¬ LiveExprIn (H.insert p eo) p eE) :
    LkHeapTcWf M (H.insert p eo) :=
  lkHeapTcWf_of_fresh_insert htc hfresh hp0 hns hnm hch
    fun e he => False.elim (hnotExpr e he)

theorem lkHeapTcWf_insert_expr_lctx {M : Nat} {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    {eNew : LkExpr} (hwf : LkHeapWf H) (htc : LkHeapTcWf M H) (hfresh : H p = none)
    (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false)
    (hnm : ∀ a s d ls c, eo.pay ≠ .mpz a s d ls c)
    (hch : ∀ c ∈ eo.pay.children, LkLiveObjAtH H c)
    (hnew : LiveExprIn (H.insert p eo) p eNew)
    (hmd : lkMDataDepth eNew ≤ M) (hemp : LkExprEmptyMData eNew) :
    LkHeapTcWf M (H.insert p eo) := by
  have hwf' : LkHeapWf (H.insert p eo) := lkHeapWf_insert_fresh_lctx hwf hp0 hns
  exact lkHeapTcWf_of_fresh_insert htc hfresh hp0 hns hnm hch fun e he => by
    have hEq := liveExprIn_func hwf' he hnew; subst hEq; exact ⟨hmd, hemp⟩

/-! ## 3. Real Compiled Stealing `Core` Constructor WPs over `lkDecExtCoreSpec` -/

/-- `lk_name_mk_num` spec over `lkDecExtCoreSpec` (OOM-safe with arbitrary `ext : AllocMap`!). -/
@[expose] def lkNameMkNumExtSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, pre, num, ()) m Q _ =>
    ∃ (preH numH : BitVec 64)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lkNameHashAt pre preH m ∧
      lkNameNumHashPartAt num numH m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 32 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecExtCoreSpec (rt, pre, ()) m1
          (fun _ m2 =>
            lkDecExtCoreSpec (rt, num, ()) m2 (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          32 ≤ cap ∧ cap = allocCap 32 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 2 8) ⋆
           cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) num ⋆
           cell64 (p + 24#64) (lkMixHash preH numH) ⋆
           region (p + 32#64) (cap - 32) ⋆ R) m') →
        Q (p, ()) m')

theorem lkNameMkNumExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkNameMkNumExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkNameMkNumExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, pre, num, ⟨⟩⟩
  rcases h with ⟨preH, numH, regs, live, rm, R, h1, h2, hm, hOom, hQ⟩
  exact ⟨preH, numH, regs, live, rm, R, h1, h2, hm,
    fun m1 ho hm1 => lkDecExtCoreSpec_mono (hOom m1 ho hm1) fun _ m2 h2' =>
      lkDecExtCoreSpec_mono h2' fun _ m3 h3 => himp _ _ h3,
    fun p m' hp => himp _ _ (hQ p m' hp)⟩

theorem lk_name_mk_num_ext_wp (Γ : Env)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hNumH : Γ.Has "lk_name_num_hash_part" lkNameNumHashPartSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkNameMkNumExtSpec xs m Q X → Func.wp Γ lk_name_mk_num.body xs m Q X := by
  dsimp [lk_name_mk_num]; rintro ⟨rt, pre, num, ⟨⟩⟩ m Q X
    ⟨preH, numH, regs, live, rm, R, hPre, hNum, hm, hOom, hQ⟩
  unfold Func.wp lk_name_mk_num_body
  apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
  refine lkNameHashSpec_of_at hPre ?_
  apply wp_call_of_spec; apply hNumH; dsimp only [vals, Arg.val]
  refine lkNameNumHashPartSpec_of_at hNum ?_
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hdec2 => ?_
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono hdec2 fun _ m3 hQ3 => by clear hQ; sym => fsteps
  · have hcap_ge : 32 ≤ cap := hal_le
    let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 2 8) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
      region (p + 24#64) (cap - 24) ⋆ R) m1 at hm1
    obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24)
      (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 2 8) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆ R)
      (by omega) (by omega) (by fperm hm1)
    simp only [array64, sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide]
      at hm2
    let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 2 8) ⋆ region (p + 32#64) (cap - 32) ⋆ R
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) wd ⋆ FKeep, by
        rw [bv64_off0_l]; dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
      rw [bv64_off0_l] at hm3
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, cell64 (p + 8#64) pre ⋆ cell64 (p + 24#64) wd ⋆ FKeep, by
        rw [bv64_off1_l]; framecalc using hm3, fun m3 hm4 => ?_⟩
      rw [bv64_off1_l] at hm4
      apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
      refine ⟨wd, cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) num ⋆ FKeep, by
        rw [bv64_sc_l]; change (cell64 (p + 24#64) wd ⋆ _) m3; framecalc using hm4,
        fun m4 hm5 => ?_⟩
      rw [bv64_sc_l] at hm5; change (cell64 (p + 24#64) _ ⋆ _) m4 at hm5
      sym => fsteps; tactic =>
        exact ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone,
          by dsimp only [FKeep] at hm5; fperm hm5⟩

/-- `lk_expr_mk_fvar` spec over `lkDecExtCoreSpec`. -/
@[expose] def lkExprMkFVarExtSpec : Spec [i64, i64] [i64] :=
  fun (rt, id, ()) m Q _ =>
    ∃ (nh : BitVec 64) (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (R : Mem 64 → Prop),
      lkNameHashAt id nh m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 24 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecExtCoreSpec (rt, id, ()) m1
          (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          24 ≤ cap ∧ cap = allocCap 24 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 8) ⋆
           cell64 (p + 8#64) id ⋆ cell64 (p + 16#64) (lkExprFVarData nh) ⋆
           region (p + 24#64) (cap - 24) ⋆ R) m') →
        Q (p, ()) m')

theorem lkExprMkFVarExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkExprMkFVarExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMkFVarExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, id, ⟨⟩⟩; rcases h with ⟨nh, regs, live, rm, R, h1, hm, hOom, hQ⟩
  exact ⟨nh, regs, live, rm, R, h1, hm,
    fun m1 ho hm1 => lkDecExtCoreSpec_mono (hOom m1 ho hm1) fun _ m2 h2 => himp _ _ h2,
    fun p m' hp => himp _ _ (hQ p m' hp)⟩

theorem lk_expr_mk_fvar_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkFVarExtSpec xs m Q X → Func.wp Γ lk_expr_mk_fvar.body xs m Q X := by
  dsimp [lk_expr_mk_fvar]; rintro ⟨rt, id, ⟨⟩⟩ m Q X ⟨nh, regs, live, rm, R, hNAt, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_fvar_body
  apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
  refine lkNameHashSpec_of_at hNAt ?_
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
    rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
    refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
    rcases hres with ⟨rfl, hoom, hm1⟩ |
        ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
    · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hQ2 => by clear hQ; sym => fsteps
    · have hcap_ge : 24 ≤ cap := hal_le
      let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
      change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆
        region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
      obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 16)
        (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆ R)
        (by omega) (by omega) (by fperm hm1)
      simp only [array64, sep_emp] at hm2
      let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 8) ⋆ region (p + 24#64) (cap - 24) ⋆ R
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, cell64 (p + 16#64) wd ⋆ FKeep, by
          rw [bv64_off0_l]; dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
        rw [bv64_off0_l] at hm3
        apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
        refine ⟨wd, cell64 (p + 8#64) id ⋆ FKeep, by
          rw [bv64_sc_l]; change (cell64 (p + 16#64) wd ⋆ _) m2; framecalc using hm3,
          fun m3 hm4 => ?_⟩
        rw [bv64_sc_l] at hm4; change (cell64 (p + 16#64) _ ⋆ _) m3 at hm4
        sym => fsteps; tactic =>
          exact ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone,
            by dsimp only [FKeep] at hm4; unfold lkExprFVarData; fperm hm4⟩

/-- `lk_expr_mk_{lam,forall}` spec over `lkDecExtCoreSpec`. -/
@[expose] def lkExprMkBinderExtSpec (tag : Nat) (seed : BitVec 32) :
    Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, nm, ty, body, bi, ()) m Q _ =>
    ∃ (tHdr bHdr : LeanObjHdr) (td bd : BitVec 64)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lkExprObjDataAt ty tHdr td m ∧
      lkExprObjDataAt body bHdr bd m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 48 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecExtCoreSpec (rt, nm, ()) m1
          (fun _ m2 => lkDecExtCoreSpec (rt, ty, ()) m2
            (fun _ m3 => lkDecExtCoreSpec (rt, body, ()) m3
              (fun _ m4 => Q (0#64, ()) m4) (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          48 ≤ cap ∧ cap = allocCap 48 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 3 9) ⋆
           cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆ cell64 (p + 24#64) body ⋆
           cell64 (p + 32#64) (lkExprBinderData seed td bd) ⋆
           cell (t := i8) (p + 40#64) ((bi &&& 3#32).setWidth 8) ⋆
           region (p + 41#64) (cap - 41) ⋆ R) m') →
        Q (p, ()) m')

theorem lkExprMkBinderExtSpec_mono {tag : Nat} {seed : BitVec 32} {xs m}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkExprMkBinderExtSpec tag seed xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMkBinderExtSpec tag seed xs m Q2 X2 := by
  rcases xs with ⟨rt, nm, ty, body, bi, ⟨⟩⟩
  rcases h with ⟨tH, bH, td, bd, regs, live, rm, R, hT, hB, hm, hOom, hQ⟩
  exact ⟨tH, bH, td, bd, regs, live, rm, R, hT, hB, hm,
    fun m1 ho hm1 => lkDecExtCoreSpec_mono (hOom m1 ho hm1) fun _ m2 h2 =>
      lkDecExtCoreSpec_mono h2 fun _ m3 h3 =>
        lkDecExtCoreSpec_mono h3 fun _ m4 h4 => himp _ _ h4,
    fun p m' hp => himp _ _ (hQ p m' hp)⟩

theorem lk_expr_mk_lam_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkBinderExtSpec 6 29#32 xs m Q X →
      Func.wp Γ lk_expr_mk_lam.body xs m Q X := by
  dsimp [lk_expr_mk_lam]
  rintro ⟨rt, nm, ty, body, bi, ⟨⟩⟩ m Q X
    ⟨tHdr, bHdr, td, bd, regs, live, rm, R, ⟨Ft, hmT⟩, ⟨Fb, hmB⟩, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_lam_body
  let bbBv : BitVec 64 :=
    if 0 < (bd >>> (44 : BitVec 64)).toNat then (bd >>> (44 : BitVec 64)) - 1#64 else 0#64
  let bvrBv : BitVec 64 :=
    if bbBv.toNat < (td >>> (44 : BitVec 64)).toNat then td >>> (44 : BitVec 64) else bbBv
  let tdd : BitVec 32 := ((td >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let bdd : BitVec 32 := ((bd >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let mdBv : BitVec 32 := if bdd.toNat < tdd.toNat then tdd else bdd
  have hbvr_tn : bvrBv.toNat = Nat.max (lkDataLooseBVarRange td) (lkDataLooseBVarRange bd - 1) := by
    dsimp only [bvrBv, bbBv]; rw [bv64_max_toNat_l, bv64_pred_toNat_l]; rfl
  have hdp_tn :
      (mdBv + 1#32).toNat = Nat.max (lkDataApproxDepth td) (lkDataApproxDepth bd) + 1 := by
    have hlt1 := bv64_depth_lt_256_l td; have hlt2 := bv64_depth_lt_256_l bd
    have hm_tn : mdBv.toNat = Nat.max (lkDataApproxDepth td) (lkDataApproxDepth bd) := by
      dsimp only [mdBv, tdd, bdd]
      rw [bv32_max_toNat_l, bv64_depth_sw32_toNat_l, bv64_depth_sw32_toNat_l]
    rw [BitVec.toNat_add, hm_tn, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by simp only [Nat.max_def]; split <;> omega)]
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨tHdr, td, Ft, hmT, ?_⟩
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨bHdr, bd, Fb, hmB, ?_⟩
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
          (fun v m1 => v = bbBv ∧ m = m1) ?_ ?_
        · rintro _J1 vbb _ ⟨hvbb, rfl⟩
          refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
            (fun v m2 => v = bvrBv ∧ m = m2) ?_ ?_
          · rintro _J2 vbvr _ ⟨hvbvr, rfl⟩
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                (fun v m3 => v = mdBv ∧ m = m3) ?_ ?_
              · rintro _J3 vmd _ ⟨hvmd, rfl⟩
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hMkData
                  dsimp only [vals, Arg.val, lkExprMkDataSpec]
                  apply wp_call_of_spec; apply hAlloc
                  dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
                  rw [ite_eq_right (by
                    unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
                  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
                  rcases hres with ⟨rfl, hoom, hm1⟩ |
                      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                       _, _, hp_fit, hnone, hm1⟩
                  · sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hdec2 => ?_
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine lkDecExtCoreSpec_mono hdec2 fun _ m3 hdec3 => ?_
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine lkDecExtCoreSpec_mono hdec3 fun _ m4 hQ4 => by clear hQ; sym => fsteps
                  · have hcap_ge : 48 ≤ cap := hal_le
                    let rm' : LkRtMeta :=
                      { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
                    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                      lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 6 3 9) ⋆
                      array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆
                      region (p + 32#64) (cap - 32) ⋆ R) m1 at hm1
                    obtain ⟨wd, b8, hm2⟩ := lkCtorRegion_split9 (p := p) (off := 32) (cap := cap)
                      (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                        lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 6 3 9) ⋆
                        array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆ R)
                      (by omega) (by omega) (by fperm hm1)
                    simp only [array64, sep_emp, BitVec.add_assoc,
                      show (8#64 : BitVec 64) + 8 = 16#64 by decide,
                      show (16#64 : BitVec 64) + 8 = 24#64 by decide] at hm2
                    let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                      lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 6 3 9) ⋆
                      region (p + 41#64) (cap - 41) ⋆ R
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                      refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆
                        cell64 (p + 32#64) wd ⋆ cell (t := i8) (p + 40#64) b8 ⋆ FKeep, by
                        rw [bv64_off0_l]; dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
                      rw [bv64_off0_l] at hm3
                      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                      refine ⟨1#64, cell64 (p + 8#64) nm ⋆ cell64 (p + 24#64) 1#64 ⋆
                        cell64 (p + 32#64) wd ⋆ cell (t := i8) (p + 40#64) b8 ⋆ FKeep, by
                        rw [bv64_off1_l]; framecalc using hm3, fun m3 hm4 => ?_⟩
                      rw [bv64_off1_l] at hm4
                      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                      refine ⟨1#64, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                        cell64 (p + 32#64) wd ⋆ cell (t := i8) (p + 40#64) b8 ⋆ FKeep, by
                        rw [bv64_off2_l]; framecalc using hm4, fun m4 hm5 => ?_⟩
                      rw [bv64_off2_l] at hm5
                      apply wp_call_of_spec; apply hSetU64
                      dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                      refine ⟨wd, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                        cell64 (p + 24#64) body ⋆ cell (t := i8) (p + 40#64) b8 ⋆ FKeep, by
                        rw [bv64_sc_l]; change (cell64 (p + 32#64) wd ⋆ _) m4
                        framecalc using hm5, fun m5 hm6 => ?_⟩
                      rw [bv64_sc_l] at hm6; change (cell64 (p + 32#64) _ ⋆ _) m5 at hm6
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hSetU8
                        dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                        refine ⟨b8, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                          cell64 (p + 24#64) body ⋆ cell64 (p + 32#64) _ ⋆ FKeep, by
                          rw [bv64_sc_l]; change (cell (t := i8) (p + 40#64) b8 ⋆ _) m5
                          framecalc using hm6, fun m6 hm7 => ?_⟩
                        rw [bv64_sc_l] at hm7
                        change (cell (t := i8) (p + 40#64) _ ⋆ _) m6 at hm7
                        sym => fsteps; tactic =>
                          have hdeq : lkExprMkDataFlags
                              (lkMixHash32 (lkMixHash32 29#32 (td.setWidth 32)) (bd.setWidth 32))
                              vbvr.toNat (vmd + 1#32).toNat
                              (((td ||| bd) >>> (40 : BitVec 64) &&& 15#64).setWidth 32) =
                              lkExprBinderData 29#32 td bd := by
                            rw [hvbvr, hvmd, hbvr_tn, hdp_tn]
                            unfold lkExprBinderData lkDataHash; rfl
                          exact ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone,
                            by dsimp only [FKeep] at hm7; rw [← hdeq]; fperm hm7⟩
              · intro J3 hJ3
                by_cases hgt : bdd.toNat < tdd.toNat
                · have hult : bdd.ult tdd = true := by unfold BitVec.ult; simp [hgt]
                  have hbv : tdd = mdBv := by dsimp only [mdBv]; rw [ite_eq_left hgt]
                  exact FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun _ => hJ3 _ m ⟨hbv, rfl⟩,
                     fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                · have hult : bdd.ult tdd = false := by unfold BitVec.ult; simp [hgt]
                  have hbv : bdd = mdBv := by dsimp only [mdBv]; rw [ite_eq_right hgt]
                  exact FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                     fun _ => hJ3 _ m ⟨hbv, rfl⟩⟩
          · intro J2 hJ2
            by_cases hgt : bbBv.toNat < (td >>> (44 : BitVec 64)).toNat
            · have hult : vbb.ult (td >>> (44 : BitVec 64)) = true := by
                rw [hvbb]; unfold BitVec.ult; change decide (_ < _) = true
                exact decide_eq_true hgt
              have hbv : td >>> (44 : BitVec 64) = bvrBv := by
                dsimp only [bvrBv]; rw [ite_eq_left hgt]
              exact FC.Head.head_wp_cmp_ugt rfl rfl
                ⟨fun _ => hJ2 _ m ⟨hbv, rfl⟩,
                 fun hf => absurd (hult.symm.trans hf) (by decide)⟩
            · have hult : vbb.ult (td >>> (44 : BitVec 64)) = false := by
                rw [hvbb]; unfold BitVec.ult; change decide (_ < _) = false
                exact decide_eq_false hgt
              have hbv : vbb = bvrBv := by
                rw [hvbb]; dsimp only [bvrBv]; rw [ite_eq_right hgt]
              exact FC.Head.head_wp_cmp_ugt rfl rfl
                ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                 fun _ => hJ2 _ m ⟨hbv, rfl⟩⟩
        · intro J1 hJ1
          by_cases hgt : 0 < (bd >>> (44 : BitVec 64)).toNat
          · have hult : (0#64 : BitVec 64).ult (bd >>> (44 : BitVec 64)) = true := by
              unfold BitVec.ult; change decide (0 < _) = true; exact decide_eq_true hgt
            have hbv : (bd >>> (44 : BitVec 64)) - 1#64 = bbBv := by
              dsimp only [bbBv]; rw [ite_eq_left hgt]
            exact FC.Head.head_wp_cmp_ugt rfl rfl
              ⟨fun _ => FC.Head.head_wp_sub rfl rfl (hJ1 _ m ⟨hbv, rfl⟩),
               fun hf => absurd (hult.symm.trans hf) (by decide)⟩
          · have hult : (0#64 : BitVec 64).ult (bd >>> (44 : BitVec 64)) = false := by
              unfold BitVec.ult; change decide (0 < _) = false; exact decide_eq_false hgt
            have hbv : (0#64 : BitVec 64) = bbBv := by dsimp only [bbBv]; rw [ite_eq_right hgt]
            exact FC.Head.head_wp_cmp_ugt rfl rfl
              ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
               fun _ => hJ1 _ m ⟨hbv, rfl⟩⟩

theorem lk_expr_mk_forall_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkBinderExtSpec 7 31#32 xs m Q X →
      Func.wp Γ lk_expr_mk_forall.body xs m Q X := by
  dsimp [lk_expr_mk_forall]
  rintro ⟨rt, nm, ty, body, bi, ⟨⟩⟩ m Q X
    ⟨tHdr, bHdr, td, bd, regs, live, rm, R, ⟨Ft, hmT⟩, ⟨Fb, hmB⟩, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_forall_body
  let bbBv : BitVec 64 :=
    if 0 < (bd >>> (44 : BitVec 64)).toNat then (bd >>> (44 : BitVec 64)) - 1#64 else 0#64
  let bvrBv : BitVec 64 :=
    if bbBv.toNat < (td >>> (44 : BitVec 64)).toNat then td >>> (44 : BitVec 64) else bbBv
  let tdd : BitVec 32 := ((td >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let bdd : BitVec 32 := ((bd >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let mdBv : BitVec 32 := if bdd.toNat < tdd.toNat then tdd else bdd
  have hbvr_tn : bvrBv.toNat = Nat.max (lkDataLooseBVarRange td) (lkDataLooseBVarRange bd - 1) := by
    dsimp only [bvrBv, bbBv]; rw [bv64_max_toNat_l, bv64_pred_toNat_l]; rfl
  have hdp_tn :
      (mdBv + 1#32).toNat = Nat.max (lkDataApproxDepth td) (lkDataApproxDepth bd) + 1 := by
    have hlt1 := bv64_depth_lt_256_l td; have hlt2 := bv64_depth_lt_256_l bd
    have hm_tn : mdBv.toNat = Nat.max (lkDataApproxDepth td) (lkDataApproxDepth bd) := by
      dsimp only [mdBv, tdd, bdd]
      rw [bv32_max_toNat_l, bv64_depth_sw32_toNat_l, bv64_depth_sw32_toNat_l]
    rw [BitVec.toNat_add, hm_tn, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by simp only [Nat.max_def]; split <;> omega)]
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨tHdr, td, Ft, hmT, ?_⟩
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨bHdr, bd, Fb, hmB, ?_⟩
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
          (fun v m1 => v = bbBv ∧ m = m1) ?_ ?_
        · rintro _J1 vbb _ ⟨hvbb, rfl⟩
          refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
            (fun v m2 => v = bvrBv ∧ m = m2) ?_ ?_
          · rintro _J2 vbvr _ ⟨hvbvr, rfl⟩
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                (fun v m3 => v = mdBv ∧ m = m3) ?_ ?_
              · rintro _J3 vmd _ ⟨hvmd, rfl⟩
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hMkData
                  dsimp only [vals, Arg.val, lkExprMkDataSpec]
                  apply wp_call_of_spec; apply hAlloc
                  dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
                  rw [ite_eq_right (by
                    unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
                  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
                  rcases hres with ⟨rfl, hoom, hm1⟩ |
                      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                       _, _, hp_fit, hnone, hm1⟩
                  · sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hdec2 => ?_
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine lkDecExtCoreSpec_mono hdec2 fun _ m3 hdec3 => ?_
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine lkDecExtCoreSpec_mono hdec3 fun _ m4 hQ4 => by clear hQ; sym => fsteps
                  · have hcap_ge : 48 ≤ cap := hal_le
                    let rm' : LkRtMeta :=
                      { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
                    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                      lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 7 3 9) ⋆
                      array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆
                      region (p + 32#64) (cap - 32) ⋆ R) m1 at hm1
                    obtain ⟨wd, b8, hm2⟩ := lkCtorRegion_split9 (p := p) (off := 32) (cap := cap)
                      (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                        lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 7 3 9) ⋆
                        array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆ R)
                      (by omega) (by omega) (by fperm hm1)
                    simp only [array64, sep_emp, BitVec.add_assoc,
                      show (8#64 : BitVec 64) + 8 = 16#64 by decide,
                      show (16#64 : BitVec 64) + 8 = 24#64 by decide] at hm2
                    let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                      lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 7 3 9) ⋆
                      region (p + 41#64) (cap - 41) ⋆ R
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                      refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆
                        cell64 (p + 32#64) wd ⋆ cell (t := i8) (p + 40#64) b8 ⋆ FKeep, by
                        rw [bv64_off0_l]; dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
                      rw [bv64_off0_l] at hm3
                      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                      refine ⟨1#64, cell64 (p + 8#64) nm ⋆ cell64 (p + 24#64) 1#64 ⋆
                        cell64 (p + 32#64) wd ⋆ cell (t := i8) (p + 40#64) b8 ⋆ FKeep, by
                        rw [bv64_off1_l]; framecalc using hm3, fun m3 hm4 => ?_⟩
                      rw [bv64_off1_l] at hm4
                      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                      refine ⟨1#64, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                        cell64 (p + 32#64) wd ⋆ cell (t := i8) (p + 40#64) b8 ⋆ FKeep, by
                        rw [bv64_off2_l]; framecalc using hm4, fun m4 hm5 => ?_⟩
                      rw [bv64_off2_l] at hm5
                      apply wp_call_of_spec; apply hSetU64
                      dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                      refine ⟨wd, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                        cell64 (p + 24#64) body ⋆ cell (t := i8) (p + 40#64) b8 ⋆ FKeep, by
                        rw [bv64_sc_l]; change (cell64 (p + 32#64) wd ⋆ _) m4
                        framecalc using hm5, fun m5 hm6 => ?_⟩
                      rw [bv64_sc_l] at hm6; change (cell64 (p + 32#64) _ ⋆ _) m5 at hm6
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hSetU8
                        dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                        refine ⟨b8, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                          cell64 (p + 24#64) body ⋆ cell64 (p + 32#64) _ ⋆ FKeep, by
                          rw [bv64_sc_l]; change (cell (t := i8) (p + 40#64) b8 ⋆ _) m5
                          framecalc using hm6, fun m6 hm7 => ?_⟩
                        rw [bv64_sc_l] at hm7
                        change (cell (t := i8) (p + 40#64) _ ⋆ _) m6 at hm7
                        sym => fsteps; tactic =>
                          have hdeq : lkExprMkDataFlags
                              (lkMixHash32 (lkMixHash32 31#32 (td.setWidth 32)) (bd.setWidth 32))
                              vbvr.toNat (vmd + 1#32).toNat
                              (((td ||| bd) >>> (40 : BitVec 64) &&& 15#64).setWidth 32) =
                              lkExprBinderData 31#32 td bd := by
                            rw [hvbvr, hvmd, hbvr_tn, hdp_tn]
                            unfold lkExprBinderData lkDataHash; rfl
                          exact ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone,
                            by dsimp only [FKeep] at hm7; rw [← hdeq]; fperm hm7⟩
              · intro J3 hJ3
                by_cases hgt : bdd.toNat < tdd.toNat
                · have hult : bdd.ult tdd = true := by unfold BitVec.ult; simp [hgt]
                  have hbv : tdd = mdBv := by dsimp only [mdBv]; rw [ite_eq_left hgt]
                  exact FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun _ => hJ3 _ m ⟨hbv, rfl⟩,
                     fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                · have hult : bdd.ult tdd = false := by unfold BitVec.ult; simp [hgt]
                  have hbv : bdd = mdBv := by dsimp only [mdBv]; rw [ite_eq_right hgt]
                  exact FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                     fun _ => hJ3 _ m ⟨hbv, rfl⟩⟩
          · intro J2 hJ2
            by_cases hgt : bbBv.toNat < (td >>> (44 : BitVec 64)).toNat
            · have hult : vbb.ult (td >>> (44 : BitVec 64)) = true := by
                rw [hvbb]; unfold BitVec.ult; change decide (_ < _) = true
                exact decide_eq_true hgt
              have hbv : td >>> (44 : BitVec 64) = bvrBv := by
                dsimp only [bvrBv]; rw [ite_eq_left hgt]
              exact FC.Head.head_wp_cmp_ugt rfl rfl
                ⟨fun _ => hJ2 _ m ⟨hbv, rfl⟩,
                 fun hf => absurd (hult.symm.trans hf) (by decide)⟩
            · have hult : vbb.ult (td >>> (44 : BitVec 64)) = false := by
                rw [hvbb]; unfold BitVec.ult; change decide (_ < _) = false
                exact decide_eq_false hgt
              have hbv : vbb = bvrBv := by
                rw [hvbb]; dsimp only [bvrBv]; rw [ite_eq_right hgt]
              exact FC.Head.head_wp_cmp_ugt rfl rfl
                ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                 fun _ => hJ2 _ m ⟨hbv, rfl⟩⟩
        · intro J1 hJ1
          by_cases hgt : 0 < (bd >>> (44 : BitVec 64)).toNat
          · have hult : (0#64 : BitVec 64).ult (bd >>> (44 : BitVec 64)) = true := by
              unfold BitVec.ult; change decide (0 < _) = true; exact decide_eq_true hgt
            have hbv : (bd >>> (44 : BitVec 64)) - 1#64 = bbBv := by
              dsimp only [bbBv]; rw [ite_eq_left hgt]
            exact FC.Head.head_wp_cmp_ugt rfl rfl
              ⟨fun _ => FC.Head.head_wp_sub rfl rfl (hJ1 _ m ⟨hbv, rfl⟩),
               fun hf => absurd (hult.symm.trans hf) (by decide)⟩
          · have hult : (0#64 : BitVec 64).ult (bd >>> (44 : BitVec 64)) = false := by
              unfold BitVec.ult; change decide (0 < _) = false; exact decide_eq_false hgt
            have hbv : (0#64 : BitVec 64) = bbBv := by dsimp only [bbBv]; rw [ite_eq_right hgt]
            exact FC.Head.head_wp_cmp_ugt rfl rfl
              ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
               fun _ => hJ1 _ m ⟨hbv, rfl⟩⟩

/-- `lk_expr_mk_let` spec over `lkDecExtCoreSpec`. -/
@[expose] def lkExprMkLetExtSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, nm, ty, val, body, nondep, ()) m Q _ =>
    ∃ (tHdr vHdr bHdr : LeanObjHdr) (td vd bd : BitVec 64)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lkExprObjDataAt ty tHdr td m ∧
      lkExprObjDataAt val vHdr vd m ∧
      lkExprObjDataAt body bHdr bd m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 56 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecExtCoreSpec (rt, nm, ()) m1
          (fun _ m2 => lkDecExtCoreSpec (rt, ty, ()) m2
            (fun _ m3 => lkDecExtCoreSpec (rt, val, ()) m3
              (fun _ m4 => lkDecExtCoreSpec (rt, body, ()) m4
                (fun _ m5 => Q (0#64, ()) m5) (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          56 ≤ cap ∧ cap = allocCap 56 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 8 4 9) ⋆
           cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
           cell64 (p + 24#64) val ⋆ cell64 (p + 32#64) body ⋆
           cell64 (p + 40#64) (lkExprLetData td vd bd nondep) ⋆
           cell (t := i8) (p + 48#64) (if nondep != 0#32 then 1#8 else 0#8) ⋆
           region (p + 49#64) (cap - 49) ⋆ R) m') →
        Q (p, ()) m')

theorem lkExprMkLetExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkExprMkLetExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMkLetExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, nm, ty, val, body, nondep, ⟨⟩⟩
  rcases h with ⟨tH, vH, bH, td, vd, bd, regs, live, rm, R, hT, hV, hB, hm, hOom, hQ⟩
  exact ⟨tH, vH, bH, td, vd, bd, regs, live, rm, R, hT, hV, hB, hm,
    fun m1 ho hm1 => lkDecExtCoreSpec_mono (hOom m1 ho hm1) fun _ m2 h2 =>
      lkDecExtCoreSpec_mono h2 fun _ m3 h3 =>
        lkDecExtCoreSpec_mono h3 fun _ m4 h4 =>
          lkDecExtCoreSpec_mono h4 fun _ m5 h5 => himp _ _ h5,
    fun p m' hp => himp _ _ (hQ p m' hp)⟩

theorem lk_expr_mk_let_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkLetExtSpec xs m Q X → Func.wp Γ lk_expr_mk_let.body xs m Q X := by
  dsimp [lk_expr_mk_let]
  rintro ⟨rt, nm, ty, val, body, nondep, ⟨⟩⟩ m Q X
    ⟨tHdr, vHdr, bHdr, td, vd, bd, regs, live, rm, R,
     ⟨Ft, hmT⟩, ⟨Fv, hmV⟩, ⟨Fb, hmB⟩, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_let_body
  let ndBv : BitVec 32 := if nondep != 0#32 then 1#32 else 0#32
  let seedBv : BitVec 32 := if nondep != 0#32 then 41#32 else 37#32
  let bbBv : BitVec 64 :=
    if 0 < (bd >>> (44 : BitVec 64)).toNat then (bd >>> (44 : BitVec 64)) - 1#64 else 0#64
  let m1Bv : BitVec 64 := if (vd >>> (44 : BitVec 64)).toNat < (td >>> (44 : BitVec 64)).toNat
    then td >>> (44 : BitVec 64) else vd >>> (44 : BitVec 64)
  let bvrBv : BitVec 64 := if bbBv.toNat < m1Bv.toNat then m1Bv else bbBv
  let tdd : BitVec 32 := ((td >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let vdd : BitVec 32 := ((vd >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let bdd : BitVec 32 := ((bd >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let d1Bv : BitVec 32 := if vdd.toNat < tdd.toNat then tdd else vdd
  let mdBv : BitVec 32 := if bdd.toNat < d1Bv.toNat then d1Bv else bdd
  have hbvr_tn : bvrBv.toNat =
      Nat.max (Nat.max (lkDataLooseBVarRange td) (lkDataLooseBVarRange vd))
        (lkDataLooseBVarRange bd - 1) := by
    dsimp only [bvrBv, m1Bv, bbBv]; rw [bv64_max_toNat_l, bv64_max_toNat_l, bv64_pred_toNat_l]; rfl
  have hdp_tn : (mdBv + 1#32).toNat =
      Nat.max (Nat.max (lkDataApproxDepth td) (lkDataApproxDepth vd))
        (lkDataApproxDepth bd) + 1 := by
    have hlt1 := bv64_depth_lt_256_l td; have hlt2 := bv64_depth_lt_256_l vd
    have hlt3 := bv64_depth_lt_256_l bd
    have hm_tn : mdBv.toNat =
        Nat.max (Nat.max (lkDataApproxDepth td) (lkDataApproxDepth vd))
          (lkDataApproxDepth bd) := by
      dsimp only [mdBv, d1Bv, tdd, vdd, bdd]
      rw [bv32_max_toNat_l, bv32_max_toNat_l, bv64_depth_sw32_toNat_l, bv64_depth_sw32_toNat_l,
        bv64_depth_sw32_toNat_l]
    rw [BitVec.toNat_add, hm_tn, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by simp only [Nat.max_def]; split <;> (try split) <;> omega)]
  have hnd8 : ndBv.setWidth 8 = (if nondep != 0#32 then 1#8 else 0#8) := by
    dsimp only [ndBv]; cases (nondep != 0#32) <;> rfl
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨tHdr, td, Ft, hmT, ?_⟩
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨vHdr, vd, Fv, hmV, ?_⟩
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨bHdr, bd, Fb, hmB, ?_⟩
  refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
    (fun v m1 => v = ndBv ∧ m = m1) ?_ ?_
  · rintro _J0 vnd _ ⟨hvnd, rfl⟩
    refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
      (fun v m2 => v = seedBv ∧ m = m2) ?_ ?_
    · rintro _Js vseed _ ⟨hvseed, rfl⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                (fun v m3 => v = bbBv ∧ m = m3) ?_ ?_
              · rintro _J1 vbb _ ⟨hvbb, rfl⟩
                refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                  (fun v m4 => v = m1Bv ∧ m = m4) ?_ ?_
                · rintro _J2 vm1 _ ⟨hvm1, rfl⟩
                  refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                    (fun v m5 => v = bvrBv ∧ m = m5) ?_ ?_
                  · rintro _J3 vbvr _ ⟨hvbvr, rfl⟩
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                        (fun v m6 => v = d1Bv ∧ m = m6) ?_ ?_
                      · rintro _J4 vd1 _ ⟨hvd1, rfl⟩
                        refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                          (fun v m7 => v = mdBv ∧ m = m7) ?_ ?_
                        · rintro _J5 vmd _ ⟨hvmd, rfl⟩
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hMkData
                            dsimp only [vals, Arg.val, lkExprMkDataSpec]
                            apply wp_call_of_spec; apply hAlloc
                            dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
                            rw [ite_eq_right (by
                              unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
                            refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
                            rcases hres with ⟨rfl, hoom, hm1⟩ |
                                ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                                 _, _, hp_fit, hnone, hm1⟩
                            · sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 h2 => ?_
                                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                refine lkDecExtCoreSpec_mono h2 fun _ m3 h3 => ?_
                                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                refine lkDecExtCoreSpec_mono h3 fun _ m4 h4 => ?_
                                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                refine lkDecExtCoreSpec_mono h4 fun _ m5 h5 => by
                                  clear hQ; sym => fsteps
                            · have hcap_ge : 56 ≤ cap := hal_le
                              let rm' : LkRtMeta :=
                                { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
                              change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                                lkRtMetaMem rt rm' ⋆
                                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 8 4 9) ⋆
                                array64 (p + 8#64) [1#64, 1#64, 1#64, 1#64] ⋆
                                region (p + 40#64) (cap - 40) ⋆ R) m1 at hm1
                              obtain ⟨wd, b8, hm2⟩ :=
                                lkCtorRegion_split9 (p := p) (off := 40) (cap := cap)
                                  (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                                    lkRtMetaMem rt rm' ⋆
                                    LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 8 4 9) ⋆
                                    array64 (p + 8#64) [1#64, 1#64, 1#64, 1#64] ⋆ R)
                                  (by omega) (by omega) (by fperm hm1)
                              simp only [array64, sep_emp, BitVec.add_assoc,
                                show (8#64 : BitVec 64) + 8 = 16#64 by decide,
                                show (16#64 : BitVec 64) + 8 = 24#64 by decide,
                                show (24#64 : BitVec 64) + 8 = 32#64 by decide] at hm2
                              let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                                lkRtMetaMem rt rm' ⋆
                                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 8 4 9) ⋆
                                region (p + 49#64) (cap - 49) ⋆ R
                              sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; apply hSet
                                dsimp only [vals, Arg.val, lkCtorSetSpec]
                                refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆
                                  cell64 (p + 24#64) 1#64 ⋆ cell64 (p + 32#64) 1#64 ⋆
                                  cell64 (p + 40#64) wd ⋆ cell (t := i8) (p + 48#64) b8 ⋆ FKeep,
                                  by rw [bv64_off0_l]; dsimp only [FKeep]; framecalc using hm2,
                                  fun m2 hm3 => ?_⟩
                                rw [bv64_off0_l] at hm3
                                apply wp_call_of_spec; apply hSet
                                dsimp only [vals, Arg.val, lkCtorSetSpec]
                                refine ⟨1#64, cell64 (p + 8#64) nm ⋆ cell64 (p + 24#64) 1#64 ⋆
                                  cell64 (p + 32#64) 1#64 ⋆ cell64 (p + 40#64) wd ⋆
                                  cell (t := i8) (p + 48#64) b8 ⋆ FKeep, by
                                  rw [bv64_off1_l]; framecalc using hm3, fun m3 hm4 => ?_⟩
                                rw [bv64_off1_l] at hm4
                                apply wp_call_of_spec; apply hSet
                                dsimp only [vals, Arg.val, lkCtorSetSpec]
                                refine ⟨1#64, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                                  cell64 (p + 32#64) 1#64 ⋆ cell64 (p + 40#64) wd ⋆
                                  cell (t := i8) (p + 48#64) b8 ⋆ FKeep, by
                                  rw [bv64_off2_l]; framecalc using hm4, fun m4 hm5 => ?_⟩
                                rw [bv64_off2_l] at hm5
                                apply wp_call_of_spec; apply hSet
                                dsimp only [vals, Arg.val, lkCtorSetSpec]
                                refine ⟨1#64, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                                  cell64 (p + 24#64) val ⋆ cell64 (p + 40#64) wd ⋆
                                  cell (t := i8) (p + 48#64) b8 ⋆ FKeep, by
                                  rw [bv64_off3_l]; framecalc using hm5, fun m5 hm6 => ?_⟩
                                rw [bv64_off3_l] at hm6
                                apply wp_call_of_spec; apply hSetU64
                                dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                                refine ⟨wd, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                                  cell64 (p + 24#64) val ⋆ cell64 (p + 32#64) body ⋆
                                  cell (t := i8) (p + 48#64) b8 ⋆ FKeep, by
                                  rw [bv64_sc_l]; change (cell64 (p + 40#64) wd ⋆ _) m5
                                  framecalc using hm6, fun m6 hm7 => ?_⟩
                                rw [bv64_sc_l] at hm7
                                change (cell64 (p + 40#64) _ ⋆ _) m6 at hm7
                                apply wp_call_of_spec; apply hSetU8
                                dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                                refine ⟨b8, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                                  cell64 (p + 24#64) val ⋆ cell64 (p + 32#64) body ⋆
                                  cell64 (p + 40#64) _ ⋆ FKeep, by
                                  rw [bv64_sc_l]; change (cell (t := i8) (p + 48#64) b8 ⋆ _) m6
                                  framecalc using hm7, fun m7 hm8 => ?_⟩
                                rw [bv64_sc_l] at hm8
                                change (cell (t := i8) (p + 48#64) _ ⋆ _) m7 at hm8
                                sym => fsteps; tactic =>
                                  have hdeq : lkExprMkDataFlags
                                      (lkMixHash32 (lkMixHash32 (lkMixHash32 vseed
                                        (td.setWidth 32)) (vd.setWidth 32)) (bd.setWidth 32))
                                      vbvr.toNat (vmd + 1#32).toNat
                                      (((td ||| vd ||| bd) >>> (40 : BitVec 64) &&& 15#64).setWidth
                                        32) =
                                      lkExprLetData td vd bd nondep := by
                                    rw [hvseed, hvbvr, hvmd, hbvr_tn, hdp_tn]
                                    unfold lkExprLetData lkDataHash; rfl
                                  exact ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                                    hnone, by
                                      dsimp only [FKeep] at hm8
                                      rw [← hdeq, ← hnd8, ← hvnd]; fperm hm8⟩
                        · intro J5 hJ5
                          by_cases hgt : bdd.toNat < d1Bv.toNat
                          · have hult : bdd.ult vd1 = true := by
                              rw [hvd1]; unfold BitVec.ult; simp [hgt]
                            have hbv : vd1 = mdBv := by
                              rw [hvd1]; dsimp only [mdBv]; rw [ite_eq_left hgt]
                            exact FC.Head.head_wp_cmp_ugt rfl rfl
                              ⟨fun _ => hJ5 _ m ⟨hbv, rfl⟩,
                               fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                          · have hult : bdd.ult vd1 = false := by
                              rw [hvd1]; unfold BitVec.ult; simp [hgt]
                            have hbv : bdd = mdBv := by dsimp only [mdBv]; rw [ite_eq_right hgt]
                            exact FC.Head.head_wp_cmp_ugt rfl rfl
                              ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                               fun _ => hJ5 _ m ⟨hbv, rfl⟩⟩
                      · intro J4 hJ4
                        by_cases hgt : vdd.toNat < tdd.toNat
                        · have hult : vdd.ult tdd = true := by unfold BitVec.ult; simp [hgt]
                          have hbv : tdd = d1Bv := by dsimp only [d1Bv]; rw [ite_eq_left hgt]
                          exact FC.Head.head_wp_cmp_ugt rfl rfl
                            ⟨fun _ => hJ4 _ m ⟨hbv, rfl⟩,
                             fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                        · have hult : vdd.ult tdd = false := by unfold BitVec.ult; simp [hgt]
                          have hbv : vdd = d1Bv := by dsimp only [d1Bv]; rw [ite_eq_right hgt]
                          exact FC.Head.head_wp_cmp_ugt rfl rfl
                            ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                             fun _ => hJ4 _ m ⟨hbv, rfl⟩⟩
                  · intro J3 hJ3
                    by_cases hgt : bbBv.toNat < m1Bv.toNat
                    · have hult : vbb.ult vm1 = true := by
                        rw [hvbb, hvm1]; unfold BitVec.ult; simp [hgt]
                      have hbv : vm1 = bvrBv := by
                        rw [hvm1]; dsimp only [bvrBv]; rw [ite_eq_left hgt]
                      exact FC.Head.head_wp_cmp_ugt rfl rfl
                        ⟨fun _ => hJ3 _ m ⟨hbv, rfl⟩,
                         fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                    · have hult : vbb.ult vm1 = false := by
                        rw [hvbb, hvm1]; unfold BitVec.ult; simp [hgt]
                      have hbv : vbb = bvrBv := by
                        rw [hvbb]; dsimp only [bvrBv]; rw [ite_eq_right hgt]
                      exact FC.Head.head_wp_cmp_ugt rfl rfl
                        ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                         fun _ => hJ3 _ m ⟨hbv, rfl⟩⟩
                · intro J2 hJ2
                  by_cases hgt : (vd >>> (44 : BitVec 64)).toNat < (td >>> (44 : BitVec 64)).toNat
                  · have hult : (vd >>> (44 : BitVec 64)).ult (td >>> (44 : BitVec 64)) = true := by
                      unfold BitVec.ult; change decide (_ < _) = true; exact decide_eq_true hgt
                    have hbv : td >>> (44 : BitVec 64) = m1Bv := by
                      dsimp only [m1Bv]; rw [ite_eq_left hgt]
                    exact FC.Head.head_wp_cmp_ugt rfl rfl
                      ⟨fun _ => hJ2 _ m ⟨hbv, rfl⟩,
                       fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                  · have hult :
                        (vd >>> (44 : BitVec 64)).ult (td >>> (44 : BitVec 64)) = false := by
                      unfold BitVec.ult; change decide (_ < _) = false; exact decide_eq_false hgt
                    have hbv : vd >>> (44 : BitVec 64) = m1Bv := by
                      dsimp only [m1Bv]; rw [ite_eq_right hgt]
                    exact FC.Head.head_wp_cmp_ugt rfl rfl
                      ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                       fun _ => hJ2 _ m ⟨hbv, rfl⟩⟩
              · intro J1 hJ1
                by_cases hgt : 0 < (bd >>> (44 : BitVec 64)).toNat
                · have hult : (0#64 : BitVec 64).ult (bd >>> (44 : BitVec 64)) = true := by
                    unfold BitVec.ult; change decide (0 < _) = true; exact decide_eq_true hgt
                  have hbv : (bd >>> (44 : BitVec 64)) - 1#64 = bbBv := by
                    dsimp only [bbBv]; rw [ite_eq_left hgt]
                  exact FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun _ => FC.Head.head_wp_sub rfl rfl (hJ1 _ m ⟨hbv, rfl⟩),
                     fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                · have hult : (0#64 : BitVec 64).ult (bd >>> (44 : BitVec 64)) = false := by
                    unfold BitVec.ult; change decide (0 < _) = false; exact decide_eq_false hgt
                  have hbv : (0#64 : BitVec 64) = bbBv := by
                    dsimp only [bbBv]; rw [ite_eq_right hgt]
                  exact FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                     fun _ => hJ1 _ m ⟨hbv, rfl⟩⟩
    · intro Js hJs
      by_cases hne : nondep ≠ 0#32
      · have hbn : (nondep != 0#32) = true := bne_iff_ne.mpr hne
        have hvne : vnd ≠ 0#32 := by rw [hvnd]; dsimp only [ndBv]; rw [hbn]; decide
        have hbv : (41#32 : BitVec 32) = seedBv := by dsimp only [seedBv]; rw [hbn]; rfl
        sym => fsteps_nogrp; tactic => exact ⟨hbv, rfl⟩
      · have hbn : (nondep != 0#32) = false := by simp [Decidable.of_not_not hne]
        have hveq : vnd = 0#32 := by rw [hvnd]; dsimp only [ndBv]; rw [hbn]; rfl
        have hbv : (37#32 : BitVec 32) = seedBv := by dsimp only [seedBv]; rw [hbn]; rfl
        sym => fsteps_nogrp; tactic => exact ⟨hbv, rfl⟩
  · intro J0 hJ0
    by_cases hne : nondep ≠ 0#32
    · have hbn : (nondep != 0#32) = true := bne_iff_ne.mpr hne
      have hbv : (1#32 : BitVec 32) = ndBv := by dsimp only [ndBv]; rw [hbn]; rfl
      sym => fsteps_nogrp; tactic => exact ⟨hbv, rfl⟩
    · have heq : nondep = 0#32 := Decidable.of_not_not hne
      have hbn : (nondep != 0#32) = false := by simp [heq]
      have hbv : (0#32 : BitVec 32) = ndBv := by dsimp only [ndBv]; rw [hbn]; rfl
      sym => fsteps_nogrp; tactic => exact ⟨hbv, rfl⟩

theorem lkExprFVarData_eq_data (id : LkName) :
    lkExprFVarData id.hash = (LkExpr.fvar id).data := by
  unfold lkExprFVarData LkExpr.data lkExprMkDataFlags lkExprMkData lkExprFlagsWord; rfl

theorem lkExprBinderData_lam_eq_data (nm : LkName) (ty bd : LkExpr) (bi : LkBinderInfo) :
    lkExprBinderData 29#32 ty.data bd.data = (LkExpr.lam nm ty bd bi).data := by
  dsimp only [lkExprBinderData, LkExpr.data]
  rw [lkExprMkDataFlags_eq_mkData_l]; simp only [lkDataHas_or_l]

theorem lkExprBinderData_forall_eq_data (nm : LkName) (ty bd : LkExpr) (bi : LkBinderInfo) :
    lkExprBinderData 31#32 ty.data bd.data = (LkExpr.forallE nm ty bd bi).data := by
  dsimp only [lkExprBinderData, LkExpr.data]
  rw [lkExprMkDataFlags_eq_mkData_l]; simp only [lkDataHas_or_l]

theorem lkExprLetData_eq_data (nm : LkName) (ty val bd : LkExpr) (nd : Bool) :
    lkExprLetData ty.data val.data bd.data (if nd then 1#32 else 0#32) =
      (LkExpr.letE nm ty val bd nd).data := by
  dsimp only [lkExprLetData, LkExpr.data]
  rw [lkExprMkDataFlags_eq_mkData_l]; simp only [lkDataHas_or_l]
  cases nd <;> rfl

theorem lkBinderInfo_mask_eq (bi : LkBinderInfo) :
    ((bi.toU8.setWidth 32 &&& 3#32).setWidth 8) = bi.toU8 := by
  cases bi <;> decide

theorem lkExprHasLooseBVar_eq_pure : ∀ (e : LkExpr) (idx : Nat),
    e.hasLooseBVar idx = lkExprHasLooseBVarPure e idx
  | .bvar _, _ => rfl
  | .fvar _, _ | .mvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, idx => by
    simp only [LkExpr.hasLooseBVar, lkExprHasLooseBVarPure, lkExprHasLooseBVar_eq_pure f,
      lkExprHasLooseBVar_eq_pure a]
  | .lam _ t b _, idx | .forallE _ t b _, idx => by
    simp only [LkExpr.hasLooseBVar, lkExprHasLooseBVarPure, lkExprHasLooseBVar_eq_pure t,
      lkExprHasLooseBVar_eq_pure b]
  | .letE _ t v b _, idx => by
    simp only [LkExpr.hasLooseBVar, lkExprHasLooseBVarPure, lkExprHasLooseBVar_eq_pure t,
      lkExprHasLooseBVar_eq_pure v, lkExprHasLooseBVar_eq_pure b]
  | .mdata _ ch, idx | .proj _ _ ch, idx => by
    simp only [LkExpr.hasLooseBVar, lkExprHasLooseBVarPure, lkExprHasLooseBVar_eq_pure ch]

/-! ## 4. `LkNameGen` Global Freshness & Unified `SfAlgLctxInvAt` State Invariant -/

/-- `nm` never collides with any future name generated by `ng` (`lkNgenAt ng k`, all `k ≥ 0`). -/
@[expose] def LkNameFreshForGen (ng : LkNameGenModel) (nm : LkName) : Prop :=
  ∀ k : Nat, nm ≠ lkNgenAt ng k

theorem lkNgenAdvance_succ_left (ng : LkNameGenModel) :
    ∀ k : Nat, lkNgenAdvance (lkNgenNextPure ng).2 k = lkNgenAdvance ng (k + 1)
  | 0 => rfl
  | k + 1 => by
    simp only [lkNgenAdvance, lkNgenAdvance_succ_left ng k]

theorem lkNgenAt_step (ng : LkNameGenModel) (k : Nat) :
    lkNgenAt (lkNgenNextPure ng).2 k = lkNgenAt ng (k + 1) := by
  unfold lkNgenAt; rw [lkNgenAdvance_succ_left]

theorem lkNameFreshForGen_ne_next {ng : LkNameGenModel} {nm : LkName}
    (h : LkNameFreshForGen ng nm) : nm ≠ (lkNgenNextPure ng).1 :=
  h 0

theorem lkNameFreshForGen_step {ng : LkNameGenModel} {nm : LkName}
    (h : LkNameFreshForGen ng nm) : LkNameFreshForGen (lkNgenNextPure ng).2 nm :=
  fun k => by rw [lkNgenAt_step]; exact h (k + 1)

theorem lkNameFreshForGen_self {ng : LkNameGenModel} (hle : ng.nextIdx ≤ lkNgenUintMax) :
    LkNameFreshForGen (lkNgenNextPure ng).2 (lkNgenNextPure ng).1 := fun k => by
  rw [lkNgenAt_step]
  exact lkNgenAt_injective ng hle (Nat.zero_ne_add_one k)

theorem lkNgenNextPure_le {ng : LkNameGenModel} (hle : ng.nextIdx ≤ lkNgenUintMax) :
    (lkNgenNextPure ng).2.nextIdx ≤ lkNgenUintMax := by
  unfold lkNgenNextPure
  by_cases hm : (ng.nextIdx == lkNgenUintMax) = true
  · rw [ite_eq_left hm]; dsimp only [lkNgenUintMax]; omega
  · rw [ite_eq_right hm]
    have hne : ng.nextIdx ≠ lkNgenUintMax := fun h => hm (beq_iff_eq.mpr h)
    dsimp only; omega

/-- Every live `LkExpr` in heap `H` contains no future generated fvar from `ng`. -/
@[expose] def LkHeapFVarsFreshForGen (ng : LkNameGenModel) (H : LkHeapMap) : Prop :=
  ∀ p eE, LiveExprIn H p eE → ∀ k : Nat, lkExprNoFVar (lkNgenAt ng k) eE

theorem lkHeapFVarsFreshForGen_step {ng : LkNameGenModel} {H : LkHeapMap}
    (h : LkHeapFVarsFreshForGen ng H) :
    LkHeapFVarsFreshForGen (lkNgenNextPure ng).2 H :=
  fun p eE he k => by rw [lkNgenAt_step]; exact h p eE he (k + 1)

theorem lkHeapFVarsFreshForGen_of_sub {ng : LkNameGenModel} {H H' : LkHeapMap}
    (h : LkHeapFVarsFreshForGen ng H)
    (hback : ∀ p eE, LiveExprIn H' p eE → LiveExprIn H p eE) :
    LkHeapFVarsFreshForGen ng H' :=
  fun p eE he k => h p eE (hback p eE he) k

/-- Every fvar name currently bound in `Δ` is fresh for all future `ng` steps. -/
@[expose] def LkVLCtxFreshForGen (ng : LkNameGenModel) (Δ : VLCtx) : Prop :=
  ∀ entry ∈ Δ.entries, ∀ id, entry.1 = some id → LkNameFreshForGen ng id

theorem lkVLCtxFreshForGen_to_fresh {ng : LkNameGenModel} {Δ : VLCtx}
    (h : LkVLCtxFreshForGen ng Δ) :
    ∀ entry ∈ Δ.entries, entry.1 ≠ some (lkNgenNextPure ng).1 := by
  intro entry hmem heq
  exact lkNameFreshForGen_ne_next (h entry hmem _ heq) rfl

theorem lkVLCtxFreshForGen_step {ng : LkNameGenModel} {Δ : VLCtx}
    (h : LkVLCtxFreshForGen ng Δ) :
    LkVLCtxFreshForGen (lkNgenNextPure ng).2 Δ :=
  fun entry hmem id hid => lkNameFreshForGen_step (h entry hmem id hid)

/-- Every fvar name recorded in monotonic `fvSt` is fresh for all future `ng` steps. -/
@[expose] def LkFVarStoreFreshForGen (ng : LkNameGenModel) (fvSt : SfFVarStore) : Prop :=
  ∀ id d, fvSt id = some d → LkNameFreshForGen ng id

theorem lkFVarStoreFreshForGen_none_next {ng : LkNameGenModel} {fvSt : SfFVarStore}
    (h : LkFVarStoreFreshForGen ng fvSt) : fvSt (lkNgenNextPure ng).1 = none := by
  cases h0 : fvSt (lkNgenNextPure ng).1 with
  | none => rfl
  | some d => exact False.elim (lkNameFreshForGen_ne_next (h _ d h0) rfl)

theorem lkFVarStoreFreshForGen_step_insert {ng : LkNameGenModel} {fvSt : SfFVarStore}
    (hle : ng.nextIdx ≤ lkNgenUintMax) (h : LkFVarStoreFreshForGen ng fvSt)
    (dNew : SfFVarDecl) :
    LkFVarStoreFreshForGen (lkNgenNextPure ng).2
      (fun id => if id = (lkNgenNextPure ng).1 then some dNew else fvSt id) := by
  intro id d hd; dsimp only at hd
  by_cases heq : id = (lkNgenNextPure ng).1
  · subst heq; exact lkNameFreshForGen_self hle
  · rw [ite_eq_right heq] at hd; exact lkNameFreshForGen_step (h id d hd)

/-- Monotonic `fvSt` update at a fresh key preserves `SfFVarStore.Le`. -/
theorem sfFVarStore_le_update_fresh {fvSt : SfFVarStore} {fid : LkName} {d : SfFVarDecl}
    (hnone : fvSt fid = none) :
    SfFVarStore.Le fvSt (fun id => if id = fid then some d else fvSt id) := by
  intro id d0 h0; dsimp only
  by_cases heq : id = fid
  · subst heq; rw [hnone] at h0; cases h0
  · rw [ite_eq_right heq]; exact h0

/-- Exact `SfCtxCompatCastB` preservation when pushing a fresh `cdecl` (`Δ.pushLam`) onto `Δ`
with updated `fvSt' := fvSt[fid ↦ .cdecl tyE]`. -/
theorem sfCtxCompatCastB_pushLam_fresh {InBound bud env oc lkenv lps v fvSt Δ}
    {fid : LkName} {tyE : LkExpr} {A' : VExpr} {u : VLevel}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hnd : VLCtx.FVarsNodup ((some fid, .vlam A') :: Δ.entries))
    (_hnone : fvSt fid = none)
    (hOldCoh : ∀ id d, fvSt id = some d → Δ.lookupFVar id ≠ none →
      match d with
      | .cdecl tE =>
        TrExprCohSub InBound bud env oc lkenv lps v (Δ.pushLam (some fid) A') tE
      | .ldecl tE vE =>
        TrExprCohSub InBound bud env oc lkenv lps v (Δ.pushLam (some fid) A') tE ∧
        TrExprCohSub InBound bud env oc lkenv lps v (Δ.pushLam (some fid) A') vE)
    (hlc : lkExprLC tyE)
    (hcoh : TrExprCohSub InBound bud env oc lkenv lps v (Δ.pushLam (some fid) A') tyE)
    (htr : TrExprS env lkenv lps Δ tyE A')
    (hBu : InBound (u.eval v))
    (hAT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx A' (.sort u)) :
    SfCtxCompatCastB InBound bud env oc lkenv lps v
      (fun id => if id = fid then some (.cdecl tyE) else fvSt id) (Δ.pushLam (some fid) A') := by
  have hLift1 : ∀ {e1 e2 T : VExpr},
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e1 e2 T →
      IsDefEqCastB InBound bud env oc lps.length v (A' :: Δ.toVCtx)
        (e1.liftN 1 0) (e2.liftN 1 0) (T.liftN 1 0) :=
    fun h => IsDefEqCastB.liftN hcl hcur (CtxLift.zero (Δ := [A']) rfl) h
  intro id d e' hst hlu; dsimp only at hst
  rcases hnd with ⟨hFresh, _⟩
  by_cases hid : id = fid
  · subst hid; rw [ite_eq_left rfl] at hst; cases hst
    simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar, beq_self_eq_true, ↓reduceIte,
      Option.some.injEq] at hlu
    subst hlu
    exact ⟨hlc, hcoh, A'.liftN 1 0, u, trExprS_weaken_lam hcl hFresh hlc htr, .bvar .zero, hBu,
      hLift1 hAT⟩
  · rw [ite_eq_right hid] at hst
    have hbf : (fid == id) = false := beq_false_of_ne (Ne.symm hid)
    simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar, hbf, Bool.false_eq_true,
      ↓reduceIte] at hlu
    cases hlu0 : vLCtxLookupFVar Δ.entries id with
    | none => rw [hlu0] at hlu; cases hlu
    | some e0 =>
      rw [hlu0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
      have hne0 : Δ.lookupFVar id ≠ none := by simp [VLCtx.lookupFVar, hlu0]
      have hc0 := hcompat id d e0 hst hlu0
      have hcoh' := hOldCoh id d hst hne0
      cases d with
      | cdecl tE =>
        rcases hc0 with ⟨hlc0, _, ty0, u0, htr0, heT0, hBu0, htyS0⟩
        exact ⟨hlc0, hcoh', ty0.liftN 1 0, u0, trExprS_weaken_lam hcl hFresh hlc0 htr0,
          hLift1 heT0, hBu0, hLift1 htyS0⟩
      | ldecl tE vE =>
        rcases hc0 with ⟨hlcT, hlcV, _, _, ty0, val0, u0, htrT, htrV, heT0, hBu0, htyS0, hdef0⟩
        exact ⟨hlcT, hlcV, hcoh'.1, hcoh'.2, ty0.liftN 1 0, val0.liftN 1 0, u0,
          trExprS_weaken_lam hcl hFresh hlcT htrT, trExprS_weaken_lam hcl hFresh hlcV htrV,
          hLift1 heT0, hBu0, hLift1 htyS0, hLift1 hdef0⟩

/-- Exact `SfCtxCompatCastB` preservation when pushing a fresh `ldecl` (`Δ.pushLet`) onto `Δ`
with updated `fvSt' := fvSt[fid ↦ .ldecl tyE valE]`. -/
theorem sfCtxCompatCastB_pushLet_fresh {InBound bud env oc lkenv lps v fvSt Δ}
    {fid : LkName} {tyE valE : LkExpr} {ty' val' : VExpr} {u : VLevel}
    (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hnd : VLCtx.FVarsNodup ((some fid, .vlet ty' val') :: Δ.entries))
    (_hnone : fvSt fid = none)
    (hOldCoh : ∀ id d, fvSt id = some d → Δ.lookupFVar id ≠ none →
      match d with
      | .cdecl tE =>
        TrExprCohSub InBound bud env oc lkenv lps v (Δ.pushLet (some fid) ty' val') tE
      | .ldecl tE vE =>
        TrExprCohSub InBound bud env oc lkenv lps v (Δ.pushLet (some fid) ty' val') tE ∧
        TrExprCohSub InBound bud env oc lkenv lps v (Δ.pushLet (some fid) ty' val') vE)
    (hlcT : lkExprLC tyE) (hlcV : lkExprLC valE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v (Δ.pushLet (some fid) ty' val') tyE)
    (hcohV : TrExprCohSub InBound bud env oc lkenv lps v (Δ.pushLet (some fid) ty' val') valE)
    (htrT : TrExprS env lkenv lps Δ tyE ty') (htrV : TrExprS env lkenv lps Δ valE val')
    (hBu : InBound (u.eval v))
    (hTyS : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort u))
    (hValT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx val' ty') :
    SfCtxCompatCastB InBound bud env oc lkenv lps v
      (fun id => if id = fid then some (.ldecl tyE valE) else fvSt id)
      (Δ.pushLet (some fid) ty' val') := by
  intro id d e' hst hlu; dsimp only at hst
  rcases hnd with ⟨hFresh, _⟩
  by_cases hid : id = fid
  · subst hid; rw [ite_eq_left rfl] at hst; cases hst
    simp only [VLCtx.pushLet, VLCtx.lookupFVar, vLCtxLookupFVar, beq_self_eq_true, ↓reduceIte,
      Option.some.injEq] at hlu
    subst hlu
    exact ⟨hlcT, hlcV, hcohT, hcohV, ty', val', u, trExprS_weaken_let hFresh hlcT htrT,
      trExprS_weaken_let hFresh hlcV htrV, hValT, hBu, hTyS, hValT⟩
  · rw [ite_eq_right hid] at hst
    have hbf : (fid == id) = false := beq_false_of_ne (Ne.symm hid)
    simp only [VLCtx.pushLet, VLCtx.lookupFVar, vLCtxLookupFVar, hbf, Bool.false_eq_true,
      ↓reduceIte] at hlu
    have hne0 : Δ.lookupFVar id ≠ none := by simp [VLCtx.lookupFVar, hlu]
    have hc0 := hcompat id d e' hst hlu
    have hcoh' := hOldCoh id d hst hne0
    cases d with
    | cdecl tE =>
      rcases hc0 with ⟨hlc0, _, ty0, u0, htr0, heT0, hBu0, htyS0⟩
      exact ⟨hlc0, hcoh', ty0, u0, trExprS_weaken_let hFresh hlc0 htr0, heT0, hBu0, htyS0⟩
    | ldecl tE vE =>
      rcases hc0 with ⟨hlcT0, hlcV0, _, _, ty0, val0, u0, htrT0, htrV0, heT0, hBu0, htyS0, hdef0⟩
      exact ⟨hlcT0, hlcV0, hcoh'.1, hcoh'.2, ty0, val0, u0,
        trExprS_weaken_let hFresh hlcT0 htrT0, trExprS_weaken_let hFresh hlcV0 htrV0,
        heT0, hBu0, htyS0, hdef0⟩

/-- Every `fvSt` entry whose key appears in `Δ` carries uniform prefix-monotone `TrExprCohSub`
(preserved automatically across every `mk_cdecl_fresh` / `mk_ldecl_fresh` push!). -/
@[expose] def SfFVarStorePrefCoh (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (fvSt : SfFVarStore) (Δ : VLCtx) : Prop :=
  ∀ id d, fvSt id = some d → Δ.lookupFVar id ≠ none →
    ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      match d with
      | .cdecl tE =>
        TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ tE
      | .ldecl tE vE =>
        TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ tE ∧
        TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ vE

theorem sfFVarStorePrefCoh_empty {InBound bud env oc lkenv lps v fvSt} :
    SfFVarStorePrefCoh InBound bud env oc lkenv lps v fvSt .empty :=
  fun _ _ _ hne => absurd rfl hne

theorem sfFVarStorePrefCoh_pushLam {InBound bud env oc lkenv lps v fvSt Δ fid tyE A'}
    (h : SfFVarStorePrefCoh InBound bud env oc lkenv lps v fvSt Δ)
    (hcoh : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ tyE) :
    SfFVarStorePrefCoh InBound bud env oc lkenv lps v
      (fun id => if id = fid then some (.cdecl tyE) else fvSt id) (Δ.pushLam (some fid) A') := by
  intro id d hst hne pref hp; dsimp only at hst
  have hEq : (pref ++ [(some fid, VLocalDecl.vlam A')]) ++ Δ.entries =
      pref ++ (Δ.pushLam (some fid) A').entries := by
    simp [VLCtx.pushLam]
  have hp' : VLCtx.FVarsNodup ((pref ++ [(some fid, .vlam A')]) ++ Δ.entries) := hEq ▸ hp
  by_cases hid : id = fid
  · subst hid; rw [ite_eq_left rfl] at hst; cases hst
    exact hEq ▸ hcoh (pref ++ [(some id, .vlam A')]) hp'
  · rw [ite_eq_right hid] at hst
    have hbf : (fid == id) = false := beq_false_of_ne (Ne.symm hid)
    have hne0 : Δ.lookupFVar id ≠ none := fun h0 => by
      simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar, hbf] at hne
      simp only [VLCtx.lookupFVar] at h0; rw [h0] at hne; exact hne rfl
    exact hEq ▸ h id d hst hne0 (pref ++ [(some fid, .vlam A')]) hp'

theorem sfFVarStorePrefCoh_pushLet {InBound bud env oc lkenv lps v fvSt Δ fid tyE valE ty' val'}
    (h : SfFVarStorePrefCoh InBound bud env oc lkenv lps v fvSt Δ)
    (hcohT : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ tyE)
    (hcohV : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ valE) :
    SfFVarStorePrefCoh InBound bud env oc lkenv lps v
      (fun id => if id = fid then some (.ldecl tyE valE) else fvSt id)
      (Δ.pushLet (some fid) ty' val') := by
  intro id d hst hne pref hp; dsimp only at hst
  have hEq : (pref ++ [(some fid, VLocalDecl.vlet ty' val')]) ++ Δ.entries =
      pref ++ (Δ.pushLet (some fid) ty' val').entries := by
    simp [VLCtx.pushLet]
  have hp' : VLCtx.FVarsNodup ((pref ++ [(some fid, .vlet ty' val')]) ++ Δ.entries) := hEq ▸ hp
  by_cases hid : id = fid
  · subst hid; rw [ite_eq_left rfl] at hst; cases hst
    exact ⟨hEq ▸ hcohT (pref ++ [(some id, .vlet ty' val')]) hp',
      hEq ▸ hcohV (pref ++ [(some id, .vlet ty' val')]) hp'⟩
  · rw [ite_eq_right hid] at hst
    have hbf : (fid == id) = false := beq_false_of_ne (Ne.symm hid)
    have hne0 : Δ.lookupFVar id ≠ none := fun h0 => by
      simp only [VLCtx.pushLet, VLCtx.lookupFVar, vLCtxLookupFVar, hbf] at hne
      simp only [VLCtx.lookupFVar] at h0; rw [h0] at hne; exact hne rfl
    exact hEq ▸ h id d hst hne0 (pref ++ [(some fid, .vlet ty' val')]) hp'

/-- **Wave-E3 `LocalCtx`-Enabled Unified TypeChecker Invariant (`SfAlgLctxInvAt`):**
Exact refinement of `SfUnifiedTcInvAt` (`UnivTcCicUnifiedWpBase`) replacing the uninitialized
`region (st + 24#64) 16` with LIVE `lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx` counted in
`LkRcInv` (`rcUnit ngPfx`), paired with global monotonicity freshness (`LkHeapFVarsFreshForGen`,
`LkVLCtxFreshForGen`, `LkFVarStoreFreshForGen`) and `SfFVarStorePrefCoh`! -/
@[expose] def SfAlgLctxInvAt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (fvSt : SfFVarStore) (ng : LkNameGenModel) (H : LkHeapMap) (Fr : SfUnifiedFrame)
    (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  let R := Fr.1
  let A := Fr.2.1
  let F := Fr.2.2
  LkExtFramed A F ∧
  ∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat) (ngPfx ngIdx : BitVec 64),
    let R_loc : BitVec 64 → Nat :=
      fun p => rcUnit dyn.head p + rcUnit ngPfx p + sfTcCachesMapRc cs p + R_pin p
    (∀ p, cs.bufLive p = none ∨ A p = none) ∧
    LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkHeapTcWf cfg.base.M H ∧
    LkHeapMpzWf H ∧ LkHeapMpzBoundWf H ∧
    (∀ p o, H p = some o → LkObjCsSzWf o) ∧
    LkRcInv H (fun p => R_loc p + rcFull cfg.R_env R p) ∧
    (∀ p, rcSupp (fun q => R_loc q + rcFull cfg.R_env R q) p → LkLiveObjAtH H p) ∧
    SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs ∧
    dyn.fl.toNat ≤ k ∧
    SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ ∧
    SfFVarStorePrefCoh InBound bud env oc lkenv lps v fvSt Δ ∧
    VLCtx.FVarsNodup Δ.entries ∧
    LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries ∧
    LiveLpsIn H dyn.lpP lps ∧
    (dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP) ∧
    LiveNameIn H ngPfx ng.pfx ∧
    ngIdx.toNat = ng.nextIdx ∧ ng.nextIdx ≤ lkNgenUintMax ∧
    LkHeapFVarsFreshForGen ng H ∧
    LkVLCtxFreshForGen ng Δ ∧
    LkFVarStoreFreshForGen ng fvSt ∧
    (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
     lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
       cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
       dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cs.mem cfg.base.st ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ ⋆ F) m

/-- Direct projection `SfAlgLctxInvAt → SfUnifiedTcInvAt`: every one of `UnivTcCicUnifiedWp`'s
`66` unified theorems applies immediately to `SfAlgLctxInvAt`! -/
theorem SfAlgLctxInvAt.to_unified {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H Fr Δ lps k m}
    (h : SfAlgLctxInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H Fr Δ lps k m) :
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m := by
  rcases h with ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0, hrc,
    hRlive, hcs, hfl, hcompat, _, hndV, hch, hlp, hrlp, _, _, _, _, _, _, hmem⟩
  let R_pin' : BitVec 64 → Nat := fun p => R_pin p + rcUnit ngPfx p
  have hsum :
      (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin' p) + rcFull cfg.R_env Fr.1 p) =
      (fun p => (rcUnit dyn.head p + rcUnit ngPfx p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env Fr.1 p) := by
    funext p; dsimp only [R_pin']; omega
  have hngReg : ∀ m0, lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx m0 →
      region (cfg.base.st + 24#64) 16 m0 := fun m0 hm0 => by
    unfold lkNameGenMem at hm0
    have h1 := sep_mono (fun _ => cell64_to_region8) hm0
    have h2 := sep_mono_r (fun _ => cell64_to_region8) h1
    rw [region_merge_eq (a := cfg.base.st + 24#64) (n1 := 8) (n2 := 8) (n := 16)
      (by decide) (by decide)] at h2
    exact h2
  have hmem' := sep_mono hngReg (by fperm hmem :
    (lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ _) m)
  refine ⟨hFr, dyn, cs, R_pin', hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0,
    hsum.symm ▸ hrc, hsum.symm ▸ hRlive,
    sfUnifiedCachesWf_mono_Rpin (fun p => Nat.le_add_right _ _) hcs, hfl, hcompat, hndV, hch, hlp,
    hrlp.imp id (heapReach_mono_root (fun q hq => by
      unfold rcSupp R_pin' at *; dsimp only at *; omega) dyn.lpP),
    by fperm hmem'⟩

theorem SfAlgLctxInvAt.to_liveHeapInv {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H Fr Δ lps k m}
    (h : SfAlgLctxInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H Fr Δ lps k m) :
    LkLiveHeapInv cfg.base.rt H m :=
  h.to_unified.to_liveHeapInv

theorem SfAlgLctxInvAt.to_heapWf {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H Fr Δ lps k m}
    (h : SfAlgLctxInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H Fr Δ lps k m) :
    LkHeapWf H :=
  h.to_unified.to_heapWf

theorem SfAlgLctxInvAt.to_noDangling {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H Fr Δ lps k m}
    (h : SfAlgLctxInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H Fr Δ lps k m) :
    LkHeapNoDanglingH H :=
  h.to_unified.to_noDangling

theorem SfAlgLctxInvAt.to_rcInv {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H Fr Δ lps k m}
    (h : SfAlgLctxInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H Fr Δ lps k m) :
    LkRcInv H (rcFull cfg.R_env Fr.1) :=
  h.to_unified.to_rcInv

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfAlgLctxTargetFns
#assert_std3 sfAlgLctxTargetFns_mem_rtLiveMod
#assert_std3 sfAlgLctxTargetFns_mem_fullMod
#assert_std3 rcAddList
#assert_std3 rcAddList_nil
#assert_std3 rcAddList_cons
#assert_std3 lkRcAcc_alloc_steal_list
#assert_std3 lkHeapWf_insert_fresh_lctx
#assert_std3 lkHeapNoDanglingH_insert_fresh_lctx
#assert_std3 lkHeapMpzWf_insert_nonMpz_lctx
#assert_std3 lkHeapMpzBoundWf_insert_nonMpz_lctx
#assert_std3 lkObjCsSzWf_insert_fresh_lctx
#assert_std3 lkCtorObj_wf_cs_lctx
#assert_std3 liveExprIn_insert_fresh_nonExpr
#assert_std3 not_liveExprIn_of_other_ne
#assert_std3 liveExprIn_insert_fresh_expr
#assert_std3 lkHeapTcWf_insert_nonExpr_lctx
#assert_std3 lkHeapTcWf_insert_expr_lctx
#assert_std3 lkNameMkNumExtSpec
#assert_std3 lkNameMkNumExtSpec_mono
#assert_std3 lk_name_mk_num_ext_wp
#assert_std3 lkExprMkFVarExtSpec
#assert_std3 lkExprMkFVarExtSpec_mono
#assert_std3 lk_expr_mk_fvar_ext_wp
#assert_std3 lkExprMkBinderExtSpec
#assert_std3 lkExprMkBinderExtSpec_mono
#assert_std3 lk_expr_mk_lam_ext_wp
#assert_std3 lk_expr_mk_forall_ext_wp
#assert_std3 lkExprMkLetExtSpec
#assert_std3 lkExprMkLetExtSpec_mono
#assert_std3 lk_expr_mk_let_ext_wp
#assert_std3 lkExprFVarData_eq_data
#assert_std3 lkExprBinderData_lam_eq_data
#assert_std3 lkExprBinderData_forall_eq_data
#assert_std3 lkExprLetData_eq_data
#assert_std3 lkBinderInfo_mask_eq
#assert_std3 lkExprHasLooseBVar_eq_pure
#assert_std3 LkNameFreshForGen
#assert_std3 lkNgenAdvance_succ_left
#assert_std3 lkNgenAt_step
#assert_std3 lkNameFreshForGen_ne_next
#assert_std3 lkNameFreshForGen_step
#assert_std3 lkNameFreshForGen_self
#assert_std3 lkNgenNextPure_le
#assert_std3 LkHeapFVarsFreshForGen
#assert_std3 lkHeapFVarsFreshForGen_step
#assert_std3 lkHeapFVarsFreshForGen_of_sub
#assert_std3 LkVLCtxFreshForGen
#assert_std3 lkVLCtxFreshForGen_to_fresh
#assert_std3 lkVLCtxFreshForGen_step
#assert_std3 LkFVarStoreFreshForGen
#assert_std3 lkFVarStoreFreshForGen_none_next
#assert_std3 lkFVarStoreFreshForGen_step_insert
#assert_std3 sfFVarStore_le_update_fresh
#assert_std3 sfCtxCompatCastB_pushLam_fresh
#assert_std3 sfCtxCompatCastB_pushLet_fresh
#assert_std3 SfFVarStorePrefCoh
#assert_std3 sfFVarStorePrefCoh_empty
#assert_std3 sfFVarStorePrefCoh_pushLam
#assert_std3 sfFVarStorePrefCoh_pushLet
#assert_std3 SfAlgLctxInvAt
#assert_std3 SfAlgLctxInvAt.to_unified
#assert_std3 SfAlgLctxInvAt.to_liveHeapInv
#assert_std3 SfAlgLctxInvAt.to_heapWf
#assert_std3 SfAlgLctxInvAt.to_noDangling
#assert_std3 SfAlgLctxInvAt.to_rcInv

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
