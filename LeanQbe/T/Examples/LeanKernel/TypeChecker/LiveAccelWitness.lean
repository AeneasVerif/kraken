/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
public import LeanQbe.T.Examples.LeanKernel.Spec.VEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.Typing
public import LeanQbe.T.Examples.LeanKernel.Spec.TrExpr
public import LeanQbe.T.Examples.LeanKernel.Spec.Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Concrete Finite-`Mem 64` Live-Acceleration Non-Vacuity Witnesses (`TypeChecker/LiveAccelWitness`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`)
concrete finite-`Mem 64` non-vacuity witnesses exercising compiled LIVE `lk_tc_accel_dispatch.body`
inside the closed `336`-function `lkTcStateLiveCertMod` (`TypeChecker/LiveAccelWp`) with
`tc->hooks = 0x1100 ≠ 0#64`:
1. **`nv_lk_tc_accel_dispatch_live_hit`**: concrete `progCopyXor` Mode-V trigger
   (`nvCopyXorTrigE` -> `nvCopyXorResE`, `@Res.ok (Nat × Nat) (Prod.mk 4 sampleOutBuf)`) on a
   concrete `0x20000`-byte `Mem 64` with `tc->hooks = nvLiveHooks ≠ 0#64`, initializing the
   `C0MultiHeap` (`c0_mheap_init` + `c0_mheap_add_region`), invoking LIVE `lk_tc_accel_dispatch`,
   incrementing `hooks->hits` from `0#64` to `1#64`, restoring `in_accel_hook = 0#32`, freeing
   `wctx` (`AllocMap.empty`), returning `nvLiveRes`, and proving `LkWhnfRel` / `LkDefEqRel` on
   `envPinnedConcrete {}` + concrete post-state `m1 : Mem 64` inhabitation!
2. **`nv_lk_tc_accel_dispatch_error_failclosed`**: concrete fail-closed error witness on the same
   live `hooks ≠ 0#64` `progCopyXor` arena where the callback sets `wctx->last_err = 1#32`
   (`LK_WHNF_ERR_OOM`) and returns non-zero `nvLiveRes`; LIVE `lk_tc_accel_dispatch` frees `wctx`,
   drops `nvLiveRes` via `lk_dec`, records `tc->diag.err = 15#32` (`LK_ERR_OOM`), restores
   `in_accel_hook = 0#32`, and returns `0#64`!
3. **`nv_tc_whnf_sound_live_accel`**: live `EngineWpCore2.lk_tc_whnf_sound_isDefEq` instantiation
   on `envEq` with `tc->hooks = nvLiveHooks ≠ 0#64` and `"lk_tc_accel_dispatch"` backed directly
   by compiled `Func.wpRoInd ... lk_tc_accel_dispatch.body`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
open LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.LiveAccelWitness leaked arch imports: {arch.toList}"

/-! ## 1. Concrete Addresses, Terms, Headers, & Callback Environments -/

public section

/-- Concrete addresses for all live `lk_tc_accel_dispatch` finite-`Mem 64` witnesses. -/
@[expose] def nvLiveRt    : BitVec 64 := 0x0800#64
@[expose] def nvLiveTc    : BitVec 64 := 0x1000#64
@[expose] def nvLiveSt    : BitVec 64 := 0x1080#64
@[expose] def nvLiveHooks : BitVec 64 := 0x1100#64
@[expose] def nvLiveProof : BitVec 64 := 0x1200#64
@[expose] def nvLiveApp   : BitVec 64 := 0x1240#64
@[expose] def nvLiveRes   : BitVec 64 := 0x1280#64
@[expose] def nvLivePool  : BitVec 64 := 0x4000#64
@[expose] def nvLiveCb    : BitVec 64 := 0x8000#64
@[expose] def nvLiveReg   : BitVec 64 := 0x10000#64

/-- Closed `<= std3` proof term `True.intro`, safe LQB0 `progCopyXor` Mode-V trigger, and exact
`evalFuelFree` result expression `@Res.ok (Nat × Nat) (Prod.mk 4 sampleOutBuf)`. -/
@[expose] def nvCopyXorProofE : LkExpr := .const (lkStrName2 "True" "intro") []
@[expose] def nvCopyXorTrigE  : LkExpr :=
  lkMkRunSafeLqb0WpApp {} (encodeMod0 progCopyXor) sampleInBuf 8 64 nvCopyXorProofE
@[expose] def nvCopyXorResE   : LkExpr := lkMkResOkPairExpr {} 4 sampleOutBuf

/-- Well-typed ground `LK_EXPR_APP` β-redex `(fun f : Prop → Prop => f) (fun x : Prop => x)`
of type `Prop → Prop` in `envEq` for the live `hooks ≠ 0#64` `EngineWpCore2` `whnf` witness. -/
@[expose] def nvLivePropArrE : LkExpr :=
  .forallE (lkStrName1 "x") (.sort .zero) (.sort .zero) .default
@[expose] def nvLivePropArrV : VExpr := .forallE (.sort .zero) (.sort .zero)
@[expose] def nvLiveIdLamE : LkExpr :=
  .lam (lkStrName1 "x") (.sort .zero) (.bvar 0) .default
@[expose] def nvLiveIdLamV : VExpr := .lam (.sort .zero) (.bvar 0)
@[expose] def nvLiveOuterLamE : LkExpr :=
  .lam (lkStrName1 "f") nvLivePropArrE (.bvar 0) .default
@[expose] def nvLiveBetaE : LkExpr := .app nvLiveOuterLamE nvLiveIdLamE
@[expose] def nvLiveBetaV : VExpr :=
  .app (.lam nvLivePropArrV (.bvar 0)) nvLiveIdLamV

/-- Persistent (`rc = 0#32`, `other = 2#8`) headers for `Const`, `App`, and `Lam` nodes. -/
@[expose] def nvHdrConst : LeanObjHdr := { rc := 0#32, csSz := 32#16, other := 2#8, tag := 4#8 }
@[expose] def nvHdrApp0  : LeanObjHdr := { rc := 0#32, csSz := 32#16, other := 2#8, tag := 5#8 }
@[expose] def nvHdrLam0  : LeanObjHdr := { rc := 0#32, csSz := 32#16, other := 2#8, tag := 6#8 }

/-- Persistent 3-node object slab (`nvLiveProof`, `nvLiveApp`, `nvLiveRes`) at `+0x1200..+0x12A0`.
-/
abbrev nvLiveObjMem (hdrP hdrA hdrR : LeanObjHdr) (dP dA dR : BitVec 64) :
    Mem 64 → Prop :=
  (LeanObjHdr.bytesRep.atPtr nvLiveProof hdrP ⋆ cell64 (nvLiveProof + 8#64) 1#64 ⋆
    cell64 (nvLiveProof + 16#64) 1#64 ⋆ cell64 (nvLiveProof + 24#64) dP) ⋆
  (LeanObjHdr.bytesRep.atPtr nvLiveApp hdrA ⋆ cell64 (nvLiveApp + 8#64) 1#64 ⋆
    cell64 (nvLiveApp + 16#64) nvLiveProof ⋆ cell64 (nvLiveApp + 24#64) dA) ⋆
  (LeanObjHdr.bytesRep.atPtr nvLiveRes hdrR ⋆ cell64 (nvLiveRes + 8#64) 1#64 ⋆
    cell64 (nvLiveRes + 16#64) nvLiveProof ⋆ cell64 (nvLiveRes + 24#64) dR)

/-- Unused padding bytes inside `LkTypeChecker` at `nvLiveTc`. -/
abbrev nvLiveTcPad : Mem 64 → Prop :=
  bytes (nvLiveTc + 8#64) (List.replicate 40 0) ⋆
  bytes (nvLiveTc + 112#64) (List.replicate 8 0)

/-- Concrete CPS callback environment for Mode-V hit: checks `e == nvLiveApp`, leaves
`wctx->last_err = 0#32`, and returns `nvLiveRes`. -/
@[expose] def nvLivePsiHit : CodeSpecEnv := fun fn as bs xs m Q _ =>
  ∃ h : fn = nvLiveCb ∧ as = [i64, i64, i64, i64] ∧ bs = [i64],
    (h.2.1 ▸ xs).2.2.1 = nvLiveApp ∧ (h.2.2 ▸ Q) (nvLiveRes, ()) m

/-- Concrete CPS callback environment for fail-closed error test: checks `e == nvLiveApp`, sets
`wctx->last_err = 1#32` (`LK_WHNF_ERR_OOM`), and still returns non-zero `nvLiveRes` so LIVE
`lk_tc_accel_dispatch` must free `wctx`, `lk_dec(nvLiveRes)`, set `tc->diag.err = 15#32`, and
return `0#64`. -/
@[expose] def nvLivePsiErr : CodeSpecEnv := fun fn as bs xs m Q _ =>
  ∃ h : fn = nvLiveCb ∧ as = [i64, i64, i64, i64] ∧ bs = [i64],
    let args := h.2.1 ▸ xs
    let wctx := args.2.1
    args.2.2.1 = nvLiveApp ∧
    ∃ (oldErr : BitVec 32) (Re : Mem 64 → Prop),
      (cell (t := i32) (wctx + 64#64) oldErr ⋆ Re) m ∧
      ∀ m', (cell (t := i32) (wctx + 64#64) 1#32 ⋆ Re) m' → (h.2.2 ▸ Q) (nvLiveRes, ()) m'

/-- Initial single-region entry created by `c0_mheap_add_region(nvLiveRt, nvLiveReg, 33500)`. -/
@[expose] def nvLiveInitRegs : List RegionEntry :=
  [{ h := nvLiveReg + BitVec.ofNat 64 (initPad nvLiveReg),
     base := nvLiveReg, cap := 33500, live := AllocMap.empty }]

end

/-! ## 2. Concrete Finite-`Mem 64` Arena Constructors & Shared Live Dispatch Lemma -/

private theorem nv_region_to_mheapSlot (mh : BitVec 64) {m : Mem 64}
    (hm : region mh 1552 m) : mheapSlot mh m := by
  have h1 : region mh 1552 = (region mh 8 ⋆ region (mh + 8#64) 1544) :=
    (region_merge_eq (by decide) (by decide)).symm
  have h2 : region (mh + 8#64) 1544 =
      (region (mh + 8#64) 8 ⋆ region (mh + 8#64 + 8#64) 1536) :=
    (region_merge_eq (by decide) (by decide)).symm
  have h3 : region (mh + 16#64) 1536 =
      (region (mh + 16#64) 512 ⋆ region (mh + 16#64 + 512#64) 1024) :=
    (region_merge_eq (by decide) (by decide)).symm
  have h4 : region (mh + 528#64) 1024 =
      (region (mh + 528#64) 512 ⋆ region (mh + 528#64 + 512#64) 512) :=
    (region_merge_eq (by decide) (by decide)).symm
  rw [h1, h2, show mh + 8#64 + 8#64 = mh + 16#64 by bv_omega,
    h3, show mh + 16#64 + 512#64 = mh + 528#64 by bv_omega,
    h4, show mh + 528#64 + 512#64 = mh + 1040#64 by bv_omega] at hm
  rcases sep_iff.mp hm with ⟨m1, m2345, hu1, hd1, hm1, hm2345⟩
  rcases sep_iff.mp hm2345 with ⟨m2, m345, hu2, hd2, hm2, hm345⟩
  rcases sep_iff.mp hm345 with ⟨m3, m45, hu3, hd3, hm3, hm45⟩
  rcases sep_iff.mp hm45 with ⟨m4, m5, hu4, hd4, hm4, hm5⟩
  obtain ⟨nr, hnr⟩ := region_to_cell_bits (b := 8) hm1
  obtain ⟨act, hact⟩ := region_to_cell_bits (b := 8) hm2
  obtain ⟨hs, hhs, hmh⟩ := LeanQbe.T.region_to_array64 64 (by decide) hm3
  obtain ⟨bs, hbs, hmb⟩ := LeanQbe.T.region_to_array64 64 (by decide) hm4
  obtain ⟨es, hes, hme⟩ := LeanQbe.T.region_to_array64 64 (by decide) hm5
  refine ⟨nr, act, hs, bs, es, hhs, hbs, hes, ?_⟩
  have hall : (cell64 mh nr ⋆ (cell64 (mh + 8#64) act ⋆
      (array64 (mh + 16#64) hs ⋆ (array64 (mh + 528#64) bs ⋆ array64 (mh + 1040#64) es)))) m :=
    sep_iff.mpr ⟨m1, m2345, hu1, hd1, hnr, sep_iff.mpr ⟨m2, m345, hu2, hd2, hact,
      sep_iff.mpr ⟨m3, m45, hu3, hd3, hmh, sep_iff.mpr ⟨m4, m5, hu4, hd4, hmb, hme⟩⟩⟩⟩
  fperm hall

private theorem nv_region_split_at {a : BitVec 64} {n1 n2 : Nat} (hfit : n1 + n2 ≤ 2 ^ 64) :
    region a (n1 + n2) = (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) :=
  (region_merge_eq rfl hfit).symm

private theorem nv_mem_of_region {a : BitVec 64} {n : Nat} {m : Mem 64}
    (h : region a n m) (k : BitVec 64) :
    k ∈ m ↔ ∃ i < n, k = a + BitVec.ofNat 64 i := by
  rcases h with ⟨bs, hlen, rfl⟩
  rw [mem_At_iff, hlen]

private theorem nv_sep_replace_region {a : BitVec 64} {n : Nat} {P R : Mem 64 → Prop}
    {m mP : Mem 64} (hm : (region a n ⋆ R) m) (hP : P mP) (hreg : region a n mP) :
    ∃ m', (P ⋆ R) m' := by
  obtain ⟨m1, m2, _, hd, hr1, hm2⟩ := sep_iff.mp hm
  refine ⟨mP.union m2, sep_iff.mpr ⟨mP, m2, rfl, ?_, hP, hm2⟩⟩
  rw [eq_empty_iff_forall_not_mem] at hd ⊢
  intro k hk
  rw [inter_eq, mem_inter_iff] at hk
  apply hd k
  rw [inter_eq, mem_inter_iff]
  exact ⟨(nv_mem_of_region hr1 k).mpr ((nv_mem_of_region hreg k).mp hk.1), hk.2⟩

private theorem nv_eq_sep_append {a : BitVec 64} {b1 b2 : List UInt8}
    (hfit : b1.length + b2.length ≤ 2 ^ 64) {P Q : Mem 64 → Prop}
    (h1 : Eq (b1.At a) = P) (h2 : Eq (b2.At (a + BitVec.ofNat 64 b1.length)) = Q) :
    Eq ((b1 ++ b2).At a) = (P ⋆ Q) := by
  rw [eq_append_At a b1 b2 hfit, h1, h2]

private theorem nv_at_triple64 (a v0 v1 v2 : BitVec 64) :
    let bs := Int.toBytes 8 v0.toInt ++ Int.toBytes 8 v1.toInt ++ Int.toBytes 8 v2.toInt
    (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2) (bs.At a) ∧
    region a 24 (bs.At a) := by
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun _ => Int.toBytes_length 8 _
  have h0 : Eq ((Int.toBytes 8 v0.toInt ++ Int.toBytes 8 v1.toInt ++
      Int.toBytes 8 v2.toInt).At a) =
      (cell64 a v0 ⋆ (cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2)) := by
    simp only [List.append_assoc]
    refine nv_eq_sep_append (by simp [h8]) rfl ?_; simp only [h8]
    refine nv_eq_sep_append (by simp [h8]) rfl ?_
    simp only [h8, show a + 8#64 + 8#64 = a + 16#64 by bv_omega]; rfl
  exact ⟨by have hm := mem_at_cast h0; fperm hm, ⟨_, by simp [h8], rfl⟩⟩

private theorem nv_at_quad64 (a v0 v1 v2 v3 : BitVec 64) :
    let bs := Int.toBytes 8 v0.toInt ++ Int.toBytes 8 v1.toInt ++
      Int.toBytes 8 v2.toInt ++ Int.toBytes 8 v3.toInt
    (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2 ⋆ cell64 (a + 24#64) v3)
      (bs.At a) ∧
    region a 32 (bs.At a) := by
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun _ => Int.toBytes_length 8 _
  have h0 : Eq ((Int.toBytes 8 v0.toInt ++ Int.toBytes 8 v1.toInt ++
      Int.toBytes 8 v2.toInt ++ Int.toBytes 8 v3.toInt).At a) =
      (cell64 a v0 ⋆ (cell64 (a + 8#64) v1 ⋆
        (cell64 (a + 16#64) v2 ⋆ cell64 (a + 24#64) v3))) := by
    simp only [List.append_assoc]
    refine nv_eq_sep_append (by simp [h8]) rfl ?_; simp only [h8]
    refine nv_eq_sep_append (by simp [h8]) rfl ?_
    simp only [h8, show a + 8#64 + 8#64 = a + 16#64 by bv_omega]
    refine nv_eq_sep_append (by simp [h8]) rfl ?_
    simp only [h8, show a + 16#64 + 8#64 = a + 24#64 by bv_omega]; rfl
  exact ⟨by have hm := mem_at_cast h0; fperm hm, ⟨_, by simp [h8], rfl⟩⟩

private theorem nv_at_hooks_live (a cb hits : BitVec 64) :
    ∃ mH : Mem 64,
      lkAccelHooksMem a cb 0#64 0#32 1#32 hits 0#64 0#64 mH ∧ region a 48 mH := by
  let bs := Int.toBytes 8 cb.toInt ++ Int.toBytes 8 (0#64 : BitVec 64).toInt ++
    Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (1#32 : BitVec 32).toInt ++
    Int.toBytes 8 hits.toInt ++ Int.toBytes 8 (0#64 : BitVec 64).toInt ++
    Int.toBytes 8 (0#64 : BitVec 64).toInt
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun _ => Int.toBytes_length 8 _
  have h4 : ∀ v : BitVec 32, (Int.toBytes 4 v.toInt).length = 4 := fun _ => Int.toBytes_length 4 _
  have hc32 : ∀ p (v : BitVec 32), Eq ((Int.toBytes 4 v.toInt).At p) = cell (t := i32) p v :=
    fun _ _ => rfl
  have h0 : Eq (bs.At a) =
      (cell64 a cb ⋆ (cell64 (a + 8#64) 0#64 ⋆
        (cell (t := i32) (a + 16#64) 0#32 ⋆ (cell (t := i32) (a + 20#64) 1#32 ⋆
          (cell64 (a + 24#64) hits ⋆ (cell64 (a + 32#64) 0#64 ⋆ cell64 (a + 40#64) 0#64)))))) := by
    dsimp only [bs]; simp only [List.append_assoc]
    refine nv_eq_sep_append (by simp [h8]) rfl ?_; simp only [h8]
    refine nv_eq_sep_append (by simp [h8]) rfl ?_
    simp only [h8, show a + 8#64 + 8#64 = a + 16#64 by bv_omega]
    refine nv_eq_sep_append (by simp [h8]) (hc32 _ _) ?_
    simp only [h4, show a + 16#64 + 4#64 = a + 20#64 by bv_omega]
    refine nv_eq_sep_append (by simp [h8]) (hc32 _ _) ?_
    simp only [h4, show a + 20#64 + 4#64 = a + 24#64 by bv_omega]
    refine nv_eq_sep_append (by simp [h8]) rfl ?_
    simp only [h8, show a + 24#64 + 8#64 = a + 32#64 by bv_omega]
    refine nv_eq_sep_append (by simp) rfl ?_
    simp only [h8, show a + 32#64 + 8#64 = a + 40#64 by bv_omega]; rfl
  refine ⟨bs.At a, ?_, ⟨bs, by simp [bs, h8], rfl⟩⟩
  have hm := mem_at_cast h0; unfold lkAccelHooksMem; fperm hm

private theorem nv_at_tc_live (fl : BitVec 64) :
    ∃ mTc : Mem 64,
      (cell64 nvLiveTc nvLiveSt ⋆ bytes (nvLiveTc + 8#64) (List.replicate 40 0) ⋆
       cell64 (nvLiveTc + 48#64) 0#64 ⋆ cell64 (nvLiveTc + 56#64) 100#64 ⋆
       cell64 (nvLiveTc + 64#64) fl ⋆
       lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
       cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆
       bytes (nvLiveTc + 112#64) (List.replicate 8 0)) mTc ∧
      region nvLiveTc 120 mTc := by
  let bs := Int.toBytes 8 nvLiveSt.toInt ++ List.replicate 40 0 ++
    Int.toBytes 8 (0#64 : BitVec 64).toInt ++ Int.toBytes 8 (100#64 : BitVec 64).toInt ++
    Int.toBytes 8 fl.toInt ++ Int.toBytes 4 (0#32 : BitVec 32).toInt ++
    Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 8 (0#64 : BitVec 64).toInt ++
    Int.toBytes 8 (0#64 : BitVec 64).toInt ++ Int.toBytes 8 (0#64 : BitVec 64).toInt ++
    Int.toBytes 8 nvLiveHooks.toInt ++ List.replicate 8 0
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun _ => Int.toBytes_length 8 _
  have h4 : ∀ v : BitVec 32, (Int.toBytes 4 v.toInt).length = 4 := fun _ => Int.toBytes_length 4 _
  have hc32 : ∀ p (v : BitVec 32), Eq ((Int.toBytes 4 v.toInt).At p) = cell (t := i32) p v :=
    fun _ _ => rfl
  have h0 : Eq (bs.At nvLiveTc) =
      (cell64 nvLiveTc nvLiveSt ⋆ (bytes (nvLiveTc + 8#64) (List.replicate 40 0) ⋆
       (cell64 (nvLiveTc + 48#64) 0#64 ⋆ (cell64 (nvLiveTc + 56#64) 100#64 ⋆
       (cell64 (nvLiveTc + 64#64) fl ⋆ (cell (t := i32) (nvLiveTc + 72#64) 0#32 ⋆
       (cell (t := i32) (nvLiveTc + 76#64) 0#32 ⋆ (cell64 (nvLiveTc + 80#64) 0#64 ⋆
       (cell64 (nvLiveTc + 88#64) 0#64 ⋆ (cell64 (nvLiveTc + 96#64) 0#64 ⋆
       (cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆
        bytes (nvLiveTc + 112#64) (List.replicate 8 0)))))))))))) := by
    dsimp only [bs]; simp only [List.append_assoc]
    refine nv_eq_sep_append (by simp [h8]) rfl ?_; simp only [h8]
    refine nv_eq_sep_append (by simp [h8]) rfl ?_
    simp only [List.length_replicate, show nvLiveTc + 8#64 + 40#64 = nvLiveTc + 48#64 by decide]
    refine nv_eq_sep_append (by simp [h8]) rfl ?_
    simp only [h8, show nvLiveTc + 48#64 + 8#64 = nvLiveTc + 56#64 by decide]
    refine nv_eq_sep_append (by simp [h8]) rfl ?_
    simp only [h8, show nvLiveTc + 56#64 + 8#64 = nvLiveTc + 64#64 by decide]
    refine nv_eq_sep_append (by simp [h8]) rfl ?_
    simp only [h8, show nvLiveTc + 64#64 + 8#64 = nvLiveTc + 72#64 by decide]
    refine nv_eq_sep_append (by simp [h8]) (hc32 _ _) ?_
    simp only [h4, show nvLiveTc + 72#64 + 4#64 = nvLiveTc + 76#64 by decide]
    refine nv_eq_sep_append (by simp [h8]) (hc32 _ _) ?_
    simp only [h4, show nvLiveTc + 76#64 + 4#64 = nvLiveTc + 80#64 by decide]
    refine nv_eq_sep_append (by simp [h8]) rfl ?_
    simp only [h8, show nvLiveTc + 80#64 + 8#64 = nvLiveTc + 88#64 by decide]
    refine nv_eq_sep_append (by simp [h8]) rfl ?_
    simp only [h8, show nvLiveTc + 88#64 + 8#64 = nvLiveTc + 96#64 by decide]
    refine nv_eq_sep_append (by simp [h8]) rfl ?_
    simp only [h8, show nvLiveTc + 96#64 + 8#64 = nvLiveTc + 104#64 by decide]
    refine nv_eq_sep_append (by simp [h8]) rfl ?_
    simp only [h8, show nvLiveTc + 104#64 + 8#64 = nvLiveTc + 112#64 by decide]; rfl
  refine ⟨bs.At nvLiveTc, ?_, ⟨bs, by simp [bs, h8], rfl⟩⟩
  have hm := mem_at_cast h0
  unfold lkKernelDiagMem
  rw [show nvLiveTc + 72#64 + 4#64 = nvLiveTc + 76#64 by decide,
    show nvLiveTc + 72#64 + 8#64 = nvLiveTc + 80#64 by decide,
    show nvLiveTc + 72#64 + 16#64 = nvLiveTc + 88#64 by decide,
    show nvLiveTc + 72#64 + 24#64 = nvLiveTc + 96#64 by decide]
  fperm hm

/-- Shared finite-`Mem 64` arena constructor for all live witnesses: builds a single concrete
`0x20000`-byte memory containing `mheapSlot 0x0800`, `LkTypeChecker` (`hooks = 0x1100 ≠ 0`),
`LkTcState` (`rt = 0x0800`, `pool = 0x4000`, `env = 0`), active `AccelHooks` (`cb = 0x8000 ≠ 0`,
`wp_mode = 1`, `in_accel_hook = 0`, `hits = hits`), persistent `Expr` nodes, and the `33500`-byte
`0x10000` heap region! -/
private theorem nv_live_base_mem_exists (fl hits : BitVec 64)
    (hdrP hdrA hdrR : LeanObjHdr) (dP dA dR : BitVec 64) :
    ∃ (m0 : Mem 64) (Rslack : Mem 64 → Prop),
      (mheapSlot nvLiveRt ⋆ region nvLiveReg 33500 ⋆
       cell64 nvLiveTc nvLiveSt ⋆ cell64 nvLiveSt nvLiveRt ⋆
       cell64 (nvLiveSt + 8#64) nvLivePool ⋆ cell64 (nvLiveSt + 16#64) 0#64 ⋆
       cell64 (nvLiveTc + 48#64) 0#64 ⋆ cell64 (nvLiveTc + 56#64) 100#64 ⋆
       cell64 (nvLiveTc + 64#64) fl ⋆
       lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
       cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆ nvLiveTcPad ⋆
       lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 hits 0#64 0#64 ⋆
       nvLiveObjMem hdrP hdrA hdrR dP dA dR ⋆ Rslack) m0 := by
  have h0 : region 0#64 0x20000 ((List.replicate 0x20000 (0 : UInt8)).At 0#64) :=
    ⟨List.replicate 0x20000 0, List.length_replicate, rfl⟩
  rw [show (0x20000 : Nat) = 0x0800 + (1552 + (0x01F0 + (120 + (8 + (24 + (0x0068 + (48 +
      (0x00D0 + (32 + (32 + (32 + (32 + (32 + (0xED60 + (33500 + 32036))))))))))))))) from rfl]
    at h0
  repeat rw [nv_region_split_at (by decide)] at h0
  have ha0 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x0800 = nvLiveRt := by decide
  have ha1 : nvLiveRt + BitVec.ofNat 64 1552 + BitVec.ofNat 64 0x01F0 = nvLiveTc := by decide
  have ha2 : nvLiveTc + BitVec.ofNat 64 120 + BitVec.ofNat 64 8 = nvLiveSt := by decide
  have ha3 : nvLiveSt + BitVec.ofNat 64 24 + BitVec.ofNat 64 0x0068 = nvLiveHooks := by decide
  have ha4 : nvLiveHooks + BitVec.ofNat 64 48 + BitVec.ofNat 64 0x00D0 = nvLiveProof := by decide
  have ha5 : nvLiveProof + BitVec.ofNat 64 32 + BitVec.ofNat 64 32 = nvLiveApp := by decide
  have ha6 : nvLiveApp + BitVec.ofNat 64 32 + BitVec.ofNat 64 32 = nvLiveRes := by decide
  have ha7 : nvLiveRes + BitVec.ofNat 64 32 + BitVec.ofNat 64 0xED60 = nvLiveReg := by decide
  rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7] at h0
  obtain ⟨mTc, hTc, hTcR⟩ := nv_at_tc_live fl
  obtain ⟨hSt, hStR⟩ := nv_at_triple64 nvLiveSt nvLiveRt nvLivePool 0#64
  obtain ⟨mHk, hHk, hHkR⟩ := nv_at_hooks_live nvLiveHooks nvLiveCb hits
  obtain ⟨hPr, hPrR⟩ := nv_at_quad64 nvLiveProof hdrP.toWord 1#64 1#64 dP
  obtain ⟨hAp, hApR⟩ := nv_at_quad64 nvLiveApp hdrA.toWord 1#64 nvLiveProof dA
  obtain ⟨hRs, hRsR⟩ := nv_at_quad64 nvLiveRes hdrR.toWord 1#64 nvLiveProof dR
  obtain ⟨m1, hm1⟩ := nv_sep_replace_region
    (show (region nvLiveTc 120 ⋆ _) _ by fperm h0) hTc hTcR
  obtain ⟨m2, hm2⟩ := nv_sep_replace_region
    (show (region nvLiveSt 24 ⋆ _) m1 by fperm hm1) hSt hStR
  obtain ⟨m3, hm3⟩ := nv_sep_replace_region
    (show (region nvLiveHooks 48 ⋆ _) m2 by fperm hm2) hHk hHkR
  obtain ⟨m4, hm4⟩ := nv_sep_replace_region
    (show (region nvLiveProof 32 ⋆ _) m3 by fperm hm3) hPr hPrR
  obtain ⟨m5, hm5⟩ := nv_sep_replace_region
    (show (region nvLiveApp 32 ⋆ _) m4 by fperm hm4) hAp hApR
  obtain ⟨m6, hm6⟩ := nv_sep_replace_region
    (show (region nvLiveRes 32 ⋆ _) m5 by fperm hm5) hRs hRsR
  have hm7 : (mheapSlot nvLiveRt ⋆ _) m6 :=
    sep_mono (fun _ hx => nv_region_to_mheapSlot nvLiveRt hx)
      (show (region nvLiveRt 1552 ⋆ _) m6 by fperm hm6)
  refine ⟨m6,
    region (0#64) 0x0800 ⋆ region (nvLiveRt + 1552#64) 0x01F0 ⋆
    region (nvLiveTc + 120#64) 8 ⋆ region (nvLiveSt + 24#64) 0x0068 ⋆
    region (nvLiveHooks + 48#64) 0x00D0 ⋆ region (nvLiveProof + 32#64) 32 ⋆
    region (nvLiveApp + 32#64) 32 ⋆ region (nvLiveRes + 32#64) 0xED60 ⋆
    region (nvLiveReg + 33500#64) 32036, ?_⟩
  dsimp only [nvLiveTcPad, nvLiveObjMem]
  have hhdr : ∀ p h, LeanObjHdr.bytesRep.atPtr p h = cell64 p h.toWord := fun _ _ => rfl
  rw [hhdr, hhdr, hhdr]
  fperm hm7

private theorem nv_mheap_init_in_liveMod : c0_mheap_init ∈ lkTcStateLiveCertMod.fns := by
  simp only [lkTcStateLiveCertMod, lkTcStateFullCertMod, lkEnvCertMod, c0MultiHeapMod,
    List.mem_append]
  left; left; left; left; left; left; left; left; left; left; right
  simp [c0_mheap_fns]

private theorem nv_mheap_add_in_liveMod : c0_mheap_add_region ∈ lkTcStateLiveCertMod.fns := by
  simp only [lkTcStateLiveCertMod, lkTcStateFullCertMod, lkEnvCertMod, c0MultiHeapMod,
    List.mem_append]
  left; left; left; left; left; left; left; left; left; left; right
  simp [c0_mheap_fns]

private theorem nv_run_mheap_setup (Ψ : CodeSpecEnv) {R : Mem 64 → Prop} {m0 : Mem 64}
    {Q : Mem 64 → Prop}
    (hm0 : (mheapSlot nvLiveRt ⋆ region nvLiveReg 33500 ⋆ R) m0)
    (hQ : ∀ m2, (MultiHeapInv nvLiveRt nvLiveInitRegs AllocMap.empty ⋆ R) m2 → Q m2) :
    Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv Ψ) Ψ c0_mheap_init.body (nvLiveRt, ()) m0
      (fun () m1 =>
        Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv Ψ) Ψ c0_mheap_add_region.body
          (nvLiveRt, nvLiveReg, 33500#64, ()) m1
          (fun (ok1, ()) m2 => ok1 = 1#64 ∧ Q m2) (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  apply (lkTcStateLiveCertMod_wpRoInd_ok RoState.empty Ψ c0_mheap_init
    nv_mheap_init_in_liveMod).2
  apply lkTcStateLiveCertEnv_has_mheap_init Ψ
  refine ⟨region nvLiveReg 33500 ⋆ R, by fperm hm0, fun m1 hm1 => ?_⟩
  apply (lkTcStateLiveCertMod_wpRoInd_ok RoState.empty Ψ c0_mheap_add_region
    nv_mheap_add_in_liveMod).2
  apply lkTcStateLiveCertEnv_has_mheap_add_region Ψ
  have hcap : (33500#64 : BitVec 64).toNat = 33500 := rfl
  refine ⟨[], AllocMap.empty, R, by rw [hcap]; fperm hm1, fun ok1 m2 hres => ?_⟩
  rcases hres with ⟨_, hbad, _⟩ | ⟨rfl, _, _, _, _, _, hm2⟩
  · exfalso
    have hpad : initPad nvLiveReg = 0 := by decide
    rcases hbad with h1 | h2 | h3 | h4 | ⟨_, hm, _⟩
    · unfold mheapMaxRegions at h1; simp at h1
    · exact absurd h2 (by decide)
    · rw [hcap] at h3; have : nvLiveReg.toNat = 65536 := rfl; omega
    · rw [hcap, hpad] at h4; unfold heapBytes pageStride at h4; omega
    · nomatch hm
  · rw [hcap] at hm2; dsimp only [List.nil_append] at hm2
    exact ⟨rfl, hQ m2 hm2⟩

private theorem nv_multiHeap_head_empty {mh : BitVec 64} {regs : List RegionEntry}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hne : 0 < regs.length) (hm : (MultiHeapInv mh regs AllocMap.empty ⋆ R) m) :
    ∃ r0 ∈ regs, r0.live = AllocMap.empty := by
  rcases sep_iff.mp hm with ⟨m1, _, _, _, ⟨st, _, hregs, hlive, _⟩, _⟩
  cases regs with
  | nil => simp at hne
  | cons r0 rs =>
    refine ⟨r0, List.mem_cons_self, ?_⟩
    funext p
    have hp := congrFun hlive p
    dsimp only [multiLive, AllocMap.empty] at hp ⊢
    cases hrp : r0.live p with
    | none => rfl
    | some c => rw [hrp] at hp; cases hp

private theorem nvCopyXorProof_data_ground : lkDataIsGround nvCopyXorProofE.data = true := by
  have hbv : nvCopyXorProofE.BVarRangeBounded := fun _ h => nomatch h
  exact (lkExpr_data_isGround_iff _ hbv).mpr (lkExprIsGround_const_nil _)

private theorem nvCopyXorTrig_data_ground : lkDataIsGround nvCopyXorTrigE.data = true := by
  have hbv : nvCopyXorTrigE.BVarRangeBounded := by
    unfold nvCopyXorTrigE nvCopyXorProofE lkMkRunSafeLqb0WpApp lkMkAppSpine
    simp only [List.foldl, LkExpr.BVarRangeBounded]
    exact ⟨⟨⟨⟨⟨(fun _ h => nomatch h), trivial⟩, trivial⟩, trivial⟩, trivial⟩,
      (fun _ h => nomatch h)⟩
  have hg : lkExprIsGround nvCopyXorTrigE = true :=
    lkMkRunSafeLqb0WpApp_isGround {} _ _ _ _ (lkExprIsGround_const_nil _)
  exact (lkExpr_data_isGround_iff _ hbv).mpr hg

private theorem nvCopyXorRes_data_ground : lkDataIsGround nvCopyXorResE.data = true :=
  lkMkResOkPairExpr_data_isGround {} 4 sampleOutBuf

private theorem nvCopyXor_whnfRel :
    LkWhnfRel (envPinnedConcrete {}) nvCopyXorTrigE nvCopyXorResE :=
  envPinnedConcrete_pinnedOn.runSafeLqb0Wp_reduces (encodeMod0 progCopyXor) sampleInBuf 8 64
    4 sampleOutBuf nvCopyXorProofE (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (lkExprIsGround_const_nil _) nv_progCopyXor_runSafe

private theorem nv_lkDecRc1_persistent {hdr : LeanObjHdr} (hrc : hdr.rc = 0#32) :
    lkDecRc1 hdr = hdr := by
  unfold lkDecRc1
  have h0 : hdr.rc.toNat = 0 := by rw [hrc]; rfl
  have h1 : ¬ (1 < hdr.rc.toNat ∧ hdr.rc.toNat < 2 ^ 31) := by omega
  have h2 : ¬ (lkRcStickyDrop.toNat < hdr.rc.toNat ∧ hdr.rc.toNat < 0xFFFFFFFF) := by omega
  rw [ite_eq_right h1, ite_eq_right h2]

/-- Generic CPS live-dispatch driver inside certified `336`-fn `lkTcStateLiveCertEnv Ψ`: steps
LIVE `lk_tc_accel_dispatch.body (nvLiveTc, nvLiveApp, ())` through `hooks ≠ 0`, `c0_mheap_malloc`,
`LkWhnfCtx` init, `lk_cpp0_try_reduce_accel_gated`, indirect callback `Ψ` at `nvLiveCb`, `hits+1`,
`in_accel_hook` restore, `c0_mheap_free`, and optional fail-closed `lk_dec` + `lk_tc_set_err`! -/
private theorem nv_live_dispatch_setup (Ψ : CodeSpecEnv) (werr : BitVec 32)
    (hdrP hdrA hdrR : LeanObjHdr) {dP dA dR : BitVec 64}
    (hTagA : hdrA.tag = 5#8)
    (hOffP : nvLiveProof + 8#64 + (hdrP.other.setWidth 64 <<< 3) = nvLiveProof + 24#64)
    (hOffA : nvLiveApp + 8#64 + (hdrA.other.setWidth 64 <<< 3) = nvLiveApp + 24#64)
    (hOffR : nvLiveRes + 8#64 + (hdrR.other.setWidth 64 <<< 3) = nvLiveRes + 24#64)
    (hGdP : lkDataIsGround dP = true) (hGdA : lkDataIsGround dA = true)
    (hGdR : lkDataIsGround dR = true) (hRcR : hdrR.rc = 0#32)
    {regs : List RegionEntry} {rd fl hits rej : BitVec 64} {Rext : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]}
    (hNonEmpty : 0 < regs.length)
    (hm2 : (MultiHeapInv nvLiveRt regs AllocMap.empty ⋆
      cell64 nvLiveTc nvLiveSt ⋆ cell64 nvLiveSt nvLiveRt ⋆
      cell64 (nvLiveSt + 8#64) nvLivePool ⋆ cell64 (nvLiveSt + 16#64) 0#64 ⋆
      cell64 (nvLiveTc + 48#64) rd ⋆ cell64 (nvLiveTc + 56#64) 100#64 ⋆
      cell64 (nvLiveTc + 64#64) fl ⋆
      lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
      cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆ nvLiveTcPad ⋆
      lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 hits 0#64 rej ⋆
      nvLiveObjMem hdrP hdrA hdrR dP dA dR ⋆ Rext) m2)
    (hCb : ∀ (raw : BitVec 64) (cap : Nat) (regs1 : List RegionEntry) (mCb : Mem 64)
      (Qcb : Post [i64]),
      raw ≠ 0#64 → 96 ≤ cap → raw.toNat + cap < 2 ^ 64 →
      (lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 1#32 1#32 hits 0#64 rej ⋆
        MultiHeapInv nvLiveRt regs1 (AllocMap.empty.insert raw cap) ⋆
        LiveAccelWp.lkWhnfCtxMem raw 0#64 0#64 0#64 0#64 0#64 0#64 0#64 fl 0#32 0#32 1#32 1#32
          0#64 0#64 ⋆
        region (raw + 96#64) (cap - 96) ⋆
        cell64 nvLiveTc nvLiveSt ⋆ cell64 nvLiveSt nvLiveRt ⋆
        cell64 (nvLiveSt + 8#64) nvLivePool ⋆ cell64 (nvLiveSt + 16#64) 0#64 ⋆
        cell64 (nvLiveTc + 48#64) rd ⋆ cell64 (nvLiveTc + 56#64) 100#64 ⋆
        cell64 (nvLiveTc + 64#64) fl ⋆
        lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
        cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆ nvLiveTcPad ⋆
        nvLiveObjMem hdrP hdrA hdrR dP dA dR ⋆ Rext) mCb →
      (∀ mOut,
        (lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 1#32 1#32 hits 0#64 rej ⋆
          MultiHeapInv nvLiveRt regs1 (AllocMap.empty.insert raw cap) ⋆
          LiveAccelWp.lkWhnfCtxMem raw 0#64 0#64 0#64 0#64 0#64 0#64 0#64 fl werr 0#32 1#32 1#32
            0#64 0#64 ⋆ region (raw + 96#64) (cap - 96) ⋆
          cell64 nvLiveTc nvLiveSt ⋆ cell64 nvLiveSt nvLiveRt ⋆
          cell64 (nvLiveSt + 8#64) nvLivePool ⋆ cell64 (nvLiveSt + 16#64) 0#64 ⋆
          cell64 (nvLiveTc + 48#64) rd ⋆ cell64 (nvLiveTc + 56#64) 100#64 ⋆
          cell64 (nvLiveTc + 64#64) fl ⋆
          lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
          cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆ nvLiveTcPad ⋆
          nvLiveObjMem hdrP hdrA hdrR dP dA dR ⋆ Rext) mOut →
        Qcb (nvLiveRes, ()) mOut) →
      Ψ nvLiveCb [i64, i64, i64, i64] [i64] (nvLiveRt, raw, nvLiveApp, 0#64, ()) mCb Qcb
        (fun _ _ _ _ => False))
    (hPost : ∀ (regsF : List RegionEntry) (mEnd : Mem 64),
      SameRegionsGeom regs regsF →
      (MultiHeapInv nvLiveRt regsF AllocMap.empty ⋆
        lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 (hits + 1#64) 0#64 rej ⋆
        lkKernelDiagMem (nvLiveTc + 72#64)
          (if werr = 0#32 then 0#32 else lkWhnfErrToTcErr werr) 0#32 0#64 0#64 0#64 ⋆
        cell64 nvLiveTc nvLiveSt ⋆ cell64 nvLiveSt nvLiveRt ⋆
        cell64 (nvLiveSt + 8#64) nvLivePool ⋆ cell64 (nvLiveSt + 16#64) 0#64 ⋆
        cell64 (nvLiveTc + 48#64) rd ⋆ cell64 (nvLiveTc + 56#64) 100#64 ⋆
        cell64 (nvLiveTc + 64#64) fl ⋆
        cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆ nvLiveTcPad ⋆
        nvLiveObjMem hdrP hdrA hdrR dP dA dR ⋆ Rext) mEnd →
      Q (if werr = 0#32 then nvLiveRes else 0#64, ()) mEnd) :
    Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv Ψ) Ψ lk_tc_accel_dispatch.body
      (nvLiveTc, nvLiveApp, ()) m2 Q (fun _ _ _ _ => False) := by
  have hEmptyReg : ∃ r0 ∈ regs, r0.live = AllocMap.empty :=
    nv_multiHeap_head_empty hNonEmpty (by fperm hm2)
  apply lk_tc_accel_dispatch_cert RoState.empty Ψ
  refine ⟨nvLiveHooks, _, by fperm hm2, ?_⟩
  rw [ite_eq_right (by decide : nvLiveHooks ≠ 0#64)]
  refine ⟨nvLiveCb, 0#64, 0#32, 1#32, hits, 0#64, rej, _, by fperm hm2, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  refine ⟨hdrA, _, by dsimp only [nvLiveObjMem] at hm2; framecalc using hm2, ?_⟩
  rw [ite_eq_right (by simp [hTagA])]
  refine ⟨dA, ⟨_, by dsimp only [nvLiveObjMem] at hm2; rw [hOffA]; framecalc using hm2⟩, ?_⟩
  rw [ite_eq_right (by simp [hGdA])]
  refine ⟨nvLiveSt, nvLiveRt, _, by framecalc using hm2, ?_⟩
  refine ⟨regs, AllocMap.empty, _, by fperm hm2, fun raw m3 hmal => ?_⟩
  dsimp only
  rcases hmal with ⟨_, hoom, _⟩ |
      ⟨regs1, cap, hgeom1, hrawNe, _, h96le, _, _, _, hfitCap, hliveNone, hm3⟩
  · obtain ⟨r0, hr0Mem, hr0Emp⟩ := hEmptyReg
    have hmo := hoom r0 hr0Mem
    rw [hr0Emp] at hmo
    exact False.elim (not_mayOom_small_empty (by decide) hmo)
  · rw [ite_eq_right hrawNe]
    have h96 : 96 ≤ cap := by
      have h96eq : (96#64 : BitVec 64).toNat = 96 := rfl; omega
    have hregSplit : region raw cap = (region raw 96 ⋆ region (raw + 96#64) (cap - 96)) :=
      (region_merge_eq (a := raw) (n1 := 96) (n2 := cap - 96) (n := cap)
        (by omega) (by omega)).symm
    rw [hregSplit] at hm3
    refine ⟨0#64, fl,
      MultiHeapInv nvLiveRt regs1 (AllocMap.empty.insert raw cap) ⋆
      region (raw + 96#64) (cap - 96) ⋆
      cell64 nvLiveSt nvLiveRt ⋆ cell64 (nvLiveSt + 8#64) nvLivePool ⋆
      cell64 (nvLiveTc + 48#64) rd ⋆ cell64 (nvLiveTc + 56#64) 100#64 ⋆
      lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
      cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆ nvLiveTcPad ⋆
      lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 hits 0#64 rej ⋆
      nvLiveObjMem hdrP hdrA hdrR dP dA dR ⋆ Rext, ?_⟩
    simp only [↓reduceIte]
    refine ⟨by fperm hm3, fun m4 hm4 => ?_⟩
    dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen]
    rw [ite_eq_right (by decide)]
    dsimp only [lkCpp0TryReduceAccelSpecGen]
    rw [ite_eq_right (by decide : nvLiveHooks ≠ 0#64)]
    refine ⟨nvLiveCb, 0#64, 0#32, 1#32, hits, 0#64, rej, _, by fperm hm4, ?_⟩
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    refine ⟨hdrA, _, by dsimp only [nvLiveObjMem] at hm4; framecalc using hm4, ?_⟩
    rw [ite_eq_right (by simp [hTagA])]
    refine ⟨dA, ⟨_, by dsimp only [nvLiveObjMem] at hm4; rw [hOffA]; framecalc using hm4⟩, ?_⟩
    rw [ite_eq_right (by simp [hGdA])]
    refine ⟨nvLiveProof, _, by dsimp only [nvLiveObjMem] at hm4; framecalc using hm4, ?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨hdrP, dP, ⟨_, by dsimp only [nvLiveObjMem] at hm4; rw [hOffP]; framecalc using hm4⟩, ?_⟩
    rw [ite_eq_right (by simp [hGdP])]
    intro m5 hm5
    refine hCb raw cap regs1 m5 _ hrawNe h96 hfitCap (by fperm hm5) fun mOut hmOut => ?_
    refine ⟨nvLiveCb, 0#64, 1#32, 1#32, hits, 0#64, rej, _, by fperm hmOut, ?_⟩
    rw [ite_eq_right (by decide : nvLiveRes ≠ 0#64),
      ite_eq_right (by decide : isTaggedScalar nvLiveRes ≠ true)]
    refine ⟨hdrR, dR, ⟨_, by dsimp only [nvLiveObjMem] at hmOut; rw [hOffR]; framecalc using hmOut⟩,
      ?_⟩
    rw [ite_eq_right (by simp [hGdR])]
    intro m6 hm6
    refine ⟨fl, fl, werr, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#32, 1#32, 1#32,
      _, by fperm hm6, fun m7 hm7 => ?_⟩
    refine ⟨regs1, AllocMap.empty.insert raw cap,
      cell64 (nvLiveTc + 64#64) fl ⋆
      lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 (hits + 1#64) 0#64 rej ⋆
      cell64 nvLiveTc nvLiveSt ⋆ cell64 nvLiveSt nvLiveRt ⋆
      cell64 (nvLiveSt + 8#64) nvLivePool ⋆ cell64 (nvLiveSt + 16#64) 0#64 ⋆
      cell64 (nvLiveTc + 48#64) rd ⋆ cell64 (nvLiveTc + 56#64) 100#64 ⋆
      lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
      cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆ nvLiveTcPad ⋆
      nvLiveObjMem hdrP hdrA hdrR dP dA dR ⋆ Rext, ?_⟩
    rw [ite_eq_right hrawNe]
    refine ⟨cap, AllocMap.insert_self AllocMap.empty raw cap, by rw [hregSplit]; fperm hm7,
      fun regsF m8 hgeomF hm8 => ?_⟩
    rw [allocMap_erase_insert_none hliveNone] at hm8
    have hgeomAll : SameRegionsGeom regs regsF := sameRegionsGeom_trans hgeom1 hgeomF
    by_cases hw0 : werr = 0#32
    · subst hw0
      rw [ite_eq_right (by intro h; exact h rfl)]
      have hres := hPost regsF m8 hgeomAll
      simp only [↓reduceIte] at hres
      exact hres (by fperm hm8)
    · rw [ite_eq_left hw0, ite_eq_left (by decide : nvLiveRes ≠ 0#64)]
      right
      dsimp only [lkDecNonFreeSpec]
      rw [ite_eq_right (by decide : ¬ (nvLiveRes = 0#64 ∨ isTaggedScalar nvLiveRes = true))]
      have hnl : lkRcIsLastRef hdrR.rc = false := by rw [hRcR]; rfl
      refine ⟨hdrR, _, hnl, by dsimp only [nvLiveObjMem] at hm8; framecalc using hm8,
        fun m9 hm9 => ?_⟩
      rw [nv_lkDecRc1_persistent hRcR] at hm9
      refine ⟨0#32, 0#32, 0#64, 0#64, 0#64, _, by fperm hm9, ?_⟩
      rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]
      intro m10 hm10
      simp only [show ¬ ((0#64 : BitVec 64) ≠ 0#64) by decide, ↓reduceIte]
      have hres := hPost regsF m10 hgeomAll
      simp only [ite_eq_right hw0] at hres
      exact hres (by dsimp only [nvLiveObjMem]; fperm hm10)

/-! ## 3. Witness 1 & Witness 2: Concrete `progCopyXor` Live Hit & Fail-Closed Error -/

public section

/-- **Concrete Non-Vacuity Witness 1 (`nv_lk_tc_accel_dispatch_live_hit`, `hooks ≠ 0#64`):**
On a concrete finite `0x20000`-byte `Mem 64` pair `(m0, m1)`:
1. `m0` holds `mheapSlot nvLiveRt`, `region nvLiveReg 33500`, `tc->hooks = nvLiveHooks ≠ 0#64`,
   `hooks->hits = 0#64`, and persistent `progCopyXor` Mode-V trigger `nvCopyXorTrigE` + result
   `nvCopyXorResE`;
2. Executing `c0_mheap_init` -> `c0_mheap_add_region` -> **LIVE `lk_tc_accel_dispatch.body`**
   inside the certified `336`-function `lkTcStateLiveCertEnv nvLivePsiHit` allocates `LkWhnfCtx`,
   fires indirect callback `nvLiveCb`, increments `hooks->hits` (`0#64 -> 1#64`), restores
   `in_accel_hook = 0#32`, frees `wctx` (`AllocMap.empty`), keeps `tc->diag.err = 0#32`, returns
   `nvLiveRes`, and validates `LkWhnfRel` / `LkDefEqRel` on `envPinnedConcrete {}` + exact
   `runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 64 = .ok (4, sampleOutBuf)`;
3. `m1` concretely inhabits the updated `hits = 1#64`, `in_accel_hook = 0#32` memory layout! -/
theorem nv_lk_tc_accel_dispatch_live_hit :
    ∃ (m0 m1 : Mem 64) (R0 R1 : Mem 64 → Prop),
      (cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆
       lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ R0) m0 ∧
      (cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆
       lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 1#64 0#64 0#64 ⋆ R1) m1 ∧
      Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv nvLivePsiHit) nvLivePsiHit
        c0_mheap_init.body (nvLiveRt, ()) m0
        (fun () mInit =>
          Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv nvLivePsiHit) nvLivePsiHit
            c0_mheap_add_region.body (nvLiveRt, nvLiveReg, 33500#64, ()) mInit
            (fun (ok1, ()) m2 =>
              ok1 = 1#64 ∧
              Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv nvLivePsiHit) nvLivePsiHit
                lk_tc_accel_dispatch.body (nvLiveTc, nvLiveApp, ()) m2
                (fun (r, ()) mEnd =>
                  r = nvLiveRes ∧
                  (∃ regsF Rfin,
                    SameRegionsGeom nvLiveInitRegs regsF ∧
                    (MultiHeapInv nvLiveRt regsF AllocMap.empty ⋆
                     lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 1#64 0#64 0#64 ⋆
                     lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆ Rfin) mEnd) ∧
                  LkWhnfRel (envPinnedConcrete {}) nvCopyXorTrigE nvCopyXorResE ∧
                  LkDefEqRel (envPinnedConcrete {}) nvCopyXorTrigE nvCopyXorResE ∧
                  runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 64 = .ok (4, sampleOutBuf))
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) := by
  obtain ⟨m0, Rslack0, hm0⟩ := nv_live_base_mem_exists 5#64 0#64 nvHdrConst nvHdrApp0 nvHdrApp0
    nvCopyXorProofE.data nvCopyXorTrigE.data nvCopyXorResE.data
  obtain ⟨m1, Rslack1, hm1⟩ := nv_live_base_mem_exists 5#64 1#64 nvHdrConst nvHdrApp0 nvHdrApp0
    nvCopyXorProofE.data nvCopyXorTrigE.data nvCopyXorResE.data
  refine ⟨m0, m1, _, _, by framecalc using hm0, by framecalc using hm1, ?_⟩
  refine nv_run_mheap_setup nvLivePsiHit (by framecalc using hm0) fun m2 hm2 => ?_
  refine nv_live_dispatch_setup nvLivePsiHit 0#32 nvHdrConst nvHdrApp0 nvHdrApp0
    rfl (by decide) (by decide) (by decide)
    nvCopyXorProof_data_ground nvCopyXorTrig_data_ground nvCopyXorRes_data_ground rfl
    (by decide : 0 < nvLiveInitRegs.length) (by fperm hm2) ?_ ?_
  · intro raw cap regs1 mCb Qcb _ _ _ hmCb hCont
    exact ⟨⟨rfl, rfl, rfl⟩, rfl, hCont mCb hmCb⟩
  · intro regsF mEnd hgeom hmEnd
    exact ⟨rfl, ⟨regsF, _, hgeom, by framecalc using hmEnd⟩,
      nvCopyXor_whnfRel, lkDefEqRel_of_whnf nvCopyXor_whnfRel, nv_progCopyXor_runSafe⟩

/-- **Concrete Non-Vacuity Witness 2 (`nv_lk_tc_accel_dispatch_error_failclosed`, `hooks ≠ 0#64`):**
On the same concrete `0x20000`-byte `progCopyXor` finite `Mem 64` with `tc->hooks = nvLiveHooks`,
when callback `nvLivePsiErr` writes `wctx->last_err = 1#32` (`LK_WHNF_ERR_OOM`) and still returns
non-zero `nvLiveRes`, compiled LIVE `lk_tc_accel_dispatch.body` fails closed: it frees `wctx`,
calls `lk_dec(nvLiveRt, nvLiveRes)` with zero leaks, records `tc->diag.err = 15#32` (`LK_ERR_OOM`),
restores `in_accel_hook = 0#32`, and returns **`0#64`**! -/
theorem nv_lk_tc_accel_dispatch_error_failclosed :
    ∃ (m0 : Mem 64) (R0 : Mem 64 → Prop),
      (cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆
       lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ R0) m0 ∧
      Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv nvLivePsiErr) nvLivePsiErr
        c0_mheap_init.body (nvLiveRt, ()) m0
        (fun () mInit =>
          Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv nvLivePsiErr) nvLivePsiErr
            c0_mheap_add_region.body (nvLiveRt, nvLiveReg, 33500#64, ()) mInit
            (fun (ok1, ()) m2 =>
              ok1 = 1#64 ∧
              Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv nvLivePsiErr) nvLivePsiErr
                lk_tc_accel_dispatch.body (nvLiveTc, nvLiveApp, ()) m2
                (fun (r, ()) mEnd =>
                  r = 0#64 ∧
                  ∃ regsF Rfin,
                    SameRegionsGeom nvLiveInitRegs regsF ∧
                    (MultiHeapInv nvLiveRt regsF AllocMap.empty ⋆
                     lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 1#64 0#64 0#64 ⋆
                     lkKernelDiagMem (nvLiveTc + 72#64) 15#32 0#32 0#64 0#64 0#64 ⋆ Rfin) mEnd)
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) := by
  obtain ⟨m0, Rslack0, hm0⟩ := nv_live_base_mem_exists 5#64 0#64 nvHdrConst nvHdrApp0 nvHdrApp0
    nvCopyXorProofE.data nvCopyXorTrigE.data nvCopyXorResE.data
  refine ⟨m0, _, by framecalc using hm0, ?_⟩
  refine nv_run_mheap_setup nvLivePsiErr (by framecalc using hm0) fun m2 hm2 => ?_
  refine nv_live_dispatch_setup nvLivePsiErr 1#32 nvHdrConst nvHdrApp0 nvHdrApp0
    rfl (by decide) (by decide) (by decide)
    nvCopyXorProof_data_ground nvCopyXorTrig_data_ground nvCopyXorRes_data_ground rfl
    (by decide : 0 < nvLiveInitRegs.length) (by fperm hm2) ?_ ?_
  · intro raw cap regs1 mCb Qcb _ _ _ hmCb hCont
    refine ⟨⟨rfl, rfl, rfl⟩, rfl, 0#32, _,
      by unfold LiveAccelWp.lkWhnfCtxMem at hmCb; framecalc using hmCb,
      fun mOut hmOut => hCont mOut (by unfold LiveAccelWp.lkWhnfCtxMem; fperm hmOut)⟩
  · intro regsF mEnd hgeom hmEnd
    dsimp only [lkWhnfErrToTcErr] at hmEnd
    rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32), ite_eq_left rfl] at hmEnd
    exact ⟨rfl, regsF, _, hgeom, by framecalc using hmEnd⟩

/-! ## 4. Witness 3: Live `EngineWpCore2.lk_tc_whnf_sound_isDefEq` With `hooks ≠ 0#64` -/

/-- Fuel-indexed `LkTypeChecker` heap invariant with **LIVE `tc->hooks = nvLiveHooks ≠ 0#64`**,
active `AccelHooks`, `C0MultiHeap` (`0 < regs.length`, `AllocMap.empty`), and persistent
`nvLiveBetaE` / `nvLiveIdLamE` nodes. -/
@[expose] def nvLiveTcInv (k : Nat) (m : Mem 64) : Prop :=
  ∃ (regs : List RegionEntry) (fl rd hits rej : BitVec 64) (Rext : Mem 64 → Prop),
    fl.toNat ≤ k ∧
    0 < regs.length ∧
    (MultiHeapInv nvLiveRt regs AllocMap.empty ⋆
     cell64 nvLiveTc nvLiveSt ⋆ cell64 nvLiveSt nvLiveRt ⋆
     cell64 (nvLiveSt + 8#64) nvLivePool ⋆ cell64 (nvLiveSt + 16#64) 0#64 ⋆
     cell64 (nvLiveTc + 48#64) rd ⋆ cell64 (nvLiveTc + 56#64) 100#64 ⋆
     cell64 (nvLiveTc + 64#64) fl ⋆
     lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
     cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆ nvLiveTcPad ⋆
     lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 hits 0#64 rej ⋆
     nvLiveObjMem nvHdrLam0 nvHdrApp0 nvHdrLam0
       nvLiveIdLamE.data nvLiveBetaE.data nvLiveIdLamE.data ⋆ Rext) m

@[expose] def nvLiveDenE (p : BitVec 64) (e : LkExpr) : Prop :=
  (p = nvLiveApp ∧ e = nvLiveBetaE) ∨ (p = nvLiveRes ∧ e = nvLiveIdLamE)

@[expose] def nvLiveDenV (p : BitVec 64) (v : VExpr) : Prop :=
  (p = nvLiveApp ∧ v = nvLiveBetaV) ∨
  (p = nvLiveRes ∧ (v = nvLiveIdLamV ∨ v = nvLiveBetaV))

@[expose] def nvLiveDenU (_ : BitVec 64) (_ : VLevel) : Prop := False

/-- Callee environment for `EngineWpCore2.lk_tc_whnf_sound_isDefEq` where `"lk_tc_accel_dispatch"`
is literally backed by compiled `Func.wpRoInd ... lk_tc_accel_dispatch.body` (NOT a stub!). -/
@[expose] def nvLiveWhnfΓ : Env := fun f as bs xs m Q _ =>
  match f, as, bs with
  | "lk_inc", [.bits 64], [] => Q () m
  | "lk_dec", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_tc_set_err", [.bits 64, .bits 32, .bits 64, .bits 64, .bits 64], [] => Q () m
  | "lk_tc_sync_env", [.bits 64], [] => Q () m
  | "lk_expr_has_loose_bvars", [.bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_expr_map_insert", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (0#32, ()) m
  | "lk_expr_pset_insert", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (0#32, ()) m
  | "lk_lctx_is_let_fvar", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_env_is_quot_init", [.bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_obj_tag", [.bits 64], [.bits 32] =>
      let e := xs.1
      Q (if e = nvLiveApp then 5#32 else if e = nvLiveRes then 6#32 else 0#32, ()) m
  | "lk_ctor_get", [.bits 64, .bits 32], [.bits 64] => Q (0#64, ()) m
  | "lk_level_normalizes_to_zero", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lean__tc_infer_type_core", [.bits 64, .bits 64, .bits 64, .bool],
      [.bool, .bits 64, .bits 32] => Q (false, 0#64, 13#32, ()) m
  | "lk_tc_infer", [.bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lean__tc_ensure_sort_core", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => Q (false, 0#64, 13#32, ()) m
  | "lean__tc_ensure_sort", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => Q (false, 0#64, 13#32, ()) m
  | "lk_tc_is_prop", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lean__tc_is_unit_like", [.bits 64, .bits 64, .bits 64], [.bool, .bool, .bits 32] =>
      Q (true, false, 0#32, ()) m
  | "lean__tc_is_def_eq", [.bits 64, .bits 64, .bits 64, .bits 64], [.bool, .bool, .bits 32] =>
      Q (true, false, 0#32, ()) m
  | "lean__tc_is_def_eq_core", [.bits 64, .bits 64, .bits 64, .bits 64], [.bool, .bool, .bits 32] =>
      Q (true, false, 0#32, ()) m
  | "lean__tc_whnf", [.bits 64, .bits 64, .bits 64], [.bool, .bits 64, .bits 32] =>
      Q (false, 0#64, 13#32, ()) m
  | "lk_tc_whnf", [.bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lean__tc_whnf_core", [.bits 64, .bits 64, .bits 64, .bool, .bool],
      [.bool, .bits 64, .bits 32] => Q (false, 0#64, 13#32, ()) m
  | "lk_expr_map_find", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_tc_accel_dispatch", [.bits 64, .bits 64], [.bits 64] =>
      Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv nvLivePsiHit) nvLivePsiHit
        lk_tc_accel_dispatch.body xs m Q (fun _ _ _ _ => False)
  | "lean__tc_reduce_nat", [.bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => Q (true, false, 0#64, 0#32, ()) m
  | "lk_tc_unfold_definition", [.bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lean__tc_quot_reduce_rec", [.bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => Q (true, false, 0#64, 0#32, ()) m
  | "lean__tc_inductive_reduce_rec", [.bits 64, .bits 64, .bits 64, .bool, .bool],
      [.bool, .bool, .bits 64, .bits 32] => Q (true, false, 0#64, 0#32, ()) m
  | _, _, _ => False

end

private theorem nvLiveIdLam_data_ground : lkDataIsGround nvLiveIdLamE.data = true := by
  have hbv : nvLiveIdLamE.BVarRangeBounded := by
    unfold nvLiveIdLamE
    simp only [LkExpr.BVarRangeBounded, LkLevel.DepthBounded, lkExprMaxBvr]
    exact ⟨Nat.zero_le _, by decide⟩
  exact (lkExpr_data_isGround_iff _ hbv).mpr (by decide)

private theorem nvLiveBeta_data_ground : lkDataIsGround nvLiveBetaE.data = true := by
  have hbv : nvLiveBetaE.BVarRangeBounded := by
    unfold nvLiveBetaE nvLiveOuterLamE nvLivePropArrE nvLiveIdLamE
    simp only [LkExpr.BVarRangeBounded, LkLevel.DepthBounded, lkExprMaxBvr]
    exact ⟨⟨⟨Nat.zero_le _, Nat.zero_le _⟩, by decide⟩, ⟨Nat.zero_le _, by decide⟩⟩
  exact (lkExpr_data_isGround_iff _ hbv).mpr (by decide)

private theorem nvLivePropArr_hasType :
    envEq.HasType 0 [] nvLivePropArrV (.sort (.succ .zero)) := by
  have hS0 : envEq.HasType 0 [] (.sort .zero) (.sort (.succ .zero)) := .sort trivial
  have hS0' : envEq.HasType 0 [.sort .zero] (.sort .zero) (.sort (.succ .zero)) := .sort trivial
  exact VEnv.HasType.sort_equiv (.forallE hS0 hS0') ⟨trivial, trivial⟩ trivial (fun _ => rfl)

private theorem nvLiveIdLam_hasType : envEq.HasType 0 [] nvLiveIdLamV nvLivePropArrV := by
  have hS0 : envEq.HasType 0 [] (.sort .zero) (.sort (.succ .zero)) := .sort trivial
  have hBv0 : envEq.HasType 0 [.sort .zero] (.bvar 0) (.sort .zero) :=
    .bvar (by simpa [VExpr.liftN] using (VLookup.zero : VLookup [.sort .zero] 0 _))
  exact .lam hS0 hBv0

private theorem nvLiveBeta_isDefEq :
    envEq.IsDefEq 0 [] nvLiveBetaV nvLiveIdLamV nvLivePropArrV := by
  have hBv0 : envEq.HasType 0 [nvLivePropArrV] (.bvar 0) nvLivePropArrV :=
    .bvar (by simpa [VExpr.liftN, nvLivePropArrV] using
      (VLookup.zero : VLookup [nvLivePropArrV] 0 _))
  exact VEnv.IsDefEq.beta nvLivePropArr_hasType hBv0 nvLiveIdLam_hasType

private theorem nvLiveBeta_hasType : envEq.HasType 0 [] nvLiveBetaV nvLivePropArrV :=
  nvLiveBeta_isDefEq.refl_l

private theorem nvLiveBeta_tr : TrExprS envEq {} [] .empty nvLiveBetaE nvLiveBetaV :=
  .app (.lam (.forallE (.sort rfl) (.sort rfl)) (.bvar rfl)) (.lam (.sort rfl) (.bvar rfl))

private theorem nvLiveIdLam_tr : TrExprS envEq {} [] .empty nvLiveIdLamE nvLiveIdLamV :=
  .lam (.sort rfl) (.bvar rfl)

private theorem nv_bv_sub1_toNat {fl : BitVec 64} (hne : fl ≠ 0#64) :
    (fl - 1#64).toNat = fl.toNat - 1 := by
  have hpos : 0 < fl.toNat := by
    have : fl.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz); omega
  rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
  simp only [BitVec.toNat_ofNat, Nat.one_mod]

private abbrev nvLiveBaseFrame (regs : List RegionEntry) (hits rej : BitVec 64)
    (Rext : Mem 64 → Prop) : Mem 64 → Prop :=
  MultiHeapInv nvLiveRt regs AllocMap.empty ⋆
  cell64 nvLiveTc nvLiveSt ⋆ cell64 nvLiveSt nvLiveRt ⋆
  cell64 (nvLiveSt + 8#64) nvLivePool ⋆ cell64 (nvLiveSt + 16#64) 0#64 ⋆
  lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
  cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆ nvLiveTcPad ⋆
  lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 hits 0#64 rej ⋆
  nvLiveObjMem nvHdrLam0 nvHdrApp0 nvHdrLam0
    nvLiveIdLamE.data nvLiveBetaE.data nvLiveIdLamE.data ⋆ Rext

/-- Zero-hypothesis proof that `(envEq, nvLiveTcInv, nvLiveDenE, nvLiveDenV, nvLiveDenU,
nvLiveWhnfΓ)` satisfies `EngineWpCore2.TcCicCalleeSound` with **LIVE `hooks = nvLiveHooks ≠ 0#64`**
and `accel_sound` backed directly by compiled LIVE `lk_tc_accel_dispatch.body`! -/
public theorem nv_live_tc_callee_sound :
    TcCicCalleeSound envEq {} [] .empty nvLiveTc nvLiveTcInv
      nvLiveDenE nvLiveDenV nvLiveDenU nvLiveWhnfΓ where
  inv_mono := fun hle ⟨regs, fl, rd, hits, rej, Rext, hf, hne, hm⟩ =>
    ⟨regs, fl, rd, hits, rej, Rext, Nat.le_trans hf hle, hne, hm⟩
  inv_ptrs := fun _ m ⟨regs, fl, rd, hits, rej, Rext, _, _, hm⟩ =>
    ⟨nvLiveSt,
      MultiHeapInv nvLiveRt regs AllocMap.empty ⋆
      cell64 nvLiveSt nvLiveRt ⋆ cell64 (nvLiveSt + 8#64) nvLivePool ⋆
      cell64 (nvLiveSt + 16#64) 0#64 ⋆ cell64 (nvLiveTc + 48#64) rd ⋆
      cell64 (nvLiveTc + 56#64) 100#64 ⋆ cell64 (nvLiveTc + 64#64) fl ⋆
      lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
      cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆ nvLiveTcPad ⋆
      lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 hits 0#64 rej ⋆
      nvLiveObjMem nvHdrLam0 nvHdrApp0 nvHdrLam0
        nvLiveIdLamE.data nvLiveBetaE.data nvLiveIdLamE.data ⋆ Rext, by fperm hm,
     nvLiveRt,
      MultiHeapInv nvLiveRt regs AllocMap.empty ⋆
      cell64 nvLiveTc nvLiveSt ⋆ cell64 (nvLiveSt + 8#64) nvLivePool ⋆
      cell64 (nvLiveSt + 16#64) 0#64 ⋆ cell64 (nvLiveTc + 48#64) rd ⋆
      cell64 (nvLiveTc + 56#64) 100#64 ⋆ cell64 (nvLiveTc + 64#64) fl ⋆
      lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
      cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆ nvLiveTcPad ⋆
      lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 hits 0#64 rej ⋆
      nvLiveObjMem nvHdrLam0 nvHdrApp0 nvHdrLam0
        nvLiveIdLamE.data nvLiveBetaE.data nvLiveIdLamE.data ⋆ Rext, by fperm hm,
     nvLivePool,
      MultiHeapInv nvLiveRt regs AllocMap.empty ⋆
      cell64 nvLiveTc nvLiveSt ⋆ cell64 nvLiveSt nvLiveRt ⋆
      cell64 (nvLiveSt + 16#64) 0#64 ⋆ cell64 (nvLiveTc + 48#64) rd ⋆
      cell64 (nvLiveTc + 56#64) 100#64 ⋆ cell64 (nvLiveTc + 64#64) fl ⋆
      lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
      cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆ nvLiveTcPad ⋆
      lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 hits 0#64 rej ⋆
      nvLiveObjMem nvHdrLam0 nvHdrApp0 nvHdrLam0
        nvLiveIdLamE.data nvLiveBetaE.data nvLiveIdLamE.data ⋆ Rext, by fperm hm,
     0#64,
      MultiHeapInv nvLiveRt regs AllocMap.empty ⋆
      cell64 nvLiveTc nvLiveSt ⋆ cell64 nvLiveSt nvLiveRt ⋆
      cell64 (nvLiveSt + 8#64) nvLivePool ⋆ cell64 (nvLiveTc + 48#64) rd ⋆
      cell64 (nvLiveTc + 56#64) 100#64 ⋆ cell64 (nvLiveTc + 64#64) fl ⋆
      lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
      cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆ nvLiveTcPad ⋆
      lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 hits 0#64 rej ⋆
      nvLiveObjMem nvHdrLam0 nvHdrApp0 nvHdrLam0
        nvLiveIdLamE.data nvLiveBetaE.data nvLiveIdLamE.data ⋆ Rext, by fperm hm,
     trivial⟩
  inv_err := fun _ m ⟨regs, fl, rd, hits, rej, Rext, _, _, hm⟩ =>
    ⟨0#32,
      MultiHeapInv nvLiveRt regs AllocMap.empty ⋆
      cell64 nvLiveTc nvLiveSt ⋆ cell64 nvLiveSt nvLiveRt ⋆
      cell64 (nvLiveSt + 8#64) nvLivePool ⋆ cell64 (nvLiveSt + 16#64) 0#64 ⋆
      cell64 (nvLiveTc + 48#64) rd ⋆ cell64 (nvLiveTc + 56#64) 100#64 ⋆
      cell64 (nvLiveTc + 64#64) fl ⋆
      cell (t := i32) (nvLiveTc + 72#64 + 4#64) 0#32 ⋆
      cell64 (nvLiveTc + 72#64 + 8#64) 0#64 ⋆ cell64 (nvLiveTc + 72#64 + 16#64) 0#64 ⋆
      cell64 (nvLiveTc + 72#64 + 24#64) 0#64 ⋆
      cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆ nvLiveTcPad ⋆
      lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 hits 0#64 rej ⋆
      nvLiveObjMem nvHdrLam0 nvHdrApp0 nvHdrLam0
        nvLiveIdLamE.data nvLiveBetaE.data nvLiveIdLamE.data ⋆ Rext,
      by unfold lkKernelDiagMem at hm; fperm hm⟩
  inv_hooks := fun _ m ⟨regs, fl, rd, hits, rej, Rext, _, _, hm⟩ =>
    ⟨nvLiveHooks,
      MultiHeapInv nvLiveRt regs AllocMap.empty ⋆
      cell64 nvLiveTc nvLiveSt ⋆ cell64 nvLiveSt nvLiveRt ⋆
      cell64 (nvLiveSt + 8#64) nvLivePool ⋆ cell64 (nvLiveSt + 16#64) 0#64 ⋆
      cell64 (nvLiveTc + 48#64) rd ⋆ cell64 (nvLiveTc + 56#64) 100#64 ⋆
      cell64 (nvLiveTc + 64#64) fl ⋆
      lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
      nvLiveTcPad ⋆
      lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 hits 0#64 rej ⋆
      nvLiveObjMem nvHdrLam0 nvHdrApp0 nvHdrLam0
        nvLiveIdLamE.data nvLiveBetaE.data nvLiveIdLamE.data ⋆ Rext, by fperm hm⟩
  inv_fuel := fun _ m ⟨regs, fl, rd, hits, rej, Rext, hfle, hne, hm⟩ =>
    ⟨fl, cell64 (nvLiveTc + 48#64) rd ⋆ cell64 (nvLiveTc + 56#64) 100#64 ⋆
      nvLiveBaseFrame regs hits rej Rext,
      by dsimp only [nvLiveBaseFrame]; fperm hm, hfle,
      fun hneFl m' hm' =>
        ⟨regs, fl - 1#64, rd, hits, rej, Rext,
         by rw [nv_bv_sub1_toNat hneFl]; exact Nat.le_refl _, hne,
         by dsimp only [nvLiveBaseFrame] at hm'; fperm hm'⟩⟩
  inv_rec := fun _ m ⟨regs, fl, rd, hits, rej, Rext, hfle, hne, hm⟩ =>
    ⟨rd, 100#64, fl, nvLiveBaseFrame regs hits rej Rext,
      by dsimp only [nvLiveBaseFrame]; fperm hm,
      fun _ hneFl m' hm' =>
        ⟨regs, fl - 1#64, rd + 1#64, hits, rej, Rext,
         by rw [nv_bv_sub1_toNat hneFl]; omega, hne,
         by dsimp only [nvLiveBaseFrame] at hm'; fperm hm'⟩⟩
  inv_rec_exit := fun _ m ⟨regs, fl, rd, hits, rej, Rext, hfle, hne, hm⟩ =>
    ⟨rd, cell64 (nvLiveTc + 56#64) 100#64 ⋆ cell64 (nvLiveTc + 64#64) fl ⋆
      nvLiveBaseFrame regs hits rej Rext,
      by dsimp only [nvLiveBaseFrame]; fperm hm,
      fun m' hm' =>
        ⟨regs, fl, rd - 1#64, hits, rej, Rext, hfle, hne,
         by dsimp only [nvLiveBaseFrame] at hm'; fperm hm'⟩⟩
  inc_ok := fun _ _ _ _ hm hQ => hQ _ hm
  dec_ok := fun _ _ _ _ _ hm hQ => hQ _ _ hm
  setErr_ok := fun _ _ _ _ _ _ _ hm hQ => hQ _ hm
  syncEnv_ok := fun _ _ _ hm hQ => hQ _ hm
  hasLooseBvars_ok := fun _ _ _ _ hm hQ => hQ _ _ hm
  mapInsert_ok := fun _ _ _ _ _ _ _ _ hm hQ => hQ _ _ hm
  psetInsert_ok := fun _ _ _ _ _ _ _ _ hm hQ => hQ _ _ hm
  isLetFvar_ok := fun _ _ _ _ _ hm hQ => hQ _ _ hm
  isQuotInit_ok := fun _ _ _ _ hm hQ => hQ _ _ hm (fun h => absurd rfl h)
  tag_ok := fun _ _ _ _ hm hQ => hQ _ _ hm
    (fun h3 _ _ => by
      dsimp only at h3
      split at h3; · exact absurd h3 (by decide)
      split at h3 <;> exact absurd h3 (by decide))
    (fun h10 _ _ => by
      dsimp only at h10
      split at h10; · exact absurd h10 (by decide)
      split at h10 <;> exact absurd h10 (by decide))
  ctorGet_sort := fun _ _ _ _ _ _ hd => by
    rcases hd with ⟨_, h⟩ | ⟨_, h | h⟩ <;> cases h
  ctorGet_mdata := fun _ _ _ _ _ _ _ hd => by
    rcases hd with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  normZero_ok := fun _ _ _ _ _ _ _ hd => hd.elim
  inferCore_sound := fun _ _ _ _ _ _ _ _ hm hP _ hQ => hQ _ _ _ _ hm hP (fun h => by cases h)
  infer_sound := fun _ _ _ _ _ hm _ hQ => hQ _ _ hm (fun h => absurd rfl h)
  ensureSortCore_sound := fun _ _ _ _ _ _ _ hm _ hQ => hQ _ _ _ _ hm (fun h => by cases h)
  ensureSort_sound := fun _ _ _ _ _ _ _ hm _ hQ => hQ _ _ _ _ hm (fun h => by cases h)
  isProp_sound := fun _ _ _ _ _ hm _ hQ => hQ _ _ hm (fun h => by cases h)
  isUnitLike_sound := fun _ _ _ _ _ _ hm _ hQ => hQ _ _ _ _ hm (fun _ h => by cases h)
  defEq_sound := fun _ _ _ _ _ _ _ _ _ hm _ _ _ hQ => hQ _ _ _ _ hm (fun _ h => by cases h)
  defEqCore_sound := fun _ _ _ _ _ _ _ _ _ hm _ _ _ hQ => hQ _ _ _ _ hm (fun _ h => by cases h)
  whnf_sound := fun _ _ _ _ _ _ _ hm _ _ hQ => hQ _ _ _ _ hm (fun h => by cases h)
  lkWhnf_sound := fun _ _ _ _ _ _ hm _ _ hQ => hQ _ _ hm (fun h => absurd rfl h)
  whnfCore_sound := fun _ _ _ _ _ _ _ _ _ hm _ _ hQ => hQ _ _ _ _ hm (fun h => by cases h)
  mapFind_whnf_sound := fun _ _ _ _ _ _ _ _ _ hm _ _ hQ => hQ _ _ hm (fun _ h0 => absurd rfl h0)
  accel_sound := by
    intro k e e' A m Q ⟨regs, fl, rd, hits, rej, Rext, hfle, hne, hm⟩ hd hT hQ
    dsimp only [nvLiveWhnfΓ]
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
    · refine nv_live_dispatch_setup nvLivePsiHit 0#32 nvHdrLam0 nvHdrApp0 nvHdrLam0
        rfl (by decide) (by decide) (by decide)
        nvLiveIdLam_data_ground nvLiveBeta_data_ground nvLiveIdLam_data_ground rfl
        hne hm ?_ ?_
      · intro raw cap regs1 mCb Qcb _ _ _ hmCb hCont
        exact ⟨⟨rfl, rfl, rfl⟩, rfl, hCont mCb hmCb⟩
      · intro regsF mEnd hgeom hmEnd
        have hneF : 0 < regsF.length := by rw [hgeom.1]; exact hne
        exact hQ nvLiveRes mEnd
          ⟨regsF, fl, rd, hits + 1#64, rej, Rext, hfle, hneF, by fperm hmEnd⟩
          (fun _ => ⟨nvLiveBetaV, Or.inr ⟨rfl, Or.inr rfl⟩, hT⟩)
    · apply lk_tc_accel_dispatch_cert RoState.empty nvLivePsiHit
      refine ⟨nvLiveHooks, _, by framecalc using hm, ?_⟩
      rw [ite_eq_right (by decide : nvLiveHooks ≠ 0#64)]
      refine ⟨nvLiveCb, 0#64, 0#32, 1#32, hits, 0#64, rej, _, by framecalc using hm, ?_⟩
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      refine ⟨nvHdrLam0, _, by dsimp only [nvLiveObjMem] at hm; framecalc using hm, ?_⟩
      rw [ite_eq_left (by decide : nvHdrLam0.tag ≠ 5#8)]
      intro m' hm'
      exact hQ 0#64 m'
        ⟨regs, fl, rd, hits, rej + 1#64, Rext, hfle, hne, by fperm hm'⟩
        (fun h0 => absurd rfl h0)
  reduceNat_sound := fun _ _ _ _ _ _ _ hm _ _ hQ => hQ _ _ _ _ _ hm (fun _ h => by cases h)
  unfoldDef_sound := fun _ _ _ _ _ _ hm _ _ hQ => hQ _ _ hm (fun h => absurd rfl h)
  quotRec_sound := fun _ _ _ _ _ _ _ hm _ hq => by cases hq
  inductRec_sound := fun _ _ _ _ _ _ _ _ _ hm _ hQ => hQ _ _ _ _ _ hm (fun _ h => by cases h)

public section

/-- **Concrete Non-Vacuity Witness 3 (`nv_tc_whnf_sound_live_accel`, `hooks ≠ 0#64`):**
Executes `c0_mheap_init` -> `c0_mheap_add_region` -> `EngineWpCore2.lk_tc_whnf_sound_isDefEq`
(stepping through `lk_tc_whnf.body` and `lean__tc_whnf.body` into **LIVE
`lk_tc_accel_dispatch.body`**!) on a concrete finite `0x20000`-byte `Mem 64` with
`tc->hooks = nvLiveHooks ≠ 0#64` and `tc->fuel = 5#64 > 0`, paired with
`tc_whnf_accel_preserves_trExpr` validating the β-reduction `nvLiveBetaE -> nvLiveIdLamE`! -/
theorem nv_tc_whnf_sound_live_accel (X : XPost) :
    ∃ (m0 : Mem 64) (R0 : Mem 64 → Prop),
      (cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆
       lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ R0) m0 ∧
      TrExpr envEq {} [] .empty nvLiveBetaE nvLiveIdLamV ∧
      envEq.IsDefEq 0 [] nvLiveBetaV nvLiveIdLamV nvLivePropArrV ∧
      Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv nvLivePsiHit) nvLivePsiHit
        c0_mheap_init.body (nvLiveRt, ()) m0
        (fun () mInit =>
          Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv nvLivePsiHit) nvLivePsiHit
            c0_mheap_add_region.body (nvLiveRt, nvLiveReg, 33500#64, ()) mInit
            (fun (ok1, ()) m2 =>
              ok1 = 1#64 ∧
              Func.wp (envWithImpl nvLiveWhnfΓ lean__tc_whnf) lk_tc_whnf.body
                (nvLiveTc, nvLiveApp, ()) m2
                (fun (r, ()) mEnd =>
                  nvLiveTcInv 5 mEnd ∧
                  (r ≠ 0#64 → ∃ r', nvLiveDenV r r' ∧
                    envEq.IsDefEq 0 [] nvLiveBetaV r' nvLivePropArrV))
                X)
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) := by
  obtain ⟨m0, Rslack0, hm0⟩ := nv_live_base_mem_exists 5#64 0#64 nvHdrLam0 nvHdrApp0 nvHdrLam0
    nvLiveIdLamE.data nvLiveBetaE.data nvLiveIdLamE.data
  have htrAccel := tc_whnf_accel_preserves_trExpr nvLiveBeta_tr nvLiveIdLam_tr nvLiveBeta_isDefEq
  refine ⟨m0, _, by framecalc using hm0, htrAccel.1, nvLiveBeta_isDefEq, ?_⟩
  refine nv_run_mheap_setup nvLivePsiHit (by framecalc using hm0) fun m2 hm2 => ?_
  have hinv2 : nvLiveTcInv 5 m2 :=
    ⟨nvLiveInitRegs, 5#64, 0#64, 0#64, 0#64, Rslack0, by decide, by decide, by fperm hm2⟩
  exact lk_tc_whnf_sound_isDefEq nv_live_tc_callee_sound hinv2
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) nvLiveBeta_tr nvLiveBeta_hasType
    (fun _ _ hd htr => by
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · cases htr)

end

private theorem lkLiveAccelWitness_std3_bundle : True := by
  let _ := @nv_lk_tc_accel_dispatch_live_hit
  let _ := @nv_lk_tc_accel_dispatch_error_failclosed
  let _ := @nv_live_tc_callee_sound
  let _ := @nv_tc_whnf_sound_live_accel
  trivial

#assert_std3 lkLiveAccelWitness_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWitness
