/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInst
public import LeanQbe.T.Examples.LeanKernel.Spec.Cert
public import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
public import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Genuine Non-Empty-Heap Positive Non-Vacuity Witness (`SingleFile/UnivTcWhnfDeepWpNv`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) constructive non-vacuity witness
executing the real verified `c0MultiHeapMod` allocator (`c0_mheap_init` -> `c0_mheap_add_region`
-> `c0_mheap_malloc` -> `c0_mheap_add_region`) via `c0MultiHeapMod_moduleOk` +
`interpFn_terminates_of_wp` to inhabit `TcConcreteInvH` on a **non-empty heap**:

1. **Real Concrete Non-Empty `TcConcreteInvH` (`nv_tcConcreteInvH_nonempty`):**
   - Extracts a live 48B block `p1 ≠ 0#64` in region 0 (`0x10000`) plus an empty region 1
     (`0x20000`, guaranteeing non-OOM for subsequent allocations!),
   - Populates `p1` with a real `.sort .zero` `LkHeapObj` (`rc = 2#32`, `tag = 3#8`,
     `objs = [1#64]`, `sc = scalarToBytes i64 (LkExpr.sort .zero).data`), `lkRtMetaMem`
     (`liveObjs = 1`), `lkTypeCheckerMem`, `cell64 nvSt (nvRt, nvPool, nvEnvP)`,
     `lkExprMapHdrMem (nvSt + 88#64)` (`whnf_cache`), and `lkEnvLiveMemCov` over `WFStd3`
     `Spec.Cert.envEq` (`0` hypotheses!).
2. **Positive C0 Spec Execution on the Non-Empty Heap (`nv_positive_ops_and_fresh_alloc`):**
   - Executes `lkObjTagSpec` (`-> 3#32`), `lkCtorGetSpec` (`idx = 0 -> 1#64`), `lkIncSpec`,
     OOM-safe `lkDecExtUncondSpec`, non-OOM `lkTcU64VecAllocSpec` (`n = 2#64 -> raw ≠ 0#64`,
     `u64VecMem`) + `lkTcU64VecFreeSpec`, AND allocates a 2-child `.app p1 p1` object `pApp ≠ p1`
     (`rc = 1#32`, `delCap = 0`) discharged via OOM-safe `lkRcAcc_drop_oom_safe`!
3. **Genuine `LkWhnfRecCompiledSpecs` (`40/40` real specs) + `WhnfRecAlgExt` (`0` `False.elim`
   mocks!)** inhabiting `WhnfRecLowerExtH nvCfg (TcConcreteInvH nvCfg) nvCompiledΓ`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpNv

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpDecOom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInst
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcWhnfDeepWpNv leaked arch imports: {arch.toList}"

public section

@[expose] def nvRt : BitVec 64 := 0x0800#64
@[expose] def nvTc : BitVec 64 := 0x1000#64
@[expose] def nvSt : BitVec 64 := 0x1100#64
@[expose] def nvEnvP : BitVec 64 := 0x1200#64
@[expose] def nvPool : BitVec 64 := 0x1300#64
@[expose] def nvLkEnv0 : LkEnv := {}

@[expose] def nvCfg : WhnfRecCfg where
  env := envEq
  lkenv := nvLkEnv0
  rt := nvRt
  tc := nvTc
  st := nvSt
  pool := nvPool
  envP := nvEnvP
  R_env := fun _ => 0

/-- Live `.sort .zero` heap object (`rc = 2#32`, `tag = 3`, `objs = [1#64]`, `cap = 32`). -/
@[expose] def nvSort0Obj : LkHeapObj where
  hdr := { (lkMkCtorHdr 3 1 8) with rc := 2#32 }
  cap := 32
  pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data)

/-- Freshly allocated `.sort .zero` heap object (`rc = 1#32`, last-ref droppable leaf). -/
@[expose] def nvSort0Obj1 : LkHeapObj where
  hdr := lkMkCtorHdr 3 1 8
  cap := 32
  pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data)

private theorem c0MultiHeapMod_noStackAlloc : ModuleNoStackAlloc c0MultiHeapMod :=
  ⟨by decide⟩

private theorem mem_c0Mheap {f : Fn} (hf : f ∈ c0_mheap_fns) : f ∈ c0MultiHeapMod.fns := by
  rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ hf

private theorem cell64_zero_to_two_cell32 (a : BitVec 64) {m : Mem 64} (h : cell64 a 0#64 m) :
    (cell (t := i32) a 0#32 ⋆ cell (t := i32) (a + 4#64) 0#32) m := by
  have h4 : (Int.toBytes 4 (0#32 : BitVec 32).toInt).length +
      (Int.toBytes 4 (0#32 : BitVec 32).toInt).length ≤ 2 ^ 64 := by decide
  have hbytes : Int.toBytes 8 (0#64 : BitVec 64).toInt =
      Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (0#32 : BitVec 32).toInt := by
    decide
  have hm : m = (Int.toBytes 4 (0#32 : BitVec 32).toInt ++
      Int.toBytes 4 (0#32 : BitVec 32).toInt).At a := h.symm.trans (congrArg (·.At a) hbytes)
  rw [List.At_append _ _ a h4] at hm
  have hd := List.disjoint_At_append (Int.toBytes 4 (0#32 : BitVec 32).toInt)
    (Int.toBytes 4 (0#32 : BitVec 32).toInt) a h4
  exact sep_iff.mpr ⟨_, _, hm.symm, hd, rfl, rfl⟩

private theorem sep_mono_l {P P' Q : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q) m) (hp : ∀ m1, P m1 → P' m1) : (P' ⋆ Q) m :=
  let ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h; sep_iff.mpr ⟨m1, m2, hu, hd, hp m1 h1, h2⟩

private theorem sep_mono_r {P Q Q' : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q) m) (hq : ∀ m2, Q m2 → Q' m2) : (P ⋆ Q') m :=
  let ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h; sep_iff.mpr ⟨m1, m2, hu, hd, h1, hq m2 h2⟩

private theorem region_replace {a : BitVec 64} {n : Nat} {P F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ F) m) (mNew : Mem 64) (hNew : P mNew) (hReg : region a n mNew) :
    ∃ m', (P ⋆ F) m' := by
  obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp hm
  rcases h1 with ⟨bs1, hlen1, rfl⟩
  rcases hReg with ⟨bs2, hlen2, rfl⟩
  have hdisj : (bs2.At a) ∩ m2 = ∅ := by
    apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr
    intro k hk
    have hki : k ∈ bs2.At a ∧ k ∈ m2 := Std.ExtHashMap.mem_inter_iff.mp hk
    have hk1 : k ∈ bs1.At a := by
      have h1m := (mem_At_iff bs2 a k).mp hki.1
      obtain ⟨i, hi, rfl⟩ := h1m
      exact (mem_At_iff bs1 a _).mpr ⟨i, by omega, rfl⟩
    exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k)
      (Std.ExtHashMap.mem_inter_iff.mpr ⟨hk1, hki.2⟩)
  exact ⟨bs2.At a ∪ m2, sep_iff.mpr ⟨bs2.At a, m2, rfl, hdisj, hNew, h2⟩⟩

private theorem nvSort0Obj_mem_exists (p : BitVec 64) :
    ∃ mObj : Mem 64, nvSort0Obj.atPtr p mObj ∧ region p 32 mObj := by
  let hdr := nvSort0Obj.hdr
  let bs : List UInt8 :=
    Int.toBytes 8 hdr.toWord.toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
      scalarToBytes i64 (LkExpr.sort .zero).data ++ List.replicate 8 0
  have hlen : bs.length = 32 := by
    dsimp only [bs, scalarToBytes, Ty.bytes, Ty.size, toBits]
    simp only [List.length_append, Int.toBytes_length, List.length_replicate]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h8a : (Int.toBytes 8 hdr.toWord.toInt).length = 8 := Int.toBytes_length 8 _
  have h8b : (Int.toBytes 8 (1#64 : BitVec 64).toInt).length = 8 := Int.toBytes_length 8 _
  have h8c : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 := by
    dsimp only [scalarToBytes, Ty.bytes, Ty.size, toBits]; exact Int.toBytes_length 8 _
  have h1 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) 1#64 ⋆
      bytes (p + 16#64) (scalarToBytes i64 (LkExpr.sort .zero).data) ⋆
      bytes (p + 24#64) (List.replicate 8 0)) (bs.At p) := by
    have ha : Eq (bs.At p) (bs.At p) := rfl
    dsimp only [bs] at ha
    rw [eq_append_At p _ _ (by simp [h8a, h8c])] at ha
    rw [eq_append_At p _ _ (by simp [h8a, h8c])] at ha
    rw [eq_append_At p _ _ (by simp [h8a])] at ha
    simp only [List.length_append, h8a, h8b, h8c] at ha
    have o16 : p + BitVec.ofNat 64 (8 + 8) = p + 16#64 := rfl
    have o24 : p + BitVec.ofNat 64 (8 + 8 + 8) = p + 24#64 := rfl
    rw [o16, o24] at ha; exact ha
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [nvSort0Obj]
  simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil]
  have hreg : ∀ mr, bytes (p + 24#64) (List.replicate 8 0) mr → region (p + 24#64) 8 mr :=
    fun mr hmr => ⟨List.replicate 8 0, List.length_replicate, hmr.symm⟩
  have h2 := sep_mono_r h1 hreg
  have h16c : BitVec.ofNat 64 (8 + (0 + 1) * 8) = 16#64 := rfl
  have h24c :
      BitVec.ofNat 64 (8 + (0 + 1) * 8 + (scalarToBytes i64 (LkExpr.sort .zero).data).length) =
      24#64 := by rw [h8c]
  have h32c :
      32 - (8 + (0 + 1) * 8 + (scalarToBytes i64 (LkExpr.sort .zero).data).length) = 8 := by
    rw [h8c]
  rw [h16c, h24c, h32c]; dsimp only [hdr, nvSort0Obj] at h2; fperm h2

private theorem nvSort0Obj_wf :
    nvSort0Obj.pay.Wf nvSort0Obj.hdr 32 ∧ LkObjCsSzWf nvSort0Obj := by
  have hsc : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 := by
    dsimp only [scalarToBytes, Ty.bytes, Ty.size, toBits]; exact Int.toBytes_length 8 _
  have hcs : nvSort0Obj.hdr.csSz.toNat = 24 := by decide
  have hoth : nvSort0Obj.hdr.other.toNat = 1 := by decide
  have htag : nvSort0Obj.hdr.tag.toNat ≤ lkMaxCtorTag := by decide
  refine ⟨?_, ?_⟩
  · unfold LkObjPayload.Wf
    exact ⟨htag, hoth, by decide, by simp [hsc], by decide⟩
  · intro objs sc hpy; dsimp only [nvSort0Obj] at hpy; injection hpy with h1 h2; subst h1; subst h2
    exact ⟨by rw [hcs]; simp [hsc], by decide⟩

/-- Every RC-variant / sub-heap of `H1 = { p1 ↦ nvSort0Obj }` (`cap = 32`, `tag = 3#8`) satisfies
`LkHeapNoNonMissingSyntaxMData H1`: a 32-byte region `[p1, p1 + 32)` can only fit a 32-byte
`.mdata` expression at `q = p1`, whose header tag is `3#8 ≠ 10#8`! -/
private theorem nvSort0Obj_noNonMissingSyntax (p1 : BitVec 64) :
    LkHeapNoNonMissingSyntaxMData (LkHeapMap.empty.insert p1 nvSort0Obj) := by
  intro Hsub addrs mObjs hnd hdom hsub hmObjs q md e' k s hExpr _
  rcases hExpr with ⟨_, hdr, mp, ep, R, ht10, _, hmdMem, _, _⟩
  have hqMem : q ∈ mObjs := sep_mem_of_left (by fperm hmdMem :
    (LeanObjHdr.bytesRep.atPtr q hdr ⋆
      (cell64 (q + 8#64) mp ⋆ cell64 (q + 16#64) ep ⋆
       cell64 (q + 24#64) (LkExpr.mdata md e').data ⋆ R)) mObjs) (fun _ => cell64_mem_base)
  have hq31Mem : q + 31#64 ∈ mObjs := by
    have hcell : (cell64 (q + 24#64) (LkExpr.mdata md e').data ⋆
        (LeanObjHdr.bytesRep.atPtr q hdr ⋆ cell64 (q + 8#64) mp ⋆ cell64 (q + 16#64) ep ⋆ R))
        mObjs := by fperm hmdMem
    obtain ⟨mA, mB, hu, _, hA, _⟩ := sep_iff.mp hcell
    have hA' : mA = (Int.toBytes 8 (LkExpr.mdata md e').data.toInt).At (q + 24#64) := hA.symm
    have hm7 : q + 24#64 + 7#64 ∈ mA := by
      rw [hA', mem_At_iff]; exact ⟨7, by simp [Int.toBytes_length], rfl⟩
    have hadd31 : q + 24#64 + 7#64 = q + 31#64 := by rw [BitVec.add_assoc]; rfl
    rw [hadd31] at hm7; rw [← hu]; exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl hm7)
  have hAddrsSub : ∀ a ∈ addrs, a = p1 := fun a ha => by
    obtain ⟨o1, ho1⟩ := (hdom a).mpr ha
    obtain ⟨o0, ho0, _⟩ := hsub a o1 ho1
    by_cases hap : a = p1
    · exact hap
    · simp [LkHeapMap.insert, LkHeapMap.empty, hap] at ho0
  cases addrs with
  | nil =>
    dsimp only [lkHeapObjsMem] at hmObjs; rw [emp_iff] at hmObjs; subst hmObjs
    exact absurd hqMem (by simp)
  | cons a rest =>
    have haEq : a = p1 := hAddrsSub a List.mem_cons_self
    subst haEq
    have hrestNil : rest = [] := by
      cases rest with
      | nil => rfl
      | cons b _ =>
        have hbEq : b = a := hAddrsSub b (List.mem_cons_of_mem _ List.mem_cons_self)
        subst hbEq
        exact False.elim ((List.nodup_cons.mp hnd).1 List.mem_cons_self)
    subst hrestNil
    obtain ⟨o1, ho1⟩ := (hdom a).mpr List.mem_cons_self
    obtain ⟨o0, ho0, hpay, htag, hoth, hcs, hcap⟩ := hsub a o1 ho1
    simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho0; subst ho0
    dsimp only [lkHeapObjsMem] at hmObjs; rw [ho1, sep_emp] at hmObjs
    have hwf1 : o1.pay.Wf o1.hdr o1.cap := by
      have hwf0 := nvSort0Obj_wf.1
      rw [hpay, hcap]; unfold nvSort0Obj LkObjPayload.Wf at hwf0 ⊢
      rcases hwf0 with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨htag.symm ▸ h1, hoth.symm ▸ h2, h3, h4, h5⟩
    have hreg32 : region a 32 mObjs := by
      unfold LkHeapObj.atPtr at hmObjs
      have h1 : (region a 8 ⋆ region (a + 8#64) 24) mObjs := by
        have h2 := sep_mono2 (fun _ => cell64_to_region8)
          (fun _ hx => lkObjPayload_to_region (cap := 32) (hcap ▸ hwf1)
            (by rw [hpay]; rfl) (hcap ▸ hx)) mObjs hmObjs
        simpa using h2
      exact (region_merge_eq (a := a) (n1 := 8) (n2 := 24) (n := 32) rfl (by decide)) ▸ h1
    rcases hreg32 with ⟨bs, hlen, hbs⟩
    rw [hbs, mem_At_iff] at hqMem hq31Mem
    obtain ⟨i, hi, hqi⟩ := hqMem
    obtain ⟨j, hj, hqj⟩ := hq31Mem
    have hqEq : q = a := by
      rw [hqi, BitVec.add_assoc] at hqj
      have hsubEq : BitVec.ofNat 64 i + 31#64 = BitVec.ofNat 64 j := by
        have := congrArg (fun x => x - a) hqj
        simpa [BitVec.add_comm] using this
      have htn := congrArg BitVec.toNat hsubEq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn
      have hi0 : i = 0 := by omega
      subst hi0; simpa using hqi
    subst hqEq
    have hwEq : hdr.toWord = o1.hdr.toWord := by
      unfold LkHeapObj.atPtr at hmObjs
      have hmd' : (LeanObjHdr.bytesRep.atPtr q hdr ⋆ (cell64 (q + 8#64) mp ⋆
          cell64 (q + 16#64) ep ⋆ cell64 (q + 24#64) (LkExpr.mdata md e').data ⋆ R)) mObjs := by
        fperm hmdMem
      have hl1 := loadVal_cell64 hmd'
      have hl2 := loadVal_cell64 (R := o1.pay.atPtr q o1.cap) hmObjs
      exact Option.some.inj (hl1.symm.trans hl2)
    have ht1 := leanObjHdr_toWord_tag hdr
    have ht2 := leanObjHdr_toWord_tag o1.hdr
    rw [hwEq] at ht1
    have hsw : hdr.tag.setWidth 64 = o1.hdr.tag.setWidth 64 := ht1.symm.trans ht2
    rw [ht10, htag] at hsw
    exact absurd hsw (by decide)

private theorem region_to_mheapSlot_nv (mh : BitVec 64) {m : Mem 64}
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

private theorem mheap_run_step {fn : Fn} (hfn : fn ∈ c0MultiHeapMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hspec : c0MultiHeapEnv fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    ∃ r m', Q r m' := by
  haveI : ModuleNoStackAlloc c0MultiHeapMod := c0MultiHeapMod_noStackAlloc
  have hsig : fn.sig ∈ c0MultiHeapMod.sigs := by
    simp only [Module.sigs, List.mem_append]; exact Or.inl (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
  obtain ⟨_, _, fuel, res, _, hne, hok⟩ :=
    envTerminates_of_moduleOk c0MultiHeapMod_moduleOk rfl fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False) ⟨hsig, hspec⟩
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit _ _ _ => exact False.elim hok
  | ok r m' => exact ⟨r, m', hok⟩

/-- Extract a real concrete `MultiHeapInv` with 2 registered regions (`r0` holding a live 32B
block `p1`, and `r1` completely empty so subsequent allocations are guaranteed non-OOM!) plus
disjoint raw scratch memory `[0x0E10, 0x10000)` by running the verified `c0MultiHeapMod`! -/
private theorem nv_extract_mheap_with_live_block :
    ∃ (p1 : BitVec 64) (regs : List RegionEntry) (m4 : Mem 64),
      p1 ≠ 0#64 ∧ p1.toNat % 16 = 0 ∧ isTaggedScalar p1 = false ∧
      (∃ r1 ∈ regs, r1.base = 0x20000#64 ∧ r1.cap = 33500 ∧ r1.live = AllocMap.empty ∧
        r1.h = 0x20000#64) ∧
      (MultiHeapInv nvRt regs (AllocMap.empty.insert p1 32) ⋆
       region p1 32 ⋆ region (nvRt + 1552#64) 61936) m4 := by
  let slab0 : Mem 64 := (List.replicate 0x30000 (0 : UInt8)).At 0#64
  have h0 : region 0#64 0x30000 slab0 := ⟨List.replicate 0x30000 0, List.length_replicate, rfl⟩
  rw [show (0x30000 : Nat) = 0x0800 + (1552 + (61936 + (33500 + (32036 + (33500 + 32036))))) from
    rfl] at h0
  rw [region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide)] at h0
  have ha1 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x0800 = nvRt := by decide
  have ha2 : nvRt + BitVec.ofNat 64 1552 + BitVec.ofNat 64 61936 = 0x10000#64 := by decide
  have ha3 : 0x10000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x20000#64 := by decide
  rw [ha1, ha2, ha3] at h0
  let Rrest : Mem 64 → Prop :=
    region 0#64 0x0800 ⋆ region (nvRt + 1552#64) 61936 ⋆
    region (0x10000#64 + BitVec.ofNat 64 33500) 32036 ⋆
    region (0x20000#64 + BitVec.ofNat 64 33500) 32036
  have hm0 : (mheapSlot nvRt ⋆ (region 0x10000#64 33500 ⋆ region 0x20000#64 33500 ⋆ Rrest))
      slab0 := by
    dsimp only [Rrest]; sep_frame h0; exact fun _ => region_to_mheapSlot_nv nvRt
  have hSat := c0MultiHeapEnv_sat.right
  -- Step 1: `c0_mheap_init(nvRt)`
  obtain ⟨_, m1, hm1⟩ := mheap_run_step (fn := c0_mheap_init) (mem_c0Mheap (by simp [c0_mheap_fns]))
    (has_c0_mheap_init hSat (nvRt, ()) slab0
      (fun () m1 => (MultiHeapInv nvRt [] AllocMap.empty ⋆
        (region 0x10000#64 33500 ⋆ region 0x20000#64 33500 ⋆ Rrest)) m1) _
      ⟨_, hm0, fun m1 hm1 => hm1⟩)
  -- Step 2: `c0_mheap_add_region(nvRt, 0x10000, 33500)`
  have hpad1 : initPad 0x10000#64 = 0 := by decide
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  let r0 : RegionEntry :=
    { h := 0x10000#64 + BitVec.ofNat 64 (initPad 0x10000#64), base := 0x10000#64, cap := 33500,
      live := AllocMap.empty }
  obtain ⟨⟨_, ⟨⟩⟩, m2, _, hm2⟩ := mheap_run_step (fn := c0_mheap_add_region)
    (mem_c0Mheap (by simp [c0_mheap_fns]))
    (has_c0_mheap_add_region hSat (nvRt, 0x10000#64, 33500#64, ()) m1
      (fun (ok1, ()) m2 => ok1 = 1#64 ∧
        (MultiHeapInv nvRt [r0] AllocMap.empty ⋆ (region 0x20000#64 33500 ⋆ Rrest)) m2) _
      ⟨[], AllocMap.empty, region 0x20000#64 33500 ⋆ Rrest, by rw [hcap33500]; fperm hm1,
        fun ok1 m2 hres => by
          rcases hres with ⟨_, hbad, _⟩ | ⟨rfl, _, _, _, _, _, hm2⟩
          · exfalso; rcases hbad with h1 | h2 | h3 | h4 | ⟨_, hm, _⟩
            · unfold mheapMaxRegions at h1; simp at h1
            · exact absurd h2 (by decide)
            · rw [hcap33500] at h3; have : (0x10000#64 : BitVec 64).toNat = 65536 := rfl; omega
            · rw [hcap33500, hpad1] at h4; unfold heapBytes pageStride at h4; omega
            · nomatch hm
          · rw [hcap33500] at hm2; exact ⟨rfl, hm2⟩⟩)
  -- Step 3: `c0_mheap_malloc(nvRt, 32)` -> guaranteed non-OOM!
  obtain ⟨⟨p1, ⟨⟩⟩, m3, hp1Ne, hp1Al, regs1, hgeom1, hm3⟩ := mheap_run_step (fn := c0_mheap_malloc)
    (mem_c0Mheap (by simp [c0_mheap_fns]))
    (has_c0_mheap_malloc hSat (nvRt, 32#64, ()) m2
      (fun (p1, ()) m3 => p1 ≠ 0#64 ∧ p1.toNat % 16 = 0 ∧
        ∃ regs1, SameRegionsGeom [r0] regs1 ∧
          (MultiHeapInv nvRt regs1 (AllocMap.empty.insert p1 32) ⋆
           region p1 32 ⋆ (region 0x20000#64 33500 ⋆ Rrest)) m3) _
      ⟨[r0], AllocMap.empty, region 0x20000#64 33500 ⋆ Rrest, hm2, fun p1 m3 hres => by
        rcases hres with ⟨_, hoom, _⟩ |
            ⟨regs1, cap1, hgeom, hp0, hpal, _, hcapAc, _, _, _, _, hm3⟩
        · exact False.elim (not_mayOom_small_empty (by decide) (hoom r0 List.mem_cons_self))
        · have h32 : cap1 = 32 := hcapAc.trans (by decide)
          subst h32; exact ⟨hp0, hpal, regs1, hgeom, hm3⟩⟩)
  -- Step 4: `c0_mheap_add_region(nvRt, 0x20000, 33500)` (empty 2nd region -> guaranteed non-OOM!)
  have hpad2 : initPad 0x20000#64 = 0 := by decide
  let r1 : RegionEntry :=
    { h := 0x20000#64 + BitVec.ofNat 64 (initPad 0x20000#64), base := 0x20000#64, cap := 33500,
      live := AllocMap.empty }
  obtain ⟨⟨_, ⟨⟩⟩, m4, _, hm4⟩ := mheap_run_step (fn := c0_mheap_add_region)
    (mem_c0Mheap (by simp [c0_mheap_fns]))
    (has_c0_mheap_add_region hSat (nvRt, 0x20000#64, 33500#64, ()) m3
      (fun (ok2, ()) m4 => ok2 = 1#64 ∧
        (MultiHeapInv nvRt (regs1 ++ [r1]) (AllocMap.empty.insert p1 32) ⋆
         (region p1 32 ⋆ Rrest)) m4) _
      ⟨regs1, AllocMap.empty.insert p1 32, region p1 32 ⋆ Rrest,
        by rw [hcap33500]; fperm hm3, fun ok2 m4 hres => by
          rcases hres with ⟨_, hbad, _⟩ | ⟨rfl, _, _, _, _, _, hm4⟩
          · exfalso; rcases hbad with h1 | h2 | h3 | h4 | ⟨r, hrm, hnd⟩
            · have := hgeom1.1; unfold mheapMaxRegions at h1; simp at this; omega
            · exact absurd h2 (by decide)
            · rw [hcap33500] at h3; have : (0x20000#64 : BitVec 64).toNat = 131072 := rfl; omega
            · rw [hcap33500, hpad2] at h4; unfold heapBytes pageStride at h4; omega
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrm
              have hi0 : i < [r0].length := by rw [← hgeom1.1]; exact hi
              have hgi := hgeom1.2 i hi0 hi
              have hie : i = 0 := by simp at hi0; omega
              subst hie; apply hnd; unfold DisjointInterval
              have hb : (regs1[0]'hi).base = 0x10000#64 := hgi.2.1
              have hc : (regs1[0]'hi).cap = 33500 := hgi.2.2
              rw [hcap33500, hb, hc]; right; decide
          · rw [hcap33500] at hm4; exact ⟨rfl, hm4⟩⟩)
  have hp1Ns : isTaggedScalar p1 = false := by
    unfold isTaggedScalar; simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
    have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
  obtain ⟨mA, _, _, _, hA, _⟩ := sep_iff.mp (show
    ((MultiHeapInv nvRt (regs1 ++ [r1]) (AllocMap.empty.insert p1 32) ⋆
      region p1 32 ⋆ region (nvRt + 1552#64) 61936) ⋆
     (region 0#64 0x0800 ⋆ region (0x10000#64 + BitVec.ofNat 64 33500) 32036 ⋆
      region (0x20000#64 + BitVec.ofNat 64 33500) 32036)) m4 by
      dsimp only [Rrest] at hm4; fperm hm4)
  refine ⟨p1, regs1 ++ [r1], mA, hp1Ne, hp1Al, hp1Ns,
    ⟨r1, List.mem_append_right _ List.mem_cons_self, rfl, rfl, rfl,
      by dsimp only [r1]; rw [hpad2]; decide⟩, hA⟩

/-- Concrete **non-empty-heap** inhabitant of `TcConcreteInvH` (ZERO hypotheses, ZERO `False.elim`,
`p1 ≠ 0#64` denotes live `.sort .zero`, `whnf_cache` mapped at `nvSt + 88#64`, empty region 1
registered for guaranteed non-OOM fresh allocations)! -/
theorem nv_tcConcreteInvH_nonempty :
    ∃ (p1 : BitVec 64) (mLive : Mem 64),
      let H1 := LkHeapMap.empty.insert p1 nvSort0Obj
      p1 ≠ 0#64 ∧ H1 p1 = some nvSort0Obj ∧ LiveExprIn H1 p1 (.sort .zero) ∧
      TcConcreteInvH nvCfg H1 (rcAdd1 (fun _ => 0) p1) AllocMap.empty .empty [] 5 mLive := by
  obtain ⟨p1, regs, m0, hp1Ne, hp1Al, hp1Ns, _, hm0⟩ := nv_extract_mheap_with_live_block
  obtain ⟨mObj, hObj, hRegObj⟩ := nvSort0Obj_mem_exists p1
  have hm0' : (region p1 32 ⋆
      (MultiHeapInv nvRt regs (AllocMap.empty.insert p1 32) ⋆
       region (nvRt + 1552#64) 61936)) m0 := by fperm hm0
  obtain ⟨m1, hm1⟩ := region_replace hm0' mObj hObj hRegObj
  -- Now carve `[nvRt + 1552, nvRt + 1552 + 61936)` to populate `lkRtMetaMem`, `lkTypeCheckerMem`,
  -- `st -> (rt, pool, envP)`, `whnf_cache` at `nvSt + 88#64`, and `lkEnvLiveMemCov`!
  -- Offsets inside `[0x0E10, 0x10000)`:
  -- - `0x0E10 .. 0x0E40` (48B): `lkRtMetaMem nvRt { 0, 0, 0, 1, 0, 0 }`
  -- - `0x0E40 .. 0x1000` (448B): slack
  -- - `0x1000 .. 0x1078` (120B): `lkTypeCheckerMem nvTc ...`
  -- - `0x1078 .. 0x1100` (136B): slack
  -- - `0x1100 .. 0x1118` (24B): `cell64 nvSt nvRt ⋆ cell64 (nvSt+8) nvPool ⋆ cell64 (nvSt+16)`
  -- - `0x1118 .. 0x1158` (64B): slack
  -- - `0x1158 .. 0x1170` (24B): `lkExprMapHdrMem (nvSt + 88#64) 0 0 0`
  -- - `0x1170 .. 0x1200` (144B): slack
  -- - `0x1200 .. 0x1240` (64B): `lkEnvLiveMemCov H1 (fun _ => 0) nvEnvP nvLkEnv0`
  -- - `0x1240 .. 0x10000` (60864B): slack
  have hCarve : region (nvRt + 1552#64) 61936 =
      (region (nvRt + 1552#64) 48 ⋆ region (nvRt + 1600#64) 448 ⋆
       region nvTc 120 ⋆ region (nvTc + 120#64) 136 ⋆
       region nvSt 24 ⋆ region (nvSt + 24#64) 64 ⋆
       region (nvSt + 88#64) 24 ⋆ region (nvSt + 112#64) 144 ⋆
       region nvEnvP 64 ⋆ region (nvEnvP + 64#64) 60864) := by
    rw [show (61936 : Nat) = 48 + (448 + (120 + (136 + (24 + (64 + (24 + (144 + (64 + 60864))))))))
      from rfl]
    rw [region_split (by decide), region_split (by decide), region_split (by decide),
      region_split (by decide), region_split (by decide), region_split (by decide),
      region_split (by decide), region_split (by decide), region_split (by decide)]
    have a1 : nvRt + 1552#64 + BitVec.ofNat 64 48 = nvRt + 1600#64 := by decide
    have a2 : nvRt + 1600#64 + BitVec.ofNat 64 448 = nvTc := by decide
    have a3 : nvTc + BitVec.ofNat 64 120 = nvTc + 120#64 := by decide
    have a4 : nvTc + 120#64 + BitVec.ofNat 64 136 = nvSt := by decide
    have a5 : nvSt + BitVec.ofNat 64 24 = nvSt + 24#64 := by decide
    have a6 : nvSt + 24#64 + BitVec.ofNat 64 64 = nvSt + 88#64 := by decide
    have a7 : nvSt + 88#64 + BitVec.ofNat 64 24 = nvSt + 112#64 := by decide
    have a8 : nvSt + 112#64 + BitVec.ofNat 64 144 = nvEnvP := by decide
    have a9 : nvEnvP + BitVec.ofNat 64 64 = nvEnvP + 64#64 := by decide
    rw [a1, a2, a3, a4, a5, a6, a7, a8, a9]
    funext mx; exact propext (by constructor <;> intro h <;> fperm h)
  rw [hCarve] at hm1
  -- Construct exact initialized sub-memories for each of the 5 structured regions!
  let rm1 : LkRtMeta := ⟨0#64, 0, 0, 1, 0, 0⟩
  let mMeta : Mem 64 := (bytes64 [0#64, 0#64, 0#64, 1#64, 0#64, 0#64]).At (nvRt + 1552#64)
  have hMetaMem : lkRtMetaMem nvRt rm1 mMeta ∧ region (nvRt + 1552#64) 48 mMeta := by
    have h1 := array64_bytes (nvRt + 1552#64) [0#64, 0#64, 0#64, 1#64, 0#64, 0#64] (by decide)
    have hr := array64_to_region (by decide) h1
    simp only [array64_cons, array64_nil, sep_emp] at h1
    refine ⟨?_, hr⟩; unfold lkRtMetaMem; dsimp only [rm1]
    have o1 : nvRt + 1552#64 + 8 = nvRt + 1560#64 := by decide
    have o2 : nvRt + 1560#64 + 8 = nvRt + 1568#64 := by decide
    have o3 : nvRt + 1568#64 + 8 = nvRt + 1576#64 := by decide
    have o4 : nvRt + 1576#64 + 8 = nvRt + 1584#64 := by decide
    have o5 : nvRt + 1584#64 + 8 = nvRt + 1592#64 := by decide
    rw [o1, o2, o3, o4, o5] at h1; fperm h1
  let tcWs : List (BitVec 64) :=
    [nvSt, 1#64, 0#64, nvPool, 0#64, 1#64, 0#64, 100#64, 5#64, 0#64, 0#64, 0#64, 0#64, 0#64,
      4096#64]
  let mTc : Mem 64 := (bytes64 tcWs).At nvTc
  have hTcMem : lkTypeCheckerMem nvTc nvSt 1#64 0#64 nvPool 0#32 0#32 1#64 0#64 100#64 5#64
      0#32 0#32 0#64 0#64 0#64 0#64 4096#64 mTc ∧ region nvTc 120 mTc := by
    have h1 := array64_bytes nvTc tcWs (by decide)
    have hr : region nvTc 120 mTc := array64_to_region (by decide) h1
    dsimp only [tcWs] at h1; simp only [array64_cons, array64_nil, sep_emp] at h1
    refine ⟨?_, hr⟩
    have ha : (cell64 (nvTc + 32#64) 0#64 ⋆ (cell64 (nvTc + 72#64) 0#64 ⋆
        (cell64 nvTc nvSt ⋆
         TypeChecker.LocalCtxProofs.lkLocalCtxMem (nvTc + 8#64) 1#64 0#64 nvPool ⋆
         cell64 (nvTc + 40#64) 1#64 ⋆ cell64 (nvTc + 48#64) 0#64 ⋆
         cell64 (nvTc + 56#64) 100#64 ⋆ cell64 (nvTc + 64#64) 5#64 ⋆
         cell64 (nvTc + 72#64 + 8#64) 0#64 ⋆ cell64 (nvTc + 72#64 + 16#64) 0#64 ⋆
         cell64 (nvTc + 72#64 + 24#64) 0#64 ⋆ cell64 (nvTc + 104#64) 0#64 ⋆
         cell64 (nvTc + 112#64) 4096#64))) mTc := by
      unfold TypeChecker.LocalCtxProofs.lkLocalCtxMem; fperm h1
    have hb := sep_mono_l ha (fun _ => cell64_zero_to_two_cell32 (nvTc + 32#64))
    have hc : ((cell (t := i32) (nvTc + 32#64) 0#32 ⋆ cell (t := i32) (nvTc + 32#64 + 4#64) 0#32) ⋆
        ((cell (t := i32) (nvTc + 72#64) 0#32 ⋆ cell (t := i32) (nvTc + 72#64 + 4#64) 0#32) ⋆
        (cell64 nvTc nvSt ⋆
         TypeChecker.LocalCtxProofs.lkLocalCtxMem (nvTc + 8#64) 1#64 0#64 nvPool ⋆
         cell64 (nvTc + 40#64) 1#64 ⋆ cell64 (nvTc + 48#64) 0#64 ⋆
         cell64 (nvTc + 56#64) 100#64 ⋆ cell64 (nvTc + 64#64) 5#64 ⋆
         cell64 (nvTc + 72#64 + 8#64) 0#64 ⋆ cell64 (nvTc + 72#64 + 16#64) 0#64 ⋆
         cell64 (nvTc + 72#64 + 24#64) 0#64 ⋆ cell64 (nvTc + 104#64) 0#64 ⋆
         cell64 (nvTc + 112#64) 4096#64))) mTc :=
      sep_mono_r hb (fun _ hx => sep_mono_l hx (fun _ => cell64_zero_to_two_cell32 (nvTc + 72#64)))
    have h36 : nvTc + 32#64 + 4#64 = nvTc + 36#64 := by decide
    rw [h36] at hc
    unfold lkTypeCheckerMem lkKernelDiagMem; fperm hc
  let mSt : Mem 64 := (bytes64 [nvRt, nvPool, nvEnvP]).At nvSt
  have hStMem :
      (cell64 nvSt nvRt ⋆ cell64 (nvSt + 8#64) nvPool ⋆ cell64 (nvSt + 16#64) nvEnvP) mSt ∧
      region nvSt 24 mSt := by
    have h1 := array64_bytes nvSt [nvRt, nvPool, nvEnvP] (by decide)
    have hr : region nvSt 24 mSt := array64_to_region (by decide) h1
    simp only [array64_cons, array64_nil, sep_emp] at h1
    have o16 : nvSt + 8 + 8 = nvSt + 16#64 := by decide
    rw [o16] at h1; exact ⟨by fperm h1, hr⟩
  let H1 : LkHeapMap := LkHeapMap.empty.insert p1 nvSort0Obj
  let Rloc1 : BitVec 64 → Nat := rcAdd1 (fun _ => 0) 1#64
  let mCache : Mem 64 := (bytes64 [0#64, 0#64, 0#64]).At (nvSt + 88#64)
  have hCacheMem : lkWhnfCacheMem H1 Rloc1 (nvSt + 88#64) AllocMap.empty mCache ∧
      region (nvSt + 88#64) 24 mCache := by
    have h1 := array64_bytes (nvSt + 88#64) [0#64, 0#64, 0#64] (by decide)
    have hr : region (nvSt + 88#64) 24 mCache := array64_to_region (by decide) h1
    simp only [array64_cons, array64_nil, sep_emp] at h1
    have o16 : nvSt + 88#64 + 8 + 8 = nvSt + 88#64 + 16#64 := by decide
    rw [o16] at h1
    refine ⟨⟨0#64, 0#64, 0#64, [], 0, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, hr⟩
    unfold lkExprMapHdrMem lkExprMapBufFoot; rw [ite_eq_left rfl, sep_emp]; fperm h1
  let mEnv : Mem 64 := (bytes64 [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]).At nvEnvP
  have hEnvMem : lkEnvLiveMemCov H1 nvCfg.R_env nvEnvP nvLkEnv0 mEnv ∧ region nvEnvP 64 mEnv := by
    have h1 := array64_bytes nvEnvP [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] (by decide)
    have hr : region nvEnvP 64 mEnv := array64_to_region (by decide) h1
    simp only [array64_cons, array64_nil, sep_emp] at h1
    refine ⟨?_, hr⟩
    have ha : (cell64 (nvEnvP + 32#64) 0#64 ⋆ (cell64 nvEnvP 0#64 ⋆ cell64 (nvEnvP + 8#64) 0#64 ⋆
        cell64 (nvEnvP + 16#64) 0#64 ⋆ cell64 (nvEnvP + 24#64) 0#64 ⋆
        cell64 (nvEnvP + 40#64) 0#64 ⋆ cell64 (nvEnvP + 48#64) 0#64 ⋆
        cell64 (nvEnvP + 56#64) 0#64)) mEnv := by fperm h1
    have hb := sep_mono_l ha (fun _ => cell64_zero_to_two_cell32 (nvEnvP + 32#64))
    refine ⟨by decide, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#32, 0#32, [], rfl, rfl, rfl,
      (fun hc => (hc rfl).elim), (fun _ h => by cases h), (fun _ _ h => by cases h), ?_⟩
    rw [ite_eq_left rfl, sep_emp]; unfold lkEnvStructMem; fperm hb
  -- Replace all 5 regions cleanly into `m1`!
  obtain ⟨m2, hm2⟩ := region_replace (show (region (nvRt + 1552#64) 48 ⋆ _) m1 by fperm hm1)
    mMeta hMetaMem.1 hMetaMem.2
  obtain ⟨m3, hm3⟩ := region_replace (show (region nvTc 120 ⋆ _) m2 by fperm hm2)
    mTc hTcMem.1 hTcMem.2
  obtain ⟨m4, hm4⟩ := region_replace (show (region nvSt 24 ⋆ _) m3 by fperm hm3)
    mSt hStMem.1 hStMem.2
  obtain ⟨m5, hm5⟩ := region_replace (show (region (nvSt + 88#64) 24 ⋆ _) m4 by fperm hm4)
    mCache hCacheMem.1 hCacheMem.2
  obtain ⟨mLive, hmLive⟩ := region_replace (show (region nvEnvP 64 ⋆ _) m5 by fperm hm5)
    mEnv hEnvMem.1 hEnvMem.2
  have hH1p1 : H1 p1 = some nvSort0Obj := by simp [H1, LkHeapMap.insert]
  have hLiveSort : LiveExprIn H1 p1 (.sort .zero) :=
    ⟨1#64, ⟨hp1Ne, hp1Ns, Or.inl ⟨nvSort0Obj, hH1p1, by decide, by decide, rfl⟩⟩, rfl,
      show 0 ≤ lkLevelMaxDepth by decide⟩
  have hObjWf := nvSort0Obj_wf
  have hH1Only : ∀ p o, H1 p = some o → p = p1 ∧ o = nvSort0Obj := by
    intro p o ho; dsimp only [H1] at ho
    by_cases hpp : p = p1
    · subst hpp
      simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; exact ⟨rfl, ho.symm⟩
    · simp only [LkHeapMap.insert, hpp, ↓reduceIte] at ho; cases ho
  have hTZ : (LkTwoZoneExtInv nvRt H1 LkPersistMap.empty AllocMap.empty ⋆
      (lkTypeCheckerMem nvTc nvSt 1#64 0#64 nvPool 0#32 0#32 1#64 0#64 100#64 5#64 0#32 0#32
         0#64 0#64 0#64 0#64 4096#64 ⋆
       cell64 nvSt nvRt ⋆ cell64 (nvSt + 8#64) nvPool ⋆ cell64 (nvSt + 16#64) nvEnvP ⋆
       lkWhnfCacheMem H1 Rloc1 (nvSt + 88#64) AllocMap.empty ⋆
       lkEnvLiveMemCov H1 nvCfg.R_env nvEnvP nvLkEnv0 ⋆
       (region (nvRt + 1600#64) 448 ⋆ region (nvTc + 120#64) 136 ⋆
        region (nvSt + 24#64) 64 ⋆ region (nvSt + 112#64) 144 ⋆
        region (nvEnvP + 64#64) 60864))) mLive := by
    let w : LkZoneCoreData nvRt H1 [] LkHeapMap.empty 0 AllocMap.empty 0 :=
      { regs := regs, live := AllocMap.empty.insert p1 32, rm := rm1, addrs := [p1],
        dsRest := [], dsCapBytes := 0,
        nd := List.Pairwise.cons (fun _ h => by cases h) .nil, qnd := List.nodup_nil,
        disjHQ := fun _ => Or.inr rfl,
        domH := fun p => by
          by_cases h : p = p1
          · subst h; simp [hH1p1]
          · simp [H1, LkHeapMap.insert, LkHeapMap.empty, h],
        domQ := fun _ => by simp [LkHeapMap.empty],
        delLen := rfl, delLe := Nat.le_refl 0, hMinCap := Nat.le_refl 0, liveObjs := rfl,
        cap0 := fun _ => ⟨rfl, rfl, rfl⟩, capPos := (fun h => by cases h),
        extra := (fun _ _ h => by cases h),
        objWf := (fun p o ho => by
          rcases ho with ho | ho
          · obtain ⟨rfl, rfl⟩ := hH1Only p o ho
            refine ⟨hp1Ne, hp1Ns, hp1Al, by decide, by simp [AllocMap.insert, nvSort0Obj], hObjWf.1,
              fun _ _ hm => by cases hm⟩
          · cases ho),
        liveDom := fun p => by
          by_cases h : p = p1
          · subst h; simp [AllocMap.insert]
          · simp only [AllocMap.insert, h, ↓reduceIte, List.mem_singleton, List.not_mem_nil,
              false_or, AllocMap.empty]
            constructor
            · rintro ⟨_, hc⟩; cases hc
            · rintro (⟨h0, _⟩ | ⟨_, hc⟩ | ⟨q, oq, lc, hqo, hmb⟩)
              · cases h0
              · cases hc
              · rcases hqo with h1 | h2
                · obtain ⟨rfl, rfl⟩ := hH1Only q oq h1; cases hmb
                · cases h2 }
    have hwMem : (w.mem ⋆ (LkPersistMem LkPersistMap.empty ⋆
        (lkTypeCheckerMem nvTc nvSt 1#64 0#64 nvPool 0#32 0#32 1#64 0#64 100#64 5#64 0#32 0#32
           0#64 0#64 0#64 0#64 4096#64 ⋆
         cell64 nvSt nvRt ⋆ cell64 (nvSt + 8#64) nvPool ⋆ cell64 (nvSt + 16#64) nvEnvP ⋆
         lkWhnfCacheMem H1 Rloc1 (nvSt + 88#64) AllocMap.empty ⋆
         lkEnvLiveMemCov H1 nvCfg.R_env nvEnvP nvLkEnv0 ⋆
         (region (nvRt + 1600#64) 448 ⋆ region (nvTc + 120#64) 136 ⋆
          region (nvSt + 24#64) 64 ⋆ region (nvSt + 112#64) 144 ⋆
          region (nvEnvP + 64#64) 60864)))) mLive := by
      have hEmpP : ∀ m0, emp m0 → LkPersistMem LkPersistMap.empty m0 := fun _ hm0 =>
        ⟨[], List.nodup_nil, (fun _ => by simp [LkPersistMap.empty]),
          (fun _ _ h => by cases h), hm0⟩
      have h0 : (emp ⋆ (w.mem ⋆
          (lkTypeCheckerMem nvTc nvSt 1#64 0#64 nvPool 0#32 0#32 1#64 0#64 100#64 5#64 0#32 0#32
             0#64 0#64 0#64 0#64 4096#64 ⋆
           cell64 nvSt nvRt ⋆ cell64 (nvSt + 8#64) nvPool ⋆ cell64 (nvSt + 16#64) nvEnvP ⋆
           lkWhnfCacheMem H1 Rloc1 (nvSt + 88#64) AllocMap.empty ⋆
           lkEnvLiveMemCov H1 nvCfg.R_env nvEnvP nvLkEnv0 ⋆
           (region (nvRt + 1600#64) 448 ⋆ region (nvTc + 120#64) 136 ⋆
            region (nvSt + 24#64) 64 ⋆ region (nvSt + 112#64) 144 ⋆
            region (nvEnvP + 64#64) 60864)))) mLive := by
        rw [emp_sep]; dsimp only [LkZoneCoreData.mem, w, lkDelStackMem, lkHeapObjsMem, rm1]
        rw [hH1p1]; dsimp only; simp only [↓reduceIte, sep_emp]; fperm hmLive
      have h1 := sep_mono hEmpP h0
      fperm h1
    have hpack := lkZoneCore_pack w hwMem
    exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hpack⟩
  have hp1Ne1 : p1 ≠ 1#64 := fun heq => by rw [heq] at hp1Ns; exact absurd hp1Ns (by decide)
  refine ⟨p1, mLive, hp1Ne, hH1p1, hLiveSort, ?_⟩
  refine ⟨.nil,
    (fun p o ho => let ⟨rfl, rfl⟩ := hH1Only p o ho; ⟨hp1Ne, hp1Ns⟩),
    (fun p o ho c hc => by
      obtain ⟨rfl, rfl⟩ := hH1Only p o ho
      simp only [nvSort0Obj, LkObjPayload.children, List.mem_singleton] at hc; subst hc
      exact Or.inr (Or.inl (by decide))),
    (fun p o _ _ _ _ _ ho hpy => by obtain ⟨rfl, rfl⟩ := hH1Only p o ho; cases hpy),
    (fun p o _ _ _ _ _ ho hpy => by obtain ⟨rfl, rfl⟩ := hH1Only p o ho; cases hpy),
    nvSort0Obj_noNonMissingSyntax p1,
    (fun p o ho => by obtain ⟨rfl, rfl⟩ := hH1Only p o ho; exact hObjWf.2),
    (fun p hp => by
      unfold rcSupp rcFull nvCfg rcAdd1 at hp; dsimp only at hp
      by_cases hpp : p = p1
      · subst hpp; exact Or.inr (Or.inr ⟨nvSort0Obj, hH1p1⟩)
      · simp [hpp] at hp),
    Rloc1, 1#64, 0#64, 0#32, 0#32, 1#64, 0#64, 100#64, 5#64, 0#32, 0#32, 0#64, 0#64, 0#64,
    0#64, 4096#64, AllocMap.empty, _,
    ⟨[p1], List.Pairwise.cons (fun _ h => by cases h) .nil,
      (fun p => by
        by_cases h : p = p1
        · subst h; simp [LkHeapMap.insert]
        · simp [LkHeapMap.insert, LkHeapMap.empty, h]),
      (fun p o ho => by
        obtain ⟨rfl, rfl⟩ := hH1Only p o ho
        right; unfold lkInDeg Rloc1 rcFull nvCfg rcAdd1
        simp only [LkHeapMap.insert, ↓reduceIte, hp1Ne1, lkInDeg, nvSort0Obj,
          LkObjPayload.children]
        have hcnt : List.count p [1#64] = 0 := List.count_eq_zero.mpr (by simp [hp1Ne1])
        rw [hcnt]; decide)⟩,
    (fun p hp => by
      unfold rcSupp Rloc1 rcAdd1 at hp
      by_cases h1 : p = 1#64
      · subst h1; exact Or.inr (Or.inl (by decide))
      · simp [h1] at hp),
    by decide, rfl, TwoZoneReach.root (rcAdd1_self_pos _ 1#64),
    (by unfold VLCtx.empty LiveVLCtxChainIn; rfl), TwoZoneReach.root (rcAdd1_self_pos _ 1#64),
    (fun _ => Or.inl rfl), by rw [allocMapUnion_empty_left]; fperm hTZ⟩

/-- Positive compiled-C0 execution on our non-empty heap (`nv_tcConcreteInvH_nonempty`):
runs `lkObjTagSpec` (`-> 3#32`), `lkCtorGetSpec` (`0 -> 1#64`), `lkIncSpec`, OOM-safe
`lkDecExtUncondSpec`, `lkTcU64VecAllocSpec` (`n = 2 -> raw ≠ 0` non-OOM via region 1!) +
`lkTcU64VecFreeSpec`, AND allocates a 2-child `.app p1 p1` object `pApp ≠ p1` (`rc = 1#32`,
dropping `p1` twice so it exercises `del_stack` push & OOM sticky-freeze even at `delCap = 0`,
directly validating `[R2-P0-3]`!) via `lkRcAcc_drop_oom_safe`! -/
theorem nv_positive_ops_and_fresh_alloc :
    ∃ (p1 : BitVec 64) (mLive : Mem 64),
      let H1 := LkHeapMap.empty.insert p1 nvSort0Obj
      let R1 := rcAdd1 (fun _ => 0) p1
      TcConcreteInvH nvCfg H1 R1 AllocMap.empty .empty [] 5 mLive ∧
      -- 1. `lkObjTagSpec` returns exact `Sort` tag `3#32`
      lkObjTagSpec (p1, ()) mLive (fun (t, ()) _ => t = 3#32) (fun _ _ _ _ => False) ∧
      -- 2. `lkCtorGetSpec` field 0 returns exact `Level.zero` (`1#64`)
      lkCtorGetSpec (p1, 0#32, ()) mLive (fun (u, ()) _ => u = 1#64) (fun _ _ _ _ => False) ∧
      -- 3. `lkIncSpec` bumps `p1` and OOM-safe `lkDecExtUncondSpec` decrements it back
      lkIncSpec (p1, ()) mLive (fun () m1 =>
        (lkDecCoreSpec (nvRt, p1, ()) m1
          (fun _ m2 => ∃ H2,
            LkHeapLeOn (RcReach nvCfg (H1.incAtN p1 1) R1) (H1.incAtN p1 1) H2 ∧
            LiveExprIn H2 p1 (.sort .zero) ∧
            TcConcreteInvH nvCfg H2 R1 AllocMap.empty .empty [] 5 m2) (fun _ _ _ _ => False) ∨
         lkDecExtUncondSpec (nvRt, p1, ()) m1
          (fun _ m2 => ∃ H2,
            LkHeapLeOn (RcReach nvCfg (H1.incAtN p1 1) R1) (H1.incAtN p1 1) H2 ∧
            LiveExprIn H2 p1 (.sort .zero) ∧
            TcConcreteInvH nvCfg H2 R1 AllocMap.empty .empty [] 5 m2) (fun _ _ _ _ => False)))
        (fun _ _ _ _ => False) ∧
      -- 4. `lkTcU64VecAllocSpec` (16B) + `lkTcU64VecFreeSpec` round-trip (slab-slack `u64VecMem`)
      lkTcU64VecAllocSpec (nvRt, 0#64, 2#64, ()) mLive
        (fun (raw, ()) m1 =>
          if raw = 0#64 then TcConcreteInvH nvCfg H1 R1 AllocMap.empty .empty [] 5 m1
          else lkTcU64VecFreeSpec (nvRt, raw, ()) m1
            (fun () m2 => TcConcreteInvH nvCfg H1 R1 AllocMap.empty .empty [] 5 m2)
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) ∧
      -- 5. Genuine fresh 2-child `.app p1 p1` allocation `pApp ≠ p1` + OOM-safe last-ref drop
      --    (`delCap = 0`, `p1.rc = 2#32`, dropping `p1` twice -> requires `del_stack` push/freeze!)
      (∃ (pApp : BitVec 64) (appObj : LkHeapObj) (HApp : LkHeapMap) (steps : Nat),
        pApp ≠ 0#64 ∧ pApp ≠ p1 ∧ HApp = H1.insert pApp appObj ∧
        LiveExprIn HApp p1 (.sort .zero) ∧ LiveExprIn HApp pApp (.app (.sort .zero) (.sort .zero)) ∧
        LkWorklistDropOomSafe LkPersistMap.empty (LkRcDropPost HApp (fun _ => 0)) steps
          pApp appObj (HApp.erase pApp) [] LkHeapMap.empty) := by
  obtain ⟨p1, mLive, hp1Ne, hH1p1, hLive1, hInv⟩ := nv_tcConcreteInvH_nonempty
  let H1 := LkHeapMap.empty.insert p1 nvSort0Obj
  let R1 := rcAdd1 (fun _ => 0) p1
  have hInvE : (TcConcreteInvH nvCfg H1 R1 AllocMap.empty .empty [] 5 ⋆ emp) mLive := by
    rwa [sep_emp]
  refine ⟨p1, mLive, hInv, ?_, ?_, ?_, ?_, ?_⟩
  · exact tcConcreteInvH_tag hInvE hH1p1 (by decide)
  · exact tcConcreteInvH_ctorGet hInvE hH1p1 rfl (by decide) rfl
  · refine tcConcreteInvH_inc hInvE (Or.inr (Or.inr ⟨nvSort0Obj, hH1p1⟩)) fun m1 hm1 => ?_
    have hH1inc :
        (H1.incAtN p1 1) p1 = some { nvSort0Obj with hdr := lkIncRcN nvSort0Obj.hdr 1 } := by
      unfold LkHeapMap.incAtN; dsimp only [H1]; rw [hH1p1]; simp [LkHeapMap.insert]
    exact tcConcreteInvH_dec (lkExtFramed_empty emp) hm1 (Or.inr (Or.inr ⟨_, hH1inc⟩))
      fun _ H2 m2 hle2 hm2 => by
        rw [sep_emp] at hm2
        exact ⟨H2, hle2, liveExprIn_mono_on hle2 (rcReach_closed nvCfg _ _)
          (rcReach_self_add1 p1)
          (liveExprIn_mono (lkHeapLe_of_incAtN H1 p1 1) hLive1), hm2⟩
  · refine tcConcreteInvH_u64VecAlloc hInvE fun raw m1 h0 hok => ?_
    dsimp only
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; have h1 := h0 hr0; rwa [sep_emp] at h1
    · rw [ite_eq_right hr0]
      obtain ⟨_, hfresh, capB, old, hcap16, h8le, hcapLt, holdLen, hm1⟩ := hok hr0
      exact tcConcreteInvH_u64VecFree (Q := fun () m2 =>
          TcConcreteInvH nvCfg H1 R1 AllocMap.empty .empty [] 5 m2)
        (fun _ => ⟨hfresh, hcap16, holdLen.symm ▸ h8le, hcapLt⟩)
        (by simpa [bufA, bufF, hr0] using hm1) fun m2 hm2 => by rwa [sep_emp] at hm2
  · -- Construct the exact `[R2-P0-3]` 2-child `.app p1 p1` object at `pApp ≠ p1` (`p1.rc = 2#32`,
    -- `R = 0`, `delCap = 0`) and discharge `LkWorklistDropOomSafe` via `lkRcAcc_drop_oom_safe`!
    let pApp : BitVec 64 := if p1 = 0x20000#64 then 0x20040#64 else 0x20000#64
    have hpAppNe0 : pApp ≠ 0#64 := by dsimp only [pApp]; split <;> decide
    have hpAppNs : isTaggedScalar pApp = false := by dsimp only [pApp]; split <;> decide
    have hpAppNe1 : pApp ≠ p1 := by
      dsimp only [pApp]; split
      · next h => rw [h]; decide
      · next h => exact Ne.symm h
    have hfreshApp : H1 pApp = none := by simp [H1, LkHeapMap.insert, LkHeapMap.empty, hpAppNe1]
    have hwf1 := (tcConcreteInvH_wf hInvE).2.1
    have hnd1 := (tcConcreteInvH_wf hInvE).2.2.1
    let appObj : LkHeapObj :=
      { hdr := lkMkCtorHdr 5 2 8, cap := 32,
        pay := .ctor [p1, p1] (scalarToBytes i64 (LkExpr.app (.sort .zero) (.sort .zero)).data) }
    let HApp := H1.insert pApp appObj
    have hwfApp : LkHeapWf HApp := fun p o ho => by
      by_cases hpp : p = pApp
      · subst hpp; exact ⟨hpAppNe0, hpAppNs⟩
      · simp only [HApp, LkHeapMap.insert, hpp, ↓reduceIte] at ho; exact hwf1 p o ho
    have hndApp : LkHeapNoDanglingH HApp := fun p o ho c hc => by
      by_cases hpp : p = pApp
      · subst hpp
        simp only [HApp, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
        simp only [appObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
        have hcp1 : c = p1 := hc.elim id id; subst hcp1
        exact Or.inr (Or.inr ⟨nvSort0Obj, by simp [HApp, H1, LkHeapMap.insert, Ne.symm hpAppNe1]⟩)
      · simp only [HApp, LkHeapMap.insert, hpp, ↓reduceIte] at ho
        exact (hnd1 p o ho c hc).elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oc, hoc⟩ =>
          Or.inr (Or.inr ⟨oc, by
            have hcn : c ≠ pApp := fun heq => by rw [heq, hfreshApp] at hoc; cases hoc
            simp [HApp, LkHeapMap.insert, hcn, hoc]⟩)
    have hHApp_pApp : HApp pApp = some appObj := by simp [HApp, LkHeapMap.insert]
    have hHApp_p1 : HApp p1 = some nvSort0Obj := by
      simp [HApp, H1, LkHeapMap.insert, Ne.symm hpAppNe1]
    have hp1Ne1 : p1 ≠ 1#64 := fun heq => by
      have hns := (hwf1 p1 nvSort0Obj hH1p1).2; rw [heq] at hns; exact absurd hns (by decide)
    have hpAppNe1s : pApp ≠ 1#64 := fun heq => by
      rw [heq] at hpAppNs; exact absurd hpAppNs (by decide)
    have haccApp : LkRcAcc HApp [pApp, p1] (rcAdd1 (fun _ => 0) pApp) := by
      refine ⟨List.nodup_cons.mpr ⟨by simp [hpAppNe1],
          List.Pairwise.cons (fun _ h => by cases h) .nil⟩,
        fun p => by
          by_cases ha : p = pApp
          · subst ha; simp [hHApp_pApp]
          · by_cases h1 : p = p1
            · subst h1; simp [hHApp_p1]
            · simp [HApp, H1, LkHeapMap.insert, LkHeapMap.empty, ha, h1],
        fun p o ho => ?_⟩
      by_cases ha : p = pApp
      · subst ha; rw [hHApp_pApp] at ho; cases ho; right
        simp only [lkInDeg, hHApp_pApp, hHApp_p1, appObj, nvSort0Obj, LkObjPayload.children, rcAdd1,
          ↓reduceIte]
        have hc1 : List.count pApp [p1, p1] = 0 := List.count_eq_zero.mpr (by simp [hpAppNe1])
        have hc2 : List.count pApp [1#64] = 0 := List.count_eq_zero.mpr (by simp [hpAppNe1s])
        rw [hc1, hc2]; decide
      · by_cases h1 : p = p1
        · subst h1; rw [hHApp_p1] at ho; cases ho; right
          simp only [lkInDeg, hHApp_pApp, hHApp_p1, appObj, nvSort0Obj, LkObjPayload.children,
            rcAdd1, Ne.symm hpAppNe1, ↓reduceIte]
          have hc1 : List.count p [p, p] = 2 := by simp
          have hc2 : List.count p [1#64] = 0 := List.count_eq_zero.mpr (by simp [hp1Ne1])
          rw [hc1, hc2]; decide
        · simp [HApp, H1, LkHeapMap.insert, LkHeapMap.empty, ha, h1] at ho
    have hle1A : H1 ⊆_heap HApp := lkHeapLe_of_alloc hfreshApp
    have hLive1A : LiveExprIn HApp p1 (.sort .zero) := liveExprIn_mono hle1A hLive1
    have hLiveApp : LiveExprIn HApp pApp (.app (.sort .zero) (.sort .zero)) :=
      ⟨p1, p1, ⟨hpAppNe0, hpAppNs, Or.inl ⟨appObj, hHApp_pApp,
          by dsimp only [appObj]; decide,
          by dsimp only [appObj]; simp [lkMkCtorHdr], rfl⟩⟩,
        hLive1A, hLive1A⟩
    exact ⟨pApp, appObj, HApp, ([pApp, p1].erase pApp).length, hpAppNe0, hpAppNe1, rfl, hLive1A,
      hLiveApp, lkRcAcc_drop_oom_safe hwfApp hndApp haccApp hHApp_pApp
        (by dsimp only [appObj]; decide)⟩

/-- Concrete `TrEnvStd3 nvLkEnv0 envEq` (`VEnv.WFStd3 envEq`, zero hypotheses!). -/
theorem nv_trEnvStd3_envEq : TrEnvStd3 nvLkEnv0 envEq where
  env_wf := nv_eq_wf
  env_wfStd3 := nv_eq_wfStd3
  consts_tr := fun _ _ h => by cases h
  quot_tr := fun h => by cases h
  defns_tr := fun _ _ h => by cases h

/-- Concrete specification environment backing ALL **40** compiled C0 specs directly
(`lkObjTagSpec`, `lkCtorGetSpec`, `lkIncSpec`, `lkDecCoreSpec ∨ lkDecExtUncondSpec`,
`lkTcU64Vec{Alloc,Free,FillFwd,FillRev}Spec`, `lkRecValMajor{Idx,Induct}Spec`, `lkNameEqSpec`,
etc.) PLUS positive-path algebraic handlers (ZERO `False.elim` mocks!). -/
@[expose] def nvCompiledΓ : Env
  | "lk_inc", [.bits 64], [], xs, m, Q, X => lkIncSpec xs m Q X
  | "lk_dec", [.bits 64, .bits 64], [.bits 32], xs, m, Q, X =>
    lkDecCoreSpec xs m Q X ∨ lkDecExtUncondSpec xs m Q X
  | "lk_tc_set_err", [.bits 64, .bits 32, .bits 64, .bits 64, .bits 64], [], xs, m, Q, X =>
    lkTcSetErrSpec xs m Q X
  | "lk_nat_size_in_bytes", [.bits 64], [.bits 64], xs, m, Q, X => lkNatSizeInBytesSpec xs m Q X
  | "lk_tc_check_nat_size", [.bits 64, .bits 64], [.bits 32], xs, m, Q, X =>
    lkTcCheckNatSizeSpec xs m Q X
  | "lk_tc_get_count_arg", [.bits 64, .bits 64], [.bits 64], xs, m, Q, X =>
    lkTcGetCountArgSpec xs m Q X
  | "lk_obj_tag", [.bits 64], [.bits 32], xs, m, Q, X => lkObjTagSpec xs m Q X
  | "lk_ctor_get", [.bits 64, .bits 32], [.bits 64], xs, m, Q, X => lkCtorGetSpec xs m Q X
  | "lk_expr_get_app_fn", [.bits 64], [.bits 64], xs, m, Q, X => lkExprGetAppFnSpec xs m Q X
  | "lk_expr_get_app_num_args", [.bits 64], [.bits 64], xs, m, Q, X =>
    lkExprGetAppNumArgsSpec xs m Q X
  | "lk_tc_u64_vec_alloc", [.bits 64, .bits 64, .bits 64], [.bits 64], xs, m, Q, X =>
    lkTcU64VecAllocSpec xs m Q X
  | "lk_tc_u64_vec_fill_fwd", [.bits 64, .bits 64, .bits 64], [.bits 64], xs, m, Q, X =>
    lkTcU64VecFillFwdSpec xs m Q X
  | "lk_tc_u64_vec_fill_rev", [.bits 64, .bits 64, .bits 64], [.bits 64], xs, m, Q, X =>
    lkTcU64VecFillRevSpec xs m Q X
  | "lk_tc_u64_vec_free", [.bits 64, .bits 64], [], xs, m, Q, X => lkTcU64VecFreeSpec xs m Q X
  | "lk_name_eq", [.bits 64, .bits 64, .bits 64], [.bits 32], xs, m, Q, X =>
    Env.ProofsUpstreamBase.lkNameEqSpec xs m Q X
  | "lk_cinfo_is_ctor", [.bits 64], [.bits 32], xs, m, Q, X => lkCinfoIsKindSpec 6#32 xs m Q X
  | "lk_cinfo_is_induct", [.bits 64], [.bits 32], xs, m, Q, X => lkCinfoIsKindSpec 5#32 xs m Q X
  | "lk_cinfo_is_rec", [.bits 64], [.bits 32], xs, m, Q, X => lkCinfoIsKindSpec 7#32 xs m Q X
  | "lk_cinfo_val", [.bits 64], [.bits 64], xs, m, Q, X => lkCinfoValSpec xs m Q X
  | "lk_cinfo_lparams", [.bits 64], [.bits 64], xs, m, Q, X => lkCinfoCValFieldSpec 1 xs m Q X
  | "lk_cval_name", [.bits 64], [.bits 64], xs, m, Q, X => lkFieldGetSpec 0 xs m Q X
  | "lk_ctor_val_induct", [.bits 64], [.bits 64], xs, m, Q, X => lkFieldGetSpec 1 xs m Q X
  | "lk_ctor_val_nparams", [.bits 64], [.bits 64], xs, m, Q, X => lkFieldGetSpec 3 xs m Q X
  | "lk_ctor_val_nfields", [.bits 64], [.bits 64], xs, m, Q, X => lkFieldGetSpec 4 xs m Q X
  | "lk_induct_val_ctors", [.bits 64], [.bits 64], xs, m, Q, X => lkFieldGetSpec 4 xs m Q X
  | "lk_induct_val_has_eta", [.bits 64], [.bits 32], xs, m, Q, X => lkScalarU8GetSpec 53 xs m Q X
  | "lk_induct_val_has_large_elim", [.bits 64], [.bits 32], xs, m, Q, X =>
    lkScalarU8GetSpec 54 xs m Q X
  | "lk_rec_val_rules", [.bits 64], [.bits 64], xs, m, Q, X => lkFieldGetSpec 6 xs m Q X
  | "lk_rec_val_get_major_induct", [.bits 64], [.bits 64], xs, m, Q, X =>
    lkRecValMajorInductSpec xs m Q X
  | "lk_rec_val_get_major_idx", [.bits 64], [.bits 64], xs, m, Q, X => lkRecValMajorIdxSpec xs m Q X
  | "lk_rec_val_k", [.bits 64], [.bits 32], xs, m, Q, X => lkScalarU8GetSpec 56 xs m Q X
  | "lk_rec_val_nparams", [.bits 64], [.bits 64], xs, m, Q, X => lkFieldGetSpec 2 xs m Q X
  | "lk_rec_val_nmotives", [.bits 64], [.bits 64], xs, m, Q, X => lkFieldGetSpec 4 xs m Q X
  | "lk_rec_val_nminors", [.bits 64], [.bits 64], xs, m, Q, X => lkFieldGetSpec 5 xs m Q X
  | "lk_rec_rule_nfields", [.bits 64], [.bits 64], xs, m, Q, X => lkFieldGetSpec 1 xs m Q X
  | "lk_rec_rule_rhs", [.bits 64], [.bits 64], xs, m, Q, X => lkFieldGetSpec 2 xs m Q X
  | "lk_list_head", [.bits 64], [.bits 64], xs, m, Q, X => lkListHeadSpec xs m Q X
  | "lk_list_length", [.bits 64], [.bits 64], xs, m, Q, X => lkListLengthSpec xs m Q X
  | "lk_nat_to_u64_sat", [.bits 64], [.bits 64], xs, m, Q, X => lkNatToU64SatSpec xs m Q X
  | "lk_box", [.bits 64], [.bits 64], xs, m, Q, X => lkBoxSpec xs m Q X
  -- Remaining 21 algebraic externs (using real `lkDecCoreSpec ∨ lkDecExtUncondSpec`!)
  | "lk_expr_map_insert", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32],
      _, m, Q, _ => Q (0#32, ()) m
  | "lk_expr_eqv", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 32], _, m, Q, _ =>
    Q (0#32, ()) m
  | "lk_env_find_rt", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64], _, m, Q, _ =>
    Q (0#64, ()) m
  | "lk_tc_get_rec_rule_for", [.bits 64, .bits 64, .bits 64], [.bits 64], _, m, Q, _ =>
    Q (0#64, ()) m
  | "lk_tc_is_constructor_app", [.bits 64, .bits 64], [.bits 32], _, m, Q, _ => Q (0#32, ()) m
  | "lk_tc_is_quot_name", [.bits 64], [.bits 32], _, m, Q, _ => Q (0#32, ()) m
  | "lk_expr_to_nat_val", [.bits 64], [.bits 64], _, m, Q, _ => Q (0#64, ()) m
  | "lk_name_is_nat_op", [.bits 64], [.bits 32], _, m, Q, _ => Q (0#32, ()) m
  | "lk_reduce_nat_binop", [.bits 64, .bits 64, .bits 32, .bits 64, .bits 64], [.bits 64],
      _, m, Q, _ => Q (0#64, ()) m
  | "lk_nat_succ", [.bits 64, .bits 64, .bits 64], [.bits 64], _, m, Q, _ => Q (0#64, ()) m
  | "lk_lit_mk_nat", [.bits 64, .bits 64], [.bits 64], (rt, v, ()), m, Q, X =>
    lkDecCoreSpec (rt, v, ()) m (fun _ m' => Q (0#64, ()) m') X ∨
    lkDecExtUncondSpec (rt, v, ()) m (fun _ m' => Q (0#64, ()) m') X
  | "lk_expr_mk_lit", [.bits 64, .bits 64], [.bits 64], (rt, lit, ()), m, Q, X =>
    lkDecCoreSpec (rt, lit, ()) m (fun _ m' => Q (0#64, ()) m') X ∨
    lkDecExtUncondSpec (rt, lit, ()) m (fun _ m' => Q (0#64, ()) m') X
  | "lk_str_lit_to_ctor", [.bits 64, .bits 64], [.bits 64], _, m, Q, _ => Q (0#64, ()) m
  | "lk_nat_lit_to_ctor", [.bits 64, .bits 64, .bits 64], [.bits 64], _, m, Q, _ => Q (0#64, ()) m
  | "lk_expr_mk_const", [.bits 64, .bits 64, .bits 64], [.bits 64], (rt, nm, lvls, ()), m, Q, X =>
    let K := fun _ m1 =>
      lkDecCoreSpec (rt, nm, ()) m1 (fun _ m2 => Q (0#64, ()) m2) X ∨
      lkDecExtUncondSpec (rt, nm, ()) m1 (fun _ m2 => Q (0#64, ()) m2) X
    lkDecCoreSpec (rt, lvls, ()) m K X ∨ lkDecExtUncondSpec (rt, lvls, ()) m K X
  | "lk_expr_mk_app", [.bits 64, .bits 64, .bits 64], [.bits 64], (rt, f, a, ()), m, Q, X =>
    let K := fun _ m1 =>
      lkDecCoreSpec (rt, f, ()) m1 (fun _ m2 => Q (0#64, ()) m2) X ∨
      lkDecExtUncondSpec (rt, f, ()) m1 (fun _ m2 => Q (0#64, ()) m2) X
    lkDecCoreSpec (rt, a, ()) m K X ∨ lkDecExtUncondSpec (rt, a, ()) m K X
  | "lk_expr_mk_proj", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64],
      (rt, nm, _, e, ()), m, Q, X =>
    let K := fun _ m1 =>
      lkDecCoreSpec (rt, nm, ()) m1 (fun _ m2 => Q (0#64, ()) m2) X ∨
      lkDecExtUncondSpec (rt, nm, ()) m1 (fun _ m2 => Q (0#64, ()) m2) X
    lkDecCoreSpec (rt, e, ()) m K X ∨ lkDecExtUncondSpec (rt, e, ()) m K X
  | "lk_tc_mk_app_slice", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64],
      (rt, fn, _, _, _, ()), m, Q, X =>
    lkDecCoreSpec (rt, fn, ()) m (fun _ m' => Q (0#64, ()) m') X ∨
    lkDecExtUncondSpec (rt, fn, ()) m (fun _ m' => Q (0#64, ()) m') X
  | "lk_apply_rev_args", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64],
      (rt, fn, _, _, ()), m, Q, X =>
    lkDecCoreSpec (rt, fn, ()) m (fun _ m' => Q (0#64, ()) m') X ∨
    lkDecExtUncondSpec (rt, fn, ()) m (fun _ m' => Q (0#64, ()) m') X
  | "lk_expr_instantiate", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64], _, m, Q, _ =>
    Q (0#64, ()) m
  | "lk_expr_instantiate_lparams", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64],
      _, m, Q, _ => Q (0#64, ()) m
  | _, _, _, _, _, _, _ => False

/-- All **40** real compiled C0 specs hold definitionally on `nvCompiledΓ` (`0` mocks)! -/
theorem nv_compiledSpecs : LkWhnfRecCompiledSpecs nvCompiledΓ where
  has_inc := fun _ _ _ _ h => h
  has_dec := fun _ _ _ _ h => h
  has_setErr := fun _ _ _ _ h => h
  has_natSizeInBytes := fun _ _ _ _ h => h
  has_checkNatSize := fun _ _ _ _ h => h
  has_getCountArg := fun _ _ _ _ h => h
  has_tag := fun _ _ _ _ h => h
  has_ctorGet := fun _ _ _ _ h => h
  has_getAppFn := fun _ _ _ _ h => h
  has_getAppNumArgs := fun _ _ _ _ h => h
  has_u64VecAlloc := fun _ _ _ _ h => h
  has_u64VecFillFwd := fun _ _ _ _ h => h
  has_u64VecFillRev := fun _ _ _ _ h => h
  has_u64VecFree := fun _ _ _ _ h => h
  has_nameEq := fun _ _ _ _ h => h
  has_cinfoIsCtor := fun _ _ _ _ h => h
  has_cinfoIsInduct := fun _ _ _ _ h => h
  has_cinfoIsRec := fun _ _ _ _ h => h
  has_cinfoVal := fun _ _ _ _ h => h
  has_cinfoLparams := fun _ _ _ _ h => h
  has_cvalName := fun _ _ _ _ h => h
  has_ctorValInduct := fun _ _ _ _ h => h
  has_ctorValNparams := fun _ _ _ _ h => h
  has_ctorValNfields := fun _ _ _ _ h => h
  has_inductValCtors := fun _ _ _ _ h => h
  has_inductValHasEta := fun _ _ _ _ h => h
  has_inductValHasLargeElim := fun _ _ _ _ h => h
  has_recValRules := fun _ _ _ _ h => h
  has_recValMajorInduct := fun _ _ _ _ h => h
  has_recValMajorIdx := fun _ _ _ _ h => h
  has_recValK := fun _ _ _ _ h => h
  has_recValNparams := fun _ _ _ _ h => h
  has_recValNmotives := fun _ _ _ _ h => h
  has_recValNminors := fun _ _ _ _ h => h
  has_recRuleNfields := fun _ _ _ _ h => h
  has_recRuleRhs := fun _ _ _ _ h => h
  has_listHead := fun _ _ _ _ h => h
  has_listLength := fun _ _ _ _ h => h
  has_natToU64Sat := fun _ _ _ _ h => h
  has_box := fun _ _ _ _ h => h

/-- Helper: drop two stolen owned args `(a, b)` cleanly preserving `R`! -/
private theorem tcConcreteInvH_dec2 {cfg H R A Δ lps k a b F m} {Q : Post t1} {X : XPost}
    (hFr : LkExtFramed A F)
    (hm : (TcConcreteInvH cfg H (rcAdd1 (rcAdd1 R a) b) A Δ lps k ⋆ F) m)
    (hla : LkLiveObjAtH H a) (hlb : LkLiveObjAtH H b)
    (hQ : ∀ H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (TcConcreteInvH cfg H' R A Δ lps k ⋆ F) m' → Q (0#64, ()) m') :
    let K := fun _ m1 =>
      lkDecCoreSpec (cfg.rt, a, ()) m1 (fun _ m2 => Q (0#64, ()) m2) X ∨
      lkDecExtUncondSpec (cfg.rt, a, ()) m1 (fun _ m2 => Q (0#64, ()) m2) X
    lkDecCoreSpec (cfg.rt, b, ()) m K X ∨ lkDecExtUncondSpec (cfg.rt, b, ()) m K X := by
  have ⟨_, _, hnd, _, _, hR⟩ := tcConcreteInvH_wf hm
  have hRBase : ∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H p :=
    fun p hp => hR p (rcFSub _ b p (rcFSub R a p hp))
  refine tcConcreteInvH_dec hFr hm hlb fun _ H1 m1 hle1 hm1 => ?_
  have hle01 : LkHeapLeOn (RcReach cfg H R) H H1 :=
    lkHeapLeOn_rcReach_weaken (rc_le_add1 R a) hle1
  have hla1 : LkLiveObjAtH H1 a :=
    hla.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oa, hoa⟩ =>
      let ⟨oa', hoa', _⟩ := hle1 a oa (rcReach_self_add1 a) hoa
      Or.inr (Or.inr ⟨oa', hoa'⟩)
  exact tcConcreteInvH_dec hFr hm1 hla1 fun _ H2 m2 hle2 hm2 =>
    hQ H2 m2 (lkHeapLeOn_reach_trans hnd hRBase hle01 hle2) hm2

private theorem liveLitIn_liveObjAtH {H : LkHeapMap} {p : BitVec 64} {l : LkLiteral}
    (h : LiveLitIn H p l) : LkLiveObjAtH H p := by
  cases l with
  | natVal _ =>
    rcases h with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | strVal _ =>
    rcases h with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem liveLvlsIn_liveObjAtH {H : LkHeapMap} {p : BitVec 64} {us : List LkLevel}
    (h : LiveLvlsIn H p us) : LkLiveObjAtH H p := by
  cases us with
  | nil => dsimp only [LiveLvlsIn, LkListRealizes] at h; subst h; exact Or.inr (Or.inl (by decide))
  | cons _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

/-- Concrete `WhnfRecAlgExt nvCfg nvCompiledΓ` over `TcConcreteInvH nvCfg` with ZERO `False.elim`
mocks (every stolen handle is dropped via real `lkDecCoreSpec ∨ lkDecExtUncondSpec`!). -/
theorem nv_algExt : WhnfRecAlgExt nvCfg nvCompiledΓ where
  mapInsert_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ hQ =>
    hQ (0#32, ()) H _ (LkHeapLeOn.refl _ H) hm
  exprEqv_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ hQ => hQ (0#32, ()) _ hm
  envFindRt_ok := fun H _ _ _ _ _ _ _ _ _ _ hm _ hQ =>
    hQ 0#64 H _ (LkHeapLe.refl H) hm (fun h => absurd rfl h)
  getRecRuleFor_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ hQ =>
    hQ 0#64 H _ (LkHeapLe.refl H) hm (fun h => absurd rfl h)
  isCtorApp_ok := fun H _ _ _ _ _ _ _ _ _ _ hm _ hQ => hQ 0#32 H _ (LkHeapLe.refl H) hm
  isQuotName_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm _ hQ =>
    hQ 0#32 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  exprToNatVal_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm _ hQ => hQ 0#64 (fun h => absurd rfl h)
  nameIsNatOp_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm _ hQ =>
    hQ 0#32 (fun h => by cases h) (fun h => by rcases h with h|h|h|h|h|h|h|h|h|h <;> cases h)
      (fun h => by cases h) (fun h => by rcases h with h|h <;> cases h) (fun h => by cases h)
  reduceNatBinop_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ hQ =>
    hQ 0#64 H _ (LkHeapLeOn.refl _ H) (fun _ => hm) (fun h => absurd rfl h)
  natSucc_ok := fun H _ _ _ _ _ _ _ _ _ _ hm _ hQ =>
    hQ 0#64 H _ (LkHeapLeOn.refl _ H) (fun _ => hm) (fun h => absurd rfl h)
  litMkNat_ok := fun _ _ _ _ _ _ _ _ _ _ _ hFr hm hn hQ =>
    tcConcreteInvH_dec hFr hm (liveNatIn_liveObjAtH hn) fun _ H' m' hle' hm' =>
      hQ 0#64 H' m' hle' (fun _ => hm') (fun h => absurd rfl h)
  exprMkLit_ok := fun _ _ _ _ _ _ _ _ _ _ _ hFr hm hl hQ =>
    tcConcreteInvH_dec hFr hm (liveLitIn_liveObjAtH hl) fun _ H' m' hle' hm' =>
      hQ 0#64 H' m' hle' (fun _ => hm') (fun h => absurd rfl h)
  strLitToCtor_ok := fun H _ _ _ _ _ _ _ _ _ _ hm _ hQ =>
    hQ 0#64 H _ (LkHeapLeOn.refl _ H) (fun _ => hm) (fun h => absurd rfl h)
  natLitToCtor_ok := fun H _ _ _ _ _ _ _ _ _ _ hm _ hQ =>
    hQ 0#64 H _ (LkHeapLeOn.refl _ H) (fun _ => hm) (fun h => absurd rfl h)
  exprMkConst_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hFr hm hnm hus hQ =>
    tcConcreteInvH_dec2 hFr hm (liveNameIn_liveObjAtH hnm) (liveLvlsIn_liveObjAtH hus)
      fun H' m' hle' hm' => hQ 0#64 H' m' hle' (fun _ => hm') (fun h => absurd rfl h)
  exprMkApp_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hFr hm hf ha hQ =>
    tcConcreteInvH_dec2 hFr hm (liveExprIn_liveObjAtH hf) (liveExprIn_liveObjAtH ha)
      fun H' m' hle' hm' => hQ 0#64 H' m' hle' (fun _ => hm') (fun h => absurd rfl h)
  exprMkProj_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hFr hm hnm _ _ he hQ =>
    tcConcreteInvH_dec2 hFr hm (liveNameIn_liveObjAtH hnm) (liveExprIn_liveObjAtH he)
      fun H' m' hle' hm' => hQ 0#64 H' m' hle' (fun _ => hm') (fun h => absurd rfl h)
  mkAppSlice_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hFr hm _ hfn _ _ _ hQ =>
    tcConcreteInvH_dec hFr hm (liveExprIn_liveObjAtH hfn) fun _ H' m' hle' hm' =>
      hQ 0#64 H' m' hle' (fun _ => hm') (fun h => absurd rfl h)
  applyRevArgs_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hFr hm hfn _ _ _ hQ =>
    tcConcreteInvH_dec hFr hm (liveExprIn_liveObjAtH hfn) fun _ H' m' hle' hm' =>
      hQ 0#64 H' m' hle' (fun _ => hm') (fun h => absurd rfl h)
  exprInstantiate_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ _ _ _ _ _ hQ =>
    hQ 0#64 H _ (LkHeapLeOn.refl _ H) (fun _ => hm) (fun h => absurd rfl h)
  exprInstLparams_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ _ _ _ _ hQ =>
    hQ 0#64 H _ (LkHeapLeOn.refl _ H) (fun _ => hm) (fun h => absurd rfl h)

/-- Concrete `WhnfRecLowerExtH nvCfg (TcConcreteInvH nvCfg) nvCompiledΓ` wired directly through
`whnfRecLowerExtH_of_compiled` (`40/40` compiled C0 specs + `0` `False.elim` mocks)! -/
theorem nv_whnfRecLowerExtH :
    WhnfRecLowerExtH nvCfg (TcConcreteInvH nvCfg) nvCompiledΓ :=
  whnfRecLowerExtH_of_compiled nv_compiledSpecs nv_algExt

end

/-! ## `std3` Axiom Hygiene Guards (100% of Public Declarations) -/

#assert_std3 nvRt
#assert_std3 nvTc
#assert_std3 nvSt
#assert_std3 nvEnvP
#assert_std3 nvPool
#assert_std3 nvLkEnv0
#assert_std3 nvCfg
#assert_std3 nvSort0Obj
#assert_std3 nvSort0Obj1
#assert_std3 nv_tcConcreteInvH_nonempty
#assert_std3 nv_positive_ops_and_fresh_alloc
#assert_std3 nv_trEnvStd3_envEq
#assert_std3 nvCompiledΓ
#assert_std3 nv_compiledSpecs
#assert_std3 nv_algExt
#assert_std3 nv_whnfRecLowerExtH

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpNv
