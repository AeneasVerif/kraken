/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeDec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
public import LeanQbe.T.Examples.LeanKernel.Env.Quot
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Base for Real-C0 `SfAddDeclLeafTotalSafe` Discharge
(`SingleFile/UnivAddDeclLeafTotalSafeBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 base
shard supporting real-C0 total-safety proofs for the 3 `SfAddDeclLeafTotalSafe` leaves
(`lk_expr_check_structural`, `lk_env_update_clean_single`, `lk_env_add_quot`) directly inside
`sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks, `0` `Env.override`):

1. **Layer-1 Sublist Lifters & `sfCanonΓL1_has_hmap_insert_sem`:**
   Lifts `UnivTcCicEnvWpLvlChk.lk_hmap_insert_sem_wp` (`lkHmapInsertSemSpec`, preserving exact
   `live` and `LkHmapStateWf`) into `sfCanonΓL1 lkSfRtLiveMod ro`, plus sublist helpers for
   `lkSfEnvLocalRt_fns`, `lkStd3CleanCache_fns`, and `lkQuot_fns`.
2. **`lkDecodeModel.inv` Read-Only Projection, `LkLeafHmap`, & Realloc/Stack Helpers:**
   - Clean `AllocMap` insert/erase and `MultiHeapInv` region-swap wrappers;
   - `LkLeafHmap`: packaged `LkHashMap` live-buffer invariant (`init` / `get_or` / `insert` /
     `destroy`) over `MultiHeapInv mh regs live` restoring `live0` exactly on destroy;
   - `array64Bytes` & `realloc_bytes_to_array64_prefix`: prefix-preserving stack growth for
     `c0_mheap_realloc` on temporary DFS stacks.
3. **Structural Measures & `Live*In` Field/Header Extractors:**
   - `lkExprWeight : LkExpr → Nat`, `lkLevelWeight : LkLevel → Nat` for strict loop termination;
   - Direct `LkHeapObj` extraction lemmas from `lkDecodeModel.inv` for `LiveExprIn`, `LiveLevelIn`,
     `LiveNameIn`, `LiveLitIn`, `LiveNatIn`, `LiveStrIn`, and `LiveCInfoIn`. -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.HashMap Runtime.RbMap Runtime.Spec Runtime.ProofsLeanObj
open Runtime.ProofsContainers Runtime.ProofsHashMap
open Core.Abstract Core.ExprMap Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Environment Env.Std3CleanCacheC0 Env.WhnfCore Env.C0pp1Prelude Env.Quot Env.Spec
open TypeChecker.LocalCtx
open Kernel FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivTcCicEnvWpLvlChk
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclLeafTotalSafeBase leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1

/-! ## 1. Sublist Lifters into `sfCanonΓL1 lkSfRtLiveMod ro` -/

theorem list_sublist_of_filter_eq_lt {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys :=
  h ▸ List.filter_sublist

theorem lkCoreEnvRt_sub_rtCoreEnv_lt {fsCore fsEnvRt : List Fn}
    (h1 : List.Sublist fsCore lkCoreFullMod.fns)
    (h2 : List.Sublist fsEnvRt lkSfEnvLocalRt_fns) :
    List.Sublist (fsCore ++ fsEnvRt) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have hL : List.Sublist fsCore
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns) :=
    h1.trans ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
  exact (hL.append h2).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _))))))))))

theorem lkStd3Clean_sub_rtCoreEnv_lt {fsCore fsDecl fsEnvCore fsSc : List Fn}
    (h1 : List.Sublist fsCore lkCoreFullMod.fns)
    (h2 : List.Sublist fsDecl lkDecl_fns)
    (h3 : List.Sublist fsEnvCore lkSfEnvLocalCore_fns)
    (h4 : List.Sublist fsSc lkStd3CleanCache_fns) :
    List.Sublist (((fsCore ++ fsDecl) ++ fsEnvCore) ++ fsSc) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have h123 : List.Sublist ((fsCore ++ fsDecl) ++ fsEnvCore)
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns) :=
    ((h1.append h2).append h3).trans (List.sublist_append_left _ _)
  exact (h123.append h4).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))))))

theorem lkQuotAll_sub_rtCoreEnv_lt {fsCore fsDecl fsEnvCore fsEnvRt fsSc fsQ : List Fn}
    (h1 : List.Sublist fsCore lkCoreFullMod.fns)
    (h2 : List.Sublist fsDecl lkDecl_fns)
    (h3 : List.Sublist fsEnvCore lkSfEnvLocalCore_fns)
    (h4 : List.Sublist fsEnvRt lkSfEnvLocalRt_fns)
    (h5 : List.Sublist fsSc lkStd3CleanCache_fns)
    (h6 : List.Sublist fsQ lkQuot_fns) :
    List.Sublist (((((fsCore ++ fsDecl) ++ fsEnvCore) ++ fsEnvRt) ++ fsSc) ++ fsQ)
      lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have hPre : List.Sublist ((((fsCore ++ fsDecl) ++ fsEnvCore) ++ fsEnvRt) ++ fsSc)
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
       lkStd3CleanCache_fns ++ lkWhnfCore_fns ++ lkC0pp1Util_fns ++ lkRbMap_fns ++
       lkSfBufferCore_fns ++ lkExprMap_fns ++ lkLocalCtx_fns) :=
    ((((h1.append h2).append h3).append h4).append h5).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))
  exact (hPre.append h6).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))

/-- Lifts semantic `lk_hmap_insert` (`lkHmapInsertSemSpec`, tracking exact `live'` and
`LkHmapStateWf`) directly into `sfCanonΓL1 lkSfRtLiveMod ro`! -/
theorem sfCanonΓL1_has_hmap_insert_sem (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_hmap_insert" lkHmapInsertSemSpec := by
  have hH : List.Sublist [lk_hash_u64, lk_hmap_rehash, lk_hmap_insert] lkHashMap_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_hash_u64" || f.name == "lk_hmap_rehash" || f.name == "lk_hmap_insert") rfl
  have hCore : List.Sublist [lk_hash_u64, lk_hmap_rehash, lk_hmap_insert] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hH (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_hash_u64, lk_hmap_rehash]) (f := lk_hmap_insert)
    (by simpa using lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_hmap_insert_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_hmap_insert_sem_wp _ (sfCanonΓL1_has_hash_u64 ro hnd)
        (sfCanonΓL1_has_hmap_rehash ro hnd) xs m Q _ hs)

/-! ## 2. `AllocMap` & `LkDecodeZoneData` Utility Lemmas -/

theorem allocMap_erase_insert_self_of_none {A : AllocMap} {p : BitVec 64} {c : Nat}
    (h : A p = none) : AllocMap.erase (AllocMap.insert A p c) p = A := by
  funext q; unfold AllocMap.erase AllocMap.insert
  by_cases hqp : q = p
  · subst hqp; simp [h]
  · simp [hqp]

theorem allocMap_insert_comm_ne {A : AllocMap} {p q : BitVec 64} {cp cq : Nat}
    (hne : p ≠ q) :
    AllocMap.insert (AllocMap.insert A p cp) q cq =
      AllocMap.insert (AllocMap.insert A q cq) p cp := by
  funext k; unfold AllocMap.insert
  by_cases hkq : k = q
  · subst hkq; simp [hne.symm]
  · simp [hkq]

theorem allocMap_erase_insert_comm_ne {A : AllocMap} {p q : BitVec 64} {cq : Nat}
    (hne : p ≠ q) :
    AllocMap.erase (AllocMap.insert A q cq) p =
      AllocMap.insert (AllocMap.erase A p) q cq := by
  funext k; unfold AllocMap.erase AllocMap.insert
  by_cases hkp : k = p
  · subst hkp; simp [hne]
  · by_cases hkq : k = q
    · subst hkq; simp [hne.symm]
    · simp [hkp, hkq]

/-- Re-pack `LkDecodeZoneData` with updated `regs'` when `live` and all other zones
are unchanged. -/
@[expose] def LkDecodeZoneData.withRegs {rt : BitVec 64} {H Hq : LkHeapMap}
    {Q : List (BitVec 64)} {raw : RawMap} {extraObjs : Nat} {popLive : AllocMap}
    (w : LkDecodeZoneData rt H Hq Q raw extraObjs popLive)
    (regs' : List RegionEntry) :
    LkDecodeZoneData rt H Hq Q raw extraObjs popLive :=
  { w with regs := regs' }

/-- Extract a single heap object `o.atPtr p` from `(lkHeapObjsMem H addrs ⋆ F0) m`. -/
theorem lkHeapObjsMem_focus_lt {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o : LkHeapObj} {F0 : Mem 64 → Prop} {m : Mem 64},
      p ∈ addrs → H p = some o → (lkHeapObjsMem H addrs ⋆ F0) m →
      ∃ F : Mem 64 → Prop, (o.atPtr p ⋆ F) m
  | [], _, _, _, _, hp, _, _ => by cases hp
  | a :: as, p, o, F0, m, hp, ho, hm => by
    dsimp only [lkHeapObjsMem] at hm
    rcases List.mem_cons.mp hp with rfl | htl
    · rw [ho] at hm; dsimp only at hm
      exact ⟨lkHeapObjsMem H as ⋆ F0, by framecalc using hm⟩
    · cases hma : H a with
      | none =>
        rw [hma] at hm
        obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp hm
        obtain ⟨_, _, _, _, hFalse, _⟩ := sep_iff.mp hF
        exact False.elim hFalse
      | some oa =>
        rw [hma] at hm; dsimp only at hm
        exact lkHeapObjsMem_focus_lt htl ho (by framecalc using hm)

/-- Extract `∃ F, (o.atPtr p ⋆ F) m` from any `LkDecodeZoneData` heap witness and `H p = some o`. -/
theorem lkDecodeZone_obj_sep {rt p : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {w : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty}
    {o : LkHeapObj} {F0 : Mem 64 → Prop} {m : Mem 64}
    (ho : H p = some o) (hm : (lkHeapObjsMem H w.addrs ⋆ F0) m) :
    ∃ F : Mem 64 → Prop, (o.atPtr p ⋆ F) m :=
  lkHeapObjsMem_focus_lt ((w.domH p).mp ⟨o, ho⟩) ho hm

/-- Extract `∃ F, (o.atPtr p ⋆ F) m` directly from `(lkDecodeModel.inv rt st roots ⋆ R) m`. -/
theorem lkDecodeInv_obj_sep_lt {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {o : LkHeapObj}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) (ho : st.1 p = some o) :
    ∃ F : Mem 64 → Prop, (o.atPtr p ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, hwmem⟩, hR⟩ := sep_iff.mp hm
  have hcomb : (lkHeapObjsMem st.1 w.addrs ⋆
      (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R)) m := by
    have t : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
    dsimp only [LkDecodeZoneData.mem] at t; framecalc using t
  exact lkDecodeZone_obj_sep ho hcomb

/-- Extract `LeanObjHdr.bytesRep.atPtr p o.hdr` from `o.atPtr p ⋆ F`. -/
theorem lkHeapObj_hdr_sep {p : BitVec 64} {o : LkHeapObj} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (o.atPtr p ⋆ F) m) :
    ∃ F', (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ F') m := by
  dsimp only [LkHeapObj.atPtr] at hm
  exact ⟨o.pay.atPtr p o.cap ⋆ F, by framecalc using hm⟩

/-- Extract `cell64 p o.hdr.toWord` from `LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ F`. -/
theorem leanObjHdr_to_cell64 {p : BitVec 64} {hdr : LeanObjHdr} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ F) m) :
    (cell64 p hdr.toWord ⋆ F) m :=
  hm

/-- Extract `cell64 (p + 8#64 + BitVec.ofNat 64 (i * 8)) (objs[i]'hi)` from a `.ctor`
heap object. -/
theorem lkHeapObj_ctor_field_sep {p : BitVec 64} {o : LkHeapObj}
    {objs : List (BitVec 64)} {sc : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (hpay : o.pay = .ctor objs sc) (hm : (o.atPtr p ⋆ F) m)
    (i : Nat) (hi : i < objs.length) :
    ∃ F', (cell64 (p + 8#64 + BitVec.ofNat 64 (i * 8)) (objs[i]'hi) ⋆ F') m := by
  dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm; dsimp only [LkObjPayload.atPtr] at hm
  have ha : (array64 (p + 8#64) objs ⋆
      (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
       region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
         (o.cap - (8 + objs.length * 8 + sc.length)) ⋆ F)) m := by
    framecalc using hm
  have go : ∀ (base : BitVec 64) (xs : List (BitVec 64)) (k : Nat) (hk : k < xs.length)
      {R : Mem 64 → Prop} {mx : Mem 64},
      (array64 base xs ⋆ R) mx →
      ∃ R', (cell64 (base + BitVec.ofNat 64 (k * 8)) (xs[k]'hk) ⋆ R') mx := by
    intro base xs; induction xs generalizing base with
    | nil => intro _ hk; cases hk
    | cons x xs ih =>
      intro k hk R mx hmx; dsimp only [array64] at hmx
      cases k with
      | zero =>
        simp only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero]
        exact ⟨array64 (base + 8#64) xs ⋆ R, by framecalc using hmx⟩
      | succ k' =>
        have hk' : k' < xs.length := by simpa using hk
        have hmx' : (array64 (base + 8#64) xs ⋆ (cell64 base x ⋆ R)) mx := by framecalc using hmx
        obtain ⟨R', hR'⟩ := ih (base + 8#64) k' hk' hmx'
        have haddr : base + 8#64 + BitVec.ofNat 64 (k' * 8) =
            base + BitVec.ofNat 64 ((k' + 1) * 8) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; wnf; omega
        rw [haddr] at hR'
        exact ⟨R', hR'⟩
  exact go (p + 8#64) objs i hi ha

/-- Extract `bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc` from a `.ctor` heap object. -/
theorem lkHeapObj_ctor_scalars_sep {p : BitVec 64} {o : LkHeapObj}
    {objs : List (BitVec 64)} {sc : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (hpay : o.pay = .ctor objs sc) (hm : (o.atPtr p ⋆ F) m) :
    ∃ F', (bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆ F') m := by
  dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm; dsimp only [LkObjPayload.atPtr] at hm
  exact ⟨LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆
    region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
      (o.cap - (8 + objs.length * 8 + sc.length)) ⋆ F,
    by framecalc using hm⟩

/-- Extract `cell64 (p + BitVec.ofNat 64 (8 + objs.length * 8)) v` when `sc = scalarToBytes i64 v`
(for `lk_expr_data` / `lk_level_data`!). -/
theorem lkHeapObj_ctor_u64_data_sep {p : BitVec 64} {o : LkHeapObj}
    {objs : List (BitVec 64)} {v : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hpay : o.pay = .ctor objs (scalarToBytes i64 v)) (hm : (o.atPtr p ⋆ F) m) :
    ∃ F', (cell64 (p + BitVec.ofNat 64 (8 + objs.length * 8)) v ⋆ F') m := by
  obtain ⟨F', hF'⟩ := lkHeapObj_ctor_scalars_sep hpay hm
  exact ⟨F', hF'⟩

theorem bytes_cons_eq_sep {a : BitVec 64} {b : UInt8} {bs : List UInt8}
    (hfit : 1 + bs.length ≤ 2 ^ 64) :
    bytes a (b :: bs) = (cell (t := i8) a (BitVec.ofNat 8 b.toNat) ⋆ bytes (a + 1#64) bs) := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  have hof : Int.ofBytes [b] = b.toNat := by simp [Int.ofBytes]
  have h1 := Int.toBytes_bmod_ofBytes 1 [b] rfl
  rw [hof] at h1
  have hti : (BitVec.ofNat 8 b.toNat).toInt = (b.toNat : Int).bmod (2 ^ (8 * 1)) := by
    rw [BitVec.toInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Int.bmod_def]; omega
  have hb1 :
      Int.toBytes i8.bytes
        (BitVec.setWidth (8 * i8.bytes) (toBits i8 (BitVec.ofNat 8 b.toNat))).toInt =
      [b] := by
    change Int.toBytes 1 (BitVec.ofNat 8 b.toNat).toInt = [b]
    rw [hti]; exact h1
  have happ : Eq (([b] ++ bs).At a) = (Eq (([b] : List UInt8).At a) ⋆ Eq (bs.At (a + 1#64))) :=
    Mem.At_append_sep [b] bs a (by simpa using hfit)
  unfold bytes cell
  rw [hb1]
  exact happ

/-- Extract `cell (t := i8) (p + BitVec.ofNat 64 (8 + objs.length * 8 + k))`
with value `BitVec.ofNat 8 b.toNat` from a `.ctor` heap object's scalar bytes at `k < sc.length`. -/
theorem lkHeapObj_ctor_u8_sep {p : BitVec 64} {o : LkHeapObj}
    {objs : List (BitVec 64)} {sc : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (hpay : o.pay = .ctor objs sc) (hfit : sc.length ≤ 2 ^ 64) (hm : (o.atPtr p ⋆ F) m)
    (k : Nat) (hk : k < sc.length) :
    ∃ F', (cell (t := i8) (p + BitVec.ofNat 64 (8 + objs.length * 8 + k))
      (BitVec.ofNat 8 (sc[k]'hk).toNat) ⋆ F') m := by
  obtain ⟨F', hF'⟩ := lkHeapObj_ctor_scalars_sep hpay hm
  have go : ∀ (base : BitVec 64) (bs : List UInt8) (j : Nat) (hj : j < bs.length)
      {R : Mem 64 → Prop} {mx : Mem 64},
      bs.length ≤ 2 ^ 64 → (bytes base bs ⋆ R) mx →
      ∃ R', (cell (t := i8) (base + BitVec.ofNat 64 j)
        (BitVec.ofNat 8 (bs[j]'hj).toNat) ⋆ R') mx := by
    intro base bs; induction bs generalizing base with
    | nil => intro _ hj; cases hj
    | cons b bs ih =>
      intro j hj R mx hbl hmx
      rw [bytes_cons_eq_sep (by simp at hbl; omega)] at hmx
      cases j with
      | zero =>
        simp only [BitVec.add_zero, List.getElem_cons_zero]
        exact ⟨bytes (base + 1#64) bs ⋆ R, by framecalc using hmx⟩
      | succ j' =>
        have hj' : j' < bs.length := by simpa using hj
        have hmx' : (bytes (base + 1#64) bs ⋆
            (cell (t := i8) base (BitVec.ofNat 8 b.toNat) ⋆ R)) mx := by framecalc using hmx
        obtain ⟨R', hR'⟩ := ih (base + 1#64) j' hj' (by simp at hbl; omega) hmx'
        have haddr : base + 1#64 + BitVec.ofNat 64 j' = base + BitVec.ofNat 64 (j' + 1) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; wnf; omega
        rw [haddr] at hR'
        exact ⟨R', hR'⟩
  obtain ⟨R', hR'⟩ := go (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc k hk hfit hF'
  have haddr : p + BitVec.ofNat 64 (8 + objs.length * 8) + BitVec.ofNat 64 k =
      p + BitVec.ofNat 64 (8 + objs.length * 8 + k) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; wnf; omega
  rw [haddr] at hR'
  exact ⟨R', hR'⟩

/-! ## 3. Packaged Temporary `LkHashMap` (`LkLeafHmap`) & Realloc/Stack Helpers -/

/-- Packaged live `LkHashMap` state for temporary DAG-walk visited maps (`Sem := fun _ _ => True`).
Preserves exact `live0` upon `lk_hmap_destroy`! -/
structure LkLeafHmap (live0 : AllocMap) where
  entries  : BitVec 64
  cap      : BitVec 64
  len      : BitVec 64
  es       : List (BitVec 64 × BitVec 64 × BitVec 64)
  allocCap : Nat
  eqZero   : entries = 0#64 ↔ cap = 0#64
  lenZero  : entries = 0#64 → len = 0#64
  nzWf     : entries ≠ 0#64 →
    es.length = cap.toNat ∧ cap.toNat ≤ 0x08000000 ∧
    len.toNat ≤ cap.toNat ∧ lkHmapCountUsed es ≤ len.toNat ∧
    cap.toNat * 24 ≤ allocCap ∧ allocCap ≤ 2 ^ 64 ∧ live0 entries = none ∧
    (∀ e ∈ es, e.2.2 = 0#64 ∨ e.2.2 = 1#64)

/-- Empty `LkLeafHmap` right after `lk_hmap_init`. -/
@[expose] def LkLeafHmap.empty (live0 : AllocMap) : LkLeafHmap live0 where
  entries := 0#64
  cap := 0#64
  len := 0#64
  es := []
  allocCap := 0
  eqZero := ⟨fun _ => rfl, fun _ => rfl⟩
  lenZero := fun _ => rfl
  nzWf := fun h => absurd rfl h

/-- Exact `AllocMap` obtained by adding the hashmap's entries buffer (if non-null) to `live0`. -/
@[expose] def LkLeafHmap.live {live0 : AllocMap} (s : LkLeafHmap live0) : AllocMap :=
  if s.entries = 0#64 then live0 else AllocMap.insert live0 s.entries s.allocCap

/-- Spatial footprint of `LkLeafHmap` at header pointer `p`. -/
@[expose] def LkLeafHmap.mem {live0 : AllocMap} (p : BitVec 64) (s : LkLeafHmap live0) :
    Mem 64 → Prop :=
  lkHmapHdrMem p s.entries s.cap s.len 0#64 ⋆ lkSlot24BufFoot s.entries s.cap s.es s.allocCap

theorem LkLeafHmap.toStateWf {live0 : AllocMap} (s : LkLeafHmap live0) :
    LkHmapStateWf s.live (fun _ _ => True) s.entries s.cap s.len 0#64 s.es s.allocCap := by
  refine ⟨rfl, s.eqZero, s.lenZero, fun hne => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, _, h8⟩ := s.nzWf hne
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8, fun _ _ _ => trivial⟩
  unfold LkLeafHmap.live; rw [ite_eq_right hne]; exact AllocMap.insert_self live0 _ _

theorem lkSlot24BufFoot_to_region_lt {entries cap : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {ac : Nat} {m : Mem 64}
    (hne : entries ≠ 0#64) (hlen : es.length = cap.toNat) (hcapLe : cap.toNat ≤ 0x08000000)
    (hle : cap.toNat * 24 ≤ ac) (hfit : ac ≤ 2 ^ 64)
    (hm : lkSlot24BufFoot entries cap es ac m) : region entries ac m := by
  unfold lkSlot24BufFoot at hm; rw [ite_eq_right hne] at hm
  have hA : ∀ (base : BitVec 64) (xs : List (BitVec 64 × BitVec 64 × BitVec 64)) (mx : Mem 64),
      xs.length * 24 ≤ 2 ^ 64 → lkSlot24Array base xs mx → region base (xs.length * 24) mx := by
    intro base xs; induction xs generalizing base with
    | nil => intro mx _ hmx; simpa [lkSlot24Array, region_zero] using hmx
    | cons a tl ih =>
      intro mx hlt hmx; unfold lkSlot24Array lkSlot24Cell at hmx
      have h3 : (array64 base [a.1, a.2.1, a.2.2] ⋆ lkSlot24Array (base + 24#64) tl) mx := by
        simp only [array64, sep_emp, BitVec.add_assoc]; framecalc using hmx
      have hR24 := sep_mono (P' := region base 24)
        (fun _ ha => array64_to_region (by simp) ha) h3
      have hRtl := sep_mono_right (Q' := region (base + 24#64) (tl.length * 24))
        (fun _ ht => ih (base + 24#64) _ (by simp at hlt; omega) ht) hR24
      rw [region_merge_eq (a := base) (n1 := 24) (n2 := tl.length * 24)
        (n := (a :: tl).length * 24) (by simp; omega) (by omega)] at hRtl
      exact hRtl
  have h1 := sep_mono (P' := region entries (cap.toNat * 24))
    (fun _ ha => hlen ▸ hA entries es _ (by omega) ha) hm
  rw [region_merge_eq (a := entries) (n1 := cap.toNat * 24) (n2 := ac - cap.toNat * 24)
    (n := ac) (by omega) hfit] at h1
  exact h1

/-- Total-safety step for `lk_hmap_get_or` on `LkLeafHmap`: returns some `v`, `m` unchanged. -/
theorem lkLeafHmap_get_or_step {live0 : AllocMap} {p key dflt : BitVec 64}
    {s : LkLeafHmap live0} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hm : (s.mem p ⋆ R) m)
    (hQ : ∀ v : BitVec 64, Q (v, ()) m) :
    lkHmapGetOrSpec (p, key, dflt, ()) m Q (fun _ _ _ _ => False) := by
  refine ⟨s.entries, s.cap, s.len, 0#64, s.es,
    (if s.entries = 0#64 then emp
     else region (s.entries + BitVec.ofNat 64 (s.cap.toNat * 24))
       (s.allocCap - s.cap.toNat * 24)) ⋆ R,
    fun hc he => by
      obtain ⟨h1, h2, _⟩ := s.nzWf he; exact ⟨h1, by omega⟩, ?_, hQ _⟩
  unfold LkLeafHmap.mem lkSlot24BufFoot at hm
  by_cases he : s.entries = 0#64
  · have hc : s.cap = 0#64 := s.eqZero.mp he
    rw [ite_eq_left he] at hm
    rw [ite_eq_left (Or.inl hc), ite_eq_left he]; framecalc using hm
  · have hc : s.cap ≠ 0#64 := fun h => he (s.eqZero.mpr h)
    rw [ite_eq_right he] at hm
    rw [ite_eq_right (by rintro (h | h); exact hc h; exact he h), ite_eq_right he]
    framecalc using hm

/-- Total-safety step for `lk_hmap_insert` on `LkLeafHmap`. -/
theorem lkLeafHmap_insert_step {live0 : AllocMap} {mh p key val : BitVec 64}
    {regs : List RegionEntry} {s : LkLeafHmap live0} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]}
    (hm : (MultiHeapInv mh regs s.live ⋆ s.mem p ⋆ R) m)
    (hQ : ∀ (ok : BitVec 64) (regs' : List RegionEntry) (s' : LkLeafHmap live0) (m' : Mem 64),
      (MultiHeapInv mh regs' s'.live ⋆ s'.mem p ⋆ R) m' → Q (ok, ()) m') :
    lkHmapInsertSemSpec (mh, p, key, val, ()) m Q (fun _ _ _ _ => False) := by
  refine ⟨regs, s.live, (fun _ _ => True), s.entries, s.cap, s.len, 0#64, s.es, s.allocCap, R,
    s.toStateWf, by unfold LkLeafHmap.mem at hm; framecalc using hm, ?_⟩
  rintro ok m' ⟨regs', live', e', c', l', t', es', ac', _, hliveEq, hwf', hm'⟩
  obtain ⟨ht0, hec', hlz', hnz'⟩ := hwf'
  subst ht0
  have he'None : e' ≠ 0#64 → live0 e' = none := fun hne' => by
    rcases hliveEq with ⟨rfl, _, _⟩ | ⟨_, hnoneS, _⟩
    · exact (s.nzWf hne').2.2.2.2.2.2.1
    · unfold LkLeafHmap.live at hnoneS
      by_cases hs0 : s.entries = 0#64
      · rw [ite_eq_left hs0] at hnoneS; exact hnoneS
      · rw [ite_eq_right hs0] at hnoneS
        by_cases heq : e' = s.entries
        · subst heq; rw [AllocMap.insert_self] at hnoneS; cases hnoneS
        · rwa [AllocMap.insert_ne _ heq] at hnoneS
  let s' : LkLeafHmap live0 :=
    { entries := e', cap := c', len := l', es := es', allocCap := ac',
      eqZero := hec', lenZero := hlz',
      nzWf := fun hne' => by
        obtain ⟨a1, a2, a3, a4, a5, a6, _, a8, _⟩ := hnz' hne'
        exact ⟨a1, a2, a3, a4, a5, a6, he'None hne', a8⟩ }
  have hlive'Eq : live' = s'.live := by
    rcases hliveEq with ⟨rfl, rfl, rfl⟩ | ⟨hne', hnoneS, hEq⟩
    · unfold LkLeafHmap.live; rfl
    · rw [hEq]; unfold LkLeafHmap.live; rw [ite_eq_right hne']
      by_cases hs0 : s.entries = 0#64
      · simp only [hs0, ↓reduceIte]; rfl
      · simp only [hs0, ↓reduceIte]
        unfold LkLeafHmap.live at hnoneS; rw [ite_eq_right hs0] at hnoneS
        have hnePair : e' ≠ s.entries := fun heq => by
          subst heq; rw [AllocMap.insert_self] at hnoneS; cases hnoneS
        have hnoneOld : live0 s.entries = none := (s.nzWf hs0).2.2.2.2.2.2.1
        rw [allocMap_insert_comm_ne hnePair.symm,
          allocMap_erase_insert_self_of_none
            (by rw [AllocMap.insert_ne _ hnePair.symm]; exact hnoneOld)]
  rw [hlive'Eq] at hm'
  exact hQ ok regs' s' m' (by unfold LkLeafHmap.mem; framecalc using hm')

/-- Total-safety step for `lk_hmap_destroy` on `LkLeafHmap`: frees entries buffer (if any) and
restores `live0` EXACTLY! -/
theorem lkLeafHmap_destroy_step {live0 : AllocMap} {mh p : BitVec 64}
    {regs : List RegionEntry} {s : LkLeafHmap live0} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []}
    (hm : (MultiHeapInv mh regs s.live ⋆ s.mem p ⋆ R) m)
    (hQ : ∀ (regs' : List RegionEntry) (m' : Mem 64),
      (MultiHeapInv mh regs' live0 ⋆ lkHmapHdrMem p 0#64 0#64 0#64 0#64 ⋆ R) m' → Q () m') :
    lkHmapDestroySpec (mh, p, ()) m Q (fun _ _ _ _ => False) := by
  refine ⟨regs, s.live, s.entries, s.cap, s.len, 0#64, R, ?_⟩
  by_cases he0 : s.entries = 0#64
  · rw [ite_eq_left he0]
    have hlive0 : s.live = live0 := by unfold LkLeafHmap.live; rw [ite_eq_left he0]
    unfold LkLeafHmap.mem lkSlot24BufFoot at hm; rw [ite_eq_left he0] at hm
    rw [he0] at hm
    refine ⟨by framecalc using hm, fun m' hm' => hQ regs m' (hlive0 ▸ hm')⟩
  · rw [ite_eq_right he0]
    obtain ⟨hlen, hcapLe, _, _, hle, hfit, hnone, _⟩ := s.nzWf he0
    have hliveE : s.live s.entries = some s.allocCap := by
      unfold LkLeafHmap.live; rw [ite_eq_right he0]; exact AllocMap.insert_self live0 _ _
    have hreg : (MultiHeapInv mh regs s.live ⋆ region s.entries s.allocCap ⋆
        lkHmapHdrMem p s.entries s.cap s.len 0#64 ⋆ R) m := by
      unfold LkLeafHmap.mem at hm
      have h1 : (lkSlot24BufFoot s.entries s.cap s.es s.allocCap ⋆
          (MultiHeapInv mh regs s.live ⋆ lkHmapHdrMem p s.entries s.cap s.len 0#64 ⋆ R)) m := by
        framecalc using hm
      have h2 : (region s.entries s.allocCap ⋆
          (MultiHeapInv mh regs s.live ⋆ lkHmapHdrMem p s.entries s.cap s.len 0#64 ⋆ R)) m :=
        sep_mono (fun _ hx => lkSlot24BufFoot_to_region_lt he0 hlen hcapLe hle hfit hx) h1
      framecalc using h2
    refine ⟨s.allocCap, hliveE, hreg, fun regs' m' _ hm' => ?_⟩
    have herase : s.live.erase s.entries = live0 := by
      unfold LkLeafHmap.live; rw [ite_eq_right he0]
      exact allocMap_erase_insert_self_of_none hnone
    rw [herase] at hm'
    exact hQ regs' m' hm'

/-- Lift `LkLeafHmap live0` to `LkLeafHmap (AllocMap.insert live0 p cap)` when `p` is disjoint
from `s.live` (e.g. a freshly allocated temporary stack buffer `sraw`!). -/
@[expose] def LkLeafHmap.liftInsert {live0 : AllocMap} (s : LkLeafHmap live0)
    {p : BitVec 64} {cap : Nat} (hnone : s.live p = none) :
    LkLeafHmap (AllocMap.insert live0 p cap) where
  entries := s.entries
  cap := s.cap
  len := s.len
  es := s.es
  allocCap := s.allocCap
  eqZero := s.eqZero
  lenZero := s.lenZero
  nzWf := fun hne => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := s.nzWf hne
    have hnep : s.entries ≠ p := fun heq => by
      subst heq; unfold LkLeafHmap.live at hnone
      rw [ite_eq_right hne, AllocMap.insert_self] at hnone
      cases hnone
    exact ⟨a1, a2, a3, a4, a5, a6, by rw [AllocMap.insert_ne _ hnep]; exact a7, a8⟩

theorem LkLeafHmap.liftInsert_live {live0 : AllocMap} (s : LkLeafHmap live0)
    {p : BitVec 64} {cap : Nat} (hnone : s.live p = none) :
    (s.liftInsert hnone (cap := cap)).live = AllocMap.insert s.live p cap := by
  unfold LkLeafHmap.live LkLeafHmap.liftInsert
  by_cases he : s.entries = 0#64
  · simp [he]
  · rw [ite_eq_right he, ite_eq_right he]
    have hnep : s.entries ≠ p := fun heq => by
      subst heq; unfold LkLeafHmap.live at hnone
      rw [ite_eq_right he, AllocMap.insert_self] at hnone
      cases hnone
    exact allocMap_insert_comm_ne hnep.symm

/-- Lower `LkLeafHmap (AllocMap.insert live0 p cap)` back to `LkLeafHmap live0`
after freeing `p`. -/
@[expose] def LkLeafHmap.dropInsert {live0 : AllocMap} {p : BitVec 64} {cap : Nat}
    (s : LkLeafHmap (AllocMap.insert live0 p cap)) : LkLeafHmap live0 where
  entries := s.entries
  cap := s.cap
  len := s.len
  es := s.es
  allocCap := s.allocCap
  eqZero := s.eqZero
  lenZero := s.lenZero
  nzWf := fun hne => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := s.nzWf hne
    have hnep : s.entries ≠ p := fun heq => by
      rw [heq, AllocMap.insert_self] at a7; cases a7
    rw [AllocMap.insert_ne _ hnep] at a7
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩

theorem LkLeafHmap.dropInsert_live {live0 : AllocMap} {p : BitVec 64} {cap : Nat}
    (hnone0 : live0 p = none) (s : LkLeafHmap (AllocMap.insert live0 p cap)) :
    s.live.erase p = s.dropInsert.live := by
  unfold LkLeafHmap.live LkLeafHmap.dropInsert
  by_cases he : s.entries = 0#64
  · rw [ite_eq_left he, ite_eq_left he]; exact allocMap_erase_insert_self_of_none hnone0
  · rw [ite_eq_right he, ite_eq_right he]
    have a7 := (s.nzWf he).2.2.2.2.2.2.1
    have hnep : s.entries ≠ p := fun heq => by
      rw [heq, AllocMap.insert_self] at a7; cases a7
    rw [allocMap_erase_insert_comm_ne hnep.symm, allocMap_erase_insert_self_of_none hnone0]

/-- Convert `array64 p vs ⋆ region (p + ofNat (vs.length * 8)) (cap - vs.length * 8)` directly to
`region p cap` (for `c0_mheap_free`!). -/
theorem array64_slack_to_region {p : BitVec 64} {vs : List (BitVec 64)} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hle : vs.length * 8 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (array64 p vs ⋆ region (p + BitVec.ofNat 64 (vs.length * 8)) (cap - vs.length * 8) ⋆
      R) m) :
    (region p cap ⋆ R) m := by
  have hm' : (array64 p vs ⋆
      (region (p + BitVec.ofNat 64 (vs.length * 8)) (cap - vs.length * 8) ⋆ R)) m := by
    framecalc using hm
  have h0 : (region p (vs.length * 8) ⋆
      (region (p + BitVec.ofNat 64 (vs.length * 8)) (cap - vs.length * 8) ⋆ R)) m :=
    sep_mono (fun _ ha => by
      have hr := array64_to_region (a := p) (xs := vs) (by omega) ha
      rwa [Nat.mul_comm] at hr) hm'
  have h1 : ((region p (vs.length * 8) ⋆
      region (p + BitVec.ofNat 64 (vs.length * 8)) (cap - vs.length * 8)) ⋆ R) m := by
    framecalc using h0
  rw [region_merge_eq (a := p) (n1 := vs.length * 8) (n2 := cap - vs.length * 8) (n := cap)
    (by omega) hfit] at h1
  exact h1

/-- Split `region p cap` into `array64 p vs ⋆ region ...` for fresh temp stack allocation. -/
theorem region_split_array64_lt {p : BitVec 64} {n cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n * 8 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ R) m) :
    ∃ vs : List (BitVec 64), vs.length = n ∧
      (array64 p vs ⋆ region (p + BitVec.ofNat 64 (n * 8)) (cap - n * 8) ⋆ R) m := by
  have h1 : (region p (n * 8) ⋆ (region (p + BitVec.ofNat 64 (n * 8)) (cap - n * 8) ⋆ R)) m := by
    rw [← region_merge_eq (a := p) (n1 := n * 8) (n2 := cap - n * 8) (n := cap)
      (by omega) hfit] at hm
    framecalc using hm
  obtain ⟨vs, hlen, h2⟩ := sf_region_split_u64s (by omega) h1
  exact ⟨vs, hlen, by framecalc using h2⟩

/-- Convert `lkHmapHdrMem p e c l t` to `region p 32 ⋆ ...`. -/
theorem lkHmapHdrMem_to_region {p e c l t : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkHmapHdrMem p e c l t ⋆ R) m) : (region p 32 ⋆ R) m := by
  have h4 : (array64 p [e, c, l, t] ⋆ R) m := by
    unfold lkHmapHdrMem at hm; simp only [array64, sep_emp, BitVec.add_assoc]; framecalc using hm
  exact sep_mono (fun _ ha => array64_to_region (by simp) ha) h4

/-- Convert `region p cap` (`32 ≤ cap`) into
`lkHmapHdrMem p e0 c0 l0 t0 ⋆ region (p + 32) (cap - 32)`
for `lk_hmap_init` right after `c0_mheap_malloc(&rt->mh, 32)`. -/
theorem region_split_hmapHdr {p : BitVec 64} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : 32 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ R) m) :
    ∃ e0 c0 l0 t0 : BitVec 64,
      (lkHmapHdrMem p e0 c0 l0 t0 ⋆ region (p + 32#64) (cap - 32) ⋆ R) m := by
  obtain ⟨vs, hlen, h1⟩ := region_split_array64_lt (n := 4) (by omega) hfit hm
  rcases vs with _ | ⟨e0, _ | ⟨c0, _ | ⟨l0, _ | ⟨t0, _ | _⟩⟩⟩⟩ <;> simp at hlen
  refine ⟨e0, c0, l0, t0, ?_⟩
  unfold lkHmapHdrMem; simp only [array64, sep_emp, BitVec.add_assoc] at h1
  framecalc using h1

/-- Merge `lkHmapHdrMem p e c l t ⋆ region (p + 32#64) (cap - 32)` back into `region p cap`. -/
theorem hmapHdr_slack_to_region {p e c l t : BitVec 64} {cap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hle : 32 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (lkHmapHdrMem p e c l t ⋆ region (p + 32#64) (cap - 32) ⋆ R) m) :
    (region p cap ⋆ R) m := by
  have hm' : (lkHmapHdrMem p e c l t ⋆ (region (p + 32#64) (cap - 32) ⋆ R)) m := by
    framecalc using hm
  have h1 : (region p 32 ⋆ (region (p + 32#64) (cap - 32) ⋆ R)) m :=
    lkHmapHdrMem_to_region hm'
  have h2 : ((region p 32 ⋆ region (p + 32#64) (cap - 32)) ⋆ R) m := by framecalc using h1
  rw [region_merge_eq (a := p) (n1 := 32) (n2 := cap - 32) (n := cap) (by omega) hfit] at h2
  exact h2

/-- Convert `array64 p vs` to exact serialized bytes (`bytesN 8 vs`). -/
@[expose] def array64Bytes (vs : List (BitVec 64)) : List UInt8 :=
  bytesN 8 vs

theorem array64Bytes_length (vs : List (BitVec 64)) :
    (array64Bytes vs).length = vs.length * 8 := by
  rw [array64Bytes, bytesN_length, Nat.mul_comm]

theorem array64_eq_bytes {p : BitVec 64} {vs : List (BitVec 64)}
    (hfit : vs.length * 8 ≤ 2 ^ 64) :
    array64 p vs = bytes p (array64Bytes vs) := by
  have hweq : ∀ (a : BitVec 64) (xs : List (BitVec 64)), array64 a xs = word8Array a xs := by
    intro a xs; induction xs generalizing a with
    | nil => rfl
    | cons v xs ih =>
      simp only [array64, word8Array]
      rw [ih (a + 8)]
      have hc : cell64 a v = word8 a v := by
        have h1 := Int.toBytes_bmod_ofBytes 8 (Int.toBytes 8 v.toNat) (Int.toBytes_length 8 v.toNat)
        have hlt := v.isLt
        have hof : Int.ofBytes (Int.toBytes 8 v.toNat) = (v.toNat : Int) := by
          rw [ofBytes_toBytes]; simp only [Int.take]; omega
        rw [hof] at h1
        have hti : v.toInt = (v.toNat : Int).bmod (2 ^ (8 * 8)) := by
          rw [BitVec.toInt, Int.bmod_def]; omega
        have hsc : Int.toBytes 8 v.toInt = Int.toBytes 8 v.toNat := by
          rw [hti]; exact h1
        unfold cell64 word8
        change Eq ((Int.toBytes 8 v.toInt).At a) = Eq ((Int.toBytes 8 v.toNat).At a)
        rw [hsc]
      rw [hc]
  rw [hweq p vs, array64Bytes, word8Array_eq p vs (by omega)]; rfl

theorem array64Bytes_take : ∀ (k : Nat) (vs : List (BitVec 64)),
    (array64Bytes vs).take (k * 8) = array64Bytes (vs.take k)
  | 0, _ => by simp [array64Bytes, bytesN]
  | _ + 1, [] => by simp [array64Bytes, bytesN]
  | k + 1, v :: vs => by
    simp only [array64Bytes, bytesN, List.flatMap_cons, List.take_succ_cons]
    have hl : (Int.toBytes 8 v.toNat).length = 8 := Int.toBytes_length 8 v.toNat
    rw [List.take_append, List.take_of_length_le (by omega), hl,
      show (k + 1) * 8 - 8 = k * 8 by omega]
    exact congrArg (Int.toBytes 8 v.toNat ++ ·) (array64Bytes_take k vs)

/-- Convert `array64 p vs ⋆ region ...` into `bytes p bs` with exact prefix `array64Bytes vs`. -/
theorem array64_slack_to_bytes_exact {p : BitVec 64} {vs : List (BitVec 64)} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hle : vs.length * 8 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (array64 p vs ⋆ region (p + BitVec.ofNat 64 (vs.length * 8)) (cap - vs.length * 8) ⋆
      R) m) :
    ∃ bs : List UInt8, bs.length = cap ∧
      bs.take (vs.length * 8) = array64Bytes vs ∧ (bytes p bs ⋆ R) m := by
  rw [array64_eq_bytes (by omega)] at hm
  obtain ⟨tailBs, htailLen, hm1⟩ := region_sep_elim (by framecalc using hm :
    (region (p + BitVec.ofNat 64 (vs.length * 8)) (cap - vs.length * 8) ⋆
     (bytes p (array64Bytes vs) ⋆ R)) m)
  refine ⟨array64Bytes vs ++ tailBs,
    by rw [List.length_append, array64Bytes_length, htailLen]; omega,
    by rw [List.take_append, array64Bytes_length, Nat.sub_self, List.take_zero, List.append_nil,
         List.take_of_length_le (by rw [array64Bytes_length]; exact Nat.le_refl _)], ?_⟩
  have hm2 : ((bytes p (array64Bytes vs) ⋆
      bytes (p + BitVec.ofNat 64 (array64Bytes vs).length) tailBs) ⋆ R) m := by
    rw [array64Bytes_length]; change ((bytes p (array64Bytes vs) ⋆
      Eq (tailBs.At (p + BitVec.ofNat 64 (vs.length * 8)))) ⋆ R) m
    framecalc using hm1
  have happ := eq_append_At p (array64Bytes vs) tailBs
    (by rw [array64Bytes_length, htailLen]; omega)
  change (Eq ((array64Bytes vs ++ tailBs).At p) ⋆ R) m
  rw [happ]; exact hm2

/-- Re-split a `c0_mheap_realloc`-copied byte buffer `bs'` (`bs'.length = newCap`, prefix matching
`array64Bytes (oldVs.take keepWords)`) into `array64 np newVs ⋆ region ...` where
`newVs.take keepWords = oldVs.take keepWords`! -/
theorem realloc_bytes_to_array64_prefix {np : BitVec 64} {oldVs : List (BitVec 64)}
    {keepWords totalWords newCap : Nat} {bs' : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hkeepLeOld : keepWords ≤ oldVs.length) (hkeepLeTot : keepWords ≤ totalWords)
    (htotLeCap : totalWords * 8 ≤ newCap) (hfit : newCap ≤ 2 ^ 64)
    (hlen : bs'.length = newCap)
    (hpref : bs'.take (keepWords * 8) = array64Bytes (oldVs.take keepWords))
    (hm : (bytes np bs' ⋆ R) m) :
    ∃ newVs : List (BitVec 64),
      newVs.length = totalWords ∧
      newVs.take keepWords = oldVs.take keepWords ∧
      (array64 np newVs ⋆ region (np + BitVec.ofNat 64 (totalWords * 8))
        (newCap - totalWords * 8) ⋆ R) m := by
  have hlen1 : (array64Bytes (oldVs.take keepWords)).length = keepWords * 8 := by
    rw [array64Bytes_length, List.length_take, Nat.min_eq_left hkeepLeOld]
  have hlenDrop : (bs'.drop (keepWords * 8)).length = newCap - keepWords * 8 := by
    rw [List.length_drop, hlen]
  have hsplit1 : bs' = array64Bytes (oldVs.take keepWords) ++ bs'.drop (keepWords * 8) := by
    rw [← hpref, List.take_append_drop]
  have hm1 : (bytes np (array64Bytes (oldVs.take keepWords)) ⋆
      bytes (np + BitVec.ofNat 64 (keepWords * 8)) (bs'.drop (keepWords * 8)) ⋆ R) m := by
    rw [hsplit1] at hm
    have happ := eq_append_At np (array64Bytes (oldVs.take keepWords)) (bs'.drop (keepWords * 8))
      (by rw [hlen1, hlenDrop]; omega)
    rw [hlen1] at happ
    change (Eq ((array64Bytes (oldVs.take keepWords) ++ bs'.drop (keepWords * 8)).At np) ⋆ R) m
      at hm
    rw [happ] at hm
    change ((bytes np (array64Bytes (oldVs.take keepWords)) ⋆
      bytes (np + BitVec.ofNat 64 (keepWords * 8)) (bs'.drop (keepWords * 8))) ⋆ R) m at hm
    framecalc using hm
  have hmArr1' : (region (np + BitVec.ofNat 64 (keepWords * 8)) (newCap - keepWords * 8) ⋆
      (array64 np (oldVs.take keepWords) ⋆ R)) m := by
    have hswap : (bytes (np + BitVec.ofNat 64 (keepWords * 8)) (bs'.drop (keepWords * 8)) ⋆
        (bytes np (array64Bytes (oldVs.take keepWords)) ⋆ R)) m := by framecalc using hm1
    have hreg := sep_mono (fun _ hb => hlenDrop ▸ bytes_to_region hb) hswap
    rw [array64_eq_bytes (by rw [List.length_take, Nat.min_eq_left hkeepLeOld]; omega)]
    exact hreg
  obtain ⟨tailVs, htailLen, htailMem⟩ := region_split_array64_lt
    (p := np + BitVec.ofNat 64 (keepWords * 8)) (n := totalWords - keepWords)
    (cap := newCap - keepWords * 8) (by omega) (by omega)
    (R := array64 np (oldVs.take keepWords) ⋆ R) hmArr1'
  refine ⟨oldVs.take keepWords ++ tailVs, by
    rw [List.length_append, List.length_take, Nat.min_eq_left hkeepLeOld, htailLen]; omega, by
    rw [List.take_append, List.length_take, Nat.min_eq_left hkeepLeOld, Nat.sub_self,
      List.take_zero, List.append_nil, List.take_take, Nat.min_self], ?_⟩
  have hmerge : array64 np (oldVs.take keepWords ++ tailVs) =
      (array64 np (oldVs.take keepWords) ⋆
       array64 (np + BitVec.ofNat 64 (keepWords * 8)) tailVs) := by
    have hgo : ∀ (a : BitVec 64) (xs ys : List (BitVec 64)),
        array64 a (xs ++ ys) =
          (array64 a xs ⋆ array64 (a + BitVec.ofNat 64 (xs.length * 8)) ys) := by
      intro a xs ys; induction xs generalizing a with
      | nil => simp [array64, emp_sep]
      | cons x xs ih =>
        simp only [List.cons_append, array64, List.length_cons]
        rw [ih (a + 8)]
        have haddr : a + 8 + BitVec.ofNat 64 (xs.length * 8) =
            a + BitVec.ofNat 64 ((xs.length + 1) * 8) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
        rw [haddr, sep_assoc]
    rw [hgo, List.length_take, Nat.min_eq_left hkeepLeOld]
  have haddr2 : np + BitVec.ofNat 64 (keepWords * 8) +
      BitVec.ofNat 64 ((totalWords - keepWords) * 8) = np + BitVec.ofNat 64 (totalWords * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
  have hsub2 : newCap - keepWords * 8 - (totalWords - keepWords) * 8 = newCap - totalWords * 8 := by
    omega
  rw [haddr2, hsub2] at htailMem
  rw [hmerge]; framecalc using htailMem

/-! ## 4. Strict Structural Weights for Stack-Based DAG Walk Termination -/

/-- Structural tree weight of `LkLevel` (`≥ 1`; strict decrease on compound expansion). -/
@[expose] def lkLevelWeight : LkLevel → Nat
  | .zero | .param _ | .mvar _ => 1
  | .succ a => 1 + lkLevelWeight a
  | .max a b | .imax a b => 1 + lkLevelWeight a + lkLevelWeight b

theorem lkLevelWeight_pos (u : LkLevel) : 1 ≤ lkLevelWeight u := by
  cases u <;> simp [lkLevelWeight] <;> omega

/-- Structural tree weight of `LkExpr` (`≥ 1`; strict decrease on compound expansion). -/
@[expose] def lkExprWeight : LkExpr → Nat
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => 1
  | .app f a => 1 + lkExprWeight f + lkExprWeight a
  | .lam _ ty body _ | .forallE _ ty body _ => 1 + lkExprWeight ty + lkExprWeight body
  | .letE _ ty val body _ => 1 + lkExprWeight ty + lkExprWeight val + lkExprWeight body
  | .mdata _ body | .proj _ _ body => 1 + lkExprWeight body

theorem lkExprWeight_pos (e : LkExpr) : 1 ≤ lkExprWeight e := by
  cases e <;> simp [lkExprWeight] <;> omega

/-- Per-entry weight for a `(node, post)` DFS stack frame: `post = 0` gets `2 * w`, `post = 1`
gets `1`. Replacing `(cur, 0)` with `(cur, 1)` + children `(c_i, 0)` strictly decreases weight by
`1`! -/
@[expose] def lkDfsFrameWeight (w : Nat) (post : Bool) : Nat :=
  if post then 1 else 2 * w

theorem lkDfsFrameWeight_expand1 {w c : Nat} (h : w = 1 + c) :
    lkDfsFrameWeight w false = 1 + lkDfsFrameWeight w true + lkDfsFrameWeight c false := by
  simp [lkDfsFrameWeight]; omega

theorem lkDfsFrameWeight_expand2 {w c1 c2 : Nat} (h : w = 1 + c1 + c2) :
    lkDfsFrameWeight w false =
      1 + lkDfsFrameWeight w true + lkDfsFrameWeight c1 false + lkDfsFrameWeight c2 false := by
  simp [lkDfsFrameWeight]; omega

theorem lkDfsFrameWeight_expand3 {w c1 c2 c3 : Nat} (h : w = 1 + c1 + c2 + c3) :
    lkDfsFrameWeight w false =
      1 + lkDfsFrameWeight w true + lkDfsFrameWeight c1 false +
      lkDfsFrameWeight c2 false + lkDfsFrameWeight c3 false := by
  simp [lkDfsFrameWeight]; omega

/-! ## 5. `Live*In` Structural Extractors for Read-Only C0 Inspection -/

theorem liveCtor_extract_lt {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (h : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ o : LkHeapObj, H p = some o ∧
      o.hdr.tag.toNat = tag ∧ o.hdr.other.toNat = objs.length ∧
      o.pay = .ctor objs sc := by
  rcases h with ⟨hp0, hns, ⟨o, ho, ht, hno, hpay⟩ | ⟨_, hp, _⟩⟩
  · exact ⟨hp0, hns, o, ho, ht, hno, hpay⟩
  · cases hp

theorem liveString_extract_lt {H : LkHeapMap} {p : BitVec 64} {bs : List UInt8}
    (h : LiveStrIn H p bs) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ bs.length + 1 < 2 ^ 64 ∧
    ∃ (o : LkHeapObj) (sz arrCap ulen : Nat),
      H p = some o ∧ o.hdr.tag.toNat = lkTagString ∧
      o.pay = .string sz arrCap ulen (bs ++ [0]) ∧ sz = bs.length + 1 := by
  rcases h with ⟨hp0, hns, hlt, ⟨o, sz, arrCap, ulen, ho, ht, hpay, hsz⟩ | ⟨_, _, _, _, hp, _⟩⟩
  · exact ⟨hp0, hns, hlt, o, sz, arrCap, ulen, ho, ht, hpay, hsz⟩
  · cases hp

theorem liveMpz_extract_lt {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (h : LiveNatIn H p n) (hns : isTaggedScalar p = false) :
    ∃ (o : LkHeapObj) (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64)
      (limbs : List (BitVec 64)) (lcap : Nat),
      H p = some o ∧ o.hdr.tag.toNat = lkTagMpz ∧
      o.pay = .mpz mpAlloc mpSize mpD limbs lcap := by
  rcases h with hden | ⟨_, _, _, _, hp, _⟩
  · rcases hden with ⟨_, rfl⟩ | ⟨_, o, mpAlloc, mpSize, mpD, limbs, lcap, ho, ht, hpay, _⟩
    · exfalso
      have hsc : isTaggedScalar (lkBox (BitVec.ofNat 64 n)) = true := by
        unfold isTaggedScalar lkBox
        rw [bne_iff_ne]
        intro h0
        have h1 : (((BitVec.ofNat 64 n <<< 1) ||| 1#64) &&& 1#64).getLsbD 0 = true := by
          simp
        have h2 : (((BitVec.ofNat 64 n <<< 1) ||| 1#64) &&& 1#64).getLsbD 0 = false := by
          rw [h0]; rfl
        rw [h1] at h2; cases h2
      rw [hsc] at hns; cases hns
    · exact ⟨o, mpAlloc, mpSize, mpD, limbs, lcap, ho, ht, hpay⟩
  · cases hp

theorem hdr_toWord_fields_lt (hdr : LeanObjHdr) :
    (hdr.toWord >>> (56 : BitVec 64)).setWidth 32 = hdr.tag.setWidth 32 ∧
    ((hdr.toWord >>> (48 : BitVec 64)) &&& 255#64).setWidth 32 = hdr.other.setWidth 32 ∧
    ((hdr.toWord >>> (32 : BitVec 64)) &&& 0xFFFF#64) = hdr.csSz.setWidth 64 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · unfold LeanObjHdr.toWord
      apply BitVec.eq_of_toNat_eq
      wnf; omega

end

/-! ## 6. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 list_sublist_of_filter_eq_lt
#assert_std3 lkCoreEnvRt_sub_rtCoreEnv_lt
#assert_std3 lkStd3Clean_sub_rtCoreEnv_lt
#assert_std3 lkQuotAll_sub_rtCoreEnv_lt
#assert_std3 sfCanonΓL1_has_hmap_insert_sem
#assert_std3 allocMap_erase_insert_self_of_none
#assert_std3 allocMap_insert_comm_ne
#assert_std3 allocMap_erase_insert_comm_ne
#assert_std3 LkDecodeZoneData.withRegs
#assert_std3 lkHeapObjsMem_focus_lt
#assert_std3 lkDecodeZone_obj_sep
#assert_std3 lkDecodeInv_obj_sep_lt
#assert_std3 lkHeapObj_hdr_sep
#assert_std3 leanObjHdr_to_cell64
#assert_std3 lkHeapObj_ctor_field_sep
#assert_std3 lkHeapObj_ctor_scalars_sep
#assert_std3 lkHeapObj_ctor_u64_data_sep
#assert_std3 bytes_cons_eq_sep
#assert_std3 lkHeapObj_ctor_u8_sep
#assert_std3 LkLeafHmap
#assert_std3 LkLeafHmap.empty
#assert_std3 LkLeafHmap.live
#assert_std3 LkLeafHmap.mem
#assert_std3 LkLeafHmap.toStateWf
#assert_std3 lkSlot24BufFoot_to_region_lt
#assert_std3 lkLeafHmap_get_or_step
#assert_std3 lkLeafHmap_insert_step
#assert_std3 lkLeafHmap_destroy_step
#assert_std3 LkLeafHmap.liftInsert
#assert_std3 LkLeafHmap.liftInsert_live
#assert_std3 LkLeafHmap.dropInsert
#assert_std3 LkLeafHmap.dropInsert_live
#assert_std3 array64_slack_to_region
#assert_std3 region_split_array64_lt
#assert_std3 lkHmapHdrMem_to_region
#assert_std3 region_split_hmapHdr
#assert_std3 hmapHdr_slack_to_region
#assert_std3 array64Bytes
#assert_std3 array64Bytes_length
#assert_std3 array64_eq_bytes
#assert_std3 array64Bytes_take
#assert_std3 array64_slack_to_bytes_exact
#assert_std3 realloc_bytes_to_array64_prefix
#assert_std3 lkLevelWeight
#assert_std3 lkLevelWeight_pos
#assert_std3 lkExprWeight
#assert_std3 lkExprWeight_pos
#assert_std3 lkDfsFrameWeight
#assert_std3 lkDfsFrameWeight_expand1
#assert_std3 lkDfsFrameWeight_expand2
#assert_std3 lkDfsFrameWeight_expand3
#assert_std3 liveCtor_extract_lt
#assert_std3 liveString_extract_lt
#assert_std3 liveMpz_extract_lt
#assert_std3 hdr_toWord_fields_lt

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
