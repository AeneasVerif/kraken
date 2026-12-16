/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Decode
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Layer-1 Environment, `ExprMap`/`ExprPairSet`, `LocalCtx`/`NameGen`, Zero-Alloc `Sort` Eq,
& Non-OOM `del_stack` Growth WPs (`SingleFile/FullWpL1Env2`)

Architecture-free (`0` ISA imports, `0` `Core.Cert` / `0` `Env.Cert` imports,
`set_option framecalc.check true`, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`):

1. **Runtime Hash/Map/PSet & Realloc Extraction from `sfCanonΓL1_embeds_rtCore`:**
   `c0_mheap_realloc`, `lk_hash_u64`, `lk_hash_pair`, `lk_hmap_{init,destroy,get_or,insert}`,
   `lk_nat_beq`.
2. **Non-OOM `del_stack` Growth (`0 → 16` slots = `128 B`) & Exact 2-Node `Sort 2` Free:**
   `lk_del_push_grow0_wp`, `lk_dec_child_sort2_wp`, `lk_drop_children_ctor1_wp`,
   `lk_dec_sort2_grow_wp`
   + Layer-1 lift establishing `LkHasDelCap rt 16` without OOM sticky-freeze when
   `¬ MultiMayOom regs 128`.
3. **Zero-Alloc `Sort` Equality (`lk_level_eq`, `lk_expr_eq_core`, `lk_expr_eqv`):**
   exact deterministic `0` / `1` on explicit `Level.zero` / `Level.succ^k(0)` and `Expr.sort`.
4. **`LkExprMap` & `LkExprPairSet` Capabilities in `sfCanonΓL1 lkSfRtLiveMod ro`:**
   `lk_expr_map_{init,clear,destroy,rehash}`, `lk_expr_pset_{init,clear,destroy,rehash}`, plus
   exact non-OOM `find`/`insert`/`contains` specs on empty and hash-distinct tables.
5. **`LkLocalCtx` & `LkNameGen` Capabilities in `sfCanonΓL1`:**
   `lk_lctx_{init,destroy}`, `lk_ngen_{destroy,init_kernel_fresh}` (using `sfHashStrBytes`, `0`
   `LkName.hash`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Cert
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Decode
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpL1Env2 leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1

private theorem list_sublist_of_filter_eq {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys :=
  h ▸ List.filter_sublist

/-! ## 1. Reusable `sfCanonΓL1` Sublist Helpers & Direct Runtime/Core Extractions -/

private theorem lkCore_sub_rtCoreEnv {fs : List Fn}
    (h : List.Sublist fs lkCoreFullMod.fns) : List.Sublist fs lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact h.trans (List.sublist_append_left _ _ |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _))

private theorem sfL1_has_of_sub (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {callees : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hSub : List.Sublist (callees ++ [f]) lkSfRtCoreEnv_fns)
    (hLive : ((callees ++ [f]).map Fn.name).all sfIsLiveName = true)
    (hfWf : f.Wf)
    (hCalls : Module.checkFnsCallsOk [] (callees.map Fn.sig) [] [f] = true)
    (hNoInd : fnNoCallInd f = true)
    (hxf : S.XFree)
    (hWp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (sfCanonΓL1 lkSfRtLiveMod ro) f.body xs m Q (fun _ _ _ _ => False)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hSub0 := sublist_rtLive_filter_split hSub
  have hfLive : (callees ++ [f]).filter (fun g => sfIsLiveName g.name) = callees ++ [f] :=
    List.filter_eq_self.mpr fun g hg => List.all_eq_true.mp hLive g.name (List.mem_map_of_mem hg)
  rw [hfLive] at hSub0
  have hcalls : f.callsOk (callees.map Fn.sig ++ []) [] := by
    have hc := Module.checkFnsCallsOk_ok [] (callees.map Fn.sig) [] [f] [] f [] hCalls rfl
    simpa using hc
  unfold sfCanonΓL1 at hWp ⊢
  generalize lkSfRtLiveMod.fns = fnsL at hnd hSub0 hWp ⊢
  exact foldFnEnv_has_of_sublist_prefix (Ψ := sfBotCodeSpec) (extSigs := [])
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hSub0 (fun _ h => nomatch h)
    hfWf hcalls hNoInd hxf hWp

theorem sfCanonΓL1_has_mheap_realloc (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "c0_mheap_realloc" c0MheapReallocSpec :=
  fun xs m Q X hs =>
    sfCanonΓL1_embeds_multiHeap ro hnd c0_mheap_realloc
      (by rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ (by simp [c0_mheap_fns]))
      (by t_kernel_rfl) xs m Q X X
      (Env.Sat.has_of_noExit_false c0MultiHeapEnv_sat (e := e_c0_mheap_realloc)
        (by simp [multiHeapSpecs, mheapSpecs]) rfl xs m Q X hs)

theorem sfCanonΓL1_has_hash_u64 (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_hash_u64"
      LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers.lkHashU64Spec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_hash_u64) (by simp [sfHmapPsetLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkContainersCertSpecs])

theorem sfCanonΓL1_has_hash_pair (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_hash_pair" lkHashPairSpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_hash_pair) (by simp [sfHmapPsetLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkContainersCertSpecs])

theorem sfCanonΓL1_has_hmap_init (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_hmap_init" lkHmapInitSpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_hmap_init) (by simp [sfHmapPsetLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkContainersCertSpecs])

theorem sfCanonΓL1_has_hmap_destroy (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_hmap_destroy" lkHmapDestroySpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_hmap_destroy) (by simp [sfHmapPsetLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkContainersCertSpecs])

theorem sfCanonΓL1_has_hmap_get_or (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_hmap_get_or" lkHmapGetOrSpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_hmap_get_or) (by simp [sfHmapPsetLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkContainersCertSpecs])

theorem sfCanonΓL1_has_hmap_insert (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_hmap_insert" lkHmapInsertSpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_hmap_insert) (by simp [sfHmapPsetLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkContainersCertSpecs])

theorem sfCanonΓL1_has_nat_beq (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_nat_beq" lkNatBeqSpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_nat_beq) (by simp [sfRtObjLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkMpzCertSpecs])

/-! ## 2. Non-OOM `del_stack` Growth (`0 → 16` Slots) & Exact 2-Node `Sort 2` Drop -/

/-- Exact non-OOM `lk_del_push` spec when `del_cap = 0` and `¬ MultiMayOom regs 128`:
allocates a 16-slot (`128 B`) `del_stack`, pushes `o`, sets `del_len = 1, del_cap = 16`, and
returns `1#64` (NO OOM sticky-freeze!). -/
@[expose] def sfDelPushGrow0Spec : Spec [i64, i64] [i64] :=
  fun (rt, o, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      rm.delStack = 0#64 ∧ rm.delLen = 0 ∧ rm.delCap = 0 ∧
      ¬ MultiMayOom regs 128 ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      ∀ (np : BitVec 64) (regs' : List RegionEntry) (cap : Nat) (rest : List (BitVec 64)) (m' : Mem
        64),
        SameRegionsGeom regs regs' →
        np ≠ 0#64 → np.toNat % 16 = 0 → 128 ≤ cap → cap = allocCap 128 →
        cap ≤ 2 ^ 64 → live np = none → rest.length = 15 →
        (MultiHeapInv rt regs' (AllocMap.insert live np cap) ⋆
         lkRtMetaMem rt { rm with delStack := np, delLen := 1, delCap := 16 } ⋆
         array64 np (o :: rest) ⋆
         region (np + 128#64) (cap - 128) ⋆ R) m' →
        Q (1#64, ()) m'

theorem lk_del_push_grow0_wp (Γ : Env)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec) :
    ∀ xs m Q X, sfDelPushGrow0Spec xs m Q X → Func.wp Γ lk_del_push.body xs m Q X := by
  dsimp [lk_del_push]; rintro ⟨rt, o, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hds, hdl, hdc, hno, hm, hQ⟩
  unfold Func.wp lk_del_push_body
  unfold lkRtMetaMem at hm; rw [hds, hdl, hdc] at hm
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val, c0MheapReallocSpec]
    rw [ite_eq_left rfl]; dsimp only [c0MheapMallocSpec]
    refine ⟨regs, live, lkRtMetaMem rt rm ⋆ R, by unfold lkRtMetaMem; rw [hds, hdl, hdc]; framecalc,
      fun np m1 hres => ?_⟩
    rcases hres with ⟨rfl, hoom, _⟩ |
        ⟨regs', cap, hgeom, hnp, hal, hle, hcap, _, _, hfit, hnone, hm1⟩
    · exact absurd hoom hno
    · have hle128 : 128 ≤ cap := by
        simpa [show ((16 : BitVec 64) <<< (3 : BitVec 64)).toNat = 128 by decide] using hle
      have hcap128 : cap = allocCap 128 := by
        simpa [show ((16 : BitVec 64) <<< (3 : BitVec 64)).toNat = 128 by decide] using hcap
      have hsp : (region np 128 ⋆ region (np + 128#64) (cap - 128) ⋆
          MultiHeapInv rt regs' (AllocMap.insert live np cap) ⋆ lkRtMetaMem rt rm ⋆ R) m1 := by
        have h := sf_region_split (a := np) (n₁ := 128) (n₂ := cap - 128) (by omega) (m := m1)
          (by rw [show 128 + (cap - 128) = cap by omega]; framecalc using hm1)
        framecalc using h
      have hArr : (region np 128 ⋆ (region (np + 128#64) (cap - 128) ⋆
          MultiHeapInv rt regs' (AllocMap.insert live np cap) ⋆ lkRtMetaMem rt rm ⋆ R)) m1 := by
        framecalc using hsp
      rcases sep_iff.mp hArr with ⟨m1a, m1b, hu1, hd1, hr1, hm1b⟩
      obtain ⟨ws, hwl, ha1⟩ := region_to_array64 16 (by decide) hr1
      rcases hws : ws with _ | ⟨w0, rest⟩
      · simp [hws] at hwl
      · have hrlen : rest.length = 15 := by simp [hws] at hwl; omega
        rw [hws] at ha1; dsimp only [array64] at ha1
        have hm1' : (cell64 np w0 ⋆ array64 (np + 8#64) rest ⋆
            region (np + 128#64) (cap - 128) ⋆
            MultiHeapInv rt regs' (AllocMap.insert live np cap) ⋆ lkRtMetaMem rt rm ⋆ R) m1 := by
          have h := sep_iff.mpr ⟨m1a, m1b, hu1, hd1, ha1, hm1b⟩; framecalc using h
        unfold lkRtMetaMem at hm1'; rw [hds, hdl, hdc] at hm1'
        sym => fsteps; tactic =>
          refine hQ np regs' cap rest _ hgeom hnp hal hle128 hcap128 (by omega) hnone hrlen ?_
          unfold lkRtMetaMem; dsimp only [array64]
          change (MultiHeapInv rt regs' (AllocMap.insert live np cap) ⋆
            (cell64 (rt + 1552#64) np ⋆ cell64 (rt + 1560#64) (BitVec.ofNat 64 1) ⋆
             cell64 (rt + 1568#64) (BitVec.ofNat 64 16) ⋆
             cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
             cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
             cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops)) ⋆
            (cell64 np o ⋆ array64 (np + 8#64) rest) ⋆
            region (np + 128#64) (cap - 128) ⋆ R) _
          framecalc

/-- Non-OOM single-child `lk_dec_child` spec for two cases:
1. `rc = 1` with `del_cap = 0`, `¬ MultiMayOom regs 128` → grows `del_stack` to 16 slots & pushes
`c`.
2. `1 < rc < 2^31` (shared) → decrements `rc` in place (NO `del_push`!). -/
@[expose] def sfDecChildSort2Spec : Spec [i64, i64] [i64] :=
  fun (rt, c, ()) m Q _ =>
    c ≠ 0#64 ∧ isTaggedScalar c = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr c hdr ⋆ R) m ∧
      if hdr.rc = 1#32 then
        sfCps sfDelPushGrow0Spec (rt, c, ()) (fun (ok, ()) m1 => ok = 1#64 ∧ Q (1#64, ()) m1) m
      else
        1 < hdr.rc.toNat ∧ hdr.rc.toNat < 2 ^ 31 ∧
        ∀ m1, (LeanObjHdr.bytesRep.atPtr c (lkDecRc1 hdr) ⋆ R) m1 → Q (1#64, ()) m1

private theorem sfDelPushGrow0Spec_mono : SfSpecMono sfDelPushGrow0Spec := by
  rintro ⟨rt, o, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, rm, R, h1, h2, h3, h4, hm, hk⟩ imp
  exact ⟨regs, live, rm, R, h1, h2, h3, h4, hm, fun np r' cap rest m' a b c d e f g h hm' =>
    imp _ _ (hk np r' cap rest m' a b c d e f g h hm')⟩

theorem lk_dec_child_sort2_wp (Γ : Env)
    (hPush : Γ.Has "lk_del_push" sfDelPushGrow0Spec) :
    ∀ xs m Q X, sfDecChildSort2Spec xs m Q X → Func.wp Γ lk_dec_child.body xs m Q X := by
  dsimp [lk_dec_child]; rintro ⟨rt, c, ⟨⟩⟩ m Q X ⟨hc, hns, hdr, R, hm, hbr⟩
  unfold Func.wp lk_dec_child_body
  have hand0 :=
    (LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj.isTaggedScalar_false_iff_and1_eq c).mp hns
  have hlow := LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj.leanObjHdr_toWord_low32 hdr
  change (cell64 c hdr.toWord ⋆ R) m at hm
  by_cases hrc1 : hdr.rc = 1#32
  · rw [ite_eq_left hrc1] at hbr
    have hlow1 : hdr.toWord &&& 0xFFFFFFFF#64 = 1#64 := by rw [hlow, hrc1]; rfl
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hPush sfDelPushGrow0Spec_mono hbr fun ⟨ok, ⟨⟩⟩ m1 ⟨hok, hq⟩ => ?_
      subst hok; sym => fsteps
  · rw [ite_eq_right hrc1] at hbr; rcases hbr with ⟨hgt1, hlt31, hQ⟩
    have hrc_tn : (hdr.toWord &&& 0xFFFFFFFF#64).toNat = hdr.rc.toNat := by
      rw [hlow, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hne0 : hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0#64 := fun hz => by
      have := congrArg BitVec.toNat hz; rw [hrc_tn] at this; change hdr.rc.toNat = 0 at this; omega
    have hne1 : hdr.toWord &&& 0xFFFFFFFF#64 ≠ 1#64 := fun hz => by
      have := congrArg BitVec.toNat hz; rw [hrc_tn] at this; change hdr.rc.toNat = 1 at this; omega
    have hneFF : hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0xFFFFFFFF#64 := fun hz => by
      have := congrArg BitVec.toNat hz; rw [hrc_tn] at this
      change hdr.rc.toNat = 0xFFFFFFFF at this; omega
    have hleSt : (hdr.toWord &&& 0xFFFFFFFF#64).ule 0x7FFFFFFF#64 = true := by
      unfold BitVec.ule; rw [hrc_tn]; change decide (hdr.rc.toNat ≤ 0x7FFFFFFF) = true
      exact decide_eq_true (by omega)
    have hsub1 : (hdr.toWord &&& 0xFFFFFFFF#64) - 1#64 = (hdr.rc - 1#32).setWidth 64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hrc_tn]; change 1 ≤ _; omega), hrc_tn,
        BitVec.toNat_setWidth,
        BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
        show (1#64 : BitVec 64).toNat = 1 from rfl, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hdec : (hdr.toWord &&& 0xFFFFFFFF00000000#64) ||| ((hdr.toWord &&& 0xFFFFFFFF#64) - 1#64) =
        (lkDecRc1 hdr).toWord := by
      have hsub : lkDecRc1 hdr = { hdr with rc := hdr.rc - 1#32 } := by
        unfold lkDecRc1; rw [ite_eq_left ⟨hgt1, hlt31⟩]
      rw [hsub, hsub1, leanObjHdr_withRc_toWord]
    have hQ' : ∀ m1, (cell64 c ((hdr.toWord &&& 0xFFFFFFFF00000000#64) |||
        ((hdr.toWord &&& 0xFFFFFFFF#64) - 1#64)) ⋆ R) m1 → Q (1#64, ()) m1 := fun m1 hm1 =>
      hQ m1 (by change (cell64 c (lkDecRc1 hdr).toWord ⋆ R) m1; rw [← hdec]; exact hm1)
    clear hdec hsub1 hQ
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨_, _⟩
      sym => fsteps; tactic => framecalc

/-- Exact 1-child constructor `lk_drop_children` spec using `sfDecChildSort2Spec`. -/
@[expose] def sfDropChildrenCtor1Spec : Spec [i64, i64] [i64] :=
  fun (rt, cur, ()) m Q _ =>
    ∃ (hdr : LeanObjHdr) (ch : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag.toNat ≤ lkMaxCtorTag ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ cell64 (cur + 8#64) ch ⋆ R) m ∧
      sfCps sfDecChildSort2Spec (rt, ch, ()) (fun (ok, ()) m1 =>
        ok = 1#64 ∧
        ∃ R1, (cell64 (cur + 8#64) ch ⋆ R1) m1 ∧
        ∀ m2, (cell64 (cur + 8#64) 1#64 ⋆ R1) m2 → Q (1#64, ()) m2) m

private theorem sfDecChildSort2Spec_mono : SfSpecMono sfDecChildSort2Spec := by
  rintro ⟨rt, c, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hc, hns, hdr, R, hm, hbr⟩ imp
  refine ⟨hc, hns, hdr, R, hm, ?_⟩
  by_cases h1 : hdr.rc = 1#32
  · rw [ite_eq_left h1] at hbr ⊢
    exact sfCps_mono sfDelPushGrow0Spec_mono hbr fun ⟨ok, ⟨⟩⟩ m1 ⟨hok, hq⟩ => ⟨hok, imp _ _ hq⟩
  · rw [ite_eq_right h1] at hbr ⊢
    exact ⟨hbr.1, hbr.2.1, fun m1 hm1 => imp _ _ (hbr.2.2 m1 hm1)⟩

theorem lk_drop_children_ctor1_wp (Γ : Env)
    (hDC : Γ.Has "lk_dec_child" sfDecChildSort2Spec) :
    ∀ xs m Q X, sfDropChildrenCtor1Spec xs m Q X → Func.wp Γ lk_drop_children.body xs m Q X := by
  dsimp [lk_drop_children]; rintro ⟨rt, cur, ⟨⟩⟩ m Q X ⟨hdr, ch, R, htag, hoth, hm, hch⟩
  unfold Func.wp lk_drop_children_body
  change (cell64 cur hdr.toWord ⋆ cell64 (cur + 8#64) ch ⋆ R) m at hm
  have htEq := LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj.leanObjHdr_toWord_tag hdr
  have hoEq := LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj.leanObjHdr_toWord_other hdr
  have htle : ((hdr.toWord >>> (56 : Nat)) &&& 255#64).ule 243#64 = true := by
    rw [htEq]; unfold BitVec.ule; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    unfold lkMaxCtorTag at htag; exact decide_eq_true htag
  have ho1 : (hdr.toWord >>> (48 : Nat)) &&& 255#64 = 1#64 := by rw [hoEq, hoth]; rfl
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
      (fun i => (i, ())) (fun i => 1 - i.toNat)
      (fun i ml =>
        (i = 0#64 ∧ (cell64 (cur + 8#64) ch ⋆ (cell64 cur hdr.toWord ⋆ R)) ml ∧
          sfCps sfDecChildSort2Spec (rt, ch, ()) (fun (ok, ()) m1 =>
            ok = 1#64 ∧
            ∃ R1, (cell64 (cur + 8#64) ch ⋆ R1) m1 ∧
            ∀ m2, (cell64 (cur + 8#64) 1#64 ⋆ R1) m2 → Q (1#64, ()) m2) ml) ∨
        (i = 1#64 ∧ Q (1#64, ()) ml))
      (fun _L hL => hL 0#64 m (Or.inl ⟨rfl, by framecalc using hm, hch⟩))
      fun _L i ml hinv ih => ?_
    dsimp only [Blocks.get] at hinv ⊢
    rcases hinv with ⟨rfl, hmc, hstep⟩ | ⟨rfl, hq⟩
    · sym => fsteps_nogrp; ftactic =>
        refine sf_wp_call_m hDC sfDecChildSort2Spec_mono hstep
          fun ⟨ok, ⟨⟩⟩ m1 ⟨hok, R1, hm1, hk2⟩ => ?_
        subst hok
        have hnext : ∀ m2, (cell64 (cur + 8#64) 1#64 ⋆ R1) m2 → _L (1#64, ()) m2 :=
          fun m2 hm2 => ih 1#64 m2 (by decide) (Or.inr ⟨rfl, hk2 m2 hm2⟩)
        clear ih hk2
        sym => fsteps_nogrp; ftactic => framecalc
    · clear ih; sym => fsteps

/-- Exact non-OOM 2-node drop for `Sort 2` (`rc=1`, child `lv2` with `rc=1`, child `lv1` with
`rc=2`) starting from `del_cap = 0` (`¬ MultiMayOom regs 128`), freeing `Sort 2` and `lv2`,
decrementing `lv1.rc : 2 → 1`, decrementing `rm.liveObjs` by 2, and leaving `del_cap = 16,
del_len = 0` (`LkHasDelCap rt 16`!) with ZERO OOM sticky-freeze! -/
@[expose] def sfDecSort2GrowSpec : Spec [i64, i64] [i32] :=
  fun (rt, s2, ()) m Q _ =>
    s2 ≠ 0#64 ∧ isTaggedScalar s2 = false ∧
    ∃ (lv2 lv1 : BitVec 64) (hS2 hL2 hL1 : LeanObjHdr)
      (capS2 capL2 : Nat) (dS2 dL2 : BitVec 64)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lv2 ≠ 0#64 ∧ isTaggedScalar lv2 = false ∧
      lv1 ≠ 0#64 ∧ isTaggedScalar lv1 = false ∧
      hS2.rc = 1#32 ∧ hS2.tag.toNat ≤ lkMaxCtorTag ∧ hS2.other = 1#8 ∧
      hL2.rc = 1#32 ∧ hL2.tag.toNat ≤ lkMaxCtorTag ∧ hL2.other = 1#8 ∧
      1 < hL1.rc.toNat ∧ hL1.rc.toNat < 2 ^ 31 ∧
      24 ≤ capS2 ∧ capS2 ≤ 2 ^ 64 ∧ live s2 = some capS2 ∧
      24 ≤ capL2 ∧ capL2 ≤ 2 ^ 64 ∧ live lv2 = some capL2 ∧ s2 ≠ lv2 ∧
      rm.delStack = 0#64 ∧ rm.delLen = 0 ∧ rm.delCap = 0 ∧
      2 ≤ rm.liveObjs ∧ rm.liveObjs < 2 ^ 64 ∧
      ¬ MultiMayOom regs 128 ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
       LeanObjHdr.bytesRep.atPtr s2 hS2 ⋆ cell64 (s2 + 8#64) lv2 ⋆ cell64 (s2 + 16#64) dS2 ⋆
       region (s2 + 24#64) (capS2 - 24) ⋆
       LeanObjHdr.bytesRep.atPtr lv2 hL2 ⋆ cell64 (lv2 + 8#64) lv1 ⋆ cell64 (lv2 + 16#64) dL2 ⋆
       region (lv2 + 24#64) (capL2 - 24) ⋆
       LeanObjHdr.bytesRep.atPtr lv1 hL1 ⋆ R) m ∧
      ∀ (np : BitVec 64) (regs' : List RegionEntry) (dsCap : Nat) (ds : List (BitVec 64)) (m' : Mem
        64),
        SameRegionsGeom regs regs' →
        np ≠ 0#64 → np.toNat % 16 = 0 → 128 ≤ dsCap → dsCap = allocCap 128 → dsCap ≤ 2 ^ 64 →
        live np = none → np ≠ s2 → np ≠ lv2 → ds.length = 16 →
        (MultiHeapInv rt regs' (AllocMap.erase (AllocMap.erase (AllocMap.insert live np dsCap) s2)
          lv2) ⋆
         lkRtMetaMem rt { rm with delStack := np, delLen := 0, delCap := 16,
                                  liveObjs := rm.liveObjs - 2 } ⋆
         array64 np ds ⋆ region (np + 128#64) (dsCap - 128) ⋆
         LeanObjHdr.bytesRep.atPtr lv1 (lkDecRc1 hL1) ⋆ R) m' →
        Q (1#32, ()) m'

private theorem sf_cell64_to_region8 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a v ⋆ R) m) : (region a 8 ⋆ R) m :=
  sep_mono (fun _ => cell64_to_region8) hm

private theorem sf_ctor24_to_region {p v0 v1 v2 : BitVec 64} {cap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hle : 24 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆
      region (p + 24#64) (cap - 24) ⋆ R) m) :
    (region p cap ⋆ R) m := by
  have h1 := sf_cell64_to_region8 (a := p) (v := v0) (m := m) (by framecalc using hm)
  have h2 := sf_cell64_to_region8 (a := p + 8#64) (v := v1) (m := m) (by framecalc using h1)
  have h3 := sf_cell64_to_region8 (a := p + 16#64) (v := v2) (m := m) (by framecalc using h2)
  have m1 := sf_region_merge (a := p) (n₁ := 8) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using h3)
  have m2 := sf_region_merge (a := p) (n₁ := 16) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using m1)
  have m3 := sf_region_merge (a := p) (n₁ := 24) (n₂ := cap - 24) (by omega) (m := m)
    (by framecalc using m2)
  rwa [show 24 + (cap - 24) = cap by omega] at m3

private theorem sf_geom_trans {r1 r2 r3 : List RegionEntry}
    (h12 : SameRegionsGeom r1 r2) (h23 : SameRegionsGeom r2 r3) : SameRegionsGeom r1 r3 :=
  ⟨h23.1.trans h12.1, fun i hi1 hi3 =>
    let hi2 : i < r2.length := h12.1.symm ▸ hi1
    ⟨(h23.2 i hi2 hi3).1.trans (h12.2 i hi1 hi2).1,
     (h23.2 i hi2 hi3).2.1.trans (h12.2 i hi1 hi2).2.1,
     (h23.2 i hi2 hi3).2.2.trans (h12.2 i hi1 hi2).2.2⟩⟩

theorem lk_dec_sort2_grow_wp (Γ : Env)
    (hDrop : Γ.Has "lk_drop_children" sfDropChildrenCtor1Spec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, sfDecSort2GrowSpec xs m Q X → Func.wp Γ lk_dec.body xs m Q X := by
  dsimp [lk_dec]; rintro ⟨rt, s2, ⟨⟩⟩ m Q X
    ⟨hs2, hns2, lv2, lv1, hS2, hL2, hL1, capS2, capL2, dS2, dL2, regs, live, rm, R,
     hlv2, hnsL2, hlv1, hnsL1, hrcS2, htS2, hoS2, hrcL2, htL2, hoL2, hgtL1, hltL1,
     hcapS2, hfitS2, hliveS2, hcapL2, hfitL2, hliveL2, hneSL, hds, hdl, hdc, hlo2, hloLt, hno, hm,
       hQ⟩
  unfold Func.wp lk_dec_body
  have hand0 :=
    (LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj.isTaggedScalar_false_iff_and1_eq s2).mp
      hns2
  have hlowS2 : hS2.toWord &&& 0xFFFFFFFF#64 = 1#64 := by
    rw [LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj.leanObjHdr_toWord_low32, hrcS2]; rfl
  have hloSub1 : BitVec.ofNat 64 rm.liveObjs - 1#64 = BitVec.ofNat 64 (rm.liveObjs - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hle1 : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 rm.liveObjs := by
      rw [BitVec.le_def, show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hloLt]; omega
    rw [BitVec.toNat_sub_of_le hle1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hloLt,
      show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hloSub2 : BitVec.ofNat 64 (rm.liveObjs - 1) - 1#64 = BitVec.ofNat 64 (rm.liveObjs - 2) := by
    apply BitVec.eq_of_toNat_eq
    have hle1 : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 (rm.liveObjs - 1) := by
      rw [BitVec.le_def, show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toNat_sub_of_le hle1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hm0a : (LeanObjHdr.bytesRep.atPtr s2 hS2 ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      cell64 (s2 + 8#64) lv2 ⋆ cell64 (s2 + 16#64) dS2 ⋆ region (s2 + 24#64) (capS2 - 24) ⋆
      LeanObjHdr.bytesRep.atPtr lv2 hL2 ⋆ cell64 (lv2 + 8#64) lv1 ⋆ cell64 (lv2 + 16#64) dL2 ⋆
      region (lv2 + 24#64) (capL2 - 24) ⋆ LeanObjHdr.bytesRep.atPtr lv1 hL1 ⋆ R)) m := by
    framecalc using hm
  have hm0 : (cell64 s2 hS2.toWord ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      cell64 (s2 + 8#64) lv2 ⋆ cell64 (s2 + 16#64) dS2 ⋆ region (s2 + 24#64) (capS2 - 24) ⋆
      LeanObjHdr.bytesRep.atPtr lv2 hL2 ⋆ cell64 (lv2 + 8#64) lv1 ⋆ cell64 (lv2 + 16#64) dL2 ⋆
      region (lv2 + 24#64) (capL2 - 24) ⋆ LeanObjHdr.bytesRep.atPtr lv1 hL1 ⋆ R)) m := hm0a
  clear hm0a
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun _ m' => m' = m) ?_ (fun _J hJ => by
      have hJ' : _J () m := hJ () m rfl
      clear hJ; sym => fsteps)
    intro _J _ m' hmeq; subst m'
    refine wp_while_record_mem (ts := [i64]) (α := BitVec 64 × Nat)
      (fun s => (s.1, ())) (fun s => s.2)
      (fun s ml =>
        (s = (s2, 1) ∧ ml = m) ∨
        (s = (lv2, 0) ∧
          ∃ (np : BitVec 64) (regs1 : List RegionEntry) (dsCap : Nat) (rest : List (BitVec 64)),
            SameRegionsGeom regs regs1 ∧
            np ≠ 0#64 ∧ np.toNat % 16 = 0 ∧ 128 ≤ dsCap ∧ dsCap = allocCap 128 ∧ dsCap ≤ 2 ^ 64 ∧
            live np = none ∧ np ≠ s2 ∧ np ≠ lv2 ∧ rest.length = 15 ∧
            (MultiHeapInv rt regs1 (AllocMap.erase (AllocMap.insert live np dsCap) s2) ⋆
             lkRtMetaMem rt { rm with delStack := np, delLen := 0, delCap := 16,
                                      liveObjs := rm.liveObjs - 1 } ⋆
             array64 np (lv2 :: rest) ⋆ region (np + 128#64) (dsCap - 128) ⋆
             LeanObjHdr.bytesRep.atPtr lv2 hL2 ⋆ cell64 (lv2 + 8#64) lv1 ⋆
               cell64 (lv2 + 16#64) dL2 ⋆
             region (lv2 + 24#64) (capL2 - 24) ⋆
             LeanObjHdr.bytesRep.atPtr lv1 hL1 ⋆ R) ml))
      (fun _L hL => hL (s2, 1) m (Or.inl ⟨rfl, rfl⟩))
      fun _L st ml hinv ih => ?_
    dsimp only [Blocks.get] at hinv ⊢
    rcases hinv with ⟨rfl, rfl⟩ | ⟨rfl, np, regs1, dsCap, rest, hgeom1, hnp, hal, hle, hcap, hfit,
        hnone, hnpS2, hnpL2, hrlen, hm1⟩
    · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDrop; dsimp only [vals, Arg.val, sfDropChildrenCtor1Spec]
      refine ⟨hS2, lv2, _, htS2, hoS2, by framecalc using hm, ?_⟩
      dsimp only [sfCps, sfDecChildSort2Spec]
      refine ⟨hlv2, hnsL2, hL2, _, by framecalc using hm, ?_⟩
      rw [ite_eq_left hrcL2]; dsimp only [sfCps, sfDelPushGrow0Spec]
      refine ⟨regs, live, rm, _, hds, hdl, hdc, hno, by framecalc using hm,
        fun np regs1 dsCap rest m1 hgeom1 hnp hal hle hcap hfit hnone hrlen hm1 =>
          ⟨rfl, rfl,
           (MultiHeapInv rt regs1 (AllocMap.insert live np dsCap) ⋆
            lkRtMetaMem rt { rm with delStack := np, delLen := 1, delCap := 16 } ⋆
            array64 np (lv2 :: rest) ⋆ region (np + 128#64) (dsCap - 128) ⋆
            LeanObjHdr.bytesRep.atPtr s2 hS2 ⋆ cell64 (s2 + 16#64) dS2 ⋆
            region (s2 + 24#64) (capS2 - 24) ⋆
            LeanObjHdr.bytesRep.atPtr lv2 hL2 ⋆ cell64 (lv2 + 8#64) lv1 ⋆
            cell64 (lv2 + 16#64) dL2 ⋆ region (lv2 + 24#64) (capL2 - 24) ⋆
            LeanObjHdr.bytesRep.atPtr lv1 hL1 ⋆ R),
           by framecalc using hm1, fun m2 hm2 => ?_⟩⟩
      have hnpS2 : np ≠ s2 := fun heq => by rw [heq, hliveS2] at hnone; cases hnone
      have hnpL2 : np ≠ lv2 := fun heq => by rw [heq, hliveL2] at hnone; cases hnone
      have hm2a : (LeanObjHdr.bytesRep.atPtr s2 hS2 ⋆ cell64 (s2 + 8#64) 1#64 ⋆
          cell64 (s2 + 16#64) dS2 ⋆ region (s2 + 24#64) (capS2 - 24) ⋆
          MultiHeapInv rt regs1 (AllocMap.insert live np dsCap) ⋆
          lkRtMetaMem rt { rm with delStack := np, delLen := 1, delCap := 16 } ⋆
          array64 np (lv2 :: rest) ⋆ region (np + 128#64) (dsCap - 128) ⋆
          LeanObjHdr.bytesRep.atPtr lv2 hL2 ⋆ cell64 (lv2 + 8#64) lv1 ⋆ cell64 (lv2 + 16#64) dL2 ⋆
          region (lv2 + 24#64) (capL2 - 24) ⋆ LeanObjHdr.bytesRep.atPtr lv1 hL1 ⋆ R) m2 := by
        framecalc using hm2
      have hm2' : (cell64 s2 hS2.toWord ⋆ cell64 (s2 + 8#64) 1#64 ⋆
          cell64 (s2 + 16#64) dS2 ⋆ region (s2 + 24#64) (capS2 - 24) ⋆
          MultiHeapInv rt regs1 (AllocMap.insert live np dsCap) ⋆
          lkRtMetaMem rt { rm with delStack := np, delLen := 1, delCap := 16 } ⋆
          array64 np (lv2 :: rest) ⋆ region (np + 128#64) (dsCap - 128) ⋆
          LeanObjHdr.bytesRep.atPtr lv2 hL2 ⋆ cell64 (lv2 + 8#64) lv1 ⋆ cell64 (lv2 + 16#64) dL2 ⋆
          region (lv2 + 24#64) (capL2 - 24) ⋆ LeanObjHdr.bytesRep.atPtr lv1 hL1 ⋆ R) m2 := hm2a
      clear hm2a
      sym => fsteps_nogrp; ftactic =>
        rename_i m3 hm3
        have hregS2 : (region s2 capS2 ⋆
            (MultiHeapInv rt regs1 (AllocMap.insert live np dsCap) ⋆
             lkRtMetaMem rt { rm with delStack := np, delLen := 1, delCap := 16 } ⋆
             array64 np (lv2 :: rest) ⋆ region (np + 128#64) (dsCap - 128) ⋆
             LeanObjHdr.bytesRep.atPtr lv2 hL2 ⋆ cell64 (lv2 + 8#64) lv1 ⋆
               cell64 (lv2 + 16#64) dL2 ⋆
             region (lv2 + 24#64) (capL2 - 24) ⋆ LeanObjHdr.bytesRep.atPtr lv1 hL1 ⋆ R)) m3 :=
          sf_ctor24_to_region hcapS2 hfitS2 (by framecalc using hm3)
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
        refine ⟨regs1, AllocMap.insert live np dsCap,
          (lkRtMetaMem rt { rm with delStack := np, delLen := 1, delCap := 16 } ⋆
           array64 np (lv2 :: rest) ⋆ region (np + 128#64) (dsCap - 128) ⋆
           LeanObjHdr.bytesRep.atPtr lv2 hL2 ⋆ cell64 (lv2 + 8#64) lv1 ⋆ cell64 (lv2 + 16#64) dL2 ⋆
           region (lv2 + 24#64) (capL2 - 24) ⋆ LeanObjHdr.bytesRep.atPtr lv1 hL1 ⋆ R), ?_⟩
        rw [ite_eq_right hs2]
        refine ⟨capS2, by simp [AllocMap.insert, Ne.symm hnpS2, hliveS2],
          by framecalc using hregS2, fun regs2 m4 hgeom2 hm4 => ?_⟩
        have hih : ∀ m',
            (MultiHeapInv rt regs2 (AllocMap.erase (AllocMap.insert live np dsCap) s2) ⋆
             lkRtMetaMem rt { rm with delStack := np, delLen := 0, delCap := 16,
                                      liveObjs := rm.liveObjs - 1 } ⋆
             array64 np (lv2 :: rest) ⋆ region (np + 128#64) (dsCap - 128) ⋆
             LeanObjHdr.bytesRep.atPtr lv2 hL2 ⋆ cell64 (lv2 + 8#64) lv1 ⋆
               cell64 (lv2 + 16#64) dL2 ⋆
             region (lv2 + 24#64) (capL2 - 24) ⋆ LeanObjHdr.bytesRep.atPtr lv1 hL1 ⋆ R) m' →
            _L (lv2, ()) m' := fun m' hm' =>
          ih (lv2, 0) m' (by dsimp only; omega) (Or.inr ⟨rfl, np, regs2, dsCap, rest,
            sf_geom_trans hgeom1 hgeom2, hnp, hal, hle, hcap, hfit, hnone, hnpS2, hnpL2,
            hrlen, hm'⟩)
        clear ih
        unfold lkRtMetaMem at hm4; dsimp only [array64] at hm4
        sym => fsteps_nogrp; ftactic =>
          unfold lkRtMetaMem; dsimp only [array64]; rw [← hloSub1]; framecalc
    · clear ih
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDrop; dsimp only [vals, Arg.val, sfDropChildrenCtor1Spec]
      refine ⟨hL2, lv1, _, htL2, hoL2, by framecalc using hm1, ?_⟩
      dsimp only [sfCps, sfDecChildSort2Spec]
      refine ⟨hlv1, hnsL1, hL1, _, by framecalc using hm1, ?_⟩
      rw [ite_eq_right (fun h => by rw [h] at hgtL1; change 1 < 1 at hgtL1; omega)]
      refine ⟨hgtL1, hltL1, fun m2 hm2 =>
        ⟨rfl,
         (MultiHeapInv rt regs1 (AllocMap.erase (AllocMap.insert live np dsCap) s2) ⋆
          lkRtMetaMem rt { rm with delStack := np, delLen := 0, delCap := 16,
                                   liveObjs := rm.liveObjs - 1 } ⋆
          array64 np (lv2 :: rest) ⋆ region (np + 128#64) (dsCap - 128) ⋆
          LeanObjHdr.bytesRep.atPtr lv2 hL2 ⋆ cell64 (lv2 + 16#64) dL2 ⋆
          region (lv2 + 24#64) (capL2 - 24) ⋆
          LeanObjHdr.bytesRep.atPtr lv1 (lkDecRc1 hL1) ⋆ R),
         by framecalc using hm2, fun m3 hm3 => ?_⟩⟩
      have hm3a : (LeanObjHdr.bytesRep.atPtr lv2 hL2 ⋆ cell64 (lv2 + 8#64) 1#64 ⋆
          cell64 (lv2 + 16#64) dL2 ⋆ region (lv2 + 24#64) (capL2 - 24) ⋆
          MultiHeapInv rt regs1 (AllocMap.erase (AllocMap.insert live np dsCap) s2) ⋆
          lkRtMetaMem rt { rm with delStack := np, delLen := 0, delCap := 16,
                                   liveObjs := rm.liveObjs - 1 } ⋆
          array64 np (lv2 :: rest) ⋆ region (np + 128#64) (dsCap - 128) ⋆
          LeanObjHdr.bytesRep.atPtr lv1 (lkDecRc1 hL1) ⋆ R) m3 := by
        framecalc using hm3
      have hm3' : (cell64 lv2 hL2.toWord ⋆ cell64 (lv2 + 8#64) 1#64 ⋆
          cell64 (lv2 + 16#64) dL2 ⋆ region (lv2 + 24#64) (capL2 - 24) ⋆
          MultiHeapInv rt regs1 (AllocMap.erase (AllocMap.insert live np dsCap) s2) ⋆
          lkRtMetaMem rt { rm with delStack := np, delLen := 0, delCap := 16,
                                   liveObjs := rm.liveObjs - 1 } ⋆
          array64 np (lv2 :: rest) ⋆ region (np + 128#64) (dsCap - 128) ⋆
          LeanObjHdr.bytesRep.atPtr lv1 (lkDecRc1 hL1) ⋆ R) m3 := hm3a
      clear hm3a
      sym => fsteps_nogrp; ftactic =>
        rename_i m4 hm4
        have hregL2 : (region lv2 capL2 ⋆
            (MultiHeapInv rt regs1 (AllocMap.erase (AllocMap.insert live np dsCap) s2) ⋆
             lkRtMetaMem rt { rm with delStack := np, delLen := 0, delCap := 16,
                                      liveObjs := rm.liveObjs - 1 } ⋆
             array64 np (lv2 :: rest) ⋆ region (np + 128#64) (dsCap - 128) ⋆
             LeanObjHdr.bytesRep.atPtr lv1 (lkDecRc1 hL1) ⋆ R)) m4 :=
          sf_ctor24_to_region hcapL2 hfitL2 (by framecalc using hm4)
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
        refine ⟨regs1, AllocMap.erase (AllocMap.insert live np dsCap) s2,
          (lkRtMetaMem rt { rm with delStack := np, delLen := 0, delCap := 16,
                                    liveObjs := rm.liveObjs - 1 } ⋆
           array64 np (lv2 :: rest) ⋆ region (np + 128#64) (dsCap - 128) ⋆
           LeanObjHdr.bytesRep.atPtr lv1 (lkDecRc1 hL1) ⋆ R), ?_⟩
        rw [ite_eq_right hlv2]
        refine ⟨capL2, by
          simp [AllocMap.erase, AllocMap.insert, Ne.symm hneSL, Ne.symm hnpL2,
            hliveL2],
          by framecalc using hregL2, fun regs2 m5 hgeom2 hm5 => ?_⟩
        have hQ' : ∀ m',
            (MultiHeapInv rt regs2 (AllocMap.erase (AllocMap.erase (AllocMap.insert live np dsCap)
              s2) lv2) ⋆
             lkRtMetaMem rt { rm with delStack := np, delLen := 0, delCap := 16,
                                      liveObjs := rm.liveObjs - 2 } ⋆
             array64 np (lv2 :: rest) ⋆ region (np + 128#64) (dsCap - 128) ⋆
             LeanObjHdr.bytesRep.atPtr lv1 (lkDecRc1 hL1) ⋆ R) m' →
            Q (1#32, ()) m' := fun m' hm' =>
          hQ np regs2 dsCap (lv2 :: rest) m' (sf_geom_trans hgeom1 hgeom2)
            hnp hal hle hcap hfit hnone hnpS2 hnpL2 (by simp [hrlen]) hm'
        clear hQ
        unfold lkRtMetaMem at hm5
        sym => fsteps_nogrp; ftactic =>
          unfold lkRtMetaMem; rw [← hloSub2]; framecalc

theorem sfCanonΓL1_has_del_push_grow0 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_del_push" sfDelPushGrow0Spec := by
  have hRe := sfCanonΓL1_has_mheap_realloc ro hnd
  have hSub : List.Sublist ([c0_mheap_realloc] ++ [lk_del_push]) lkSfRtCoreEnv_fns := by
    have h1 : List.Sublist [c0_mheap_realloc] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f => f.name == "c0_mheap_realloc") rfl
    have h2 : List.Sublist [lk_del_push] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_del_push") rfl
    have hB : List.Sublist [c0_mheap_realloc, lk_del_push] lkMpzBridgeMod.fns := by
      dsimp only [lkMpzBridgeMod]
      exact ((h1.trans (List.sublist_append_left _ lkMpzLimbPrims)).append h2).trans
        (List.sublist_append_left _ _)
    have hCore : List.Sublist [c0_mheap_realloc, lk_del_push] lkCoreFullMod.fns := by
      dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
      exact hB.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))
    exact lkCore_sub_rtCoreEnv hCore
  exact sfL1_has_of_sub ro hnd hSub (by t_kernel_rfl) lk_del_push_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_del_push_grow0_wp _ hRe xs m Q _ hs)

theorem sfCanonΓL1_has_dec_child_sort2 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec_child" sfDecChildSort2Spec := by
  have hPush := sfCanonΓL1_has_del_push_grow0 ro hnd
  have hSub : List.Sublist ([lk_del_push] ++ [lk_dec_child]) lkSfRtCoreEnv_fns := by
    have hObj : List.Sublist [lk_del_push, lk_dec_child] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_del_push" || f.name == "lk_dec_child") rfl
    have hCore : List.Sublist [lk_del_push, lk_dec_child] lkCoreFullMod.fns := by
      dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
      exact hObj.trans ((List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))))
    exact lkCore_sub_rtCoreEnv hCore
  exact sfL1_has_of_sub ro hnd hSub (by t_kernel_rfl) lk_dec_child_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_dec_child_sort2_wp _ hPush xs m Q _ hs)

theorem sfCanonΓL1_has_drop_children_ctor1 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_drop_children" sfDropChildrenCtor1Spec := by
  have hDC := sfCanonΓL1_has_dec_child_sort2 ro hnd
  have hSub : List.Sublist ([c0_mheap_free,
    lk_dec_child] ++ [lk_drop_children]) lkSfRtCoreEnv_fns := by
    have h1 : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f => f.name == "c0_mheap_free") rfl
    have h2 : List.Sublist [lk_dec_child, lk_drop_children] lkObj_fns :=
      list_sublist_of_filter_eq (fun f =>
        f.name == "lk_dec_child" || f.name == "lk_drop_children") rfl
    have hB : List.Sublist [c0_mheap_free, lk_dec_child, lk_drop_children] lkMpzBridgeMod.fns := by
      dsimp only [lkMpzBridgeMod]
      exact ((h1.trans (List.sublist_append_left _ lkMpzLimbPrims)).append h2).trans
        (List.sublist_append_left _ _)
    have hCore : List.Sublist [c0_mheap_free, lk_dec_child,
      lk_drop_children] lkCoreFullMod.fns := by
      dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
      exact hB.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))
    exact lkCore_sub_rtCoreEnv hCore
  exact sfL1_has_of_sub ro hnd hSub (by t_kernel_rfl) lk_drop_children_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_drop_children_ctor1_wp _ hDC xs m Q _ hs)

theorem sfCanonΓL1_has_dec_sort2_grow (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" sfDecSort2GrowSpec := by
  have hDrop := sfCanonΓL1_has_drop_children_ctor1 ro hnd
  have hFree := sfCanonΓL1_has_mheap_free ro hnd
  have hSub : List.Sublist ([c0_mheap_free, lk_drop_children] ++ [lk_dec]) lkSfRtCoreEnv_fns := by
    have h1 : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f => f.name == "c0_mheap_free") rfl
    have h2 : List.Sublist [lk_drop_children, lk_dec] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_drop_children" || f.name == "lk_dec") rfl
    have hB : List.Sublist [c0_mheap_free, lk_drop_children, lk_dec] lkMpzBridgeMod.fns := by
      dsimp only [lkMpzBridgeMod]
      exact ((h1.trans (List.sublist_append_left _ lkMpzLimbPrims)).append h2).trans
        (List.sublist_append_left _ _)
    have hCore : List.Sublist [c0_mheap_free, lk_drop_children, lk_dec] lkCoreFullMod.fns := by
      dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
      exact hB.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))
    exact lkCore_sub_rtCoreEnv hCore
  exact sfL1_has_of_sub ro hnd hSub (by t_kernel_rfl) lk_dec_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_dec_sort2_grow_wp _ hDrop hFree xs m Q _ hs)

/-! ## 3. Zero-Alloc `Sort` / Explicit-`Level` Structural Equality (`lk_level_eq`, `lk_expr_eqv`) -/

/-- Zero-alloc exact `lk_level_eq` spec for `Level.zero` (`1#64`) and `Level.succ Level.zero`
(both equal and unequal pairs — ZERO `c0_mheap_malloc`, ZERO OOM!). -/
@[expose] def sfLevelEqSimpleSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (_, _, a, b, ()) m Q _ =>
    (a = b ∧ Q (1#32, ()) m) ∨
    (a ≠ b ∧ ∃ (da db : BitVec 64),
      lkLevelDataAt a da m ∧ lkLevelDataAt b db m ∧
      ((da ≠ db ∧ Q (0#32, ()) m) ∨
       (da = db ∧ isTaggedScalar a = false ∧ isTaggedScalar b = false ∧
        ∃ (ha hb : LeanObjHdr) (Ra Rb : Mem 64 → Prop),
          ha.tag = 1#8 ∧ hb.tag = 1#8 ∧
          (LeanObjHdr.bytesRep.atPtr a ha ⋆ cell64 (a + 8#64) 1#64 ⋆ Ra) m ∧
          (LeanObjHdr.bytesRep.atPtr b hb ⋆ cell64 (b + 8#64) 1#64 ⋆ Rb) m ∧
          Q (1#32, ()) m)))

private theorem sfLevelEqSimpleSpec_mono {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : sfLevelEqSimpleSpec xs m Q1 X1) (imp : ∀ r m', Q1 r m' → Q2 r m') :
    sfLevelEqSimpleSpec xs m Q2 X2 := by
  rcases xs with ⟨_, _, a, b, ⟨⟩⟩
  rcases h with ⟨h1, hq⟩ | ⟨h1, da, db, hda, hdb, hbr⟩
  · exact Or.inl ⟨h1, imp _ _ hq⟩
  · refine Or.inr ⟨h1, da, db, hda, hdb, ?_⟩
    rcases hbr with ⟨hd, hq⟩ | ⟨hd, a1, a2, ha, hb, Ra, Rb, t1, t2, m1, m2, hq⟩
    · exact Or.inl ⟨hd, imp _ _ hq⟩
    · exact Or.inr ⟨hd, a1, a2, ha, hb, Ra, Rb, t1, t2, m1, m2, imp _ _ hq⟩

theorem lk_level_eq_simple_wp (Γ : Env)
    (hData : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, sfLevelEqSimpleSpec xs m Q X → Func.wp Γ lk_level_eq.body xs m Q X := by
  dsimp [lk_level_eq]; rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_level_eq_body
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jbrk, ⟨⟩⟩ ⟨_, _⟩
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
      (fun s => (s.1, s.2, ())) (fun s => if s.1 = s.2 then 0 else 1)
      (fun s => sfLevelEqSimpleSpec (rt, pool, s.1, s.2, ()) m Q X)
      (fun _ => Eq m) emp
      (fun _L hL => by dsimp only [wp, vals, Arg.val]; exact hL (a, b) m hspec (by rw [sep_emp]))
      fun _L ⟨ca, cb⟩ m1 hs hm1 ih => ?_
    rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hs ⊢
    rcases hs with ⟨heq, hq⟩ | ⟨hne, da, db, hda, hdb, hbr⟩
    · subst heq; clear ih; sym => fsteps
    · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
        refine LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors.lkLevelDataSpec_of_at hda ?_
        apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
        refine LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors.lkLevelDataSpec_of_at hdb ?_
        rcases hbr with ⟨hdne, hq⟩ | ⟨hdeq, hnsa, hnsb, ha, hb, Ra, Rb, hta, htb, hma, hmb, hq⟩
        · clear ih; sym => fsteps
        · subst hdeq
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
            rw [ite_eq_right (by rw [hnsa]; decide)]
            refine ⟨ha, cell64 (ca + 8#64) 1#64 ⋆ Ra, by framecalc using hma, ?_⟩
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
            rw [ite_eq_right (by rw [hnsb]; decide)]
            refine ⟨hb, cell64 (cb + 8#64) 1#64 ⋆ Rb, by framecalc using hmb, ?_⟩
            rw [hta, htb]
            sym => fsteps_nogrp; ftactic =>
              have ha0 : ca + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = ca + 8#64 := by
                rw [BitVec.add_assoc]; rfl
              have hb0 : cb + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = cb + 8#64 := by
                rw [BitVec.add_assoc]; rfl
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨1#64, LeanObjHdr.bytesRep.atPtr ca ha ⋆
                Ra, by rw [ha0]; framecalc using hma, ?_⟩
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨1#64, LeanObjHdr.bytesRep.atPtr cb hb ⋆
                Rb, by rw [hb0]; framecalc using hmb, ?_⟩
              apply FC.Head.head_wp_jump rfl rfl
              exact ih (1#64, 1#64) m (by
                dsimp only; rw [ite_eq_left rfl,
                  ite_eq_right hne]; decide)
                (Or.inl ⟨rfl, hq⟩) (by rw [sep_emp])

theorem sfCanonΓL1_has_level_eq_simple (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_eq" sfLevelEqSimpleSpec := by
  have hData := sfCanonΓL1_has_level_data ro hnd
  have hTag := sfCanonΓL1_has_obj_tag ro hnd
  have hGet := sfCanonΓL1_has_ctor_get ro hnd
  have hSub : List.Sublist
      ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
        lk_name_eq, lk_level_data] ++ [lk_level_eq]) lkSfRtCoreEnv_fns := by
    have h1 : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f =>
        (["c0_mheap_malloc", "c0_mheap_free", "c0_mheap_realloc"] : List Sym).contains f.name) rfl
    have h2 : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
    have hB : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag,
      lk_ctor_get]
        lkMpzBridgeMod.fns := by
      dsimp only [lkMpzBridgeMod]
      exact ((h1.trans (List.sublist_append_left _ lkMpzLimbPrims)).append h2).trans
        (List.sublist_append_left _ _)
    have hNm : List.Sublist [lk_name_eq] lkName_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_name_eq") rfl
    have hLv : List.Sublist [lk_level_data, lk_level_eq] lkLevel_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_level_data" || f.name == "lk_level_eq") rfl
    have hCore : List.Sublist
        ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
          lk_name_eq, lk_level_data] ++ [lk_level_eq]) lkCoreFullMod.fns := by
      dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
      exact ((hB.append hNm).append hLv).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        (List.sublist_append_left _ _))))))
    exact lkCore_sub_rtCoreEnv hCore
  exact sfL1_has_of_sub ro hnd hSub (by t_kernel_rfl) lk_level_eq_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_level_eq_simple_wp _ hData hTag hGet xs m Q _ hs)

/-- Zero-alloc `lk_expr_eq_core` / `lk_expr_eqv` spec for `Expr.sort` pairs (ZERO OOM!). -/
@[expose] def sfExprEqSortSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, pool, a, b, ()) m Q _ =>
    (a = b ∧ Q (1#32, ()) m) ∨
    (a ≠ b ∧ isTaggedScalar a = false ∧ isTaggedScalar b = false ∧
     ∃ (ha hb : LeanObjHdr) (da db u v : BitVec 64) (Ra Rb : Mem 64 → Prop),
       (LeanObjHdr.bytesRep.atPtr a ha ⋆ cell64 (a + 8#64) u ⋆
        cell64 (a + 8#64 + (ha.other.setWidth 64 <<< 3)) da ⋆ Ra) m ∧
       (LeanObjHdr.bytesRep.atPtr b hb ⋆ cell64 (b + 8#64) v ⋆
        cell64 (b + 8#64 + (hb.other.setWidth 64 <<< 3)) db ⋆ Rb) m ∧
       if da.setWidth 32 ≠ db.setWidth 32 then Q (0#32, ()) m
       else ha.tag = 3#8 ∧ hb.tag = 3#8 ∧
         sfLevelEqSimpleSpec (rt, pool, u, v, ()) m Q (fun _ _ _ _ => False))

private theorem sfExprEqSortSpec_mono {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : sfExprEqSortSpec xs m Q1 X1) (imp : ∀ r m', Q1 r m' → Q2 r m') :
    sfExprEqSortSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, pool, a, b, ⟨⟩⟩
  rcases h with ⟨h1, hq⟩ | ⟨h1, h2, h3, ha, hb, da, db, u, v, Ra, Rb, m1, m2, hbr⟩
  · exact Or.inl ⟨h1, imp _ _ hq⟩
  · refine Or.inr ⟨h1, h2, h3, ha, hb, da, db, u, v, Ra, Rb, m1, m2, ?_⟩
    by_cases hhn : da.setWidth 32 ≠ db.setWidth 32
    · rw [ite_eq_left hhn] at hbr ⊢; exact imp _ _ hbr
    · rw [ite_eq_right hhn] at hbr ⊢
      exact ⟨hbr.1, hbr.2.1, sfLevelEqSimpleSpec_mono hbr.2.2 imp⟩

theorem lk_expr_eq_core_sort_wp (Γ : Env)
    (hHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hLEq : Γ.Has "lk_level_eq" sfLevelEqSimpleSpec) :
    ∀ xs m Q X,
      sfExprEqSortSpec (xs.1, xs.2.1, xs.2.2.1, xs.2.2.2.1, ()) m Q X →
      Func.wp Γ lk_expr_eq_core.body xs m Q X := by
  dsimp [lk_expr_eq_core]; rintro ⟨rt, pool, a, b, _eqBi, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_expr_eq_core_body
  rcases hspec with ⟨hab, hq⟩ | ⟨hne, hnsa, hnsb, ha, hb, da, db, u, v, Ra, Rb, hma, hmb, hbr⟩
  · cases hab; sym => fsteps
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkExprHashSpec]
      refine ⟨ha, da, cell64 (a + 8#64) u ⋆ Ra, by framecalc using hma, ?_⟩
      apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkExprHashSpec]
      refine ⟨hb, db, cell64 (b + 8#64) v ⋆ Rb, by framecalc using hmb, ?_⟩
      by_cases hhn : da.setWidth 32 ≠ db.setWidth 32
      · rw [ite_eq_left hhn] at hbr
        have hhn' : lkDataHash da ≠ lkDataHash db := hhn
        sym => fsteps
      · rw [ite_eq_right hhn] at hbr; rcases hbr with ⟨hta, htb, hlev⟩
        have hheq : lkDataHash da = lkDataHash db := Classical.not_not.mp hhn
        have hta32 : ha.tag.setWidth 32 = 3#32 := by rw [hta]; rfl
        have htb32 : hb.tag.setWidth 32 = 3#32 := by rw [htb]; rfl
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by rw [hnsa]; decide)]
          refine ⟨ha, _, by framecalc using hma, ?_⟩
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by rw [hnsb]; decide)]
          refine ⟨hb, _, by framecalc using hmb, ?_⟩
          rw [hta32, htb32]
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Jfm, ⟨⟩⟩ ⟨_, _⟩
            sym => fsteps_nogrp; ftactic =>
              have ha0 : a + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = a + 8#64 := by
                rw [BitVec.add_assoc]; rfl
              have hb0 : b + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = b + 8#64 := by
                rw [BitVec.add_assoc]; rfl
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨u, _, by rw [ha0]; framecalc using hma, ?_⟩
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨v, _, by rw [hb0]; framecalc using hmb, ?_⟩
              apply wp_call_of_spec; apply hLEq; dsimp only [vals, Arg.val]
              exact sfLevelEqSimpleSpec_mono hlev fun r m' h => by
                rcases r with ⟨rv, ⟨⟩⟩; exact FC.Head.head_wp_ret rfl h

theorem sfCanonΓL1_has_expr_eq_core_sort (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_eq_core"
      ((fun (rt, pool, a, b, _eqBi, ()) m Q X =>
        sfExprEqSortSpec (rt, pool, a, b, ()) m Q X) : Spec [i64, i64, i64, i64, i32] [i32]) := by
  have hHash := sfCanonΓL1_has_expr_hash ro hnd
  have hTag := sfCanonΓL1_has_obj_tag ro hnd
  have hGet := sfCanonΓL1_has_ctor_get ro hnd
  have hLEq := sfCanonΓL1_has_level_eq_simple ro hnd
  let coreCal : List Fn :=
    [ c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc
    , lk_obj_tag, lk_is_exclusive, lk_ctor_get, lk_nat_beq
    , lk_name_eq, lk_level_eq, lk_level_list_eq
    , lk_expr_hash, lk_expr_binder_info, lk_expr_let_nondep, lk_lit_eq
    , lk_pset_init, lk_pset_destroy, lk_pset_contains, lk_pset_insert
    , lk_mdata_eq ]
  have hSub : List.Sublist (coreCal ++ [lk_expr_eq_core]) lkSfRtCoreEnv_fns := by
    have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f =>
        (["c0_mheap_malloc", "c0_mheap_free", "c0_mheap_realloc"] : List Sym).contains f.name) rfl
    have hObj : List.Sublist [lk_obj_tag, lk_is_exclusive, lk_ctor_get] lkObj_fns :=
      list_sublist_of_filter_eq (fun f =>
        (["lk_obj_tag", "lk_is_exclusive", "lk_ctor_get"] : List Sym).contains f.name) rfl
    have hMpz : List.Sublist [lk_nat_beq] lkMpz_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_nat_beq") rfl
    have hB : List.Sublist
        [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_is_exclusive,
         lk_ctor_get, lk_nat_beq] lkMpzBridgeMod.fns := by
      dsimp only [lkMpzBridgeMod]
      exact ((hMh.trans (List.sublist_append_left _ lkMpzLimbPrims)).append hObj).append hMpz
    have hNm : List.Sublist [lk_name_eq] lkName_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_name_eq") rfl
    have hLv : List.Sublist [lk_level_eq, lk_level_list_eq] lkLevel_fns :=
      list_sublist_of_filter_eq (fun f =>
        f.name == "lk_level_eq" || f.name == "lk_level_list_eq") rfl
    have hEx : List.Sublist [lk_expr_hash, lk_expr_binder_info, lk_expr_let_nondep,
      lk_lit_eq] lkExpr_fns :=
      list_sublist_of_filter_eq (fun f =>
        (["lk_expr_hash", "lk_expr_binder_info", "lk_expr_let_nondep",
          "lk_lit_eq"] : List Sym).contains f.name) rfl
    have hHm : List.Sublist [lk_pset_init, lk_pset_destroy, lk_pset_contains, lk_pset_insert]
        lkHashMap_fns :=
      list_sublist_of_filter_eq (fun f =>
        (["lk_pset_init", "lk_pset_destroy", "lk_pset_contains",
          "lk_pset_insert"] : List Sym).contains f.name) rfl
    have hEq : List.Sublist [lk_mdata_eq, lk_expr_eq_core] lkExprEq_fns :=
      list_sublist_of_filter_eq (fun f =>
        (["lk_mdata_eq", "lk_expr_eq_core"] : List Sym).contains f.name) rfl
    have hCore : List.Sublist (coreCal ++ [lk_expr_eq_core]) lkCoreFullMod.fns := by
      dsimp only [coreCal, lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
      exact (((((hB.append hNm).append hLv).append hEx).append hHm).append hEq).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        (List.sublist_append_left _ _)))
    exact lkCore_sub_rtCoreEnv hCore
  exact sfL1_has_of_sub ro hnd hSub (by t_kernel_rfl) lk_expr_eq_core_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_expr_eq_core_sort_wp _ hHash hTag hGet hLEq xs m Q _ hs)

theorem sfCanonΓL1_has_expr_eqv_sort (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_eqv" sfExprEqSortSpec := by
  have hCore := sfCanonΓL1_has_expr_eq_core_sort ro hnd
  have hSub : List.Sublist ([lk_expr_eq_core] ++ [lk_expr_eqv]) lkSfRtCoreEnv_fns := by
    have hEq : List.Sublist [lk_expr_eq_core, lk_expr_eqv] lkExprEq_fns :=
      list_sublist_of_filter_eq (fun f =>
        f.name == "lk_expr_eq_core" || f.name == "lk_expr_eqv") rfl
    have hC : List.Sublist [lk_expr_eq_core, lk_expr_eqv] lkCoreFullMod.fns := by
      dsimp only [lkCoreFullMod, lkExprEqMod]
      exact (hEq.trans (List.sublist_append_right _ _)).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        (List.sublist_append_left _ _)))
    exact lkCore_sub_rtCoreEnv hC
  exact sfL1_has_of_sub ro hnd hSub (by t_kernel_rfl) lk_expr_eqv_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    fun ⟨rt, pool, a, b, ⟨⟩⟩ m Q hs => by
      dsimp [lk_expr_eqv]; unfold Func.wp lk_expr_eqv_body
      apply wp_call_of_spec; apply hCore; dsimp only [vals, Arg.val]
      exact sfExprEqSortSpec_mono hs fun ⟨rv, ⟨⟩⟩ m' h => FC.Head.head_wp_ret rfl h

/-! ## 4. `LkExprMap` & `LkExprPairSet` Capabilities in `sfCanonΓL1` -/

private theorem lkExprMap_sub_rtCoreEnv {fs : List Fn}
    (hCore : List.Sublist fs lkCoreFullMod.fns) {em : List Fn}
    (hEm : List.Sublist em lkExprMap_fns) :
    List.Sublist (fs ++ em) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have hL : List.Sublist fs
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
       Env.Std3CleanCacheC0.lkStd3CleanCache_fns ++
       lkWhnfCore_fns ++ lkC0pp1Util_fns ++ lkRbMap_fns ++ lkSfBufferCore_fns) :=
    hCore.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))
  exact (hL.append hEm).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _))))

theorem sfCanonΓL1_has_expr_map_init (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_map_init" lkExprMapInitSpec :=
  sfL1_has_of_sub (callees := []) (f := lk_expr_map_init) ro hnd
    (lkExprMap_sub_rtCoreEnv (List.nil_sublist _)
      (list_sublist_of_filter_eq (fun f => f.name == "lk_expr_map_init") rfl))
    (by t_kernel_rfl) lk_expr_map_init_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_map_init_wp _ xs m Q _ hs)

theorem sfCanonΓL1_has_expr_pset_init (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_pset_init" lkExprPsetInitSpec :=
  sfL1_has_of_sub (callees := []) (f := lk_expr_pset_init) ro hnd
    (lkExprMap_sub_rtCoreEnv (List.nil_sublist _)
      (list_sublist_of_filter_eq (fun f => f.name == "lk_expr_pset_init") rfl))
    (by t_kernel_rfl) lk_expr_pset_init_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_pset_init_wp _ xs m Q _ hs)

theorem sfCanonΓL1_has_expr_map_clear (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_map_clear" lkExprMapClearSpec := by
  have hDec := sfCanonΓL1_has_dec_core ro hnd
  have hCore : List.Sublist [lk_dec] lkCoreFullMod.fns := by
    have hObj : List.Sublist [lk_dec] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_dec") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
    exact hObj.trans ((List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))))
  exact sfL1_has_of_sub (callees := [lk_dec]) (f := lk_expr_map_clear) ro hnd
    (lkExprMap_sub_rtCoreEnv hCore
      (list_sublist_of_filter_eq (fun f => f.name == "lk_expr_map_clear") rfl))
    (by t_kernel_rfl) lk_expr_map_clear_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_map_clear_wp _ hDec xs m Q _ hs)

theorem sfCanonΓL1_has_expr_map_destroy (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_map_destroy" lkExprMapDestroySpec := by
  have hClr := sfCanonΓL1_has_expr_map_clear ro hnd
  have hFr := sfCanonΓL1_has_mheap_free ro hnd
  have hCore : List.Sublist [c0_mheap_free] lkCoreFullMod.fns := by
    have h1 : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f => f.name == "c0_mheap_free") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
    exact h1.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _)))))))))))
  exact sfL1_has_of_sub (callees := [c0_mheap_free, lk_expr_map_clear]) (f := lk_expr_map_destroy)
    ro hnd
    (by
      have hEm : List.Sublist [lk_expr_map_clear, lk_expr_map_destroy] lkExprMap_fns :=
        list_sublist_of_filter_eq (fun f =>
          f.name == "lk_expr_map_clear" || f.name == "lk_expr_map_destroy") rfl
      simpa using lkExprMap_sub_rtCoreEnv hCore hEm)
    (by t_kernel_rfl) lk_expr_map_destroy_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_map_destroy_wp _ hClr hFr xs m Q _ hs)

theorem sfCanonΓL1_has_expr_pset_clear (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_pset_clear" lkExprPsetClearSpec := by
  have hDec := sfCanonΓL1_has_dec_core ro hnd
  have hCore : List.Sublist [lk_dec] lkCoreFullMod.fns := by
    have hObj : List.Sublist [lk_dec] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_dec") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
    exact hObj.trans ((List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))))
  exact sfL1_has_of_sub (callees := [lk_dec]) (f := lk_expr_pset_clear) ro hnd
    (lkExprMap_sub_rtCoreEnv hCore
      (list_sublist_of_filter_eq (fun f => f.name == "lk_expr_pset_clear") rfl))
    (by t_kernel_rfl) lk_expr_pset_clear_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_pset_clear_wp _ hDec xs m Q _ hs)

theorem sfCanonΓL1_has_expr_pset_destroy (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_pset_destroy" lkExprPsetDestroySpec := by
  have hClr := sfCanonΓL1_has_expr_pset_clear ro hnd
  have hFr := sfCanonΓL1_has_mheap_free ro hnd
  have hCore : List.Sublist [c0_mheap_free] lkCoreFullMod.fns := by
    have h1 : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f => f.name == "c0_mheap_free") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
    exact h1.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _)))))))))))
  exact sfL1_has_of_sub (callees := [c0_mheap_free, lk_expr_pset_clear]) (f := lk_expr_pset_destroy)
    ro hnd
    (by
      have hEm : List.Sublist [lk_expr_pset_clear, lk_expr_pset_destroy] lkExprMap_fns :=
        list_sublist_of_filter_eq (fun f =>
          f.name == "lk_expr_pset_clear" || f.name == "lk_expr_pset_destroy") rfl
      simpa using lkExprMap_sub_rtCoreEnv hCore hEm)
    (by t_kernel_rfl) lk_expr_pset_destroy_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_pset_destroy_wp _ hClr hFr xs m Q _ hs)

theorem sfCanonΓL1_has_expr_map_rehash (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_map_rehash" lkExprMapRehashSpec := by
  have hMal := sfCanonΓL1_has_mheap_malloc ro hnd
  have hH64 := sfCanonΓL1_has_hash_u64 ro hnd
  have hFr := sfCanonΓL1_has_mheap_free ro hnd
  have hCore : List.Sublist [c0_mheap_malloc, c0_mheap_free, lk_hash_u64] lkCoreFullMod.fns := by
    have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f =>
        f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free") rfl
    have hHm : List.Sublist [lk_hash_u64] lkHashMap_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_hash_u64") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
    have hL : List.Sublist [c0_mheap_malloc, c0_mheap_free]
        ((((((c0MultiHeapMod.fns ++ lkMpzLimbPrims ++ lkObj_fns) ++ lkMpz_fns) ++
          lkName_fns) ++ lkLevel_fns) ++ lkExpr_fns)) :=
      hMh.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))
    exact (hL.append hHm).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _))))
  exact sfL1_has_of_sub (callees := [c0_mheap_malloc, c0_mheap_free, lk_hash_u64])
    (f := lk_expr_map_rehash) ro hnd
    (lkExprMap_sub_rtCoreEnv hCore
      (list_sublist_of_filter_eq (fun f => f.name == "lk_expr_map_rehash") rfl))
    (by t_kernel_rfl) lk_expr_map_rehash_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_map_rehash_wp _ hMal hH64 hFr xs m Q _ hs)

theorem sfCanonΓL1_has_expr_pset_rehash (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_pset_rehash" lkExprPsetRehashSpec := by
  have hMal := sfCanonΓL1_has_mheap_malloc ro hnd
  have hHP := sfCanonΓL1_has_hash_pair ro hnd
  have hFr := sfCanonΓL1_has_mheap_free ro hnd
  have hCore : List.Sublist [c0_mheap_malloc, c0_mheap_free, lk_hash_pair] lkCoreFullMod.fns := by
    have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f =>
        f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free") rfl
    have hHm : List.Sublist [lk_hash_pair] lkHashMap_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_hash_pair") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
    have hL : List.Sublist [c0_mheap_malloc, c0_mheap_free]
        ((((((c0MultiHeapMod.fns ++ lkMpzLimbPrims ++ lkObj_fns) ++ lkMpz_fns) ++
          lkName_fns) ++ lkLevel_fns) ++ lkExpr_fns)) :=
      hMh.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))
    exact (hL.append hHm).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _))))
  exact sfL1_has_of_sub (callees := [c0_mheap_malloc, c0_mheap_free, lk_hash_pair])
    (f := lk_expr_pset_rehash) ro hnd
    (lkExprMap_sub_rtCoreEnv hCore
      (list_sublist_of_filter_eq (fun f => f.name == "lk_expr_pset_rehash") rfl))
    (by t_kernel_rfl) lk_expr_pset_rehash_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_pset_rehash_wp _ hMal hHP hFr xs m Q _ hs)

/-- Exact non-OOM `lk_expr_map_find` miss spec: either `cap = 0` OR probing from `idx0` hits an
empty slot (`state = 0`) while visiting only hash-distinct slots (`keyHash ≠ kh`) — ZERO OOM! -/
@[expose] def sfExprMapFindMissSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_, _, p, key, ()) m Q _ =>
    ∃ (entries cap len : BitVec 64) (R : Mem 64 → Prop),
      (lkExprMapHdrMem p entries cap len ⋆ R) m ∧
      if cap = 0#64 ∨ entries = 0#64 then Q (0#64, ()) m
      else
        ∃ (hdr : LeanObjHdr) (d : BitVec 64) (Fk : Mem 64 → Prop)
          (es : List LkExprMapEntryVal) (Rb : Mem 64 → Prop),
          (LeanObjHdr.bytesRep.atPtr key hdr ⋆
           cell64 (key + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ Fk) m ∧
          es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧
          (lkExprMapEntriesMem entries es ⋆ Rb) m ∧
          (∀ e ∈ es, e.state ≠ 0#32 → e.keyHash ≠ lkDataHash d) ∧
          Q (0#64, ()) m

private theorem bv64_and_sub1_lt_sf (x cap : BitVec 64) (h : cap ≠ 0#64) :
    (x &&& (cap - 1#64)).toNat < cap.toNat := by
  have hpos : 0 < cap.toNat := by
    by_cases h0 : cap.toNat = 0
    · exact absurd (BitVec.eq_of_toNat_eq h0) h
    · omega
  have hsub : (cap - 1#64).toNat = cap.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega)]; rfl
  rw [BitVec.toNat_and, hsub]
  have := Nat.and_le_right (n := x.toNat) (m := cap.toNat - 1); omega

theorem lk_expr_map_find_miss_wp (Γ : Env)
    (hHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hH64 : Γ.Has "lk_hash_u64"
      LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers.lkHashU64Spec) :
    ∀ xs m Q X, sfExprMapFindMissSpec xs m Q X → Func.wp Γ lk_expr_map_find.body xs m Q X := by
  dsimp [lk_expr_map_find]; rintro ⟨rt, pool, p, key, ⟨⟩⟩ m Q X ⟨entries, cap, len, R, hm, hbr⟩
  unfold Func.wp lk_expr_map_find_body
  by_cases h0 : cap = 0#64 ∨ entries = 0#64
  · rw [ite_eq_left h0] at hbr; unfold lkExprMapHdrMem at hm
    rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases hc : cap = 0#64; · subst hc; sym => fsteps
      sym => fsteps
  · rw [ite_eq_right h0] at hbr; have ⟨hcap0, hent0⟩ := not_or.mp h0
    rcases hbr with ⟨hdr, d, Fk, es, Rb, hmk, hesLen, hcapLt, hmb, hkhNe, hQ⟩
    unfold lkExprMapHdrMem at hm
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkExprHashSpec]
      refine ⟨hdr, d, Fk, hmk, ?_⟩
      apply wp_call_of_spec; apply hH64
      dsimp only [vals, Arg.val,
        LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers.lkHashU64Spec]
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
          (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
          (fun s => s.2.toNat ≤ cap.toNat ∧ s.1.toNat < cap.toNat)
          (fun _ => Eq m) emp
          (fun _L hL =>
            hL (LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers.lkHashU64 ((lkDataHash
              d).setWidth 64) &&& (cap - 1#64), 0#64) m
              ⟨Nat.zero_le _, bv64_and_sub1_lt_sf _ _ hcap0⟩ (by rw [sep_emp]))
          fun _L ⟨idx, step⟩ m1 ⟨hsle, hilt⟩ hm1 ih => ?_
        rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hsle hilt ⊢
        by_cases hslt : step.toNat < cap.toNat
        · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
          have hidxB : idx.toNat < es.length := by omega
          have hstep1 := bv64_add1_toNat (a := step) (by omega)
          have hmul : idx * 24#64 = BitVec.ofNat 64 (idx.toNat * 24) :=
            sfBv64MulEq idx 24 (by decide) (by omega)
          have hcat : es = es.take idx.toNat ++ es[idx.toNat]'hidxB :: es.drop (idx.toNat + 1) := by
            have := (List.take_append_drop idx.toNat es).symm
            rw [List.drop_eq_getElem_cons hidxB] at this; exact this
          have hmb1 : (lkExprMapEntriesMem entries (es.take idx.toNat ++
              es[idx.toNat]'hidxB :: es.drop (idx.toNat + 1)) ⋆ Rb) m := hcat ▸ hmb
          rw [lkExprMapEntriesMem_append, List.length_take_of_le (by omega),
            lkExprMapEntriesMem, ← hmul] at hmb1
          let ent := es[idx.toNat]'hidxB
          have hEntMem : (ent.atPtr (entries + idx * 24#64) ⋆
              (lkExprMapEntriesMem entries (es.take idx.toNat) ⋆
               lkExprMapEntriesMem (entries + idx * 24#64 + 24#64)
                 (es.drop (idx.toNat + 1)) ⋆ Rb)) m := by
            dsimp only [ent]; framecalc using hmb1
          unfold LkExprMapEntryVal.atPtr at hEntMem
          by_cases hst0 : ent.state = 0#32
          · rw [hst0] at hEntMem; clear ih; sym => fsteps
          · have hneKh : ent.keyHash ≠ lkDataHash d :=
              hkhNe ent (List.getElem_mem hidxB) hst0
            have hih := ih ((idx + 1#64) &&& (cap - 1#64), step + 1#64) m
              (by dsimp only; rw [hstep1]; omega)
              ⟨by dsimp only; rw [hstep1]; omega, bv64_and_sub1_lt_sf _ _ hcap0⟩ (by rw [sep_emp])
            clear ih; sym => fsteps
        · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
          clear ih; sym => fsteps

private theorem bv64_and15_toNat (x : BitVec 64) : (x &&& 15#64).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem sf_list_set_eq {α : Type _} (xs : List α) (i : Nat) (x : α) (hi : i < xs.length) :
    xs.set i x = xs.take i ++ x :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => cases hi
  | cons hd tl ih =>
    cases i with
    | zero => rfl
    | succ i => simp [List.set, List.take, List.drop, ih i (Nat.lt_of_succ_lt_succ hi)]

private theorem bv64_and15_step (idx : BitVec 64) (k : Nat) (hk : k < 16) :
    (((idx + 1#64) &&& 15#64) + BitVec.ofNat 64 k) &&& 15#64 =
      (idx + BitVec.ofNat 64 (k + 1)) &&& 15#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [bv64_and15_toNat, bv64_and15_toNat, BitVec.toNat_add, BitVec.toNat_add,
    bv64_and15_toNat, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  rw [show (1 : Nat) % 2 ^ 64 = 1 by decide]
  have h1 : idx.toNat < 2 ^ 64 := idx.isLt
  have h2 : (idx.toNat + 1) % 2 ^ 64 % 16 = (idx.toNat + 1) % 16 := by
    have hdiv : 16 ∣ 2 ^ 64 := by decide
    exact Nat.mod_mod_of_dvd _ hdiv
  have h3 : (idx.toNat + (k + 1) % 2 ^ 64) % 2 ^ 64 % 16 = (idx.toNat + k + 1) % 16 := by
    have hdiv : 16 ∣ 2 ^ 64 := by decide
    have hk1 : (k + 1) % 2 ^ 64 = k + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hk1, Nat.mod_mod_of_dvd _ hdiv]; omega
  rw [h2, h3, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  have hdiv : 16 ∣ 2 ^ 64 := by decide
  rw [Nat.mod_mod_of_dvd _ hdiv]
  omega

/-- Exact non-OOM `lk_expr_map_insert` spec for inserting a hash-fresh key (`∀ used, keyHash ≠ kh`)
into either an empty (`cap = 0`, `¬ MultiMayOom regs 384`) or under-loaded (`cap = 16`, `len < 8`)
map. -/
@[expose] def sfExprMapInsertFreshSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _, p, key, val, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (entries cap len : BitVec 64)
      (es : List LkExprMapEntryVal) (oldAllocCap : Nat) (R : Mem 64 → Prop)
      (hKey : LeanObjHdr) (dKey : BitVec 64) (Fk : Mem 64 → Prop),
      (entries = 0#64 ∧ cap = 0#64 ∧ len = 0#64 ∧ ¬ MultiMayOom regs 384 ∨
       entries ≠ 0#64 ∧ cap = 16#64 ∧ es.length = 16 ∧ len.toNat < 8 ∧
         (∃ e ∈ es, e.state = 0#32) ∧
         (∀ e ∈ es, e.state ≠ 0#32 → e.keyHash ≠ lkDataHash dKey)) ∧
      (MultiHeapInv rt regs live ⋆ lkExprMapHdrMem p entries cap len ⋆
       lkExprMapBufFoot entries cap es oldAllocCap ⋆ R) m ∧
      (LeanObjHdr.bytesRep.atPtr key hKey ⋆
       cell64 (key + 8#64 + (hKey.other.setWidth 64 <<< 3)) dKey ⋆ Fk) m ∧
      (∀ (regs1 : List RegionEntry) (live1 : AllocMap) (ne : BitVec 64)
         (nes : List LkExprMapEntryVal) (nAlloc : Nat) (m1 : Mem 64),
        SameRegionsGeom regs regs1 →
        ((entries = 0#64 ∧ live1 = AllocMap.insert live ne nAlloc ∧
          ne ≠ 0#64 ∧ ne.toNat % 16 = 0 ∧ live ne = none ∧ 384 ≤ nAlloc ∧ nAlloc ≤ 2 ^ 64 ∧
          nes.length = 16 ∧ (∀ e ∈ nes, e.state = 0#32)) ∨
         (entries ≠ 0#64 ∧ regs1 = regs ∧ live1 = live ∧ ne = entries ∧
          nAlloc = oldAllocCap ∧ nes = es)) →
        (MultiHeapInv rt regs1 live1 ⋆ lkExprMapHdrMem p ne 16#64 len ⋆
         lkExprMapBufFoot ne 16#64 nes nAlloc ⋆ R) m1 →
        (LeanObjHdr.bytesRep.atPtr key hKey ⋆
         cell64 (key + 8#64 + (hKey.other.setWidth 64 <<< 3)) dKey ⋆ Fk) m1 ∧
        ∀ (slotIdx : Nat) (hLt : slotIdx < nes.length),
          (nes[slotIdx]'hLt).state = 0#32 →
          sfCps lkIncSpec (key, ()) (fun () m2 =>
            sfCps lkIncSpec (val, ()) (fun () m3 =>
              ∃ R3, (lkExprMapHdrMem p ne 16#64 len ⋆
                     lkExprMapBufFoot ne 16#64 nes nAlloc ⋆ R3) m3 ∧
              ∀ m4, (lkExprMapHdrMem p ne 16#64 (len + 1#64) ⋆
                     lkExprMapBufFoot ne 16#64
                       (nes.set slotIdx ⟨key, val, lkDataHash dKey, 1#32⟩) nAlloc ⋆ R3) m4 →
                Q (1#32, ()) m4) m2) m1)

theorem lk_expr_map_insert_fresh_wp (Γ : Env)
    (hReh : Γ.Has "lk_expr_map_rehash" lkExprMapRehashSpec)
    (hHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hH64 : Γ.Has "lk_hash_u64"
      LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers.lkHashU64Spec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, sfExprMapInsertFreshSpec xs m Q X → Func.wp Γ lk_expr_map_insert.body xs m Q X := by
  dsimp [lk_expr_map_insert]
  rintro ⟨rt, pool, p, key, val, ⟨⟩⟩ m Q X
    ⟨regs, live, entries, cap, len, es, oldAllocCap, R, hKey, dKey, Fk,
     hcase, hm, hmk, hCont⟩
  unfold Func.wp lk_expr_map_insert_body
  have hIncMono : SfSpecMono lkIncSpec := fun _ _ _ _ _ _ h imp =>
    LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors.lkIncSpec_mono h imp
  have hmCap : (cell64 (p + 8#64) cap ⋆ (cell64 p entries ⋆ cell64 (p + 16#64) len ⋆
      MultiHeapInv rt regs live ⋆ lkExprMapBufFoot entries cap es oldAllocCap ⋆ R)) m := by
    unfold lkExprMapHdrMem at hm; framecalc using hm
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jreh, ⟨⟩⟩ ⟨hJreh, _⟩; dsimp only [Blocks.get] at hJreh
    have hProbe : ∀ (regs1 : List RegionEntry) (live1 : AllocMap) (ne : BitVec 64)
        (nes : List LkExprMapEntryVal) (nAlloc : Nat) (m1 : Mem 64),
        SameRegionsGeom regs regs1 →
        ne ≠ 0#64 → nes.length = 16 →
        (∃ e ∈ nes, e.state = 0#32) →
        (∀ e ∈ nes, e.state ≠ 0#32 → e.keyHash ≠ lkDataHash dKey) →
        ((entries = 0#64 ∧ live1 = AllocMap.insert live ne nAlloc ∧
          ne ≠ 0#64 ∧ ne.toNat % 16 = 0 ∧ live ne = none ∧ 384 ≤ nAlloc ∧ nAlloc ≤ 2 ^ 64 ∧
          nes.length = 16 ∧ (∀ e ∈ nes, e.state = 0#32)) ∨
         (entries ≠ 0#64 ∧ regs1 = regs ∧ live1 = live ∧ ne = entries ∧
          nAlloc = oldAllocCap ∧ nes = es)) →
        (MultiHeapInv rt regs1 live1 ⋆ lkExprMapHdrMem p ne 16#64 len ⋆
         lkExprMapBufFoot ne 16#64 nes nAlloc ⋆ R) m1 →
        _Jreh (16#64, ()) m1 := by
      intro regs1 live1 ne nes nAlloc m1 hgeom1 hne0 hnesLen
        ⟨e0, he0Mem, he0St⟩ hkhNe hbranch hm1
      obtain ⟨hmk1, hSlotK⟩ := hCont regs1 live1 ne nes nAlloc m1 hgeom1 hbranch hm1
      apply hJreh; clear hJreh
      apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkExprHashSpec]
      refine ⟨hKey, dKey, Fk, hmk1, ?_⟩
      have hmHdr1 : (cell64 p ne ⋆ (cell64 (p + 8#64) 16#64 ⋆ cell64 (p + 16#64) len ⋆
          MultiHeapInv rt regs1 live1 ⋆ lkExprMapBufFoot ne 16#64 nes nAlloc ⋆ R)) m1 := by
        unfold lkExprMapHdrMem at hm1; framecalc using hm1
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hH64
        dsimp only [vals, Arg.val,
          LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers.lkHashU64Spec]
        sym => fsteps_nogrp; ftactic =>
          refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
            (fun s => (s.1, s.2, ())) (fun s => 16 - s.2.toNat)
            (fun s => s.2.toNat ≤ 16 ∧ s.1.toNat < 16 ∧
              ∃ k < 16 - s.2.toNat,
                let j := ((s.1 + BitVec.ofNat 64 k) &&& 15#64).toNat
                ∃ hLt : j < nes.length, (nes[j]'hLt).state = 0#32)
            (fun _ => Eq m1) emp
            (fun _L hL => by
              let idx0 := LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers.lkHashU64
                ((lkDataHash dKey).setWidth 64) &&& 15#64
              have hidx0Lt : idx0.toNat < 16 := by rw [bv64_and15_toNat]; omega
              refine hL (idx0, 0#64) m1 ⟨Nat.zero_le _, hidx0Lt, ?_⟩ (by rw [sep_emp])
              obtain ⟨i0, hi0Lt, hi0Eq⟩ := List.getElem_of_mem he0Mem
              let k := (i0 + 16 - idx0.toNat) % 16
              have hkLt16 : k < 16 := Nat.mod_lt _ (by decide)
              refine ⟨k, by change k < 16 - 0; omega, ?_⟩
              have hjEq : ((idx0 + BitVec.ofNat 64 k) &&& 15#64).toNat = i0 := by
                rw [bv64_and15_toNat, BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : idx0.toNat + k < 2 ^ 64)]
                dsimp only [k]; omega
              exact ⟨by rw [hjEq]; exact hi0Lt, by simp only [hjEq]; rw [hi0Eq]; exact he0St⟩)
            fun _L ⟨idx, step⟩ m2 ⟨hsle, hilt, k, hkLt, hJLt, hJSt⟩ hm2 ih => ?_
          rw [sep_emp] at hm2; subst hm2; dsimp only [Blocks.get] at hsle hilt hkLt ⊢
          have hslt : step.toNat < 16 := by omega
          have hult : step.ult 16#64 = true := by simp [BitVec.ult, hslt]
          have hidxB : idx.toNat < nes.length := by omega
          have hstep1 := bv64_add1_toNat (a := step) (by omega)
          have hmul : idx * 24#64 = BitVec.ofNat 64 (idx.toNat * 24) :=
            sfBv64MulEq idx 24 (by decide) (by omega)
          have hFoot1 : (lkExprMapEntriesMem ne nes ⋆
              (region (ne + BitVec.ofNat 64 (16 * 24)) (nAlloc - 16 * 24) ⋆
               MultiHeapInv rt regs1 live1 ⋆ lkExprMapHdrMem p ne 16#64 len ⋆ R)) m1 := by
            unfold lkExprMapBufFoot at hm1; rw [ite_eq_right hne0] at hm1; framecalc using hm1
          have hcat : nes =
            nes.take idx.toNat ++ nes[idx.toNat]'hidxB :: nes.drop (idx.toNat + 1) := by
            have := (List.take_append_drop idx.toNat nes).symm
            rw [List.drop_eq_getElem_cons hidxB] at this; exact this
          have hmb1 : (lkExprMapEntriesMem ne (nes.take idx.toNat ++
              nes[idx.toNat]'hidxB :: nes.drop (idx.toNat + 1)) ⋆
              (region (ne + BitVec.ofNat 64 (16 * 24)) (nAlloc - 16 * 24) ⋆
               MultiHeapInv rt regs1 live1 ⋆ lkExprMapHdrMem p ne 16#64 len ⋆ R)) m1 :=
            hcat ▸ hFoot1
          rw [lkExprMapEntriesMem_append, List.length_take_of_le (by omega),
            lkExprMapEntriesMem, ← hmul] at hmb1
          let ent := nes[idx.toNat]'hidxB
          have hEntMem : (ent.atPtr (ne + idx * 24#64) ⋆
              (lkExprMapEntriesMem ne (nes.take idx.toNat) ⋆
               lkExprMapEntriesMem (ne + idx * 24#64 + 24#64) (nes.drop (idx.toNat + 1)) ⋆
               region (ne + BitVec.ofNat 64 (16 * 24)) (nAlloc - 16 * 24) ⋆
               MultiHeapInv rt regs1 live1 ⋆ lkExprMapHdrMem p ne 16#64 len ⋆ R)) m1 := by
            dsimp only [ent]; framecalc using hmb1
          unfold LkExprMapEntryVal.atPtr at hEntMem
          by_cases hst0 : ent.state = 0#32
          · clear ih
            have hK := hSlotK idx.toNat hidxB hst0
            rw [hst0] at hEntMem
            sym => fsteps_nogrp; ftactic =>
              refine sf_wp_call_m hInc hIncMono hK fun () m2 h2 => ?_
              refine sf_wp_call_m hInc hIncMono h2 fun () m3 ⟨R3, hm3, hk4⟩ => ?_
              have hFoot3 : (lkExprMapEntriesMem ne nes ⋆
                  (lkExprMapHdrMem p ne 16#64 len ⋆
                   region (ne + BitVec.ofNat 64 (16 * 24)) (nAlloc - 16 * 24) ⋆ R3)) m3 := by
                unfold lkExprMapBufFoot at hm3; rw [ite_eq_right hne0] at hm3; framecalc using hm3
              have hm3a : (lkExprMapEntriesMem ne (nes.take idx.toNat ++
                  nes[idx.toNat]'hidxB :: nes.drop (idx.toNat + 1)) ⋆
                  (lkExprMapHdrMem p ne 16#64 len ⋆
                   region (ne + BitVec.ofNat 64 (16 * 24)) (nAlloc - 16 * 24) ⋆ R3)) m3 :=
                hcat ▸ hFoot3
              rw [lkExprMapEntriesMem_append, List.length_take_of_le (by omega),
                lkExprMapEntriesMem, ← hmul] at hm3a
              have hm3b : (ent.atPtr (ne + idx * 24#64) ⋆
                  (lkExprMapHdrMem p ne 16#64 len ⋆
                   lkExprMapEntriesMem ne (nes.take idx.toNat) ⋆
                   lkExprMapEntriesMem (ne + idx * 24#64 + 24#64) (nes.drop (idx.toNat + 1)) ⋆
                   region (ne + BitVec.ofNat 64 (16 * 24)) (nAlloc - 16 * 24) ⋆ R3)) m3 := by
                dsimp only [ent]; framecalc using hm3a
              unfold LkExprMapEntryVal.atPtr lkExprMapHdrMem at hm3b
              sym => fsteps; tactic =>
                unfold lkExprMapHdrMem lkExprMapBufFoot; rw [ite_eq_right hne0]
                have hset : nes.set idx.toNat ⟨key, val, lkDataHash dKey, 1#32⟩ =
                    nes.take idx.toNat ++
                    ⟨key, val, lkDataHash dKey, 1#32⟩ :: nes.drop (idx.toNat + 1) :=
                  sf_list_set_eq nes idx.toNat ⟨key, val, lkDataHash dKey, 1#32⟩ hidxB
                rw [hset, lkExprMapEntriesMem_append, List.length_take_of_le (by omega),
                  lkExprMapEntriesMem, ← hmul]
                unfold LkExprMapEntryVal.atPtr; framecalc
          · have hkPos : 0 < k := by
              by_cases hk0 : k = 0
              · subst hk0
                have hjEq : ((idx + BitVec.ofNat 64 0) &&& 15#64).toNat = idx.toNat := by
                  rw [bv64_and15_toNat, BitVec.add_zero]; exact Nat.mod_eq_of_lt hilt
                simp only [hjEq] at hJSt; exact absurd hJSt hst0
              · omega
            have hneKh : ent.keyHash ≠ lkDataHash dKey :=
              hkhNe ent (List.getElem_mem hidxB) hst0
            have hih : _L (((idx + 1#64) &&& 15#64), step + 1#64, ()) m1 := by
              refine ih (((idx + 1#64) &&& 15#64), step + 1#64) m1
                (by dsimp only; rw [hstep1]; omega)
                ⟨by dsimp only; rw [hstep1]; omega,
                 by dsimp only; rw [bv64_and15_toNat]; omega,
                 k - 1, by dsimp only; rw [hstep1]; omega, ?_⟩ (by rw [sep_emp])
              have hstepEq : (((idx + 1#64) &&& 15#64) + BitVec.ofNat 64 (k - 1)) &&& 15#64 =
                  (idx + BitVec.ofNat 64 k) &&& 15#64 := by
                have := bv64_and15_step idx (k - 1) (by omega)
                rwa [Nat.sub_add_cancel hkPos] at this
              exact ⟨by rw [hstepEq]; exact hJLt, by simp only [hstepEq]; exact hJSt⟩
            clear ih; sym => fsteps
    clear hJreh
    rcases hcase with ⟨rfl, rfl, rfl, hno⟩ | ⟨hne0, rfl, hesLen, hlenLt, hEx0, hkhNe⟩
    · have hmHdr : (cell64 (p + 8#64) 0#64 ⋆ (cell64 p 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
          MultiHeapInv rt regs live ⋆ lkExprMapBufFoot 0#64 0#64 es oldAllocCap ⋆ R)) m := by
        unfold lkExprMapHdrMem at hm; framecalc using hm
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hReh; dsimp only [vals, Arg.val, lkExprMapRehashSpec]
        refine ⟨regs, live, 0#64, 0#64, 0#64, es, oldAllocCap, R,
          fun h => absurd rfl h, hm, fun ok m1 hres => ?_⟩
        rcases hres with ⟨rfl, hbad, _⟩ | ⟨rfl, _, _, _, _, regs1, ne, nes, nAlloc,
            hgeom1, hne, hal, hnone, hle, hfit, hnesLen, _, hSt01, hIff, hm1⟩
        · rcases hbad with h | h | h | h | h
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact absurd h hno
        · have hall0 : ∀ e ∈ nes, e.state = 0#32 := by
            intro e he
            rcases hSt01 e he with h0 | h1
            · exact h0
            · exfalso
              have := (hIff e.key e.val e.keyHash).mp ⟨e, he, h1, rfl, rfl, rfl⟩
              exact this.1 rfl
          have hex0 : ∃ e ∈ nes, e.state = 0#32 := by
            rcases hnes : nes with _ | ⟨e0, _⟩
            · simp [hnes] at hnesLen
            · exact ⟨e0, List.mem_cons_self, hall0 e0 (hnes ▸ List.mem_cons_self)⟩
          have hGo :=
            hProbe regs1 (AllocMap.insert live ne nAlloc) ne nes nAlloc m1 hgeom1 hne hnesLen
            hex0 (fun e he hne0 => absurd (hall0 e he) hne0)
            (Or.inl ⟨rfl, rfl, hne, hal, hnone, hle, hfit, hnesLen, hall0⟩)
            (by simpa using hm1)
          clear hProbe hCont
          have hmHdr1 : (cell64 (p + 8#64) 16#64 ⋆
              (MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
               cell64 p ne ⋆ cell64 (p + 16#64) 0#64 ⋆
               lkExprMapBufFoot ne 16#64 nes nAlloc ⋆ R)) m1 := by
            unfold lkExprMapHdrMem at hm1; framecalc using hm1
          sym => fsteps
    · have hmHdr : (cell64 (p + 8#64) 16#64 ⋆ cell64 (p + 16#64) len ⋆
          (cell64 p entries ⋆ MultiHeapInv rt regs live ⋆
           lkExprMapBufFoot entries 16#64 es oldAllocCap ⋆ R)) m := by
        unfold lkExprMapHdrMem at hm; framecalc using hm
      have hnotGrow : (16#64 : BitVec 64).ult ((len + 1#64) * 2#64) = false := by
        unfold BitVec.ult
        have h1 : (len + 1#64).toNat = len.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have h2 : ((len + 1#64) * 2#64).toNat = (len.toNat + 1) * 2 := by
          rw [BitVec.toNat_mul, h1, show (2#64 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        rw [h2]; change decide (16 < (len.toNat + 1) * 2) = false; exact decide_eq_false (by omega)
      have hGo := hProbe regs live entries es oldAllocCap m
        ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hne0
        hesLen hEx0 hkhNe (Or.inr ⟨hne0, rfl, rfl, rfl, rfl, rfl⟩) hm
      have hmLen : (cell64 (p + 16#64) len ⋆
          (cell64 p entries ⋆ cell64 (p + 8#64) 16#64 ⋆ MultiHeapInv rt regs live ⋆
           lkExprMapBufFoot entries 16#64 es oldAllocCap ⋆ R)) m := by
        framecalc using hmHdr
      clear hProbe hCont hm hmCap hmHdr
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_state1 (t := i64) (α := BitVec 64) (fun c => c)
          (fun c m' => c = 16#64 ∧ m' = m)
          (fun _ c m' ⟨hc, hm'⟩ => by
            subst hc; subst hm'; rw [Blocks.get_here, wp_jump]; exact hGo)
          (fun _Jsub hJsub => by
            have hGo' : _Jsub (16#64, ()) m := hJsub 16#64 m ⟨rfl, rfl⟩
            clear hJsub hGo
            sym => fsteps_nogrp)

theorem sfCanonΓL1_has_expr_map_find_miss (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_map_find" sfExprMapFindMissSpec := by
  have hHash := sfCanonΓL1_has_expr_hash ro hnd
  have hH64 := sfCanonΓL1_has_hash_u64 ro hnd
  have hCore : List.Sublist [lk_expr_hash, lk_hash_u64, lk_expr_eqv] lkCoreFullMod.fns := by
    have hEx : List.Sublist [lk_expr_hash] lkExpr_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_expr_hash") rfl
    have hHm : List.Sublist [lk_hash_u64] lkHashMap_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_hash_u64") rfl
    have hEq : List.Sublist [lk_expr_eqv] lkExprEq_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_expr_eqv") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod]
    exact (((hEx.trans (List.sublist_append_right _ _)).append hHm).append hEq).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _)))
  exact sfL1_has_of_sub (callees := [lk_expr_hash, lk_hash_u64, lk_expr_eqv])
    (f := lk_expr_map_find) ro hnd
    (lkExprMap_sub_rtCoreEnv hCore
      (list_sublist_of_filter_eq (fun f => f.name == "lk_expr_map_find") rfl))
    (by t_kernel_rfl) lk_expr_map_find_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_map_find_miss_wp _ hHash hH64 xs m Q _ hs)

theorem sfCanonΓL1_has_expr_map_insert_fresh (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_map_insert" sfExprMapInsertFreshSpec := by
  have hReh := sfCanonΓL1_has_expr_map_rehash ro hnd
  have hHash := sfCanonΓL1_has_expr_hash ro hnd
  have hH64 := sfCanonΓL1_has_hash_u64 ro hnd
  have hInc := sfCanonΓL1_has_inc ro hnd
  have hCore : List.Sublist [lk_inc, lk_dec, lk_expr_hash, lk_hash_u64, lk_expr_eqv]
      lkCoreFullMod.fns := by
    have hObj : List.Sublist [lk_inc, lk_dec] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_inc" || f.name == "lk_dec") rfl
    have hEx : List.Sublist [lk_expr_hash] lkExpr_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_expr_hash") rfl
    have hHm : List.Sublist [lk_hash_u64] lkHashMap_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_hash_u64") rfl
    have hEq : List.Sublist [lk_expr_eqv] lkExprEq_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_expr_eqv") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
    have hL : List.Sublist [lk_inc, lk_dec]
        ((((c0MultiHeapMod.fns ++ lkMpzLimbPrims ++ lkObj_fns) ++ lkMpz_fns) ++
          lkName_fns) ++ lkLevel_fns) :=
      hObj.trans ((List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))
    exact (((hL.append hEx).append hHm).append hEq).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))
  exact sfL1_has_of_sub
    (callees := [lk_inc, lk_dec, lk_expr_hash, lk_hash_u64, lk_expr_eqv, lk_expr_map_rehash])
    (f := lk_expr_map_insert) ro hnd
    (by
      have hEm : List.Sublist [lk_expr_map_rehash, lk_expr_map_insert] lkExprMap_fns :=
        list_sublist_of_filter_eq (fun f =>
          f.name == "lk_expr_map_rehash" || f.name == "lk_expr_map_insert") rfl
      simpa using lkExprMap_sub_rtCoreEnv hCore hEm)
    (by t_kernel_rfl) lk_expr_map_insert_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_expr_map_insert_fresh_wp _ hReh hHash hH64 hInc xs m Q _ hs)

/-- Exact zero-alloc `lk_expr_pset_contains` spec on an empty (`cap = 0`) pair set. -/
@[expose] def sfExprPsetContainsEmptySpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (_, _, s, t, u, ()) m Q _ =>
    ∃ (entries len : BitVec 64) (R : Mem 64 → Prop)
      (hT hU : LeanObjHdr) (dT dU : BitVec 64) (Ft Fu : Mem 64 → Prop),
      (lkExprPsetHdrMem s entries 0#64 len ⋆ R) m ∧
      (LeanObjHdr.bytesRep.atPtr t hT ⋆
       cell64 (t + 8#64 + (hT.other.setWidth 64 <<< 3)) dT ⋆ Ft) m ∧
      (LeanObjHdr.bytesRep.atPtr u hU ⋆
       cell64 (u + 8#64 + (hU.other.setWidth 64 <<< 3)) dU ⋆ Fu) m ∧
      Q (0#32, ()) m

theorem sfCanonΓL1_has_expr_pset_contains_ordered_empty (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_pset_contains_ordered"
      ((fun (_, _, s, _, _, ()) m Q _ =>
        ∃ (entries len : BitVec 64) (R : Mem 64 → Prop),
          (lkExprPsetHdrMem s entries 0#64 len ⋆ R) m ∧ Q (0#32, ()) m) :
        Spec [i64, i64, i64, i64, i64] [i32]) := by
  have hCore : List.Sublist [lk_expr_hash, lk_hash_pair, lk_expr_eqv] lkCoreFullMod.fns := by
    have hEx : List.Sublist [lk_expr_hash] lkExpr_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_expr_hash") rfl
    have hHm : List.Sublist [lk_hash_pair] lkHashMap_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_hash_pair") rfl
    have hEq : List.Sublist [lk_expr_eqv] lkExprEq_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_expr_eqv") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod]
    exact (((hEx.trans (List.sublist_append_right _ _)).append hHm).append hEq).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _)))
  exact sfL1_has_of_sub (callees := [lk_expr_hash, lk_hash_pair, lk_expr_eqv])
    (f := lk_expr_pset_contains_ordered) ro hnd
    (lkExprMap_sub_rtCoreEnv hCore
      (list_sublist_of_filter_eq (fun f => f.name == "lk_expr_pset_contains_ordered") rfl))
    (by t_kernel_rfl) lk_expr_pset_contains_ordered_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    fun ⟨_, _, s, _, _, ⟨⟩⟩ m Q ⟨entries, len, R, hm, hQ⟩ => by
      dsimp [lk_expr_pset_contains_ordered]; unfold Func.wp lk_expr_pset_contains_ordered_body
      unfold lkExprPsetHdrMem at hm; sym => fsteps

theorem sfCanonΓL1_has_expr_pset_contains_empty (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_pset_contains" sfExprPsetContainsEmptySpec := by
  have hHash := sfCanonΓL1_has_expr_hash ro hnd
  have hOrd := sfCanonΓL1_has_expr_pset_contains_ordered_empty ro hnd
  have hCore : List.Sublist [lk_expr_hash] lkCoreFullMod.fns := by
    have hEx : List.Sublist [lk_expr_hash] lkExpr_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_expr_hash") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod]
    exact (hEx.trans (List.sublist_append_right _ _)).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))
  exact sfL1_has_of_sub (callees := [lk_expr_hash, lk_expr_pset_contains_ordered])
    (f := lk_expr_pset_contains) ro hnd
    (by
      have hEm : List.Sublist [lk_expr_pset_contains_ordered,
        lk_expr_pset_contains] lkExprMap_fns :=
        list_sublist_of_filter_eq (fun f =>
          f.name == "lk_expr_pset_contains_ordered" || f.name == "lk_expr_pset_contains") rfl
      simpa using lkExprMap_sub_rtCoreEnv hCore hEm)
    (by t_kernel_rfl) lk_expr_pset_contains_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    fun ⟨_, _, s, t, u, ⟨⟩⟩ m Q ⟨entries, len, R, hT, hU, dT, dU, Ft, Fu, hm, hmt, hmu, hQ⟩ => by
      dsimp [lk_expr_pset_contains]; unfold Func.wp lk_expr_pset_contains_body
      apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkExprHashSpec]
      refine ⟨hT, dT, Ft, hmt, ?_⟩
      apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkExprHashSpec]
      refine ⟨hU, dU, Fu, hmu, ?_⟩
      by_cases hlt : (lkDataHash dT).ult (lkDataHash dU) = true
      · sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hOrd; dsimp only [vals, Arg.val]
          exact ⟨entries, len, R, hm, by sym => fsteps⟩
      · have hltf : (lkDataHash dT).ult (lkDataHash dU) = false := Bool.eq_false_iff.mpr hlt
        by_cases hgt : (lkDataHash dU).ult (lkDataHash dT) = true
        · sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hOrd; dsimp only [vals, Arg.val]
            exact ⟨entries, len, R, hm, by sym => fsteps⟩
        · have hgtf : (lkDataHash dU).ult (lkDataHash dT) = false := Bool.eq_false_iff.mpr hgt
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hOrd; dsimp only [vals, Arg.val]
            refine ⟨entries, len, R, hm, ?_⟩
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hOrd; dsimp only [vals, Arg.val]
              exact ⟨entries, len, R, hm, by sym => fsteps⟩

/-- Exact non-OOM `lk_expr_pset_insert` spec for inserting `(t, u)` with `ht ≤ hu` into an empty
(`entries = 0, cap = 0, len = 0`, `¬ MultiMayOom regs 512`) pair set! -/
@[expose] def sfExprPsetInsertEmptySpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _, s, t, u, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop)
      (hT hU : LeanObjHdr) (dT dU : BitVec 64) (Ft Fu : Mem 64 → Prop),
      ¬ MultiMayOom regs 512 ∧
      (lkDataHash dT).ule (lkDataHash dU) = true ∧
      (MultiHeapInv rt regs live ⋆ lkExprPsetHdrMem s 0#64 0#64 0#64 ⋆ R) m ∧
      (LeanObjHdr.bytesRep.atPtr t hT ⋆
       cell64 (t + 8#64 + (hT.other.setWidth 64 <<< 3)) dT ⋆ Ft) m ∧
      (LeanObjHdr.bytesRep.atPtr u hU ⋆
       cell64 (u + 8#64 + (hU.other.setWidth 64 <<< 3)) dU ⋆ Fu) m ∧
      ∀ (regs1 : List RegionEntry) (ne : BitVec 64) (nes : List LkExprPairEntryVal)
        (nAlloc : Nat) (m1 : Mem 64),
        SameRegionsGeom regs regs1 →
        ne ≠ 0#64 → ne.toNat % 16 = 0 → live ne = none → 512 ≤ nAlloc → nAlloc ≤ 2 ^ 64 →
        nes.length = 16 → (∀ e ∈ nes, e.state = 0#64) →
        (MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆ lkExprPsetHdrMem s ne 16#64 0#64 ⋆
         lkExprPsetBufFoot ne 16#64 nes nAlloc ⋆ R) m1 →
        (LeanObjHdr.bytesRep.atPtr t hT ⋆
         cell64 (t + 8#64 + (hT.other.setWidth 64 <<< 3)) dT ⋆ Ft) m1 ∧
        (LeanObjHdr.bytesRep.atPtr u hU ⋆
         cell64 (u + 8#64 + (hU.other.setWidth 64 <<< 3)) dU ⋆ Fu) m1 ∧
        let idx :=
          (lkHashPair ((lkDataHash dT).setWidth 64) ((lkDataHash dU).setWidth 64) &&& 15#64).toNat
        sfCps lkIncSpec (t, ()) (fun () m2 =>
          sfCps lkIncSpec (u, ()) (fun () m3 =>
            ∃ R3, (lkExprPsetHdrMem s ne 16#64 0#64 ⋆
                   lkExprPsetBufFoot ne 16#64 nes nAlloc ⋆ R3) m3 ∧
            ∀ m4, (lkExprPsetHdrMem s ne 16#64 1#64 ⋆
                   lkExprPsetBufFoot ne 16#64
                     (nes.set idx ⟨t, u, lkDataHash dT, lkDataHash dU, 1#64⟩) nAlloc ⋆ R3) m4 →
              Q (1#32, ()) m4) m2) m1

theorem sfCanonΓL1_has_expr_pset_insert_empty (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_pset_insert" sfExprPsetInsertEmptySpec := by
  have hCont := sfCanonΓL1_has_expr_pset_contains_empty ro hnd
  have hReh := sfCanonΓL1_has_expr_pset_rehash ro hnd
  have hHash := sfCanonΓL1_has_expr_hash ro hnd
  have hHP := sfCanonΓL1_has_hash_pair ro hnd
  have hInc := sfCanonΓL1_has_inc ro hnd
  have hIncMono : SfSpecMono lkIncSpec := fun _ _ _ _ _ _ h imp =>
    LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors.lkIncSpec_mono h imp
  have hCore : List.Sublist [lk_inc, lk_expr_hash, lk_hash_pair] lkCoreFullMod.fns := by
    have hObj : List.Sublist [lk_inc] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_inc") rfl
    have hEx : List.Sublist [lk_expr_hash] lkExpr_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_expr_hash") rfl
    have hHm : List.Sublist [lk_hash_pair] lkHashMap_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_hash_pair") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
    have hL : List.Sublist [lk_inc]
        ((((c0MultiHeapMod.fns ++ lkMpzLimbPrims ++ lkObj_fns) ++ lkMpz_fns) ++
          lkName_fns) ++ lkLevel_fns) :=
      hObj.trans ((List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))
    exact ((hL.append hEx).append hHm).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _))))
  refine sfL1_has_of_sub
    (callees := [lk_inc, lk_expr_hash, lk_hash_pair, lk_expr_pset_rehash, lk_expr_pset_contains])
    (f := lk_expr_pset_insert) ro hnd
    (by
      have hEm : List.Sublist [lk_expr_pset_rehash, lk_expr_pset_contains, lk_expr_pset_insert]
          lkExprMap_fns :=
        list_sublist_of_filter_eq (fun f =>
          (["lk_expr_pset_rehash", "lk_expr_pset_contains",
            "lk_expr_pset_insert"] : List Sym).contains f.name) rfl
      simpa using lkExprMap_sub_rtCoreEnv hCore hEm)
    (by t_kernel_rfl) lk_expr_pset_insert_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, pool, s, t, u, ⟨⟩⟩ m Q ⟨regs, live, R, hT, hU, dT, dU, Ft, Fu, hno, hle, hm, hmt,
    hmu, hK⟩
  dsimp [lk_expr_pset_insert]; unfold Func.wp lk_expr_pset_insert_body
  apply wp_call_of_spec; apply hCont; dsimp only [vals, Arg.val, sfExprPsetContainsEmptySpec]
  refine ⟨0#64, 0#64, MultiHeapInv rt regs live ⋆ R, hT, hU, dT, dU, Ft, Fu,
    by framecalc using hm, hmt, hmu, ?_⟩
  have hmHdr : (cell64 (s + 8#64) 0#64 ⋆ (cell64 s 0#64 ⋆ cell64 (s + 16#64) 0#64 ⋆
      MultiHeapInv rt regs live ⋆ R)) m := by unfold lkExprPsetHdrMem at hm; framecalc using hm
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jreh, ⟨⟩⟩ ⟨hJreh, _⟩; dsimp only [Blocks.get] at hJreh
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hReh; dsimp only [vals, Arg.val, lkExprPsetRehashSpec]
      refine ⟨regs, live, 0#64, 0#64, 0#64, [], 0, R, fun h => absurd rfl h,
        by unfold lkExprPsetBufFoot; rw [ite_eq_left rfl]; framecalc using hm, fun ok m1 hres => ?_⟩
      rcases hres with ⟨rfl, hbad, _⟩ | ⟨rfl, _, _, _, _, regs1, ne, nes, nAlloc,
          hgeom1, hne, hal, hnone, hleA, hfitA, hnesLen, _, hSt01, hIff, hm1⟩
      · rcases hbad with h | h | h | h | h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h hno
      · have hall0 : ∀ e ∈ nes, e.state = 0#64 := by
          intro e he
          rcases hSt01 e he with h0 | h1
          · exact h0
          · exfalso
            have := (hIff e.a e.b e.ha e.hb).mp ⟨e, he, h1, rfl, rfl, rfl, rfl⟩
            exact this.1 rfl
        have hm1' : (MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
          lkExprPsetHdrMem s ne 16#64 0#64 ⋆
            lkExprPsetBufFoot ne 16#64 nes nAlloc ⋆ R) m1 := by simpa using hm1
        obtain ⟨hmt1, hmu1,
          hK1⟩ := hK regs1 ne nes nAlloc m1 hgeom1 hne hal hnone hleA hfitA hnesLen hall0 hm1'
        have hmHdr1 : (cell64 (s + 8#64) 16#64 ⋆ (cell64 s ne ⋆ cell64 (s + 16#64) 0#64 ⋆
            MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
            lkExprPsetBufFoot ne 16#64 nes nAlloc ⋆ R)) m1 := by
          unfold lkExprPsetHdrMem at hm1'; framecalc using hm1'
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkExprHashSpec]
          refine ⟨hT, dT, Ft, hmt1, ?_⟩
          apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkExprHashSpec]
          refine ⟨hU, dU, Fu, hmu1, ?_⟩
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hHP; dsimp only [vals, Arg.val, lkHashPairSpec]
            let idxBv :=
              lkHashPair ((lkDataHash dT).setWidth 64) ((lkDataHash dU).setWidth 64) &&& 15#64
            have hidxLt : idxBv.toNat < 16 := by rw [bv64_and15_toNat]; omega
            have hidxB : idxBv.toNat < nes.length := by rw [hnesLen]; exact hidxLt
            have hmul : idxBv * 32#64 = BitVec.ofNat 64 (idxBv.toNat * 32) :=
              sfBv64MulEq idxBv 32 (by decide) (by omega)
            have hcat : nes = nes.take idxBv.toNat ++
                nes[idxBv.toNat]'hidxB :: nes.drop (idxBv.toNat + 1) := by
              have := (List.take_append_drop idxBv.toNat nes).symm
              rw [List.drop_eq_getElem_cons hidxB] at this; exact this
            have hFoot1 : (lkExprPsetEntriesMem ne nes ⋆
                (region (ne + BitVec.ofNat 64 (16 * 32)) (nAlloc - 16 * 32) ⋆
                 MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
                 lkExprPsetHdrMem s ne 16#64 0#64 ⋆ R)) m1 := by
              unfold lkExprPsetBufFoot at hm1'; rw [ite_eq_right hne] at hm1'; framecalc using hm1'
            have hmb1 : (lkExprPsetEntriesMem ne (nes.take idxBv.toNat ++
                nes[idxBv.toNat]'hidxB :: nes.drop (idxBv.toNat + 1)) ⋆
                (region (ne + BitVec.ofNat 64 (16 * 32)) (nAlloc - 16 * 32) ⋆
                 MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
                 lkExprPsetHdrMem s ne 16#64 0#64 ⋆ R)) m1 := hcat ▸ hFoot1
            rw [lkExprPsetEntriesMem_append, List.length_take_of_le (by omega),
              lkExprPsetEntriesMem, ← hmul] at hmb1
            let ent := nes[idxBv.toNat]'hidxB
            have hent0 : ent.state = 0#64 := hall0 ent (List.getElem_mem hidxB)
            have hEntMem : (ent.atPtr (ne + idxBv * 32#64) ⋆
                (lkExprPsetEntriesMem ne (nes.take idxBv.toNat) ⋆
                 lkExprPsetEntriesMem (ne + idxBv * 32#64 + 32#64) (nes.drop (idxBv.toNat + 1)) ⋆
                 region (ne + BitVec.ofNat 64 (16 * 32)) (nAlloc - 16 * 32) ⋆
                 MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
                 lkExprPsetHdrMem s ne 16#64 0#64 ⋆ R)) m1 := by
              dsimp only [ent]; framecalc using hmb1
            unfold LkExprPairEntryVal.atPtr at hEntMem; rw [hent0] at hEntMem
            sym => fsteps_nogrp; ftactic =>
              refine wp_while_record (ts := [i64, i64]) (α := Unit)
                (fun _ => (idxBv, 0#64, ())) (fun _ => 0)
                (fun _ => True) (fun _ => Eq m1) emp
                (fun _L hL => by
                  dsimp only [wp, vals,
                    Arg.val]; exact hL () m1 trivial (by rw [sep_emp]))
                fun _L _ m2 _ hm2 _ => ?_
              rw [sep_emp] at hm2; subst hm2; dsimp only [Blocks.get]
              sym => fsteps_nogrp; ftactic =>
                refine sf_wp_call_m hInc hIncMono hK1 fun () m2' h2' => ?_
                refine sf_wp_call_m hInc hIncMono h2' fun () m3 ⟨R3, hm3, hk4⟩ => ?_
                have hFoot3 : (lkExprPsetEntriesMem ne nes ⋆
                    (lkExprPsetHdrMem s ne 16#64 0#64 ⋆
                     region (ne + BitVec.ofNat 64 (16 * 32)) (nAlloc - 16 * 32) ⋆ R3)) m3 := by
                  unfold lkExprPsetBufFoot at hm3; rw [ite_eq_right hne] at hm3; framecalc using hm3
                have hm3a : (lkExprPsetEntriesMem ne (nes.take idxBv.toNat ++
                    nes[idxBv.toNat]'hidxB :: nes.drop (idxBv.toNat + 1)) ⋆
                    (lkExprPsetHdrMem s ne 16#64 0#64 ⋆
                     region (ne + BitVec.ofNat 64 (16 * 32)) (nAlloc - 16 * 32) ⋆ R3)) m3 :=
                  hcat ▸ hFoot3
                rw [lkExprPsetEntriesMem_append, List.length_take_of_le (by omega),
                  lkExprPsetEntriesMem, ← hmul] at hm3a
                have hm3b : (ent.atPtr (ne + idxBv * 32#64) ⋆
                    (lkExprPsetHdrMem s ne 16#64 0#64 ⋆
                     lkExprPsetEntriesMem ne (nes.take idxBv.toNat) ⋆
                     lkExprPsetEntriesMem (ne + idxBv * 32#64 + 32#64) (nes.drop (idxBv.toNat + 1))
                       ⋆
                     region (ne + BitVec.ofNat 64 (16 * 32)) (nAlloc - 16 * 32) ⋆ R3)) m3 := by
                  dsimp only [ent]; framecalc using hm3a
                unfold LkExprPairEntryVal.atPtr lkExprPsetHdrMem at hm3b
                sym => fsteps; tactic =>
                  unfold lkExprPsetHdrMem lkExprPsetBufFoot; rw [ite_eq_right hne]
                  have hset : nes.set idxBv.toNat ⟨t, u, lkDataHash dT, lkDataHash dU, 1#64⟩ =
                      nes.take idxBv.toNat ++
                      ⟨t, u, lkDataHash dT, lkDataHash dU, 1#64⟩ :: nes.drop (idxBv.toNat + 1) :=
                    sf_list_set_eq nes idxBv.toNat ⟨t, u, lkDataHash dT, lkDataHash dU, 1#64⟩ hidxB
                  rw [hset, lkExprPsetEntriesMem_append, List.length_take_of_le (by omega),
                    lkExprPsetEntriesMem, ← hmul]
                  unfold LkExprPairEntryVal.atPtr; framecalc

/-! ## 5. `LkLocalCtx` & `LkNameGen` Capabilities in `sfCanonΓL1` (`0` `Core.Cert`) -/

/-- Exact 16-byte layout of `LkNameGen` (`prefix`, `next_idx`). -/
@[expose] def sfNameGenMem (ng pfx nextIdx : BitVec 64) : Mem 64 → Prop :=
  cell64 ng pfx ⋆ cell64 (ng + 8#64) nextIdx

/-- Exact 24-byte layout of `LkLocalCtx` (`head`, `num_indices`, `pool`). -/
@[expose] def sfLocalCtxMem (lctx hd numIdx pool : BitVec 64) : Mem 64 → Prop :=
  cell64 lctx hd ⋆ cell64 (lctx + 8#64) numIdx ⋆ cell64 (lctx + 16#64) pool

private theorem lkLocalCtx_sub_rtCoreEnv {fs : List Fn}
    (hCore : List.Sublist fs lkCoreFullMod.fns) {lc : List Fn}
    (hLc : List.Sublist lc lkLocalCtx_fns) :
    List.Sublist (fs ++ lc) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have hL : List.Sublist fs
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
       Env.Std3CleanCacheC0.lkStd3CleanCache_fns ++
       lkWhnfCore_fns ++ lkC0pp1Util_fns ++ lkRbMap_fns ++ lkSfBufferCore_fns ++ lkExprMap_fns) :=
    hCore.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _)))))))))
  exact (hL.append hLc).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))

@[expose] def sfLctxInitSpec : Spec [i64, i64] [] :=
  fun (lctx, pool, ()) m Q _ =>
    ∃ (h0 n0 p0 : BitVec 64) (R : Mem 64 → Prop),
      (sfLocalCtxMem lctx h0 n0 p0 ⋆ R) m ∧
      ∀ m', (sfLocalCtxMem lctx 1#64 0#64 pool ⋆ R) m' → Q () m'

theorem sfCanonΓL1_has_lctx_init (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lctx_init" sfLctxInitSpec :=
  sfL1_has_of_sub (callees := []) (f := lk_lctx_init) ro hnd
    (lkLocalCtx_sub_rtCoreEnv (List.nil_sublist _)
      (list_sublist_of_filter_eq (fun f => f.name == "lk_lctx_init") rfl))
    (by t_kernel_rfl) lk_lctx_init_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    fun ⟨lctx, pool, ⟨⟩⟩ m Q ⟨h0, n0, p0, R, hm, hQ⟩ => by
      dsimp [lk_lctx_init]; unfold Func.wp lk_lctx_init_body; unfold sfLocalCtxMem at hm
      sym => fsteps; tactic => unfold sfLocalCtxMem; framecalc

@[expose] def sfLctxDestroySpec : Spec [i64, i64] [] :=
  fun (rt, lctx, ()) m Q _ =>
    ∃ (hd n0 p0 : BitVec 64) (R : Mem 64 → Prop),
      (sfLocalCtxMem lctx hd n0 p0 ⋆ R) m ∧
      ∀ m1, (sfLocalCtxMem lctx 1#64 0#64 p0 ⋆ R) m1 →
        lkDecCoreSpec (rt, hd, ()) m1 (fun _ m2 => Q () m2) (fun _ _ _ _ => False)

theorem sfCanonΓL1_has_lctx_destroy (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lctx_destroy" sfLctxDestroySpec := by
  have hDec := sfCanonΓL1_has_dec_core ro hnd
  have hCore : List.Sublist [lk_dec] lkCoreFullMod.fns := by
    have hObj : List.Sublist [lk_dec] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_dec") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
    exact hObj.trans ((List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))))
  refine sfL1_has_of_sub (callees := [lk_dec]) (f := lk_lctx_destroy) ro hnd
    (lkLocalCtx_sub_rtCoreEnv hCore
      (list_sublist_of_filter_eq (fun f => f.name == "lk_lctx_destroy") rfl))
    (by t_kernel_rfl) lk_lctx_destroy_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, lctx, ⟨⟩⟩ m Q ⟨hd, n0, p0, R, hm, hk⟩
  dsimp [lk_lctx_destroy]; unfold Func.wp lk_lctx_destroy_body; unfold sfLocalCtxMem at hm
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
    exact LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel.lkDecCoreSpec_mono
      (hk _ (by unfold sfLocalCtxMem; framecalc)) fun _ _ hq => by sym => fsteps

@[expose] def sfNgenDestroySpec : Spec [i64, i64] [] :=
  fun (rt, ng, ()) m Q _ =>
    ∃ (pfx n0 : BitVec 64) (R : Mem 64 → Prop),
      (sfNameGenMem ng pfx n0 ⋆ R) m ∧
      ∀ m1, (sfNameGenMem ng 1#64 0#64 ⋆ R) m1 →
        lkDecCoreSpec (rt, pfx, ()) m1 (fun _ m2 => Q () m2) (fun _ _ _ _ => False)

theorem sfCanonΓL1_has_ngen_destroy (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ngen_destroy" sfNgenDestroySpec := by
  have hDec := sfCanonΓL1_has_dec_core ro hnd
  have hCore : List.Sublist [lk_dec] lkCoreFullMod.fns := by
    have hObj : List.Sublist [lk_dec] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_dec") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
    exact hObj.trans ((List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))))
  refine sfL1_has_of_sub (callees := [lk_dec]) (f := lk_ngen_destroy) ro hnd
    (lkLocalCtx_sub_rtCoreEnv hCore
      (list_sublist_of_filter_eq (fun f => f.name == "lk_ngen_destroy") rfl))
    (by t_kernel_rfl) lk_ngen_destroy_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, ng, ⟨⟩⟩ m Q ⟨pfx, n0, R, hm, hk⟩
  dsimp [lk_ngen_destroy]; unfold Func.wp lk_ngen_destroy_body; unfold sfNameGenMem at hm
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
    exact LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel.lkDecCoreSpec_mono
      (hk _ (by unfold sfNameGenMem; framecalc)) fun _ _ hq => by sym => fsteps

/-- Exact 13-byte ASCII list `"_kernel_fresh"`. -/
@[expose] def sfKernelFreshBytes : List UInt8 :=
  [0x5F, 0x6B, 0x65, 0x72, 0x6E, 0x65, 0x6C, 0x5F, 0x66, 0x72, 0x65, 0x73, 0x68]

/-- Non-OOM `lk_ngen_init_kernel_fresh` spec using structurally-recursive `sfHashStrBytes`
(`0` `Core.Cert` / `0` `lkHashStrBlocks._unsafe_rec`!). -/
@[expose] def sfNgenInitKernelFreshSpec : Spec [i64, i64] [i32] :=
  fun (rt, ng, ()) m Q _ =>
    ∃ (p0 n0 : BitVec 64) (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (R : Mem 64 → Prop),
      ¬ MultiMayOom regs 48 ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ sfNameGenMem ng p0 n0 ⋆ R) m ∧
      ∀ (s : BitVec 64) (regs1 : List RegionEntry) (sCap : Nat) (m1 : Mem 64),
        SameRegionsGeom regs regs1 →
        s ≠ 0#64 → s.toNat % 16 = 0 → isTaggedScalar s = false →
        46 ≤ sCap → sCap = allocCap 46 → s.toNat + sCap ≤ 2 ^ 64 → live s = none →
        (MultiHeapInv rt regs1 (AllocMap.insert live s sCap) ⋆
         lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
         LeanObjHdr.bytesRep.atPtr s Env.ProofsDeclCtors.lkStrHdr ⋆
         cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
         bytes (s + 32#64) sfKernelFreshBytes ⋆ cell (t := i8) (s + 45#64) 0#8 ⋆
         region (s + 46#64) (sCap - 46) ⋆ sfNameGenMem ng p0 n0 ⋆ R) m1 →
        sfCps sfNameMkStrSpec (rt, 1#64, s, ()) (fun (nm, ()) m2 =>
          nm ≠ 0#64 ∧
          ∃ (p1 n1 : BitVec 64) (R2 : Mem 64 → Prop),
            (sfNameGenMem ng p1 n1 ⋆ R2) m2 ∧
            ∀ m3, (sfNameGenMem ng nm 0#64 ⋆ R2) m3 → Q (1#32, ()) m3) m1

private theorem sf_region13_to_cells {base : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region base 13 ⋆ R) m) :
    ∃ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : BitVec 8),
      (cell (t := i8) base b0 ⋆ cell (t := i8) (base + 1#64) b1 ⋆
       cell (t := i8) (base + 2#64) b2 ⋆ cell (t := i8) (base + 3#64) b3 ⋆
       cell (t := i8) (base + 4#64) b4 ⋆ cell (t := i8) (base + 5#64) b5 ⋆
       cell (t := i8) (base + 6#64) b6 ⋆ cell (t := i8) (base + 7#64) b7 ⋆
       cell (t := i8) (base + 8#64) b8 ⋆ cell (t := i8) (base + 9#64) b9 ⋆
       cell (t := i8) (base + 10#64) b10 ⋆ cell (t := i8) (base + 11#64) b11 ⋆
       cell (t := i8) (base + 12#64) b12 ⋆ R) m := by
  have peel : ∀ (a : BitVec 64) (k : Nat) (F : Mem 64 → Prop) (mx : Mem 64),
      1 ≤ k → k ≤ 13 → (region a k ⋆ F) mx →
      ∃ b : BitVec 8, (cell (t := i8) a b ⋆ region (a + 1#64) (k - 1) ⋆ F) mx := by
    intro a k F mx h1 hle h
    have hs := sf_region_split (a := a) (n₁ := 1) (n₂ := k - 1) (by omega)
      (by rwa [show 1 + (k - 1) = k by omega])
    have hsep : (region a 1 ⋆ (region (a + 1#64) (k - 1) ⋆ F)) mx := by framecalc using hs
    rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, hr1, hm2⟩
    obtain ⟨b, hb⟩ := region_to_cell_bits (b := 1) hr1
    have hres : (cell (t := i8) a b ⋆ (region (a + 1#64) (k - 1) ⋆ F)) mx :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hb, hm2⟩
    exact ⟨b, by framecalc using hres⟩
  obtain ⟨b0, h0⟩ := peel base 13 R m (by decide) (by decide) hm
  obtain ⟨b1, h1⟩ := peel (base + 1#64) 12 _ m (by decide) (by decide) (by framecalc using h0)
  rw [show base + 1#64 + 1#64 = base + 2#64 by rw [BitVec.add_assoc]; rfl] at h1
  obtain ⟨b2, h2⟩ := peel (base + 2#64) 11 _ m (by decide) (by decide) (by framecalc using h1)
  rw [show base + 2#64 + 1#64 = base + 3#64 by rw [BitVec.add_assoc]; rfl] at h2
  obtain ⟨b3, h3⟩ := peel (base + 3#64) 10 _ m (by decide) (by decide) (by framecalc using h2)
  rw [show base + 3#64 + 1#64 = base + 4#64 by rw [BitVec.add_assoc]; rfl] at h3
  obtain ⟨b4, h4⟩ := peel (base + 4#64) 9 _ m (by decide) (by decide) (by framecalc using h3)
  rw [show base + 4#64 + 1#64 = base + 5#64 by rw [BitVec.add_assoc]; rfl] at h4
  obtain ⟨b5, h5⟩ := peel (base + 5#64) 8 _ m (by decide) (by decide) (by framecalc using h4)
  rw [show base + 5#64 + 1#64 = base + 6#64 by rw [BitVec.add_assoc]; rfl] at h5
  obtain ⟨b6, h6⟩ := peel (base + 6#64) 7 _ m (by decide) (by decide) (by framecalc using h5)
  rw [show base + 6#64 + 1#64 = base + 7#64 by rw [BitVec.add_assoc]; rfl] at h6
  obtain ⟨b7, h7⟩ := peel (base + 7#64) 6 _ m (by decide) (by decide) (by framecalc using h6)
  rw [show base + 7#64 + 1#64 = base + 8#64 by rw [BitVec.add_assoc]; rfl] at h7
  obtain ⟨b8, h8⟩ := peel (base + 8#64) 5 _ m (by decide) (by decide) (by framecalc using h7)
  rw [show base + 8#64 + 1#64 = base + 9#64 by rw [BitVec.add_assoc]; rfl] at h8
  obtain ⟨b9, h9⟩ := peel (base + 9#64) 4 _ m (by decide) (by decide) (by framecalc using h8)
  rw [show base + 9#64 + 1#64 = base + 10#64 by rw [BitVec.add_assoc]; rfl] at h9
  obtain ⟨b10, h10⟩ := peel (base + 10#64) 3 _ m (by decide) (by decide) (by framecalc using h9)
  rw [show base + 10#64 + 1#64 = base + 11#64 by rw [BitVec.add_assoc]; rfl] at h10
  obtain ⟨b11, h11⟩ := peel (base + 11#64) 2 _ m (by decide) (by decide) (by framecalc using h10)
  rw [show base + 11#64 + 1#64 = base + 12#64 by rw [BitVec.add_assoc]; rfl] at h11
  obtain ⟨b12, h12⟩ := peel (base + 12#64) 1 _ m (by decide) (by decide) (by framecalc using h11)
  rw [region_zero] at h12
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, by framecalc using h12⟩

private theorem sf_cells_to_kernelFreshBytes {base : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i8) base 0x5F#8 ⋆ cell (t := i8) (base + 1#64) 0x6B#8 ⋆
      cell (t := i8) (base + 2#64) 0x65#8 ⋆ cell (t := i8) (base + 3#64) 0x72#8 ⋆
      cell (t := i8) (base + 4#64) 0x6E#8 ⋆ cell (t := i8) (base + 5#64) 0x65#8 ⋆
      cell (t := i8) (base + 6#64) 0x6C#8 ⋆ cell (t := i8) (base + 7#64) 0x5F#8 ⋆
      cell (t := i8) (base + 8#64) 0x66#8 ⋆ cell (t := i8) (base + 9#64) 0x72#8 ⋆
      cell (t := i8) (base + 10#64) 0x65#8 ⋆ cell (t := i8) (base + 11#64) 0x73#8 ⋆
      cell (t := i8) (base + 12#64) 0x68#8 ⋆ R) m) :
    (bytes base sfKernelFreshBytes ⋆ R) m := by
  have c2b : ∀ (a : BitVec 64) (u : UInt8),
      cell (t := i8) a u.toBitVec = bytes a [u] := by
    intro a u; rw [LeanQbe.T.FC.cell_i8_eq_bytes]
    congr 1; dsimp only [Int.toBytes]
    cases u with
    | ofBitVec bv =>
      show [UInt8.ofNat (bv.toInt.take 8).toNat] = [UInt8.ofBitVec bv]
      congr 1; rw [UInt8.ofNat]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]; unfold Int.take; rw [BitVec.toInt_eq_toNat_cond]
      have := bv.isLt; split <;> omega
  have mrg : ∀ (a : BitVec 64) (b1 b2 : List UInt8),
      b1.length + b2.length ≤ 2 ^ 64 →
      (bytes a b1 ⋆
        bytes (a + BitVec.ofNat 64 b1.length) b2) = bytes a (b1 ++ b2) := fun a b1 b2 h =>
    (Mem.At_append_sep b1 b2 a h).symm
  have step : ∀ (a : BitVec 64) (u : UInt8) (bs : List UInt8) (F : Mem 64 → Prop) (mx : Mem 64),
      bs.length < 2 ^ 64 →
      (cell (t := i8) a u.toBitVec ⋆ bytes (a + 1#64) bs ⋆ F) mx →
      (bytes a (u :: bs) ⋆ F) mx := by
    intro a u bs F mx hlt h
    rw [c2b] at h
    have h1 : ((bytes a [u] ⋆ bytes (a + BitVec.ofNat 64 ([u] : List UInt8).length) bs) ⋆
      F) mx := by
      framecalc using h
    rw [mrg a [u] bs (by simp; omega)] at h1; exact h1
  have h12 : (bytes (base + 12#64) [0x68] ⋆
      (cell (t := i8) base 0x5F#8 ⋆ cell (t := i8) (base + 1#64) 0x6B#8 ⋆
       cell (t := i8) (base + 2#64) 0x65#8 ⋆ cell (t := i8) (base + 3#64) 0x72#8 ⋆
       cell (t := i8) (base + 4#64) 0x6E#8 ⋆ cell (t := i8) (base + 5#64) 0x65#8 ⋆
       cell (t := i8) (base + 6#64) 0x6C#8 ⋆ cell (t := i8) (base + 7#64) 0x5F#8 ⋆
       cell (t := i8) (base + 8#64) 0x66#8 ⋆ cell (t := i8) (base + 9#64) 0x72#8 ⋆
       cell (t := i8) (base + 10#64) 0x65#8 ⋆ cell (t := i8) (base + 11#64) 0x73#8 ⋆ R)) m := by
    rw [← c2b (base + 12#64) 0x68]; framecalc using hm
  have h11 := step (base + 11#64) 0x73 [0x68] _ m (by decide)
    (by
      rw [show base + 11#64 + 1#64 =
        base + 12#64 by rw [BitVec.add_assoc]; rfl]; framecalc using h12)
  have h10 := step (base + 10#64) 0x65 [0x73, 0x68] _ m (by decide)
    (by
      rw [show base + 10#64 + 1#64 =
        base + 11#64 by rw [BitVec.add_assoc]; rfl]; framecalc using h11)
  have h9 := step (base + 9#64) 0x72 [0x65, 0x73, 0x68] _ m (by decide)
    (by
      rw [show base + 9#64 + 1#64 =
        base + 10#64 by rw [BitVec.add_assoc]; rfl]; framecalc using h10)
  have h8 := step (base + 8#64) 0x66 [0x72, 0x65, 0x73, 0x68] _ m (by decide)
    (by
      rw [show base + 8#64 + 1#64 =
        base + 9#64 by rw [BitVec.add_assoc]; rfl]; framecalc using h9)
  have h7 := step (base + 7#64) 0x5F [0x66, 0x72, 0x65, 0x73, 0x68] _ m (by decide)
    (by
      rw [show base + 7#64 + 1#64 =
        base + 8#64 by rw [BitVec.add_assoc]; rfl]; framecalc using h8)
  have h6 := step (base + 6#64) 0x6C [0x5F, 0x66, 0x72, 0x65, 0x73, 0x68] _ m (by decide)
    (by
      rw [show base + 6#64 + 1#64 =
        base + 7#64 by rw [BitVec.add_assoc]; rfl]; framecalc using h7)
  have h5 := step (base + 5#64) 0x65 [0x6C, 0x5F, 0x66, 0x72, 0x65, 0x73, 0x68] _ m (by decide)
    (by
      rw [show base + 5#64 + 1#64 =
        base + 6#64 by rw [BitVec.add_assoc]; rfl]; framecalc using h6)
  have h4 := step (base + 4#64) 0x6E [0x65, 0x6C, 0x5F, 0x66, 0x72, 0x65, 0x73,
    0x68] _ m (by decide)
    (by
      rw [show base + 4#64 + 1#64 =
        base + 5#64 by rw [BitVec.add_assoc]; rfl]; framecalc using h5)
  have h3 := step (base + 3#64) 0x72 [0x6E, 0x65, 0x6C, 0x5F, 0x66, 0x72, 0x65, 0x73,
    0x68] _ m (by decide)
    (by
      rw [show base + 3#64 + 1#64 =
        base + 4#64 by rw [BitVec.add_assoc]; rfl]; framecalc using h4)
  have h2 := step (base + 2#64) 0x65 [0x72, 0x6E, 0x65, 0x6C, 0x5F, 0x66, 0x72, 0x65, 0x73,
    0x68] _ m (by decide)
    (by
      rw [show base + 2#64 + 1#64 =
        base + 3#64 by rw [BitVec.add_assoc]; rfl]; framecalc using h3)
  have h1 := step (base + 1#64) 0x6B [0x65, 0x72, 0x6E, 0x65, 0x6C, 0x5F, 0x66, 0x72, 0x65, 0x73,
    0x68] _ m (by decide)
    (by
      rw [show base + 1#64 + 1#64 =
        base + 2#64 by rw [BitVec.add_assoc]; rfl]; framecalc using h2)
  have h0 := step base 0x5F [0x6B, 0x65, 0x72, 0x6E, 0x65, 0x6C, 0x5F, 0x66, 0x72, 0x65, 0x73,
    0x68] _ m (by decide)
    (by framecalc using h1)
  exact h0

theorem sfCanonΓL1_has_ngen_init_kernel_fresh (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ngen_init_kernel_fresh" sfNgenInitKernelFreshSpec := by
  have hStr := sfCanonΓL1_has_alloc_string_region ro hnd
  have hAnon := sfCanonΓL1_has_name_anon ro hnd
  have hMkStr := sfCanonΓL1_has_name_mk_str ro hnd
  have hCore : List.Sublist [lk_alloc_string, lk_name_anon, lk_name_mk_str] lkCoreFullMod.fns := by
    have hObj : List.Sublist [lk_alloc_string] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_alloc_string") rfl
    have hNm : List.Sublist [lk_name_anon, lk_name_mk_str] lkName_fns :=
      list_sublist_of_filter_eq (fun f =>
        f.name == "lk_name_anon" || f.name == "lk_name_mk_str") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
    have hL : List.Sublist [lk_alloc_string]
        (((c0MultiHeapMod.fns ++ lkMpzLimbPrims ++ lkObj_fns) ++ lkMpz_fns)) :=
      hObj.trans ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
    exact (hL.append hNm).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))))
  refine sfL1_has_of_sub (callees := [lk_alloc_string, lk_name_anon, lk_name_mk_str])
    (f := lk_ngen_init_kernel_fresh) ro hnd
    (lkLocalCtx_sub_rtCoreEnv hCore
      (list_sublist_of_filter_eq (fun f => f.name == "lk_ngen_init_kernel_fresh") rfl))
    (by t_kernel_rfl) lk_ngen_init_kernel_fresh_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, ng, ⟨⟩⟩ m Q ⟨p0, n0, regs, live, rm, R, hno, hm, hK⟩
  change Post [i32] at Q
  dsimp [lk_ngen_init_kernel_fresh]; unfold Func.wp lk_ngen_init_kernel_fresh_body
  apply wp_call_of_spec; apply hStr
  dsimp only [vals, Arg.val, Env.ProofsDeclCtors.lkAllocStringRegionSpec]
  have hnbad : ¬((14 : BitVec 64) = 0#64 ∨ (14 : BitVec 64).toNat < (14 : BitVec 64).toNat ∨
      268435456 < (14 : BitVec 64).toNat) := by decide
  rw [ite_eq_right hnbad]
  refine ⟨regs, live, rm, sfNameGenMem ng p0 n0 ⋆ R, by framecalc using hm, fun s m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, _⟩ |
      ⟨regs1, sCap, hgeom1, hs, hal, hns, hle, hcap, hfit, hnone, hm1⟩
  · have hno46 : ¬ MultiMayOom regs 46 := fun h => hno fun r hr => by
      have hoom' := h r hr
      unfold MayOom at hoom' ⊢
      simp only [show (46 : Nat) ≤ 2048 by decide, show (48 : Nat) ≤ 2048 by decide, ↓reduceIte]
        at hoom' ⊢
      exact hoom'
    exact absurd hoom hno46
  · obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, hm1c⟩ :=
      sf_region13_to_cells (base := s + 32#64) (m := m1) (by framecalc using hm1)
    have hnul : s + 32#64 + (14 : BitVec 64) - 1#64 = s + 32#64 + 13#64 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show (14 : BitVec 64) + -1#64 = 13#64 by rfl]
    rw [hnul] at hm1c
    clear hm hm1
    sym => fsteps_nogrp; ftactic =>
      rename_i m1b hm1b
      have hm1d : (MultiHeapInv rt regs1 (AllocMap.insert live s sCap) ⋆
          lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr s Env.ProofsDeclCtors.lkStrHdr ⋆
          cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
          bytes (s + 32#64) sfKernelFreshBytes ⋆ cell (t := i8) (s + 45#64) 0#8 ⋆
          region (s + 46#64) (sCap - 46) ⋆ sfNameGenMem ng p0 n0 ⋆ R) m1b := by
        have hb := sf_cells_to_kernelFreshBytes (base := s + 32#64) (m :=
          m1b) (by framecalc using hm1b)
        have h45 : s + 32#64 + 13#64 = s + 45#64 := by rw [BitVec.add_assoc]; rfl
        have h46 : s + 32#64 + (14 : BitVec 64) = s + 46#64 := by rw [BitVec.add_assoc]; rfl
        rw [h45, h46] at hb; framecalc using hb
      have hK1 := hK s regs1 sCap m1b hgeom1 hs hal hns hle hcap hfit hnone hm1d
      clear hK hm1c hm1b
      apply wp_call_of_spec; apply hAnon; dsimp only [vals, Arg.val, lkNameAnonSpec]
      refine sf_wp_call_m hMkStr sfNameMkStrSpec_mono hK1 fun ⟨nm, ⟨⟩⟩ m2 ⟨hnm, p1, n1, R2, hm2,
        hk3⟩ => ?_
      unfold sfNameGenMem at hm2
      sym => fsteps; tactic => unfold sfNameGenMem; framecalc

end

private theorem lkSfFullWpL1Env2_std3_bundle : True := by
  let _ := @sfCanonΓL1_has_mheap_realloc
  let _ := @sfCanonΓL1_has_hash_u64
  let _ := @sfCanonΓL1_has_hash_pair
  let _ := @sfCanonΓL1_has_hmap_init
  let _ := @sfCanonΓL1_has_hmap_destroy
  let _ := @sfCanonΓL1_has_hmap_get_or
  let _ := @sfCanonΓL1_has_hmap_insert
  let _ := @sfCanonΓL1_has_nat_beq
  let _ := @sfCanonΓL1_has_del_push_grow0
  let _ := @sfCanonΓL1_has_dec_child_sort2
  let _ := @sfCanonΓL1_has_drop_children_ctor1
  let _ := @sfCanonΓL1_has_dec_sort2_grow
  let _ := @sfCanonΓL1_has_level_eq_simple
  let _ := @sfCanonΓL1_has_expr_eq_core_sort
  let _ := @sfCanonΓL1_has_expr_eqv_sort
  let _ := @sfCanonΓL1_has_expr_map_init
  let _ := @sfCanonΓL1_has_expr_pset_init
  let _ := @sfCanonΓL1_has_expr_map_clear
  let _ := @sfCanonΓL1_has_expr_map_destroy
  let _ := @sfCanonΓL1_has_expr_pset_clear
  let _ := @sfCanonΓL1_has_expr_pset_destroy
  let _ := @sfCanonΓL1_has_expr_map_rehash
  let _ := @sfCanonΓL1_has_expr_pset_rehash
  let _ := @sfCanonΓL1_has_expr_map_find_miss
  let _ := @sfCanonΓL1_has_expr_map_insert_fresh
  let _ := @sfCanonΓL1_has_expr_pset_contains_empty
  let _ := @sfCanonΓL1_has_expr_pset_insert_empty
  let _ := @sfCanonΓL1_has_lctx_init
  let _ := @sfCanonΓL1_has_lctx_destroy
  let _ := @sfCanonΓL1_has_ngen_destroy
  let _ := @sfCanonΓL1_has_ngen_init_kernel_fresh
  trivial

#assert_std3 lkSfFullWpL1Env2_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
