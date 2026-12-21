/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Run
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Nested Tail Close Base: `sfDecGenSpec` Non-Heap Bridge & Generalized Destroy/Ctor WPs
(`SingleFile/UnivIndNestedTailCloseBase`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
foundational shard bridging `FullWpL1Dec.sfDecGenSpec` (which handles arbitrary extra live
non-heap `MultiHeapInv` blocks such as `st` and `kept`!) into the nested-inductive pipeline:

1. **Exact-RC `sfDecGenSpec` Drain Lemmas (Under Arbitrary Live Non-Heap `st` / `kept` Blocks):**
   - `sfDecGen_scalar`, `sfDecGen_shared`: zero-allocation scalar/null and shared `rc > 1` drops.
   - `sfDecGen_fresh_string`: frees a freshly allocated `rc = 1` string (`lkMkStringHdr`, `0`
     children) from `MultiHeapInv rt regs (live.insert s cap)` with `0` `del_stack` growth.
   - `sfDecGen_fresh_nameStr_fast16` & `sfDecGen_fresh_nameStr_grow0`: frees a freshly allocated
     `rc = 1` `Name.str` (`lkMkCtorHdr 1 2 8`, fields `[1#64, s]`) and its fresh string `s` from
     either `del_cap = 16` or `del_cap = 0` (`del_stack: 0 → 16` growth), decrementing `liveObjs`
     by `2`.
   - `SfOwnedLevelParamList` & `sfDecGen_levelParam_singleton_fast16`: frees a `1`-element
     singleton `Level.param` list (`List.cons` + `Level.param`, with scalar or shared-`rc > 1`
     param name via `SfParamNmDecStep`) on `del_cap = 16, del_len = 0` under arbitrary live
     non-heap blocks, freeing both `cons` and `Level.param` nodes and stepping `nm` via
     `SfParamNmDecStep`!
2. **Real Compiled C0 Generalized WPs over `sfDecGenSpec` (`0` `LkTwoZoneInv`):**
   - `lkListConsGenSpec` / `lk_list_cons_gen_wp` (`lk_list_cons.body`)
   - `lkLevelMkParamGenSpec` / `lk_level_mk_param_gen_wp` (`lk_level_mk_param.body`)
   - `lkIndObjVecDestroyGenSpec` / `lk_ind_objvec_destroy_gen_wp` (`lk_ind_objvec_destroy.body`)
   - `lkLctxDestroyGenSpec` / `lk_lctx_destroy_gen_wp` (`lk_lctx_destroy.body`)
   - `lkNestedStateDestroyGenSpec` / `lk_nested_state_destroy_gen_wp`
     (`lk_nested_state_destroy.body`)
   - `lkIndObjVecPushOwnedGenSpec` / `lk_ind_objvec_push_owned_gen_wp`
     (`lk_ind_objvec_push_owned.body`)
   - `lkIndObjVecPushBorrowedGenSpec` / `lk_ind_objvec_push_borrowed_gen_wp`
     (`lk_ind_objvec_push_borrowed.body`)
3. **`lkRtMetaMem` Exact Determinism (`lkRtMetaMem_dom_eq`, `lkRtMetaMem_eq_of_mem`):**
   - Recovers exact `ra = rb` whenever `lkRtMetaMem rt ra` and `lkRtMetaMem rt rb` hold on the
     same memory.
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Run
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndNestedTailCloseBase leaked arch imports: {arch.toList}"

private theorem allocMap_erase_insert_tc {live : AllocMap} {p : BitVec 64} {cap : Nat}
    (hnone : live p = none) : AllocMap.erase (live.insert p cap) p = live := by
  funext q; unfold AllocMap.erase AllocMap.insert
  by_cases hq : q = p
  · subst hq; simp [hnone]
  · simp [hq]

private theorem cell64_eq_of_mem_tc {p v1 v2 : BitVec 64} {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 p v1 ⋆ F1) m) (h2 : (cell64 p v2 ⋆ F2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem sep_hdr_to_cell64 {p : BitVec 64} {hdr : LeanObjHdr} {Q : Mem 64 → Prop}
    {m : Mem 64} (h : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Q) m) : (cell64 p hdr.toWord ⋆ Q) m := h

private theorem sep_cell64_to_region8 {a v : BitVec 64} {Q : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ Q) m) : (region a 8 ⋆ Q) m :=
  sep_mono (P := cell64 a v) (P' := region a 8) (fun _ hc => cell64_to_region8 hc) h

private theorem sep_bytes_to_region {a : BitVec 64} {bs : List UInt8} {Q : Mem 64 → Prop}
    {m : Mem 64} (h : (bytes a bs ⋆ Q) m) : (region a bs.length ⋆ Q) m :=
  sep_mono (P := bytes a bs) (P' := region a bs.length) (fun _ hb => bytes_to_region hb) h

private theorem string_payload_to_region_tc {s : BitVec 64} {bs : List UInt8} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hcap : 32 + (bs.length + 1) ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
           cell64 (s + 16#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
           cell64 (s + 24#64) (BitVec.ofNat 64 bs.length) ⋆
           bytes (s + 32#64) (bs ++ [0]) ⋆
           region (s + BitVec.ofNat 64 (32 + (bs.length + 1))) (cap - (32 + (bs.length + 1))) ⋆
           R) m) :
    (region (s + 8#64) (cap - 8) ⋆ R) m := by
  have h1 := sep_cell64_to_region8 (a := s + 8#64) (v := BitVec.ofNat 64 (bs.length + 1))
    (by fperm hm)
  have h2 := sep_cell64_to_region8 (a := s + 16#64) (v := BitVec.ofNat 64 (bs.length + 1))
    (by fperm h1)
  have h3 := sep_cell64_to_region8 (a := s + 24#64) (v := BitVec.ofNat 64 bs.length) (by fperm h2)
  have h4 := sep_bytes_to_region (a := s + 32#64) (bs := bs ++ [0]) (by fperm h3)
  have hlen : (bs ++ [0]).length = bs.length + 1 := by simp
  rw [hlen] at h4
  have hA : (region (s + 8#64) 8 ⋆ region (s + 16#64) 8) = region (s + 8#64) 16 := by
    have e : s + 16#64 = s + 8#64 + BitVec.ofNat 64 8 := by bv_omega
    rw [e]; exact region_merge_eq (a := s + 8#64) (n1 := 8) (n2 := 8) (n := 16) rfl (by decide)
  have hB : (region (s + 8#64) 16 ⋆ region (s + 24#64) 8) = region (s + 8#64) 24 := by
    have e : s + 24#64 = s + 8#64 + BitVec.ofNat 64 16 := by bv_omega
    rw [e]; exact region_merge_eq (a := s + 8#64) (n1 := 16) (n2 := 8) (n := 24) rfl (by decide)
  have hC : (region (s + 8#64) 24 ⋆ region (s + 32#64) (bs.length + 1)) =
      region (s + 8#64) (24 + (bs.length + 1)) := by
    have e : s + 32#64 = s + 8#64 + BitVec.ofNat 64 24 := by bv_omega
    rw [e]
    exact region_merge_eq (a := s + 8#64) (n1 := 24) (n2 := bs.length + 1)
      (n := 24 + (bs.length + 1)) rfl (by omega)
  have hD : (region (s + 8#64) (24 + (bs.length + 1)) ⋆
      region (s + BitVec.ofNat 64 (32 + (bs.length + 1))) (cap - (32 + (bs.length + 1)))) =
      region (s + 8#64) (cap - 8) := by
    have e : s + BitVec.ofNat 64 (32 + (bs.length + 1)) =
        s + 8#64 + BitVec.ofNat 64 (24 + (bs.length + 1)) := by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add]; congr 2; omega
    rw [e]
    exact region_merge_eq (a := s + 8#64) (n1 := 24 + (bs.length + 1))
      (n2 := cap - (32 + (bs.length + 1))) (n := cap - 8) (by omega) (by omega)
  have h6 : ((((region (s + 8#64) 8 ⋆ region (s + 16#64) 8) ⋆ region (s + 24#64) 8) ⋆
      region (s + 32#64) (bs.length + 1)) ⋆
      region (s + BitVec.ofNat 64 (32 + (bs.length + 1)))
        (cap - (32 + (bs.length + 1))) ⋆ R) m := by
    fperm h4
  rw [hA, hB, hC] at h6
  have h7 : ((region (s + 8#64) (24 + (bs.length + 1)) ⋆
      region (s + BitVec.ofNat 64 (32 + (bs.length + 1))) (cap - (32 + (bs.length + 1)))) ⋆
      R) m := by fperm h6
  rw [hD] at h7; exact h7

private theorem ctor3_payload_to_region_tc {p a b c : BitVec 64} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hcap : 32 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) b ⋆ cell64 (p + 24#64) c ⋆
           region (p + 32#64) (cap - 32) ⋆ R) m) :
    (region (p + 8#64) (cap - 8) ⋆ R) m := by
  have h1 := sep_cell64_to_region8 (a := p + 8#64) (v := a) (by fperm hm)
  have h2 := sep_cell64_to_region8 (a := p + 16#64) (v := b) (by fperm h1)
  have h3 := sep_cell64_to_region8 (a := p + 24#64) (v := c) (by fperm h2)
  have hA : (region (p + 8#64) 8 ⋆ region (p + 16#64) 8) = region (p + 8#64) 16 := by
    have e : p + 16#64 = p + 8#64 + BitVec.ofNat 64 8 := by bv_omega
    rw [e]; exact region_merge_eq rfl (by decide)
  have hB : (region (p + 8#64) 16 ⋆ region (p + 24#64) 8) = region (p + 8#64) 24 := by
    have e : p + 24#64 = p + 8#64 + BitVec.ofNat 64 16 := by bv_omega
    rw [e]; exact region_merge_eq rfl (by decide)
  have hC : (region (p + 8#64) 24 ⋆ region (p + 32#64) (cap - 32)) =
      region (p + 8#64) (cap - 8) := by
    have e : p + 32#64 = p + 8#64 + BitVec.ofNat 64 24 := by bv_omega
    rw [e]; exact region_merge_eq (by omega) (by omega)
  have h4 : ((((region (p + 8#64) 8 ⋆ region (p + 16#64) 8) ⋆ region (p + 24#64) 8) ⋆
      region (p + 32#64) (cap - 32)) ⋆ R) m := by fperm h3
  rw [hA, hB, hC] at h4; exact h4

private theorem ctor2_payload_to_region_tc {p a b : BitVec 64} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hcap : 24 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) b ⋆
           region (p + 24#64) (cap - 24) ⋆ R) m) :
    (region (p + 8#64) (cap - 8) ⋆ R) m := by
  have h1 := sep_cell64_to_region8 (a := p + 8#64) (v := a) (by fperm hm)
  have h2 := sep_cell64_to_region8 (a := p + 16#64) (v := b) (by fperm h1)
  have hA : (region (p + 8#64) 8 ⋆ region (p + 16#64) 8) = region (p + 8#64) 16 := by
    have e : p + 16#64 = p + 8#64 + BitVec.ofNat 64 8 := by bv_omega
    rw [e]; exact region_merge_eq rfl (by decide)
  have hB : (region (p + 8#64) 16 ⋆ region (p + 24#64) (cap - 24)) =
      region (p + 8#64) (cap - 8) := by
    have e : p + 24#64 = p + 8#64 + BitVec.ofNat 64 16 := by bv_omega
    rw [e]; exact region_merge_eq (by omega) (by omega)
  have h3 : (((region (p + 8#64) 8 ⋆ region (p + 16#64) 8) ⋆
      region (p + 24#64) (cap - 24)) ⋆ R) m := by fperm h2
  rw [hA, hB] at h3; exact h3


public section

/-! ## 1. Exact-RC `sfDecGenSpec` Drain Lemmas (Live Non-Heap `st` / `kept` Safe) -/

/-- `SpecMono` wrapper for `FullWpL1Dec.sfDecGenSpec`. -/
theorem sfDecGenSpec_mono' : SpecMono sfDecGenSpec :=
  fun xs m Q1 Q2 X1 X2 h imp => sfDecGenSpec_mono xs m Q1 Q2 X1 X2 h imp

/-- Null or tagged-scalar `sfDecGenSpec`: pure no-op preserving all memory. -/
theorem sfDecGen_scalar {rt o : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hSc : o = 0#64 ∨ isTaggedScalar o = true) (hQ : Q (0#32, ()) m) :
    sfDecGenSpec (rt, o, ()) m Q X := by
  left; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left hSc]; exact hQ

/-- Shared / persistent / stuck `sfDecGenSpec` (`lkRcIsLastRef hdr.rc = false`): decrements
`hdr.rc` in place (if `> 1`) and frames ALL other memory (including `st`, `kept`, `MultiHeapInv`).
-/
theorem sfDecGen_shared {rt o : BitVec 64} {hdr : LeanObjHdr} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hNe : o ≠ 0#64) (hNs : isTaggedScalar o = false)
    (hNotLast : lkRcIsLastRef hdr.rc = false)
    (hm : (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m)
    (hQ : ∀ m', (LeanObjHdr.bytesRep.atPtr o (lkDecRc1 hdr) ⋆ R) m' → Q (0#32, ()) m') :
    sfDecGenSpec (rt, o, ()) m Q X := by
  left; dsimp only [lkDecNonFreeSpec]
  rw [ite_eq_right (by rintro (rfl | hs) <;> simp_all)]
  exact ⟨hdr, R, hNotLast, hm, hQ⟩

/-- Fresh `rc = 1` string (`lkMkStringHdr`, `0` children) drain via `sfDecGenSpec` under ARBITRARY
live non-heap blocks (`live` may contain `st`, `kept`, `ctx`, etc.): frees `s`, decrements
`rm.liveObjs`, and frames `F` untouched with `0` `del_stack` growth! -/
theorem sfDecGen_fresh_string {rt s : BitVec 64} {bs : List UInt8} {cap : Nat}
    {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hsNe : s ≠ 0#64) (hsNs : isTaggedScalar s = false) (hlNone : live s = none)
    (hcap : 32 + (bs.length + 1) ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hdl0 : rm.delLen = 0) (hlo : 1 ≤ rm.liveObjs) (hloLt : rm.liveObjs < 2 ^ 64)
    (hm : (MultiHeapInv rt regs (live.insert s cap) ⋆ lkRtMetaMem rt rm ⋆
           LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
           cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
           cell64 (s + 16#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
           cell64 (s + 24#64) (BitVec.ofNat 64 bs.length) ⋆
           bytes (s + 32#64) (bs ++ [0]) ⋆
           region (s + BitVec.ofNat 64 (32 + (bs.length + 1))) (cap - (32 + (bs.length + 1))) ⋆
           F) m)
    (hQ : ∀ regs' m', SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' live ⋆
       lkRtMetaMem rt { rm with liveObjs := rm.liveObjs - 1 } ⋆ F) m' → Q (1#32, ()) m') :
    sfDecGenSpec (rt, s, ()) m Q X := by
  right
  refine ⟨hsNe, hsNs, lkMkStringHdr, _, 1, rfl, by fperm hm, ?_⟩
  dsimp only [sfDecDrainLoopSpec, sfCps, sfDropChildrenGenSpec]
  refine ⟨lkMkStringHdr, _, by fperm hm, ?_⟩
  rw [ite_eq_left (by decide : lkMkStringHdr.tag = 249#8)]
  have hPay := string_payload_to_region_tc hcap hfit (by fperm hm)
  have hm1 : (cell64 s lkMkStringHdr.toWord ⋆ region (s + 8#64) (cap - 8) ⋆
      MultiHeapInv rt regs (live.insert s cap) ⋆ lkRtMetaMem rt rm ⋆ F) m := by
    have hH : (LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
        (region (s + 8#64) (cap - 8) ⋆ MultiHeapInv rt regs (live.insert s cap) ⋆
         lkRtMetaMem rt rm ⋆ F)) m := by fperm hPay
    change (cell64 s lkMkStringHdr.toWord ⋆ _) m at hH; fperm hH
  refine ⟨rfl, lkMkStringHdr.toWord, cap, regs, live.insert s cap, rm, F,
    hsNe, by omega, hfit, by simp [AllocMap.insert], hlo, hloLt, hm1, fun regs' m2 hg => ?_⟩
  rw [dite_eq_left hdl0, allocMap_erase_insert_tc hlNone]
  exact hQ regs' m2 hg

/-- Fresh `rc = 1` `Name.str` (`lkMkCtorHdr 1 2 8`, fields `[1#64, s]`) + fresh string `s` drain via
`sfDecGenSpec` on fast `del_cap = 16, del_len = 0` under arbitrary live non-heap blocks! -/
theorem sfDecGen_fresh_nameStr_fast16 {rt pfx s hashVal : BitVec 64} {bs : List UInt8}
    {cap1 cap2 : Nat} {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {ds : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hpNe : pfx ≠ 0#64) (hpNs : isTaggedScalar pfx = false)
    (hsNe : s ≠ 0#64) (hsNs : isTaggedScalar s = false)
    (hlS : live s = none) (hlP : (live.insert s cap1) pfx = none)
    (hcap1 : 32 + (bs.length + 1) ≤ cap1) (hfit1 : cap1 ≤ 2 ^ 64)
    (hcap2 : 32 ≤ cap2) (hfit2 : cap2 ≤ 2 ^ 64)
    (hdl0 : rm.delLen = 0) (hdc16 : rm.delCap = 16) (hdsLen : ds.length = 16)
    (hlo : 2 ≤ rm.liveObjs) (hloLt : rm.liveObjs < 2 ^ 64)
    (hm : (MultiHeapInv rt regs ((live.insert s cap1).insert pfx cap2) ⋆ lkRtMetaMem rt rm ⋆
           array64 rm.delStack ds ⋆
           LeanObjHdr.bytesRep.atPtr pfx (lkMkCtorHdr 1 2 8) ⋆
           cell64 (pfx + 8#64) 1#64 ⋆ cell64 (pfx + 16#64) s ⋆ cell64 (pfx + 24#64) hashVal ⋆
           region (pfx + 32#64) (cap2 - 32) ⋆
           LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
           cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
           cell64 (s + 16#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
           cell64 (s + 24#64) (BitVec.ofNat 64 bs.length) ⋆
           bytes (s + 32#64) (bs ++ [0]) ⋆
           region (s + BitVec.ofNat 64 (32 + (bs.length + 1))) (cap1 - (32 + (bs.length + 1))) ⋆
           F) m)
    (hQ : ∀ regs' m', SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' live ⋆
       lkRtMetaMem rt { rm with liveObjs := rm.liveObjs - 2 } ⋆
       array64 rm.delStack (ds.set 0 s) ⋆ F) m' → Q (1#32, ()) m') :
    sfDecGenSpec (rt, pfx, ()) m Q X := by
  right
  refine ⟨hpNe, hpNs, lkMkCtorHdr 1 2 8, _, 2, rfl, by fperm hm, ?_⟩
  dsimp only [sfDecDrainLoopSpec, sfCps, sfDropChildrenGenSpec]
  refine ⟨lkMkCtorHdr 1 2 8, _, by fperm hm, ?_⟩
  rw [ite_eq_right (by decide : (lkMkCtorHdr 1 2 8).tag ≠ 249#8)]
  refine ⟨by decide, [1#64, s], rfl, ?_⟩
  dsimp only [sfDropChildrenLoopSpec, sfCps, sfDecChildGenSpec]
  have ha0 : pfx + 8#64 + BitVec.ofNat 64 (0 * 8) = pfx + 8#64 := by bv_omega
  have ha1 : pfx + 8#64 + BitVec.ofNat 64 ((0 + 1) * 8) = pfx + 16#64 := by bv_omega
  refine ⟨⟨_, by rw [ha0]; fperm hm⟩, ?_⟩
  rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]
  refine ⟨rfl, _, by rw [ha0]; fperm hm, fun m1 hm1 => ?_⟩
  rw [ha0] at hm1
  refine ⟨⟨_, by rw [ha1]; fperm hm1⟩, ?_⟩
  rw [ite_eq_right (by rintro (rfl | hs) <;> simp_all)]
  refine ⟨lkMkStringHdr, _, by fperm hm1, ?_⟩
  rw [ite_eq_left (by decide : lkMkStringHdr.rc = 1#32)]
  refine Or.inr ⟨rm, ds, _, by omega, hdc16, hdsLen, by fperm hm1, fun m2 hm2 => ?_⟩
  refine ⟨rfl, rfl, _, by rw [ha1]; fperm hm2, fun m3 hm3 => ?_⟩
  rw [ha1] at hm3
  let rm1 : LkRtMeta := { rm with delLen := rm.delLen + 1 }
  have hPayP := ctor3_payload_to_region_tc (a := 1#64) (b := 1#64) (c := hashVal) hcap2 hfit2
    (by fperm hm3)
  have hm3' : (cell64 pfx (lkMkCtorHdr 1 2 8).toWord ⋆ region (pfx + 8#64) (cap2 - 8) ⋆
      MultiHeapInv rt regs ((live.insert s cap1).insert pfx cap2) ⋆ lkRtMetaMem rt rm1 ⋆
      (array64 rm.delStack (ds.set rm.delLen s) ⋆
       LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
       cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
       cell64 (s + 16#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
       cell64 (s + 24#64) (BitVec.ofNat 64 bs.length) ⋆
       bytes (s + 32#64) (bs ++ [0]) ⋆
       region (s + BitVec.ofNat 64 (32 + (bs.length + 1))) (cap1 - (32 + (bs.length + 1))) ⋆
       F)) m3 := by
    have hH := sep_hdr_to_cell64 (p := pfx) (hdr := lkMkCtorHdr 1 2 8) (by fperm hPayP); fperm hH
  refine ⟨rfl, (lkMkCtorHdr 1 2 8).toWord, cap2, regs, (live.insert s cap1).insert pfx cap2, rm1, _,
    hpNe, by omega, hfit2, by simp [AllocMap.insert], by dsimp [rm1]; omega,
    by dsimp [rm1]; omega, hm3', fun regs1 m4 hg1 => ?_⟩
  have hdl1Ne : rm1.delLen ≠ 0 := by dsimp [rm1]; omega
  rw [dite_eq_right hdl1Ne, allocMap_erase_insert_tc hlP]
  refine ⟨by dsimp [rm1]; omega, fun hm4 => ?_⟩
  have hle1 : rm1.delLen ≤ (ds.set rm.delLen s).length := by dsimp [rm1]; simp [hdsLen, hdl0]
  have hget0 : (ds.set rm.delLen s)[rm1.delLen - 1]'(by omega) = s := by
    have hi : rm1.delLen - 1 = rm.delLen := by change rm.delLen + 1 - 1 = rm.delLen; omega
    simp [hi, hdl0]
  refine ⟨ds.set rm.delLen s, _, hle1, by simp [hdsLen], by fperm hm4, ?_⟩
  rw [hget0]
  let rm2 : LkRtMeta := { rm1 with liveObjs := rm1.liveObjs - 1, delLen := rm1.delLen - 1 }
  have hPayS := string_payload_to_region_tc hcap1 hfit1 (by fperm hm4)
  refine ⟨lkMkStringHdr, _, by fperm hm4, ?_⟩
  rw [ite_eq_left (by decide : lkMkStringHdr.tag = 249#8)]
  have hm4' : (cell64 s lkMkStringHdr.toWord ⋆ region (s + 8#64) (cap1 - 8) ⋆
      MultiHeapInv rt regs1 (live.insert s cap1) ⋆ lkRtMetaMem rt rm2 ⋆
      (array64 rm.delStack (ds.set rm.delLen s) ⋆ F)) m4 := by
    have hH := sep_hdr_to_cell64 (p := s) (hdr := lkMkStringHdr) (by fperm hPayS); fperm hH
  refine ⟨rfl, lkMkStringHdr.toWord, cap1, regs1, live.insert s cap1, rm2, _,
    hsNe, by omega, hfit1, by simp [AllocMap.insert], by dsimp [rm2, rm1]; omega,
    by dsimp [rm2, rm1]; omega, hm4', fun regs2 m5 hg2 => ?_⟩
  have hdl20 : rm2.delLen = 0 := by dsimp [rm2, rm1]; omega
  rw [dite_eq_left hdl20, allocMap_erase_insert_tc hlS]
  intro hm5
  have hrmEq : { rm2 with liveObjs := rm2.liveObjs - 1 } =
      { rm with liveObjs := rm.liveObjs - 2 } := by
    cases rm; dsimp [rm2, rm1]; congr 1 <;> omega
  have hds0 : ds.set rm.delLen s = ds.set 0 s := by rw [hdl0]
  rw [hrmEq, hds0] at hm5
  exact hQ regs2 m5 (sameRegionsGeom_trans_i7 hg1 hg2) (by fperm hm5)

/-- Fresh `rc = 1` `Name.str` + fresh string `s` drain via `sfDecGenSpec` starting from
`del_cap = 0` (`del_stack: 0 → 16` growth under `¬ MultiMayOom regs 128`) under arbitrary live
non-heap blocks! -/
theorem sfDecGen_fresh_nameStr_grow0 {rt pfx s hashVal : BitVec 64} {bs : List UInt8}
    {cap1 cap2 : Nat} {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hpNe : pfx ≠ 0#64) (hpNs : isTaggedScalar pfx = false)
    (hsNe : s ≠ 0#64) (hsNs : isTaggedScalar s = false)
    (hlS : live s = none) (hlP : (live.insert s cap1) pfx = none)
    (hcap1 : 32 + (bs.length + 1) ≤ cap1) (hfit1 : cap1 ≤ 2 ^ 64)
    (hcap2 : 32 ≤ cap2) (hfit2 : cap2 ≤ 2 ^ 64)
    (hds0 : rm.delStack = 0#64) (hdl0 : rm.delLen = 0) (hdc0 : rm.delCap = 0)
    (hNoOom : ¬ MultiMayOom regs 128)
    (hlo : 2 ≤ rm.liveObjs) (hloLt : rm.liveObjs < 2 ^ 64)
    (hm : (MultiHeapInv rt regs ((live.insert s cap1).insert pfx cap2) ⋆ lkRtMetaMem rt rm ⋆
           LeanObjHdr.bytesRep.atPtr pfx (lkMkCtorHdr 1 2 8) ⋆
           cell64 (pfx + 8#64) 1#64 ⋆ cell64 (pfx + 16#64) s ⋆ cell64 (pfx + 24#64) hashVal ⋆
           region (pfx + 32#64) (cap2 - 32) ⋆
           LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
           cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
           cell64 (s + 16#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
           cell64 (s + 24#64) (BitVec.ofNat 64 bs.length) ⋆
           bytes (s + 32#64) (bs ++ [0]) ⋆
           region (s + BitVec.ofNat 64 (32 + (bs.length + 1))) (cap1 - (32 + (bs.length + 1))) ⋆
           F) m)
    (hQ : ∀ (np : BitVec 64) (regs' : List RegionEntry) (dcap : Nat) (rest : List (BitVec 64))
        (m' : Mem 64),
      SameRegionsGeom regs regs' → np ≠ 0#64 → np.toNat % 16 = 0 →
      128 ≤ dcap → dcap = allocCap 128 → dcap ≤ 2 ^ 64 →
      live np = none → np ≠ s → np ≠ pfx → rest.length = 15 →
      (MultiHeapInv rt regs' (live.insert np dcap) ⋆
       lkRtMetaMem rt { rm with delStack := np, delLen := 0, delCap := 16,
                                liveObjs := rm.liveObjs - 2 } ⋆
       array64 np (s :: rest) ⋆ region (np + 128#64) (dcap - 128) ⋆ F) m' →
      Q (1#32, ()) m') :
    sfDecGenSpec (rt, pfx, ()) m Q X := by
  right
  refine ⟨hpNe, hpNs, lkMkCtorHdr 1 2 8, _, 2, rfl, by fperm hm, ?_⟩
  dsimp only [sfDecDrainLoopSpec, sfCps, sfDropChildrenGenSpec]
  refine ⟨lkMkCtorHdr 1 2 8, _, by fperm hm, ?_⟩
  rw [ite_eq_right (by decide : (lkMkCtorHdr 1 2 8).tag ≠ 249#8)]
  refine ⟨by decide, [1#64, s], rfl, ?_⟩
  dsimp only [sfDropChildrenLoopSpec, sfCps, sfDecChildGenSpec]
  have ha0 : pfx + 8#64 + BitVec.ofNat 64 (0 * 8) = pfx + 8#64 := by bv_omega
  have ha1 : pfx + 8#64 + BitVec.ofNat 64 ((0 + 1) * 8) = pfx + 16#64 := by bv_omega
  refine ⟨⟨_, by rw [ha0]; fperm hm⟩, ?_⟩
  rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]
  refine ⟨rfl, _, by rw [ha0]; fperm hm, fun m1 hm1 => ?_⟩
  rw [ha0] at hm1
  refine ⟨⟨_, by rw [ha1]; fperm hm1⟩, ?_⟩
  rw [ite_eq_right (by rintro (rfl | hs) <;> simp_all)]
  refine ⟨lkMkStringHdr, _, by fperm hm1, ?_⟩
  rw [ite_eq_left (by decide : lkMkStringHdr.rc = 1#32)]
  refine Or.inl ⟨regs, (live.insert s cap1).insert pfx cap2, rm, _, hds0, hdl0, hdc0, hNoOom,
    by fperm hm1,
    fun np regs0 dcap rest m2 hg0 hnpNe hnpAl hd128 hdAc hdFit hnpNone hrest hm2 => ?_⟩
  have hnpNeP : np ≠ pfx := fun h => by subst h; simp [AllocMap.insert] at hnpNone
  have hnpNeS : np ≠ s := fun h => by subst h; simp [AllocMap.insert, hnpNeP] at hnpNone
  have hlNp : live np = none := by simpa [AllocMap.insert, hnpNeP, hnpNeS] using hnpNone
  refine ⟨rfl, rfl, _, by rw [ha1]; fperm hm2, fun m3 hm3 => ?_⟩
  rw [ha1] at hm3
  let rm1 : LkRtMeta := { rm with delStack := np, delLen := 1, delCap := 16 }
  let live1 : AllocMap := ((live.insert s cap1).insert pfx cap2).insert np dcap
  have hlive1P : live1 pfx = some cap2 := by simp [live1, AllocMap.insert, Ne.symm hnpNeP]
  have hPayP := ctor3_payload_to_region_tc (a := 1#64) (b := 1#64) (c := hashVal) hcap2 hfit2
    (by fperm hm3)
  have hm3' : (cell64 pfx (lkMkCtorHdr 1 2 8).toWord ⋆ region (pfx + 8#64) (cap2 - 8) ⋆
      MultiHeapInv rt regs0 live1 ⋆ lkRtMetaMem rt rm1 ⋆
      (array64 np (s :: rest) ⋆ region (np + 128#64) (dcap - 128) ⋆
       LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
       cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
       cell64 (s + 16#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
       cell64 (s + 24#64) (BitVec.ofNat 64 bs.length) ⋆
       bytes (s + 32#64) (bs ++ [0]) ⋆
       region (s + BitVec.ofNat 64 (32 + (bs.length + 1))) (cap1 - (32 + (bs.length + 1))) ⋆
       F)) m3 := by
    have hH := sep_hdr_to_cell64 (p := pfx) (hdr := lkMkCtorHdr 1 2 8) (by fperm hPayP); fperm hH
  refine ⟨rfl, (lkMkCtorHdr 1 2 8).toWord, cap2, regs0, live1, rm1, _,
    hpNe, by omega, hfit2, hlive1P, by dsimp [rm1]; omega, by dsimp [rm1]; omega, hm3',
    fun regs1 m4 hg1 => ?_⟩
  rw [dite_eq_right (by dsimp [rm1]; omega)]
  have hEraseP : AllocMap.erase live1 pfx = (live.insert s cap1).insert np dcap := by
    funext q; unfold AllocMap.erase live1 AllocMap.insert
    by_cases hqp : q = pfx
    · subst hqp; simp [Ne.symm hnpNeP]; exact hlP.symm
    · simp [hqp]
  rw [hEraseP]
  refine ⟨by dsimp [rm1]; omega, fun hm4 => ?_⟩
  refine ⟨s :: rest, _, by dsimp [rm1]; simp, by simp [hrest], by fperm hm4, ?_⟩
  have hget0 : (s :: rest)[rm1.delLen - 1]'(by dsimp [rm1]; simp) = s := rfl
  rw [hget0]
  let rm2 : LkRtMeta := { rm1 with liveObjs := rm1.liveObjs - 1, delLen := rm1.delLen - 1 }
  have hPayS := string_payload_to_region_tc hcap1 hfit1 (by fperm hm4)
  refine ⟨lkMkStringHdr, _, by fperm hm4, ?_⟩
  rw [ite_eq_left (by decide : lkMkStringHdr.tag = 249#8)]
  have hlive2S : ((live.insert s cap1).insert np dcap) s = some cap1 := by
    simp [AllocMap.insert, Ne.symm hnpNeS]
  have hm4' : (cell64 s lkMkStringHdr.toWord ⋆ region (s + 8#64) (cap1 - 8) ⋆
      MultiHeapInv rt regs1 ((live.insert s cap1).insert np dcap) ⋆ lkRtMetaMem rt rm2 ⋆
      (array64 np (s :: rest) ⋆ region (np + 128#64) (dcap - 128) ⋆ F)) m4 := by
    have hH := sep_hdr_to_cell64 (p := s) (hdr := lkMkStringHdr) (by fperm hPayS); fperm hH
  refine ⟨rfl, lkMkStringHdr.toWord, cap1, regs1, (live.insert s cap1).insert np dcap, rm2, _,
    hsNe, by omega, hfit1, hlive2S, by dsimp [rm2, rm1]; omega,
    by dsimp [rm2, rm1]; omega, hm4', fun regs2 m5 hg2 => ?_⟩
  have hdl20 : rm2.delLen = 0 := rfl
  rw [dite_eq_left hdl20]
  have hEraseS : AllocMap.erase ((live.insert s cap1).insert np dcap) s = live.insert np dcap := by
    funext q; unfold AllocMap.erase AllocMap.insert
    by_cases hqs : q = s
    · subst hqs; simp [Ne.symm hnpNeS]; exact hlS.symm
    · simp [hqs]
  rw [hEraseS]
  intro hm5
  have hrmEq : { rm2 with liveObjs := rm2.liveObjs - 1 } =
      { rm with delStack := np, delLen := 0, delCap := 16, liveObjs := rm.liveObjs - 2 } := by
    cases rm; dsimp [rm2, rm1]; rfl
  rw [hrmEq] at hm5
  exact hQ np regs2 dcap rest m5 (sameRegionsGeom_trans_i7 hg0 (sameRegionsGeom_trans_i7 hg1 hg2))
    hnpNe hnpAl hd128 hdAc hdFit hlNp hnpNeS hnpNeP hrest (by fperm hm5)

/-! ## 2. Real Compiled C0 Generalized WPs over `sfDecGenSpec` (`0` `LkTwoZoneInv`) -/

/-- `lk_list_cons` spec backed by `sfDecGenSpec` on OOM (works under live non-heap blocks!). -/
@[expose] def lkListConsGenSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, hd, tl, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 24 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        sfDecGenSpec (rt, hd, ()) m1
          (fun _ m2 =>
            sfDecGenSpec (rt, tl, ()) m2 (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          24 ≤ cap ∧ cap = allocCap 24 ∧ cap ≤ 2 ^ 64 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 0) ⋆
           cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) tl ⋆
           region (p + 24#64) (cap - 24) ⋆ R) m') →
        Q (p, ()) m')

theorem lkListConsGenSpec_mono : SpecMono lkListConsGenSpec := by
  rintro ⟨rt, hd, tl, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, rm, R, hm, hOom, hQ⟩ imp
  exact ⟨regs, live, rm, R, hm,
    fun m1 ho hm1 => sfDecGenSpec_mono' _ _ _ _ _ _ (hOom m1 ho hm1) fun _ m2 h2 =>
      sfDecGenSpec_mono' _ _ _ _ _ _ h2 fun _ m3 h3 => imp _ _ h3,
    fun p m' h => imp _ _ (hQ p m' h)⟩

/-- Real compiled C0 WP of `lk_list_cons.body` backed by `sfDecGenSpec`! -/
theorem lk_list_cons_gen_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" sfDecGenSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkListConsGenSpec xs m Q X → Func.wp Γ lk_list_cons.body xs m Q X := by
  dsimp [lk_list_cons]; rintro ⟨rt, hd, tl, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_list_cons_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hAlloc
      dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
      rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
      refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
      rcases hres with ⟨rfl, hoom, hm1⟩ |
          ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
      · sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine sfDecGenSpec_mono' _ _ _ _ _ _ (hOom m1 hoom hm1) fun _ m2 hdec2 => ?_
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                refine sfDecGenSpec_mono' _ _ _ _ _ _ hdec2 fun _ m3 hQ3 => by
                  clear hQ; sym => fsteps
      · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
        change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 0) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
          region (p + 24#64) (cap - 24) ⋆ R) m1 at hm1
        simp only [array64, sep_emp] at hm1
        have h16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
        rw [h16] at hm1
        let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 0) ⋆ region (p + 24#64) (cap - 24) ⋆ R
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            have ha0 : p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
              change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
            refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ FKeep,
              by rw [ha0]; dsimp only [FKeep]; fperm hm1, fun m2 hm2 => ?_⟩
            rw [ha0] at hm2
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                have ha1 : p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
                  rw [BitVec.add_assoc]; rfl
                refine ⟨1#64, cell64 (p + 8#64) hd ⋆ FKeep,
                  by rw [ha1]; fperm hm2, fun m3 hm3 => ?_⟩
                rw [ha1] at hm3
                have hfin := hQ p m3 ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                  by omega, hnone, by dsimp only [FKeep] at hm3; fperm hm3⟩
                clear hOom hQ; sym => fsteps

/-- `lk_level_mk_param` spec backed by `sfDecGenSpec` on OOM (works under live non-heap blocks!). -/
@[expose] def lkLevelMkParamGenSpec : Spec [i64, i64] [i64] :=
  fun (rt, nm, ()) m Q _ =>
    ∃ (nh : BitVec 64) (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (R : Mem 64 → Prop),
      lkNameHashAt nm nh m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 24 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        sfDecGenSpec (rt, nm, ()) m1 (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          24 ≤ cap ∧ cap = allocCap 24 ∧ cap ≤ 2 ^ 64 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 1 8) ⋆
           cell64 (p + 8#64) nm ⋆
           cell64 (p + 16#64) (lkLevelMkData (lkMixHash 2239#64 nh) 0 false true) ⋆
           region (p + 24#64) (cap - 24) ⋆ R) m') →
        Q (p, ()) m')

theorem lkLevelMkParamGenSpec_mono : SpecMono lkLevelMkParamGenSpec := by
  rintro ⟨rt, nm, ⟨⟩⟩ m Q1 Q2 _ _ ⟨nh, regs, live, rm, R, hAt, hm, hOom, hQ⟩ imp
  exact ⟨nh, regs, live, rm, R, hAt, hm,
    fun m1 ho hm1 => sfDecGenSpec_mono' _ _ _ _ _ _ (hOom m1 ho hm1) fun _ m2 h2 => imp _ _ h2,
    fun p m' h => imp _ _ (hQ p m' h)⟩

/-- Real compiled C0 WP of `lk_level_mk_param.body` backed by `sfDecGenSpec`! -/
theorem lk_level_mk_param_gen_wp (Γ : Env)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" sfDecGenSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkLevelMkParamGenSpec xs m Q X → Func.wp Γ lk_level_mk_param.body xs m Q X := by
  dsimp [lk_level_mk_param]; rintro ⟨rt, nm, ⟨⟩⟩ m Q X ⟨nh, regs, live, rm, R, hAt, hm, hOom, hQ⟩
  unfold Func.wp lk_level_mk_param_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
      refine lkNameHashSpec_of_at hAt ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkLevelMkDataSpec]
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hAlloc
                  dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
                  rw [ite_eq_right
                    (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
                  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
                  rcases hres with ⟨rfl, hoom, hm1⟩ |
                      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _,
                       hp_fit, hnone, hm1⟩
                  · sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        refine sfDecGenSpec_mono' _ _ _ _ _ _ (hOom m1 hoom hm1) fun _ m2 hQ2 => by
                          clear hQ; sym => fsteps
                  · have hcap_ge : 24 ≤ cap := hal_le
                    let rm' : LkRtMeta :=
                      { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
                    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                      lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 1 8) ⋆
                      array64 (p + 8#64) [1#64] ⋆ region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
                    obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 16)
                      (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                        lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 1 8) ⋆
                        array64 (p + 8#64) [1#64] ⋆ R)
                      (by omega) (by omega) (by fperm hm1)
                    simp only [array64, sep_emp] at hm2
                    let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                      lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 1 8) ⋆
                      region (p + 24#64) (cap - 24) ⋆ R
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                        have ha0 : p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
                          change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
                        refine ⟨1#64, cell64 (p + 16#64) wd ⋆ FKeep,
                          by rw [ha0]; dsimp only [FKeep]; fperm hm2, fun m2 hm3 => ?_⟩
                        rw [ha0] at hm3
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hSetU64
                            dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                            have ha8 : p + 8#64 + ((8 : BitVec 32).setWidth 64) = p + 16#64 := by
                              rw [BitVec.add_assoc]; rfl
                            refine ⟨wd, cell64 (p + 8#64) nm ⋆ FKeep,
                              by rw [ha8]; fperm hm3, fun m3 hm4 => ?_⟩
                            rw [ha8] at hm4
                            have hfin := hQ p m3 ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le,
                              hcap_ac, by omega, hnone, by dsimp only [FKeep] at hm4; fperm hm4⟩
                            clear hOom hQ; sym => fsteps

/-- Sequential `sfDecGenSpec` list-drop CPS preserving `Keep` at every step. -/
@[expose] def lkIndDecListKeepGen (rt : BitVec 64) (Keep : Mem 64 → Prop) :
    List (BitVec 64) → Mem 64 → (Mem 64 → Prop) → Prop
  | [], m, K => Keep m ∧ K m
  | x :: xs, m, K =>
    Keep m ∧
    sfDecGenSpec (rt, x, ()) m (fun _ m1 => lkIndDecListKeepGen rt Keep xs m1 K)
      (fun _ _ _ _ => False)

theorem lkIndDecListKeepGen_mono (rt : BitVec 64) (Keep : Mem 64 → Prop) :
    ∀ xs m K1 K2, (∀ m', K1 m' → K2 m') →
      lkIndDecListKeepGen rt Keep xs m K1 → lkIndDecListKeepGen rt Keep xs m K2
  | [], _, _, _, imp, ⟨hK, h1⟩ => ⟨hK, imp _ h1⟩
  | _ :: xs, _, _, _, imp, ⟨hK, hStep⟩ =>
    ⟨hK, sfDecGenSpec_mono' _ _ _ _ _ _ hStep fun _ m1 h1 =>
      lkIndDecListKeepGen_mono rt Keep xs m1 _ _ imp h1⟩

/-- `lk_ind_objvec_destroy` spec backed by `sfDecGenSpec` (works under live non-heap blocks!). -/
@[expose] def lkIndObjVecDestroyGenSpec : Spec [i64, i64] [] :=
  fun (rt, v, ()) m Q _ =>
    if v = 0#64 then Q () m
    else
      ∃ (data sz cap : BitVec 64),
        if data = 0#64 then
          ∃ R : Mem 64 → Prop,
            (lkIndObjVecMem v 0#64 sz cap ⋆ R) m ∧
            ∀ m1, (lkIndObjVecMem v 0#64 0#64 0#64 ⋆ R) m1 → Q () m1
        else
          ∃ (xs : List (BitVec 64)) (allocCap : Nat),
            xs.length = sz.toNat ∧ sz.toNat * 8 ≤ allocCap ∧ allocCap ≤ 2 ^ 64 ∧
            lkIndDecListKeepGen rt
              (fun m' => ∃ Rk, (lkIndObjVecMem v data sz cap ⋆ lkU64Array data xs ⋆
                region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8) ⋆ Rk) m')
              xs m fun m1 =>
                ∃ (regs : List RegionEntry) (live : AllocMap) (R1 : Mem 64 → Prop),
                  live data = some allocCap ∧
                  (MultiHeapInv rt regs live ⋆ lkIndObjVecMem v data sz cap ⋆
                   lkU64Array data xs ⋆
                   region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8) ⋆
                   R1) m1 ∧
                  ∀ regs' m2, SameRegionsGeom regs regs' →
                    (MultiHeapInv rt regs' (live.erase data) ⋆
                     lkIndObjVecMem v 0#64 0#64 0#64 ⋆ R1) m2 → Q () m2

theorem lkIndObjVecDestroyGenSpec_mono : SpecMono lkIndObjVecDestroyGenSpec := by
  rintro ⟨rt, v, ⟨⟩⟩ m Q1 Q2 _ _ h imp
  dsimp only [lkIndObjVecDestroyGenSpec] at h ⊢
  by_cases hv : v = 0#64
  · rw [ite_eq_left hv] at h ⊢; exact imp _ _ h
  rw [ite_eq_right hv] at h ⊢
  rcases h with ⟨data, sz, cap, hbr⟩
  refine ⟨data, sz, cap, ?_⟩
  by_cases hd : data = 0#64
  · rw [ite_eq_left hd] at hbr ⊢
    rcases hbr with ⟨R, hm, hQ⟩; exact ⟨R, hm, fun m1 hm1 => imp _ _ (hQ m1 hm1)⟩
  · rw [ite_eq_right hd] at hbr ⊢
    rcases hbr with ⟨xs, ac, hl, hle, hfit, hCh⟩
    refine ⟨xs, ac, hl, hle, hfit, lkIndDecListKeepGen_mono rt _ xs m _ _ ?_ hCh⟩
    rintro m1 ⟨regs, live, R1, hlv, hm1, hPost⟩
    exact ⟨regs, live, R1, hlv, hm1, fun regs' m2 hg hm2 => imp _ _ (hPost regs' m2 hg hm2)⟩

/-- Real compiled C0 WP of `lk_ind_objvec_destroy.body` backed by `sfDecGenSpec`! -/
theorem lk_ind_objvec_destroy_gen_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" sfDecGenSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkIndObjVecDestroyGenSpec xs m Q X →
      Func.wp Γ lk_ind_objvec_destroy.body xs m Q X := by
  dsimp [lk_ind_objvec_destroy]; rintro ⟨rt, v, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ind_objvec_destroy_body; dsimp only [lkIndObjVecDestroyGenSpec] at hspec
  by_cases hv0 : v = 0#64
  · rw [ite_eq_left hv0] at hspec; subst hv0; sym => fsteps
  rw [ite_eq_right hv0] at hspec
  rcases hspec with ⟨data, sz, cap, hbr⟩
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_state0 (α := Unit)
      (fun _ m' => ∃ R, (lkIndObjVecMem v data sz cap ⋆ R) m' ∧
        ∀ m2, (lkIndObjVecMem v 0#64 0#64 0#64 ⋆ R) m2 → Q () m2)
      (fun _J _ m' ⟨R, hm', hQ'⟩ => by
        unfold lkIndObjVecMem at hm' hQ'
        sym => fsteps; tactic => rename_i m2 hm2; framecalc using hm2)
      (fun J hJ => ?_)
    by_cases hd0 : data = 0#64
    · subst hd0; rw [ite_eq_left rfl] at hbr; rcases hbr with ⟨R, hm, hQ⟩
      have hJ' : J () m := hJ () m ⟨R, hm, hQ⟩
      unfold lkIndObjVecMem at hm; clear hJ; sym => fsteps
    · rw [ite_eq_right hd0] at hbr
      rcases hbr with ⟨xs, allocCap, hlen, hle, hfit, hChain⟩
      have hK0 : ∃ Rk, (lkIndObjVecMem v data sz cap ⋆ lkU64Array data xs ⋆
          region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8) ⋆ Rk) m := by
        cases xs with | nil => exact hChain.1 | cons _ _ => exact hChain.1
      rcases hK0 with ⟨Rk0, hm0⟩; unfold lkIndObjVecMem at hm0
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64]) (α := BitVec 64)
          (fun i => (i, ())) (fun i => sz.toNat - i.toNat)
          (fun i => i.toNat ≤ sz.toNat)
          (fun i m1 =>
            lkIndDecListKeepGen rt
              (fun m' => ∃ Rk, (lkIndObjVecMem v data sz cap ⋆ lkU64Array data xs ⋆
                region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8) ⋆ Rk) m')
              (xs.drop i.toNat) m1 fun m2 =>
                ∃ regs live R1, live data = some allocCap ∧
                  (MultiHeapInv rt regs live ⋆ lkIndObjVecMem v data sz cap ⋆
                   lkU64Array data xs ⋆
                   region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8) ⋆
                   R1) m2 ∧
                  ∀ regs' m3, SameRegionsGeom regs regs' →
                    (MultiHeapInv rt regs' (live.erase data) ⋆
                     lkIndObjVecMem v 0#64 0#64 0#64 ⋆ R1) m3 → Q () m3)
          emp (fun _L hL => hL 0#64 m (Nat.zero_le _) (by simpa [sep_emp] using hChain))
          fun _L i m1 hile hInv ih => ?_
        rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
        by_cases hilt : i.toNat < sz.toNat
        · have hult : i.ult sz = true := by simp [BitVec.ult, hilt]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hdrop : xs.drop i.toNat = (xs[i.toNat]'(by omega)) :: xs.drop (i.toNat + 1) :=
            List.drop_eq_getElem_cons (by omega)
          rw [hdrop] at hInv; rcases hInv with ⟨⟨Rk, hmK⟩, hStep⟩
          have hsp := lkU64Array_split data xs i.toNat (by omega)
          have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hmEl : (lkIndObjVecMem v data sz cap ⋆
              cell64 (data + i * 8#64) (xs[i.toNat]'(by omega)) ⋆
              (lkU64Array data (xs.take i.toNat) ⋆
               lkU64Array (data + BitVec.ofNat 64 ((i.toNat + 1) * 8)) (xs.drop (i.toNat + 1)) ⋆
               region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8) ⋆ Rk))
              m1 := by
            rw [hm8]; rw [hsp] at hmK; framecalc using hmK
          unfold lkIndObjVecMem at hmEl
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine sfDecGenSpec_mono' _ _ _ _ _ _ hStep fun _ m2 hNext => ?_
            have hgo := ih (i + 1#64) m2 (by rw [hi1]; omega) (by rw [hi1]; omega)
              (by rw [sep_emp, hi1]; exact hNext)
            clear ih; sym => fsteps
        · have hult : i.ult sz = false := by simp [BitVec.ult, hilt]
          have hdnil : xs.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
          rw [hdnil] at hInv; rcases hInv with ⟨_, regs, live, R1, hlive, hm1, hPost⟩
          have hreg1 : (region data (xs.length * 8) ⋆
              (region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8) ⋆
               MultiHeapInv rt regs live ⋆ lkIndObjVecMem v data sz cap ⋆ R1)) m1 :=
            sep_mono (P := lkU64Array data xs)
              (fun _ h => lkU64Array_to_region data xs (by omega) h) (by framecalc using hm1)
          rw [hlen] at hreg1
          have hmerge : (region data (sz.toNat * 8) ⋆
              region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8)) =
              region data allocCap :=
            (region_split_at (p := data) (a := sz.toNat * 8) (b := allocCap) hle hfit).symm
          have hreg : (MultiHeapInv rt regs live ⋆ region data allocCap ⋆
              (lkIndObjVecMem v data sz cap ⋆ R1)) m1 := by
            have h2 : ((region data (sz.toNat * 8) ⋆
                region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8)) ⋆
                (MultiHeapInv rt regs live ⋆ lkIndObjVecMem v data sz cap ⋆ R1)) m1 := by
              framecalc using hreg1
            rw [hmerge] at h2; framecalc using h2
          unfold lkIndObjVecMem at hm1; clear ih
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
            refine ⟨regs, live, lkIndObjVecMem v data sz cap ⋆ R1, ?_⟩
            rw [ite_eq_right hd0]
            refine ⟨allocCap, hlive, hreg, fun regs' m2 hg hm2 => ?_⟩
            exact hJ () m2 ⟨MultiHeapInv rt regs' (AllocMap.erase live data) ⋆ R1,
              by framecalc using hm2, fun m3 hm3 => hPost regs' m3 hg (by framecalc using hm3)⟩

/-- `lk_lctx_destroy` spec backed by `sfDecGenSpec` (works under live non-heap blocks!). -/
@[expose] def lkLctxDestroyGenSpec : Spec [i64, i64] [] :=
  fun (rt, lctx, ()) m Q _ =>
    ∃ (head numIdx pool : BitVec 64) (R : Mem 64 → Prop),
      (lkLocalCtxMem lctx head numIdx pool ⋆ R) m ∧
      ∀ m1, (lkLocalCtxMem lctx 1#64 0#64 pool ⋆ R) m1 →
        sfDecGenSpec (rt, head, ()) m1 (fun _ m2 => Q () m2) (fun _ _ _ _ => False)

theorem lkLctxDestroyGenSpec_mono : SpecMono lkLctxDestroyGenSpec := by
  rintro ⟨rt, lctx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨h, n, p, R, hm, hk⟩ imp
  exact ⟨h, n, p, R, hm, fun m1 hm1 =>
    sfDecGenSpec_mono' _ _ _ _ _ _ (hk m1 hm1) fun _ m2 hq => imp _ _ hq⟩

/-- Real compiled C0 WP of `lk_lctx_destroy.body` backed by `sfDecGenSpec`! -/
theorem lk_lctx_destroy_gen_wp (Γ : Env) (hDec : Γ.Has "lk_dec" sfDecGenSpec) :
    ∀ xs m Q X, lkLctxDestroyGenSpec xs m Q X → Func.wp Γ lk_lctx_destroy.body xs m Q X := by
  dsimp [lk_lctx_destroy]; rintro ⟨rt, lctx, ⟨⟩⟩ m Q X ⟨head, numIdx, pool, R, hm, hk⟩
  unfold lkLocalCtxMem at hm; unfold Func.wp lk_lctx_destroy_body
  sym => fsteps_nogrp; ftactic =>
    rename_i m1 hm1
    have h1 := hk m1 (by unfold lkLocalCtxMem; framecalc using hm1)
    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
    exact sfDecGenSpec_mono' _ _ _ _ _ _ h1 fun _ _ hq => by sym => fsteps

/-- Generalized post-rollback teardown chain of `lk_nested_state_destroy` backed by `sfDecGenSpec`,
`lkIndObjVecDestroyGenSpec`, `lkLctxDestroyGenSpec`, and `sfNgenDestroyGenSpec`! -/
@[expose] def lkNestedStateAfterRollbackGen (rt st : BitVec 64) (Q : Post []) (m1 : Mem 64) :
    Prop :=
  lkCps lkIndObjVecDestroyGenSpec (rt, st + 296#64, ()) (fun () =>
  lkCps lkIndObjVecDestroyGenSpec (rt, st + 272#64, ()) (fun () =>
  lkCps lkIndObjVecDestroyGenSpec (rt, st + 248#64, ()) (fun () =>
  lkCps lkIndObjVecDestroyGenSpec (rt, st + 224#64, ()) (fun () =>
  lkCps lkIndObjVecDestroyGenSpec (rt, st + 200#64, ()) (fun () =>
  lkCps lkIndObjVecDestroyGenSpec (rt, st + 176#64, ()) (fun () =>
  lkCps lkIndObjVecDestroyGenSpec (rt, st + 152#64, ()) (fun () =>
  lkCps lkIndObjVecDestroyGenSpec (rt, st + 128#64, ()) (fun () m2 =>
    ∃ (gn : BitVec 64) (R2 : Mem 64 → Prop), (cell64 (st + 104#64) gn ⋆ R2) m2 ∧
    lkCps sfDecGenSpec (rt, gn, ()) (fun _ m3 =>
      ∃ (lvls : BitVec 64) (R3 : Mem 64 → Prop), (cell64 (st + 96#64) lvls ⋆ R3) m3 ∧
      lkCps sfDecGenSpec (rt, lvls, ()) (fun _ =>
        lkCps lkLctxDestroyGenSpec (rt, st + 48#64, ()) (fun () =>
          lkCps sfNgenDestroyGenSpec (rt, st + 32#64, ()) (fun () =>
            lkCps c0MheapFreeSpec (rt, st, ()) Q))) m3) m2)))))))) m1

theorem lkNestedStateAfterRollbackGen_mono {rt st : BitVec 64} {Q1 Q2 : Post []} {m : Mem 64}
    (h : lkNestedStateAfterRollbackGen rt st Q1 m) (imp : ∀ r m', Q1 r m' → Q2 r m') :
    lkNestedStateAfterRollbackGen rt st Q2 m := by
  refine lkCps_mono lkIndObjVecDestroyGenSpec_mono h fun () _ h => ?_
  refine lkCps_mono lkIndObjVecDestroyGenSpec_mono h fun () _ h => ?_
  refine lkCps_mono lkIndObjVecDestroyGenSpec_mono h fun () _ h => ?_
  refine lkCps_mono lkIndObjVecDestroyGenSpec_mono h fun () _ h => ?_
  refine lkCps_mono lkIndObjVecDestroyGenSpec_mono h fun () _ h => ?_
  refine lkCps_mono lkIndObjVecDestroyGenSpec_mono h fun () _ h => ?_
  refine lkCps_mono lkIndObjVecDestroyGenSpec_mono h fun () _ h => ?_
  refine lkCps_mono lkIndObjVecDestroyGenSpec_mono h fun () _ ⟨gn, R2, hm2, h2⟩ => ?_
  refine ⟨gn, R2, hm2, lkCps_mono sfDecGenSpec_mono' h2 fun _ _ ⟨lv, R3, hm3, h3⟩ => ?_⟩
  refine ⟨lv, R3, hm3, lkCps_mono sfDecGenSpec_mono' h3 fun _ _ h4 => ?_⟩
  refine lkCps_mono lkLctxDestroyGenSpec_mono h4 fun () _ h5 => ?_
  refine lkCps_mono (fun _ _ _ _ _ _ h i => by
    rcases h with ⟨p, n, R, hm, hk⟩
    exact ⟨p, n, R, hm, fun m1 hm1 =>
      sfDecGenSpec_mono' _ _ _ _ _ _ (hk m1 hm1) fun _ _ hq => i _ _ hq⟩)
    h5 fun () _ h6 => ?_
  exact lkCps_mono c0MheapFreeSpec_mono h6 imp

/-- Generalized `lk_nested_state_destroy(st, do_rollback)` WP contract backed by `sfDecGenSpec`! -/
@[expose] def lkNestedStateDestroyGenSpec : Spec [i64, i32] [] :=
  fun (st, doRb, ()) m Q _ =>
    if st = 0#64 then Q () m
    else
      ∃ (rt : BitVec 64) (R0 : Mem 64 → Prop), (cell64 st rt ⋆ R0) m ∧
        if doRb = 0#32 then lkNestedStateAfterRollbackGen rt st Q m
        else
          ∃ (pool env : BitVec 64) (R1 : Mem 64 → Prop),
            (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆ R1) m ∧
            lkCps lkEnvEraseVecSpec (rt, pool, env, st + 296#64, ())
              (fun () m1 => lkNestedStateAfterRollbackGen rt st Q m1) m

private theorem lkEnvEraseVecSpec_mono_tc : SpecMono lkEnvEraseVecSpec := by
  have hErCh : ∀ rt pool env K xs m (A B : Mem 64 → Prop),
      lkIndRollbackEraseChain rt pool env K xs m A → (∀ m', A m' → B m') →
      lkIndRollbackEraseChain rt pool env K xs m B := by
    intro rt pool env K xs; induction xs with
    | nil => intro m A B ⟨hk, ha⟩ hi; exact ⟨hk, hi _ ha⟩
    | cons x rest ih =>
      intro m A B ⟨hk, h1⟩ hi
      exact ⟨hk, lkCps_mono lkEnvEraseCoreSpec_mono h1 fun _ m1 h2 => ih m1 A B h2 hi⟩
  rintro ⟨rt, pool, env, names, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkEnvEraseVecSpec] at h ⊢
  by_cases h0 : env = 0#64 ∨ names = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨data, sz, cap, hbr⟩; refine ⟨data, sz, cap, ?_⟩
  by_cases hd : data = 0#64
  · rw [ite_eq_left hd] at hbr ⊢; exact ⟨hbr.1, himp _ _ hbr.2⟩
  · rw [ite_eq_right hd] at hbr ⊢; rcases hbr with ⟨xs, hlen, hfit, hch⟩
    exact ⟨xs, hlen, hfit, hErCh _ _ _ _ _ _ _ _ hch fun m1 => himp () m1⟩

theorem lkNestedStateDestroyGenSpec_mono : SpecMono lkNestedStateDestroyGenSpec := by
  rintro ⟨st, doRb, ⟨⟩⟩ m Q1 Q2 _ _ h imp
  dsimp only [lkNestedStateDestroyGenSpec] at h ⊢
  by_cases hst : st = 0#64
  · rw [ite_eq_left hst] at h ⊢; exact imp _ _ h
  rw [ite_eq_right hst] at h ⊢
  rcases h with ⟨rt, R0, hm0, hbr⟩
  refine ⟨rt, R0, hm0, ?_⟩
  by_cases hrb : doRb = 0#32
  · rw [ite_eq_left hrb] at hbr ⊢; exact lkNestedStateAfterRollbackGen_mono hbr imp
  · rw [ite_eq_right hrb] at hbr ⊢
    rcases hbr with ⟨pool, env, R1, hm1, hEv⟩
    exact ⟨pool, env, R1, hm1, lkCps_mono lkEnvEraseVecSpec_mono_tc hEv fun () m1 h1 =>
      lkNestedStateAfterRollbackGen_mono h1 imp⟩

/-- Real compiled C0 WP of `lk_nested_state_destroy.body` backed by `sfDecGenSpec` (works cleanly
under live non-heap `st` & `kept` blocks with ZERO `LkTwoZoneInv`)! -/
theorem lk_nested_state_destroy_gen_wp (Γ : Env)
    (hEraseVec : Γ.Has "lk_env_erase_vec" lkEnvEraseVecSpec)
    (hOvDest : Γ.Has "lk_ind_objvec_destroy" lkIndObjVecDestroyGenSpec)
    (hDec : Γ.Has "lk_dec" sfDecGenSpec)
    (hLctxDest : Γ.Has "lk_lctx_destroy" lkLctxDestroyGenSpec)
    (hNgenDest : Γ.Has "lk_ngen_destroy" sfNgenDestroyGenSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkNestedStateDestroyGenSpec xs m Q X →
      Func.wp Γ lk_nested_state_destroy.body xs m Q X := by
  dsimp [lk_nested_state_destroy]; rintro ⟨st, doRb, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_nested_state_destroy_body; dsimp only [lkNestedStateDestroyGenSpec] at hspec
  by_cases hst0 : st = 0#64
  · rw [ite_eq_left hst0] at hspec; subst hst0; sym => fsteps
  rw [ite_eq_right hst0] at hspec; rcases hspec with ⟨rt, R0, hm0, hBody⟩
  have hNgenMono : SpecMono sfNgenDestroyGenSpec := by
    rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨p, n, R, hm, hk⟩ i
    exact ⟨p, n, R, hm, fun m1 hm1 =>
      sfDecGenSpec_mono' _ _ _ _ _ _ (hk m1 hm1) fun _ _ hq => i _ _ hq⟩
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_state0 (α := Unit) (fun _ m1 => lkNestedStateAfterRollbackGen rt st Q m1)
      (fun _J1 _ m1 h1 => ?_) (fun J1 hJ1 => ?_)
    · sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hOvDest lkIndObjVecDestroyGenSpec_mono h1 fun () _ h => ?_
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hOvDest lkIndObjVecDestroyGenSpec_mono h fun () _ h => ?_
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_m hOvDest lkIndObjVecDestroyGenSpec_mono h fun () _ h => ?_
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hOvDest lkIndObjVecDestroyGenSpec_mono h fun () _ h => ?_
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_m hOvDest lkIndObjVecDestroyGenSpec_mono h fun () _ h => ?_
                sym => fsteps_nogrp; ftactic =>
                  refine wp_call_m hOvDest lkIndObjVecDestroyGenSpec_mono h fun () _ h => ?_
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_m hOvDest lkIndObjVecDestroyGenSpec_mono h fun () _ h => ?_
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_call_m hOvDest lkIndObjVecDestroyGenSpec_mono h
                        fun () _ ⟨gn, R2, hm2, h2⟩ => ?_
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_call_m hDec sfDecGenSpec_mono' h2
                          fun _ _ ⟨lvls, R3, hm3, h3⟩ => ?_
                        sym => fsteps_nogrp; ftactic =>
                          refine wp_call_m hDec sfDecGenSpec_mono' h3 fun _ _ h4 => ?_
                          sym => fsteps_nogrp; ftactic =>
                            refine wp_call_m hLctxDest lkLctxDestroyGenSpec_mono h4
                              fun () _ h5 => ?_
                            sym => fsteps_nogrp; ftactic =>
                              refine wp_call_m hNgenDest hNgenMono h5 fun () _ h6 => ?_
                              exact wp_call_m hFree c0MheapFreeSpec_mono h6 fun () _ hq => hq
    · by_cases hrb0 : doRb = 0#32
      · rw [ite_eq_left hrb0] at hBody; subst hrb0
        have hJ1' : J1 () m := hJ1 () m hBody; clear hJ1; sym => fsteps
      · rw [ite_eq_right hrb0] at hBody; rcases hBody with ⟨pool, env, R1, hm1, hEv⟩
        clear hm0
        sym => fsteps_nogrp; ftactic =>
          exact wp_call_m hEraseVec lkEnvEraseVecSpec_mono_tc hEv fun () m1 h1 => hJ1 () m1 h1

/-- `lk_ind_objvec_push_owned` spec backed by `sfDecGenSpec` on OOM! -/
@[expose] def lkIndObjVecPushOwnedGenSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, v, o, ()) m Q _ =>
    ∃ (data sz cap : BitVec 64) (R : Mem 64 → Prop),
      (lkIndObjVecMem v data sz cap ⋆ R) m ∧
      if sz = cap then
        let ncap := if cap = 0#64 then 8#64 else cap <<< (1 : BitVec 64)
        if ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true then
          lkCps sfDecGenSpec (rt, o, ()) (fun _ m1 => Q (0#32, ()) m1) m
        else
          let afterAlloc : Post [i64] := fun (raw, ()) m1 =>
            if raw = 0#64 then
              lkCps sfDecGenSpec (rt, o, ()) (fun _ m2 => Q (0#32, ()) m2) m1
            else
              ∃ (old : BitVec 64) (R1 : Mem 64 → Prop),
                (lkIndObjVecMem v data sz cap ⋆ cell64 (raw + sz * 8#64) old ⋆ R1) m1 ∧
                ∀ m2, (lkIndObjVecMem v raw (sz + 1#64) ncap ⋆
                  cell64 (raw + sz * 8#64) o ⋆ R1) m2 → Q (1#32, ()) m2
          if data = 0#64 then
            lkCps c0MheapMallocSpec (rt, ncap <<< (3 : BitVec 64), ()) afterAlloc m
          else
            lkCps c0MheapReallocSpec (rt, data, ncap <<< (3 : BitVec 64), ()) afterAlloc m
      else
        ∃ (old : BitVec 64) (R1 : Mem 64 → Prop),
          (lkIndObjVecMem v data sz cap ⋆ cell64 (data + sz * 8#64) old ⋆ R1) m ∧
          ∀ m1, (lkIndObjVecMem v data (sz + 1#64) cap ⋆
            cell64 (data + sz * 8#64) o ⋆ R1) m1 → Q (1#32, ()) m1

theorem lkIndObjVecPushOwnedGenSpec_mono : SpecMono lkIndObjVecPushOwnedGenSpec := by
  rintro ⟨rt, v, o, ⟨⟩⟩ m Q1 Q2 _ _ ⟨data, sz, cap, R, hm, hbr⟩ imp
  refine ⟨data, sz, cap, R, hm, ?_⟩
  by_cases hsc : sz = cap
  · rw [ite_eq_left hsc] at hbr ⊢; dsimp only at hbr ⊢
    by_cases hov : (if cap = 0#64 then 8#64 else cap <<< (1 : BitVec 64)).ule cap = true ∨
        (0x01000000#64 : BitVec 64).ult
          (if cap = 0#64 then 8#64 else cap <<< (1 : BitVec 64)) = true
    · rw [ite_eq_left hov] at hbr ⊢
      exact lkCps_mono sfDecGenSpec_mono' hbr fun _ m1 hq => imp _ _ hq
    · rw [ite_eq_right hov] at hbr ⊢
      let ncap := if cap = 0#64 then 8#64 else cap <<< (1 : BitVec 64)
      have hA : ∀ (r : Tup Val [i64]) (m1 : Mem 64),
          (if r.1 = 0#64 then lkCps sfDecGenSpec (rt, o, ()) (fun _ m2 => Q1 (0#32, ()) m2) m1
           else ∃ old R1, (lkIndObjVecMem v data sz cap ⋆ cell64 (r.1 + sz * 8#64) old ⋆ R1) m1 ∧
             ∀ m2, (lkIndObjVecMem v r.1 (sz + 1#64) ncap ⋆ cell64 (r.1 + sz * 8#64) o ⋆ R1) m2 →
               Q1 (1#32, ()) m2) →
          (if r.1 = 0#64 then lkCps sfDecGenSpec (rt, o, ()) (fun _ m2 => Q2 (0#32, ()) m2) m1
           else ∃ old R1, (lkIndObjVecMem v data sz cap ⋆ cell64 (r.1 + sz * 8#64) old ⋆ R1) m1 ∧
             ∀ m2, (lkIndObjVecMem v r.1 (sz + 1#64) ncap ⋆ cell64 (r.1 + sz * 8#64) o ⋆ R1) m2 →
               Q2 (1#32, ()) m2) := by
        rintro ⟨raw, ⟨⟩⟩ m1 h1; dsimp only at h1 ⊢
        by_cases hr : raw = 0#64
        · rw [ite_eq_left hr] at h1 ⊢
          exact lkCps_mono sfDecGenSpec_mono' h1 fun _ m2 hq => imp _ _ hq
        · rw [ite_eq_right hr] at h1 ⊢
          rcases h1 with ⟨old, R1, hm1, hk1⟩
          exact ⟨old, R1, hm1, fun m2 hm2 => imp _ _ (hk1 m2 hm2)⟩
      by_cases hd : data = 0#64
      · rw [ite_eq_left hd] at hbr ⊢; exact lkCps_mono c0MheapMallocSpec_mono hbr hA
      · rw [ite_eq_right hd] at hbr ⊢; exact lkCps_mono c0MheapReallocSpec_mono hbr hA
  · rw [ite_eq_right hsc] at hbr ⊢
    rcases hbr with ⟨old, R1, hm1, hk1⟩; exact ⟨old, R1, hm1, fun m1 hm1 => imp _ _ (hk1 m1 hm1)⟩

/-- Real compiled C0 WP of `lk_ind_objvec_push_owned.body` backed by `sfDecGenSpec`! -/
theorem lk_ind_objvec_push_owned_gen_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" sfDecGenSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec) :
    ∀ xs m Q X, lkIndObjVecPushOwnedGenSpec xs m Q X →
      Func.wp Γ lk_ind_objvec_push_owned.body xs m Q X := by
  dsimp [lk_ind_objvec_push_owned]; rintro ⟨rt, v, o, ⟨⟩⟩ m Q X ⟨data, sz, cap, R, hm, hbr⟩
  unfold Func.wp lk_ind_objvec_push_owned_body
  refine wp_join_state0 (α := Unit)
    (fun _ m' => ∃ (d' c' old : BitVec 64) (R1 : Mem 64 → Prop),
      (lkIndObjVecMem v d' sz c' ⋆ cell64 (d' + sz * 8#64) old ⋆ R1) m' ∧
      ∀ m2, (lkIndObjVecMem v d' (sz + 1#64) c' ⋆ cell64 (d' + sz * 8#64) o ⋆ R1) m2 →
        Q (1#32, ()) m2)
    (fun _J _ m' ⟨d', c', old, R1, hm', hQ'⟩ => by
      unfold lkIndObjVecMem at hm' hQ'
      sym => fsteps; tactic => rename_i m2 hm2; framecalc using hm2)
    (fun J hJ => ?_)
  have hmU := hm; unfold lkIndObjVecMem at hmU
  by_cases hsc : sz = cap
  · rw [ite_eq_left hsc] at hbr; dsimp only at hbr
    sym => fsteps_nogrp; ftactic =>
      let ncap := if cap = 0#64 then 8#64 else cap <<< (1 : BitVec 64)
      refine wp_join_state1 (α := BitVec 64) (t := i64) (fun x => x)
        (fun x m' => x = ncap ∧ m' = m)
        (fun _J1 x m' ⟨hx, hm'⟩ => ?_) (fun J1 hJ1 => ?_)
      · subst hx; subst hm'
        refine wp_join_state0 (α := Unit)
          (fun _ m1 => lkCps sfDecGenSpec (rt, o, ()) (fun _ m2 => Q (0#32, ()) m2) m1)
          (fun _J2 _ m1 hDecPre => by
            exact wp_call_m hDec sfDecGenSpec_mono' hDecPre fun _ _ hq => by sym => fsteps)
          (fun J2 hJ2 => ?_)
        by_cases hule : ncap.ule cap = true
        · rw [ite_eq_left (Or.inl hule)] at hbr
          sym => fsteps; tactic => exact hJ2 () m' hbr
        · have huleF : ncap.ule cap = false := Bool.eq_false_iff.mpr hule
          by_cases hgt : (0x01000000#64 : BitVec 64).ult ncap = true
          · rw [ite_eq_left (Or.inr hgt)] at hbr
            sym => fsteps; tactic => exact hJ2 () m' hbr
          · have hgtF : (0x01000000#64 : BitVec 64).ult ncap = false := Bool.eq_false_iff.mpr hgt
            have hovF : ¬ (ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true) := by
              rintro (h | h) <;> contradiction
            rw [ite_eq_right hovF] at hbr; clear hJ2
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_state1 (α := BitVec 64) (t := i64) (fun x => x)
                (fun raw m1 =>
                  if raw = 0#64 then
                    lkCps sfDecGenSpec (rt, o, ()) (fun _ m2 => Q (0#32, ()) m2) m1
                  else
                    ∃ old R1,
                      (lkIndObjVecMem v data sz cap ⋆ cell64 (raw + sz * 8#64) old ⋆ R1) m1 ∧
                      ∀ m2, (lkIndObjVecMem v raw (sz + 1#64) ncap ⋆
                        cell64 (raw + sz * 8#64) o ⋆ R1) m2 → Q (1#32, ()) m2)
                (fun _J3 raw m1 h1 => ?_) (fun J3 hJ3 => ?_)
              · by_cases hr0 : raw = 0#64
                · rw [ite_eq_left hr0] at h1; subst hr0
                  sym => fsteps; ftactic =>
                    exact wp_call_m hDec sfDecGenSpec_mono' h1 fun _ _ hq => by sym => fsteps
                · rw [ite_eq_right hr0] at h1; rcases h1 with ⟨old, R1, hm1, hk1⟩
                  unfold lkIndObjVecMem at hm1
                  sym => fsteps; tactic =>
                    rename_i m2 hm2
                    exact hJ () m2 ⟨raw, ncap, old, R1,
                      by unfold lkIndObjVecMem; framecalc using hm2, hk1⟩
              · by_cases hd0 : data = 0#64
                · rw [ite_eq_left hd0] at hbr; subst hd0
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_m hMalloc c0MheapMallocSpec_mono hbr ?_
                    rintro ⟨raw, ⟨⟩⟩ m1 h1; dsimp only at h1; exact hJ3 raw m1 h1
                · rw [ite_eq_right hd0] at hbr
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_m hRealloc c0MheapReallocSpec_mono hbr ?_
                    rintro ⟨raw, ⟨⟩⟩ m1 h1; dsimp only at h1; exact hJ3 raw m1 h1
      · by_cases hc0 : cap = 0#64
        · have hnc : ncap = 8#64 := by simp [ncap, hc0]
          subst hc0; sym => fsteps; tactic => exact ⟨hnc.symm, rfl⟩
        · have hnc : ncap = cap <<< (1 : BitVec 64) := by simp [ncap, hc0]
          sym => fsteps; tactic => exact ⟨hnc.symm, rfl⟩
  · rw [ite_eq_right hsc] at hbr; rcases hbr with ⟨old, R1, hm1, hk1⟩
    have hJ' : J () m := hJ () m ⟨data, cap, old, R1, hm1, hk1⟩
    clear hJ; sym => fsteps

/-- `lk_ind_objvec_push_borrowed` spec backed by `sfDecGenSpec`! -/
@[expose] def lkIndObjVecPushBorrowedGenSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, v, o, ()) m Q _ =>
    lkCps lkIncSpec (o, ()) (fun () => lkCps lkIndObjVecPushOwnedGenSpec (rt, v, o, ()) Q) m

theorem lkIndObjVecPushBorrowedGenSpec_mono : SpecMono lkIndObjVecPushBorrowedGenSpec := by
  rintro ⟨rt, v, o, ⟨⟩⟩ m Q1 Q2 _ _ h imp
  exact lkCps_mono lkIncSpec_mono h fun () m1 h1 =>
    lkCps_mono lkIndObjVecPushOwnedGenSpec_mono h1 imp

/-- Real compiled C0 WP of `lk_ind_objvec_push_borrowed.body` backed by `sfDecGenSpec`! -/
theorem lk_ind_objvec_push_borrowed_gen_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hPush : Γ.Has "lk_ind_objvec_push_owned" lkIndObjVecPushOwnedGenSpec) :
    ∀ xs m Q X, lkIndObjVecPushBorrowedGenSpec xs m Q X →
      Func.wp Γ lk_ind_objvec_push_borrowed.body xs m Q X := by
  dsimp [lk_ind_objvec_push_borrowed]; rintro ⟨rt, v, o, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ind_objvec_push_borrowed_body
  dsimp only [lkIndObjVecPushBorrowedGenSpec] at hspec
  refine wp_call_m hInc lkIncSpec_mono hspec fun () _ h1 => ?_
  apply wp_call_of_spec; apply hPush; exact h1

/-! ## 3. `lkRtMetaMem` Exact Determinism & `SfOwnedLevelParamList` Drain -/

/-- Exact `lkRtMetaMem` domain equality across any two metadata snapshots at `rt`. -/
theorem lkRtMetaMem_dom_eq {rt : BitVec 64} {ra rb : LkRtMeta} {ma mb : Mem 64}
    (ha : lkRtMetaMem rt ra ma) (hb : lkRtMetaMem rt rb mb) :
    ∀ k, k ∈ ma ↔ k ∈ mb := by
  have hStep8 : ∀ {a v : BitVec 64} {n : Nat} {mx : Mem 64}, n + 8 ≤ 2 ^ 64 →
      (region a n ⋆ cell64 (a + BitVec.ofNat 64 n) v) mx → region a (n + 8) mx :=
    fun hfit hm => reg_merge_i7 rfl hfit (sep_mono_r (fun _ hc => cell64_to_region8 hc) hm)
  have hToR : ∀ (r : LkRtMeta) (mx : Mem 64), lkRtMetaMem rt r mx →
      region (rt + 1552#64) 48 mx := fun r mx hmx => by
    dsimp only [lkRtMetaMem] at hmx
    have h0 : (((((cell64 (rt + 1552#64) r.delStack ⋆
        cell64 (rt + 1552#64 + 8#64) (BitVec.ofNat 64 r.delLen)) ⋆
        cell64 (rt + 1552#64 + 16#64) (BitVec.ofNat 64 r.delCap)) ⋆
        cell64 (rt + 1552#64 + 24#64) (BitVec.ofNat 64 r.liveObjs)) ⋆
        cell64 (rt + 1552#64 + 32#64) (BitVec.ofNat 64 r.liveMpzLimbs)) ⋆
        cell64 (rt + 1552#64 + 40#64) (BitVec.ofNat 64 r.oomDrops)) mx := by
      have e1 : rt + 1552#64 + 8#64 = rt + 1560#64 := by bv_omega
      have e2 : rt + 1552#64 + 16#64 = rt + 1568#64 := by bv_omega
      have e3 : rt + 1552#64 + 24#64 = rt + 1576#64 := by bv_omega
      have e4 : rt + 1552#64 + 32#64 = rt + 1584#64 := by bv_omega
      have e5 : rt + 1552#64 + 40#64 = rt + 1592#64 := by bv_omega
      rw [e1, e2, e3, e4, e5]; fperm hmx
    exact hStep8 (n := 40) (by decide) (sep_mono (fun _ h40 =>
      hStep8 (n := 32) (by decide) (sep_mono (fun _ h32 =>
      hStep8 (n := 24) (by decide) (sep_mono (fun _ h24 =>
      hStep8 (n := 16) (by decide) (sep_mono (fun _ h16 =>
      hStep8 (n := 8) (by decide) (sep_mono (fun _ h8 => cell64_to_region8 h8) h16))
        h24)) h32)) h40)) h0)
  intro k; rw [region_mem_iff (hToR ra ma ha), region_mem_iff (hToR rb mb hb)]

/-- Exact `lkRtMetaMem` value determinism when all 6 counters fit in `64` bits. -/
theorem lkRtMetaMem_eq_of_mem {rt : BitVec 64} {ra rb : LkRtMeta} {Ra Rb : Mem 64 → Prop}
    {m : Mem 64}
    (ha : (lkRtMetaMem rt ra ⋆ Ra) m) (hb : (lkRtMetaMem rt rb ⋆ Rb) m)
    (haLt : ra.delLen < 2 ^ 64 ∧ ra.delCap < 2 ^ 64 ∧ ra.liveObjs < 2 ^ 64 ∧
            ra.liveMpzLimbs < 2 ^ 64 ∧ ra.oomDrops < 2 ^ 64)
    (hbLt : rb.delLen < 2 ^ 64 ∧ rb.delCap < 2 ^ 64 ∧ rb.liveObjs < 2 ^ 64 ∧
            rb.liveMpzLimbs < 2 ^ 64 ∧ rb.oomDrops < 2 ^ 64) :
    ra = rb := by
  dsimp only [lkRtMetaMem] at ha hb
  have e0 : ra.delStack = rb.delStack :=
    cell64_eq_of_mem_tc (by fperm ha) (by fperm hb)
  have e1 : BitVec.ofNat 64 ra.delLen = BitVec.ofNat 64 rb.delLen :=
    cell64_eq_of_mem_tc (by fperm ha) (by fperm hb)
  have e2 : BitVec.ofNat 64 ra.delCap = BitVec.ofNat 64 rb.delCap :=
    cell64_eq_of_mem_tc (by fperm ha) (by fperm hb)
  have e3 : BitVec.ofNat 64 ra.liveObjs = BitVec.ofNat 64 rb.liveObjs :=
    cell64_eq_of_mem_tc (by fperm ha) (by fperm hb)
  have e4 : BitVec.ofNat 64 ra.liveMpzLimbs = BitVec.ofNat 64 rb.liveMpzLimbs :=
    cell64_eq_of_mem_tc (by fperm ha) (by fperm hb)
  have e5 : BitVec.ofNat 64 ra.oomDrops = BitVec.ofNat 64 rb.oomDrops :=
    cell64_eq_of_mem_tc (by fperm ha) (by fperm hb)
  have n1 : ra.delLen = rb.delLen := by
    have := congrArg BitVec.toNat e1
    simp [Nat.mod_eq_of_lt haLt.1, Nat.mod_eq_of_lt hbLt.1] at this; exact this
  have n2 : ra.delCap = rb.delCap := by
    have := congrArg BitVec.toNat e2
    simp [Nat.mod_eq_of_lt haLt.2.1, Nat.mod_eq_of_lt hbLt.2.1] at this; exact this
  have n3 : ra.liveObjs = rb.liveObjs := by
    have := congrArg BitVec.toNat e3
    simp [Nat.mod_eq_of_lt haLt.2.2.1, Nat.mod_eq_of_lt hbLt.2.2.1] at this; exact this
  have n4 : ra.liveMpzLimbs = rb.liveMpzLimbs := by
    have := congrArg BitVec.toNat e4
    simp [Nat.mod_eq_of_lt haLt.2.2.2.1, Nat.mod_eq_of_lt hbLt.2.2.2.1] at this; exact this
  have n5 : ra.oomDrops = rb.oomDrops := by
    have := congrArg BitVec.toNat e5
    simp [Nat.mod_eq_of_lt haLt.2.2.2.2, Nat.mod_eq_of_lt hbLt.2.2.2.2] at this; exact this
  cases ra; cases rb; simp_all

/-- Non-freeing child-drop relation for a borrowed `Name` inside a `Level.param` node:
`SfParamNmDecStep rt nm Pre Post` holds when `sfDecChildGenSpec (rt, nm, ())` transforms
`Pre ⋆ R` into `Post ⋆ R` for any frame `R` (covering BOTH scalar `1#64` no-ops AND real heap
`Name`s with `1 < hdr.rc < 2^31`, decrementing `hdr.rc` by `1` in place!). -/
@[expose] def SfParamNmDecStep (rt nm : BitVec 64) (PreP PostP : Mem 64 → Prop) : Prop :=
  ∀ (R : Mem 64 → Prop) (m : Mem 64) (K : Post [i64]),
    (PreP ⋆ R) m →
    (∀ m', (PostP ⋆ R) m' → K (1#64, ()) m') →
    sfDecChildGenSpec (rt, nm, ()) m K (fun _ _ _ _ => False)

/-- Any null or tagged-scalar `nm` satisfies `SfParamNmDecStep rt nm emp emp`. -/
theorem sfParamNmDecStep_scalar {rt nm : BitVec 64}
    (hSc : nm = 0#64 ∨ isTaggedScalar nm = true) :
    SfParamNmDecStep rt nm emp emp := fun _ _ _ hm hK => by
  dsimp only [sfDecChildGenSpec]; rw [ite_eq_left hSc]; exact hK _ hm

/-- Any real heap `nm` with `1 < hdr.rc < 2^31` satisfies `SfParamNmDecStep` decrementing its
header RC by `1` in place! -/
theorem sfParamNmDecStep_shared {rt nm : BitVec 64} {hdr : LeanObjHdr}
    (hNe : nm ≠ 0#64) (hNs : isTaggedScalar nm = false)
    (hGt1 : 1 < hdr.rc.toNat) (hLt : hdr.rc.toNat < 2 ^ 31) :
    SfParamNmDecStep rt nm
      (LeanObjHdr.bytesRep.atPtr nm hdr) (LeanObjHdr.bytesRep.atPtr nm (lkDecRc1 hdr)) :=
  fun R m K hm hK => by
    dsimp only [sfDecChildGenSpec]
    rw [ite_eq_right (by rintro (rfl | hs) <;> simp_all)]
    have hNe1 : hdr.rc ≠ 1#32 := fun h => by rw [h] at hGt1; simp at hGt1
    refine ⟨hdr, R, hm, ?_⟩
    rw [ite_eq_right hNe1]
    exact ⟨hGt1, hLt, hK⟩

/-- Inductive ownership predicate for a freshly built `Level.param` list produced by
`lk_level_lparams_to_levels`: each `List.cons` (`tag = 1, 2` objs) and `Level.param` (`tag = 4,
1` obj, `8`-B data) is freshly allocated with `rc = 1`, framed over `liveBase`! -/
@[expose] def SfOwnedLevelParamList (liveBase : AllocMap) :
    List (BitVec 64 × BitVec 64 × BitVec 64 × Nat × Nat × BitVec 64) →
    BitVec 64 → AllocMap → (Mem 64 → Prop) → Prop
  | [], acc, live, P => acc = 1#64 ∧ live = liveBase ∧ P = emp
  | (node, p, nm, capN, capP, lvlData) :: rest, acc, live, P =>
    ∃ (tl : BitVec 64) (live' : AllocMap) (P' : Mem 64 → Prop),
      acc = node ∧ node ≠ 0#64 ∧ isTaggedScalar node = false ∧
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      24 ≤ capN ∧ capN ≤ 2 ^ 64 ∧ 24 ≤ capP ∧ capP ≤ 2 ^ 64 ∧
      live' p = none ∧ (live'.insert p capP) node = none ∧
      live = (live'.insert p capP).insert node capN ∧
      SfOwnedLevelParamList liveBase rest tl live' P' ∧
      P = (LeanObjHdr.bytesRep.atPtr node (lkMkCtorHdr 1 2 0) ⋆
           cell64 (node + 8#64) p ⋆ cell64 (node + 16#64) tl ⋆
           region (node + 24#64) (capN - 24) ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 1 8) ⋆
           cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) lvlData ⋆
           region (p + 24#64) (capP - 24) ⋆ P')

/-- Exact `sfDecGenSpec` drain of a single fresh `Level.param` node + `List.cons` (`1`-element
`SfOwnedLevelParamList`, e.g. `Eq.{u}`) on `del_cap = 16, del_len = 0` under arbitrary live
non-heap blocks (`st`, `kept`) with ANY `SfParamNmDecStep` (scalar OR real heap `Name`!)! -/
theorem sfDecGen_levelParam_singleton_fast16 {rt node p nm lvlData : BitVec 64}
    {capN capP : Nat} {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {ds : List (BitVec 64)} {PreNm PostNm F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hnNe : node ≠ 0#64) (hnNs : isTaggedScalar node = false)
    (hpNe : p ≠ 0#64) (hpNs : isTaggedScalar p = false)
    (hlP : live p = none) (hlN : (live.insert p capP) node = none)
    (hcapN : 24 ≤ capN) (hfitN : capN ≤ 2 ^ 64)
    (hcapP : 24 ≤ capP) (hfitP : capP ≤ 2 ^ 64)
    (hdl0 : rm.delLen = 0) (hdc16 : rm.delCap = 16) (hdsLen : ds.length = 16)
    (hlo : 2 ≤ rm.liveObjs) (hloLt : rm.liveObjs < 2 ^ 64)
    (hNm : SfParamNmDecStep rt nm PreNm PostNm)
    (hm : (MultiHeapInv rt regs ((live.insert p capP).insert node capN) ⋆ lkRtMetaMem rt rm ⋆
           array64 rm.delStack ds ⋆
           LeanObjHdr.bytesRep.atPtr node (lkMkCtorHdr 1 2 0) ⋆
           cell64 (node + 8#64) p ⋆ cell64 (node + 16#64) 1#64 ⋆
           region (node + 24#64) (capN - 24) ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 1 8) ⋆
           cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) lvlData ⋆
           region (p + 24#64) (capP - 24) ⋆ PreNm ⋆ F) m)
    (hQ : ∀ regs' m', SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' live ⋆
       lkRtMetaMem rt { rm with liveObjs := rm.liveObjs - 2 } ⋆
       array64 rm.delStack (ds.set 0 p) ⋆ PostNm ⋆ F) m' → Q (1#32, ()) m') :
    sfDecGenSpec (rt, node, ()) m Q X := by
  right
  refine ⟨hnNe, hnNs, lkMkCtorHdr 1 2 0, _, 2, rfl, by fperm hm, ?_⟩
  dsimp only [sfDecDrainLoopSpec, sfCps, sfDropChildrenGenSpec]
  refine ⟨lkMkCtorHdr 1 2 0, _, by fperm hm, ?_⟩
  rw [ite_eq_right (by decide : (lkMkCtorHdr 1 2 0).tag ≠ 249#8)]
  refine ⟨by decide, [p, 1#64], rfl, ?_⟩
  dsimp only [sfDropChildrenLoopSpec, sfCps, sfDecChildGenSpec]
  have ha0 : node + 8#64 + BitVec.ofNat 64 (0 * 8) = node + 8#64 := by bv_omega
  have ha1 : node + 8#64 + BitVec.ofNat 64 ((0 + 1) * 8) = node + 16#64 := by bv_omega
  -- Child 0: p (rc = 1 → fast push into del_stack[0])
  refine ⟨⟨_, by rw [ha0]; fperm hm⟩, ?_⟩
  rw [ite_eq_right (by rintro (rfl | hs) <;> simp_all)]
  refine ⟨lkMkCtorHdr 4 1 8, _, by fperm hm, ?_⟩
  rw [ite_eq_left (by decide : (lkMkCtorHdr 4 1 8).rc = 1#32)]
  refine Or.inr ⟨rm, ds, _, by omega, hdc16, hdsLen, by fperm hm, fun m1 hm1 => ?_⟩
  refine ⟨rfl, rfl, _, by rw [ha0]; fperm hm1, fun m2 hm2 => ?_⟩
  rw [ha0] at hm2
  -- Child 1: 1#64 (scalar nil → no-op)
  refine ⟨⟨_, by rw [ha1]; fperm hm2⟩, ?_⟩
  rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]
  refine ⟨rfl, _, by rw [ha1]; fperm hm2, fun m3 hm3 => ?_⟩
  rw [ha1] at hm3
  -- Free `node`, pop `p`, drop child `nm` via `hNm`, free `p`!
  let rm1 : LkRtMeta := { rm with delLen := rm.delLen + 1 }
  have hPayN := ctor2_payload_to_region_tc (a := 1#64) (b := 1#64) hcapN hfitN (by fperm hm3)
  have hm3' : (cell64 node (lkMkCtorHdr 1 2 0).toWord ⋆ region (node + 8#64) (capN - 8) ⋆
      MultiHeapInv rt regs ((live.insert p capP).insert node capN) ⋆ lkRtMetaMem rt rm1 ⋆
      (array64 rm.delStack (ds.set rm.delLen p) ⋆
       LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 1 8) ⋆
       cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) lvlData ⋆
       region (p + 24#64) (capP - 24) ⋆ PreNm ⋆ F)) m3 := by
    have hH := sep_hdr_to_cell64 (p := node) (hdr := lkMkCtorHdr 1 2 0) (by fperm hPayN); fperm hH
  refine ⟨rfl, (lkMkCtorHdr 1 2 0).toWord, capN, regs, (live.insert p capP).insert node capN,
    rm1, _, hnNe, by omega, hfitN, by simp [AllocMap.insert], by dsimp [rm1]; omega,
    by dsimp [rm1]; omega, hm3', fun regs1 m4 hg1 => ?_⟩
  have hdl1Ne : rm1.delLen ≠ 0 := by dsimp [rm1]; omega
  rw [dite_eq_right hdl1Ne, allocMap_erase_insert_tc hlN]
  refine ⟨by dsimp [rm1]; omega, fun hm4 => ?_⟩
  have hle1 : rm1.delLen ≤ (ds.set rm.delLen p).length := by dsimp [rm1]; simp [hdsLen, hdl0]
  have hget0 : (ds.set rm.delLen p)[rm1.delLen - 1]'(by omega) = p := by
    have hi : rm1.delLen - 1 = rm.delLen := by change rm.delLen + 1 - 1 = rm.delLen; omega
    simp [hi, hdl0]
  refine ⟨ds.set rm.delLen p, _, hle1, by simp [hdsLen], by fperm hm4, ?_⟩
  rw [hget0]
  let rm2 : LkRtMeta := { rm1 with liveObjs := rm1.liveObjs - 1, delLen := rm1.delLen - 1 }
  refine ⟨lkMkCtorHdr 4 1 8, _, by fperm hm4, ?_⟩
  rw [ite_eq_right (by decide : (lkMkCtorHdr 4 1 8).tag ≠ 249#8)]
  refine ⟨by decide, [nm], rfl, ?_⟩
  dsimp only [sfDropChildrenLoopSpec, sfCps]
  have hp0 : p + 8#64 + BitVec.ofNat 64 (0 * 8) = p + 8#64 := by bv_omega
  refine ⟨⟨_, by rw [hp0]; fperm hm4⟩, ?_⟩
  refine hNm _ m4 _ (by fperm hm4) fun m5 hm5 => ?_
  refine ⟨rfl, _, by rw [hp0]; fperm hm5, fun m6 hm6 => ?_⟩
  rw [hp0] at hm6
  have hPayP := ctor2_payload_to_region_tc (a := 1#64) (b := lvlData) hcapP hfitP (by fperm hm6)
  have hm6' : (cell64 p (lkMkCtorHdr 4 1 8).toWord ⋆ region (p + 8#64) (capP - 8) ⋆
      MultiHeapInv rt regs1 (live.insert p capP) ⋆ lkRtMetaMem rt rm2 ⋆
      (array64 rm.delStack (ds.set rm.delLen p) ⋆ PostNm ⋆ F)) m6 := by
    have hH := sep_hdr_to_cell64 (p := p) (hdr := lkMkCtorHdr 4 1 8) (by fperm hPayP); fperm hH
  refine ⟨rfl, (lkMkCtorHdr 4 1 8).toWord, capP, regs1, live.insert p capP, rm2, _,
    hpNe, by omega, hfitP, by simp [AllocMap.insert], by dsimp [rm2, rm1]; omega,
    by dsimp [rm2, rm1]; omega, hm6', fun regs2 m7 hg2 => ?_⟩
  have hdl20 : rm2.delLen = 0 := by dsimp [rm2, rm1]; omega
  rw [dite_eq_left hdl20, allocMap_erase_insert_tc hlP]
  intro hm7
  have hrmEq : { rm2 with liveObjs := rm2.liveObjs - 1 } =
      { rm with liveObjs := rm.liveObjs - 2 } := by
    cases rm; dsimp [rm2, rm1]; congr 1 <;> omega
  have hds0 : ds.set rm.delLen p = ds.set 0 p := by rw [hdl0]
  rw [hrmEq, hds0] at hm7
  exact hQ regs2 m7 (sameRegionsGeom_trans_i7 hg1 hg2) (by fperm hm7)

end

#assert_std3 sfDecGenSpec_mono'
#assert_std3 sfDecGen_scalar
#assert_std3 sfDecGen_shared
#assert_std3 sfDecGen_fresh_string
#assert_std3 sfDecGen_fresh_nameStr_fast16
#assert_std3 sfDecGen_fresh_nameStr_grow0
#assert_std3 lkListConsGenSpec
#assert_std3 lkListConsGenSpec_mono
#assert_std3 lk_list_cons_gen_wp
#assert_std3 lkLevelMkParamGenSpec
#assert_std3 lkLevelMkParamGenSpec_mono
#assert_std3 lk_level_mk_param_gen_wp
#assert_std3 lkIndDecListKeepGen
#assert_std3 lkIndDecListKeepGen_mono
#assert_std3 lkIndObjVecDestroyGenSpec
#assert_std3 lkIndObjVecDestroyGenSpec_mono
#assert_std3 lk_ind_objvec_destroy_gen_wp
#assert_std3 lkLctxDestroyGenSpec
#assert_std3 lkLctxDestroyGenSpec_mono
#assert_std3 lk_lctx_destroy_gen_wp
#assert_std3 lkNestedStateAfterRollbackGen
#assert_std3 lkNestedStateAfterRollbackGen_mono
#assert_std3 lkNestedStateDestroyGenSpec
#assert_std3 lkNestedStateDestroyGenSpec_mono
#assert_std3 lk_nested_state_destroy_gen_wp
#assert_std3 lkIndObjVecPushOwnedGenSpec
#assert_std3 lkIndObjVecPushOwnedGenSpec_mono
#assert_std3 lk_ind_objvec_push_owned_gen_wp
#assert_std3 lkIndObjVecPushBorrowedGenSpec
#assert_std3 lkIndObjVecPushBorrowedGenSpec_mono
#assert_std3 lk_ind_objvec_push_borrowed_gen_wp
#assert_std3 lkRtMetaMem_dom_eq
#assert_std3 lkRtMetaMem_eq_of_mem
#assert_std3 SfParamNmDecStep
#assert_std3 sfParamNmDecStep_scalar
#assert_std3 sfParamNmDecStep_shared
#assert_std3 SfOwnedLevelParamList
#assert_std3 sfDecGen_levelParam_singleton_fast16

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseBase
