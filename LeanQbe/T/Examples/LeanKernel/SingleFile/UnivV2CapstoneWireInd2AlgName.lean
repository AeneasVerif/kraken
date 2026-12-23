/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeSpecs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Builders
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2AlgNameBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanAx
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName2
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgNameHyg
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Wiring — Exact-RC `lk_name_replace_prefix`
(`SingleFile/UnivV2CapstoneWireInd2AlgName`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom rules, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Upgrades `lk_name_replace_prefix` from legacy `LkBaseWorld` to exact-RC `v2HeapInv` +
`LkTwoZoneExtInv` directly in `sfCanonΓL1 lkSfRtLiveMod ro`, building on the shared helpers in
`UnivV2CapstoneWireInd2AlgNameBase`:
- `sfCanonΓL1_has_v2_name_replace_prefix` (`lk_name_replace_prefix` → `v2NameReplacePfxSpec`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2AlgName

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObj2
open Runtime.ProofsLeanObjDec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Abstract Core.ProofsTwoZone
open Core.ProofsCoreAlgName2 Core.ProofsCoreAlgNameHyg
open Kernel FullWpBadHdr FullWpCanon FullWpL1Env FullWpL1Env2
open UnivHeapDen hiding LkHeapDen
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivDeclStepTotalSafeDec (lkHeapLeOn_reach_trans)
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpCtors (lkNameMkStrExtSpec)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf)
open UnivArenaSnapWpCleanAx (sfNameEqLiveRoSpec sfCanonΓL1_has_name_eq_liveRo)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2CapstoneWireInd2Builders UnivV2CapstoneWireInd2AlgNameBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneWireInd2AlgName leaked arch imports: {arch.toList}"

private def an_pfx_nameDepth : LkName → Nat
  | .anonymous => 0
  | .str p _ | .num p _ => an_pfx_nameDepth p + 1

private theorem an_pfx_liveName_ne0 {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ | num _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

private theorem an_pfx_name_ne1 {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) (hneA : nm ≠ .anonymous) : p ≠ 1#64 := by
  cases nm with
  | anonymous => exact absurd rfl hneA
  | str _ _ | num _ _ =>
    rcases h with ⟨_, _, hc, _⟩; intro he; subst he; exact absurd hc.2.1 (by decide)

private theorem an_pfx_pre_step {rt cur : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {curN : LkName} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (hcurNm : LiveNameIn H cur curN) (hcurR : HeapReach H (rcSupp R) cur)
    (hcurA : curN ≠ .anonymous) :
    ∃ (preP : BitVec 64) (preN : LkName) (R0 : Mem 64 → Prop),
      an_pfx_nameDepth preN < an_pfx_nameDepth curN ∧ LiveNameIn H preP preN ∧
      HeapReach H (rcSupp R) preP ∧ (cell64 (cur + 8#64) preP ⋆ R0) m := by
  cases curN with
  | anonymous => exact absurd rfl hcurA
  | str preN sBs =>
    rcases hcurNm with ⟨preP, partP, hcCur, hpreNm, _⟩
    obtain ⟨_, _, _, _, _, hmC⟩ := liveCtor_sep hinv hcCur
    rw [array64_cons, array64_cons, array64_nil] at hmC
    exact ⟨preP, preN, _, by simp [an_pfx_nameDepth], hpreNm,
      TwoZoneReach.step hcurR (Or.inl ⟨1, [preP, partP], _, hcCur, List.mem_cons_self⟩),
      by fperm hmC⟩
  | num preN kN =>
    rcases hcurNm with ⟨preP, partP, hcCur, hpreNm, _⟩
    obtain ⟨_, _, _, _, _, hmC⟩ := liveCtor_sep hinv hcCur
    rw [array64_cons, array64_cons, array64_nil] at hmC
    exact ⟨preP, preN, _, by simp [an_pfx_nameDepth], hpreNm,
      TwoZoneReach.step hcurR (Or.inl ⟨2, [preP, partP], _, hcCur, List.mem_cons_self⟩),
      by fperm hmC⟩

public section

/-! ## 1. Public `sfCanonΓL1` Discharge of `lk_name_replace_prefix` -/

/-- Direct `sfCanonΓL1` exact-RC discharge of `lk_name_replace_prefix`
(`v2NameReplacePfxSpec`). -/
theorem sfCanonΓL1_has_v2_name_replace_prefix (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_replace_prefix" v2NameReplacePfxSpec := by
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    an_sub_filt (fun f => f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" ||
      f.name == "c0_mheap_realloc") (by t_kernel_rfl)
  have hO : List.Sublist [lk_obj_tag, lk_inc, lk_ctor_get] lkObj_fns :=
    an_sub_filt (fun f => f.name == "lk_obj_tag" || f.name == "lk_inc" ||
      f.name == "lk_ctor_get") rfl
  have hN : List.Sublist [lk_name_mk_str, lk_name_mk_num, lk_name_eq, lk_name_replace_prefix]
      lkName_fns :=
    an_sub_filt (fun f => f.name == "lk_name_mk_str" || f.name == "lk_name_mk_num" ||
      f.name == "lk_name_eq" || f.name == "lk_name_replace_prefix") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_inc, lk_ctor_get,
      lk_name_mk_str, lk_name_mk_num, lk_name_eq])
    (f := lk_name_replace_prefix)
    (an_core_sub_rtCoreEnv (by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        an_name_sub_core hM hO hN))
    (by t_kernel_rfl) lk_name_replace_prefix_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun ⟨rt, pool, n, pfx, npfx, ⟨⟩⟩ m0 Q hs => ?_
  rcases hs with ⟨H, ext, R, nm, pfxN, npfxN, F, hInv, hFr, hnm, hnmR, hpfx, hpfxR, hnpfx, hnpfxR,
    hm0, hQ⟩
  dsimp [lk_name_replace_prefix]; unfold Func.wp lk_name_replace_prefix_body
  have hinv0 : LkLiveHeapInv rt H m0 := lkTwoZoneExt_to_liveHeapInv hm0 hInv.1.2.2.2.2.2.1
  apply wp_call_of_spec; apply sfCanonΓL1_has_name_eq_liveRo ro hnd
  dsimp only [vals, Arg.val, sfNameEqLiveRoSpec]
  refine ⟨rt, H, nm, pfxN, hinv0, hnm, hpfx, fun eq0 => ?_⟩
  by_cases heq0 : eq0 ≠ 0#32
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_inc ro hnd; dsimp only [vals, Arg.val]
      refine v2HeapInv_inc hInv (an_liveName_liveObj hnpfx) (Or.inr (Or.inr hnpfxR)) hm0
        fun m1 hle1 hInv1 hm1 => ?_
      have hnpfx0 : npfx ≠ 0#64 := an_pfx_liveName_ne0 hnpfx
      have hq := hQ npfx (LkHeapMap.incAtN H npfx 1) m1 hle1.to_on
        (by rw [ite_eq_right hnpfx0]; exact hInv1)
        (fun _ => ⟨npfxN, liveNameIn_mono hle1 hnpfx⟩) hm1
      clear hQ; sym => fsteps
  · have heq0Z : eq0 = 0#32 := Classical.not_not.mp heq0; subst heq0Z
    by_cases hnmA : nm = .anonymous
    · subst hnmA
      rw [LiveNameIn, LkName.Realizes] at hnm; subst hnm
      have hq := hQ 1#64 H m0 (LkHeapLeOn.refl _ H)
        (by rw [ite_eq_right (by decide)]; exact v2HeapInv_add_scalar hInv (Or.inr (by decide)))
        (fun _ => ⟨.anonymous, rfl⟩) hm0
      clear hQ; sym => fsteps
    · have hnNe1 : n ≠ 1#64 := an_pfx_name_ne1 hnm hnmA
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hnd
        dsimp only [vals, Arg.val]; refine lkTwoZoneExt_malloc_buf hm0 fun raw0 m1 hres1 => ?_
        rcases hres1 with ⟨rfl, hm1⟩ |
          ⟨rawCap0, hraw0, _, h128, _, h16, h16d, hfit0, hnone0, _, hm1⟩
        · have hq := hQ 0#64 H m1 (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hInv)
            (fun h => absurd rfl h) hm1
          clear hQ; sym => fsteps
        · obtain ⟨bs0, hbs0Len, hm1b⟩ :=
            an_region_to_bytes (by fperm hm1 : (region raw0 rawCap0 ⋆ _) m1)
          have hm1b : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw0 rawCap0) ⋆
              bytes raw0 bs0 ⋆ F) m1 := by fperm hm1b
          have h128' : 128 ≤ rawCap0 := by simpa using h128
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩; dsimp only [Blocks.get] at hJbrk
            have hAfter1 : ∀ (capF stkF topF curF : BitVec 64) (foundF oomF : BitVec 32)
                (rawCapF : Nat) (stF : List (BitVec 64 × LkName)) (tailF : List UInt8)
                (mF : Mem 64),
                stkF ≠ 0#64 → ext stkF = none → 16 ≤ capF.toNat → capF.toNat ≤ 0x01000000 →
                8 * capF.toNat ≤ rawCapF → 16 ≤ rawCapF → rawCapF % 16 = 0 →
                stkF.toNat + rawCapF < 2 ^ 64 →
                stF.length = topF.toNat → topF.toNat ≤ capF.toNat →
                8 * stF.length + tailF.length = rawCapF →
                (∀ x ∈ stF, LiveNameIn H x.1 x.2 ∧ HeapReach H (rcSupp R) x.1 ∧
                  x.2 ≠ .anonymous) →
                (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext stkF rawCapF) ⋆
                  bytes stkF (bytes64 (stF.map Prod.fst) ++ tailF) ⋆ F) mF →
                _Jbrk (capF, stkF, topF, curF, foundF, oomF, ()) mF := by
              intro capF stkF topF curF foundF oomF rawCapF stF tailF mF hstk0 hnoneF hcapGe hcapLe
                hrcGe h16F h16dF hfitF hstLen htopLe htotF hstOk hmF
              refine hJbrk _ _ ?_
              by_cases hoom : oomF ≠ 0#32
              · sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
                  dsimp only [vals, Arg.val]; refine an_free_buf_step hstk0 h16F hnoneF hFr
                    (by rw [List.length_append, an_bytes64_len, List.length_map]; exact htotF)
                    hmF fun mOut hmOut => ?_
                  have hq := hQ 0#64 H mOut (LkHeapLeOn.refl _ H)
                    (by rw [ite_eq_left rfl]; exact hInv) (fun h => absurd rfl h) hmOut
                  clear hQ; sym => fsteps
              · have hoom0 : oomF = 0#32 := Classical.not_not.mp hoom; subst hoom0
                by_cases hfd : foundF = 0#32
                · subst hfd; sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
                    dsimp only [vals, Arg.val]; refine an_free_buf_step hstk0 h16F hnoneF hFr
                      (by rw [List.length_append, an_bytes64_len, List.length_map]; exact htotF)
                      hmF fun m2 hm2 => ?_
                    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_inc ro hnd
                    dsimp only [vals, Arg.val]
                    refine v2HeapInv_inc hInv (an_liveName_liveObj hnm) (Or.inr (Or.inr hnmR)) hm2
                      fun m3 hle1 hInv1 hm3 => ?_
                    have hn0 : n ≠ 0#64 := an_pfx_liveName_ne0 hnm
                    have hq := hQ n (LkHeapMap.incAtN H n 1) m3 hle1.to_on
                      (by rw [ite_eq_right hn0]; exact hInv1)
                      (fun _ => ⟨_, liveNameIn_mono hle1 hnm⟩) hm3
                    clear hQ; sym => fsteps
                · sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_inc ro hnd
                    dsimp only [vals, Arg.val]
                    refine v2HeapInv_inc hInv (an_liveName_liveObj hnpfx) (Or.inr (Or.inr hnpfxR))
                      (by fperm hmF : (LkTwoZoneExtInv rt H LkPersistMap.empty
                        (AllocMap.insert ext stkF rawCapF) ⋆
                        (bytes stkF (bytes64 (stF.map Prod.fst) ++ tailF) ⋆ F)) mF)
                      fun m2 hleInc hInv2 hm2 => ?_
                    have hm2 : (LkTwoZoneExtInv rt (LkHeapMap.incAtN H npfx 1) LkPersistMap.empty
                        (AllocMap.insert ext stkF rawCapF) ⋆
                        bytes stkF (bytes64 (stF.map Prod.fst) ++ tailF) ⋆ F) m2 := by fperm hm2
                    refine wp_while_record (ts := [i64, i64])
                      (α := BitVec 64 × BitVec 64 × LkHeapMap × LkName × List (BitVec 64 × LkName) ×
                        List UInt8)
                      (fun s => (s.1, s.2.1, ())) (fun s => s.1.toNat)
                      (fun s =>
                        s.2.2.2.2.1.length = s.1.toNat ∧ s.1.toNat ≤ capF.toNat ∧
                        8 * s.2.2.2.2.1.length + s.2.2.2.2.2.length = rawCapF ∧
                        LkHeapLeOn (HeapReach H (rcSupp R)) H s.2.2.1 ∧
                        v2HeapInv s.2.2.1 (rcAdd1 R s.2.1) ∧ LiveNameIn s.2.2.1 s.2.1 s.2.2.2.1 ∧
                        ∀ x ∈ s.2.2.2.2.1, LiveNameIn H x.1 x.2 ∧ HeapReach H (rcSupp R) x.1 ∧
                          x.2 ≠ .anonymous)
                      (fun s =>
                        LkTwoZoneExtInv rt s.2.2.1 LkPersistMap.empty
                          (AllocMap.insert ext stkF rawCapF) ⋆
                          bytes stkF (bytes64 (s.2.2.2.2.1.map Prod.fst) ++ s.2.2.2.2.2) ⋆ F) emp
                      (fun _ hL2 => hL2
                        (topF, npfx, LkHeapMap.incAtN H npfx 1, npfxN, stF, tailF) m2
                        ⟨hstLen, htopLe, htotF, hleInc.to_on, hInv2, liveNameIn_mono hleInc hnpfx,
                          hstOk⟩ (by rw [sep_emp]; exact hm2))
                      fun _ ⟨rem, acc, Hk, accN, stkL, tlL⟩ m3
                        ⟨hlenK, hremLe, htotK, hleHk, hInvk, haccNm, hstOkK⟩ hm3 ih2 => ?_
                    rw [sep_emp] at hm3
                    dsimp only [Blocks.get] at hlenK hremLe htotK hleHk hInvk haccNm hstOkK ⊢
                    by_cases hrem0 : rem = 0#64
                    · subst hrem0
                      have hnil : stkL = [] := List.eq_nil_of_length_eq_zero hlenK; subst hnil
                      have hacc0 : acc ≠ 0#64 := an_pfx_liveName_ne0 haccNm
                      clear ih2; sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
                        dsimp only [vals, Arg.val]
                        refine an_free_buf_step hstk0 h16F hnoneF hFr
                          (by simpa [bytes64] using htotK) hm3 fun m4 hm4 => ?_
                        have hq := hQ acc Hk m4 hleHk (by rw [ite_eq_right hacc0]; exact hInvk)
                          (fun _ => ⟨accN, haccNm⟩) hm4
                        clear hQ; sym => fsteps
                    · have hremPos : 0 < rem.toNat :=
                        Nat.pos_of_ne_zero fun h => hrem0 (BitVec.eq_of_toNat_eq h)
                      have hult : (0#64 : BitVec 64).ult rem = true := by simp [BitVec.ult, hremPos]
                      have hremSub : (rem - 1#64).toNat = rem.toNat - 1 := by
                        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ _; omega)),
                          show (1#64 : BitVec 64).toNat = 1 from rfl]
                      have hneL : stkL ≠ [] := fun h => by rw [h] at hlenK; simp at hlenK; omega
                      obtain ⟨stkInit, ⟨ndP, ndN⟩, rfl⟩ := an_list_snoc hneL
                      have hinitLen : stkInit.length = (rem - 1#64).toNat := by simp at hlenK; omega
                      have htotK' : 8 * (stkInit.length + 1) + tlL.length = rawCapF := by
                        simpa using htotK
                      have ⟨hndH, hndRH, hndNeA⟩ := hstOkK (ndP, ndN) (by simp)
                      have hndK : LiveNameIn Hk ndP ndN :=
                        liveNameIn_mono_on hleHk (fun _ _ hx he => TwoZoneReach.step hx he)
                          hndRH hndH
                      have hndRK : HeapReach Hk (rcSupp (rcAdd1 R acc)) ndP :=
                        an_reach_mono_rcAdd1 (an_heapReach_mono_on hleHk hndRH)
                      obtain ⟨hm3Pop, hm3Rest⟩ := an_u64buf_pop_prep (stk := stkF) (top := rem)
                        (ws := stkInit.map Prod.fst) (x := ndP) (tail := tlL)
                        (by rw [List.length_map]; exact hinitLen) (by omega)
                        (by rw [List.length_map]; have := htotK'; have := hfitF; omega)
                        (by simpa [List.map_append] using (by fperm hm3 :
                          (bytes stkF (bytes64 ((stkInit ++ [(ndP, ndN)]).map Prod.fst) ++ tlL) ⋆
                            (LkTwoZoneExtInv rt Hk LkPersistMap.empty
                              (AllocMap.insert ext stkF rawCapF) ⋆ F)) m3))
                      have hm3Pack : (LkTwoZoneExtInv rt Hk LkPersistMap.empty
                          (AllocMap.insert ext stkF rawCapF) ⋆
                          (bytes stkF (bytes64 (stkInit.map Prod.fst) ++
                            (Int.toBytes 8 ndP.toInt ++ tlL)) ⋆ F)) m3 := by fperm hm3Rest
                      c0_hsteps_nogrp
                      refine wp_load_cell64 (by dsimp only [Arg.val]; fperm hm3Pop) ?_
                      cases ndN with
                        | anonymous => exact absurd rfl hndNeA
                        | str ndPre ndBs =>
                          obtain ⟨partP, Rp, hmPart, hIncStr⟩ :=
                            an_loop2_pop_str hstk0 h16F htotK' hleHk hInvk hFr haccNm hndK
                              hndRK hm3Pack
                          apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
                          dsimp only [vals, Arg.val, lkCtorGetSpec]; refine ⟨partP, Rp, hmPart, ?_⟩
                          apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_inc ro hnd
                          dsimp only [vals, Arg.val]
                          refine hIncStr fun m4 _ ⟨hdr4, R4, hns4, ht4, hm4H⟩ hMk => ?_
                          rintro ⟨_Jnxt, ⟨⟩⟩ ⟨hJnxt, _⟩; dsimp only [Blocks.get] at hJnxt
                          apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
                          dsimp only [vals, Arg.val, lkObjTagSpec]
                          rw [ite_eq_right (by simp [hns4])]
                          refine ⟨hdr4, R4, hm4H, ?_⟩; rw [ht4]; sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec
                            apply UnivArenaDriverWpBase.sfCanonΓL1_has_name_mk_str_ext ro hnd
                            dsimp only [vals, Arg.val]; refine hMk fun nxt H5 m5 hres5 => ?_
                            refine hJnxt (nxt, ()) m5 ?_
                            rcases hres5 with ⟨rfl, hle05, hInv5, hm5⟩ |
                                ⟨hnxt0, hle05, hInv5, hnxtNm, hm5⟩
                            · clear ih2 hJnxt; sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec
                                apply FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
                                dsimp only [vals, Arg.val]
                                refine an_free_buf_step hstk0 h16F hnoneF hFr
                                  (by rw [List.length_append, an_bytes64_len, List.length_map,
                                    List.length_append, Int.toBytes_length]; omega)
                                  hm5 fun m6 hm6 => ?_
                                have hq := hQ 0#64 H5 m6 hle05
                                  (by rw [ite_eq_left rfl]; exact hInv5)
                                  (fun h => absurd rfl h) hm6
                                clear hQ; sym => fsteps
                            · clear hJnxt; sym => fsteps_nogrp; ftactic =>
                                exact ih2 (rem - 1#64, nxt, H5, .str accN ndBs, stkInit,
                                  Int.toBytes 8 ndP.toInt ++ tlL) m5 (by dsimp only; omega)
                                  ⟨hinitLen, by dsimp only; rw [hremSub]; omega,
                                    (by dsimp only; rw [List.length_append, Int.toBytes_length]
                                        omega),
                                    hle05, hInv5, hnxtNm,
                                    fun x hx => hstOkK x (List.mem_append_left _ hx)⟩
                                  (by rw [sep_emp]; exact hm5)
                        | num ndPre ndK =>
                          obtain ⟨partP, Rp, hmPart, hIncNum⟩ :=
                            an_loop2_pop_num hstk0 h16F htotK' hleHk hInvk hFr haccNm hndK
                              hndRK hm3Pack
                          apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
                          dsimp only [vals, Arg.val, lkCtorGetSpec]; refine ⟨partP, Rp, hmPart, ?_⟩
                          apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_inc ro hnd
                          dsimp only [vals, Arg.val]
                          refine hIncNum fun m4 _ ⟨hdr4, R4, hns4, ht4, hm4H⟩ hMk => ?_
                          rintro ⟨_Jnxt, ⟨⟩⟩ ⟨hJnxt, _⟩; dsimp only [Blocks.get] at hJnxt
                          apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
                          dsimp only [vals, Arg.val, lkObjTagSpec]
                          rw [ite_eq_right (by simp [hns4])]
                          refine ⟨hdr4, R4, hm4H, ?_⟩; rw [ht4]; sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply sfCanonΓL1_has_v2_name_mk_num ro hnd
                            dsimp only [vals, Arg.val]; refine hMk fun nxt H5 m5 hres5 => ?_
                            refine hJnxt (nxt, ()) m5 ?_
                            rcases hres5 with ⟨rfl, hle05, hInv5, hm5⟩ |
                                ⟨hnxt0, hle05, hInv5, hnxtNm, hm5⟩
                            · clear ih2 hJnxt; sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec
                                apply FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
                                dsimp only [vals, Arg.val]
                                refine an_free_buf_step hstk0 h16F hnoneF hFr
                                  (by rw [List.length_append, an_bytes64_len, List.length_map,
                                    List.length_append, Int.toBytes_length]; omega)
                                  hm5 fun m6 hm6 => ?_
                                have hq := hQ 0#64 H5 m6 hle05
                                  (by rw [ite_eq_left rfl]; exact hInv5)
                                  (fun h => absurd rfl h) hm6
                                clear hQ; sym => fsteps
                            · clear hJnxt; sym => fsteps_nogrp; ftactic =>
                                exact ih2 (rem - 1#64, nxt, H5, .num accN ndK, stkInit,
                                  Int.toBytes 8 ndP.toInt ++ tlL) m5 (by dsimp only; omega)
                                  ⟨hinitLen, by dsimp only; rw [hremSub]; omega,
                                    (by dsimp only; rw [List.length_append, Int.toBytes_length]
                                        omega),
                                    hle05, hInv5, hnxtNm,
                                    fun x hx => hstOkK x (List.mem_append_left _ hx)⟩
                                  (by rw [sep_emp]; exact hm5)
            -- Loop 1: walk `cur` until `lk_name_eq(cur, prefix) != 0` or `cur == LK_NAME_ANON`
            refine wp_while_record (ts := [i64, i64, i64, i64])
              (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Nat × LkName ×
                List (BitVec 64 × LkName) × List UInt8)
              (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()))
              (fun s => an_pfx_nameDepth s.2.2.2.2.2.1)
              (fun s =>
                s.2.1 ≠ 0#64 ∧ ext s.2.1 = none ∧ 16 ≤ s.1.toNat ∧ s.1.toNat ≤ 0x01000000 ∧
                8 * s.1.toNat ≤ s.2.2.2.2.1 ∧ 16 ≤ s.2.2.2.2.1 ∧ s.2.2.2.2.1 % 16 = 0 ∧
                s.2.1.toNat + s.2.2.2.2.1 < 2 ^ 64 ∧
                s.2.2.2.2.2.2.1.length = s.2.2.1.toNat ∧ s.2.2.1.toNat ≤ s.1.toNat ∧
                8 * s.2.2.2.2.2.2.1.length + s.2.2.2.2.2.2.2.length = s.2.2.2.2.1 ∧
                LiveNameIn H s.2.2.2.1 s.2.2.2.2.2.1 ∧ HeapReach H (rcSupp R) s.2.2.2.1 ∧
                ∀ x ∈ s.2.2.2.2.2.2.1, LiveNameIn H x.1 x.2 ∧ HeapReach H (rcSupp R) x.1 ∧
                  x.2 ≠ .anonymous)
              (fun s =>
                LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext s.2.1 s.2.2.2.2.1) ⋆
                  bytes s.2.1 (bytes64 (s.2.2.2.2.2.2.1.map Prod.fst) ++ s.2.2.2.2.2.2.2) ⋆ F) emp
              (fun _ hL1 => hL1 (16#64, raw0, 0#64, n, rawCap0, _, [], bs0) m1
                ⟨hraw0, hnone0, by dsimp only; decide, by dsimp only; decide,
                  by dsimp only; change 8 * 16 ≤ rawCap0; omega, by omega, h16d, hfit0,
                  rfl, by dsimp only; decide, by simpa using hbs0Len, hnm, hnmR,
                  (fun _ h => by cases h)⟩
                (by rw [sep_emp]; simpa [bytes64] using hm1b))
              fun _ ⟨cap, stk, top, cur, rawCap, curN, st, tail⟩ m2
                ⟨hstk0, hnoneS, hcapGe, hcapLe, hrcGe, h16S, h16dS, hfitS,
                  hstLen, htopLe, htotS, hcurNm, hcurR, hstOk⟩ hm2 ih1 => ?_
            rw [sep_emp] at hm2; dsimp only [Blocks.get] at *
            have hinv2 : LkLiveHeapInv rt H m2 :=
              lkTwoZoneExt_to_liveHeapInv (by fperm hm2 :
                (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext stk rawCap) ⋆
                  (bytes stk (bytes64 (st.map Prod.fst) ++ tail) ⋆ F)) m2)
                hInv.1.2.2.2.2.2.1
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply sfCanonΓL1_has_name_eq_liveRo ro hnd
              dsimp only [vals, Arg.val, sfNameEqLiveRoSpec]
              refine ⟨rt, H, curN, pfxN, hinv2, hcurNm, hpfx, fun eqC => ?_⟩
              by_cases heqC : eqC ≠ 0#32
              · have hBr := hAfter1 cap stk top cur 1#32 0#32 rawCap st tail m2 hstk0 hnoneS hcapGe
                  hcapLe hrcGe h16S h16dS hfitS hstLen htopLe htotS hstOk hm2
                clear ih1 hAfter1 hJbrk; sym => fsteps
              · have heqCZ : eqC = 0#32 := Classical.not_not.mp heqC; subst heqCZ
                by_cases hcurA : curN = .anonymous
                · subst hcurA
                  rw [LiveNameIn, LkName.Realizes] at hcurNm; subst hcurNm
                  have hBr := hAfter1 cap stk top 1#64 0#32 0#32 rawCap st tail m2 hstk0 hnoneS
                    hcapGe hcapLe hrcGe h16S h16dS hfitS hstLen htopLe htotS hstOk hm2
                  clear ih1 hAfter1 hJbrk; sym => fsteps
                · have hcurNe1 : cur ≠ 1#64 := an_pfx_name_ne1 hcurNm hcurA
                  have htopLt60 : top.toNat < 2 ^ 60 := by omega
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_join_state (ts := [i64, i64, i32])
                      (α := BitVec 64 × BitVec 64 × Nat × List UInt8)
                      (fun s => (s.1, s.2.1, 0#32, ()))
                      (fun ⟨cap1, stk1, rawCap1, tail1⟩ m3 =>
                        stk1 ≠ 0#64 ∧ ext stk1 = none ∧ 16 ≤ cap1.toNat ∧
                        cap1.toNat ≤ 0x01000000 ∧
                        8 * cap1.toNat ≤ rawCap1 ∧ 16 ≤ rawCap1 ∧ rawCap1 % 16 = 0 ∧
                        stk1.toNat + rawCap1 < 2 ^ 64 ∧ top.toNat < cap1.toNat ∧
                        8 * st.length + tail1.length = rawCap1 ∧
                        (LkTwoZoneExtInv rt H LkPersistMap.empty
                          (AllocMap.insert ext stk1 rawCap1) ⋆
                          bytes stk1 (bytes64 (st.map Prod.fst) ++ tail1) ⋆ F) m3) ?_ ?_
                    · rintro _ ⟨cap1, stk1, rawCap1, tail1⟩ m3
                        ⟨hstk1, hnone1, hcapGe1, hcapLe1, hrcGe1, h161, h16d1, hfit1, htopLt1,
                          htot1, hm3⟩
                      dsimp only [Blocks.get]; have htop1 : (top + 1#64).toNat = top.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      obtain ⟨_, hm3P, hRepP⟩ := an_u64buf_push_prep (stk := stk1) (top := top)
                        (ws := st.map Prod.fst) (tail := tail1)
                        (by rw [List.length_map]; exact hstLen) htopLt60
                        (by have := htopLt1; have := hrcGe1; have := htot1; have := hstLen; omega)
                        (by rw [List.length_map]; have := htot1; have := hfit1; omega)
                        (by fperm hm3)
                      c0_hsteps_nogrp
                      refine wp_store_cell64 (by dsimp only [Arg.val]; fperm hm3P) fun m4 hm4 => ?_
                      c0_hsteps_nogrp; dsimp only [Arg.val] at hm4
                      have hm4b := hRepP cur m4 (by fperm hm4)
                      have hm4Pack : (LkTwoZoneExtInv rt H LkPersistMap.empty
                          (AllocMap.insert ext stk1 rawCap1) ⋆
                          bytes stk1 (bytes64 ((st ++ [(cur, curN)]).map Prod.fst) ++
                            tail1.drop 8) ⋆ F) m4 := by
                        simpa [List.map_append] using (by fperm hm4b :
                          (LkTwoZoneExtInv rt H LkPersistMap.empty
                            (AllocMap.insert ext stk1 rawCap1) ⋆
                            bytes stk1 (bytes64 (st.map Prod.fst ++ [cur]) ++
                              tail1.drop 8) ⋆ F) m4)
                      have hinv4 : LkLiveHeapInv rt H m4 :=
                        lkTwoZoneExt_to_liveHeapInv (by fperm hm4Pack :
                          (LkTwoZoneExtInv rt H LkPersistMap.empty
                            (AllocMap.insert ext stk1 rawCap1) ⋆
                            (bytes stk1 (bytes64 ((st ++ [(cur, curN)]).map Prod.fst) ++
                              tail1.drop 8) ⋆ F)) m4)
                          hInv.1.2.2.2.2.2.1
                      have hstOk' : ∀ x ∈ st ++ [(cur, curN)], LiveNameIn H x.1 x.2 ∧
                          HeapReach H (rcSupp R) x.1 ∧ x.2 ≠ .anonymous := by
                        intro x hx; rcases List.mem_append.mp hx with h1 | h2
                        · exact hstOk x h1
                        · simp only [List.mem_singleton] at h2; subst h2
                          exact ⟨hcurNm, hcurR, hcurA⟩
                      obtain ⟨preP, preN, R0, hdep, hpreNm, hpreR, hmC0⟩ :=
                        an_pfx_pre_step hinv4 hcurNm hcurR hcurA
                      apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
                      dsimp only [vals, Arg.val, lkCtorGetSpec]
                      refine ⟨preP, R0, (by simp; exact hmC0), ?_⟩
                      exact ih1 (cap1, stk1, top + 1#64, preP, rawCap1, preN,
                        st ++ [(cur, curN)], tail1.drop 8) m4 hdep
                        ⟨hstk1, hnone1, hcapGe1, hcapLe1, hrcGe1, h161, h16d1, hfit1,
                          by dsimp only; simp [hstLen, htop1], by dsimp only; rw [htop1]; omega,
                          (by dsimp only; simp [List.length_drop]; omega),
                          hpreNm, hpreR, hstOk'⟩
                        (by rw [sep_emp]; exact hm4Pack)
                    · intro _ hJpush
                      by_cases hfull : cap = top
                      · subst hfull
                        by_cases hlim :
                            0x01000000 < (cap <<< 1).toNat ∨ (cap <<< 1).toNat ≤ cap.toNat
                        · have hBr := hAfter1 cap stk cap cur 0#32 1#32 rawCap st tail m2 hstk0
                            hnoneS hcapGe hcapLe hrcGe h16S h16dS hfitS hstLen htopLe htotS hstOk
                            hm2
                          clear ih1 hAfter1 hJbrk hJpush
                          rcases hlim with h1 | h2
                          · have hgt : (0x01000000#64 : BitVec 64).ult (cap <<< 1) = true := by
                              unfold BitVec.ult; exact decide_eq_true h1
                            sym => fsteps
                          · have hle : (cap <<< 1).ule cap = true := by
                              unfold BitVec.ule; exact decide_eq_true h2
                            sym => fsteps
                        · sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec
                            apply FullWpL1Env2.sfCanonΓL1_has_mheap_realloc ro hnd
                            dsimp only [vals, Arg.val]
                            exact an_grow_u64_stack hstk0 hnoneS hcapGe hcapLe hrcGe h16S hstLen
                              htotS hlim hm2
                              (fun m3 hm3 => by
                                have hBr := hAfter1 cap stk cap cur 0#32 1#32 rawCap st tail m3
                                  hstk0 hnoneS hcapGe hcapLe hrcGe h16S h16dS hfitS hstLen htopLe
                                  htotS hstOk hm3
                                clear ih1 hAfter1 hJbrk hJpush; sym => fsteps)
                              (fun np newCap tail' m3 hnp0 hnoneN hg1 hl1 hr1 h16N h16dN hfitN
                                  hltN htotN hm3 => by
                                have hgo := hJpush (cap <<< 1, np, newCap, tail') m3
                                  ⟨hnp0, hnoneN, hg1, hl1, hr1, h16N, h16dN, hfitN,
                                    hltN, htotN, hm3⟩
                                clear hJpush; sym => fsteps)
                      · have htopLt : top.toNat < cap.toNat :=
                          Nat.lt_of_le_of_ne htopLe fun h => hfull (BitVec.eq_of_toNat_eq h.symm)
                        have hgo := hJpush (cap, stk, rawCap, tail) m2
                          ⟨hstk0, hnoneS, hcapGe, hcapLe, hrcGe, h16S, h16dS, hfitS,
                            htopLt, htotS, hm2⟩
                        clear hJpush; sym => fsteps

end

#assert_std3 sfCanonΓL1_has_v2_name_replace_prefix

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2AlgName
