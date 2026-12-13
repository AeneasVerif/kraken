/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0
public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0.ProofsBase
import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.ProofsEnc
import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0Enc
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Top-Level `jea_finish` & `jita64_emit` WP Proofs (`JitA64.EmitC0Proofs`)

Architecture-free (`framecalc.check true`, `<= std3`) refinement of `jea_finish` and the unified
6-arg Stage T2 entry `jita64_emit(mod_ptr, mod_len, out_ptr, out_cap, work_ptr, work_cap_bytes)`
against `JitEmitWorkRel` / `JitEmitMetaRel` (reusing `SfiWrapC0.sfi_materialize_mod` directly).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitA64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0
open LeanQbe.T.Native (CodeImage)
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Bridge: `FinishRel` → `JitEmitMetaRel` -/

private theorem jitCompileLqb0_emitMod (progBs : List UInt8) :
    ∃ p, jitCompileLqb0 (JitCommon.encodeBytesU8 progBs) = jitCompileMod p ∧
      sfiWrap p = emitMod progBs := by
  unfold jitCompileLqb0 emitMod
  cases decodeMod0 (JitCommon.encodeBytesU8 progBs) with
  | none => exact ⟨trapMod0, rfl, by decide⟩
  | some p => exact ⟨p, rfl, rfl⟩

theorem jitEmitMetaRel_of_finishRel {progBs : List UInt8} {cap rc : Nat} {outBs' : List UInt8}
    (hlen : progBs.length < maxArenaLen)
    (h : FinishRel (emitMod progBs) cap rc outBs') :
    let M := emitMod progBs
    JitEmitMetaRel progBs cap rc
      ⟨4 * totalArmInstrs M, M.outLen, M.maxDepth, wireHeaderOk progBs⟩ outBs' := by
  obtain ⟨p, hc, hw⟩ := jitCompileLqb0_emitMod progBs
  dsimp only
  unfold JitEmitMetaRel JitEmitMetaRelOf
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [hc]
  unfold FinishRel at h
  rw [← hw] at h ⊢
  by_cases hsz : totalArmInstrs (sfiWrap p) < jitMaxInstrs
  · obtain ⟨img, himg⟩ := (jitCompileMod_isOk_iff p).mpr hsz
    obtain ⟨htext, hsize, _⟩ := jitCompileMod_ok_text himg
    rw [himg]; dsimp only
    rw [ite_eq_left hsz] at h
    refine ⟨hsize.symm, ?_⟩
    by_cases hcap : img.text.size ≤ cap
    · rw [ite_eq_left hcap]
      rw [ite_eq_left (hsize ▸ hcap)] at h
      obtain ⟨hrc, hout⟩ := h
      refine ⟨hrc, ?_⟩
      have hM : JitModOk (sfiWrap p) := hw ▸ emitMod_jitModOk hlen
      rw [encWords_lowerMod hM hsz] at htext
      have hlenW : (refStubWords (sfiWrap p).outLen (sfiWrap p).maxDepth ++
          refFnsWords (sfiWrap p)).length = totalArmInstrs (sfiWrap p) := by
        rw [← encWords_lowerMod hM hsz, encWords, List.length_map, lowerMod_length]
      have hb := hout.2
      rw [hlenW, ← htext, ← hsize] at hb
      have hc' := congrArg (List.map UInt8.ofNat) hb
      simpa [CoreVM.bytesToNats, List.map_take, List.map_map, Function.comp_def] using hc'
    · rw [ite_eq_right hcap]
      rw [ite_eq_right (fun hh => hcap (hsize ▸ hh))] at h
      exact h
  · have hnone : ∀ img, jitCompileMod p ≠ .ok img :=
      fun img hi => hsz ((jitCompileMod_isOk_iff p).mp ⟨img, hi⟩)
    rw [ite_eq_right hsz] at h
    cases hj : jitCompileMod p with
    | ok img => exact absurd hj (hnone img)
    | error _ => exact h

/-! ## 2. Layout Bounds & Header Word Helpers -/

private theorem fnStartIdxAux_all (acc : Nat) (fns : List FlatFn0) :
    fnStartIdxAux acc fns fns.length = acc + fnsArmLen fns := by
  induction fns generalizing acc with
  | nil => rfl
  | cons fn rest ih => simp only [List.length_cons, fnStartIdxAux, ih, fnsArmLen]; omega

private theorem fnStartIdx_all (M : FlatMod0) : fnStartIdx M M.fns.length = totalArmInstrs M :=
  fnStartIdxAux_all _ _

private theorem codeArmLen_le (code : List Instr0) : codeArmLen code ≤ 19 * code.length := by
  induction code with
  | nil => simp [codeArmLen]
  | cons ins rest ih =>
    have h : instrArmLen ins ≤ 19 := by
      unfold instrArmLen instrBodyArmLen jitFuelPrefixLen; split <;> (try split) <;> omega
    simp only [codeArmLen, List.length_cons]; omega

private theorem fnsArmLen_le (fns : List FlatFn0) :
    fnsArmLen fns ≤ 19 * (encodeFnsWords fns).length := by
  induction fns with
  | nil => simp [fnsArmLen]
  | cons fn rest ih =>
    have h := codeArmLen_le fn.code
    simp only [fnsArmLen, fnArmLen, encodeFnsWords, encodeFn0Words, List.length_append,
      List.length_cons, List.length_map, jitFnPrologueLen]
    omega

private theorem totalArmInstrs_lt4 {M : FlatMod0} (hF : ModFits M) :
    4 * totalArmInstrs M < 2 ^ 64 := by
  have h := fnsArmLen_le M.fns
  have hw := hF.2.2.2.1
  simp only [encodeMod0Words, List.length_cons] at hw
  simp only [totalArmInstrs, jitEntryStubLen]
  dsimp only [u32Mod] at hw
  omega

/-- First two scratch words of a materialized module `M`. -/
private theorem wsHolds_hdr {ws : List (BitVec 64)} {M : FlatMod0} (hW : WsHolds ws M)
    (hF : ModFits M) :
    (ws[0]?.getD 0#64) >>> (32 : Nat) = BitVec.ofNat 64 M.fns.length ∧
    (ws[1]?.getD 0#64) &&& (4294967295 : BitVec 64) = BitVec.ofNat 64 M.outLen ∧
    (ws[1]?.getD 0#64) >>> (32 : Nat) = BitVec.ofNat 64 M.maxDepth ∧
    2 ≤ ws.length := by
  obtain ⟨t, ht⟩ := hW
  obtain ⟨hout, hmd, hnf, _, _⟩ := hF
  rw [← ht]
  simp only [encodeMod0Words, List.map_cons, List.cons_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.length_cons]
  refine ⟨?_, ?_, ?_, by omega⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    dsimp only [u32Mod, lqb0Magic] at *; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    have hmask : (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 := by decide
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
    dsimp only [u32Mod] at *; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    dsimp only [u32Mod] at *; omega

private theorem metaOfWords_set4 (ws : List (BitVec 64)) (hlen : 4 ≤ ws.length)
    (a0 a1 a2 a3 : BitVec 64) :
    metaOfWords ((((ws.set 0 a0).set 1 a1).set 2 a2).set 3 a3) =
      ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat != 0⟩ := by
  match ws, hlen with
  | _ :: _ :: _ :: _ :: _, _ => rfl

/-! ## 3. `jea_finish`: Size Checks, 64-Instr Stub, & Function Bodies -/

theorem jea_finish_wp (Γ : Env)
    (hStub : Γ.Has "jea_emit_stub" jeaEmitStubSpec)
    (hFns : Γ.Has "jea_emit_fns" jeaEmitFnsSpec) :
    ∀ xs m Q X, jeaFinishSpec xs m Q X → Func.wp Γ jea_finish_body xs m Q X := by
  rintro ⟨outPtr, outCap, wsPtr, n, ⟨⟩⟩ m Q X ⟨outBs, ws, M, R, hW, hM, hnEq, houtL, hm, hPost⟩
  unfold Func.wp jea_finish_body
  obtain ⟨_, h1Lo, h1Hi, hws2⟩ := wsHolds_hdr hW hM.2
  c0_hfast_nogrp_nobound
  · refine hPost 1#64 outBs m ?_ rfl hm
    unfold FinishRel
    rw [ite_eq_right (fun hlt => by
      change 33554432 ≤ n.toNat at hc
      dsimp only [jitMaxInstrs] at hlt; omega)]
    rfl
  · have hlt : totalArmInstrs M < jitMaxInstrs := by
      change ¬ 33554432 ≤ n.toNat at *
      dsimp only [jitMaxInstrs]; omega
    refine hPost 2#64 outBs m ?_ rfl hm
    unfold FinishRel
    rw [ite_eq_left hlt, ite_eq_right (fun hcap => by
      rw [show (4 : BitVec 64).toNat = 4 from rfl, hnEq,
        Nat.mod_eq_of_lt (by dsimp only [jitMaxInstrs] at hlt; omega)] at hc
      omega)]
    rfl
  · have hlt : totalArmInstrs M < jitMaxInstrs := by
      change ¬ 33554432 ≤ n.toNat at *
      dsimp only [jitMaxInstrs]; omega
    have hcap : 4 * totalArmInstrs M ≤ outCap.toNat := by
      rw [show (4 : BitVec 64).toNat = 4 from rfl, hnEq,
        Nat.mod_eq_of_lt (by dsimp only [jitMaxInstrs] at hlt; omega)] at hc
      omega
    have h64 : jitEntryStubLen ≤ totalArmInstrs M := by
      simp only [totalArmInstrs]; omega
    have hout32 : M.outLen < 2 ^ 64 := by
      have := hM.2.1; dsimp only [u32Mod] at this; omega
    have hmd32 : M.maxDepth < 2 ^ 64 := by
      have := hM.2.2.1; dsimp only [u32Mod] at this; omega
    refine wp_load_vm (base := wsPtr) (xs := ws) 1 (by simp) (by omega) (by framecalc using hm)
      fun v hv => ?_
    subst hv
    c0_hfast_nogrp_nobound
    rw [h1Lo, h1Hi]
    refine ⟨_, X, hStub _ m _ X ⟨outBs, [], array64 wsPtr ws ⋆ R, ⟨by simp, by simp [wordsLE]⟩, rfl,
      ?_, ?_, ?_, fun outBs1 m1 hlen1 hout1 hm1 => ?_⟩, fun _ _ h => h, fun _ _ _ _ h => h⟩
    · simp only [refStubWords, List.length_cons, List.length_nil, jitEntryStubLen] at h64 ⊢
      omega
    · rw [houtL]; exact Nat.le_of_lt outCap.isLt
    · dsimp only [Arg.val]; framecalc using hm
    dsimp only [Arg.val, List.nil_append] at hout1 hm1 ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hout32,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmd32] at hout1
    refine ⟨_, X, hFns _ m1 _ X ⟨outBs1, refStubWords M.outLen M.maxDepth, ws, M, R, hW, hM, hlt,
      hout1, by simp [refStubWords], by omega, by rw [hlen1, houtL]; exact Nat.le_of_lt outCap.isLt,
      by dsimp only [Arg.val]; framecalc using hm1, fun outBs2 m2 hlen2 hout2 hm2 => ?_⟩,
      fun _ _ h => h, fun _ _ _ _ h => h⟩
    c0_hfast_nogrp_nobound
    refine hPost 0#64 outBs2 m2 ?_ (hlen2.trans hlen1)
      (by dsimp only [Arg.val] at hm2; framecalc using hm2)
    unfold FinishRel
    rw [ite_eq_left hlt, ite_eq_left hcap]
    exact ⟨rfl, hout2⟩

/-! ## 4. Top-Level Stage T2 6-Arg `jita64_emit` WP Proof -/

theorem jita64_emit_wp (Γ : Env)
    (hMat : Γ.Has "sfi_materialize_mod" sfiMaterializeModSpec)
    (hFnStart : Γ.Has "jea_fn_start" jeaFnStartSpec)
    (hFin : Γ.Has "jea_finish" jeaFinishSpec) :
    ∀ xs m Q X, jita64EmitSpec xs m Q X → Func.wp Γ jita64_emit_body xs m Q X := by
  rintro ⟨modPtr, modLen, outPtr, outCap, workPtr, workCapBytes, ⟨⟩⟩ m Q X
    ⟨progBs, outBs, ws, R, hmodL, hlenLt, houtL, hws4, hcapB, hws64, hm, hPost⟩
  unfold Func.wp jita64_emit_body
  have hww : (workCapBytes >>> 3).toNat = ws.length := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hcapB]; omega
  c0_hfast_nogrp_nobound
  refine ⟨_, X, hMat _ m _ X ⟨progBs, ws, Eq (outBs.At outPtr) ⋆ R, hmodL.symm, hlenLt, hww,
    by omega, by dsimp only [Arg.val]; framecalc using hm, ?_, ?_⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩
  · -- Branch `st == 0` (`WORK_TOO_SMALL`)
    intro m0 hsmall hm0
    have hnotReq : ¬ requiredSfiWsWords progBs.length ≤ ws.length := by
      unfold requiredSfiWsWords
      rcases hsmall with ⟨_, h4⟩ | ⟨_, h3⟩ <;> omega
    c0_hfast_nogrp_nobound
    · refine wp_join_group
        (fun _ m' => ∃ ws' : List (BitVec 64), ws'.length = ws.length ∧
          metaOfWords ws' = ⟨0, 0, 0, false⟩ ∧
          (Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ array64 workPtr ws' ⋆ R) m')
        (fun J _ m' hJ => ?_) (fun J hJ => ?_)
      · obtain ⟨ws0, hlen0, hmeta0, hm0'⟩ := hJ
        rw [Blocks.get_here]
        c0_hfast_nogrp_nobound
        refine hPost 3#64 outBs ws0 m' ?_ rfl hlen0 hm0'
        unfold JitEmitWorkRel
        rw [ite_eq_right hnotReq]
        exact Or.inl ⟨rfl, hmeta0⟩
      · c0_hfast_nogrp_nobound
        · have hm0' : (array64 workPtr ws ⋆
              (Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ R)) m0 := by
            dsimp only [Arg.val] at hm0; framecalc using hm0
          refine wp_store_vm 0 (by simp) (by omega) hm0' fun m1 hm1 => ?_
          c0_hfast_nogrp_nobound
          refine wp_store_vm 1 (by simp <;> decide) (by simp; omega) hm1 fun m2 hm2 => ?_
          c0_hfast_nogrp_nobound
          refine wp_store_vm 2 (by simp <;> decide) (by simp; omega) hm2 fun m3 hm3 => ?_
          c0_hfast_nogrp_nobound
          refine wp_store_vm 3 (by simp <;> decide) (by simp; omega) hm3 fun m4 hm4 => ?_
          c0_hfast_nogrp_nobound
          let wsZero := (((ws.set 0 (0 : BitVec 64)).set 1 0).set 2 0).set 3 0
          refine hJ () m4 ⟨wsZero, by simp [wsZero], ?_,
            by dsimp only [Arg.val] at hm4; framecalc using hm4⟩
          dsimp only [wsZero]
          rw [metaOfWords_set4 ws hws4]
          rfl
        · exfalso; change ¬ 4 ≤ (workCapBytes >>> 3).toNat at hc; omega
    · exact absurd rfl hc
  · -- Branch `st ∈ {1, 2}` (materialized `emitMod progBs`)
    intro ws' m1 hws'Len hW hm1
    let M := emitMod progBs
    have hM : JitModOk M := emitMod_jitModOk hlenLt
    obtain ⟨h0Hi, h1Lo, h1Hi, _⟩ := wsHolds_hdr hW hM.2
    have hlen32 : M.fns.length < 2 ^ 64 := by
      have := hM.2.2.2.1; dsimp only [u32Mod] at this; omega
    have hout32 : M.outLen < 2 ^ 64 := by
      have := hM.2.1; dsimp only [u32Mod] at this; omega
    have hmd32 : M.maxDepth < 2 ^ 64 := by
      have := hM.2.2.1; dsimp only [u32Mod] at this; omega
    have htot4 := totalArmInstrs_lt4 hM.2
    refine ⟨fun hwh _ => ?_, fun hwh _ => ?_⟩
    all_goals
      c0_hfast_nogrp_nobound
      all_goals try (exfalso; revert hc; decide)
      refine wp_load_vm (base := workPtr) (xs := ws') 0 (by simp) (by omega)
        (by dsimp only [Arg.val] at hm1; framecalc using hm1) fun v0 hv0 => ?_
      subst hv0
      c0_hfast_nogrp_nobound
      refine wp_load_vm (base := workPtr) (xs := ws') 1 (by simp <;> decide) (by omega)
        (by dsimp only [Arg.val] at hm1; framecalc using hm1) fun v1 hv1 => ?_
      subst hv1
      c0_hfast_nogrp_nobound
      refine wp_join_group
        (fun (valid, ()) m' =>
          (valid.toNat != 0) = wireHeaderOk progBs ∧ m' = m1)
        (fun J (valid, ()) m' hJ => ?_) (fun J hJ => ?_)
      · obtain ⟨hvalEq, rfl⟩ := hJ
        rw [Blocks.get_here]
        c0_hfast_nogrp_nobound
        rw [h0Hi]
        refine ⟨_, X, hFnStart _ m' _ X ⟨ws', M, Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ R,
          hW, hM.2,
          by
            dsimp only [Arg.val]
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen32]; exact Nat.le_refl _,
          by dsimp only [Arg.val] at hm1 ⊢; framecalc using hm1, ?_⟩,
          fun _ _ h => h, fun _ _ _ _ h => h⟩
        dsimp only [Arg.val]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen32, fnStartIdx_all]
        c0_hfast_nogrp_nobound
        refine ⟨_, X, hFin _ m' _ X ⟨outBs, ws', M, Eq (progBs.At modPtr) ⋆ R, hW, hM,
          by dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
          houtL, by dsimp only [Arg.val] at hm1 ⊢; framecalc using hm1,
          fun rc outBs' m2 hFinRel hout'Len hm2 => ?_⟩,
          fun _ _ h => h, fun _ _ _ _ h => h⟩
        c0_hfast_nogrp_nobound
        have hm2' : (array64 workPtr ws' ⋆
            (Eq (progBs.At modPtr) ⋆ Eq (outBs'.At outPtr) ⋆ R)) m2 := by
          dsimp only [Arg.val] at hm2; framecalc using hm2
        refine wp_store_vm 0 (by simp) (by omega) hm2' fun m3 hm3 => ?_
        c0_hfast_nogrp_nobound
        refine wp_store_vm 1 (by simp <;> decide) (by simp; omega) hm3 fun m4 hm4 => ?_
        c0_hfast_nogrp_nobound
        refine wp_store_vm 2 (by simp <;> decide) (by simp; omega) hm4 fun m5 hm5 => ?_
        c0_hfast_nogrp_nobound
        refine wp_store_vm 3 (by simp <;> decide) (by simp; omega) hm5 fun m6 hm6 => ?_
        c0_hfast_nogrp_nobound
        let wsOut := (((ws'.set 0 (BitVec.ofNat 64 (totalArmInstrs M) * 4)).set
          1 ((ws'[1]?.getD 0#64) &&& (4294967295 : BitVec 64))).set
          2 ((ws'[1]?.getD 0#64) >>> (32 : Nat))).set 3 valid
        refine hPost rc outBs' wsOut m6 ?_ hout'Len (by simp [wsOut, hws'Len])
          (by dsimp only [Arg.val] at hm6; framecalc using hm6)
        have hmeta : metaOfWords wsOut =
            ⟨4 * totalArmInstrs M, M.outLen, M.maxDepth, wireHeaderOk progBs⟩ := by
          dsimp only [wsOut]
          rw [metaOfWords_set4 ws' (by omega), h1Lo, h1Hi, hvalEq]
          congr 1
          · rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (4 : BitVec 64).toNat = 4 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hout32]
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmd32]
        have hmr := jitEmitMetaRel_of_finishRel hlenLt hFinRel
        rw [hmeta]
        unfold JitEmitWorkRel
        split
        · exact hmr
        · exact Or.inr hmr
      · c0_hfast_nogrp_nobound
        all_goals first
          | (exfalso; revert hc; decide)
          | exact hJ _ m1 ⟨by simp [hwh], rfl⟩

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
