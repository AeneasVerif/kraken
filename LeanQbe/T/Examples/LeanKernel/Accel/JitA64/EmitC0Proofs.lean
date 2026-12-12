/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0
public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Proofs
import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.ProofsEnc
import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0Enc
import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0ProofsWrap
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Top-Level `jita64_emit` WP Proof (`JitA64.EmitC0Proofs`)

Architecture-free (`framecalc.check true`, `<= std3`) refinement of the C0 entry point
`jita64_emit` against `JitEmitRel` (byte-for-byte equality with `jitCompileLqb0`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitA64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Native (CodeImage)
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Bridge: `FinishRel` → `JitEmitRel` -/

private theorem jitCompileLqb0_emitMod (progBs : List UInt8) :
    ∃ p, jitCompileLqb0 (CoreVM.encodeBytesU8 progBs) = jitCompileMod p ∧
      sfiWrap p = emitMod progBs := by
  unfold jitCompileLqb0 emitMod
  cases decodeMod0 (CoreVM.encodeBytesU8 progBs) with
  | none => exact ⟨trapMod0, rfl, by decide⟩
  | some p => exact ⟨p, rfl, rfl⟩

theorem jitEmitRel_of_finishRel {progBs : List UInt8} {cap r : Nat} {outBs' : List UInt8}
    (hlen : progBs.length < maxArenaLen) (h : FinishRel (emitMod progBs) cap r outBs') :
    JitEmitRel progBs cap r outBs' := by
  obtain ⟨p, hc, hw⟩ := jitCompileLqb0_emitMod progBs
  unfold JitEmitRel; rw [hc]
  unfold FinishRel at h; rw [← hw] at h
  by_cases hsz : totalArmInstrs (sfiWrap p) < jitMaxInstrs
  · obtain ⟨img, himg⟩ := (jitCompileMod_isOk_iff p).mpr hsz
    obtain ⟨htext, hsize, _⟩ := jitCompileMod_ok_text himg
    rw [himg]; dsimp only
    by_cases hcap : img.text.size ≤ cap
    · rw [ite_eq_left hcap]
      rw [ite_eq_left (show _ ∧ _ from ⟨hsz, hsize ▸ hcap⟩)] at h
      obtain ⟨hr, hout⟩ := h
      refine ⟨hr.trans hsize.symm, ?_⟩
      have hM : JitModOk (sfiWrap p) := hw ▸ emitMod_jitModOk hlen
      rw [encWords_lowerMod hM hsz] at htext
      have hlenW : (refStubWords (sfiWrap p).maxDepth ++ refFnsWords (sfiWrap p)).length =
          totalArmInstrs (sfiWrap p) := by
        rw [← encWords_lowerMod hM hsz, encWords, List.length_map, lowerMod_length]
      have hb := hout.2
      rw [hlenW, ← htext, ← hr, hr, ← hsize] at hb
      have hc := congrArg (List.map UInt8.ofNat) hb
      rw [hr, ← hsize]
      simpa [bytesToNats, List.map_take, List.map_map, Function.comp_def] using hc
    · rw [ite_eq_right hcap]
      rw [ite_eq_right (show ¬ (_ ∧ _) from fun hh => hcap (hsize ▸ hh.2))] at h
      exact h
  · have hnone : ∀ img, jitCompileMod p ≠ .ok img :=
      fun img hi => hsz ((jitCompileMod_isOk_iff p).mp ⟨img, hi⟩)
    rw [ite_eq_right (show ¬ (_ ∧ _) from fun hh => hsz hh.1)] at h
    cases hj : jitCompileMod p with
    | ok img => exact absurd hj (hnone img)
    | error _ => exact h

/-! ## 2. `jea_finish`: Layout Size Checks, Stub, \& Function Bodies -/

private theorem fnStartIdxAux_all (acc : Nat) (fns : List FlatFn0) :
    fnStartIdxAux acc fns fns.length = acc + fnsArmLen fns := by
  induction fns generalizing acc with
  | nil => rfl
  | cons fn rest ih => simp only [List.length_cons, fnStartIdxAux, ih, fnsArmLen]; omega

private theorem fnStartIdx_all (M : FlatMod0) : fnStartIdx M M.fns.length = totalArmInstrs M :=
  fnStartIdxAux_all _ _

private theorem codeArmLen_le (code : List Instr0) : codeArmLen code ≤ 16 * code.length := by
  induction code with
  | nil => simp [codeArmLen]
  | cons ins rest ih =>
    have h : instrArmLen ins ≤ 16 := by
      unfold instrArmLen; split <;> (try split) <;> omega
    simp only [codeArmLen, List.length_cons]; omega

private theorem fnsArmLen_le (fns : List FlatFn0) :
    fnsArmLen fns ≤ 16 * (encodeFnsWords fns).length := by
  induction fns with
  | nil => simp [fnsArmLen]
  | cons fn rest ih =>
    have h := codeArmLen_le fn.code
    simp only [fnsArmLen, fnArmLen, encodeFnsWords, encodeFn0Words, List.length_append,
      List.length_cons, List.length_map, jitFnPrologueLen]
    omega

private theorem totalArmInstrs_lt {M : FlatMod0} (hF : ModFits M) : totalArmInstrs M < 2 ^ 64 := by
  have h := fnsArmLen_le M.fns
  have hw := hF.2.2.2.1
  simp only [encodeMod0Words, List.length_cons] at hw
  simp only [totalArmInstrs, jitEntryStubLen]
  dsimp only [u32Mod] at hw
  omega

/-- First two scratch words of a materialized module. -/
private theorem wsHolds_hdr {ws : List (BitVec 64)} {M : FlatMod0} (hW : WsHolds ws M)
    (hF : ModFits M) :
    (ws[0]?.getD 0#64) >>> 32 = BitVec.ofNat 64 M.fns.length ∧
    (ws[1]?.getD 0#64) >>> 32 = BitVec.ofNat 64 M.maxDepth ∧ 2 ≤ ws.length := by
  obtain ⟨t, ht⟩ := hW
  obtain ⟨_, hmd, hnf, _, _⟩ := hF
  rw [← ht]
  simp only [encodeMod0Words, List.map_cons, List.cons_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.length_cons]
  refine ⟨?_, ?_, by omega⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] <;>
    dsimp only [u32Mod, lqb0Magic] at * <;> omega

theorem jea_finish_wp (Γ : Env)
    (hFnStart : Γ.Has "jea_fn_start" jeaFnStartSpec)
    (hStub : Γ.Has "jea_emit_stub" jeaEmitStubSpec)
    (hFns : Γ.Has "jea_emit_fns" jeaEmitFnsSpec) :
    ∀ xs m Q X, jeaFinishSpec xs m Q X → Func.wp Γ jea_finish_body xs m Q X := by
  rintro ⟨outPtr, outCap, wsPtr, ⟨⟩⟩ m Q X ⟨outBs, ws, M, R, hW, hM, houtL, hm, hPost⟩
  unfold Func.wp jea_finish_body
  obtain ⟨h0, h1, hws2⟩ := wsHolds_hdr hW hM.2
  have hlen32 : M.fns.length < 2 ^ 64 := by
    have := hM.2.2.2.1; dsimp only [u32Mod] at this; omega
  have htot64 := totalArmInstrs_lt hM.2
  c0_hfast_nogrp_nobound
  refine wp_load_vm (base := wsPtr) (xs := ws) 0 (by simp) (by omega) (by framecalc using hm)
    fun v hv => ?_
  subst hv
  c0_hfast_nogrp_nobound
  rw [h0]
  refine ⟨_, X, hFnStart _ m _ X ⟨ws, M, Eq (outBs.At outPtr) ⋆ R, hW, hM.2,
    by dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen32]; exact Nat.le_refl _,
    by dsimp only [Arg.val]; framecalc using hm, ?_⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩
  dsimp only [Arg.val]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen32, fnStartIdx_all]
  c0_hfast_nogrp_nobound
  · refine hPost 0 outBs m ?_ rfl hm
    unfold FinishRel
    rw [ite_eq_right (fun hh => by rw [Nat.mod_eq_of_lt htot64] at hc; exact absurd hh.1 (by
      change ¬ totalArmInstrs M < 33554432; change 33554432 ≤ _ at hc; omega))]
    rfl
  · have hlt : totalArmInstrs M < jitMaxInstrs := by
      rw [Nat.mod_eq_of_lt htot64] at *
      change ¬ 33554432 ≤ _ at *; dsimp only [jitMaxInstrs]; omega
    refine hPost 0 outBs m ?_ rfl hm
    unfold FinishRel
    rw [ite_eq_right (fun hh => by
      rw [Nat.mod_eq_of_lt htot64, show (4 : BitVec 64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by dsimp only [jitMaxInstrs] at hlt; omega)] at hc
      omega)]
    rfl
  · have hlt : totalArmInstrs M < jitMaxInstrs := by
      rw [Nat.mod_eq_of_lt htot64] at *
      change ¬ 33554432 ≤ _ at *; dsimp only [jitMaxInstrs]; omega
    have hcap : 4 * totalArmInstrs M ≤ outCap.toNat := by
      rw [Nat.mod_eq_of_lt htot64, show (4 : BitVec 64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by dsimp only [jitMaxInstrs] at hlt; omega)] at hc
      omega
    have h42 : jitEntryStubLen ≤ totalArmInstrs M := by
      simp only [totalArmInstrs]; omega
    have hmd32 : M.maxDepth < 2 ^ 64 := by
      have := hM.2.2.1; dsimp only [u32Mod] at this; omega
    refine wp_load_vm (base := wsPtr) (xs := ws) 1 (by simp) (by omega) (by framecalc using hm)
      fun v hv => ?_
    subst hv
    c0_hfast_nogrp_nobound
    rw [h1]
    refine ⟨_, X, hStub _ m _ X ⟨outBs, [], array64 wsPtr ws ⋆ R, ⟨by simp, by simp [wordsLE]⟩, rfl,
      ?_, ?_, ?_, fun outBs1 m1 hlen1 hout1 hm1 => ?_⟩, fun _ _ h => h, fun _ _ _ _ h => h⟩
    · simp only [refStubWords, List.length_cons, List.length_nil, jitEntryStubLen] at h42 ⊢
      omega
    · rw [houtL]; exact Nat.le_of_lt outCap.isLt
    · dsimp only [Arg.val]; framecalc using hm
    dsimp only [Arg.val, List.nil_append] at hout1 hm1 ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmd32] at hout1
    refine ⟨_, X, hFns _ m1 _ X ⟨outBs1, refStubWords M.maxDepth, ws, M, R, hW, hM, hlt, hout1,
      by simp [refStubWords], by omega, by rw [hlen1, houtL]; exact Nat.le_of_lt outCap.isLt,
      by dsimp only [Arg.val]; framecalc using hm1, fun outBs2 m2 hlen2 hout2 hm2 => ?_⟩,
      fun _ _ h => h, fun _ _ _ _ h => h⟩
    c0_hfast_nogrp_nobound
    refine hPost _ outBs2 m2 ?_ (hlen2.trans hlen1)
      (by dsimp only [Arg.val] at hm2; framecalc using hm2)
    unfold FinishRel
    rw [ite_eq_left ⟨hlt, hcap⟩]
    refine ⟨?_, hout2⟩
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64,
      show (4 : BitVec 64).toNat = 4 from rfl]
    dsimp only [jitMaxInstrs] at hlt
    omega

/-! ## 3. `jea_materialize`: Validate, then `trapMod0` or (`sfiWrap`-)Copy -/

theorem jea_materialize_wp (Γ : Env)
    (hVal : Γ.Has "lqb0_validate_mod" lqb0ValidateModSpec)
    (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hModOk : Γ.Has "jea_module_ok" jeaModuleOkSpec)
    (hWrapMod : Γ.Has "jea_wrap_mod" jeaWrapModSpec) :
    ∀ xs m Q X, jeaMaterializeSpec xs m Q X → Func.wp Γ jea_materialize_body xs m Q X := by
  rintro ⟨modPtr, modLen, wsPtr, ⟨⟩⟩ m Q X ⟨progBs, ws, R, hmodL, hlenLt, hwsL, hws64, hm, hPost⟩
  unfold Func.wp jea_materialize_body
  c0_hfast_nogrp_nobound
  refine wp_call_validate_mod hVal progBs (array64 wsPtr ws ⋆ R) modPtr rfl hmodL
    (by framecalc using hm) ?_ ?_
  · intro m0 hv
    refine wp_join_group
      (fun _ m' => ∃ ws' : List (BitVec 64), ws'.length = ws.length ∧
        WsHolds ws' (emitMod progBs) ∧ (Eq (progBs.At modPtr) ⋆ array64 wsPtr ws' ⋆ R) m')
      (fun J _ m' hJ => ?_) (fun J hJ => ?_)
    · obtain ⟨ws', h1, h2, h3⟩ := hJ
      rw [Blocks.get_here]
      c0_hfast_nogrp_nobound
      exact hPost ws' m' h1 h2 h3
    · c0_hfast_nogrp_nobound
      · exact absurd hc (by decide)
      obtain ⟨_, _, _, _, hnf, _, _, _, hnfLt, _, _⟩ := validModBytes_props hv
      have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
      refine wp_call_load_le8 hLoad progBs (array64 wsPtr ws ⋆ R) modPtr 0 rfl (by decide) hfit
        (by omega) (by framecalc using hm) fun w0 hw0 => ?_
      c0_hfast_nogrp_nobound
      refine ⟨_, X, hModOk _ m _ X
        ⟨progBs, m0, array64 wsPtr ws ⋆ R, hv, ?_,
          by dsimp only [Arg.val]; framecalc using hm, ?_⟩,
        fun _ _ h => h, fun _ _ _ _ h => h⟩
      · dsimp only [Arg.val]; rw [bv64_shr32_u32_ofNat, hw0, hnf]
      refine wp_join_group
        (fun (md, ()) m' => (md = 0#64 ↔ moduleOkBool m0 = true) ∧ m' = m)
        (fun J2 (md, ()) m' hJ2 => ?_) (fun J2 hJ2 => ?_)
      · obtain ⟨hmd, rfl⟩ := hJ2
        rw [Blocks.get_here]
        c0_hfast_nogrp_nobound
        have hWl := emitMod_words_length hlenLt
        refine ⟨_, X, hWrapMod _ m' _ X ⟨progBs, m0, ws, R, hv, by omega, hws64,
          by dsimp only [Arg.val]; framecalc using hm, fun m'' hm'' => ?_⟩,
          fun _ _ h => h, fun _ _ _ _ h => h⟩
        dsimp only [Arg.val] at hm''
        have hEq : emitMod progBs = (if md = 0#64 then m0 else wrapMod0 m0) := by
          rw [emitMod_of_valid hv]
          by_cases hmd0 : md = 0#64
          · simp only [hmd0, ↓reduceIte, hmd.mp hmd0]
          · have hmo : ¬ moduleOkBool m0 = true := fun hh => hmd0 (hmd.mpr hh)
            simp only [hmd0, ↓reduceIte, hmo, Bool.false_eq_true]
        have hm3 : (Eq (progBs.At modPtr) ⋆ array64 wsPtr
            ((encodeMod0Words (emitMod progBs)).map (BitVec.ofNat 64) ++
              ws.drop (encodeMod0Words (emitMod progBs)).length) ⋆ R) m'' := by
          by_cases hmd0 : md = 0#64
          · simp only [hmd0, ↓reduceIte] at hm'' hEq
            rwa [hEq]
          · simp only [hmd0, ↓reduceIte] at hm'' hEq
            rwa [hEq]
        c0_hfast_nogrp_nobound
        refine hJ () m'' ⟨_, ?_, ⟨_, rfl⟩, hm3⟩
        simp only [List.length_append, List.length_map, List.length_drop]
        omega
      · by_cases hmo : moduleOkBool m0 = true
        · simp only [hmo, ↓reduceIte]
          c0_hfast_nogrp_nobound
          all_goals first
            | exact absurd hc (by decide)
            | exact hJ2 _ m ⟨by simp [hmo], rfl⟩
        · simp only [hmo, ↓reduceIte, Bool.false_eq_true]
          c0_hfast_nogrp_nobound
          all_goals first
            | exact absurd hc (by decide)
            | exact hJ2 _ m ⟨by simp [hmo], rfl⟩
  · intro hn
    refine wp_join_group
      (fun _ m' => ∃ ws' : List (BitVec 64), ws'.length = ws.length ∧
        WsHolds ws' (emitMod progBs) ∧ (Eq (progBs.At modPtr) ⋆ array64 wsPtr ws' ⋆ R) m')
      (fun J _ m' hJ => ?_) (fun J hJ => ?_)
    · obtain ⟨ws', h1, h2, h3⟩ := hJ
      rw [Blocks.get_here]
      c0_hfast_nogrp_nobound
      exact hPost ws' m' h1 h2 h3
    · c0_hfast_nogrp_nobound
      all_goals try exact absurd hc (by decide)
      have hm0 : (array64 wsPtr ws ⋆ (Eq (progBs.At modPtr) ⋆ R)) m := by framecalc using hm
      refine wp_store_vm 0 (by simp) (by omega) hm0 fun m1 hm1 => ?_
      c0_hfast_nogrp_nobound
      refine wp_store_vm 1 (by simp <;> decide) (by simp; omega) hm1 fun m2 hm2 => ?_
      c0_hfast_nogrp_nobound
      refine wp_store_vm 2 (by simp <;> decide) (by simp; omega) hm2 fun m3 hm3 => ?_
      c0_hfast_nogrp_nobound
      refine wp_store_vm 3 (by simp <;> decide) (by simp; omega) hm3 fun m4 hm4 => ?_
      c0_hfast_nogrp_nobound
      dsimp only [Arg.val] at hm4
      have hset : ∀ (a b c d : BitVec 64) (xs : List (BitVec 64)), 4 ≤ xs.length →
          (((xs.set 0 a).set 1 b).set 2 c).set 3 d = [a, b, c, d] ++ xs.drop 4 := by
        intro a b c d xs hx
        match xs, hx with
        | _ :: _ :: _ :: _ :: _, _ => rfl
      rw [hset _ _ _ _ ws (by omega)] at hm4
      refine hJ () m4 ⟨_, ?_, ?_, by framecalc using hm4⟩
      · simp only [List.length_append, List.length_cons, List.length_nil, List.length_drop]
        omega
      · rw [emitMod_of_not_valid hlenLt hn]
        exact ⟨ws.drop 4, congrArg (· ++ ws.drop 4) (by decide)⟩

theorem jita64_emit_wp (Γ : Env)
    (hMat : Γ.Has "jea_materialize" jeaMaterializeSpec)
    (hFin : Γ.Has "jea_finish" jeaFinishSpec) :
    ∀ xs m Q X, jita64EmitSpec xs m Q X → Func.wp Γ jita64_emit_body xs m Q X := by
  rintro ⟨modPtr, modLen, outPtr, outCap, wsPtr, ⟨⟩⟩ m Q X
    ⟨progBs, outBs, ws, R, hmodL, hlenLt, houtL, hwsL, hws64, hm, hPost⟩
  unfold Func.wp jita64_emit_body
  c0_hfast_nogrp_nobound
  refine ⟨_, X, hMat _ m _ X ⟨progBs, ws, Eq (outBs.At outPtr) ⋆ R, hmodL, hlenLt, hwsL, hws64,
    by dsimp only [Arg.val]; framecalc using hm, fun ws' m' hwsL' hW hm' => ?_⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine ⟨_, X, hFin _ m' _ X ⟨outBs, ws', emitMod progBs, Eq (progBs.At modPtr) ⋆ R, hW,
    emitMod_jitModOk hlenLt, houtL, by dsimp only [Arg.val] at hm' ⊢; framecalc using hm',
    fun r outBs' m'' hrel hlen hm'' => ?_⟩, fun _ _ h => h, fun _ _ _ _ h => h⟩
  c0_hfast_nogrp_nobound
  exact hPost r outBs' ws' m'' (jitEmitRel_of_finishRel hlenLt hrel) hlen hwsL'
    (by dsimp only [Arg.val] at hm''; framecalc using hm'')

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
