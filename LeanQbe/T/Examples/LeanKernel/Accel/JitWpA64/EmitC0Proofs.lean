/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsDecode
import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsStepCall
import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0Enc
import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0ProofsFns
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
# Top-Level `jwa_finish` & `jitwpa64_emit` WP Proofs (`JitWpA64.EmitC0Proofs`)

Architecture-free (`0` ISA semantics imports, `framecalc.check true`, `<= std3`):
refines `jwa_finish` and the unified 6-arg Stage-T2 entry
`jitwpa64_emit(mod_ptr, mod_len, out_ptr, out_cap, work_ptr, work_cap_bytes) -> status`
against `JitWpEmitWorkRel` / `JitWpEmitMetaRel` (with ZERO `SfiWrapC0`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitA64
open LeanQbe.T.Native (CodeImage)
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Bridge: `WpFinishRel` & Invalid Modules → `JitWpEmitMetaRel` -/

private theorem mem_getFn {fns : List FlatFn0} {fn : FlatFn0} (h : fn ∈ fns) :
    ∃ i, getFn? fns i = some fn := by
  induction fns with
  | nil => cases h
  | cons x rest ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, rfl⟩
    · obtain ⟨i, hi⟩ := ih h; exact ⟨i + 1, hi⟩

private theorem mem_getInstr {code : List Instr0} {ins : Instr0} (h : ins ∈ code) :
    ∃ pc, getInstr? code pc = some ins := by
  induction code with
  | nil => cases h
  | cons x rest ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, rfl⟩
    · obtain ⟨pc, hpc⟩ := ih h; exact ⟨pc + 1, hpc⟩

private theorem decodeInstr0_fits (w : Nat) : Instr0Fits (decodeInstr0 w) := by
  unfold decodeInstr0 Instr0Fits
  dsimp only [u32Mod]
  omega

private theorem validModBytes_wpFnsFit {progBs : List UInt8} {m0 : FlatMod0}
    (hv : ValidModBytes progBs m0) : WpFnsFit m0.fns := by
  intro fn hfnMem
  obtain ⟨i, hi⟩ := mem_getFn hfnMem
  obtain ⟨hnaNr, hnrMax, _, _, _, _, hins⟩ := validModBytes_fn_props hv hi
  have hnr256 : fn.numRegs < 256 := by dsimp only [maxRegs] at hnrMax; omega
  refine ⟨by omega, hnr256, fun ins hinsMem => ?_⟩
  obtain ⟨pc, hpc⟩ := mem_getInstr hinsMem
  have hdec := (hins pc ins hpc).2
  rw [← hdec]
  exact decodeInstr0_fits _

theorem jitWpEmitMetaRel_of_finishRel {progBs : List UInt8} {m0 : FlatMod0}
    {cap rc : Nat} {outBs' : List UInt8}
    (hv : ValidModBytes progBs m0) (h : WpFinishRel m0 cap rc outBs') :
    JitWpEmitMetaRel progBs cap rc
      ⟨4 * wpTotalArmInstrs m0, m0.outLen, m0.maxDepth, true⟩ outBs' := by
  unfold JitWpEmitMetaRel JitWpEmitMetaRelOf
  rw [hv.2.1]
  dsimp only
  rw [ite_eq_left hv.2.2]
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold WpFinishRel at h
  by_cases hsz : wpTotalArmInstrs m0 < wpMaxInstrs
  · obtain ⟨img, hcomp, htext, hsize⟩ :=
      jitWpCompileMod_eq_wpRefWords hv.2.2 (validModBytes_wpFnsFit hv) hsz
    rw [hcomp]; dsimp only
    rw [ite_eq_left hsz] at h
    refine ⟨hsize.symm, ?_⟩
    by_cases hcap : img.text.size ≤ cap
    · rw [ite_eq_left hcap]
      rw [ite_eq_left (hsize ▸ hcap)] at h
      obtain ⟨hrc, hout⟩ := h
      refine ⟨hrc, ?_⟩
      have hb := hout.2
      rw [wpRefModWords_length, ← htext, ← hsize] at hb
      have hc' := congrArg (List.map UInt8.ofNat) hb
      simpa [CoreVM.bytesToNats, List.map_take, List.map_map, Function.comp_def] using hc'
    · rw [ite_eq_right hcap]
      rw [ite_eq_right (fun hh => hcap (hsize ▸ hh))] at h
      exact h
  · obtain ⟨e, herr⟩ := jitWpCompileMod_error_of_ge (by omega : wpMaxInstrs ≤ wpTotalArmInstrs m0)
    rw [herr]; dsimp only
    rw [ite_eq_right hsz] at h
    exact h

theorem jitWpEmitMetaRel_of_invalid {progBs : List UInt8} {cap : Nat} {outBs' : List UInt8}
    (hlen : progBs.length < maxArenaLen)
    (hinv : ∀ m0, ¬ ValidModBytes progBs m0) :
    JitWpEmitMetaRel progBs cap emitStatusInvalidMod ⟨0, 0, 0, false⟩ outBs' := by
  unfold JitWpEmitMetaRel JitWpEmitMetaRelOf
  cases hdec : decodeMod0 (JitCommon.encodeBytesU8 progBs) with
  | none => exact ⟨rfl, rfl⟩
  | some m0 =>
    dsimp only
    cases hh : headerOk m0 with
    | false => exact ⟨rfl, rfl⟩
    | true => exact absurd ⟨hlen, hdec, hh⟩ (hinv m0)

private theorem wpMetaOfWords_set4 (ws : List (BitVec 64)) (hlen : 4 ≤ ws.length)
    (a0 a1 a2 a3 : BitVec 64) :
    wpMetaOfWords ((((ws.set 0 a0).set 1 a1).set 2 a2).set 3 a3) =
      ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat != 0⟩ := by
  match ws, hlen with
  | _ :: _ :: _ :: _ :: _, _ => rfl

private theorem wire_w0_numFns {progBs : List UInt8} {m0 : FlatMod0}
    (hv : ValidModBytes progBs m0) {w0 : BitVec 64}
    (hw0 : w0.toNat = loadLE (bytesToNats progBs) 0 8) :
    (w0 >>> 32).toNat = m0.fns.length := by
  have hnf := (validModBytes_props hv).2.2.2.2.1
  rw [BitVec.toNat_ushiftRight, hw0, ← hnf]
  have hdiv : Nat.shiftRight (loadLE (bytesToNats progBs) 0 8) 32 < u32Mod := by
    change loadLE (bytesToNats progBs) 0 8 >>> 32 < u32Mod
    rw [Nat.shiftRight_eq_div_pow]
    have h64 := loadLE_lt (bytesToNats progBs) 0 8
    dsimp only [u32Mod]; omega
  exact (Nat.mod_eq_of_lt hdiv).symm

private theorem wire_w1_fields {progBs : List UInt8} {m0 : FlatMod0}
    (hv : ValidModBytes progBs m0) {w1 : BitVec 64}
    (hw1 : w1.toNat = loadLE (bytesToNats progBs) 8 8) :
    (w1 &&& 0xFFFFFFFF).toNat = m0.outLen ∧ (w1 >>> 32).toNat = m0.maxDepth := by
  obtain ⟨_, _, _, _, _, hout, hmd, _, _, _, _⟩ := validModBytes_props hv
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_and, show (0xFFFFFFFF : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hw1]
    exact hout
  · rw [BitVec.toNat_ushiftRight, hw1, ← hmd]
    have hdiv : Nat.shiftRight (loadLE (bytesToNats progBs) 8 8) 32 < u32Mod := by
      change loadLE (bytesToNats progBs) 8 8 >>> 32 < u32Mod
      rw [Nat.shiftRight_eq_div_pow]
      have h64 := loadLE_lt (bytesToNats progBs) 8 8
      dsimp only [u32Mod]; omega
    exact (Nat.mod_eq_of_lt hdiv).symm

/-! ## 2. `jwa_finish`: Size Checks, 37-Instr Stub, & Linear Function Bodies -/

theorem jwa_finish_wp (Γ : Env)
    (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hStub : Γ.Has "jwa_emit_stub" jwaEmitStubSpec)
    (hFns : Γ.Has "jwa_emit_fns" jwaEmitFnsSpec) :
    ∀ xs m Q X, jwaFinishSpec xs m Q X → Func.wp Γ jwa_finish_body xs m Q X := by
  rintro ⟨modPtr, outPtr, outCap, workPtr, numFns, n, ⟨⟩⟩ m Q X
    ⟨progBs, outBs, fnTbl, insTbl, m0, R, hv, hnf, hfnTbl, hinsTbl, hnEq, houtL, hm, hPost⟩
  unfold Func.wp jwa_finish_body
  obtain ⟨hlenLt, hmod8, hge2, _, _, _, _, _, _, _, _⟩ := validModBytes_props hv
  have hfitMod : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  have hlen16 : 16 ≤ progBs.length := by omega
  have htw := validModBytes_totalWords hv
  c0_hfast_nogrp_nobound
  · refine hPost 1#64 outBs m ?_ rfl hm
    unfold WpFinishRel
    rw [ite_eq_right (fun hlt => by
      change 33554432 ≤ n.toNat at hc
      dsimp only [wpMaxInstrs, jitMaxInstrs] at hlt; omega)]
    rfl
  · have hlt : wpTotalArmInstrs m0 < wpMaxInstrs := by
      change ¬ 33554432 ≤ n.toNat at *
      dsimp only [wpMaxInstrs, jitMaxInstrs]; omega
    refine hPost 2#64 outBs m ?_ rfl hm
    unfold WpFinishRel
    rw [ite_eq_left hlt, ite_eq_right (fun hcap => by
      rw [show (4 : BitVec 64).toNat = 4 from rfl, hnEq,
        Nat.mod_eq_of_lt (by dsimp only [wpMaxInstrs, jitMaxInstrs] at hlt; omega)] at hc
      omega)]
    rfl
  · have hlt : wpTotalArmInstrs m0 < wpMaxInstrs := by
      change ¬ 33554432 ≤ n.toNat at *
      dsimp only [wpMaxInstrs, jitMaxInstrs]; omega
    have hcap : 4 * wpTotalArmInstrs m0 ≤ outCap.toNat := by
      rw [show (4 : BitVec 64).toNat = 4 from rfl, hnEq,
        Nat.mod_eq_of_lt (by dsimp only [wpMaxInstrs, jitMaxInstrs] at hlt; omega)] at hc
      omega
    have h37 : wpEntryStubLen ≤ wpTotalArmInstrs m0 := by
      simp only [wpTotalArmInstrs]; omega
    refine wp_call_load_le8 hLoad progBs _ modPtr 8 rfl (by decide) hfitMod (by omega)
      (by framecalc using hm) fun w1 hw1 => ?_
    obtain ⟨h1Lo, _⟩ := wire_w1_fields hv hw1
    c0_hfast_nogrp_nobound
    refine ⟨_, X, hStub _ m _ X ⟨outBs, [],
      Eq (progBs.At modPtr) ⋆ array64 workPtr fnTbl ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * m0.fns.length)) insTbl ⋆ R,
      ⟨by simp, by simp [wpWordsLE]⟩, rfl, ?_, ?_, ?_, fun outBs1 m1 hlen1 hout1 hm1 => ?_⟩,
      fun _ _ h => h, fun _ _ _ _ h => h⟩
    · simp only [wpRefStubWords, List.length_cons, List.length_nil, wpEntryStubLen] at h37 ⊢
      omega
    · rw [houtL]; exact Nat.le_of_lt outCap.isLt
    · dsimp only [Arg.val]; framecalc using hm
    dsimp only [Arg.val, List.nil_append] at hout1 hm1 ⊢
    rw [h1Lo] at hout1
    c0_hfast_nogrp_nobound
    have hptr : workPtr + numFns * 8 = workPtr + BitVec.ofNat 64 (8 * m0.fns.length) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, hnf, show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat]
      dsimp only [maxArenaLen] at hlenLt; omega
    refine ⟨_, X, hFns _ m1 _ X ⟨progBs, outBs1, wpRefStubWords m0.outLen, fnTbl, insTbl, m0, R,
      hv, hnf, hfnTbl, hinsTbl, hlt, hout1, by simp [wpRefStubWords], by omega,
      by rw [hlen1, houtL]; exact Nat.le_of_lt outCap.isLt,
      by dsimp only [Arg.val]; rw [hptr]; framecalc using hm1,
      fun outBs2 m2 hlen2 hout2 hm2 => ?_⟩,
      fun _ _ h => h, fun _ _ _ _ h => h⟩
    c0_hfast_nogrp_nobound
    refine hPost 0#64 outBs2 m2 ?_ (hlen2.trans hlen1)
      (by dsimp only [Arg.val] at hm2; rw [hptr] at hm2; framecalc using hm2)
    unfold WpFinishRel
    rw [ite_eq_left hlt, ite_eq_left hcap]
    exact ⟨rfl, hout2⟩

/-! ## 3. Top-Level Stage-T2 6-Arg `jitwpa64_emit` WP Proof -/

private theorem ws_split3 {ws : List (BitVec 64)} {a b : Nat} (h : a + b ≤ ws.length) :
    let s1 := ws.take a
    let s2 := (ws.drop a).take b
    let s3 := ws.drop (a + b)
    s1.length = a ∧ s2.length = b ∧ s1.length + s2.length + s3.length = ws.length ∧
      ws = s1 ++ (s2 ++ s3) := by
  dsimp only
  have h1 : (ws.take a).length = a := by simp; omega
  have h2 : ((ws.drop a).take b).length = b := by simp; omega
  have h3 : (ws.drop (a + b)).length = ws.length - (a + b) := by simp
  refine ⟨h1, h2, by omega, ?_⟩
  have hd : ws.drop a = (ws.drop a).take b ++ ws.drop (a + b) := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [← hd, List.take_append_drop]

private theorem array64_split3 (p : BitVec 64) {s1 s2 s3 : List (BitVec 64)} :
    array64 p (s1 ++ (s2 ++ s3)) =
      (array64 p s1 ⋆
       array64 (p + BitVec.ofNat 64 (8 * s1.length)) s2 ⋆
       array64 (p + BitVec.ofNat 64 (8 * s1.length) + BitVec.ofNat 64 (8 * s2.length)) s3) := by
  rw [array64_append, array64_append, sep_assoc]

private theorem addr_work_idx (p : BitVec 64) (i : Nat) :
    (Arg.var (t := i64) (p + BitVec.ofNat 64 i * 8, ()).fst).val = p + BitVec.ofNat 64 (8 * i) := by
  dsimp only [Arg.val]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
  rw [Nat.mul_comm, Nat.mul_mod_mod]

theorem jwa_set_meta_wp (Γ : Env) :
    ∀ xs m Q X, jwaSetMetaSpec xs m Q X → Func.wp Γ jwa_set_meta_body xs m Q X := by
  rintro ⟨workPtr, a0, a1, a2, a3, ⟨⟩⟩ m Q X ⟨ws, R, h4, hm, hQ⟩
  unfold Func.wp jwa_set_meta_body
  c0_hfast_nogrp_nobound
  refine wp_store_vm 0 (addr_work_idx workPtr 0) (by omega) hm fun m1 hm1 => ?_
  c0_hfast_nogrp_nobound
  refine wp_store_vm 1 (addr_work_idx workPtr 1) (by simp only [List.length_set]; omega)
    hm1 fun m2 hm2 => ?_
  c0_hfast_nogrp_nobound
  refine wp_store_vm 2 (addr_work_idx workPtr 2) (by simp only [List.length_set]; omega)
    hm2 fun m3 hm3 => ?_
  c0_hfast_nogrp_nobound
  refine wp_store_vm 3 (addr_work_idx workPtr 3) (by simp only [List.length_set]; omega)
    hm3 fun m4 hm4 => ?_
  c0_hfast_nogrp_nobound
  let ws' := (((ws.set 0 a0).set 1 a1).set 2 a2).set 3 a3
  refine hQ ws' m4 (by simp only [ws', List.length_set]) ?_
    (by dsimp only [Arg.val] at hm4; exact hm4)
  exact wpMetaOfWords_set4 ws h4 a0 a1 a2 a3

theorem jitwpa64_emit_wp (Γ : Env)
    (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hVal : Γ.Has "lqb0_validate_mod" lqb0ValidateModSpec)
    (hTbl : Γ.Has "jwa_build_tables" jwaBuildTablesSpec)
    (hFin : Γ.Has "jwa_finish" jwaFinishSpec)
    (hMeta : Γ.Has "jwa_set_meta" jwaSetMetaSpec) :
    ∀ xs m Q X, jitwpa64EmitSpec xs m Q X → Func.wp Γ jitwpa64_emit_body xs m Q X := by
  rintro ⟨modPtr, modLen, outPtr, outCap, workPtr, workCapBytes, ⟨⟩⟩ m Q X
    ⟨progBs, outBs, ws, R, hmodL, hlenLt, houtL, hws4, hcapB, hws64, hm, hPost⟩
  unfold Func.wp jitwpa64_emit_body
  have hww : (workCapBytes >>> 3).toNat = ws.length := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hcapB]; omega
  have hfitMod : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  c0_hfast_nogrp_nobound
  refine ⟨_, X, hVal _ m _ X ⟨progBs, Eq (outBs.At outPtr) ⋆ array64 workPtr ws ⋆ R, hmodL,
    by dsimp only [Arg.val]; exact sep_ac hm, ?_, ?_⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩
  · -- Valid module (`lqb0_validate_mod == 1`)
    intro m0 hv
    obtain ⟨_, hmod8, hge2, _, _, _, _, hnfPos, _, houtLe, hmdLe⟩ := validModBytes_props hv
    have htw := validModBytes_totalWords hv
    have htotLt := validModBytes_wpTotalArmInstrs_lt hv
    have htwEq : (modLen >>> 3).toNat = progBs.length / 8 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hmodL]
    c0_hfast_nogrp_nobound
    all_goals try (exfalso; revert hc; decide)
    -- Step `if (work_words < 4 || work_words < total_words)` short-circuit group
    refine wp_join_group
      (fun _ m' => m' = m ∧ ws.length < progBs.length / 8)
      (fun J _ m' hJ => ?_) (fun J hJ => ?_)
    · -- `WORK_TOO_SMALL` (`status = 3`)
      obtain ⟨rfl, hltTw⟩ := hJ
      rw [Blocks.get_here]
      have hnotReq : ¬ requiredWpWsWords progBs.length ≤ ws.length := by
        unfold requiredWpWsWords; omega
      c0_hfast_nogrp_nobound
      refine wp_join_group
        (fun _ m' => ∃ ws' : List (BitVec 64), ws'.length = ws.length ∧
          wpMetaOfWords ws' = ⟨0, 0, 0, false⟩ ∧
          (Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ array64 workPtr ws' ⋆ R) m')
        (fun J0 _ m' hJ0 => ?_) (fun J0 hJ0 => ?_)
      · obtain ⟨ws0, hlen0, hmeta0, hm0'⟩ := hJ0
        rw [Blocks.get_here]
        c0_hfast_nogrp_nobound
        refine hPost 3#64 outBs ws0 m' ?_ rfl hlen0 hm0'
        change JitWpEmitWorkRel progBs outCap.toNat ws.length emitStatusWorkTooSmall
          (wpMetaOfWords ws0) outBs
        unfold JitWpEmitWorkRel
        rw [ite_eq_right hnotReq]
        exact Or.inl ⟨rfl, hmeta0⟩
      · c0_hfast_nogrp_nobound
        · refine ⟨_, X, hMeta _ m' _ X ⟨ws, Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ R,
            hws4, by dsimp only [Arg.val]; exact sep_ac hm, fun ws0 m1 hlen0 hmeta0 hm1 => ?_⟩,
            fun _ _ h => h, fun _ _ _ _ h => h⟩
          c0_hfast_nogrp_nobound
          refine hJ0 () m1 ⟨ws0, hlen0, hmeta0, by dsimp only [Arg.val] at hm1; exact sep_ac hm1⟩
        · exfalso; change ¬ 4 ≤ (workCapBytes >>> 3).toNat at hc; omega
    · -- Branch on `work_words < 4 || work_words < total_words`
      c0_hfast_nogrp_nobound
      · exfalso; change (workCapBytes >>> 3).toNat < 4 at hc; omega
      · have hltTw : ws.length < progBs.length / 8 := by
          change (workCapBytes >>> 3).toNat < (modLen >>> 3).toNat at hc; omega
        exact hJ () m ⟨rfl, hltTw⟩
      · -- `4 ≤ work_words ∧ total_words ≤ work_words` (main linear emit path!)
        have hgeTw : progBs.length / 8 ≤ ws.length := by
          change ¬ (workCapBytes >>> 3).toNat < (modLen >>> 3).toNat at hc; omega
        have hReq : requiredWpWsWords progBs.length ≤ ws.length := by
          unfold requiredWpWsWords; omega
        have hsumLe : m0.fns.length + totalInstrs m0.fns ≤ ws.length := by omega
        have hlen16 : 16 ≤ progBs.length := by omega
        refine wp_call_load_le8 hLoad progBs (Eq (outBs.At outPtr) ⋆ array64 workPtr ws ⋆ R)
          modPtr 0 rfl (by decide) hfitMod (by omega) (sep_ac hm) fun w0 hw0 => ?_
        have hnf0 := wire_w0_numFns hv hw0
        c0_hfast_nogrp_nobound
        refine wp_call_load_le8 hLoad progBs (Eq (outBs.At outPtr) ⋆ array64 workPtr ws ⋆ R)
          modPtr 8 rfl (by decide) hfitMod (by omega) (sep_ac hm) fun w1 hw1 => ?_
        obtain ⟨hout1, hmd1⟩ := wire_w1_fields hv hw1
        c0_hfast_nogrp_nobound
        -- Split `ws` into `[fnTbl (num_fns) | insTbl (total_instrs) | tail]`
        obtain ⟨hs1L, hs2L, hsTotL, hwsEq⟩ := ws_split3 hsumLe
        let s1 := ws.take m0.fns.length
        let s2 := (ws.drop m0.fns.length).take (totalInstrs m0.fns)
        let s3 := ws.drop (m0.fns.length + totalInstrs m0.fns)
        have hmSplit : (Eq (progBs.At modPtr) ⋆
            array64 workPtr s1 ⋆
            array64 (workPtr + BitVec.ofNat 64 (8 * m0.fns.length)) s2 ⋆
            (array64 (workPtr + BitVec.ofNat 64 (8 * m0.fns.length) +
              BitVec.ofNat 64 (8 * totalInstrs m0.fns)) s3 ⋆
              Eq (outBs.At outPtr) ⋆ R)) m := by
          have hm' := hm
          rw [hwsEq, array64_split3, hs1L, hs2L] at hm'
          dsimp only [s1, s2, s3]
          exact sep_ac hm'
        have hptr : workPtr + (w0 >>> 32) * 8 = workPtr + BitVec.ofNat 64 (8 * m0.fns.length) := by
          congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, hnf0, show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat]
          dsimp only [maxArenaLen] at hlenLt; omega
        refine ⟨_, X, hTbl _ m _ X ⟨progBs, m0, s1, s2,
          array64 (workPtr + BitVec.ofNat 64 (8 * m0.fns.length) +
            BitVec.ofNat 64 (8 * totalInstrs m0.fns)) s3 ⋆ Eq (outBs.At outPtr) ⋆ R,
          hv, hnf0, hs1L, hs2L, by dsimp only [Arg.val]; rw [hptr]; exact hmSplit,
          fun fnTbl' insTbl' m1 hfnOk hinsOk hm1 => ?_⟩,
          fun _ _ h => h, fun _ _ _ _ h => h⟩
        dsimp only [Arg.val] at hm1
        rw [hptr] at hm1
        c0_hfast_nogrp_nobound
        refine ⟨_, X, hFin _ m1 _ X ⟨progBs, outBs, fnTbl', insTbl', m0,
          array64 (workPtr + BitVec.ofNat 64 (8 * m0.fns.length) +
            BitVec.ofNat 64 (8 * totalInstrs m0.fns)) s3 ⋆ R,
          hv, hnf0, hfnOk, hinsOk,
          by dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
          houtL, by dsimp only [Arg.val]; exact sep_ac hm1,
          fun rc outBs' m2 hFinRel hout'Len hm2 => ?_⟩,
          fun _ _ h => h, fun _ _ _ _ h => h⟩
        c0_hfast_nogrp_nobound
        have hwsMidLen : (fnTbl' ++ (insTbl' ++ s3)).length = ws.length := by
          simp only [s3, List.length_append, List.length_drop, hfnOk.1, hinsOk.1]
          omega
        have hm2Rejoin : (array64 workPtr (fnTbl' ++ (insTbl' ++ s3)) ⋆
            (Eq (progBs.At modPtr) ⋆ Eq (outBs'.At outPtr) ⋆ R)) m2 := by
          have hsp := array64_split3 workPtr (s1 := fnTbl') (s2 := insTbl') (s3 := s3)
          rw [hfnOk.1, hinsOk.1] at hsp
          dsimp only [Arg.val] at hm2
          have htmp : ((array64 workPtr fnTbl' ⋆
              array64 (workPtr + BitVec.ofNat 64 (8 * m0.fns.length)) insTbl' ⋆
              array64 (workPtr + BitVec.ofNat 64 (8 * m0.fns.length) +
                BitVec.ofNat 64 (8 * totalInstrs m0.fns)) s3) ⋆
              (Eq (progBs.At modPtr) ⋆ Eq (outBs'.At outPtr) ⋆ R)) m2 := sep_ac hm2
          rw [← hsp] at htmp
          exact htmp
        generalize fnTbl' ++ (insTbl' ++ s3) = wsMid at hwsMidLen hm2Rejoin
        clear hmSplit hm1 hm2
        refine ⟨_, X, hMeta _ m2 _ X ⟨wsMid,
          Eq (progBs.At modPtr) ⋆ Eq (outBs'.At outPtr) ⋆ R, by omega,
          by dsimp only [Arg.val]; exact hm2Rejoin, fun wsOut m3 hlenOut hmetaOut hm3 => ?_⟩,
          fun _ _ h => h, fun _ _ _ _ h => h⟩
        c0_hfast_nogrp_nobound
        refine hPost rc outBs' wsOut m3 ?_ hout'Len (hlenOut.trans hwsMidLen)
          (by dsimp only [Arg.val] at hm3; exact sep_ac hm3)
        have h0 : (BitVec.ofNat 64 (wpTotalArmInstrs m0) * 4).toNat = 4 * wpTotalArmInstrs m0 := by
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (4 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hmeta : wpMetaOfWords wsOut =
            ⟨4 * wpTotalArmInstrs m0, m0.outLen, m0.maxDepth, true⟩ := by
          rw [hmetaOut]; dsimp only [Arg.val]
          rw [h0, hout1, hmd1]
          rfl
        have hmr := jitWpEmitMetaRel_of_finishRel hv hFinRel
        rw [hmeta]
        unfold JitWpEmitWorkRel
        rw [ite_eq_left hReq]
        exact hmr
  · -- Invalid module (`lqb0_validate_mod == 0`, status = 4 = `INVALID_MOD`)
    intro hinv
    c0_hfast_nogrp_nobound
    · refine wp_join_group
        (fun _ m' => ∃ ws' : List (BitVec 64), ws'.length = ws.length ∧
          wpMetaOfWords ws' = ⟨0, 0, 0, false⟩ ∧
          (Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ array64 workPtr ws' ⋆ R) m')
        (fun J _ m' hJ => ?_) (fun J hJ => ?_)
      · obtain ⟨ws0, hlen0, hmeta0, hm0'⟩ := hJ
        rw [Blocks.get_here]
        c0_hfast_nogrp_nobound
        refine hPost 4#64 outBs ws0 m' ?_ rfl hlen0 hm0'
        change JitWpEmitWorkRel progBs outCap.toNat ws.length emitStatusInvalidMod
          (wpMetaOfWords ws0) outBs
        have hmr : JitWpEmitMetaRel progBs outCap.toNat emitStatusInvalidMod
            (wpMetaOfWords ws0) outBs := by
          rw [hmeta0]; exact jitWpEmitMetaRel_of_invalid hlenLt hinv
        unfold JitWpEmitWorkRel
        split
        · exact hmr
        · exact Or.inr hmr
      · c0_hfast_nogrp_nobound
        · refine ⟨_, X, hMeta _ m _ X ⟨ws, Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ R,
            hws4, by dsimp only [Arg.val]; exact sep_ac hm, fun ws0 m1 hlen0 hmeta0 hm1 => ?_⟩,
            fun _ _ h => h, fun _ _ _ _ h => h⟩
          c0_hfast_nogrp_nobound
          refine hJ () m1 ⟨ws0, hlen0, hmeta0, by dsimp only [Arg.val] at hm1; exact sep_ac hm1⟩
        · exfalso; change ¬ 4 ≤ (workCapBytes >>> 3).toNat at hc; omega
    · exact absurd rfl hc

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64
