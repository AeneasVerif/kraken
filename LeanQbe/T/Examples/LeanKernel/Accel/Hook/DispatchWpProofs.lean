/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCoreProofs
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateProofs
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Read-Only `Wp` Trigger & Proof-Gated Prepare `WP` Proofs (`Accel/Hook/DispatchWpProofs`)

Proves all `3` strictly read-only functions of `Hook/DispatchWp` against their `ProofGateSpec`
contracts (`0` `sorry`/`admit`/`native_decide`, `<= std3`, preserving `Eq m_ro` identically):
- `lk_ro_fill_wp_base_wp`
- `lk_ro_recognize_wp_trigger_wp` (both 4-arg `evalWpLqb0` and 5-arg `runSafeLqb0Wp`)
- `lk_hook_prepare_wp_ro_wp` (trigger + groundness + `RoExprClosedStd3` + `roVerifyEnvPinnedPure`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpProofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCoreProofs
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateProofs
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase

/-! ## 1. Pure & Callee Helpers -/

private theorem bv64_lit8 : (8 : BitVec 64) = 8#64 := rfl
private theorem bv64_lit16 : (16 : BitVec 64) = 16#64 := rfl
private theorem bv64_lit24 : (24 : BitVec 64) = 24#64 := rfl
private theorem bv64_lit32 : (32 : BitVec 64) = 32#64 := rfl
private theorem bv64_lit40 : (40 : BitVec 64) = 40#64 := rfl

private theorem roCell64_f1 {m_ro : Mem 64} {o v : BitVec 64}
    (h : RoCell64 m_ro (o + 16#64) v) : RoCell64 m_ro (o + 8#64 + 8#64) v := by
  rw [BitVec.add_assoc]; exact h

private theorem roRecognizeWpTriggerPure_props {ex : RoExprVal}
    {rslOpt evalOpt : Option RoNameVal} {tr : RoWpTrigVal}
    (h : roRecognizeWpTriggerPure ex rslOpt evalOpt = some tr) :
    exprDataIsGround ex.data = true ∧
    exprDataIsGround tr.proofExpr.data = true ∧
    (roExprNamesDepthOk ex → roExprNamesDepthOk tr.proofExpr) := by
  unfold roRecognizeWpTriggerPure at h
  cases hg : exprDataIsGround ex.data with
  | false => simp [hg] at h
  | true =>
    simp only [hg, ↓reduceIte] at h
    split at h
    · split at h
      · rename_i hcond
        cases Option.some.inj h
        exact ⟨rfl, hcond.2.2, fun hdep nm hnm => hdep nm (List.mem_append_right _ hnm)⟩
      · cases h
    · split at h
      · rename_i hcond
        cases Option.some.inj h
        exact ⟨rfl, hcond.2.2.2, fun hdep nm hnm => hdep nm (List.mem_append_right _ hnm)⟩
      · cases h
    · cases h

private theorem wp_call_wp_extract_nat_lit {Γ : Env}
    (h : Γ.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a outPtr : Arg Val i64} {e : RoExprVal} {old : BitVec 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (he : RoExpr m_ro a.val e) (hm : (Eq m_ro ⋆ cell64 outPtr.val old ⋆ F) m)
    (hkNat : ∀ (d : BitVec 64) (n : Nat) (natPtr : BitVec 64),
      e = .lit d (.natVal n) → RoNat m_ro natPtr n →
      ∀ m', (Eq m_ro ⋆ cell64 outPtr.val natPtr ⋆ F) m' → wp Γ Q X (k (1#32, ())) m')
    (hkFail : (∀ d n, e ≠ .lit d (.natVal n)) → wp Γ Q X (k (0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_extract_nat_lit" (as := [i64, i64]) (bs := [i32])
      (a, outPtr, ()) k) m := by
  cases e with
  | lit d lv =>
    rcases he with ⟨litPtr, ⟨eHdr, ene, eev, etag, _, hceH, _⟩, hce0, hlit⟩
    cases lv with
    | natVal n =>
      rcases hlit with ⟨lHdr, natPtr, lne, lev, ltag, hclH, hcl0, hnat⟩
      apply wp_call_of_spec; apply h
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨m_ro, eHdr, litPtr, lHdr, natPtr, old, F, ene, eev, lne, lev,
          hceH, hce0, hclH, hcl0, etag, ltag, hm, hkNat d n natPtr rfl hnat⟩))))))
    | strVal s =>
      rcases hlit with ⟨lHdr, strPtr, lne, lev, ltag, hclH, _, _⟩
      apply wp_call_of_spec; apply h
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨m_ro, eHdr, litPtr, lHdr, cell64 outPtr.val old ⋆ F, ene, eev, lne, lev,
          hceH, hce0, hclH, etag, by rw [ltag]; decide, by sep_ac hm,
          hkFail (fun _ _ h => by cases h)⟩))))))
  | bvar _ _ | fvar _ _ | mvar _ _ | sort _ _ | const _ _ _ | app _ _ _
  | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | mdata _ _ | proj _ _ _ _ =>
    obtain ⟨_, _, hdr, hne, hev, htag, _, hcH, _⟩ := pgExpr_hdr_props he
    obtain ⟨R', hR'⟩ := roCell64_lift hcH (by sep_ac hm : (Eq m_ro ⋆ (cell64 outPtr.val old ⋆ F)) m)
    apply wp_call_of_spec; apply h
    refine .inr (.inl ⟨hdr, R', hne, hev, hR', ?_, hkFail (fun _ _ h => by cases h)⟩)
    rw [htag]; simp [pgExprTag]

private theorem wp_call_wp_nat_to_u64 {Γ : Env}
    (h : Γ.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a outPtr : Arg Val i64} {n : Nat} {old : BitVec 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (ha : RoNat m_ro a.val n) (hm : (Eq m_ro ⋆ cell64 outPtr.val old ⋆ F) m)
    (hkOk : n < u64Mod → ∀ m', (Eq m_ro ⋆ cell64 outPtr.val (BitVec.ofNat 64 n) ⋆ F) m' →
      wp Γ Q X (k (1#32, ())) m')
    (hkBig : u64Mod ≤ n → wp Γ Q X (k (0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_nat_to_u64" (as := [i64, i64]) (bs := [i32]) (a, outPtr, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact .inr (.inr ⟨m_ro, n, old, F, ha, hm, hkOk, hkBig⟩)

private theorem wp_peel_wp_app {Γ : Env}
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {ePtr : BitVec 64} {ev : RoExprVal} {ok1 ok2}
    {k : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i32]}
    (he : RoExpr m_ro ePtr ev) (hm : (Eq m_ro ⋆ F) m) (hFail : Q (1#32, ()) m)
    (hk : ∀ d fnV argV fnP argP, ev = .app d fnV argV →
      RoExpr m_ro fnP fnV → RoExpr m_ro argP argV → wp Γ Q X (k (argP, ()) (fnP, ())) m) :
    wp Γ Q X
      (.call "lk_ro_is_ptr" (as := [i64]) (bs := [i32]) (Arg.var ePtr, ()) fun p1 =>
       .let_ (ts := [Ty.bool])
        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok1,
          args := (Arg.var p1.fst, Arg.imm 0, ()) } fun p2 =>
       .jnz (Arg.var p2.fst) (.ret (Arg.imm 1, ()))
       (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (Arg.var ePtr, ()) fun p3 =>
        .let_ (ts := [Ty.bool])
         { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool ok2,
           args := (Arg.var p3.fst, Arg.imm 5, ()) } fun p4 =>
        .jnz (Arg.var p4.fst) (.ret (Arg.imm 1, ()))
        (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
          (Arg.var ePtr, Arg.imm 1, ()) fun p5 =>
         .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
          (Arg.var ePtr, Arg.imm 0, ()) fun p6 =>
         k p5 p6))) m := by
  obtain ⟨_, _, hdr, hne, hev, htag, _, hcH, _⟩ := pgExpr_hdr_props he
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
  refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hm ?_; rw [htag]
  cases ev with
  | app d fnV argV =>
    rcases he with ⟨fnP, argP, _, hcfn, hcarg, hfn, harg⟩
    dsimp only [pgExprTag]
    refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (roCell64_f1 hcarg) hm ?_
    refine wp_call_ro_ctor_get hGet (by simpa using hcfn) hm ?_
    exact hk d fnV argV fnP argP rfl hfn harg
  | _ =>
    dsimp only [pgExprTag]
    exact wp_cmp_ne_jnz (fun _ => hFail) (fun h => by cases h)

/-! ## 2. `lk_ro_fill_wp_base_wp` -/

public section

theorem lk_ro_fill_wp_base_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hNatU64 : Γ.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec)
    (hGround : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hExtNat : Γ.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec) :
    ∀ xs m Q X, lkRoFillWpBaseSpec xs m Q X → Func.wp Γ lk_ro_fill_wp_base.body xs m Q X := by
  dsimp [lk_ro_fill_wp_base]
  rintro ⟨aProg, aInBuf, aScr, aProof, outPtr, ⟨⟩⟩ m Q X
    ⟨m_ro, eProg, eInBuf, eScr, eProof, tK, tP, tPr, tIn, tSc, tFu, tPf, R,
     hProg, hIn, hScr, hProof, hm, hQ⟩
  unfold Func.wp lk_ro_fill_wp_base_body; dsimp only
  have hFail : ∀ rc tPr' tIn' tSc' tPf' m', rc ≠ 0#32 →
      (Eq m_ro ⋆ triggerMem outPtr tK tP tPr' tIn' tSc' tFu tPf' ⋆ R) m' → Q (rc, ()) m' :=
    fun rc tPr' tIn' tSc' tPf' m' hne hm' =>
      hQ rc tPr' tIn' tSc' tPf' m' (fun h => absurd h hne) hm'
  unfold triggerMem at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_wp_extract_nat_lit hExtNat hProg
        (F := cell (t := i32) outPtr tK ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
          cell64 (outPtr + 16#64) tIn ⋆ cell64 (outPtr + 24#64) tSc ⋆
          cell64 (outPtr + 32#64) tFu ⋆ cell64 (outPtr + 40#64) tPf ⋆ R)
        (by dsimp only [Arg.val]; rw [bv64_lit8]; sep_ac hm) ?_ ?_
      · intro dP progNat progPtr heProg hProgNat m1 hm1
        dsimp only [Arg.val] at hm1; rw [bv64_lit8] at hm1
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_call_wp_extract_nat_lit hExtNat hIn
              (F := cell (t := i32) outPtr tK ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
                cell64 (outPtr + 8#64) progPtr ⋆ cell64 (outPtr + 24#64) tSc ⋆
                cell64 (outPtr + 32#64) tFu ⋆ cell64 (outPtr + 40#64) tPf ⋆ R)
              (by dsimp only [Arg.val]; rw [bv64_lit16]; sep_ac hm1) ?_ ?_
            · intro dI inBufNat inBufPtr heIn hInNat m2 hm2
              dsimp only [Arg.val] at hm2; rw [bv64_lit16] at hm2
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_call_wp_extract_nat_lit hExtNat hScr
                    (F := cell (t := i32) outPtr tK ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
                      cell64 (outPtr + 8#64) progPtr ⋆ cell64 (outPtr + 16#64) inBufPtr ⋆
                      cell64 (outPtr + 32#64) tFu ⋆ cell64 (outPtr + 40#64) tPf ⋆ R)
                    (by dsimp only [Arg.val]; rw [bv64_lit24]; sep_ac hm2) ?_ ?_
                  · intro dS scrLen scrNatPtr heScr hScrNat m3 hm3
                    dsimp only [Arg.val] at hm3; rw [bv64_lit24] at hm3
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i hm4
                        refine wp_call_wp_nat_to_u64 hNatU64 hScrNat
                          (F := cell (t := i32) outPtr tK ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
                            cell64 (outPtr + 8#64) progPtr ⋆ cell64 (outPtr + 16#64) inBufPtr ⋆
                            cell64 (outPtr + 32#64) tFu ⋆ cell64 (outPtr + 40#64) tPf ⋆ R)
                          (by dsimp only [Arg.val]; rw [bv64_lit24]; sep_ac hm4) ?_ ?_
                        · intro hScr64 m5 hm5
                          dsimp only [Arg.val] at hm5; rw [bv64_lit24] at hm5
                          have hScrToNat : (BitVec.ofNat 64 scrLen).toNat = scrLen := by
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hScr64]
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                rename_i hm6
                                exact hFail 4#32 0#64 0#64 0#64 tPf _ (by decide)
                                  (by unfold triggerMem; sep_ac hm6)
                            · ftactic =>
                                have hScrLe : scrLen ≤ maxArenaLen := by
                                  unfold maxArenaLen; bv_omega
                                obtain ⟨_, _, _, hpNe, hpEv, _⟩ := pgExpr_hdr_props hProof
                                apply wp_call_ro_is_ptr hIsPtr
                                simp only [Arg.val, bne_iff_ne.mpr hpNe, hpEv, beq_self_eq_true,
                                  Bool.and_self, ↓reduceIte]
                              fsteps_nogrp
                              ftactic =>
                                refine wp_call_pg_expr_is_ground hGround hProof
                                  (F := cell (t := i32) outPtr tK ⋆
                                    cell (t := i32) (outPtr + 4#64) tP ⋆
                                    cell64 (outPtr + 8#64) progPtr ⋆
                                    cell64 (outPtr + 16#64) inBufPtr ⋆
                                    cell64 (outPtr + 24#64) (BitVec.ofNat 64 scrLen) ⋆
                                    cell64 (outPtr + 32#64) tFu ⋆
                                    cell64 (outPtr + 40#64) tPf ⋆ R)
                                  (by sep_ac hm5) ?_
                                cases hgP : exprDataIsGround eProof.data with
                                | false =>
                                  sym =>
                                    fsteps
                                    tactic =>
                                      rename_i hm6
                                      exact hFail 2#32 0#64 0#64 0#64 tPf _ (by decide)
                                        (by unfold triggerMem; sep_ac hm6)
                                | true =>
                                  sym =>
                                    fsteps
                                    tactic =>
                                      rename_i hm6
                                      refine hQ 0#32 progPtr inBufPtr (BitVec.ofNat 64 scrLen)
                                        aProof _ (fun _ =>
                                          ⟨dP, dI, dS, progNat, inBufNat, scrLen, heProg, heIn,
                                           heScr, hScrLe, hgP, hProgNat, hInNat, hScrToNat, rfl⟩)
                                        (by unfold triggerMem; sep_ac hm6)
                        · intro _
                          sym =>
                            fsteps
                            tactic =>
                              rename_i hm5
                              exact hFail 4#32 0#64 0#64 0#64 tPf _ (by decide)
                                (by unfold triggerMem; sep_ac hm5)
                  · intro _
                    sym =>
                      fsteps
                      tactic =>
                        rename_i hm3
                        exact hFail 4#32 0#64 0#64 0#64 tPf _ (by decide)
                          (by unfold triggerMem; sep_ac hm3)
            · intro _
              sym =>
                fsteps
                tactic =>
                  rename_i hm2
                  exact hFail 4#32 0#64 0#64 tSc tPf _ (by decide)
                    (by unfold triggerMem; sep_ac hm2)
      · intro _
        sym =>
          fsteps
          tactic =>
            rename_i hm1
            exact hFail 4#32 0#64 tIn tSc tPf _ (by decide)
              (by unfold triggerMem; sep_ac hm1)

/-! ## 3. `lk_ro_recognize_wp_trigger_wp` & `lk_hook_prepare_wp_ro_wp` -/

theorem lk_ro_recognize_wp_trigger_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNatU64 : Γ.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec)
    (hNameEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec)
    (hGround : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hExtNat : Γ.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hFill : Γ.Has "lk_ro_fill_wp_base" lkRoFillWpBaseSpec) :
    ∀ xs m Q X, lkRoRecognizeWpTriggerSpec xs m Q X →
      Func.wp Γ lk_ro_recognize_wp_trigger.body xs m Q X := by
  dsimp [lk_ro_recognize_wp_trigger]
  rintro ⟨exprPtr, rslPtr, evalPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨m_ro, ex, rslOpt, evalOpt, tK, tP, tPr, tIn, tSc, tFu, tPf, R,
     hex, hrsl, heval, houtNe, hm, hQ⟩
  unfold Func.wp lk_ro_recognize_wp_trigger_body; dsimp only
  have hFail : ∀ rc tK' tPr' tIn' tSc' tFu' tPf' m', rc ≠ 0#32 →
      (Eq m_ro ⋆ triggerMem outPtr tK' tP tPr' tIn' tSc' tFu' tPf' ⋆ R) m' → Q (rc, ()) m' :=
    fun rc tK' tPr' tIn' tSc' tFu' tPf' m' hne hm' =>
      hQ rc tK' tPr' tIn' tSc' tFu' tPf' m' (fun h => absurd h hne) hm'
  unfold triggerMem at hm
  have hmS : (Eq m_ro ⋆ (cell (t := i32) outPtr tK ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
      cell64 (outPtr + 8#64) tPr ⋆ cell64 (outPtr + 16#64) tIn ⋆
      cell64 (outPtr + 24#64) tSc ⋆ cell64 (outPtr + 32#64) tFu ⋆
      cell64 (outPtr + 40#64) tPf ⋆ R)) m := by sep_ac hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1 m2 hm2 m3 hm3 m4 hm4 m5 hm5 m6 hm6
      have hTrig0 : (Eq m_ro ⋆ triggerMem outPtr 0#32 tP 0#64 0#64 0#64 0#64 0#64 ⋆ R) m6 := by
        unfold triggerMem; sep_ac hm6
      have hm6R : (Eq m_ro ⋆ (triggerMem outPtr 0#32 tP 0#64 0#64 0#64 0#64 0#64 ⋆ R)) m6 := by
        sep_ac hTrig0
      have hFail1 : Q (1#32, ()) m6 := hFail 1#32 _ _ _ _ _ _ _ (by decide) hTrig0
      obtain ⟨_, _, hdr0, hne0, hev0, htag0, _, hc0H, _⟩ := pgExpr_hdr_props hex
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hne0, hev0, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
      refine wp_call_ro_obj_tag_ptr hTag hne0 hev0 hc0H hm6R ?_; rw [htag0]
      cases ex with
      | app d0 e1Val aLastVal =>
        rcases hex with ⟨e1Ptr, aLastPtr, hh0, hce1, hcaLast, he1, haLast⟩
        have hex0 : RoExpr m_ro exprPtr (.app d0 e1Val aLastVal) :=
          ⟨e1Ptr, aLastPtr, hh0, hce1, hcaLast, he1, haLast⟩
        dsimp only [pgExprTag]
        refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
        refine wp_call_pg_expr_is_ground hGround hex0 hm6R ?_
        dsimp only [RoExprVal.data]
        by_cases hg0 : exprDataIsGround d0 = true
        · simp only [hg0, ↓reduceIte]
          refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
          refine wp_call_ro_ctor_get hGet (roCell64_f1 hcaLast) hm6R ?_
          refine wp_call_ro_ctor_get hGet (by simpa using hce1) hm6R ?_
          refine wp_peel_wp_app hIsPtr hTag hGet he1 hm6R hFail1
            fun d1 e2Val aM1Val e2Ptr aM1Ptr h1 he2 haM1 => ?_
          subst h1
          refine wp_peel_wp_app hIsPtr hTag hGet he2 hm6R hFail1
            fun d2 e3Val aM2Val e3Ptr aM2Ptr h2 he3 haM2 => ?_
          subst h2
          refine wp_peel_wp_app hIsPtr hTag hGet he3 hm6R hFail1
            fun d3 e4Val aM3Val e4Ptr aM3Ptr h3 he4 haM3 => ?_
          subst h3
          obtain ⟨_, _, hdr4, hne4, hev4, htag4, _, hc4H, _⟩ := pgExpr_hdr_props he4
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hne4, hev4, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
          refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
          refine wp_call_ro_obj_tag_ptr hTag hne4 hev4 hc4H hm6R ?_; rw [htag4]
          cases e4Val with
          | const dC hnm us =>
            rcases he4 with ⟨hnPtr, usPtr, _, hcHn, hcUs, hHn, hUs⟩
            dsimp only [pgExprTag]
            refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
            refine wp_call_ro_ctor_get hGet (roCell64_f1 hcUs) hm6R ?_
            cases us with
            | cons _ _ =>
              rcases hUs with ⟨_, _, _, _, hevU, _⟩
              have hne1 : usPtr ≠ 1#64 := fun h => by rw [h] at hevU; cases hevU
              exact wp_cmp_ne_jnz (fun _ => hFail1) (fun h => absurd h hne1)
            | nil =>
              have hu1 : usPtr = 1#64 := hUs; subst hu1
              refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
              cases evalOpt with
              | none =>
                have hev0' : evalPtr = 0#64 := heval; subst hev0'
                exact wp_cmp_eq_jnz (fun _ => hFail1) (fun h => absurd rfl h)
              | some evNm =>
                rcases heval with ⟨hevNe, hevRo, _⟩
                refine wp_cmp_eq_jnz (fun h => absurd h hevNe) (fun _ => ?_)
                refine wp_call_ro_ctor_get hGet (by simpa using hcHn) hm6R ?_
                refine wp_call_ro_name_eq hNameEq hHn hevRo hm6R ?_
                intro rE hrE _ hrE01; rcases hrE01 with rfl | rfl
                · exact wp_cmp_eq_jnz (fun _ => hFail1) (fun h => absurd rfl h)
                have hnmEq : hnm = evNm := hrE rfl; subst hnmEq
                refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
                apply wp_call_of_spec; apply hFill
                dsimp only [lkRoFillWpBaseSpec, vals, Arg.val]
                refine ⟨m_ro, aM3Val, aM2Val, aM1Val, aLastVal,
                  0#32, tP, 0#64, 0#64, 0#64, 0#64, 0#64, R, haM3, haM2, haM1, haLast, hTrig0, ?_⟩
                intro brc tPr' tIn' tSc' tPf' m1 hbrc hm1
                refine wp_cmp_ne_jnz (fun hne => hFail brc 0#32 tPr' tIn' tSc' 0#64 tPf' m1 hne hm1)
                  (fun hb0 => ?_)
                subst hb0
                obtain ⟨dP, dI, dS, progNat, inBufNat, scrLen, heP, heI, heS, hScrLe, hgP,
                  hProgN, hInN, hScrN, hPfEq⟩ := hbrc rfl
                subst heP; subst heI; subst heS; rw [hPfEq] at hm1
                unfold triggerMem at hm1
                sym =>
                  fsteps
                  tactic =>
                    rename_i hm2
                    refine hQ 0#32 3#32 tPr' tIn' tSc' 0#64 aLastPtr _ (fun _ => ?_)
                      (by unfold triggerMem; sep_ac hm2)
                    refine ⟨⟨3#32, progNat, inBufNat, scrLen, 0, aLastVal⟩, ?_,
                      rfl, hProgN, hInN, hScrN, rfl, haLast⟩
                    unfold roRecognizeWpTriggerPure
                    change (if exprDataIsGround d0 then _ else none) = _
                    simp [hg0, hScrLe, hgP]
          | app d4 hdVal aProgVal =>
            rcases he4 with ⟨hdPtr, aProgPtr, _, hcHd, hcProg, hHd, hProg⟩
            dsimp only [pgExprTag]
            refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
              wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h))
            refine wp_call_ro_ctor_get hGet (roCell64_f1 hcProg) hm6R ?_
            refine wp_call_ro_ctor_get hGet (by simpa using hcHd) hm6R ?_
            obtain ⟨_, _, hdrH, hneH, hevH, htagH, _, hcHH, _⟩ := pgExpr_hdr_props hHd
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hneH, hevH, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
            refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
            refine wp_call_ro_obj_tag_ptr hTag hneH hevH hcHH hm6R ?_; rw [htagH]
            cases hdVal with
            | const dC hnm us =>
              rcases hHd with ⟨hnPtr, usPtr, _, hcHn, hcUs, hHn, hUs⟩
              dsimp only [pgExprTag]
              refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
              refine wp_call_ro_ctor_get hGet (roCell64_f1 hcUs) hm6R ?_
              cases us with
              | cons _ _ =>
                rcases hUs with ⟨_, _, _, _, hevU, _⟩
                have hne1 : usPtr ≠ 1#64 := fun h => by rw [h] at hevU; cases hevU
                exact wp_cmp_ne_jnz (fun _ => hFail1) (fun h => absurd h hne1)
              | nil =>
                have hu1 : usPtr = 1#64 := hUs; subst hu1
                refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
                cases rslOpt with
                | none =>
                  have hr0 : rslPtr = 0#64 := hrsl; subst hr0
                  exact wp_cmp_eq_jnz (fun _ => hFail1) (fun h => absurd rfl h)
                | some rsNm =>
                  rcases hrsl with ⟨hrNe, hrRo, _⟩
                  refine wp_cmp_eq_jnz (fun h => absurd h hrNe) (fun _ => ?_)
                  refine wp_call_ro_ctor_get hGet (by simpa using hcHn) hm6R ?_
                  refine wp_call_ro_name_eq hNameEq hHn hrRo hm6R ?_
                  intro rR hrR _ hrR01; rcases hrR01 with rfl | rfl
                  · exact wp_cmp_eq_jnz (fun _ => hFail1) (fun h => absurd rfl h)
                  have hnmEq : hnm = rsNm := hrR rfl; subst hnmEq
                  refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
                  apply wp_call_of_spec; apply hFill
                  dsimp only [lkRoFillWpBaseSpec, vals, Arg.val]
                  refine ⟨m_ro, aProgVal, aM3Val, aM2Val, aLastVal,
                    0#32, tP, 0#64, 0#64, 0#64, 0#64, 0#64, R,
                    hProg, haM3, haM2, haLast, hTrig0, ?_⟩
                  intro brc tPr' tIn' tSc' tPf' m1 hbrc hm1
                  refine wp_cmp_ne_jnz
                    (fun hne => hFail brc 0#32 tPr' tIn' tSc' 0#64 tPf' m1 hne hm1)
                    (fun hb0 => ?_)
                  subst hb0
                  obtain ⟨dP, dI, dS, progNat, inBufNat, scrLen, heP, heI, heS, hScrLe, hgP,
                    hProgN, hInN, hScrN, hPfEq⟩ := hbrc rfl
                  subst heP; subst heI; subst heS; rw [hPfEq] at hm1
                  unfold triggerMem at hm1
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_call_wp_extract_nat_lit hExtNat haM1
                        (F := cell (t := i32) outPtr 0#32 ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
                          cell64 (outPtr + 8#64) tPr' ⋆ cell64 (outPtr + 16#64) tIn' ⋆
                          cell64 (outPtr + 24#64) tSc' ⋆ cell64 (outPtr + 40#64) aLastPtr ⋆ R)
                        (by dsimp only [Arg.val]; rw [bv64_lit32]; sep_ac hm1) ?_ ?_
                      · intro dFu fuel fuelNatPtr heFu hFuNat m2 hm2
                        dsimp only [Arg.val] at hm2; rw [bv64_lit32] at hm2
                        subst heFu
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i hm3
                            refine wp_call_wp_nat_to_u64 hNatU64 hFuNat
                              (F := cell (t := i32) outPtr 0#32 ⋆
                                cell (t := i32) (outPtr + 4#64) tP ⋆
                                cell64 (outPtr + 8#64) tPr' ⋆ cell64 (outPtr + 16#64) tIn' ⋆
                                cell64 (outPtr + 24#64) tSc' ⋆ cell64 (outPtr + 40#64) aLastPtr ⋆ R)
                              (by dsimp only [Arg.val]; rw [bv64_lit32]; sep_ac hm3) ?_ ?_
                            · intro hFu64 m4 hm4
                              dsimp only [Arg.val] at hm4; rw [bv64_lit32] at hm4
                              have hFuToNat : (BitVec.ofNat 64 fuel).toNat = fuel := by
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hFu64]
                              sym =>
                                fsteps
                                tactic =>
                                  rename_i hm5
                                  refine hQ 0#32 2#32 tPr' tIn' tSc' (BitVec.ofNat 64 fuel)
                                    aLastPtr _ (fun _ => ?_) (by unfold triggerMem; sep_ac hm5)
                                  refine ⟨⟨2#32, progNat, inBufNat, scrLen, fuel, aLastVal⟩, ?_,
                                    rfl, hProgN, hInN, hScrN, hFuToNat, haLast⟩
                                  unfold roRecognizeWpTriggerPure
                                  change (if exprDataIsGround d0 then _ else none) = _
                                  simp [hg0, hScrLe, hFu64, hgP]
                            · intro _
                              sym =>
                                fsteps
                                tactic =>
                                  rename_i hm4
                                  exact hFail 4#32 0#32 0#64 0#64 0#64 0#64 0#64 _ (by decide)
                                    (by unfold triggerMem; sep_ac hm4)
                      · intro _
                        sym =>
                          fsteps
                          tactic =>
                            rename_i hm2
                            exact hFail 4#32 0#32 0#64 0#64 0#64 0#64 0#64 _ (by decide)
                              (by unfold triggerMem; sep_ac hm2)
            | _ =>
              dsimp only [pgExprTag]
              exact wp_cmp_ne_jnz (fun _ => hFail1) (fun h => by cases h)
          | _ =>
            dsimp only [pgExprTag]
            exact wp_cmp_eq_jnz (fun h => by cases h)
              (fun _ => wp_cmp_eq_jnz (fun h => by cases h) (fun _ => hFail1))
        · simp only [hg0]
          exact wp_cmp_eq_jnz (fun _ => hFail 2#32 _ _ _ _ _ _ _ (by decide) hTrig0)
            (fun h => absurd rfl h)
      | _ =>
        dsimp only [pgExprTag]
        exact wp_cmp_ne_jnz (fun _ => hFail1) (fun h => by cases h)

theorem lk_hook_prepare_wp_ro_wp (Γ : Env)
    (hRec : Γ.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSpec)
    (hGate : Γ.Has "lk_ro_check_expr_std3" lkRoCheckExprStd3Spec)
    (hVerify : Γ.Has "lk_ro_verify_env_pinned" lkRoVerifyEnvPinnedSpec) :
    ∀ xs m Q X, lkHookPrepareWpRoSpec xs m Q X → Func.wp Γ lk_hook_prepare_wp_ro.body xs m Q X := by
  dsimp [lk_hook_prepare_wp_ro]
  rintro ⟨env, exprPtr, cfgPtr, pgPtr, trigPtr, ⟨⟩⟩ m Q X
    ⟨m_ro, pe, ex, rslOpt, evalOpt, pins,
     exprStk, exprCap, exprSp, visBuf, visCap, visLen, maxSteps, pairsPtr, capPairs, wlMaxSteps,
     stkWs, visWs, wlWs, tK, tP, tPr, tIn, tSc, tFu, tPf, R,
     hpe, hex, hexDep, hcfg, hpgNe, hwlNe, htrigNe, hsL, hs8, hvL, hv8, hwL, hw16, hm, hQ⟩
  unfold Func.wp lk_hook_prepare_wp_ro_body; dsimp only
  rcases hcfg with ⟨rslPtr, evalPtr, pinsPtr, hcfgNe, hcRsl, hcEval, hcPins, hcNumP,
    hrsl, heval, hpinsNe, hpins⟩
  have hmR : (Eq m_ro ⋆ (proofGateScratchMem pgPtr exprStk exprCap exprSp visBuf visCap visLen
      maxSteps pairsPtr capPairs wlMaxSteps stkWs visWs wlWs ⋆
      triggerMem trigPtr tK tP tPr tIn tSc tFu tPf ⋆ R)) m := by sep_ac hm
  sym =>
    fsteps_nogrp
    ftactic => refine wp_load_ro64 hcRsl hmR ?_
    fsteps_nogrp
    ftactic => refine wp_load_ro64 hcEval hmR ?_
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hRec
      dsimp only [lkRoRecognizeWpTriggerSpec, vals, Arg.val]
      refine ⟨m_ro, ex, rslOpt, evalOpt, tK, tP, tPr, tIn, tSc, tFu, tPf,
        (proofGateScratchMem pgPtr exprStk exprCap exprSp visBuf visCap visLen maxSteps
          pairsPtr capPairs wlMaxSteps stkWs visWs wlWs ⋆ R),
        hex, hrsl, heval, htrigNe, by sep_ac hm, ?_⟩
      intro rc tK' tPr' tIn' tSc' tFu' tPf' m1 hrc hm1
      by_cases hrcNe : rc ≠ 0#32
      · sym =>
          fsteps
          tactic =>
            exact hQ rc exprSp visLen stkWs visWs wlWs tK' tPr' tIn' tSc' tFu' tPf' m1
              rfl rfl rfl (fun h => absurd h hrcNe) (by sep_ac hm1)
      have hrc0 : rc = 0#32 := Classical.not_not.mp hrcNe
      subst hrc0
      obtain ⟨tr, htrEq, htKEq, hPrRo, hInRo, hScEq, hFuEq, hPfRo⟩ := hrc rfl
      obtain ⟨hgEx, hgPf, hdepImp⟩ := roRecognizeWpTriggerPure_props htrEq
      have hm1Pf : (cell64 (trigPtr + 40#64) tPf' ⋆
          (Eq m_ro ⋆ proofGateScratchMem pgPtr exprStk exprCap exprSp visBuf visCap visLen maxSteps
            pairsPtr capPairs wlMaxSteps stkWs visWs wlWs ⋆
            cell (t := i32) trigPtr tK' ⋆ cell (t := i32) (trigPtr + 4#64) tP ⋆
            cell64 (trigPtr + 8#64) tPr' ⋆ cell64 (trigPtr + 16#64) tIn' ⋆
            cell64 (trigPtr + 24#64) tSc' ⋆ cell64 (trigPtr + 32#64) tFu' ⋆ R)) m1 := by
        unfold triggerMem at hm1; sep_ac hm1
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hGate
          dsimp only [lkRoCheckExprStd3Spec, vals, Arg.val]
          refine ⟨m_ro, pe, tr.proofExpr, exprStk, exprCap, exprSp, visBuf, visCap, visLen,
            maxSteps, pairsPtr, capPairs, wlMaxSteps, stkWs, visWs, wlWs,
            (triggerMem trigPtr tK' tP tPr' tIn' tSc' tFu' tPf' ⋆ R),
            hpe, hPfRo, hdepImp hexDep, hpgNe, hsL, hs8, hvL, hv8, hwL, hw16, by sep_ac hm1, ?_⟩
          intro rG exprSp' visLen' stkWs' visWs' wlWs' m2 hsL' hvL' hwL' hrG01 hrG1 hm2
          rcases hrG01 with rfl | rfl
          · unfold triggerMem at hm2
            sym =>
              fsteps
              tactic =>
                rename_i m3 hm3
                exact hQ 8#32 exprSp' visLen' stkWs' visWs' wlWs' 0#32 tPr' tIn' tSc' tFu' tPf' m3
                  hsL' hvL' hwL' (fun h => by cases h) (by unfold triggerMem; sep_ac hm3)
          · have hClosed : RoExprClosedStd3 pe tr.proofExpr := (hrG1 rfl).2
            have hm2R : (Eq m_ro ⋆ (proofGateScratchMem pgPtr exprStk exprCap exprSp' visBuf visCap
                visLen' maxSteps pairsPtr capPairs wlMaxSteps stkWs' visWs' wlWs' ⋆
                triggerMem trigPtr tK' tP tPr' tIn' tSc' tFu' tPf' ⋆ R)) m2 := by sep_ac hm2
            sym =>
              fsteps_nogrp
              ftactic => refine wp_load_ro64 hcPins hm2R ?_
              fsteps_nogrp
              ftactic => refine wp_load_ro64 hcNumP hm2R ?_
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hVerify
                dsimp only [lkRoVerifyEnvPinnedSpec, vals, Arg.val]
                have hm2Wl : (Eq m_ro ⋆ worklistMem (pgPtr + 56#64) pairsPtr capPairs wlMaxSteps
                    wlWs' ⋆ (proofGateScratchHdrMem pgPtr exprStk exprCap exprSp' visBuf visCap
                      visLen' maxSteps ⋆ array64 exprStk stkWs' ⋆ array64 visBuf visWs' ⋆
                      triggerMem trigPtr tK' tP tPr' tIn' tSc' tFu' tPf' ⋆ R)) m2 := by
                  unfold proofGateScratchMem at hm2; sep_ac hm2
                refine ⟨m_ro, pe.base, pins, pairsPtr, capPairs, wlMaxSteps, wlWs',
                  (proofGateScratchHdrMem pgPtr exprStk exprCap exprSp' visBuf visCap visLen'
                    maxSteps ⋆ array64 exprStk stkWs' ⋆ array64 visBuf visWs' ⋆
                    triggerMem trigPtr tK' tP tPr' tIn' tSc' tFu' tPf' ⋆ R),
                  hpe.1, hpins,
                  by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hpins.1; omega)],
                  hpinsNe, hwlNe, by omega, hw16, hm2Wl, ?_⟩
                intro ok wlWs'' m3 hwL'' hok hok01 hm3
                have hm3' : (Eq m_ro ⋆ proofGateScratchMem pgPtr exprStk exprCap exprSp' visBuf
                    visCap visLen' maxSteps pairsPtr capPairs wlMaxSteps stkWs' visWs' wlWs'' ⋆
                    triggerMem trigPtr tK' tP tPr' tIn' tSc' tFu' tPf' ⋆ R) m3 := by
                  unfold proofGateScratchMem; sep_ac hm3
                rcases hok01 with rfl | rfl
                · unfold triggerMem at hm3'
                  sym =>
                    fsteps
                    tactic =>
                      rename_i m4 hm4
                      exact hQ 3#32 exprSp' visLen' stkWs' visWs' wlWs'' 0#32 tPr' tIn' tSc' tFu'
                        tPf' m4 hsL' hvL' (hwL''.trans hwL') (fun h => by cases h)
                        (by unfold triggerMem; sep_ac hm4)
                · sym =>
                    fsteps
                    tactic =>
                      exact hQ 0#32 exprSp' visLen' stkWs' visWs' wlWs'' tK' tPr' tIn' tSc' tFu'
                        tPf' m3 hsL' hvL' (hwL''.trans hwL')
                        (fun _ => ⟨hok rfl, tr, htrEq, hgEx, hgPf, hClosed, htKEq, hPrRo, hInRo,
                          hScEq, hFuEq, hPfRo⟩) hm3'

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpProofs
