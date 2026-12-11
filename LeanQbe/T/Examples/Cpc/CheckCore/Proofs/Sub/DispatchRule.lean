/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Unified CheckCore Rule Dispatcher WP Proof (`Cpc.CheckCore.Proofs.Sub.DispatchRule`)

Extracted from `LiaReplay.lean` (keeping `LiaReplay.lean` well below `2,500` LOC) and extended
with the `0x00B0..0x00B3` Theory-of-Arrays dispatch arm (`cpc_check_array`) under
`CPC_MODE_ALLOW_SUB_EXT` (`<= std3`, `set_option framecalc.check true`, `0` `maxHeartbeats`
overrides).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Replay LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

private theorem wp_jnz_err {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {cond : Arg Val .bool} {rv : Arg Val i64} {eF : Expr Val Cont [i64]} (herr : Q (rv.val, ()) m)
    (hf : cond.val = false → wp Γ Q X eF m) : wp Γ Q X (.jnz cond (.ret (rv, ())) eF) m :=
  wp_jnz_split' (fun _ => by rw [wp_ret]; exact herr) hf

private theorem cpcWorkAt_eq_loc (workPtr : BitVec 64) (wl : WorkLayout) (remScr : Nat)
    (ws : CpcWork) :
    CpcWork.At workPtr wl remScr ws =
      (bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr) := by
  funext m; apply propext
  dsimp only [CpcWork.At, Ws.Schema.At, Ws.At, Ws.Schema.toSetLens, SetLens.toStateLens,
    cpcWorkSchema, List.map, Ws.sepL, Ws.Store.get, CpcWork.state, CpcWork.fact,
    CpcWork.scope, CpcWork.mark]
  constructor <;> intro hm <;> framecalc using hm

private theorem cpcWork_state_sep {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {rem : Nat}
    {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl rem ws ⋆ F) m) :
    ∃ R : Mem 64 → Prop, (bytes workPtr ws.state.toBytes ⋆ R) m := by
  rw [cpcWorkAt_eq_loc] at hm; exact ⟨_, by framecalc using hm⟩

public theorem cpc_dispatch_rule_wp (Γ : Env)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hPrems : Γ.Has "cpc_check_step_prems" cpcCheckStepPremsSpec)
    (hTseitin : Γ.Has "cpc_check_tseitin" cpcCheckTseitinSpec)
    (hSubDisp : Γ.Has "cpc_check_sub_dispatch" cpcCheckSubDispatchSpec)
    (hDtQuant : Γ.Has "cpc_check_dt_quant" cpcCheckDtQuantSpec)
    (hArray : Γ.Has "cpc_check_array" cpcCheckArraySpec) :
    ∀ xs m Q X, cpcDispatchRuleModeSpec RawCheckCoreRuleOk xs m Q X →
      Func.wp Γ cpc_dispatch_rule_body xs m Q X := by
  rintro ⟨workPtr, stepBase, pos, stepIdx, modeFlags, ⟨⟩⟩ m Q X
    ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, ws, s, F,
     hctx, hworkFit, hwlLe, hstepBase, hstepLt, hsAt, hloopInv, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 m (Or.inl rfl) (fun _ => hm) (fun h => absurd h (by decide))
  have hinv := rawDagCtx_inv hctx; have hdag := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    have ht := hdagC.2.2.2.2; rw [← hinv.2.2.1, ← hinv.2.2.2.1] at ht
    exact Nat.lt_trans ht (by decide)
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  rcases hloopInv with ⟨_, _, hstEq, hfactLen, hscopeLen, hmarkLen, _, hfactBnd, _, hposEnc, hwalk⟩
  have hstepLtA : stepIdx.toNat < c.steps.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hstepLt
  have hsEq : c.steps[stepIdx.toNat]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx.toNat = s :: c.steps.toList.drop (stepIdx.toNat + 1) :=
    by
      have hltL : stepIdx.toNat < c.steps.toList.length := by simpa using hstepLtA
      simpa [hsEq, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEncCons with
    ⟨_, _, hsPremSz, _, _, hstepBnd, hnextLe, hhdrMatch, hpremAt, _, _⟩
  have hswLt : c.header.stepWords.toNat < 2 ^ 32 := c.header.stepWords.toBitVec.isLt
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with
    ⟨_, _, hflagsIff, hconclW, hnPremW, _⟩
  have hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat := by rw [hnPremW]; rfl
  have hshAddr : stepBase + (pos <<< (OfNat.ofNat 2 : Nat)) =
      certPtr + BitVec.ofNat 64 (stepOff + 4 * pos.toNat) := by
    rw [hstepBase, show pos <<< (OfNat.ofNat 2 : Nat) = pos <<< 2#64 from rfl,
      bv64_shl2_eq (by omega), ptr_add_ofNat_assoc]
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  have hmCertOnly : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat) (by omega) (by omega) hmCertOnly
  obtain ⟨Rst, hmSt⟩ := cpcWork_state_sep hm
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstFact : ws.state.fact_off = BitVec.ofNat 64 wl.factOff := by rw [hstEq]; rfl
  have hstTotN : ws.state.total_nodes.toNat = p.header.nNodes.toNat + c.header.nNodesX.toNat := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32]
  unfold Func.wp cpc_dispatch_rule_body; c0_hstraight
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0_hstraight
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0_hstraight
  refine wp_load_bytes_off 4 rfl (by decide) hmSh (congrArg (· + 4#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  c0_hstraight
  refine wp_load_state_u32 108 hmSt (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_total_nodes ?_; c0_hstraight
  refine wp_jnz_err herr0 fun hconclB => ?_
  have hconclLt : sh.concl.toNat < p.header.nNodes.toNat + c.header.nNodesX.toNat := by
    rw [← hstTotN]; dsimp only [Arg.val] at hconclB; simpa [BitVec.ule] using hconclB
  have hconclRaw : sh.concl.toNat < rawNodeBound true in0 cert := by
    unfold rawNodeBound; simp only [↓reduceIte, ← hinv.2.2.1, ← hinv.2.2.2.1]; exact hconclLt
  have hconclAll : sh.concl.toNat < allNodes.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; dsimp [DagView.nNodes]
    rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hconclLt
  have hconclSid : (rawNodeRec in0 cert sh.concl.toNat).sort_id.toNat <
      rawSortBound true in0 cert :=
    (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 sh.concl.toNat hconclAll).1
  refine wp_load_state_0 hmSt rfl ?_; c0_hstraight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  c0_hstraight
  refine wp_load_bytes_off 4 rfl (by decide) hmSh (congrArg (· + 4#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  rw [hstIn0, hstCert]; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆
      (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m := by
    unfold cpcBufs; simp only [↓reduceIte]; exact sep_cast hm (by ac_rfl)
  refine ⟨true, in0, cert, _, hdag, hconclRaw, hconclSid, hmBufs, ?_⟩
  c0_hstraight; refine wp_jnz_err herr0 fun _ => ?_
  refine wp_load_bytes_off 8 rfl (by decide) hmSh (congrArg (· + 8#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  c0_hstraight
  refine wp_load_state_u64 48 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_fact_off ?_
  c0_hstraight; rw [hstFact]
  have hfactBaseFit : (workPtr + BitVec.ofNat 64 wl.factOff).toNat + 4 * ws.fact.length < 2 ^ 64 :=
    by
      dsimp only [wl] at hwp hwlLe hfactLen ⊢
      rcases hwp with ⟨_, _, _, _, _, _, _, _, _, _, _, hscrLeTot, _⟩
      rw [hfactLen, bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
        bv64_ofNat_toNat_of_lt (by omega)]; omega
  have hstepLeFact : stepIdx.toNat ≤ ws.fact.length := by
    rw [hfactLen]; exact Nat.le_trans (Nat.le_of_lt hstepLt) hwp.2.2.2.2.1
  have hnPremMax : sh.n_prem.toNat < noneId.toNat := by
    simpa [noneId] using show sh.n_prem.toNat < 4294967295 by omega
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPrems
  have hmPrems : (bytes certPtr cert ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff)
      ws.fact ⋆ (bytes in0Ptr in0 ⋆ bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region (workPtr + BitVec.ofNat 64 wl.scratchOff) (workLen.toNat - wl.scratchOff) ⋆ F)) m :=
    sep_cast hm (by dsimp only [wl]; rw [cpcWorkAt_eq_loc]; ac_rfl)
  refine ⟨certPtr, cert, stepOff / 4, ws.fact, _,
    by rw [hstepBase]; have := (certLayout_bounds hdagC.1).2.2.2.2.2.2.2.2.1
       rw [← hinv.2.2.2.1] at this; congr 1; congr 1; omega,
    hcertFit, hfactBaseFit, hnPremMax, hstepLeFact,
    by rw [hnPremEq]; change 4 * (stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat) ≤ _; omega,
    hmPrems, fun rPrem hrPrem01 hrPremOk => ?_⟩
  c0_hstraight; refine wp_jnz_err herr0 fun hrPrem1 => ?_
  have hpremsRaw := hrPremOk (by
    rcases hrPrem01 with rfl | rfl
    · dsimp only [Arg.val] at hrPrem1; simp at hrPrem1
    · rfl)
  rcases rawResolvePrems?_of_premsOkB (premsOkB_of_raw hsPremSz hnPremW hpremAt hpremsRaw) with
    ⟨premTerms₀, hres₀⟩
  have hact : RawStepRuleActiveCtx (ModeWf modeFlags) in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx.toNat pos.toNat ws s premTerms₀ :=
    ⟨hctx, hworkFit, hwlLe, hstEq, hfactLen, hscopeLen, hmarkLen, hfactBnd, hstepLt, hsAt,
      hposEnc, hwalk, by rw [hconclW]; exact hconclLt, hres₀⟩
  -- 1. Tseitin range `0x0040..0x0054`
  refine wp_join0_same True (fun _ _ => ?_) (fun _ hJafterTs => ?_)
  · dsimp only [Blocks.get_here]
    -- 2. SubDispatch range `0x0081..0x0088`
    refine wp_join0_same True (fun _ _ => ?_) (fun _ hJafterSub => ?_)
    · dsimp only [Blocks.get_here]
      -- 3. `CPC_MODE_ALLOW_DT_QUANT` (`0x00C0..0x00C2` / `0x00D0..0x00D8 \ {0x00D5}`)
      refine wp_join0_same True (fun _ _ => ?_) (fun _ hJafterDt => ?_)
      · dsimp only [Blocks.get_here]
        -- 4. `CPC_MODE_ALLOW_SUB_EXT` Theory of Arrays (`0x00B0..0x00B3`)
        refine wp_join0_same True
          (fun _ _ => by dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound; exact herr0)
          (fun _ hJno => ?_)
        c0_hstraight
        refine wp_jnz_split' (fun hsubModeB => ?_)
          (fun _ => by c0_hfast_nogrp_nobound; exact hJno trivial)
        have hsubMode : modeAllowSubExt modeFlags = true := by
          dsimp only [Arg.val] at hsubModeB; exact hsubModeB
        c0_hstraight
        refine wp_jnz_split' (fun _ => ?_)
          (fun _ => by c0_hfast_nogrp_nobound; exact hJno trivial)
        c0_hstraight
        refine wp_jnz_split' (fun _ => ?_)
          (fun _ => by c0_hfast_nogrp_nobound; exact hJno trivial)
        c0_hstraight; refine wp_jnz_err herr0 fun hfl0B => ?_
        have hfl0 : s.header.flags = stepFlagNone :=
          hflagsIff.mp (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hfl0B; exact hfl0B))
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hArray
        exact ⟨ModeWf modeFlags, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
          allSorts, allSyms, allNodes, stepIdx.toNat, ws, s, premTerms₀, F,
          hstepBase, hact, hm, fun r hr01 hok => by
            c0_hfast_nogrp_nobound
            refine hQ r m hr01 (fun _ => hm) fun h1 => ⟨hm, fun _ premTerms _ _ _ _ _ hres => ?_⟩
            rw [hres₀] at hres; cases Option.some.inj hres
            exact Or.inr (Or.inr (Or.inr ⟨hsubMode, hfl0, hok h1⟩))⟩
      · c0_hstraight
        refine wp_jnz_split' (fun hdtModeB => ?_)
          (fun _ => by c0_hfast_nogrp_nobound; exact hJafterDt trivial)
        have hdtMode : modeAllowDtQuant modeFlags = true := by
          dsimp only [Arg.val] at hdtModeB; exact hdtModeB
        have hmodeEq : ModeWf modeFlags = .fullDtQuant := by
          unfold ModeWf; unfold modeAllowDtQuant at hdtMode; simp [hdtMode]
        refine wp_join0_same True
          (fun _ _ => by
            dsimp only [Blocks.get_here]; c0_hstraight
            refine wp_jnz_err herr0 fun hfl0B => ?_
            have hfl0 : s.header.flags = stepFlagNone :=
              hflagsIff.mp (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hfl0B; exact hfl0B))
            apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDtQuant
            refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
              allSorts, allSyms, allNodes, stepIdx.toNat, ws, s, premTerms₀, F,
              hstepBase, hmodeEq ▸ hact, hm, fun r m' hr01 hm' hok => by
                c0_hfast_nogrp_nobound
                refine hQ r m' hr01 (fun _ => hm') fun h1 =>
                  ⟨hm', fun _ premTerms _ _ _ _ _ hres => ?_⟩
                rw [hres₀] at hres; cases Option.some.inj hres
                exact Or.inr (Or.inr (Or.inl ⟨hdtMode, hfl0, hok h1⟩))⟩)
          (fun _ hJdt => ?_)
        refine wp_join0_same True
          (fun _ _ => by
            dsimp only [Blocks.get_here]; c0_hstraight
            refine wp_jnz_split' (fun _ => ?_)
              (fun _ => by c0_hfast_nogrp_nobound; exact hJafterDt trivial)
            c0_hstraight
            refine wp_jnz_split' (fun _ => ?_)
              (fun _ => by c0_hfast_nogrp_nobound; exact hJafterDt trivial)
            c0_hstraight
            refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hJdt trivial)
              (fun _ => by c0_hfast_nogrp_nobound; exact hJafterDt trivial))
          (fun _ hJ208 => ?_)
        c0_hstraight
        refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hJ208 trivial)
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hJdt trivial)
          (fun _ => by c0_hfast_nogrp_nobound; exact hJ208 trivial)
    · c0_hstraight
      refine wp_jnz_split' (fun _ => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJafterSub trivial)
      c0_hstraight
      refine wp_jnz_split' (fun _ => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJafterSub trivial)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSubDisp
      exact ⟨ModeWf modeFlags, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, stepIdx.toNat, ws, s, premTerms₀, F,
        hstepBase, hact, hm, fun r m' hr01 hm' hok => by
          c0_hfast_nogrp_nobound
          refine hQ r m' hr01 (fun _ => hm') fun h1 => ⟨hm', fun _ premTerms _ _ _ _ _ hres => ?_⟩
          rw [hres₀] at hres; cases Option.some.inj hres
          exact Or.inr (Or.inl (hok h1))⟩
  · c0_hstraight
    refine wp_jnz_split' (fun _ => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJafterTs trivial)
    c0_hstraight
    refine wp_jnz_split' (fun _ => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJafterTs trivial)
    c0_hstraight; refine wp_jnz_err herr0 fun hfl0B => ?_
    have hfl0 : s.header.flags = stepFlagNone :=
      hflagsIff.mp (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hfl0B; exact hfl0B))
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hTseitin
    exact ⟨ModeWf modeFlags, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, stepIdx.toNat, ws, s, premTerms₀, F,
      hstepBase, hact, hm, fun r hr01 hok => by
        c0_hfast_nogrp_nobound
        refine hQ r m hr01 (fun _ => hm) fun h1 => ⟨hm, fun _ premTerms _ _ _ _ _ hres => ?_⟩
        rw [hres₀] at hres; cases Option.some.inj hres
        exact Or.inl ⟨hfl0, hok h1⟩⟩

#assert_std3 cpc_dispatch_rule_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
