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
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Native.Std3Guard

/-!
# Unified CheckCore Rule Dispatcher WP Proof (`Cpc.CheckCore.Proofs.Sub.DispatchRule`)

Extracted from `LiaReplay.lean` (keeping `LiaReplay.lean` well below `2,500` LOC) and extended
with the `0x00B0..0x00B3` Theory-of-Arrays dispatch arm (`cpc_check_array`) under
`CPC_MODE_ALLOW_SUB_EXT` (`<= std3`, `set_option framecalc.check true`).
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
open scoped LeanQbe.T.FC CpcWpKit

private theorem wp_ld_sh0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {sh : CpcStepHdr} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes p sh.toBytes ⋆ R) m) (ha : a.val = p)
    (hk : wp Γ Q X (k sh.opc_flags) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_zero rfl (by decide) hm ha (by rw [sh.toBytes_length]; decide)
    (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags hk

private theorem wp_ld_sh_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {p : BitVec 64} {sh : CpcStepHdr} {v : BitVec 32} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes p sh.toBytes ⋆ R) m)
    (ha : a.val = p + BitVec.ofNat 64 off) (ho : off + 4 ≤ 16)
    (hsl : (sh.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off off rfl (by decide) hm ha (by rw [sh.toBytes_length]; exact ho)
    (by rw [sh.toBytes_length]; decide) hsl hk

private theorem fact_base_fit {workPtr workLen : BitVec 64} {nNodes : Nat} {ch : CertHeader}
    {factLen : Nat} (htot : nNodes + ch.nNodesX.toNat < 2 ^ 32)
    (hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hwlLe : (computeWorkLayout nNodes ch).totalBytes ≤ workLen.toNat)
    (hfactLen : factLen = cpcFactCap (computeWorkLayout nNodes ch)) :
    (workPtr + BitVec.ofNat 64 (computeWorkLayout nNodes ch).factOff).toNat + 4 * factLen <
      2 ^ 64 := by
  rcases workLayout_props nNodes ch htot with
    ⟨_, hfLeSc, _, h4fc, _, hmkEq, hmkLeScr, _, _, _, _, hscrLeTot, _⟩
  have hscLe : (computeWorkLayout nNodes ch).scopeOff ≤ workLen.toNat :=
    Nat.le_trans (hmkEq ▸ Nat.le_add_right _ _)
      (Nat.le_trans hmkLeScr (Nat.le_trans hscrLeTot hwlLe))
  have hfFit : workPtr.toNat + (computeWorkLayout nNodes ch).factOff < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans hfLeSc hscLe) _) hworkFit
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfFit),
    Nat.mod_eq_of_lt hfFit, Nat.add_assoc, hfactLen, h4fc, Nat.add_sub_of_le hfLeSc]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hscLe _) hworkFit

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
  rcases rawDagCtx_inv hctx with
    ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _, hnSteps, _, _, _, _, haSz, _, hnodeP⟩
  have hdag := hctx.1; have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    have ht := hdagC.2.2.2.2; rw [← hpHdr, ← hcHdr] at ht; exact Nat.lt_trans ht (by decide)
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  rcases hloopInv with ⟨_, _, hstEq, hfactLen, hscopeLen, hmarkLen, _, hfactBnd, _, hposEnc, hwalk⟩
  have hws := cpc_workScratch_setup hctx hwlLe hstEq; dsimp only at hws
  have hstepLtA : stepIdx.toNat < c.steps.size := hnSteps ▸ hstepLt
  have hsEq : c.steps[stepIdx.toNat]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop :
      c.steps.toList.drop stepIdx.toNat = s :: c.steps.toList.drop (stepIdx.toNat + 1) := by
    have hltL : stepIdx.toNat < c.steps.toList.length := Array.length_toList.symm ▸ hstepLtA
    simpa [hsEq, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEncCons with
    ⟨_, _, hsPremSz, _, hstep4, hstepBnd, hnextLe, hhdrMatch, hpremAt, _, _⟩
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with ⟨_, _, hflagsIff, hconclW, hnPremW, _⟩
  have hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat := by rw [hnPremW]; rfl
  have hshEnd : stepOff + 4 * pos.toNat + 16 ≤ cert.length := by
    rw [Nat.add_assoc, show 4 * pos.toNat + 16 = 4 * (pos.toNat + 4) by rw [Nat.mul_add]]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hnextLe)) _)
      hstepBnd
  have h4posLt : 4 * pos.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
      (Nat.le_trans hshEnd (Nat.le_add_left _ _))) hcertFit
  have hshAddr : stepBase + (pos <<< (OfNat.ofNat 2 : Nat)) =
      certPtr + BitVec.ofNat 64 (stepOff + 4 * pos.toNat) := by
    rw [hstepBase, show pos <<< (OfNat.ofNat 2 : Nat) = pos <<< 2#64 from rfl,
      bv64_shl2_eq h4posLt, ptr_add_ofNat_assoc]
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat) hshEnd
    (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit))
    (by fperm hm : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m)
  obtain ⟨Rst, hmSt⟩ := cpcWork_focus_state hm
  dsimp only [Func.wp, cpc_dispatch_rule_body]; fsteps_straight
  refine wp_ld_sh0 hmSh hshAddr ?_; fsteps_straight
  refine wp_ld_sh0 hmSh hshAddr ?_; fsteps_straight
  refine wp_ld_sh_off 4 hmSh (congrArg (· + 4#64) hshAddr) (by decide) sh.slice_concl ?_
  fsteps_straight
  refine wp_load_state_u32 108 hmSt (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_total_nodes ?_
  fguard_ok herr0 => hconclB
  have hconclSz : sh.concl.toNat < p.nodes.size + c.nodesX.size := by
    rwa [← hws.2.2.2.2.2.2.1]
  have hconclLt : sh.concl.toNat < p.header.nNodes.toNat + c.header.nNodesX.toNat := by
    rwa [hnP, hnC] at hconclSz
  have hconclRaw : sh.concl.toNat < rawNodeBound true in0 cert :=
    (cpc_rawDagCtx_node_lookup hctx hconclSz).1
  have hconclSid : (rawNodeRec in0 cert sh.concl.toNat).sort_id.toNat <
      rawSortBound true in0 cert := (hnodeP sh.concl.toNat (haSz.symm ▸ hconclSz)).1
  refine wp_load_state_0 hmSt rfl ?_; fsteps_straight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  fsteps_straight
  refine wp_ld_sh_off 4 hmSh (congrArg (· + 4#64) hshAddr) (by decide) sh.slice_concl ?_
  rw [hws.2.1, hws.2.2.1]; c0_hcall hNodeSp
  refine ⟨true, in0, cert, _, hdag, hconclRaw, hconclSid,
    by unfold cpcBufs; simp only [↓reduceIte]; fperm hm, ?_⟩
  fguard_ok herr0
  refine wp_ld_sh_off 8 hmSh (congrArg (· + 8#64) hshAddr) (by decide) sh.slice_n_prem ?_
  fsteps_straight
  refine wp_load_state_u64 48 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_fact_off ?_
  fsteps_straight; rw [hws.2.2.2.2.1]
  have hstepLeFact : stepIdx.toNat ≤ ws.fact.length := by
    rw [hfactLen]; exact Nat.le_trans (Nat.le_of_lt hstepLt) hwp.2.2.2.2.1
  have hnPremMax : sh.n_prem.toNat < noneId.toNat := by
    rw [hnPremEq]
    have h4p : s.header.nPrem.toNat + 4 < 2 ^ 32 := Nat.lt_of_le_of_lt (by
      rw [Nat.add_comm]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left 4 pos.toNat) _)
        (Nat.le_trans (Nat.le_add_right _ _) hnextLe)) c.header.stepWords.toBitVec.isLt
    exact Nat.lt_trans (Nat.lt_sub_of_add_lt h4p) (by decide)
  have h4d : 4 * (stepOff / 4) = stepOff := by
    have := Nat.div_add_mod stepOff 4; rwa [hstep4, Nat.add_zero] at this
  c0_hcall hPrems
  have hmPrems : (bytes certPtr cert ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff)
      ws.fact ⋆ (bytes in0Ptr in0 ⋆ bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region (workPtr + BitVec.ofNat 64 wl.scratchOff) (workLen.toNat - wl.scratchOff) ⋆ F)) m :=
    by rw [cpcWork_at_eq] at hm; fperm hm
  refine ⟨certPtr, cert, stepOff / 4, ws.fact, _, by rw [hstepBase, h4d], hcertFit,
    fact_base_fit htotN32 hworkFit hwlLe hfactLen, hnPremMax, hstepLeFact, by
      rw [hnPremEq]
      change 4 * (stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat) ≤ cert.length
      rw [Nat.add_assoc (stepOff / 4), Nat.add_assoc (stepOff / 4), Nat.mul_add, h4d]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4
        (Nat.le_trans (Nat.le_add_right _ _) hnextLe)) _) hstepBnd,
    hmPrems, fun rPrem hrPrem01 hrPremOk => ?_⟩
  fguard_ok herr0 => hrPremNe
  rcases rawResolvePrems?_of_premsOkB
      (premsOkB_of_raw hsPremSz hnPremW hpremAt (hrPremOk (hrPrem01.resolve_left hrPremNe))) with
    ⟨premTerms₀, hres₀⟩
  have hact : RawStepRuleActiveCtx (ModeWf modeFlags) in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx.toNat pos.toNat ws s premTerms₀ :=
    ⟨hctx, hworkFit, hwlLe, hstEq, hfactLen, hscopeLen, hmarkLen, hfactBnd, hstepLt, hsAt,
      hposEnc, hwalk, by rw [hconclW]; exact hconclLt, hres₀⟩
  have mkRet : ∀ {P : Prop}, (P → RawCheckCoreRuleOk modeFlags p c s premTerms₀) →
      ∀ r m', (r = 0#64 ∨ r = 1#64) → (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' → (r = 1#64 → P) →
      wp Γ Q X (.ret (Arg.var r, ())) m' := fun hInj r m' hr01 hm' hok => by
    fsteps_straight
    refine hQ r m' hr01 (fun _ => hm') fun h1 => ⟨hm', fun _ _ _ _ _ _ _ hres => ?_⟩
    rw [hres₀] at hres; cases Option.some.inj hres; exact hInj (hok h1)
  refine wp_join0_same True (fun _ _ => ?_) (fun _ hJafterTs => ?_)
  · dsimp only [Blocks.get_here]
    refine wp_join0_same True (fun _ _ => ?_) (fun _ hJafterSub => ?_)
    · dsimp only [Blocks.get_here]
      refine wp_join0_same True (fun _ _ => ?_) (fun _ hJafterDt => ?_)
      · dsimp only [Blocks.get_here]
        refine wp_join0_same True
          (fun _ _ => by dsimp only [Blocks.get_here]; fsteps_straight; exact herr0)
          (fun _ hJno => ?_)
        c0_guard_t hsubMode, hJno trivial; c0_guard_t _h1, hJno trivial
        c0_guard_t _h2, hJno trivial; fguard_ok herr0 => hfl0Eq
        c0_hcall hArray
        exact ⟨ModeWf modeFlags, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
          allSorts, allSyms, allNodes, stepIdx.toNat, ws, s, premTerms₀, F, hstepBase, hact, hm,
          fun r hr01 hok => mkRet (fun h => Or.inr (Or.inr (Or.inr ⟨hsubMode, hflagsIff.mp hfl0Eq,
            h⟩))) r m hr01 hm hok⟩
      · c0_guard_t hdtMode, hJafterDt trivial
        have hmodeEq : ModeWf modeFlags = .fullDtQuant := ite_eq_left hdtMode
        refine wp_join0_same True
          (fun _ _ => by
            dsimp only [Blocks.get_here]; fguard_ok herr0 => hfl0Eq
            c0_hcall hDtQuant
            exact ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
              allSorts, allSyms, allNodes, stepIdx.toNat, ws, s, premTerms₀, F, hstepBase,
              hmodeEq ▸ hact, hm, fun r m' hr01 hm' hok => mkRet (fun h =>
                Or.inr (Or.inr (Or.inl ⟨hdtMode, hflagsIff.mp hfl0Eq, h⟩))) r m' hr01 hm' hok⟩)
          (fun _ hJdt => ?_)
        refine wp_join0_same True
          (fun _ _ => by
            dsimp only [Blocks.get_here]
            c0_guard_t _h1, hJafterDt trivial; c0_guard_t _h2, hJafterDt trivial
            c0_jnz_or hJdt, _h3, trivial; fsteps_straight; exact hJafterDt trivial)
          (fun _ hJ208 => ?_)
        c0_guard_t _h1, hJ208 trivial; c0_jnz_or hJdt, _h2, trivial
        fsteps_straight; exact hJ208 trivial
    · c0_guard_t _h1, hJafterSub trivial; c0_guard_t _h2, hJafterSub trivial
      c0_hcall hSubDisp
      exact ⟨ModeWf modeFlags, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, stepIdx.toNat, ws, s, premTerms₀, F, hstepBase, hact, hm,
        fun r m' hr01 hm' hok => mkRet (fun h => Or.inr (Or.inl h)) r m' hr01 hm' hok⟩
  · c0_guard_t _h1, hJafterTs trivial; c0_guard_t _h2, hJafterTs trivial
    fguard_ok herr0 => hfl0Eq; c0_hcall hTseitin
    exact ⟨ModeWf modeFlags, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, stepIdx.toNat, ws, s, premTerms₀, F, hstepBase, hact, hm,
      fun r hr01 hok => mkRet (fun h => Or.inl ⟨hflagsIff.mp hfl0Eq, h⟩) r m hr01 hm hok⟩

#assert_std3 cpc_dispatch_rule_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
