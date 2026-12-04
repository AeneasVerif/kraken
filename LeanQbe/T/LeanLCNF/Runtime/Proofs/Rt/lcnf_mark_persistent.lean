/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_mark_persistent
import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.L1Helpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtAccessors
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_mark_persistent` (`Runtime.Proofs.Rt.lcnf_mark_persistent`)

Proves `lcnf_mark_persistent_wp` for `lcnf_mark_persistent.body` against
`lcnfMarkPersistentSpec` (`Γ`-parametric, `framecalc.check true`, `0` legacy/hub imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt
open scoped LeanQbe.T.FC

/-! ## 1. Persistence DFS State, Invariants & Transition Helpers -/

private structure MarkState where
  st : RtC0State
  curObjs : List LcnfObj
  wl : List (BitVec 64)

private def MarkInv (rt root : BitVec 64) (objs : List LcnfObj) (st0 : RtC0State)
    (R : Mem 64 → Prop) (ms : MarkState) (m : Mem 64) : Prop :=
  ms.curObjs.length = objs.length ∧ ms.st.PreservesMeta st0 ∧
  ms.st.rem = st0.rem ∧ (rtC0Inv rt ms.st ⋆ lcnfHeap ms.curObjs ⋆ R) m ∧
  lcnfHeapClosed ms.curObjs ∧ ms.wl.length ≤ ms.st.workCap ∧
  ms.wl.Nodup ∧ ms.st.workBuf.take ms.wl.length = ms.wl ∧
  (∀ k (hk : k < objs.length) (hk' : k < ms.curObjs.length),
    SameNonRc objs[k] ms.curObjs[k] ∧ ms.curObjs[k].Wf ∧
    (objs[k].addr = root → ms.curObjs[k].rc = 0#32) ∧
    (ms.curObjs[k].rc = objs[k].rc ∨ ms.curObjs[k].rc = 0#32) ∧
    (objs[k].rc ≠ 0#32 → ms.curObjs[k].rc = 0#32 → NonPersistReach objs root objs[k].addr)) ∧
  (∀ a ∈ ms.wl, ∃ k : Nat, ∃ (_ : k < objs.length) (_ : k < ms.curObjs.length),
    objs[k].addr = a ∧ objs[k].rc ≠ 0#32 ∧ ms.curObjs[k].rc = 0#32) ∧
  (∀ k (hk : k < objs.length) (hk' : k < ms.curObjs.length),
    objs[k].rc ≠ 0#32 → ms.curObjs[k].rc = 0#32 → ms.curObjs[k].addr ∉ ms.wl →
      ∀ f ∈ ms.curObjs[k].childFields, f &&& 1#64 = 0#64 →
        ∃ q ∈ ms.curObjs, q.addr = f ∧ q.rc = 0#32)

private def markMeasure (objs : List LcnfObj) (ms : MarkState) : Nat :=
  (objs.length + 1) * unmarkedCount ms.curObjs + ms.wl.length

private structure MarkInnerState where
  st : RtC0State
  curObjs : List LcnfObj
  wl : List (BitVec 64)
  i : Nat

private def MarkInnerInv (rt root : BitVec 64) (objs : List LcnfObj) (st0 : RtC0State)
    (R : Mem 64 → Prop) (idxX u0 w0 : Nat) (mis : MarkInnerState) (m : Mem 64) : Prop :=
  mis.curObjs.length = objs.length ∧ mis.st.PreservesMeta st0 ∧
  mis.st.rem = st0.rem ∧ (rtC0Inv rt mis.st ⋆ lcnfHeap mis.curObjs ⋆ R) m ∧
  lcnfHeapClosed mis.curObjs ∧ mis.wl.length ≤ mis.st.workCap ∧
  mis.wl.Nodup ∧ mis.st.workBuf.take mis.wl.length = mis.wl ∧
  (∃ hx : idxX < objs.length, ∃ hx' : idxX < mis.curObjs.length,
    ∃ hilen : mis.i ≤ mis.curObjs[idxX].childFields.length,
      objs[idxX].rc ≠ 0#32 ∧ mis.curObjs[idxX].rc = 0#32 ∧ mis.curObjs[idxX].addr ∉ mis.wl ∧
      ∀ (j : Nat) (hj : j < mis.i),
        mis.curObjs[idxX].childFields[j]'(Nat.lt_of_lt_of_le hj hilen) &&& 1#64 = 0#64 →
          ∃ q ∈ mis.curObjs,
            q.addr = mis.curObjs[idxX].childFields[j]'(Nat.lt_of_lt_of_le hj hilen) ∧
            q.rc = 0#32) ∧
  (unmarkedCount mis.curObjs < u0 ∨ (unmarkedCount mis.curObjs = u0 ∧ mis.wl.length + 1 ≤ w0)) ∧
  (∀ k (hk : k < objs.length) (hk' : k < mis.curObjs.length),
    SameNonRc objs[k] mis.curObjs[k] ∧ mis.curObjs[k].Wf ∧
    (objs[k].addr = root → mis.curObjs[k].rc = 0#32) ∧
    (mis.curObjs[k].rc = objs[k].rc ∨ mis.curObjs[k].rc = 0#32) ∧
    (objs[k].rc ≠ 0#32 → mis.curObjs[k].rc = 0#32 → NonPersistReach objs root objs[k].addr)) ∧
  (∀ a ∈ mis.wl, ∃ k : Nat, ∃ (_ : k < objs.length) (_ : k < mis.curObjs.length),
    objs[k].addr = a ∧ objs[k].rc ≠ 0#32 ∧ mis.curObjs[k].rc = 0#32) ∧
  (∀ k (hk : k < objs.length) (hk' : k < mis.curObjs.length),
    k ≠ idxX → objs[k].rc ≠ 0#32 → mis.curObjs[k].rc = 0#32 →
    mis.curObjs[k].addr ∉ mis.wl →
      ∀ f ∈ mis.curObjs[k].childFields, f &&& 1#64 = 0#64 →
        ∃ q ∈ mis.curObjs, q.addr = f ∧ q.rc = 0#32)

private theorem mark_skip_inv {rt root : BitVec 64} {objs : List LcnfObj} {st0 : RtC0State}
    {R : Mem 64 → Prop} {idxX u0 w0 : Nat} {mis : MarkInnerState} {m : Mem 64}
    (hInv : MarkInnerInv rt root objs st0 R idxX u0 w0 mis m) (hx : idxX < mis.curObjs.length)
    (hiLt : mis.i < (mis.curObjs[idxX]'hx).childFields.length)
    (hElem : ((mis.curObjs[idxX]'hx).childFields[mis.i]'hiLt &&& 1#64 = 0#64) →
      ∃ q ∈ mis.curObjs, q.addr = (mis.curObjs[idxX]'hx).childFields[mis.i]'hiLt ∧ q.rc = 0#32) :
    MarkInnerInv rt root objs st0 R idxX u0 w0 ⟨mis.st, mis.curObjs, mis.wl, mis.i + 1⟩ m := by
  rcases hInv with ⟨hlenI, hPreI, hRemI, hmI, hClosedI, hWlICap, hWlINodup, hWlITake,
    ⟨hxIO, hxIC, _, hxIOrigNz, hxICur0, hxINotIn, hPrefixX⟩,
    hMeasI, hPerI, hWlIMem, hClosedOthersI⟩
  refine ⟨hlenI, hPreI, hRemI, hmI, hClosedI, hWlICap, hWlINodup, hWlITake,
    ⟨hxIO, hxIC, hiLt, hxIOrigNz, hxICur0, hxINotIn, fun j hj hjev => ?_⟩,
    hMeasI, hPerI, hWlIMem, hClosedOthersI⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjOld | rfl
  · exact hPrefixX j hjOld hjev
  · exact hElem hjev

private theorem mark_rel_self {root : BitVec 64} {objs : List LcnfObj}
    (hwf : ∀ o ∈ objs, o.Wf) (hclosed : lcnfHeapClosed objs)
    (hnodup : (objs.map LcnfObj.addr).Nodup)
    (hzero : ∃ obj ∈ objs, obj.addr = root ∧ obj.rc = 0#32) : MarkPersistRel root objs objs := by
  rcases hzero with ⟨obj0, hmem0, had0, hrc0⟩
  refine ⟨rfl, hwf, hclosed, hclosed, fun p hp => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  simp only [List.length_zip, Nat.min_self] at hk
  rw [List.getElem_zip]
  refine ⟨hwf _ (List.getElem_mem hk), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun ha => by rw [nodup_addr_eq_of_mem hnodup (List.getElem_mem hk) hmem0
      (ha.trans had0.symm), hrc0], Or.inl rfl, fun hnz => ⟨fun h => False.elim (hnz h), fun hr => by
      obtain ⟨o', hm', ha', hnz'⟩ := nonPersistReach_root_nz hr
      exact absurd (by rw [nodup_addr_eq_of_mem hnodup hm' hmem0 (ha'.trans had0.symm),
          hrc0]) hnz'⟩⟩

private theorem mark_rel_of_inv {rt root : BitVec 64} {objs : List LcnfObj} {st0 : RtC0State}
    {R : Mem 64 → Prop} {ms : MarkState} {m : Mem 64} (hwfO : ∀ o ∈ objs, o.Wf)
    (hclosedO : lcnfHeapClosed objs) (hnodupO : (objs.map LcnfObj.addr).Nodup)
    (hinv : MarkInv rt root objs st0 R ms m) (hwl : ms.wl = []) :
    MarkPersistRel root objs ms.curObjs := by
  rcases hinv with ⟨hlen, _, _, _, hclosedC, _, _, _, hPer, _, hClosed⟩
  have hcomplete : ∀ {a}, NonPersistReach objs root a → ∃ k : Nat,
      ∃ (_ : k < ms.curObjs.length), ms.curObjs[k].addr = a ∧ ms.curObjs[k].rc = 0#32 :=
    nonPersistReach_mark_complete hlen hnodupO (fun k hk hk' h => (hPer k hk hk').2.2.1 h)
      (fun k hk hk' => (hPer k hk hk').1)
      (fun k hk hk' hnz hc0 f hf hev => hClosed k hk hk' hnz hc0 (by simp [hwl]) f hf hev)
  refine ⟨hlen, hwfO, hclosedO, hclosedC, fun p hp => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  simp only [List.length_zip, hlen, Nat.min_self] at hk
  have hk' : k < ms.curObjs.length := hlen ▸ hk
  rw [List.getElem_zip]
  rcases hPer k hk hk' with ⟨⟨ha, hcs, hot, htg, hfn, har, hcp, has, hsl, hfd, hsd, hlb⟩,
    hwfC, hrt, hrcOr, hreach⟩
  refine ⟨hwfC, ha, hcs, hot, htg, hfn, har, hcp, has, hsl, hfd, hsd, hlb, hrt, hrcOr,
    fun hnz => ⟨hreach hnz, fun hnp => ?_⟩⟩
  obtain ⟨j, hj, hja, hjc⟩ := hcomplete hnp
  have hjO : j < objs.length := hlen ▸ hj
  obtain rfl := nodup_addr_idx_eq hnodupO hjO hk ((hPer j hjO hj).1.1.symm.trans hja)
  exact hjc

/-! ## 2. `lcnf_mark_persistent_wp` -/

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_mark_persistent`. -/
public theorem lcnf_mark_persistent_wp (Γ : Env) :
    ∀ (xs : Tup Val lcnf_mark_persistent.as) (m : Mem 64)
      (Q : Post lcnf_mark_persistent.rs) (X : XPost),
    lcnfMarkPersistentSpec xs m Q X → Func.wp Γ lcnf_mark_persistent.body xs m Q X := by
  rintro ⟨rt, o, ⟨⟩⟩ m Q X hspec
  dsimp only [lcnf_mark_persistent, lcnf_mark_persistent_body, Func.wp]
  dsimp only [lcnfMarkPersistentSpec] at hspec
  by_cases hOdd : o &&& 1#64 ≠ 0#64
  · obtain ⟨_, _, _, hQ⟩ := show ∃ st R, (rtC0Inv rt st ⋆ R) m ∧ Q () m by simpa [hOdd] using hspec
    c0_hsteps_nogrp; exact hQ
  · have hEven : o &&& 1#64 = 0#64 := Classical.not_not.mp hOdd
    obtain ⟨st, objs, R, hCap, hm, ⟨obj0, ho0, had0⟩, hWfO, hClosedO, hCont⟩ := show
        ∃ st objs R, objs.length ≤ st.workCap ∧ (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
          (∃ obj ∈ objs, obj.addr = o) ∧ (∀ obj ∈ objs, obj.Wf) ∧ lcnfHeapClosed objs ∧
          ∀ st' objs' m', st'.PreservesMeta st → st'.rem = st.rem →
            MarkPersistRel o objs objs' → (rtC0Inv rt st' ⋆ lcnfHeap objs' ⋆ R) m' → Q () m' by
      simpa [hOdd] using hspec
    have hNodupO := lcnfHeap_nodup_addrs (hm_heap_left hm)
    obtain ⟨idx0, hidx0, rfl⟩ := List.mem_iff_getElem.mp ho0
    subst had0; c0_hsteps_nogrp
    · refine wp_load_of (v := objs[idx0].header) (lcnfHeap_load_header hidx0 (hm_heap_left hm)) ?_
      c0_hsteps_nogrp
      · have hRc0 : objs[idx0].rc = 0#32 := by
          erw [hdr_rc (hWfO _ (List.getElem_mem hidx0))] at hc
          exact bv64_ofNat_eq_zero_iff.mp hc
        exact hCont st objs m ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
          (mark_rel_self hWfO hClosedO hNodupO ⟨objs[idx0], List.getElem_mem hidx0, rfl, hRc0⟩) hm
      · have hRcNz : objs[idx0].rc ≠ 0#32 := fun hz => by
          erw [hdr_rc (hWfO _ (List.getElem_mem hidx0)), hz] at hc; simp at hc
        refine head_wp_store (hdr_clear_rc (hWfO _ (List.getElem_mem hidx0))) rfl
          (lcnfHeap_store_rc hidx0 0#32 (hm_heap_left hm)) (fun m1 hm1 => ?_)
        let objs1 := objs.set idx0 (objs[idx0].withRc 0#32)
        have hm1' : (rtC0Inv rt st ⋆ lcnfHeap objs1 ⋆ R) m1 := hm_heap_unleft hm1
        c0_hsteps_nogrp
        · exfalso; exact workCap_ne_zero_of_lt hidx0 hCap (by
            have := congrArg BitVec.toNat hc
            simpa [RtC0State.withPersistInc, RtC0State.withPersist] using this)
        · let st1 := RtC0State.withPersistInc st
          have hWork0 : 0 < st1.workBuf.length := by
            rw [st1.workLen]; change 0 < st.workCap; omega
          have hmWork1 : (rtC0Inv rt st1 ⋆ (lcnfHeap objs1 ⋆ R)) m := by
            rw [sep_emp] at hm; exact hm
          refine head_wp_store rfl (by simp [st1, RtC0State.withPersistInc, RtC0State.withPersist])
            (rtC0Inv_store_work hWork0 objs[idx0].addr hmWork1) (fun m2 hm2 => ?_)
          let wb2 := st1.workBuf.set 0 objs[idx0].addr
          let st2 := RtC0State.withWorkBuf st1 wb2 (by simpa [wb2] using st1.workLen)
          have hm2' : (rtC0Inv rt st2 ⋆ lcnfHeap objs1 ⋆ R) m2 := by simpa [sep_assoc] using hm2
          refine wp_while_state1 (fun ms : MarkState => BitVec.ofNat 64 ms.wl.length)
            (markMeasure objs) (MarkInv rt objs[idx0].addr objs st R)
            (fun J hJ => ?_) (fun J ms mL hInv hIH => ?_)
          · c0_hsteps!; refine hJ ⟨st2, objs1, [objs[idx0].addr]⟩ m2 ?_
            have hPre1 : st1.PreservesMeta st := by
              simp [st1, RtC0State.withPersistInc, RtC0State.withPersist, RtC0State.PreservesMeta]
            have hPre2 : st2.PreservesMeta st := preservesMeta_trans hPre1
              (by simp [st2, RtC0State.withWorkBuf, RtC0State.PreservesMeta])
            have hTake : st2.workBuf.take 1 = [objs[idx0].addr] :=
              workBuf_init_take1 st1.workBuf hWork0 objs[idx0].addr
            refine ⟨by simp [objs1], hPre2, rfl, hm2',
              lcnfHeapClosed_set_withRc hClosedO hidx0 0#32,
              by dsimp only [st2, st1, RtC0State.withWorkBuf, RtC0State.withPersistInc,
                RtC0State.withPersist]; change 1 ≤ st.workCap; omega, by simp, hTake, ?_, ?_, ?_⟩
            · intro k hk hk'; dsimp only at hk' ⊢; by_cases hkEq : k = idx0
              · subst hkEq; simp only [objs1, List.getElem_set_self]
                exact ⟨SameNonRc.withRc_r (SameNonRc.refl _) 0#32,
                  objWf_withRc_zero (hWfO _ (List.getElem_mem hk)),
                  fun _ => by simp [LcnfObj.withRc], Or.inr (by simp [LcnfObj.withRc]),
                  fun hnz _ => NonPersistReach.refl ⟨objs[k], List.getElem_mem hk, rfl, hnz⟩⟩
              · simp only [objs1, List.getElem_set_ne (Ne.symm hkEq) hk']
                exact ⟨SameNonRc.refl _, hWfO _ (List.getElem_mem hk),
                  fun heq => False.elim (hkEq (nodup_addr_idx_eq hNodupO hk hidx0 heq)),
                  Or.inl trivial, fun hnz h0 => False.elim (hnz h0)⟩
            · intro a ha; simp only [List.mem_singleton] at ha; subst ha
              exact ⟨idx0, hidx0, by simpa [objs1] using hidx0, rfl, hRcNz,
                by simp [objs1, LcnfObj.withRc]⟩
            · intro k hk hk' hnz hc0 hnotin; dsimp only at hk' hc0 hnotin; by_cases hkEq : k = idx0
              · subst hkEq; exact absurd (by simp [objs1, LcnfObj.withRc]) hnotin
              · simp only [objs1, List.getElem_set_ne (Ne.symm hkEq) hk'] at hc0
                exact False.elim (hnz hc0)
          · rcases hInv with ⟨hlenC, hPreL, hRemL, hmL, hClosedC, hWlCap, hWlNodup, hWlTake,
              hPer, hWlMem, hClosedOthers⟩
            have hWlLt64 : ms.wl.length < 2 ^ 64 :=
              Nat.lt_of_le_of_lt hWlCap ms.st.hdr.s_work_cap.isLt
            c0_hstep; by_cases hWlPos : 0 < ms.wl.length
            · refine wp_jnz_true (by erw [bv64_ugt_zero_iff ms.wl.length hWlLt64]; exact hWlPos) ?_
              have hWlNe : ms.wl ≠ [] := List.ne_nil_of_length_pos hWlPos
              let sp' := ms.wl.length - 1
              let xAddr := ms.wl[sp']
              let wl' := ms.wl.take sp'
              have hWlSplit : wl' ++ [xAddr] = ms.wl := nodup_take_last hWlNe
              have hXNotIn : xAddr ∉ wl' := mem_not_in_take_last hWlNe hWlNodup
              have hNodupWl' : wl'.Nodup := (List.nodup_append.mp (hWlSplit ▸ hWlNodup)).1
              have hTake' : ms.st.workBuf.take sp' = wl' := by
                calc ms.st.workBuf.take sp' = (ms.st.workBuf.take ms.wl.length).take sp' := by
                        rw [List.take_take, Nat.min_eq_left (by omega)]
                  _ = wl' := by rw [hWlTake]
              have hXInWl : xAddr ∈ ms.wl := List.getElem_mem _
              obtain ⟨idxX, hxO, hxC, hxAddrO, hxOrigNz, hxCur0⟩ := hWlMem xAddr hXInWl
              have hxSame := (hPer idxX hxO hxC).1; have hxWf := (hPer idxX hxO hxC).2.1
              have hxAddrC : ms.curObjs[idxX].addr = xAddr := hxSame.1.trans hxAddrO
              have hSpWork : sp' < ms.st.workBuf.length := by
                rw [ms.st.workLen]; change sp' < ms.st.workCap; omega
              have hWorkAtSp := workBuf_pop_eq ms.st.workBuf ms.wl hWlTake
                (by rw [ms.st.workLen]; exact hWlCap) (by omega : sp' < ms.wl.length)
              c0_hsteps_nogrp; erw [bv64_sub1_mul8 hWlPos hWlLt64]
              rw [show (RtC0State.withPersist st (st.hdr.s_st_persistent + 1)).hdr.s_work =
                ms.st.hdr.s_work by simp [RtC0State.withPersist, hPreL.2.2.2.2.1]]
              have hloadWork : loadVal mL i64 (ms.st.hdr.s_work + BitVec.ofNat 64 (8 * sp')) =
                  some xAddr := by
                simpa only [hWorkAtSp] using rtC0Inv_load_work hSpWork
                  (by simpa [sep_assoc] using hmL)
              refine wp_load_of (v := xAddr) hloadWork ?_
              refine wp_load_of (v := ms.curObjs[idxX].header)
                (hxAddrC ▸ lcnfHeap_load_header hxC (hm_heap_left hmL)) ?_
              c0_hsteps_nogrp
              have hOfSub1 : BitVec.ofNat 64 ms.wl.length - 1#64 = BitVec.ofNat 64 sp' :=
                bv64_ofNat_sub1 hWlPos hWlLt64
              let u0 := unmarkedCount ms.curObjs; let w0 := ms.wl.length
              refine wp_join_state (fun _ : Unit =>
                  (BitVec.ofNat 64 ms.curObjs[idxX].childFields.length,
                    objFieldsOff ms.curObjs[idxX], ()))
                (fun _ m' => m' = mL) (fun _ _ m' hmEq => ?_) (fun K hK => ?_)
              · subst hmEq
                refine wp_while_state (fun mis : MarkInnerState =>
                    (BitVec.ofNat 64 mis.wl.length, BitVec.ofNat 64 mis.i, ()))
                  (fun mis : MarkInnerState => objs[idxX].childFields.length - mis.i)
                  (MarkInnerInv rt objs[idx0].addr objs st R idxX u0 w0)
                  (fun L hL => ?_) (fun L mis mI hInvI hIL => ?_)
                · c0_hsteps!; erw [hOfSub1]
                  have hWl'Len : wl'.length = sp' := by dsimp [wl']; rw [List.length_take]; omega
                  rw [← hWl'Len]; refine hL ⟨ms.st, ms.curObjs, wl', 0⟩ m' ?_
                  refine ⟨hlenC, hPreL, hRemL, hmL, hClosedC, by dsimp only; rw [hWl'Len]; omega,
                    hNodupWl', by dsimp only; rw [hWl'Len]; exact hTake',
                    ⟨hxO, hxC, by dsimp only; omega, hxOrigNz, hxCur0, hxAddrC.symm ▸ hXNotIn,
                      fun j hj => by dsimp only at hj; omega⟩,
                    Or.inr ⟨rfl, by dsimp only; rw [hWl'Len]; omega⟩, hPer, ?_, ?_⟩
                  · intro a ha; exact hWlMem a (hWlSplit ▸ List.mem_append_left [xAddr] ha)
                  · intro k hk hk' hne hnz hc0 hnotin
                    refine hClosedOthers k hk hk' hnz hc0 ?_
                    intro hinWl; rw [← hWlSplit, List.mem_append, List.mem_singleton] at hinWl
                    rcases hinWl with hin | heqX
                    · exact hnotin hin
                    · have hkEq : objs[k].addr = objs[idxX].addr := by
                        calc objs[k].addr = ms.curObjs[k].addr := (hPer k hk hk').1.1.symm
                          _ = xAddr := heqX
                          _ = objs[idxX].addr := hxAddrO.symm
                      exact hne (nodup_addr_idx_eq hNodupO hk hxO hkEq)
                · have hAllI := hInvI
                  rcases hInvI with ⟨hlenI, hPreI, hRemI, hmI, hClosedI, hWlICap, hWlINodup,
                    hWlITake, ⟨hxIO, hxIC, hiLen, hxIOrigNz, hxICur0, hxINotIn, hPrefixX⟩,
                    hMeasI, hPerI, hWlIMem, hClosedOthersI⟩
                  have hiLt64 : mis.i < 2 ^ 64 := Nat.lt_of_le_of_lt hiLen
                    (objWf_childFields_lt (hPerI idxX hxIO hxIC).2.1)
                  have hcfLenLt64 : mis.curObjs[idxX].childFields.length < 2 ^ 64 :=
                    objWf_childFields_lt (hPerI idxX hxIO hxIC).2.1
                  have hxICf : mis.curObjs[idxX].childFields = objs[idxX].childFields :=
                    SameNonRc.childFields_eq (hPerI idxX hxIO hxIC).1
                  have hMsCf : ms.curObjs[idxX].childFields = mis.curObjs[idxX].childFields :=
                    (SameNonRc.childFields_eq hxSame).trans hxICf.symm
                  have hWlILt64 : mis.wl.length < 2 ^ 64 :=
                    Nat.lt_of_le_of_lt hWlICap mis.st.hdr.s_work_cap.isLt
                  rw [hMsCf]; c0_hstep
                  have hUltIff := bv64_ult_iff mis.i mis.curObjs[idxX].childFields.length
                    hiLt64 hcfLenLt64
                  by_cases hiLt : mis.i < mis.curObjs[idxX].childFields.length
                  · refine wp_jnz_true (hUltIff.mpr hiLt) ?_
                    let c := mis.curObjs[idxX].childFields[mis.i]
                    c0_hsteps_nogrp; erw [bv64_8_mul mis.i]
                    have hloadC : loadVal mI i64 (mis.curObjs[idxX].addr +
                        objFieldsOff mis.curObjs[idxX] + BitVec.ofNat 64 (8 * mis.i)) = some c :=
                      lcnfHeap_load_child hxIC (hPerI idxX hxIO hxIC).2.1 (hm_heap_left hmI) hiLt
                    have hxIOff : objFieldsOff mis.curObjs[idxX] =
                        objFieldsOff ms.curObjs[idxX] := by
                      simp [objFieldsOff, (hPerI idxX hxIO hxIC).1.2.2.2.1, hxSame.2.2.2.1]
                    have hxIA : mis.curObjs[idxX].addr = xAddr :=
                      (hPerI idxX hxIO hxIC).1.1.trans hxAddrO
                    rw [hxIOff, hxIA] at hloadC
                    refine wp_load_of (v := c) hloadC ?_
                    refine wp_join_state1 (fun misNext : MarkInnerState =>
                        BitVec.ofNat 64 misNext.wl.length)
                      (fun misNext mNext => misNext.i = mis.i + 1 ∧
                        MarkInnerInv rt objs[idx0].addr objs st R idxX u0 w0 misNext mNext)
                      (fun Jjoin misNext mNext hJn => ?_) (fun Jjoin hJoin => ?_)
                    · rcases hJn with ⟨hiNext, hInvNext⟩; c0_hsteps!
                      erw [bv64_ofNat_add1 mis.i]; rw [← hiNext]
                      exact hIL misNext mNext (by rw [hiNext, ← hxICf]; omega) hInvNext
                    · c0_hsteps_nogrp
                      · have hcEven : c &&& 1#64 = 0#64 := hc
                        obtain ⟨qC, hqCMem, hqCAddr⟩ := hClosedI _ (List.getElem_mem hxIC) _
                          (List.getElem_mem hiLt) hcEven
                        obtain ⟨idxC, hidxC, rfl⟩ := List.mem_iff_getElem.mp hqCMem
                        have hidxCO : idxC < objs.length := hlenI ▸ hidxC
                        have hwfC := (hPerI idxC hidxCO hidxC).2.1
                        refine wp_load_of (v := mis.curObjs[idxC].header)
                          (hqCAddr ▸ lcnfHeap_load_header hidxC (hm_heap_left hmI)) ?_
                        refine wp_join_state1 (fun misNext : MarkInnerState =>
                            BitVec.ofNat 64 misNext.wl.length)
                          (fun misNext mNext => misNext.i = mis.i + 1 ∧
                            MarkInnerInv rt objs[idx0].addr objs st R idxX u0 w0 misNext mNext)
                          (fun Jjoin2 misNext mNext hJ2 => ?_) (fun Jjoin2 hJoin2 => ?_)
                        · c0_hsteps!; exact hJoin misNext mNext hJ2
                        · c0_hsteps_nogrp
                          · have hCRc0 : mis.curObjs[idxC].rc ≠ 0#32 := fun hz =>
                              hc (by erw [hdr_rc hwfC, hz]; rfl)
                            have hCOrigNz : objs[idxC].rc ≠ 0#32 := by
                              rcases (hPerI idxC hidxCO hidxC).2.2.2.1 with h | h
                              · exact fun hz => hCRc0 (h.trans hz)
                              · exact False.elim (hCRc0 h)
                            have hNodupI : (mis.curObjs.map LcnfObj.addr).Nodup :=
                              lcnfHeap_nodup_addrs (hm_heap_left hmI)
                            have hcNeXIdx : idxC ≠ idxX := fun heq => by
                              subst heq; exact hCRc0 hxICur0
                            have hcNeX : mis.curObjs[idxC].addr ≠ mis.curObjs[idxX].addr :=
                              lcnfHeap_addr_ne (hm_heap_left hmI) hidxC hxIC hcNeXIdx
                            have hcNotIn : mis.curObjs[idxC].addr ∉ mis.wl := fun hin => by
                              obtain ⟨j, hjO, hjC, hjHad, _, hj0⟩ := hWlIMem _ hin
                              have haddrEq : mis.curObjs[j].addr = mis.curObjs[idxC].addr :=
                                (hPerI j hjO hjC).1.1.trans hjHad
                              obtain rfl := nodup_addr_idx_eq hNodupI hjC hidxC haddrEq
                              exact hCRc0 hj0
                            have hWorkLtCap : mis.wl.length < mis.st.workCap := by
                              refine work_push_lt_cap hWlINodup hxINotIn (hqCAddr ▸ hcNotIn)
                                (hqCAddr ▸ hcNeX) ⟨mis.curObjs[idxX], List.getElem_mem hxIC, rfl⟩
                                ⟨mis.curObjs[idxC], List.getElem_mem hidxC, hqCAddr⟩ (fun a ha => by
                                  obtain ⟨k, hkO, hkC, had, _⟩ := hWlIMem a ha
                                  exact ⟨mis.curObjs[k], List.getElem_mem hkC,
                                    (hPerI k hkO hkC).1.1.trans had⟩)
                                (by rw [hlenI]; simpa [RtC0State.workCap,
                                  hPreI.2.2.2.2.2.1] using hCap)
                            refine head_wp_store (hdr_clear_rc hwfC) rfl
                              (hqCAddr ▸ lcnfHeap_store_rc hidxC 0#32 (hm_heap_left hmI))
                              (fun mI1 hmI1 => ?_)
                            let curObjs' := mis.curObjs.set idxC (mis.curObjs[idxC].withRc 0#32)
                            have hmI1' : (rtC0Inv rt mis.st ⋆ lcnfHeap curObjs' ⋆ R) mI1 :=
                              hm_heap_unleft hmI1
                            c0_hsteps_nogrp
                            · exfalso; exact work_overflow_absurd hWorkLtCap hWlILt64 rfl
                                hPreI.2.2.2.2.2.1 (by simpa [RtC0State.withPersist] using hc)
                            · let stI1 := RtC0State.withPersistInc mis.st
                              have hIdxWork : mis.wl.length < stI1.workBuf.length := by
                                rw [stI1.workLen]; exact hWorkLtCap
                              have hmWork1 : (rtC0Inv rt stI1 ⋆ (lcnfHeap curObjs' ⋆ R)) m := by
                                rw [sep_emp] at hm; exact hm
                              rw [hPreL.2.2.2.2.1.symm.trans hPreI.2.2.2.2.1]
                              refine head_wp_store rfl (by erw [bv64_mul8_comm mis.wl.length]; rfl)
                                (rtC0Inv_store_work hIdxWork c hmWork1) (fun mI2 hmI2 => ?_)
                              let wbI2 := stI1.workBuf.set mis.wl.length c
                              let stI2 := RtC0State.withWorkBuf stI1 wbI2
                                (by simpa [wbI2] using stI1.workLen)
                              have hmI2' : (rtC0Inv rt stI2 ⋆ lcnfHeap curObjs' ⋆ R) mI2 := by
                                simpa [sep_assoc] using hmI2
                              c0_hsteps!; erw [bv64_ofNat_add1 mis.wl.length]
                              rw [← show (mis.wl ++ [c]).length = mis.wl.length + 1 by simp]
                              refine hJoin2 ⟨stI2, curObjs', mis.wl ++ [c], mis.i + 1⟩ mI2 ⟨rfl, ?_⟩
                              have h1 : stI1.PreservesMeta mis.st := by
                                simp [stI1, RtC0State.withPersistInc, RtC0State.withPersist,
                                  RtC0State.PreservesMeta]
                              have hPreI2 : stI2.PreservesMeta st := preservesMeta_trans hPreI
                                (preservesMeta_trans h1
                                  (by simp [stI2, RtC0State.withWorkBuf, RtC0State.PreservesMeta]))
                              have hUnmarked : unmarkedCount curObjs' < u0 := by
                                have := unmarkedCount_set_zero mis.curObjs hidxC hCRc0
                                dsimp only [curObjs']; rcases hMeasI with h | ⟨h, _⟩ <;> omega
                              have hTakeI2 :
                                  stI2.workBuf.take (mis.wl ++ [c]).length = mis.wl ++ [c] := by
                                rw [List.length_append, List.length_singleton]
                                exact workBuf_take_set stI1.workBuf hIdxWork c mis.wl hWlITake
                              have hNodupWl' : (mis.wl ++ [c]).Nodup := nodup_append_singleton
                                hWlINodup (fun h => hcNotIn (hqCAddr ▸ h))
                              have hReachX := (hPerI idxX hxIO hxIC).2.2.2.2 hxIOrigNz hxICur0
                              have hcOAddr : objs[idxC].addr = c :=
                                (hPerI idxC hidxCO hidxC).1.1.symm.trans hqCAddr
                              have hReachC : NonPersistReach objs objs[idx0].addr objs[idxC].addr :=
                                NonPersistReach.step hReachX ⟨objs[idxX], List.getElem_mem hxO, rfl,
                                  by rw [hcOAddr, ← hxICf]; exact List.getElem_mem hiLt⟩
                                  (hcOAddr ▸ hcEven) ⟨objs[idxC], List.getElem_mem hidxCO, rfl,
                                    hCOrigNz⟩
                              have hsetNe : ∀ {k}, k ≠ idxC → (hk : k < curObjs'.length) →
                                  curObjs'[k]'hk = mis.curObjs[k]'(by simpa [curObjs'] using hk) :=
                                fun hne hk => List.getElem_set_ne (Ne.symm hne) hk
                              have hxIC' : idxX < curObjs'.length := by simp [curObjs', hxIC]
                              have hidxC' : idxC < curObjs'.length := by simp [curObjs', hidxC]
                              have hsetC : curObjs'[idxC]'hidxC' = mis.curObjs[idxC].withRc 0#32 :=
                                by simp [curObjs']
                              have hcfX :
                                  curObjs'[idxX].childFields = mis.curObjs[idxX].childFields := by
                                rw [hsetNe hcNeXIdx.symm hxIC']
                              refine ⟨by simp [curObjs', hlenI], hPreI2, hRemI, hmI2',
                                lcnfHeapClosed_set_withRc hClosedI hidxC 0#32,
                                by dsimp only [stI2, stI1, RtC0State.withWorkBuf,
                                    RtC0State.withPersistInc, RtC0State.withPersist]
                                   rw [List.length_append, List.length_singleton]
                                   change mis.wl.length + 1 ≤ mis.st.workCap; omega,
                                hNodupWl', hTakeI2, ?_, Or.inl hUnmarked, ?_, ?_, ?_⟩
                              · refine ⟨hxIO, hxIC', hcfX ▸ hiLt, hxIOrigNz,
                                  by rw [hsetNe hcNeXIdx.symm hxIC', hxICur0], fun hin => by
                                    rcases List.mem_append.mp hin with h1 | h2
                                    · exact hxINotIn (hsetNe hcNeXIdx.symm hxIC' ▸ h1)
                                    · exact hcNeX (hqCAddr.trans
                                        (List.mem_singleton.mp h2).symm |>.trans
                                        (by rw [hsetNe hcNeXIdx.symm hxIC'])),
                                  fun j hj hjev => ?_⟩
                                dsimp only at hj
                                have hjI : j < mis.curObjs[idxX].childFields.length := by omega
                                have hjEq : curObjs'[idxX].childFields[j]'(hcfX ▸ hjI) =
                                    mis.curObjs[idxX].childFields[j] := by simp [hcfX]
                                rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjOld | rfl
                                · obtain ⟨q, hqM, hqA, hq0⟩ := hPrefixX j hjOld (hjEq ▸ hjev)
                                  by_cases hqc : q = mis.curObjs[idxC]
                                  · subst hqc; exact ⟨curObjs'[idxC], List.getElem_mem hidxC',
                                      by rw [hsetC, hjEq, ← hqA]; rfl, by rw [hsetC]; rfl⟩
                                  · obtain ⟨jq, hjq, rfl⟩ := List.mem_iff_getElem.mp hqM
                                    have hjq' : jq < curObjs'.length := by simp [curObjs', hjq]
                                    have hse := hsetNe (fun h => hqc (by subst h; rfl)) hjq'
                                    exact ⟨curObjs'[jq], List.getElem_mem hjq',
                                      by rw [hse, hjEq]; exact hqA, by rw [hse]; exact hq0⟩
                                · exact ⟨curObjs'[idxC], List.getElem_mem hidxC',
                                    by simp only [hsetC, LcnfObj.withRc, hcfX]; exact hqCAddr,
                                    by rw [hsetC]; rfl⟩
                              · intro k hk hk'
                                rcases hPerI k hk (by simpa [curObjs'] using hk') with
                                  ⟨hs, hwfK, hrtK, hrcK, hnrK⟩
                                by_cases hkEq : k = idxC
                                · subst hkEq; rw [hsetC]
                                  exact ⟨SameNonRc.withRc_r hs 0#32, objWf_withRc_zero hwfK,
                                    fun _ => rfl, Or.inr rfl, fun _ _ => hReachC⟩
                                · rw [hsetNe hkEq hk']; exact ⟨hs, hwfK, hrtK, hrcK, hnrK⟩
                              · intro a ha; rcases List.mem_append.mp ha with haOld | haNew
                                · obtain ⟨k, hkO, hkC, had, hnz, h0⟩ := hWlIMem a haOld
                                  have hkC' : k < curObjs'.length := by simpa [curObjs'] using hkC
                                  have hse := hsetNe (fun heq => by subst heq; exact hCRc0 h0) hkC'
                                  exact ⟨k, hkO, hkC', had, hnz, by rw [hse]; exact h0⟩
                                · rw [List.mem_singleton.mp haNew]
                                  exact ⟨idxC, hidxCO, hidxC', hcOAddr, hCOrigNz,
                                    by rw [hsetC]; rfl⟩
                              · intro k hk hk' hneX hnz hc0 hnotin f hf hev
                                have hkI : k < mis.curObjs.length := by simpa [curObjs'] using hk'
                                have hse := hsetNe (fun heq => by
                                  subst heq; apply hnotin; rw [hsetC]
                                  exact hqCAddr ▸ List.mem_append_right _
                                    (List.mem_singleton.mpr rfl)) hk'
                                rw [hse] at hc0 hf hnotin
                                obtain ⟨q, hqM, hqA, hq0⟩ := hClosedOthersI k hk hkI hneX hnz hc0
                                  (fun h => hnotin (List.mem_append_left [c] h)) f hf hev
                                obtain ⟨jq, hjq, rfl⟩ := List.mem_iff_getElem.mp hqM
                                by_cases jqEq : jq = idxC
                                · subst jqEq; exact False.elim (hCRc0 hq0)
                                · have hjq' : jq < curObjs'.length := by simp [curObjs', hjq]
                                  have hqEq := hsetNe jqEq hjq'
                                  exact ⟨curObjs'[jq], List.getElem_mem hjq',
                                    by rw [hqEq]; exact hqA, by rw [hqEq]; exact hq0⟩
                          · have hCRc0 : mis.curObjs[idxC].rc = 0#32 := by
                              erw [hdr_rc hwfC] at hc; exact bv64_ofNat_eq_zero_iff.mp hc
                            exact hJoin2 ⟨mis.st, mis.curObjs, mis.wl, mis.i + 1⟩ mI
                              ⟨rfl, mark_skip_inv hAllI hxIC hiLt (fun _ =>
                                ⟨mis.curObjs[idxC], List.getElem_mem hidxC, hqCAddr, hCRc0⟩)⟩
                      · exact hJoin ⟨mis.st, mis.curObjs, mis.wl, mis.i + 1⟩ mI
                          ⟨rfl, mark_skip_inv hAllI hxIC hiLt (fun h => False.elim (hc h))⟩
                  · have hiEq : mis.i = mis.curObjs[idxX].childFields.length := by omega
                    refine wp_jnz_false (by
                      cases h : (BitVec.ofNat 64 mis.i).ult
                          (BitVec.ofNat 64 mis.curObjs[idxX].childFields.length)
                      · rfl
                      · exact absurd (hUltIff.mp h) hiLt) ?_
                    c0_hsteps!
                    have hInvNext : MarkInv rt objs[idx0].addr objs st R
                        ⟨mis.st, mis.curObjs, mis.wl⟩ mI :=
                      ⟨hlenI, hPreI, hRemI, hmI, hClosedI, hWlICap, hWlINodup, hWlITake,
                        hPerI, hWlIMem, fun k hk hk' hnz hc0 hnotin f hf hev => by
                          by_cases hkX : k = idxX
                          · subst hkX; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
                            exact hPrefixX j (hiEq ▸ hj) hev
                          · exact hClosedOthersI k hk hk' hkX hnz hc0 hnotin f hf hev⟩
                    refine hIH ⟨mis.st, mis.curObjs, mis.wl⟩ mI ?_ hInvNext
                    have hle : mis.wl.length ≤ objs.length :=
                      nodup_addr_length_le hWlINodup fun a ha => by
                        obtain ⟨k, hkO, _, had, _, _⟩ := hWlIMem a ha
                        exact ⟨objs[k], List.getElem_mem hkO, had⟩
                    dsimp only [markMeasure, u0, w0] at hMeasI ⊢
                    rcases hMeasI with huLt | ⟨huEq, hwLe⟩
                    · have hm1 := Nat.mul_le_mul_left (objs.length + 1) (Nat.succ_le_of_lt huLt)
                      rw [Nat.mul_succ] at hm1; omega
                    · rw [huEq]; omega
              · rw [← hxAddrC]; exact tag_dispatch_wp hxC hxWf (hm_heap_left hmL) _ (hK () mL rfl)
            · have hWl0 : ms.wl = [] := List.eq_nil_of_length_eq_zero (by omega)
              refine wp_jnz_false (by rw [hWl0, List.length_nil]; decide) ?_; c0_hsteps!
              exact hCont ms.st ms.curObjs mL hPreL hRemL
                (mark_rel_of_inv hWfO hClosedO hNodupO ⟨hlenC, hPreL, hRemL, hmL, hClosedC,
                  hWlCap, hWlNodup, hWlTake, hPer, hWlMem, hClosedOthers⟩ hWl0) hmL

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt
