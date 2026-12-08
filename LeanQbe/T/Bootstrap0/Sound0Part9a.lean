module

public import LeanQbe.T.Bootstrap0.Sound0Part8
import LeanQbe.T.TargetLemmas
import LeanQbe.T.AbiLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Amd64.FrameLemmas
import LeanQbe.T.Amd64.IselLemmas1
import LeanQbe.T.Amd64.IselLemmas2
import LeanQbe.T.Amd64.IselLemmas3
import LeanQbe.T.Amd64.IselLemmas4

/-!
# Bootstrap Stage B (`Sound0Part9a`): `.jnz`/`.group` Lockstep & Frame/Slot Invariants

Completes the `PrePass0` ↔ `Rega0` lockstep proof (`regaStep0_group`, `regaStep0_jnz`,
`regaStep0_lockstep`, `compileFn0_maxSlots_lt`) and establishes pure environment/ABI
equivalences (`EnvTypesOk0`, `HoldsCanon640`, `tupAbiHolds0`) and frame/slot invariants
(`FnFrameInv0`, `SlotsAgree0`, `GlEntriesSem0`, `NodeContracts0`) for `Sound0Part9`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Bootstrap0

open LeanQbe.T
open LeanQbe.T.Amd64
open Std Std.ExtHashMap

private theorem list_getElem_idx_eq {α : Type} {xs : List α} {i j : Nat} (h : i = j)
    (h1 : i < xs.length) (h2 : j < xs.length) : xs[i]'h1 = xs[j]'h2 := by subst h; rfl

private theorem list_getElem_eq_of_eq {α : Type} {xs ys : List α} (h : xs = ys) {i : Nat}
    (h1 : i < xs.length) (h2 : i < ys.length) : xs[i]'h1 = ys[i]'h2 := by subst h; rfl

private theorem regaStep0_group_k_live {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest : List RegaTask0} {mCur : TaskMeta0} {restMeta : List TaskMeta0}
    {bodies : List (List Ty0 × TFlat0)} {k : TFlat0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: restPre) seenJnz st ctrl
      (cur :: rest) (mCur :: restMeta))
    (hpn_g : curPre.node = .group bodies k) (hpv : curPre.venv = cur.venv)
    (hvlen : cur.venv.length = mCur.vT.length) (hvlt : ∀ v ∈ cur.venv, v.toNat < st.nextVid.toNat)
    (hllen : cur.lenv.length = mCur.lT.length) (hgl : mCur.gl.length = cur.lenv.length)
    (hgi : ∀ (j : Nat) (h1 : j < mCur.gl.length) (h2 : j < cur.lenv.length)
      (h3 : j < mCur.lT.length), mCur.gl[j].lbl = cur.lenv[j] ∧ mCur.gl[j].pts = mCur.lT[j])
    (hinfo_ok : ∀ info ∈ mCur.gl, LblInfoOk0 preRes.escaped st ctrl info)
    (hwait : ∀ info ∈ mCur.gl, info.waiting = true →
      (∀ s ∈ info.tgts, s.toNat < cur.nextSlot.toNat ∧ s ∉ cur.freeSlots) ∧
      (∀ v < st.nextVid.toNat, LiveInTask0 preRes.escaped preSt st curPre cur v →
        arrGetU0 st.vslot (UInt32.ofNat v) ∉ info.tgts))
    (hlive : ∀ v < st.nextVid.toNat, LiveInTask0 preRes.escaped preSt st curPre cur v →
      (arrGetU0 st.vslot (UInt32.ofNat v)).toNat < cur.nextSlot.toNat ∧
      arrGetU0 st.vslot (UInt32.ofNat v) ∉ cur.freeSlots ∧
      ∀ w < st.nextVid.toNat, w ≠ v → LiveInTask0 preRes.escaped preSt st curPre cur w →
        arrGetU0 st.vslot (UInt32.ofNat w) ≠ arrGetU0 st.vslot (UInt32.ofNat v))
    (hwfk : WfNode0 ctx mCur.vT (legalAddSigs0 bodies mCur.lT) k)
    (hfitk : k.sigLensFitU32 = true) (hnbk : k.noNegBool = true)
    {outSt : PreSt0} {gp : GroupPrepOut0} {glNewFwd : List LblInfo0}
    (hlen_gl : glNewFwd.length = bodies.length)
    (hgp_lenv : gp.lenv = glNewFwd.reverse.map LblInfo0.lbl ++ cur.lenv)
    (hgp_nv : gp.st.nextVid.toNat = st.nextVid.toNat + blocksParamLen0 bodies)
    (hout_nv : outSt.nextVid.toNat = preSt.nextVid.toNat + blocksParamLen0 bodies)
    (hgp_nl : gp.ctrl.nextLbl.toNat = ctrl.nextLbl.toNat + bodies.length)
    (hgp_get_old : ∀ l, 1 ≤ l → l < ctrl.nextLbl.toNat →
      gp.ctrl.lblSlots.getD l [] = ctrl.lblSlots.getD l [])
    (hgp_pool : SlotPoolInv0 gp.free gp.nxt gp.st.maxSlots (preRes.nextVid.toNat + fnMaxJump))
    (hgp_nlo : cur.nextSlot.toNat ≤ gp.nxt.toNat) (hgp_nnv : gp.nxt.toNat ≤ gp.st.nextVid.toNat)
    (hgp_ms : st.maxSlots.toNat ≤ gp.st.maxSlots.toNat)
    (hgp_fr : ∀ x, x ∈ gp.free → x ∈ cur.freeSlots)
    (hgp_vsl : ∀ v < st.nextVid.toNat, arrGetU0 gp.st.vslot (UInt32.ofNat v) =
      arrGetU0 st.vslot (UInt32.ofNat v))
    (hgl_mem : ∀ info ∈ glNewFwd, LblInfoOk0 preRes.escaped gp.st gp.ctrl info ∧
      ctrl.nextLbl.toNat ≤ info.lbl.toNat ∧ info.lbl.toNat < gp.ctrl.nextLbl.toNat ∧
      info.outerVenv = cur.venv ∧ info.outerVT = mCur.vT ∧ info.waiting = true ∧
      info.nxt.toNat ≤ gp.nxt.toNat ∧
      (∀ s ∈ info.tgts, s.toNat < gp.nxt.toNat ∧ s ∉ gp.free ∧
        (s ∈ cur.freeSlots ∨ cur.nextSlot.toNat ≤ s.toNat)))
    (hgl_at : ∀ (i : Nat) (hi1 : i < glNewFwd.length) (hi2 : i < bodies.length),
      (glNewFwd[i]'hi1).pts = (bodies[i]'hi2).1 ∧
      (glNewFwd[i]'hi1).outerNextVid.toNat = blockVidOffset0 st.nextVid.toNat bodies i)
    (hout_ds_old : ∀ v < preSt.nextVid.toNat, outSt.defScope.getD v 0 = preSt.defScope.getD v 0)
    (hout_ds_new : ∀ v, preSt.nextVid.toNat ≤ v → v < outSt.nextVid.toNat →
      nextSc.toNat ≤ outSt.defScope.getD v 0 ∧
      outSt.defScope.getD v 0 < nextSc.toNat + bodies.length)
    (hout_ds_at : ∀ (i : Nat) (hi : i < bodies.length) (v : Nat),
      preSt.nextVid.toNat ≤ v → v < outSt.nextVid.toNat →
      outSt.defScope.getD v 0 = nextSc.toNat + i →
      blockVidOffset0 preSt.nextVid.toNat bodies i ≤ v ∧
        v < blockVidOffset0 preSt.nextVid.toNat bodies i + (bodies[i]'hi).1.length)
    (hlT_eq : legalAddSigs0 bodies mCur.lT = glNewFwd.reverse.map LblInfo0.pts ++ mCur.lT) :
    let lT' := legalAddSigs0 bodies mCur.lT; let glNewRev := glNewFwd.reverse
    let mK := TaskMeta0.mk mCur.vT lT' (glNewRev ++ mCur.gl) none
    let items := preBlockItems0 curPre.venv preSt.nextVid nextSc bodies
    let tK := RegaTask0.mk 0 k cur.venv gp.lenv gp.free gp.nxt
    let tBs := blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies
    let pK := PreItem0.mk k curPre.venv (nextSc + UInt32.ofNat bodies.length)
    (∀ v < gp.st.nextVid.toNat, LiveInTask0 preRes.escaped outSt gp.st pK tK v →
      v < st.nextVid.toNat ∧ preRes.escaped.getD v 0 = 1 ∧ UInt32.ofNat v ∈ cur.venv) ∧
    (∀ (i : Nat) (hi1 : i < items.length) (hi2 : i < tBs.length) (_hi3 : i < bodies.length)
      (hi4 : i < glNewFwd.length) (v : Nat),
      v < gp.st.nextVid.toNat →
      LiveInTask0 preRes.escaped outSt gp.st (items[i]'hi1) (tBs[i]'hi2) v →
      (v < st.nextVid.toNat ∧ preRes.escaped.getD v 0 = 1 ∧ UInt32.ofNat v ∈ cur.venv) ∨
      ((glNewFwd[i]'hi4).outerNextVid.toNat ≤ v ∧
        v < (glNewFwd[i]'hi4).outerNextVid.toNat + (glNewFwd[i]'hi4).pts.length ∧
        arrGetU0 gp.st.vslot (UInt32.ofNat v) ∈ (glNewFwd[i]'hi4).tgts)) ∧
    TaskMetaOk0 ctx (preRes.nextVid.toNat + fnMaxJump) preRes.escaped outSt gp.st gp.ctrl
      pK tK mK := by
  intro lT' glNewRev mK items tK tBs pK
  have hsc_lt : nextSc.toNat + bodies.length < 2 ^ 32 := by
    have := h.pre_inv.nextSc_bound; rw [List.map_cons, List.length_cons, hpn_g] at this
    dsimp only [workNodeCount0, nodeCount0] at this
    have := blocksNodeCount0_ge_len bodies; have := workPreNodeCount0_ge_len restPre; omega
  have hitems_at := fun (i : Nat) (hi1 : i < items.length) (hi2 : i < bodies.length) =>
    preBlockItems0_at_lt curPre.venv bodies preSt.nextVid nextSc
      (by have hnv := h.pre_inv.nextVid_bound; rw [List.map_cons, hpn_g] at hnv
          have hpl := blocksParamLen0_le_binderCount0 bodies
          dsimp only [workBinderCount0, binderCount0] at hnv; omega)
      hsc_lt i hi1 hi2
  have hlive_k : ∀ v < gp.st.nextVid.toNat, LiveInTask0 preRes.escaped outSt gp.st pK tK v →
      v < st.nextVid.toNat ∧ preRes.escaped.getD v 0 = 1 ∧ UInt32.ofNat v ∈ cur.venv := by
    intro v hv hlv
    rcases hlv with ⟨hes, hvmem⟩ | ⟨_, hsc_v, _⟩
    · have hv' : v < st.nextVid.toNat := by
        have := hvlt (UInt32.ofNat v) hvmem
        rwa [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hv (UInt32.toNat_lt _))] at this
      exact ⟨hv', hes, hvmem⟩
    · dsimp only [pK] at hsc_v
      have hb32 : bodies.length < 2 ^ 32 := by omega
      have hsc_k : (nextSc + UInt32.ofNat bodies.length).toNat =
          nextSc.toNat + bodies.length := by
        rw [UInt32.toNat_add, u32_toNat_ofNat7, Nat.mod_eq_of_lt hb32, Nat.mod_eq_of_lt hsc_lt]
      rw [hsc_k] at hsc_v
      by_cases hvo : v < preSt.nextVid.toNat
      · rw [hout_ds_old v hvo] at hsc_v; have := h.pre_inv.defScope_lt v hvo; omega
      · have hv_out : v < outSt.nextVid.toNat := by rw [hout_nv, ← h.st_nv, ← hgp_nv]; exact hv
        have hbd := (hout_ds_new v (Nat.le_of_not_lt hvo) hv_out).2; omega
  refine ⟨hlive_k, fun i hi1 hi2 hi3 hi4 v hv hlv => ?_, ?_⟩
  · have hi_at := hitems_at i hi1 hi3; have hgi_at := hgl_at i hi4 hi3
    have htb_at := blockTasksFwd0_getElem cur.venv gp.lenv gp.free gp.nxt hlen_gl hi2 hi4 hi3
    let info := glNewFwd[i]'hi4
    have hinfo_mem := hgl_mem info (List.getElem_mem hi4)
    obtain ⟨_, _, _, hinfo_len, _, hinfo_ov, hinfo_vsl, _, _, _, _, _⟩ := hinfo_mem.1
    have hinfo_ub : info.outerNextVid.toNat + info.pts.length < 2 ^ 32 :=
      Nat.lt_of_le_of_lt hinfo_ov (UInt32.toNat_lt gp.st.nextVid)
    have hrng_tgt : info.outerNextVid.toNat ≤ v →
        v < info.outerNextVid.toNat + info.pts.length →
        arrGetU0 gp.st.vslot (UInt32.ofNat v) ∈ info.tgts := by
      intro hlo hhi
      let q := v - info.outerNextVid.toNat
      have hq : q < info.pts.length := by omega
      have hv32 : v < 2 ^ 32 := Nat.lt_trans hv (UInt32.toNat_lt _)
      have hq_eq : UInt32.ofNat v = info.outerNextVid + UInt32.ofNat q := by
        apply u32_ext7
        rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt hv32, u32_add_ofNat_lt7 (by omega)]; omega
      rw [hq_eq, hinfo_vsl q hq,
        listGetD_eq_getElem7 info.tgts 0 q (by rw [hinfo_len]; exact hq)]
      exact List.getElem_mem _
    by_cases hvo : v < st.nextVid.toNat
    · have hvo_nv : v < info.outerNextVid.toNat := by
        have hbv := hi_at.2.2.1; dsimp only [info]; rw [hgi_at.2, h.st_nv]
        rw [h.st_nv] at hvo; omega
      rcases hlv with ⟨hes, hvmem⟩ | ⟨_, hsc_v, _⟩
      · rw [htb_at] at hvmem; dsimp only at hvmem
        rcases (mem_pushFreshVids0 info.pts.length info.outerNextVid cur.venv _).mp hvmem
          with hm0 | ⟨q, hq, hqe⟩
        · exact Or.inl ⟨hvo, hes, hm0⟩
        · exfalso; have hn := congrArg UInt32.toNat hqe
          rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hv (UInt32.toNat_lt _)),
            u32_add_ofNat_lt7 (by omega)] at hn
          omega
      · exfalso; rw [hout_ds_old v (h.st_nv ▸ hvo), hi_at.1] at hsc_v
        dsimp only at hsc_v; rw [hi_at.2.1] at hsc_v
        have := h.pre_inv.defScope_lt v (h.st_nv ▸ hvo); omega
    · right
      change info.outerNextVid.toNat ≤ v ∧ v < info.outerNextVid.toNat + info.pts.length ∧
        arrGetU0 gp.st.vslot (UInt32.ofNat v) ∈ info.tgts
      rcases hlv with ⟨_, hvmem⟩ | ⟨_, hsc_v, _⟩
      · rw [htb_at] at hvmem; dsimp only at hvmem
        rcases (mem_pushFreshVids0 info.pts.length info.outerNextVid cur.venv _).mp hvmem
          with hm0 | ⟨q, hq, hqe⟩
        · exfalso; have := hvlt (UInt32.ofNat v) hm0
          rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hv (UInt32.toNat_lt _))] at this
          omega
        · have hn := congrArg UInt32.toNat hqe
          rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hv (UInt32.toNat_lt _)),
            u32_add_ofNat_lt7 (by omega)] at hn
          exact ⟨by omega, by omega, hrng_tgt (by omega) (by omega)⟩
      · rw [hi_at.1] at hsc_v; dsimp only at hsc_v; rw [hi_at.2.1] at hsc_v
        have hbd := hout_ds_at i hi3 v (by rw [← h.st_nv]; omega)
          (by rw [hout_nv, ← h.st_nv, ← hgp_nv]; exact hv) hsc_v.symm
        have hov_eq : info.outerNextVid.toNat = blockVidOffset0 preSt.nextVid.toNat bodies i := by
          dsimp only [info]; rw [hgi_at.2, h.st_nv]
        have hpts_eq : info.pts.length = (bodies[i]'hi3).1.length := by
          dsimp only [info]; exact congrArg List.length hgi_at.1
        exact ⟨by omega, by omega, hrng_tgt (by omega) (by omega)⟩
  · dsimp only [pK, tK, mK, lT', glNewRev]
    refine ⟨rfl, hpv, hvlen, fun v hm => Nat.lt_of_lt_of_le (hvlt v hm) (by omega),
      by rw [hgp_lenv, hlT_eq, List.length_append, List.length_append, List.length_map,
           List.length_map, hllen],
      by rw [hgp_lenv, List.length_append, List.length_append,
           List.length_map, List.length_reverse, hgl],
      fun j hj1 hj2 hj3 => by
        dsimp only at hj1 hj2 hj3 ⊢
        have hj2' : j < (glNewFwd.reverse.map LblInfo0.lbl ++ cur.lenv).length := by
          rw [← hgp_lenv]; exact hj2
        have hj3' : j < (glNewFwd.reverse.map LblInfo0.pts ++ mCur.lT).length := by
          rw [← hlT_eq]; exact hj3
        rw [list_getElem_eq_of_eq hgp_lenv hj2 hj2', list_getElem_eq_of_eq hlT_eq hj3 hj3']
        by_cases hj : j < glNewFwd.reverse.length
        · rw [List.getElem_append_left hj,
            List.getElem_append_left (by rw [List.length_map]; exact hj),
            List.getElem_append_left (by rw [List.length_map]; exact hj),
            List.getElem_map, List.getElem_map]
          exact ⟨rfl, rfl⟩
        · have hge : glNewFwd.reverse.length ≤ j := Nat.le_of_not_lt hj
          have hj_gl : j - glNewFwd.reverse.length < mCur.gl.length := by
            rw [List.length_append] at hj1; omega
          have hj_lb : j - glNewFwd.reverse.length < cur.lenv.length := by
            rw [hgp_lenv, List.length_append, List.length_map] at hj2; omega
          have hj_pt : j - glNewFwd.reverse.length < mCur.lT.length := by
            rw [hlT_eq, List.length_append, List.length_map] at hj3; omega
          have he_lb := (List.getElem_append_right (by rw [List.length_map]; exact hge)
            (bs := cur.lenv) (h₂ := hj2')).trans
            (list_getElem_idx_eq (by rw [List.length_map]) _ hj_lb)
          have he_pt := (List.getElem_append_right (by rw [List.length_map]; exact hge)
            (bs := mCur.lT) (h₂ := hj3')).trans
            (list_getElem_idx_eq (by rw [List.length_map]) _ hj_pt)
          rw [List.getElem_append_right hge, he_lb, he_pt]
          exact hgi (j - glNewFwd.reverse.length) hj_gl hj_lb hj_pt,
      hwfk, hfitk, hnbk, hgp_pool, hgp_nnv,
      fun info hi => by
        rcases List.mem_append.mp hi with hi1 | hi2
        · exact (hgl_mem info (List.mem_reverse.mp hi1)).1
        · exact lblInfoOk0_mono (hinfo_ok info hi2) (by omega) hgp_get_old
            (by omega) hgp_ms hgp_vsl,
      fun info hi hw => by
        rcases List.mem_append.mp hi with hi1 | hi2
        · have hmi := hgl_mem info (List.mem_reverse.mp hi1)
          refine ⟨fun s hs => ⟨(hmi.2.2.2.2.2.2.2 s hs).1, (hmi.2.2.2.2.2.2.2 s hs).2.1⟩,
            fun v hv hlv => ?_⟩
          obtain ⟨hvo, hes, hvmem⟩ := hlive_k v hv hlv; rw [hgp_vsl v hvo]
          have hlc := hlive v hvo (Or.inl ⟨hes, hvmem⟩); intro hm
          rcases (hmi.2.2.2.2.2.2.2 _ hm).2.2 with hfr | hge
          · exact hlc.2.1 hfr
          · have := hlc.1; omega
        · refine ⟨fun s hs => ⟨Nat.lt_of_lt_of_le ((hwait info hi2 hw).1 s hs).1 hgp_nlo,
              fun hf => ((hwait info hi2 hw).1 s hs).2 (hgp_fr s hf)⟩,
            fun v hv hlv => ?_⟩
          obtain ⟨hvo, hes, hvmem⟩ := hlive_k v hv hlv; rw [hgp_vsl v hvo]
          exact (hwait info hi2 hw).2 v hvo (Or.inl ⟨hes, hvmem⟩),
      trivial, fun v hv hlv => by
        obtain ⟨hvo, hes, hvmem⟩ := hlive_k v hv hlv; rw [hgp_vsl v hvo]
        have hlc := hlive v hvo (Or.inl ⟨hes, hvmem⟩)
        refine ⟨Nat.lt_of_lt_of_le hlc.1 hgp_nlo, fun hf => hlc.2.1 (hgp_fr _ hf),
          fun w hw hne hlw => ?_⟩
        obtain ⟨hwo, hesw, hwmem⟩ := hlive_k w hw hlw; rw [hgp_vsl w hwo]
        exact hlc.2.2 w hwo hne (Or.inl ⟨hesw, hwmem⟩)⟩

private theorem regaStep0_group_item_block {ctx : LegalCtx0} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {st : RegaSt0} {ctrl : CtrlSt0} {cur : RegaTask0} {mCur : TaskMeta0}
    {bodies : List (List Ty0 × TFlat0)}
    (hst_nv : st.nextVid = preSt.nextVid) (hpv : curPre.venv = cur.venv)
    (hvlen : cur.venv.length = mCur.vT.length) (hvlt : ∀ v ∈ cur.venv, v.toNat < st.nextVid.toNat)
    (hllen : cur.lenv.length = mCur.lT.length) (hgl : mCur.gl.length = cur.lenv.length)
    (hgi : ∀ (j : Nat) (h1 : j < mCur.gl.length) (h2 : j < cur.lenv.length)
      (h3 : j < mCur.lT.length), mCur.gl[j].lbl = cur.lenv[j] ∧ mCur.gl[j].pts = mCur.lT[j])
    (hinfo_ok : ∀ info ∈ mCur.gl, LblInfoOk0 preRes.escaped st ctrl info)
    (hwait : ∀ info ∈ mCur.gl, info.waiting = true →
      (∀ s ∈ info.tgts, s.toNat < cur.nextSlot.toNat ∧ s ∉ cur.freeSlots) ∧
      (∀ v < st.nextVid.toNat, LiveInTask0 preRes.escaped preSt st curPre cur v →
        arrGetU0 st.vslot (UInt32.ofNat v) ∉ info.tgts))
    (hlive : ∀ v < st.nextVid.toNat, LiveInTask0 preRes.escaped preSt st curPre cur v →
      (arrGetU0 st.vslot (UInt32.ofNat v)).toNat < cur.nextSlot.toNat ∧
      arrGetU0 st.vslot (UInt32.ofNat v) ∉ cur.freeSlots ∧
      ∀ w < st.nextVid.toNat, w ≠ v → LiveInTask0 preRes.escaped preSt st curPre cur w →
        arrGetU0 st.vslot (UInt32.ofNat w) ≠ arrGetU0 st.vslot (UInt32.ofNat v))
    (hblocks : ∀ entry ∈ bodies, entry.1.length < 2 ^ 32 ∧
      WfNode0 ctx (pushTys0 entry.1 mCur.vT) (legalAddSigs0 bodies mCur.lT) entry.2 ∧
      entry.2.sigLensFitU32 = true ∧ entry.2.noNegBool = true)
    {outSt : PreSt0} {gp : GroupPrepOut0} {glNewFwd : List LblInfo0}
    (hlen_gl : glNewFwd.length = bodies.length)
    (hgp_lenv : gp.lenv = glNewFwd.reverse.map LblInfo0.lbl ++ cur.lenv)
    (hgp_nv : gp.st.nextVid.toNat = st.nextVid.toNat + blocksParamLen0 bodies)
    (hgp_nl : gp.ctrl.nextLbl.toNat = ctrl.nextLbl.toNat + bodies.length)
    (hgp_get_old : ∀ l, 1 ≤ l → l < ctrl.nextLbl.toNat →
      gp.ctrl.lblSlots.getD l [] = ctrl.lblSlots.getD l [])
    (hgp_pool : SlotPoolInv0 gp.free gp.nxt gp.st.maxSlots (preRes.nextVid.toNat + fnMaxJump))
    (hgp_nlo : cur.nextSlot.toNat ≤ gp.nxt.toNat) (hgp_nnv : gp.nxt.toNat ≤ gp.st.nextVid.toNat)
    (hgp_ms : st.maxSlots.toNat ≤ gp.st.maxSlots.toNat)
    (hgp_fr : ∀ x, x ∈ gp.free → x ∈ cur.freeSlots)
    (hgp_vsl : ∀ v < st.nextVid.toNat, arrGetU0 gp.st.vslot (UInt32.ofNat v) =
      arrGetU0 st.vslot (UInt32.ofNat v))
    (hgl_mem : ∀ info ∈ glNewFwd, LblInfoOk0 preRes.escaped gp.st gp.ctrl info ∧
      ctrl.nextLbl.toNat ≤ info.lbl.toNat ∧ info.lbl.toNat < gp.ctrl.nextLbl.toNat ∧
      info.outerVenv = cur.venv ∧ info.outerVT = mCur.vT ∧ info.waiting = true ∧
      info.nxt.toNat ≤ gp.nxt.toNat ∧
      (∀ s ∈ info.tgts, s.toNat < gp.nxt.toNat ∧ s ∉ gp.free ∧
        (s ∈ cur.freeSlots ∨ cur.nextSlot.toNat ≤ s.toNat)))
    (hgl_at : ∀ (i : Nat) (hi1 : i < glNewFwd.length) (hi2 : i < bodies.length),
      (glNewFwd[i]'hi1).pts = (bodies[i]'hi2).1 ∧
      (glNewFwd[i]'hi1).outerNextVid.toNat = blockVidOffset0 st.nextVid.toNat bodies i)
    (hgl_disj : ∀ (i j : Nat) (hi : i < glNewFwd.length) (hj : j < glNewFwd.length),
      i ≠ j → (∀ s ∈ (glNewFwd[i]'hi).tgts, s ∉ (glNewFwd[j]'hj).tgts) ∧
        (glNewFwd[i]'hi).lbl ≠ (glNewFwd[j]'hj).lbl)
    (hnvb : preSt.nextVid.toNat + blocksParamLen0 bodies < 2 ^ 32)
    (hsc_lt : nextSc.toNat + bodies.length < 2 ^ 32)
    (hlT_eq : legalAddSigs0 bodies mCur.lT = glNewFwd.reverse.map LblInfo0.pts ++ mCur.lT)
    (hlive_b : ∀ (i : Nat)
      (hi1 : i < (preBlockItems0 curPre.venv preSt.nextVid nextSc bodies).length)
      (hi2 : i < (blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies).length)
      (_hi3 : i < bodies.length) (hi4 : i < glNewFwd.length) (v : Nat),
      v < gp.st.nextVid.toNat →
      LiveInTask0 preRes.escaped outSt gp.st
        ((preBlockItems0 curPre.venv preSt.nextVid nextSc bodies)[i]'hi1)
        ((blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies)[i]'hi2) v →
      (v < st.nextVid.toNat ∧ preRes.escaped.getD v 0 = 1 ∧ UInt32.ofNat v ∈ cur.venv) ∨
      ((glNewFwd[i]'hi4).outerNextVid.toNat ≤ v ∧
        v < (glNewFwd[i]'hi4).outerNextVid.toNat + (glNewFwd[i]'hi4).pts.length ∧
        arrGetU0 gp.st.vslot (UInt32.ofNat v) ∈ (glNewFwd[i]'hi4).tgts))
    {j : Nat}
    (hj1 : j < (preBlockItems0 curPre.venv preSt.nextVid nextSc bodies).length)
    (hj2 : j < (blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies).length)
    (hj3 : j < glNewFwd.length)
    (hj4 : j < (groupBlockMetas0 mCur.vT (legalAddSigs0 bodies mCur.lT)
      glNewFwd.reverse mCur.gl glNewFwd).length)
    (hj_b : j < bodies.length) :
    let lT' := legalAddSigs0 bodies mCur.lT; let glNewRev := glNewFwd.reverse
    let items := preBlockItems0 curPre.venv preSt.nextVid nextSc bodies
    let tBs := blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies
    let mBs := groupBlockMetas0 mCur.vT lT' glNewRev mCur.gl glNewFwd
    TaskMetaOk0 ctx (preRes.nextVid.toNat + fnMaxJump) preRes.escaped outSt gp.st gp.ctrl
      (items[j]'hj1) (tBs[j]'hj2) (mBs[j]'hj4) := by
  intro lT' glNewRev items tBs mBs
  have hi_at := preBlockItems0_at_lt curPre.venv bodies preSt.nextVid nextSc hnvb hsc_lt j hj1 hj_b
  have hgi_at := hgl_at j hj3 hj_b
  have htb_at := blockTasksFwd0_getElem cur.venv gp.lenv gp.free gp.nxt hlen_gl hj2 hj3 hj_b
  have hmb_at := groupBlockMetas0_getElem mCur.vT lT' glNewRev mCur.gl hj4 hj3
  let info := glNewFwd[j]'hj3
  have hinfo_mem := hgl_mem info (List.getElem_mem hj3)
  obtain ⟨_, _, _, hinfo_len, hinfo_nd, hinfo_ov, hinfo_vsl, _, _, _, _, _⟩ := hinfo_mem.1
  have hinfo_ub : info.outerNextVid.toNat + info.pts.length < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hinfo_ov (UInt32.toNat_lt gp.st.nextVid)
  have hblock_wf := hblocks (bodies[j]'hj_b) (List.getElem_mem hj_b)
  have hinfo_rev : info ∈ glNewRev := List.mem_reverse.mpr (List.getElem_mem hj3)
  dsimp only [items, tBs, mBs]
  rw [hi_at.1, htb_at, hmb_at]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hblock_wf.2.2.1, hblock_wf.2.2.2,
    hgp_pool, hgp_nnv, ?_, ?_, ?_, ?_⟩
  · dsimp only
    have hov_b : UInt32.ofNat (blockVidOffset0 preSt.nextVid.toNat bodies j) =
        (glNewFwd[j]'hj3).outerNextVid := u32_ext7 (by
      have := hinfo_ub; dsimp only [info] at this; rw [hgi_at.2, hst_nv] at this
      rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt (by omega), hgi_at.2, hst_nv])
    rw [hpv, ← hgi_at.1, hov_b]
  · dsimp only; rw [pushFreshVids0_length, hvlen, pushTys0_eq_pushTypes, pushTypes_length]
  · dsimp only; intro v hm
    rcases (mem_pushFreshVids0 info.pts.length info.outerNextVid cur.venv v).mp hm
      with h0 | ⟨q, hq, rfl⟩
    · exact Nat.lt_of_lt_of_le (hvlt v h0) (by omega)
    · rw [u32_add_ofNat_lt7 (by omega)]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _) hinfo_ov
  · dsimp only [lT']; rw [hgp_lenv, hlT_eq, List.length_append, List.length_append, List.length_map,
      List.length_map, hllen]
  · dsimp only [glNewRev]; rw [hgp_lenv, List.length_append, List.length_append, clearWait_length,
      List.length_map]; rw [hgl]
  · intro r hr1 hr2 hr3
    dsimp only at hr1 hr2 hr3 ⊢
    have hr2' : r < (glNewRev.map LblInfo0.lbl ++ cur.lenv).length := hgp_lenv ▸ hr2
    have hr3' : r < (glNewRev.map LblInfo0.pts ++ mCur.lT).length := hlT_eq ▸ hr3
    rw [list_getElem_eq_of_eq hgp_lenv hr2 hr2',
      list_getElem_eq_of_eq (by dsimp only [lT']; exact hlT_eq) hr3 hr3']
    by_cases hrg : r < glNewRev.length
    · have hrg_c : r < (clearWait (glNewFwd[j]'hj3).lbl glNewRev).length := by
        rw [clearWait_length]; exact hrg
      rw [List.getElem_append_left hrg_c,
        List.getElem_append_left (by rw [List.length_map]; exact hrg),
        List.getElem_append_left (by rw [List.length_map]; exact hrg),
        List.getElem_map, List.getElem_map]; exact clearWait_getElem hrg_c hrg
    · have hge : glNewRev.length ≤ r := Nat.le_of_not_lt hrg
      have hr_gl : r - glNewRev.length < mCur.gl.length := by
        rw [List.length_append, clearWait_length] at hr1; omega
      have hr_lb : r - glNewRev.length < cur.lenv.length := by
        rw [hgp_lenv, List.length_append, List.length_map] at hr2; omega
      have hr_pt : r - glNewRev.length < mCur.lT.length := by
        dsimp only [lT'] at hr3; rw [hlT_eq, List.length_append, List.length_map] at hr3; omega
      dsimp only [glNewRev] at hge hr_gl hr_lb hr_pt
      have hcw : (clearWait (glNewFwd[j]'hj3).lbl glNewRev).length =
          glNewFwd.reverse.length := clearWait_length ..
      rw [List.getElem_append_right (by rw [hcw]; exact hge),
        List.getElem_append_right (by rw [List.length_map]; exact hge),
        List.getElem_append_right (by rw [List.length_map]; exact hge),
        list_getElem_idx_eq (by rw [hcw]) (by rw [hcw]; exact hr_gl) hr_gl,
        list_getElem_idx_eq (by rw [List.length_map])
          (by rw [List.length_map]; exact hr_lb) hr_lb,
        list_getElem_idx_eq (by rw [List.length_map])
          (by rw [List.length_map]; exact hr_pt) hr_pt]
      exact hgi (r - glNewRev.length) hr_gl hr_lb hr_pt
  · have := hgi_at.1; dsimp only [info]; rw [this]; exact hblock_wf.2.1
  · intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact clearWait_lblInfoOk (fun inf hm => (hgl_mem inf (List.mem_reverse.mp hm)).1) hx1
    · exact lblInfoOk0_mono (hinfo_ok x hx2) (by omega) hgp_get_old (by omega) hgp_ms hgp_vsl
  · intro x hx hw
    rcases List.mem_append.mp hx with hx1 | hx2
    · obtain ⟨hxm, hxlbl⟩ := clearWait_mem_waiting hx1 hw
      have hx_fwd : x ∈ glNewFwd := List.mem_reverse.mp hxm
      obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hx_fwd
      have hxm_j := hgl_mem (glNewFwd[j']'hj') (List.getElem_mem hj')
      refine ⟨fun s hs => ⟨(hxm_j.2.2.2.2.2.2.2 s hs).1, (hxm_j.2.2.2.2.2.2.2 s hs).2.1⟩,
        fun v hv hlv => ?_⟩
      have hne_jj' : j ≠ j' := fun he => hxlbl (by subst he; rfl)
      rcases hlive_b j hj1 hj2 hj_b hj3 v hv (by rw [hi_at.1, htb_at]; exact hlv)
        with ⟨hvo, hes, hvmem⟩ | hloc
      · rw [hgp_vsl v hvo]
        have hlc := hlive v hvo (Or.inl ⟨hes, hvmem⟩); intro hm
        rcases (hxm_j.2.2.2.2.2.2.2 _ hm).2.2 with hfr | hge
        · exact hlc.2.1 hfr
        · have := hlc.1; omega
      · exact fun hm => (hgl_disj j j' hj3 hj' hne_jj').1 _ hloc.2.2 hm
    · refine ⟨fun s hs => ⟨Nat.lt_of_lt_of_le ((hwait x hx2 hw).1 s hs).1 hgp_nlo,
          fun hf => ((hwait x hx2 hw).1 s hs).2 (hgp_fr s hf)⟩,
        fun v hv hlv => ?_⟩
      rcases hlive_b j hj1 hj2 hj_b hj3 v hv (by rw [hi_at.1, htb_at]; exact hlv)
        with ⟨hvo, hes, hvmem⟩ | hloc
      · rw [hgp_vsl v hvo]; exact (hwait x hx2 hw).2 v hvo (Or.inl ⟨hes, hvmem⟩)
      · have hs_new := hinfo_mem.2.2.2.2.2.2.2 _ hloc.2.2; intro hm
        rcases hs_new.2.2 with hfr | hge
        · exact ((hwait x hx2 hw).1 _ hm).2 hfr
        · have := ((hwait x hx2 hw).1 _ hm).1; omega
  · dsimp only
    exact ⟨rfl, List.mem_append_left mCur.gl (mem_clearWait_info hinfo_rev), rfl,
      by rw [hinfo_mem.2.2.2.1], by rw [hinfo_mem.2.2.2.2.1], hinfo_mem.2.2.2.2.2.2.1⟩
  · intro v hv hlv
    have hloc_v := hlive_b j hj1 hj2 hj_b hj3 v hv (by rw [hi_at.1, htb_at]; exact hlv)
    have hslot_v : (arrGetU0 gp.st.vslot (UInt32.ofNat v)).toNat < gp.nxt.toNat ∧
        arrGetU0 gp.st.vslot (UInt32.ofNat v) ∉ gp.free := by
      rcases hloc_v with ⟨hvo, hes, hvmem⟩ | hloc
      · rw [hgp_vsl v hvo]; have hlc := hlive v hvo (Or.inl ⟨hes, hvmem⟩)
        exact ⟨Nat.lt_of_lt_of_le hlc.1 hgp_nlo, fun hf => hlc.2.1 (hgp_fr _ hf)⟩
      · have hs := hinfo_mem.2.2.2.2.2.2.2 _ hloc.2.2; exact ⟨hs.1, hs.2.1⟩
    refine ⟨hslot_v.1, hslot_v.2, fun w hw hne hlw => ?_⟩
    have hloc_w := hlive_b j hj1 hj2 hj_b hj3 w hw (by rw [hi_at.1, htb_at]; exact hlw)
    rcases hloc_v with ⟨hvo, hesv, hvmem⟩ | hlocv <;>
      rcases hloc_w with ⟨hwo, hesw, hwmem⟩ | hlocw
    · rw [hgp_vsl v hvo, hgp_vsl w hwo]
      exact (hlive v hvo (Or.inl ⟨hesv, hvmem⟩)).2.2 w hwo hne (Or.inl ⟨hesw, hwmem⟩)
    · rw [hgp_vsl v hvo]; have hlc := hlive v hvo (Or.inl ⟨hesv, hvmem⟩)
      have hsw := hinfo_mem.2.2.2.2.2.2.2 _ hlocw.2.2; intro hcol
      rcases hsw.2.2 with hfr | hge
      · exact hlc.2.1 (hcol.symm ▸ hfr)
      · have := hlc.1; rw [← hcol] at this; omega
    · rw [hgp_vsl w hwo]; have hlc := hlive w hwo (Or.inl ⟨hesw, hwmem⟩)
      have hsv := hinfo_mem.2.2.2.2.2.2.2 _ hlocv.2.2; intro hcol
      rcases hsv.2.2 with hfr | hge
      · exact hlc.2.1 (hcol ▸ hfr)
      · have := hlc.1; rw [hcol] at this; omega
    · let qv := v - info.outerNextVid.toNat; let qw := w - info.outerNextVid.toNat
      have hqv : qv < info.pts.length := (by dsimp only [qv, info]; omega)
      have hqw : qw < info.pts.length := (by dsimp only [qw, info]; omega)
      have hv32 := Nat.lt_trans hv (UInt32.toNat_lt _)
      have hw32 := Nat.lt_trans hw (UInt32.toNat_lt _)
      have hqv_eq : UInt32.ofNat v = info.outerNextVid + UInt32.ofNat qv := u32_ext7 (by
        rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt hv32,
          u32_add_ofNat_lt7 (by dsimp only [info, qv]; omega)]; dsimp only [info, qv]; omega)
      have hqw_eq : UInt32.ofNat w = info.outerNextVid + UInt32.ofNat qw := u32_ext7 (by
        rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt hw32,
          u32_add_ofNat_lt7 (by dsimp only [info, qw]; omega)]; dsimp only [info, qw]; omega)
      rw [hqv_eq, hqw_eq, hinfo_vsl qv hqv, hinfo_vsl qw hqw]
      exact list_nodup_getD_ne hinfo_nd (by rw [hinfo_len]; exact hqw)
        (by rw [hinfo_len]; exact hqv)
        (fun he => hne (by dsimp only [info, qv, qw] at he ⊢; omega))

private theorem regaStep0_group_items_ok {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest : List RegaTask0} {mCur : TaskMeta0} {restMeta : List TaskMeta0}
    {bodies : List (List Ty0 × TFlat0)} {k : TFlat0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: restPre) seenJnz st ctrl
      (cur :: rest) (mCur :: restMeta))
    (hpn_g : curPre.node = .group bodies k) (hpv : curPre.venv = cur.venv)
    (hvlen : cur.venv.length = mCur.vT.length)
    (hvlt : ∀ v ∈ cur.venv, v.toNat < st.nextVid.toNat)
    (hllen : cur.lenv.length = mCur.lT.length) (hgl : mCur.gl.length = cur.lenv.length)
    (hgi : ∀ (j : Nat) (h1 : j < mCur.gl.length) (h2 : j < cur.lenv.length)
      (h3 : j < mCur.lT.length), mCur.gl[j].lbl = cur.lenv[j] ∧ mCur.gl[j].pts = mCur.lT[j])
    (_hpool : SlotPoolInv0 cur.freeSlots cur.nextSlot st.maxSlots
      (preRes.nextVid.toNat + fnMaxJump))
    (_hnxt_nv : cur.nextSlot.toNat ≤ st.nextVid.toNat)
    (hinfo_ok : ∀ info ∈ mCur.gl, LblInfoOk0 preRes.escaped st ctrl info)
    (hwait : ∀ info ∈ mCur.gl, info.waiting = true →
      (∀ s ∈ info.tgts, s.toNat < cur.nextSlot.toNat ∧ s ∉ cur.freeSlots) ∧
      (∀ v < st.nextVid.toNat, LiveInTask0 preRes.escaped preSt st curPre cur v →
        arrGetU0 st.vslot (UInt32.ofNat v) ∉ info.tgts))
    (hlive : ∀ v < st.nextVid.toNat, LiveInTask0 preRes.escaped preSt st curPre cur v →
      (arrGetU0 st.vslot (UInt32.ofNat v)).toNat < cur.nextSlot.toNat ∧
      arrGetU0 st.vslot (UInt32.ofNat v) ∉ cur.freeSlots ∧
      ∀ w < st.nextVid.toNat, w ≠ v → LiveInTask0 preRes.escaped preSt st curPre cur w →
        arrGetU0 st.vslot (UInt32.ofNat w) ≠ arrGetU0 st.vslot (UInt32.ofNat v))
    (hwfk : WfNode0 ctx mCur.vT (legalAddSigs0 bodies mCur.lT) k)
    (hfitk : k.sigLensFitU32 = true) (hnbk : k.noNegBool = true)
    (hblocks : ∀ entry ∈ bodies, entry.1.length < 2 ^ 32 ∧
      WfNode0 ctx (pushTys0 entry.1 mCur.vT) (legalAddSigs0 bodies mCur.lT) entry.2 ∧
      entry.2.sigLensFitU32 = true ∧ entry.2.noNegBool = true)
    {outSt : PreSt0} {gp : GroupPrepOut0} {glNewFwd : List LblInfo0}
    (hlen_gl : glNewFwd.length = bodies.length)
    (hgp_lenv : gp.lenv = glNewFwd.reverse.map LblInfo0.lbl ++ cur.lenv)
    (hgp_nv : gp.st.nextVid.toNat = st.nextVid.toNat + blocksParamLen0 bodies)
    (hout_nv : outSt.nextVid.toNat = preSt.nextVid.toNat + blocksParamLen0 bodies)
    (hgp_rem : gp.st.remUses = st.remUses)
    (hgp_nl : gp.ctrl.nextLbl.toNat = ctrl.nextLbl.toNat + bodies.length)
    (hgp_get_old : ∀ l, 1 ≤ l → l < ctrl.nextLbl.toNat →
      gp.ctrl.lblSlots.getD l [] = ctrl.lblSlots.getD l [])
    (hgp_pool : SlotPoolInv0 gp.free gp.nxt gp.st.maxSlots (preRes.nextVid.toNat + fnMaxJump))
    (hgp_nlo : cur.nextSlot.toNat ≤ gp.nxt.toNat) (hgp_nnv : gp.nxt.toNat ≤ gp.st.nextVid.toNat)
    (hgp_ms : st.maxSlots.toNat ≤ gp.st.maxSlots.toNat)
    (hgp_fr : ∀ x, x ∈ gp.free → x ∈ cur.freeSlots)
    (hgp_vsl : ∀ v < st.nextVid.toNat, arrGetU0 gp.st.vslot (UInt32.ofNat v) =
      arrGetU0 st.vslot (UInt32.ofNat v))
    (hgl_mem : ∀ info ∈ glNewFwd, LblInfoOk0 preRes.escaped gp.st gp.ctrl info ∧
      ctrl.nextLbl.toNat ≤ info.lbl.toNat ∧ info.lbl.toNat < gp.ctrl.nextLbl.toNat ∧
      info.outerVenv = cur.venv ∧ info.outerVT = mCur.vT ∧ info.waiting = true ∧
      info.nxt.toNat ≤ gp.nxt.toNat ∧
      (∀ s ∈ info.tgts, s.toNat < gp.nxt.toNat ∧ s ∉ gp.free ∧
        (s ∈ cur.freeSlots ∨ cur.nextSlot.toNat ≤ s.toNat)))
    (hgl_at : ∀ (i : Nat) (hi1 : i < glNewFwd.length) (hi2 : i < bodies.length),
      (glNewFwd[i]'hi1).pts = (bodies[i]'hi2).1 ∧
      (glNewFwd[i]'hi1).outerNextVid.toNat = blockVidOffset0 st.nextVid.toNat bodies i)
    (hgl_disj : ∀ (i j : Nat) (hi : i < glNewFwd.length) (hj : j < glNewFwd.length),
      i ≠ j → (∀ s ∈ (glNewFwd[i]'hi).tgts, s ∉ (glNewFwd[j]'hj).tgts) ∧
        (glNewFwd[i]'hi).lbl ≠ (glNewFwd[j]'hj).lbl)
    (hout_ds_old : ∀ v < preSt.nextVid.toNat, outSt.defScope.getD v 0 = preSt.defScope.getD v 0)
    (hout_ds_new : ∀ v, preSt.nextVid.toNat ≤ v → v < outSt.nextVid.toNat →
      nextSc.toNat ≤ outSt.defScope.getD v 0 ∧
      outSt.defScope.getD v 0 < nextSc.toNat + bodies.length)
    (hout_ds_at : ∀ (i : Nat) (hi : i < bodies.length) (v : Nat),
      preSt.nextVid.toNat ≤ v → v < outSt.nextVid.toNat →
      outSt.defScope.getD v 0 = nextSc.toNat + i →
      blockVidOffset0 preSt.nextVid.toNat bodies i ≤ v ∧
        v < blockVidOffset0 preSt.nextVid.toNat bodies i + (bodies[i]'hi).1.length)
    (hrest_lt : ∀ p ∈ restPre, p.scope.toNat < nextSc.toNat) :
    let lT' := legalAddSigs0 bodies mCur.lT; let glNewRev := glNewFwd.reverse
    let mK := TaskMeta0.mk mCur.vT lT' (glNewRev ++ mCur.gl) none
    let items := preBlockItems0 curPre.venv preSt.nextVid nextSc bodies
    let tK := RegaTask0.mk 0 k cur.venv gp.lenv gp.free gp.nxt
    let tBs := blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies
    let mBs := groupBlockMetas0 mCur.vT lT' glNewRev mCur.gl glNewFwd
    let pK := PreItem0.mk k curPre.venv (nextSc + UInt32.ofNat bodies.length)
    (∀ v < gp.st.nextVid.toNat, LiveInTask0 preRes.escaped outSt gp.st pK tK v →
      v < st.nextVid.toNat ∧ preRes.escaped.getD v 0 = 1 ∧ UInt32.ofNat v ∈ cur.venv) ∧
    (∀ (i : Nat) (hi1 : i < items.length) (hi2 : i < tBs.length) (_hi3 : i < bodies.length)
      (hi4 : i < glNewFwd.length) (v : Nat),
      v < gp.st.nextVid.toNat →
      LiveInTask0 preRes.escaped outSt gp.st (items[i]'hi1) (tBs[i]'hi2) v →
      (v < st.nextVid.toNat ∧ preRes.escaped.getD v 0 = 1 ∧ UInt32.ofNat v ∈ cur.venv) ∨
      ((glNewFwd[i]'hi4).outerNextVid.toNat ≤ v ∧
        v < (glNewFwd[i]'hi4).outerNextVid.toNat + (glNewFwd[i]'hi4).pts.length ∧
        arrGetU0 gp.st.vslot (UInt32.ofNat v) ∈ (glNewFwd[i]'hi4).tgts)) ∧
    (∀ (i : Nat) (h1 : i < (pK :: (items ++ restPre)).length)
      (h2 : i < (tK :: (tBs ++ rest)).length) (h3 : i < (mK :: (mBs ++ restMeta)).length),
      TaskMetaOk0 ctx (preRes.nextVid.toNat + fnMaxJump) preRes.escaped outSt gp.st gp.ctrl
        ((pK :: (items ++ restPre))[i]'h1) ((tK :: (tBs ++ rest))[i]'h2)
        ((mK :: (mBs ++ restMeta))[i]'h3)) := by
  intro lT' glNewRev mK items tK tBs mBs pK
  have hsc_lt : nextSc.toNat + bodies.length < 2 ^ 32 := by
    have := h.pre_inv.nextSc_bound; rw [List.map_cons, List.length_cons, hpn_g] at this
    dsimp only [workNodeCount0, nodeCount0] at this
    have := blocksNodeCount0_ge_len bodies; have := workPreNodeCount0_ge_len restPre; omega
  have hnvb : preSt.nextVid.toNat + blocksParamLen0 bodies < 2 ^ 32 := by
    have hnv := h.pre_inv.nextVid_bound; rw [List.map_cons, hpn_g] at hnv
    have hpl := blocksParamLen0_le_binderCount0 bodies
    dsimp only [workBinderCount0, binderCount0] at hnv; omega
  have hlT_eq : lT' = glNewRev.map LblInfo0.pts ++ mCur.lT := by
    dsimp only [lT', glNewRev]
    rw [legalAddSigs0_eq_map_pts_rev]; congr 1
    rw [List.map_reverse, List.reverse_inj]
    apply List.ext_getElem (by rw [List.length_map, List.length_map, hlen_gl])
    intro i h1 h2; simp only [List.getElem_map] at h1 h2 ⊢
    exact (hgl_at i (by simp only [List.length_map] at h2; omega)
      (by simp only [List.length_map] at h1; omega)).1.symm
  obtain ⟨hlive_k, hlive_b, hitem_k⟩ := regaStep0_group_k_live h hpn_g hpv hvlen hvlt hllen hgl
    hgi hinfo_ok hwait hlive hwfk hfitk hnbk hlen_gl hgp_lenv hgp_nv hout_nv hgp_nl hgp_get_old
    hgp_pool hgp_nlo hgp_nnv hgp_ms hgp_fr hgp_vsl hgl_mem hgl_at hout_ds_old hout_ds_new hout_ds_at
    hlT_eq
  refine ⟨hlive_k, hlive_b, fun i h1 h2 h3 => ?_⟩
  cases i with
  | zero => dsimp only [List.getElem_cons_zero]; exact hitem_k
  | succ j =>
    have hlen_tBs : tBs.length = bodies.length :=
      blockTasksFwd0_len cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies hlen_gl
    have hlen_items : items.length = bodies.length :=
      (preBlockItems0_counts curPre.venv preSt.nextVid nextSc bodies).1
    have hlen_mBs : mBs.length = glNewFwd.length :=
      groupBlockMetas0_length mCur.vT lT' glNewRev mCur.gl glNewFwd
    by_cases hj_b : j < bodies.length
    · have hj1 : j < items.length := (by omega); have hj2 : j < tBs.length := (by omega)
      have hj3 : j < glNewFwd.length := (by omega); have hj4 : j < mBs.length := (by omega)
      dsimp only [List.getElem_cons_succ]
      rw [List.getElem_append_left hj1, List.getElem_append_left hj2,
        List.getElem_append_left hj4]
      exact regaStep0_group_item_block h.st_nv hpv hvlen hvlt hllen hgl hgi hinfo_ok hwait hlive
        hblocks hlen_gl hgp_lenv hgp_nv hgp_nl hgp_get_old hgp_pool hgp_nlo hgp_nnv hgp_ms hgp_fr
        hgp_vsl hgl_mem hgl_at hgl_disj hnvb hsc_lt hlT_eq hlive_b hj1 hj2 hj3 hj4 hj_b
    · have hmb_eq : mBs.length = bodies.length := hlen_mBs.trans hlen_gl
      have hj'_lt : j - bodies.length < restPre.length := (by
        simp only [List.length_cons, List.length_append] at h1; omega)
      have hj'_r : j - bodies.length < rest.length := (by
        simp only [List.length_cons, List.length_append] at h2; omega)
      have hj'_m : j - bodies.length < restMeta.length := (by
        simp only [List.length_cons, List.length_append] at h3; omega)
      dsimp only [List.getElem_cons_succ]
      rw [(List.getElem_append_right (show items.length ≤ j by omega)).trans
          (list_getElem_idx_eq (by rw [hlen_items]) _ hj'_lt),
        (List.getElem_append_right (show tBs.length ≤ j by omega)).trans
          (list_getElem_idx_eq (by rw [hlen_tBs]) _ hj'_r),
        (List.getElem_append_right (show mBs.length ≤ j by omega)).trans
          (list_getElem_idx_eq (by rw [hmb_eq]) _ hj'_m)]
      have htm := h.items_ok ((j - bodies.length) + 1) (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
      dsimp only [List.getElem_cons_succ] at htm
      refine taskMetaOk0_mono_rest htm (fun w hw1 hw2 => by
        have hds := hout_ds_new w (by rw [← h.st_nv]; exact hw1) hw2
        have hrl := hrest_lt (restPre[j - bodies.length]'hj'_lt) (List.getElem_mem hj'_lt)
        omega)
        hout_ds_old (by rw [hout_nv]; exact Nat.le_add_right _ _)
        h.st_nv (u32_ext7 (by rw [hgp_nv, hout_nv, h.st_nv])) hgp_ms hgp_pool.2.2.2.1 hgp_vsl
        (by rw [hgp_nl]; omega) hgp_get_old (fun _ _ _ _ => by rw [hgp_rem])

private theorem regaStep0_group_later_live {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest : List RegaTask0} {mCur : TaskMeta0} {restMeta : List TaskMeta0}
    {bodies : List (List Ty0 × TFlat0)} {k : TFlat0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: restPre) seenJnz st ctrl
      (cur :: rest) (mCur :: restMeta))
    {outSt : PreSt0} {gp : GroupPrepOut0} {glNewFwd : List LblInfo0}
    (hlen_gl : glNewFwd.length = bodies.length)
    (hgp_nv : gp.st.nextVid.toNat = st.nextVid.toNat + blocksParamLen0 bodies)
    (hout_nv : outSt.nextVid.toNat = preSt.nextVid.toNat + blocksParamLen0 bodies)
    (hgp_rem : gp.st.remUses = st.remUses)
    (hgp_vsl : ∀ v < st.nextVid.toNat, arrGetU0 gp.st.vslot (UInt32.ofNat v) =
      arrGetU0 st.vslot (UInt32.ofNat v))
    (hgl_disj : ∀ (i j : Nat) (hi : i < glNewFwd.length) (hj : j < glNewFwd.length),
      i ≠ j → (∀ s ∈ (glNewFwd[i]'hi).tgts, s ∉ (glNewFwd[j]'hj).tgts) ∧
        (glNewFwd[i]'hi).lbl ≠ (glNewFwd[j]'hj).lbl)
    (hout_ds_old : ∀ v < preSt.nextVid.toNat, outSt.defScope.getD v 0 = preSt.defScope.getD v 0)
    (hout_ds_new : ∀ v, preSt.nextVid.toNat ≤ v → v < outSt.nextVid.toNat →
      nextSc.toNat ≤ outSt.defScope.getD v 0 ∧
      outSt.defScope.getD v 0 < nextSc.toNat + bodies.length)
    (hrest_scopes : ∀ p ∈ restPre, p.scope ≠ curPre.scope)
    (hrest_lt : ∀ p ∈ restPre, p.scope.toNat < nextSc.toNat)
    (hlive_b : ∀ (i : Nat)
      (hi1 : i < (preBlockItems0 curPre.venv preSt.nextVid nextSc bodies).length)
      (hi2 : i < (blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies).length),
      i < bodies.length → ∀ (hi4 : i < glNewFwd.length) (v : Nat),
      v < gp.st.nextVid.toNat →
      LiveInTask0 preRes.escaped outSt gp.st
        ((preBlockItems0 curPre.venv preSt.nextVid nextSc bodies)[i]'hi1)
        ((blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies)[i]'hi2) v →
      (v < st.nextVid.toNat ∧ preRes.escaped.getD v 0 = 1 ∧ UInt32.ofNat v ∈ cur.venv) ∨
      ((glNewFwd[i]'hi4).outerNextVid.toNat ≤ v ∧
        v < (glNewFwd[i]'hi4).outerNextVid.toNat + (glNewFwd[i]'hi4).pts.length ∧
        arrGetU0 gp.st.vslot (UInt32.ofNat v) ∈ (glNewFwd[i]'hi4).tgts))
    (hgl_mem : ∀ info ∈ glNewFwd, LblInfoOk0 preRes.escaped gp.st gp.ctrl info ∧
      ctrl.nextLbl.toNat ≤ info.lbl.toNat ∧ info.lbl.toNat < gp.ctrl.nextLbl.toNat ∧
      info.outerVenv = cur.venv ∧ info.outerVT = mCur.vT ∧ info.waiting = true ∧
      info.nxt.toNat ≤ gp.nxt.toNat ∧
      (∀ s ∈ info.tgts, s.toNat < gp.nxt.toNat ∧ s ∉ gp.free ∧
        (s ∈ cur.freeSlots ∨ cur.nextSlot.toNat ≤ s.toNat))) :
    let lT' := legalAddSigs0 bodies mCur.lT; let glNewRev := glNewFwd.reverse
    let mK := TaskMeta0.mk mCur.vT lT' (glNewRev ++ mCur.gl) none
    let items := preBlockItems0 curPre.venv preSt.nextVid nextSc bodies
    let tK := RegaTask0.mk 0 k cur.venv gp.lenv gp.free gp.nxt
    let tBs := blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies
    let mBs := groupBlockMetas0 mCur.vT lT' glNewRev mCur.gl glNewFwd
    let pK := PreItem0.mk k curPre.venv (nextSc + UInt32.ofNat bodies.length)
    ∀ (i j : Nat) (hi1 : i < (pK :: (items ++ restPre)).length)
      (hi2 : i < (tK :: (tBs ++ rest)).length) (hi3 : i < (mK :: (mBs ++ restMeta)).length)
      (hj1 : j < (pK :: (items ++ restPre)).length)
      (hj2 : j < (tK :: (tBs ++ rest)).length),
      i < j → ∀ w < gp.st.nextVid.toNat,
      LiveInTask0 preRes.escaped outSt gp.st
        ((pK :: (items ++ restPre))[j]'hj1) ((tK :: (tBs ++ rest))[j]'hj2) w →
      LiveInTask0 preRes.escaped outSt gp.st
        ((pK :: (items ++ restPre))[i]'hi1) ((tK :: (tBs ++ rest))[i]'hi2) w ∨
      ∃ info ∈ ((mK :: (mBs ++ restMeta))[i]'hi3).gl,
        info.waiting = true ∧ arrGetU0 gp.st.vslot (UInt32.ofNat w) ∈ info.tgts := by
  intro lT' glNewRev mK items tK tBs mBs pK i j hi1 hi2 hi3 hj1 hj2 hij w hw hlive_j
  have hlen_tBs : tBs.length = bodies.length :=
    blockTasksFwd0_len cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies hlen_gl
  have hlen_items : items.length = bodies.length :=
    (preBlockItems0_counts curPre.venv preSt.nextVid nextSc bodies).1
  have hlen_mBs : mBs.length = glNewFwd.length :=
    groupBlockMetas0_length mCur.vT lT' glNewRev mCur.gl glNewFwd
  have hmb_eq : mBs.length = bodies.length := hlen_mBs.trans hlen_gl
  have hlen_mrest : restMeta.length = rest.length := by simpa using h.len_mw
  have hlen_rest : restPre.length = rest.length := by simpa using h.len_pw
  have hrest_live : ∀ (r : Nat) (hr1 : r < restPre.length) (hr2 : r < rest.length),
      LiveInTask0 preRes.escaped outSt gp.st (restPre[r]'hr1) (rest[r]'hr2) w →
      w < st.nextVid.toNat ∧
      LiveInTask0 preRes.escaped preSt st (restPre[r]'hr1) (rest[r]'hr2) w := by
    intro r hr1 hr2 hlv
    rcases hlv with ⟨hes, hvmem⟩ | ⟨hes, hsc_v, hpos⟩
    · have htm := h.items_ok (r + 1) (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega)
      dsimp only [List.getElem_cons_succ] at htm
      have hw_lt : w < st.nextVid.toNat := by
        have := htm.2.2.2.1 (UInt32.ofNat w) hvmem
        rwa [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hw (UInt32.toNat_lt _))] at this
      exact ⟨hw_lt, Or.inl ⟨hes, hvmem⟩⟩
    · have hw_lt : w < st.nextVid.toNat := Nat.lt_of_not_le fun hge => False.elim <| by
        have hbd := hout_ds_new w (by rw [← h.st_nv]; exact hge)
          (by rw [hout_nv, ← h.st_nv, ← hgp_nv]; exact hw)
        have hrl := hrest_lt (restPre[r]'hr1) (List.getElem_mem hr1)
        omega
      rw [hout_ds_old w (h.st_nv ▸ hw_lt)] at hsc_v; rw [hgp_rem] at hpos
      exact ⟨hw_lt, Or.inr ⟨hes, hsc_v, hpos⟩⟩
  have hcur_cov : ∀ (r : Nat) (hr1 : r < restPre.length) (hr2 : r < rest.length),
      LiveInTask0 preRes.escaped outSt gp.st (restPre[r]'hr1) (rest[r]'hr2) w →
      (w < st.nextVid.toNat ∧ preRes.escaped.getD w 0 = 1 ∧ UInt32.ofNat w ∈ cur.venv) ∨
      ∃ info ∈ mCur.gl, info.waiting = true ∧
        arrGetU0 st.vslot (UInt32.ofNat w) ∈ info.tgts := by
    intro r hr1 hr2 hlv
    obtain ⟨hw_lt, hj_old⟩ := hrest_live r hr1 hr2 hlv
    have hcov := h.later_live 0 (r + 1) (by simp) (by simp) (by simp)
      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
      (Nat.zero_lt_succ r) w hw_lt hj_old
    rcases hcov with hl0 | hwait_m
    · rcases hl0 with ⟨hes, hvmem⟩ | ⟨hes, hsc, _⟩
      · exact Or.inl ⟨hw_lt, hes, hvmem⟩
      · exfalso
        dsimp only [List.getElem_cons_zero] at hsc
        rcases hj_old with ⟨hes1, _⟩ | ⟨_, hsc_j, _⟩
        · rw [hes] at hes1; cases hes1
        · exact hrest_scopes (restPre[r]'hr1) (List.getElem_mem hr1)
            (u32_ext7 (hsc_j.trans hsc.symm))
    · exact Or.inr hwait_m
  have hvenv_sub : ∀ (idx : Nat) (hi1' : idx < items.length) (hi2' : idx < tBs.length)
      (hi3' : idx < bodies.length) (hi4' : idx < glNewFwd.length),
      w < st.nextVid.toNat → preRes.escaped.getD w 0 = 1 → UInt32.ofNat w ∈ cur.venv →
      LiveInTask0 preRes.escaped outSt gp.st (items[idx]'hi1') (tBs[idx]'hi2') w := by
    intro idx hi1' hi2' hi3' hi4' hw_lt hes hvmem
    have htb_at := blockTasksFwd0_getElem cur.venv gp.lenv gp.free gp.nxt hlen_gl hi2' hi4' hi3'
    rw [htb_at]
    exact Or.inl ⟨hes, (mem_pushFreshVids0 _ _ _ _).mpr (Or.inl hvmem)⟩
  cases j with
  | zero => omega
  | succ j0 =>
    dsimp only [List.getElem_cons_succ] at hlive_j
    by_cases hj_b : j0 < bodies.length
    · have hj1' : j0 < items.length := by omega
      have hj2' : j0 < tBs.length := by omega
      have hj3' : j0 < glNewFwd.length := by omega
      rw [List.getElem_append_left hj1', List.getElem_append_left hj2'] at hlive_j
      have hlj := hlive_b j0 hj1' hj2' hj_b hj3' w hw hlive_j
      cases i with
      | zero =>
        dsimp only [List.getElem_cons_zero, pK, tK, mK]
        rcases hlj with ⟨_, hes, hvmem⟩ | hloc
        · exact Or.inl (Or.inl ⟨hes, hvmem⟩)
        · exact Or.inr ⟨glNewFwd[j0]'hj3',
            List.mem_append_left _ (List.mem_reverse.mpr (List.getElem_mem hj3')),
            (hgl_mem _ (List.getElem_mem hj3')).2.2.2.2.2.1, hloc.2.2⟩
      | succ i0 =>
        have hi_b : i0 < bodies.length := by omega
        have hi1' : i0 < items.length := by omega
        have hi2' : i0 < tBs.length := by omega
        have hi3' : i0 < glNewFwd.length := by omega
        have hi4' : i0 < mBs.length := by omega
        dsimp only [List.getElem_cons_succ]
        rw [List.getElem_append_left hi1', List.getElem_append_left hi2',
          List.getElem_append_left hi4']
        have hmb_at := groupBlockMetas0_getElem mCur.vT lT' glNewRev mCur.gl hi4' hi3'
        rw [hmb_at]; dsimp only
        rcases hlj with ⟨hw_lt, hes, hvmem⟩ | hloc
        · exact Or.inl (hvenv_sub i0 hi1' hi2' hi_b hi3' hw_lt hes hvmem)
        · have hne_ij : i0 ≠ j0 := by omega
          have hne_lbl : (glNewFwd[j0]'hj3').lbl ≠ (glNewFwd[i0]'hi3').lbl :=
            fun he => (hgl_disj i0 j0 hi3' hj3' hne_ij).2 he.symm
          have hcw_mem : (glNewFwd[j0]'hj3') ∈
              clearWait (glNewFwd[i0]'hi3').lbl glNewRev := by
            dsimp only [clearWait]
            refine List.mem_map.mpr ⟨glNewFwd[j0]'hj3',
              List.mem_reverse.mpr (List.getElem_mem hj3'), by simp [hne_lbl]⟩
          exact Or.inr ⟨glNewFwd[j0]'hj3', List.mem_append_left _ hcw_mem,
            (hgl_mem _ (List.getElem_mem hj3')).2.2.2.2.2.1, hloc.2.2⟩
    · have hj_r1 : j0 - bodies.length < restPre.length := by
        simp only [List.length_cons, List.length_append] at hj1; omega
      have hj_r2 : j0 - bodies.length < rest.length := by
        simp only [List.length_cons, List.length_append] at hj2; omega
      rw [(List.getElem_append_right (show items.length ≤ j0 by omega)).trans
          (list_getElem_idx_eq (by rw [hlen_items]) _ hj_r1),
        (List.getElem_append_right (show tBs.length ≤ j0 by omega)).trans
          (list_getElem_idx_eq (by rw [hlen_tBs]) _ hj_r2)] at hlive_j
      cases i with
      | zero =>
        dsimp only [List.getElem_cons_zero, pK, tK, mK]
        rcases hcur_cov (j0 - bodies.length) hj_r1 hj_r2 hlive_j
          with ⟨_, hes, hvmem⟩ | ⟨info, hm, hwt, hsl⟩
        · exact Or.inl (Or.inl ⟨hes, hvmem⟩)
        · have hw_lt := (hrest_live (j0 - bodies.length) hj_r1 hj_r2 hlive_j).1
          exact Or.inr ⟨info, List.mem_append_right _ hm, hwt,
            by rw [hgp_vsl w hw_lt]; exact hsl⟩
      | succ i0 =>
        dsimp only [List.getElem_cons_succ]
        by_cases hi_b : i0 < bodies.length
        · have hi1' : i0 < items.length := by omega
          have hi2' : i0 < tBs.length := by omega
          have hi3' : i0 < glNewFwd.length := by omega
          have hi4' : i0 < mBs.length := by omega
          rw [List.getElem_append_left hi1', List.getElem_append_left hi2',
            List.getElem_append_left hi4']
          rw [groupBlockMetas0_getElem mCur.vT lT' glNewRev mCur.gl hi4' hi3']; dsimp only
          rcases hcur_cov (j0 - bodies.length) hj_r1 hj_r2 hlive_j
            with ⟨hw_lt, hes, hvmem⟩ | ⟨info, hm, hwt, hsl⟩
          · exact Or.inl (hvenv_sub i0 hi1' hi2' hi_b hi3' hw_lt hes hvmem)
          · have hw_lt := (hrest_live (j0 - bodies.length) hj_r1 hj_r2 hlive_j).1
            exact Or.inr ⟨info, List.mem_append_right _ hm, hwt,
              by rw [hgp_vsl w hw_lt]; exact hsl⟩
        · have hi_r1 : i0 - bodies.length < restPre.length := by
            simp only [List.length_cons, List.length_append] at hi1; omega
          have hi_r2 : i0 - bodies.length < rest.length := by
            simp only [List.length_cons, List.length_append] at hi2; omega
          have hi_r3 : i0 - bodies.length < restMeta.length := by
            simp only [List.length_cons, List.length_append] at hi3; omega
          rw [(List.getElem_append_right (show items.length ≤ i0 by omega)).trans
              (list_getElem_idx_eq (by rw [hlen_items]) _ hi_r1),
            (List.getElem_append_right (show tBs.length ≤ i0 by omega)).trans
              (list_getElem_idx_eq (by rw [hlen_tBs]) _ hi_r2),
            (List.getElem_append_right (show mBs.length ≤ i0 by omega)).trans
              (list_getElem_idx_eq (by rw [hmb_eq]) _ hi_r3)]
          obtain ⟨hw_lt, hj_old⟩ := hrest_live (j0 - bodies.length) hj_r1 hj_r2 hlive_j
          have hcov := h.later_live ((i0 - bodies.length) + 1) ((j0 - bodies.length) + 1)
            (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
            (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
            (by simp only [List.length_cons]; omega) (by omega) w hw_lt hj_old
          dsimp only [List.getElem_cons_succ] at hcov
          rcases hcov with hl_old | ⟨info, hm, hwt, hsl⟩
          · left
            rcases hl_old with ⟨hes, hvmem⟩ | ⟨hes, hsc, hpos⟩
            · exact Or.inl ⟨hes, hvmem⟩
            · refine Or.inr ⟨hes, ?_, by rwa [hgp_rem]⟩
              rw [hout_ds_old w (h.st_nv ▸ hw_lt)]; exact hsc
          · right; exact ⟨info, hm, hwt, by rw [hgp_vsl w hw_lt]; exact hsl⟩

theorem regaStep0_group {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest : List RegaTask0} {mCur : TaskMeta0} {restMeta : List TaskMeta0}
    {bodies : List (List Ty0 × TFlat0)} {k : TFlat0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: restPre) seenJnz st ctrl
      (cur :: rest) (mCur :: restMeta))
    (hnd : cur.node = .group bodies k) :
    let st0 := regaPrependLbl0 cur st ctrl
    let ls := regaStep0 preRes.escaped cur st0 ctrl rest
    let preSt1 := preNoteNode0 curPre.scope curPre.venv curPre.node preSt
    let out := preStepPush0 curPre preSt1 nextSc restPre
    let gp := regaPrepGroup0 bodies cur.venv
      (GroupPrepOut0.mk cur.lenv st0 ctrl cur.freeSlots cur.nextSlot [])
    ∃ (glNewFwd : List LblInfo0),
      let lT' := legalAddSigs0 bodies mCur.lT
      let mK := TaskMeta0.mk mCur.vT lT' (glNewFwd.reverse ++ mCur.gl) none
      let mBs := groupBlockMetas0 mCur.vT lT' glNewFwd.reverse mCur.gl glNewFwd
      RegaStepInv0 ctx fnIdx fnMaxJump preRes out.nextScope out.st out.work seenJnz
        ls.st ls.ctrl ls.work ((mK :: mBs) ++ restMeta) ∧
      ls.st = gp.st ∧ ls.ctrl = gp.ctrl ∧
      ls.work = RegaTask0.mk 0 k cur.venv gp.lenv gp.free gp.nxt ::
        (blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies ++ rest) ∧
      glNewFwd.length = bodies.length ∧
      gp.st.nextVid.toNat = st.nextVid.toNat + blocksParamLen0 bodies ∧
      (∀ v < st.nextVid.toNat, arrGetU0 ls.st.vslot (UInt32.ofNat v) =
        arrGetU0 st.vslot (UInt32.ofNat v)) ∧
      (∀ inf ∈ glNewFwd, inf.outerVenv = cur.venv ∧ inf.outerVT = mCur.vT) ∧
      (∀ i (h1 : i < glNewFwd.length) (h2 : i < bodies.length),
        (glNewFwd[i]'h1).pts = (bodies[i]'h2).1 ∧
        (glNewFwd[i]'h1).outerNextVid.toNat = blockVidOffset0 st.nextVid.toNat bodies i) := by
  intro st0 ls preSt1 out gp
  have hcur_ok := h.items_ok 0 (by simp) (by simp) (by simp)
  dsimp only [List.getElem_cons_zero] at hcur_ok
  obtain ⟨hpn, hpv, hvlen, hvlt, hllen, hgl, hgi, hwf, hfit, hnb, hpool, hnxt_nv,
    hinfo_ok, hwait, hentry, hlive⟩ := hcur_ok
  have hpn_g : curPre.node = .group bodies k := hpn.trans hnd
  rw [hnd] at hwf hfit hnb
  have hfit_bs : blocksSigLensFitU32 bodies = true := by
    dsimp only [TFlat0.sigLensFitU32] at hfit; exact (Bool.and_eq_true _ _ |>.mp hfit).1
  obtain ⟨hwfk, hfitk, hnbk, hblocks⟩ := wfNode0_group_inv hwf hfit hnb
  have hpre_all := regaStep0_group_pre h hpn_g hpv hvlen hvlt hwfk hfitk hnbk hfit_bs hblocks
  obtain ⟨hpreSt1, hout, hpout_sc, hpout_nv, hsc_nb, hsc_nb1, hout_ds_old, hout_ds_new,
    hpre_inv', hpre_run'⟩ := hpre_all
  let pOut := prePushGroup0 bodies curPre.venv (PreOut0.mk preSt nextSc [])
  let items := preBlockItems0 curPre.venv preSt.nextVid nextSc bodies
  let pK := PreItem0.mk k curPre.venv (nextSc + UInt32.ofNat bodies.length)
  have hout_rw : out = PreOut0.mk pOut.st (nextSc + UInt32.ofNat bodies.length + 1)
      (pK :: (items ++ restPre)) := hout
  have hrest_scopes : ∀ p ∈ restPre, p.scope ≠ curPre.scope := by
    have hnd_sc := h.pre_inv.scopes_nodup
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd_sc
    exact hnd_sc.1
  have hrest_lt : ∀ p ∈ restPre, p.scope.toNat < nextSc.toNat := fun p hp =>
    h.pre_inv.scopes_lt p (List.mem_cons_of_mem _ hp)
  have hst0_eqs : st0.nextVid = st.nextVid ∧ st0.maxSlots = st.maxSlots ∧
      st0.vslot = st.vslot ∧ st0.remUses = st.remUses := by
    dsimp only [st0, regaPrependLbl0]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  let gp0 := GroupPrepOut0.mk cur.lenv st0 ctrl cur.freeSlots cur.nextSlot []
  have hst_bd_step : st.nextVid.toNat + blocksParamLen0 bodies ≤ preRes.nextVid.toNat := by
    have htot := h.preRes_uses_lt_bd
    have hpl := blocksParamLen0_le_binderCount0 bodies
    rw [List.map_cons, hnd] at htot; dsimp only [workBinderCount0, binderCount0] at htot; omega
  have hnl_bd : ctrl.nextLbl.toNat + bodies.length < 2 ^ 31 := by
    have hnl := h.ctrl_nl; have hge_b := blocksNodeCount0_ge_len bodies
    have hge_r := workTaskNodeCount0_ge_len rest
    rw [List.map_cons, List.length_cons, hnd] at hnl
    dsimp only [workNodeCount0, nodeCount0] at hnl; omega
  have hgp_all := regaPrepGroup0_spec bodies cur.venv mCur.vT gp0 (preRes.nextVid.toNat + fnMaxJump)
    preRes.escaped st.nextVid hvlen hvlt (by rw [hst0_eqs.1]; exact Nat.le_refl _) hfit_bs
    (by rw [hst0_eqs.1, hst0_eqs.2.2.1]; exact h.st_vslot_sz)
    (by rw [hst0_eqs.1]; have := h.preRes_nv; omega)
    ⟨hpool.1, hpool.2.1, by rw [hst0_eqs.2.1]; exact hpool.2.2.1,
      by rw [hst0_eqs.2.1]; exact h.st_maxSl_le, hpool.2.2.2.2⟩
    (by dsimp only [gp0]; omega) (by rw [hst0_eqs.1]; exact hnxt_nv) h.ctrl_nl.1 hnl_bd
    h.seenJnz_ctrl
    (fun w hw hesc hwmem => by
      rw [hst0_eqs.2.2.1]
      have hlc := hlive w hw (Or.inl ⟨hesc, hwmem⟩)
      exact ⟨hlc.1, hlc.2.1⟩)
  dsimp only at hgp_all
  obtain ⟨glNewFwd, hlen_gl, hgp_lenv, hgp_metas, hgp_nv, hgp_vsz, hgp_rem, hgp_rd, hgp_fn,
    hgp_nl, hgp_csz, hgp_get_old, hgp_pool, hgp_nlo, hgp_nhi, hgp_nnv, hgp_ms, hgp_fr, hgp_vsl,
    _, hgl_mem, hgl_at, hgl_disj⟩ := hgp_all
  rw [hst0_eqs.1] at hgp_nv; rw [hst0_eqs.2.1] at hgp_ms; rw [hst0_eqs.2.2.2] at hgp_rem
  have hgp_vsl' : ∀ v < st.nextVid.toNat, arrGetU0 gp.st.vslot (UInt32.ofNat v) =
      arrGetU0 st.vslot (UInt32.ofNat v) := fun v hv => by
    rw [hgp_vsl v (by rw [hst0_eqs.1]; exact hv), hst0_eqs.2.2.1]
  have hgp_metas' : gp.metas = (blockMetasFwd0 cur.venv glNewFwd bodies).reverse := by
    rw [hgp_metas]; dsimp only [gp0]; rw [List.append_nil]
  let glNewRev := glNewFwd.reverse; let lT' := legalAddSigs0 bodies mCur.lT
  let mK := TaskMeta0.mk mCur.vT lT' (glNewFwd.reverse ++ mCur.gl) none
  let tK := RegaTask0.mk 0 k cur.venv gp.lenv gp.free gp.nxt
  let tBs := blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies
  let mBs := groupBlockMetas0 mCur.vT lT' glNewRev mCur.gl glNewFwd
  have hls_eq : ls.st = gp.st ∧ ls.ctrl = gp.ctrl ∧ ls.work = tK :: (tBs ++ rest) := by
    dsimp only [ls, regaStep0]; rw [hnd]
    dsimp only [stepGroupFinish0, stepGroupPrep0, groupEnqCont0]
    rw [show regaPrepGroup0 bodies cur.venv ⟨cur.lenv, st0, ctrl, cur.freeSlots, cur.nextSlot, []⟩
      = gp from rfl, hgp_metas', regaEnqueueGroup0_eq, blockTasksFwd0_eq]
    exact ⟨rfl, rfl, rfl⟩
  have hlen_tBs : tBs.length = bodies.length := blockTasksFwd0_len _ _ _ _ _ _ hlen_gl
  have hlen_items : items.length = bodies.length := (preBlockItems0_counts ..).1
  have hlen_rest : restPre.length = rest.length := by simpa using h.len_pw
  have hlen_mrest : restMeta.length = rest.length := by simpa using h.len_mw
  have hpre_nv_bd : preSt.nextVid.toNat + blocksParamLen0 bodies < 2 ^ 31 := by
    have hnb := h.pre_inv.nextVid_bound; have hpl := blocksParamLen0_le_binderCount0 bodies
    rw [List.map_cons, hpn_g] at hnb; dsimp only [workBinderCount0, binderCount0] at hnb; omega
  have hout_ds_at := prePushGroup0_defScope_at curPre.venv bodies preSt nextSc [] hfit_bs
    (by omega) (by
      have hns := h.pre_inv.nextSc_bound; rw [List.map_cons, List.length_cons, hpn_g] at hns
      dsimp only [workNodeCount0, nodeCount0] at hns
      have := blocksNodeCount0_ge_len bodies; have := workPreNodeCount0_ge_len restPre; omega)
    h.pre_inv.defScope_sz h.pre_inv.uses_sz h.pre_inv.escaped_sz
  have hgl_at' : ∀ i h1 h2, (glNewFwd[i]'h1).pts = (bodies[i]'h2).1 ∧
      (glNewFwd[i]'h1).outerNextVid.toNat = blockVidOffset0 st.nextVid.toNat bodies i := by
    simpa only [gp0, hst0_eqs.1] using hgl_at
  have hitems_ok_all := regaStep0_group_items_ok h hpn_g hpv hvlen hvlt hllen hgl hgi hpool hnxt_nv
    hinfo_ok hwait hlive hwfk hfitk hnbk hblocks hlen_gl hgp_lenv hgp_nv hpout_nv hgp_rem
    hgp_nl hgp_get_old hgp_pool hgp_nlo hgp_nnv hgp_ms hgp_fr hgp_vsl' hgl_mem hgl_at' hgl_disj
    hout_ds_old hout_ds_new hout_ds_at hrest_lt
  have hlater := regaStep0_group_later_live (k := k) h hlen_gl hgp_nv hpout_nv hgp_rem hgp_vsl'
    hgl_disj hout_ds_old hout_ds_new hrest_scopes hrest_lt hitems_ok_all.2.1 hgl_mem
  have hsub' := preRunAux0_sub_active hpre_inv' hpre_run'
  have hsc_b32 : nextSc.toNat + bodies.length < 2 ^ 32 := by rw [← hsc_nb]; exact UInt32.toNat_lt _
  have hp_items_sc := (preBlockItems0_ok (ctx := ctx) (vT := mCur.vT)
    (lT' := lT') (venv := curPre.venv) (maxVid := pOut.st.nextVid.toNat)
    (bodies := bodies) (nv := preSt.nextVid) (sc := nextSc) (by rw [hpv, hvlen])
    (fun w hm => by rw [hpv] at hm; exact h.st_nv ▸ hvlt w hm)
    (by rw [hpout_nv]; exact Nat.le_refl _) (UInt32.toNat_lt _) hsc_b32 hblocks).2.1
  have hst_rem_active' : ∀ v < gp.st.nextVid.toNat, preRes.escaped.getD v 0 = 0 →
      ActiveDefScope0 out.st out.work v → gp.st.remUses.getD v 0 =
        sameScopeSpineSum0 (UInt32.ofNat v) (out.st.defScope.getD v 0)
          out.st.nextVid out.work := by
    intro v hv hesc hact; rw [hout_rw] at hact ⊢; dsimp only at hact ⊢; rw [hgp_rem]
    by_cases hv_old : v < st.nextVid.toNat
    · have hds_v := hout_ds_old v (h.st_nv ▸ hv_old); rw [hds_v]
      have hdl := h.pre_inv.defScope_lt v (h.st_nv ▸ hv_old)
      obtain ⟨q, hq, hq_sc⟩ : ∃ q ∈ restPre, q.scope.toNat = preSt.defScope.getD v 0 := by
        obtain ⟨q, hq, hq_sc⟩ := hact.2; rw [hds_v] at hq_sc
        rcases List.mem_cons.mp hq with rfl | hq1
        · dsimp only [pK] at hq_sc; rw [hsc_nb] at hq_sc; omega
        · rcases List.mem_append.mp hq1 with hq2 | hq3
          · have := hp_items_sc q hq2; omega
          · exact ⟨q, hq3, hq_sc⟩
      have hact0 : ActiveDefScope0 preSt (curPre :: restPre) v :=
        ⟨h.st_nv ▸ hv_old, q, List.mem_cons_of_mem _ hq, hq_sc⟩
      have hsc_ne : preSt.defScope.getD v 0 ≠ curPre.scope.toNat := fun he =>
        hrest_scopes q hq (u32_ext7 (by omega))
      have hne_k : preSt.defScope.getD v 0 ≠ (nextSc + UInt32.ofNat bodies.length).toNat := by
        rw [hsc_nb]; omega
      have hzero_bs : sameScopeSpineSum0 (UInt32.ofNat v) (preSt.defScope.getD v 0)
          pOut.st.nextVid items = 0 :=
        sameScopeSpineSum0_eq_zero fun p hp => by have := hp_items_sc p hp; omega
      have hrest_congr := sameScopeSpineSum0_congr_nv (vid := UInt32.ofNat v)
        (ds := preSt.defScope.getD v 0) (nv₁ := preSt.nextVid) (nv₂ := pOut.st.nextVid)
        (work := restPre) (by rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hv_old
          (UInt32.toNat_lt _))]; exact h.st_nv ▸ hv_old) (by rw [hpout_nv]; omega)
        (by rw [hpout_nv]; have hnb := h.pre_inv.nextVid_bound
            have hpl := blocksParamLen0_le_binderCount0 bodies; rw [List.map_cons, hpn_g] at hnb
            dsimp only [workBinderCount0, binderCount0] at hnb; omega)
      rw [h.st_rem_active v hv_old hesc hact0]; dsimp only [sameScopeSpineSum0, pK]
      rw [sameScopeSpineSum0_append]
      simp only [hsc_ne, hne_k, ↓reduceIte, Nat.zero_add, hzero_bs, hrest_congr]
    · have hv_pre := Nat.lt_of_lt_of_le hv (by rw [hgp_nv]; exact hst_bd_step)
      rw [h.st_rem_future v (Nat.le_of_not_lt hv_old) hv_pre]
      have hout_eq : preStepPush0 curPre (preNoteNode0 curPre.scope curPre.venv
          curPre.node preSt) nextSc restPre = out := rfl
      have hu_eq := hsub'.1.2.2.2.2.2 v (by
        rw [hout_eq, hout_rw]; dsimp only; rw [hpout_nv, ← h.st_nv, ← hgp_nv]; exact hv)
      rw [hout_eq, hout_rw] at hu_eq; dsimp only at hu_eq
      have hesc_v := (prePushGroup0_spec curPre.venv bodies preSt nextSc [] hfit_bs (by omega)
        hsc_b32 h.pre_inv.defScope_sz h.pre_inv.uses_sz h.pre_inv.escaped_sz).2.2.2.2.2.2.2.2.1 v
      simp only [show ¬ v < preSt.nextVid.toNat from h.st_nv ▸ hv_old, ↓reduceIte] at hesc_v
      rw [hesc_v, Nat.zero_add] at hu_eq; exact hu_eq
  have hw_len : out.work.length = (pK :: (items ++ restPre)).length := by simp [hout_rw]
  have hl_len : ls.work.length = (tK :: (tBs ++ rest)).length := by simp [hls_eq.2.2]
  refine ⟨glNewFwd,
    { preRes_nv := h.preRes_nv, preRes_ds_sz := h.preRes_ds_sz, preRes_us_sz := h.preRes_us_sz
      preRes_es_sz := h.preRes_es_sz, preRes_es_bit := h.preRes_es_bit, maxBd_lt := h.maxBd_lt
      preRes_us_bd := h.preRes_us_bd, pre_inv := hpre_inv', pre_run := hpre_run'
      len_pw := by rw [hout_rw, hls_eq.2.2]; simp only [List.length_cons, List.length_append,
        hlen_items, hlen_tBs, hlen_rest]
      len_mw := by rw [hls_eq.2.2]; simp only [List.length_cons, List.length_append,
        groupBlockMetas0_length, hlen_tBs, hlen_gl, hlen_mrest]; omega
      seenJnz_ctrl := by rw [hls_eq.2.1]; exact hgp_csz
      maxJump_bd := by
        rw [hls_eq.2.2]; have hm := h.maxJump_bd; rw [List.map_cons, hnd] at hm
        simp only [List.map_cons, List.map_append]; dsimp only [workMaxJumpArity0] at hm ⊢
        rw [workMaxJumpArity0_append, blockTasksFwd0_map_node _ _ _ _ _ _ hlen_gl,
          workMaxJumpArity0_map_snd]; dsimp only [maxJumpArity0, tK] at hm ⊢; omega
      ctrl_fn := by rw [hls_eq.2.1, hgp_fn]; dsimp only [gp0]; exact h.ctrl_fn
      ctrl_nl := by
        rw [hls_eq.2.1, hls_eq.2.2]; have hnl := h.ctrl_nl
        rw [List.map_cons, List.length_cons, hnd] at hnl
        simp only [List.map_cons, List.map_append, List.length_cons, List.length_append]
        dsimp only [workNodeCount0] at hnl ⊢
        rw [workNodeCount0_append, blockTasksFwd0_map_node _ _ _ _ _ _ hlen_gl, hgp_nl]
        have hbn := workTaskNodeCount0_ge_len rest; dsimp only [nodeCount0, tK, gp0] at hnl ⊢
        rw [hlen_tBs, workNodeCount0_map_snd]; exact ⟨by omega, by omega, by omega⟩
      st_nv := by
        rw [hls_eq.1, hout_rw]; dsimp only; exact u32_ext7 (by rw [hgp_nv, hpout_nv, h.st_nv])
      st_vslot_sz := by rw [hls_eq.1]; exact hgp_vsz
      st_rem_sz := by rw [hls_eq.1, hgp_rem]; exact h.st_rem_sz
      st_maxSl_le := by rw [hls_eq.1]; exact hgp_pool.2.2.2.1
      st_rem_le := fun v hv => by rw [hls_eq.1, hgp_rem]; exact h.st_rem_le v hv
      st_rem_future := fun v h1 h2 => by
        rw [hls_eq.1, hgp_nv] at h1; rw [hls_eq.1, hgp_rem]; exact h.st_rem_future v (by omega) h2
      st_rem_active := fun v hv hesc hact => by
        rw [hls_eq.1] at hv ⊢; exact hst_rem_active' v hv hesc hact
      items_ok := fun i hi1 hi2 hi3 => by
        rw [show out.work[i] = (pK :: (items ++ restPre))[i]'(hw_len ▸ hi1) from by
            simp [hout_rw, pK, items],
          show ls.work[i] = (tK :: (tBs ++ rest))[i]'(hl_len ▸ hi2) from by simp [hls_eq.2.2],
          show out.st = pOut.st from by rw [hout_rw], hls_eq.1, hls_eq.2.1]
        exact hitems_ok_all.2.2 i (hw_len ▸ hi1) (hl_len ▸ hi2) hi3
      later_live := fun i j hi1 hi2 hi3 hj1 hj2 hij w hw hlive_j => by
        rw [hls_eq.1] at hw; have hout_st : out.st = pOut.st := by rw [hout_rw]
        rw [show out.work[j] = (pK :: (items ++ restPre))[j]'(hw_len ▸ hj1) from by
            simp [hout_rw, pK, items],
          show ls.work[j] = (tK :: (tBs ++ rest))[j]'(hl_len ▸ hj2) from by simp [hls_eq.2.2],
          hout_st, hls_eq.1] at hlive_j
        rw [show out.work[i] = (pK :: (items ++ restPre))[i]'(hw_len ▸ hi1) from by
            simp [hout_rw, pK, items],
          show ls.work[i] = (tK :: (tBs ++ rest))[i]'(hl_len ▸ hi2) from by simp [hls_eq.2.2],
          hout_st, hls_eq.1]
        exact hlater i j (hw_len ▸ hi1) (hl_len ▸ hi2) hi3 (hw_len ▸ hj1) (hl_len ▸ hj2)
          hij w hw hlive_j },
    hls_eq.1, hls_eq.2.1, hls_eq.2.2, hlen_gl, hgp_nv, fun v hv => hls_eq.1 ▸ hgp_vsl' v hv,
    fun inf hm => ⟨(hgl_mem inf hm).2.2.2.1, (hgl_mem inf hm).2.2.2.2.1⟩, hgl_at'⟩

theorem regaStep0_lockstep_head {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest : List RegaTask0} {mCur : TaskMeta0} {restMeta : List TaskMeta0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: restPre) seenJnz st ctrl
      (cur :: rest) (mCur :: restMeta)) :
    let st0 := regaPrependLbl0 cur st ctrl
    let ls := regaStep0 preRes.escaped cur st0 ctrl rest
    let preSt1 := preNoteNode0 curPre.scope curPre.venv curPre.node preSt
    let out := preStepPush0 curPre preSt1 nextSc restPre
    ∃ (seenJnz' : Bool) (headMeta : List TaskMeta0),
      RegaStepInv0 ctx fnIdx fnMaxJump preRes out.nextScope out.st out.work seenJnz'
        ls.st ls.ctrl ls.work (headMeta ++ restMeta) := by
  cases hnd : cur.node with
  | tailCall _ _ _ | jump _ _ | ret _ | exit _ _ _ | hlt =>
    exact ⟨seenJnz, [], regaStep0_term h (by simp [isTerm0, hnd])⟩
  | jnz c t e =>
    let mB := TaskMeta0.mk mCur.vT mCur.lT mCur.gl none
    exact ⟨true, [mB, mB], regaStep0_jnz h hnd⟩
  | group bodies k =>
    obtain ⟨_, h', _⟩ := regaStep0_group h hnd
    exact ⟨seenJnz, _, h'⟩
  | let1 _ _ _ | let2Umulw64 _ _ _ | load _ _ _ | store _ _ _ _ | call _ _ _ _ _ =>
    let m0 := TaskMeta0.mk (legalNextVenv0 cur.node mCur.vT) mCur.lT mCur.gl none
    exact ⟨seenJnz, [m0], regaStep0_lin h (by simp [isTerm0, hnd])
      (fun _ _ _ he => by rw [hnd] at he; cases he)
      (fun _ _ he => by rw [hnd] at he; cases he)⟩

theorem regaStep0_lockstep {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest : List RegaTask0} {mCur : TaskMeta0} {restMeta : List TaskMeta0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: restPre) seenJnz st ctrl
      (cur :: rest) (mCur :: restMeta)) :
    let st0 := regaPrependLbl0 cur st ctrl
    let ls := regaStep0 preRes.escaped cur st0 ctrl rest
    let preSt1 := preNoteNode0 curPre.scope curPre.venv curPre.node preSt
    let out := preStepPush0 curPre preSt1 nextSc restPre
    ∃ (seenJnz' : Bool) (metas' : List TaskMeta0),
      RegaStepInv0 ctx fnIdx fnMaxJump preRes out.nextScope out.st out.work seenJnz'
        ls.st ls.ctrl ls.work metas' := by
  obtain ⟨seenJnz', headMeta, h'⟩ := regaStep0_lockstep_head h
  exact ⟨seenJnz', headMeta ++ restMeta, h'⟩

theorem regaRunAux0_lockstep :
    ∀ (N : Nat) (fuel : UInt32) (ctx : LegalCtx0) (fnIdx : UInt32) (fnMaxJump : Nat)
      (preRes : PreSt0) (nextSc : UInt32) (preSt : PreSt0) (preWork : List PreItem0)
      (seenJnz : Bool) (st : RegaSt0) (ctrl : CtrlSt0) (work : List RegaTask0)
      (metas : List TaskMeta0),
      workNodeCount0 (work.map RegaTask0.node) = N → N ≤ fuel.toNat →
      RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt preWork seenJnz st ctrl work metas →
      let r := regaRunAux0 fuel preRes.escaped st ctrl work
      r.1.nextVid = preRes.nextVid ∧
      r.1.vslot.size = preRes.nextVid.toNat ∧
      r.1.maxSlots.toNat ≤ preRes.nextVid.toNat + fnMaxJump ∧
      r.2.fnIdx = fnIdx ∧
      1 ≤ r.2.nextLbl.toNat ∧ r.2.nextLbl.toNat < 2 ^ 31 := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro fuel ctx fnIdx fnMaxJump preRes nextSc preSt preWork seenJnz st ctrl work metas
      hN hle h
    cases work with
    | nil =>
      subst hN
      have hpw_nil : preWork = [] := List.eq_nil_of_length_eq_zero h.len_pw
      subst hpw_nil
      have hr : regaRunAux0 fuel preRes.escaped st ctrl [] = (st, ctrl) :=
        regaRunAux0_nil fuel preRes.escaped st ctrl
      rw [hr]
      have hbd := h.preRes_uses_lt_bd
      rw [List.map_nil] at hbd; dsimp only [workBinderCount0] at hbd; rw [Nat.add_zero] at hbd
      have hnv_eq : st.nextVid = preRes.nextVid := u32_ext7 hbd
      have hnl := h.ctrl_nl
      rw [List.map_nil] at hnl; dsimp only [workNodeCount0] at hnl; rw [Nat.add_zero] at hnl
      exact ⟨hnv_eq, h.st_vslot_sz.trans hbd, h.st_maxSl_le, h.ctrl_fn, hnl.1,
        by dsimp only; rw [List.length_nil] at hnl; omega⟩
    | cons cur rest =>
      cases preWork with
      | nil => have := h.len_pw; simp at this
      | cons curPre restPre =>
        cases metas with
        | nil => have := h.len_mw; simp at this
        | cons mCur restMeta =>
          have hpos : 0 < N := by
            rw [← hN, List.map_cons]; dsimp only [workNodeCount0]
            have := nodeCount0_pos cur.node; omega
          have hfne : fuel ≠ 0 := fun hz => by
            have := congrArg UInt32.toNat hz; simp at this; omega
          have hsub : (fuel - 1).toNat = fuel.toNat - 1 := u32_sub1_toNat7 (by omega)
          let st0 := regaPrependLbl0 cur st ctrl
          let ls := regaStep0 preRes.escaped cur st0 ctrl rest
          have hdef_eq : regaRunAux0 fuel preRes.escaped st ctrl (cur :: rest) =
              regaRunAux0 (fuel - 1) preRes.escaped ls.st ls.ctrl ls.work :=
            regaRunAux0_succ hfne preRes.escaped st ctrl cur rest
          have hcnt : workNodeCount0 (ls.work.map RegaTask0.node) + 1 = N := by
            rw [← hN]
            simpa only [ls, List.map_cons] using
              regaWorkNodeCount0_children preRes.escaped cur st0 ctrl rest
          have hlt_N : workNodeCount0 (ls.work.map RegaTask0.node) < N := by omega
          obtain ⟨seenJnz', metas', h'⟩ := regaStep0_lockstep h
          dsimp only
          rw [hdef_eq]
          exact ih (workNodeCount0 (ls.work.map RegaTask0.node)) hlt_N (fuel - 1) ctx fnIdx
            fnMaxJump preRes _ _ _ seenJnz' ls.st ls.ctrl ls.work metas' rfl (by omega) h'

theorem compileFn0_maxSlots_lt {ctx : LegalCtx0} (fnIdx : UInt32) (fn : TFlatFn0)
    (hwf : WfNode0 ctx (pushTys0 fn.as []) [] fn.body) (hg : fn.okGuardsFull = true) :
    (compileFn0 fnIdx fn).2.toNat ≤ fn.as.length + binderCount0 fn.body + maxJumpArity0 fn.body ∧
    (compileFn0 fnIdx fn).2.toNat + 1 < 2 ^ 31 := by
  have hpre := compileFnPre0_inv hwf hg
  dsimp only at hpre
  have hinv0 := regaStepInv0_init fnIdx fn hwf hg
  dsimp only at hinv0
  have hbd := TFlatFn0.okGuardsFull_boundsFitU32 hg
  simp only [TFlatFn0.boundsFitU32, Bool.and_eq_true, decide_eq_true_eq] at hbd
  have hrun := regaRunAux0_lockstep (nodeCount0 fn.body) 0x7fffffff ctx fnIdx
    (maxJumpArity0 fn.body) (compileFnPre0 fn) 1 (preInit0 fn.as).2 _ false _ _ _ _
    (by rw [List.map_singleton]; dsimp only [workNodeCount0]; exact Nat.add_zero _)
    (by change nodeCount0 fn.body ≤ 2147483647; omega) hinv0
  dsimp only at hrun
  dsimp only [compileFn0, compileFnFinish0]
  rw [← regaRunAux0_fst_eq_regaWorkLoop0]
  have hms := hrun.2.2.1
  rw [hpre.2.1] at hms
  exact ⟨hms, by omega⟩

/-! ## 1. Pure Environment, Canonical 64-Bit Value, & ABI Register Equivalences -/

theorem u32_ofNat_toNat_lt9 {n : Nat} (h : n < 2 ^ 32) :
    (UInt32.ofNat n).toNat = n := by
  rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt h]

private theorem u32_ofNat_succ9 {n : Nat} (h : n + 1 < 2 ^ 32) :
    UInt32.ofNat (n + 1) = UInt32.ofNat n + 1 := by
  apply u32_ext7
  rw [UInt32.toNat_add, UInt32.toNat_one, u32_ofNat_toNat_lt9 h,
    u32_ofNat_toNat_lt9 (by omega), Nat.mod_eq_of_lt h]

theorem u32_add_ofNat_succ9 (a : UInt32) (k : Nat) :
    a + UInt32.ofNat (k + 1) = (a + 1) + UInt32.ofNat k := by
  apply u32_ext7
  rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_one,
    u32_toNat_ofNat7, u32_toNat_ofNat7, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_mod_mod,
    Nat.add_assoc, Nat.add_comm k 1]

private theorem listGetD_eq_getElem9 {α : Type} :
    ∀ (xs : List α) (d : α) (i : Nat) (hi : i < xs.length), xs.getD i d = xs[i]'hi
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, d, k + 1, hi => listGetD_eq_getElem9 xs d k (Nat.lt_of_succ_lt_succ hi)

private theorem listGet?_eq_some_iff9 {α : Type} :
    ∀ (xs : List α) (i : Nat) (x : α),
      listGet? xs i = some x ↔ ∃ hi : i < xs.length, xs[i]'hi = x
  | [], _, _ =>
    Iff.intro (fun h => by cases h) (fun ⟨hi, _⟩ => absurd hi (Nat.not_lt_zero _))
  | a :: xs, 0, x => by
    dsimp only [listGet?]
    simp only [Option.some.injEq, List.length_cons, Nat.zero_lt_succ,
      List.getElem_cons_zero, exists_const]
  | a :: xs, k + 1, x => by
    dsimp only [listGet?]
    simp only [listGet?_eq_some_iff9 xs k x, List.length_cons, Nat.succ_lt_succ_iff,
      List.getElem_cons_succ]

private theorem castTy_ty0_refl (t : Ty0) (v : Val (ty0ToTy t)) :
    castTy (ty0ToTy t) (ty0ToTy t) v = some v := by
  cases t <;> dsimp only [ty0ToTy, castTy] <;> first | rfl | exact dif_pos rfl

/-- Type agreement between static `vT : List Ty0` and runtime heterogeneous `vs`. -/
@[expose] def EnvTypesOk0 : List Ty0 → List ((t : Ty) × Val t) → Prop
  | [], [] => True
  | t :: ts, ⟨ty, _⟩ :: vs => ty = ty0ToTy t ∧ EnvTypesOk0 ts vs
  | _, _ => False

theorem envTypesOk0_length {ts : List Ty0} {vs : List ((t : Ty) × Val t)}
    (h : EnvTypesOk0 ts vs) : ts.length = vs.length := by
  induction ts generalizing vs with
  | nil => cases vs <;> first | rfl | exact False.elim h
  | cons _ _ ih => cases vs with
    | nil => exact False.elim h
    | cons _ _ => exact congrArg Nat.succ (ih h.2)

theorem envTypesOk0_getElem {ts : List Ty0} {vs : List ((t : Ty) × Val t)}
    (h : EnvTypesOk0 ts vs) {i : Nat} (hi1 : i < ts.length) (hi2 : i < vs.length) :
    (vs[i]'hi2).1 = ty0ToTy (ts[i]'hi1) := by
  induction ts generalizing vs i with
  | nil => exact absurd hi1 (Nat.not_lt_zero _)
  | cons _ _ ih =>
    cases vs with
    | nil => exact False.elim h
    | cons _ _ =>
      cases i with
      | zero => exact h.1
      | succ k => exact ih h.2 (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)

theorem envTypesOk0_cons {t : Ty0} {v : Val (ty0ToTy t)}
    {ts : List Ty0} {vs : List ((t : Ty) × Val t)} (h : EnvTypesOk0 ts vs) :
    EnvTypesOk0 (t :: ts) (⟨ty0ToTy t, v⟩ :: vs) := ⟨rfl, h⟩

theorem envTypesOk0_pushTup :
    ∀ {ts : List Ty0} (xs : Tup Val (ty0ListToTy ts))
      {vT : List Ty0} {vs : List ((t : Ty) × Val t)},
      EnvTypesOk0 vT vs → EnvTypesOk0 (pushTys0 ts vT) (pushTup xs vs)
  | [], (), _, _, h => h
  | t :: _, (x, xs), _, _, h =>
    envTypesOk0_pushTup xs (envTypesOk0_cons (t := t) (v := x) h)

theorem pushFreshVids0_drop (m : Nat) (nv : UInt32) (venv : List UInt32) :
    (pushFreshVids0 m nv venv).drop m = venv := by
  induction m generalizing nv venv with
  | zero => rfl
  | succ k ih =>
    rw [pushFreshVids0_succ_head, List.drop_succ_cons]
    exact ih nv venv

theorem pushTys0_length9 (ts acc : List Ty0) :
    (pushTys0 ts acc).length = acc.length + ts.length := by
  rw [pushTys0_eq_pushTypes, pushTypes_length]

theorem pushTys0_drop (ts acc : List Ty0) :
    (pushTys0 ts acc).drop ts.length = acc := by
  induction ts generalizing acc with
  | nil => rfl
  | cons t rest ih =>
    dsimp only [pushTys0, List.length_cons]
    have h := ih (t :: acc)
    have hr : ∀ {α : Type} (xs : List α) (n : Nat) (y : α) (ys : List α),
        xs.drop n = y :: ys → xs.drop (n + 1) = ys := by
      intro α xs n y ys hd
      rw [← List.drop_drop, hd, List.drop_one, List.tail_cons]
    exact hr _ rest.length t acc h

private theorem pushTup_length_aux :
    ∀ {tys : List Ty} (xs : Tup Val tys) (vs : List ((t : Ty) × Val t)),
      (pushTup xs vs).length = vs.length + tys.length
  | [], xs, vs => by cases xs; rfl
  | t :: tys, xs, vs => by
    rcases xs with ⟨x, rest⟩
    dsimp only [pushTup, List.length_cons]
    rw [pushTup_length_aux rest (⟨t, x⟩ :: vs)]
    simp only [List.length_cons]
    omega

private theorem pushTup_length9 {ts : List Ty0} (xs : Tup Val (ty0ListToTy ts))
    (vs : List ((t : Ty) × Val t)) :
    (pushTup xs vs).length = vs.length + ts.length := by
  have h : (ty0ListToTy ts).length = ts.length := List.length_map ..
  exact (pushTup_length_aux xs vs).trans (congrArg (vs.length + ·) h)

theorem pushTup_drop_aux :
    ∀ {tys : List Ty} (xs : Tup Val tys) (vs : List ((t : Ty) × Val t)),
      (pushTup xs vs).drop tys.length = vs
  | [], xs, vs => by cases xs; rfl
  | t :: tys, xs, vs => by
    rcases xs with ⟨x, rest⟩
    dsimp only [pushTup, List.length_cons]
    have h := pushTup_drop_aux rest (⟨t, x⟩ :: vs)
    rw [← List.drop_drop, h, List.drop_one, List.tail_cons]

theorem pushTup_drop {ts : List Ty0} (xs : Tup Val (ty0ListToTy ts))
    (vs : List ((t : Ty) × Val t)) :
    (pushTup xs vs).drop ts.length = vs := by
  have h : (ty0ListToTy ts).length = ts.length := List.length_map ..
  exact h ▸ pushTup_drop_aux xs vs

theorem list_drop_drop9 {α : Type} (xs : List α) (a b : Nat) :
    (xs.drop a).drop b = xs.drop (a + b) := by
  rw [List.drop_drop, Nat.add_comm]

private theorem list_getElem_drop9 {α : Type} (xs : List α) {p i : Nat}
    (hp : p + i < xs.length) :
    (xs.drop p)[i]'(by rw [List.length_drop]; omega) = xs[p + i]'hp :=
  List.getElem_drop

private theorem lookupV_ty0_some {vs : List ((t : Ty) × Val t)} {k : Nat}
    (hk : k < vs.length) {t0 : Ty0} (hty : (vs[k]'hk).1 = ty0ToTy t0) {v : Val (ty0ToTy t0)}
    (hl : lookupV vs (ty0ToTy t0) k = some v) :
    vs[k]'hk = ⟨ty0ToTy t0, v⟩ := by
  induction vs generalizing k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons p rest ih =>
    rcases p with ⟨pt, pv⟩
    cases k with
    | zero =>
      dsimp only [List.getElem_cons_zero] at hty ⊢
      subst hty
      dsimp only [lookupV, listGet?] at hl
      rw [castTy_ty0_refl] at hl
      injection hl with hv
      subst hv; rfl
    | succ k' =>
      exact ih (Nat.lt_of_succ_lt_succ hk) hty hl

/-- Canonical 64-bit word equality between `v0 : (t : Ty) × Val t` typed by `t0 : Ty0` and `w`. -/
@[expose] def HoldsCanon640 : Ty0 → ((t : Ty) × Val t) → BitVec 64 → Prop
  | .bool, ⟨.bool, b⟩, w => w = toCanon64 .bool b
  | .b8, ⟨.bits 8, v⟩, w => w = toCanon64 .b8 v
  | .b16, ⟨.bits 16, v⟩, w => w = toCanon64 .b16 v
  | .b32, ⟨.bits 32, v⟩, w => w = toCanon64 .b32 v
  | .b64, ⟨.bits 64, v⟩, w => w = toCanon64 .b64 v
  | _, _, _ => False

theorem holdsCanon640_iff {t0 : Ty0} {v0 : (t : Ty) × Val t} {w : BitVec 64}
    (hty : v0.1 = ty0ToTy t0) :
    HoldsCanon640 t0 v0 w ↔
      ∃ v : Val (ty0ToTy t0), v0 = ⟨ty0ToTy t0, v⟩ ∧ w = toCanon64 t0 v := by
  rcases v0 with ⟨ty, val⟩
  dsimp only at hty
  subst hty
  cases t0 with
  | bool | b8 | b16 | b32 | b64 =>
    constructor
    · intro h; exact ⟨val, rfl, h⟩
    · rintro ⟨v, heq, hw⟩
      have h' : val = v := eq_of_heq (Sigma.mk.inj heq).2
      subst h'; exact hw

theorem holdsCanon640_mk {t0 : Ty0} (v : Val (ty0ToTy t0)) :
    HoldsCanon640 t0 ⟨ty0ToTy t0, v⟩ (toCanon64 t0 v) := by
  cases t0 <;> rfl

/-- Project `Tup Val (ty0ListToTy ts)` to canonical 64-bit words. -/
@[expose] def tupToCanon64s :
    (ts : List Ty0) → Tup Val (ty0ListToTy ts) → List (BitVec 64)
  | [], () => []
  | t :: ts, (v, vs) => toCanon64 t v :: tupToCanon64s ts vs

theorem tupToCanon64s_length (ts : List Ty0) (xs : Tup Val (ty0ListToTy ts)) :
    (tupToCanon64s ts xs).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => rcases xs with ⟨_, _⟩; exact congrArg Nat.succ (ih _)

theorem tupToCanon64s_cons_getElem {t : Ty0} {ts : List Ty0}
    (v : Val (ty0ToTy t)) (vs : Tup Val (ty0ListToTy ts)) (k : Nat)
    (h1 : k + 1 < (tupToCanon64s (t :: ts) (v, vs)).length)
    (h2 : k < (tupToCanon64s ts vs).length) :
    (tupToCanon64s (t :: ts) (v, vs))[k + 1]'h1 = (tupToCanon64s ts vs)[k]'h2 := rfl

theorem canon64_setWidth_tyWidth0 (t : Ty0) (v : Val (ty0ToTy t)) :
    ((toCanon64 t v).setWidth (tyWidth0 t).bits).setWidth 64 = toCanon64 t v := by
  cases t with
  | bool => cases v <;> decide
  | b8 | b16 | b32 =>
    dsimp only [tyWidth0, Width.bits, toCanon64, ty0ToTy] at v ⊢
    have hlt := v.isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    omega
  | b64 =>
    dsimp only [tyWidth0, Width.bits, toCanon64, ty0ToTy] at v ⊢
    rw [BitVec.setWidth_eq, BitVec.setWidth_eq]

theorem tupToCanon64s_canon_ok (ts : List Ty0) (xs : Tup Val (ty0ListToTy ts))
    (j : Nat) (hj1 : j < ts.length) (hj2 : j < (tupToCanon64s ts xs).length) :
    (((tupToCanon64s ts xs)[j]'hj2).setWidth (tyWidth0 (ts[j]'hj1)).bits).setWidth 64 =
      (tupToCanon64s ts xs)[j]'hj2 := by
  induction ts generalizing j with
  | nil => exact absurd hj1 (Nat.not_lt_zero _)
  | cons t ts ih =>
    rcases xs with ⟨x, xs⟩
    cases j with
    | zero => exact canon64_setWidth_tyWidth0 t x
    | succ k => exact ih xs k (Nat.lt_of_succ_lt_succ hj1) (Nat.lt_of_succ_lt_succ hj2)

/-- Flat register specification for SysV argument (`useRet = false`) or return (`true`) tuples. -/
@[expose] def tupAbiHolds0 (s : MachineData) (useRet : Bool) (i : Nat) :
    (ts : List Ty0) → Tup Val (ty0ListToTy ts) → Prop
  | [], () => True
  | t :: ts, (v, vs) =>
    s.regs.get64 (abiRegAt0 useRet (UInt32.ofNat i)) = toCanon64 t v ∧
    tupAbiHolds0 s useRet (i + 1) ts vs

theorem tupAbiHolds0_of_regs :
    ∀ (useRet : Bool) (i : Nat) (ts : List Ty0) (xs : Tup Val (ty0ListToTy ts)) (s : MachineData),
      (∀ (j : Nat) (hj : j < ts.length),
        s.regs.get64 (abiRegAt0 useRet (UInt32.ofNat (i + j))) =
          (tupToCanon64s ts xs)[j]'(by rw [tupToCanon64s_length]; exact hj)) →
      tupAbiHolds0 s useRet i ts xs
  | _, _, [], _, _, _ => trivial
  | useRet, i, t :: ts, xs, s, h => by
    dsimp only [ty0ListToTy, List.map_cons] at xs ⊢
    rcases xs with ⟨v, vs⟩
    dsimp only [tupAbiHolds0]
    refine ⟨?_, tupAbiHolds0_of_regs useRet (i + 1) ts vs s fun j hj => ?_⟩
    · have h0 := h 0 (Nat.zero_lt_succ ts.length)
      dsimp only [tupToCanon64s, List.getElem_cons_zero] at h0
      rw [Nat.add_zero] at h0
      exact h0
    · have hj' := h (j + 1) (Nat.succ_lt_succ hj)
      dsimp only [tupToCanon64s, List.getElem_cons_succ] at hj'
      rwa [show i + (j + 1) = i + 1 + j by omega] at hj'

theorem tupAbiHolds0_to_regs :
    ∀ (useRet : Bool) (i : Nat) (ts : List Ty0) (xs : Tup Val (ty0ListToTy ts)) (s : MachineData),
      tupAbiHolds0 s useRet i ts xs →
      ∀ (j : Nat) (hj : j < ts.length),
        s.regs.get64 (abiRegAt0 useRet (UInt32.ofNat (i + j))) =
          (tupToCanon64s ts xs)[j]'(by rw [tupToCanon64s_length]; exact hj)
  | _, _, [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | useRet, i, t :: ts, xs, s, h, 0, _ => by
    dsimp only [ty0ListToTy, List.map_cons, tupToCanon64s, List.getElem_cons_zero] at xs h ⊢
    rcases xs with ⟨v, vs⟩
    rw [Nat.add_zero]
    exact h.1
  | useRet, i, t :: ts, xs, s, h, j + 1, hj => by
    dsimp only [ty0ListToTy, List.map_cons, tupToCanon64s, List.getElem_cons_succ] at xs h ⊢
    rcases xs with ⟨v, vs⟩
    have hr := tupAbiHolds0_to_regs useRet (i + 1) ts vs s h.2 j (Nat.lt_of_succ_lt_succ hj)
    rwa [show i + (j + 1) = i + 1 + j by omega]

private theorem abiRegAt0_false_drop_head (k : Nat) (hk : k < 6) :
    ∃ gs', x64Frame.argRegs.drop k = abiRegAt0 false (UInt32.ofNat k) :: gs' := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

private theorem abiRegAt0_true_drop_head (k : Nat) (hk : k < 7) :
    ∃ gs', x64Frame.retRegs.drop k = abiRegAt0 true (UInt32.ofNat k) :: gs' := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

private theorem abiRegAt0_drop_tail {α : Type} :
    ∀ (k : Nat) (xs : List α) {r : α} {rs : List α},
      xs.drop k = r :: rs → xs.drop (k + 1) = rs
  | 0, [], _, _, h => by simp at h
  | 0, _ :: _, _, _, h => by simpa using (List.cons.inj h).2
  | k + 1, [], _, _, h => by simp at h
  | k + 1, _ :: xs, _, _, h => by
    simpa [List.drop_succ_cons] using
      abiRegAt0_drop_tail k xs (by simpa [List.drop_succ_cons] using h)

theorem assignSig_ty0_iff :
    ∀ (useRet : Bool) (i : Nat) (ts : List Ty0) (xs : Tup Val (ty0ListToTy ts)) (s : MachineData)
      (_hlen : i + ts.length ≤ (if useRet then 7 else 6)),
      (∃ locs,
        x64ScalarIsa.assignSig (ty0ListToTy ts)
          ((if useRet then x64Frame.retRegs else x64Frame.argRegs).drop i) [] = some locs ∧
        TRel (x64ScalarMach.AbiHolds s) locs xs) ↔
      tupAbiHolds0 s useRet i ts xs
  | _, _, [], xs, _, _ => by
    cases xs; exact ⟨fun _ => trivial, fun _ => ⟨(), rfl, .nil⟩⟩
  | useRet, i, t :: ts, (v, vs), s, hlen => by
    have hi : i < (if useRet then 7 else 6) := by simp only [List.length_cons] at hlen; omega
    have hdrop :
        ∃ gs', (if useRet then x64Frame.retRegs else x64Frame.argRegs).drop i =
          abiRegAt0 useRet (UInt32.ofNat i) :: gs' := by
      cases useRet
      · exact abiRegAt0_false_drop_head i hi
      · exact abiRegAt0_true_drop_head i hi
    obtain ⟨gs', hgs⟩ := hdrop
    have hgs1 : (if useRet then x64Frame.retRegs else x64Frame.argRegs).drop (i + 1) = gs' :=
      abiRegAt0_drop_tail i _ hgs
    have ih := assignSig_ty0_iff useRet (i + 1) ts vs s
      (by simp only [List.length_cons] at hlen; omega)
    have hbw8 : x64ScalarIsa.frame.bitWidths.contains 8 = true := by decide
    have hbw16 : x64ScalarIsa.frame.bitWidths.contains 16 = true := by decide
    have hbw32 : x64ScalarIsa.frame.bitWidths.contains 32 = true := by decide
    have hbw64 : x64ScalarIsa.frame.bitWidths.contains 64 = true := by decide
    have hass : ∀ r (locs' : Tup (AbiReg Reg64 Empty) (ty0ListToTy ts)),
        x64ScalarIsa.assignSig (ty0ListToTy ts) gs' [] = some locs' →
        x64ScalarIsa.assignSig (ty0ListToTy (t :: ts)) (r :: gs') [] =
          some (AbiReg.gpr r, locs') := fun r locs' hl => by
      cases t
      · change Option.map (AbiReg.gpr r, ·) (x64ScalarIsa.assignSig (ty0ListToTy ts) gs' []) = _
        rw [hl]; rfl
      · change (if x64ScalarIsa.frame.bitWidths.contains 8 = true then
            Option.map (AbiReg.gpr r, ·) (x64ScalarIsa.assignSig (ty0ListToTy ts) gs' [])
          else none) = _
        simp only [hbw8, ↓reduceIte, hl]; rfl
      · change (if x64ScalarIsa.frame.bitWidths.contains 16 = true then
            Option.map (AbiReg.gpr r, ·) (x64ScalarIsa.assignSig (ty0ListToTy ts) gs' [])
          else none) = _
        simp only [hbw16, ↓reduceIte, hl]; rfl
      · change (if x64ScalarIsa.frame.bitWidths.contains 32 = true then
            Option.map (AbiReg.gpr r, ·) (x64ScalarIsa.assignSig (ty0ListToTy ts) gs' [])
          else none) = _
        simp only [hbw32, ↓reduceIte, hl]; rfl
      · change (if x64ScalarIsa.frame.bitWidths.contains 64 = true then
            Option.map (AbiReg.gpr r, ·) (x64ScalarIsa.assignSig (ty0ListToTy ts) gs' [])
          else none) = _
        simp only [hbw64, ↓reduceIte, hl]; rfl
    have hnone : ∀ r,
        x64ScalarIsa.assignSig (ty0ListToTy ts) gs' [] = none →
        x64ScalarIsa.assignSig (ty0ListToTy (t :: ts)) (r :: gs') [] = none :=
          fun r hl => by
      cases t
      · change Option.map (AbiReg.gpr r, ·) (x64ScalarIsa.assignSig (ty0ListToTy ts) gs' []) = none
        rw [hl]; rfl
      · change (if x64ScalarIsa.frame.bitWidths.contains 8 = true then
            Option.map (AbiReg.gpr r, ·) (x64ScalarIsa.assignSig (ty0ListToTy ts) gs' [])
          else none) = none
        simp only [hbw8, ↓reduceIte, hl]; rfl
      · change (if x64ScalarIsa.frame.bitWidths.contains 16 = true then
            Option.map (AbiReg.gpr r, ·) (x64ScalarIsa.assignSig (ty0ListToTy ts) gs' [])
          else none) = none
        simp only [hbw16, ↓reduceIte, hl]; rfl
      · change (if x64ScalarIsa.frame.bitWidths.contains 32 = true then
            Option.map (AbiReg.gpr r, ·) (x64ScalarIsa.assignSig (ty0ListToTy ts) gs' [])
          else none) = none
        simp only [hbw32, ↓reduceIte, hl]; rfl
      · change (if x64ScalarIsa.frame.bitWidths.contains 64 = true then
            Option.map (AbiReg.gpr r, ·) (x64ScalarIsa.assignSig (ty0ListToTy ts) gs' [])
          else none) = none
        simp only [hbw64, ↓reduceIte, hl]; rfl
    constructor
    · rintro ⟨locs, hlocs, hrel⟩
      rw [hgs] at hlocs
      cases hts' : x64ScalarIsa.assignSig (ty0ListToTy ts) gs' [] with
      | none => rw [hnone _ hts'] at hlocs; cases hlocs
      | some locs' =>
        rw [hass _ locs' hts'] at hlocs
        injection hlocs with heq; subst heq
        cases hrel with
        | cons h1 h2 =>
          refine ⟨(abiGprHolds_ty0_iff _ t v).mp h1, ih.mp ?_⟩
          exact ⟨locs', hgs1 ▸ hts', h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨locs', hlocs', hrel'⟩ := ih.mpr h2
      rw [hgs1] at hlocs'
      refine ⟨(.gpr (abiRegAt0 useRet (UInt32.ofNat i)), locs'), ?_,
        .cons (abiGprHolds_of_canon64 h1) hrel'⟩
      rw [hgs]
      exact hass (abiRegAt0 useRet (UInt32.ofNat i)) locs' hlocs'

theorem argsIn_ty0_iff {as : List Ty0} (has : as.length ≤ 6)
    (args : Tup Val (ty0ListToTy as)) (s : MachineData) :
    x64ScalarTarget.ArgsIn args s ↔ tupAbiHolds0 s false 0 as args := by
  change (∃ locs,
    x64ScalarIsa.assignSig (ty0ListToTy as)
      ((if false then x64Frame.retRegs else x64Frame.argRegs).drop 0) [] = some locs ∧
    TRel (x64ScalarMach.AbiHolds s) locs args) ↔ tupAbiHolds0 s false 0 as args
  exact assignSig_ty0_iff false 0 as args s (by simpa using has)

theorem retsIn_ty0_iff {bs : List Ty0} (hbs : bs.length ≤ 7)
    (rets : Tup Val (ty0ListToTy bs)) (s : MachineData) :
    x64ScalarTarget.RetsIn rets s ↔ tupAbiHolds0 s true 0 bs rets := by
  change (∃ locs,
    x64ScalarIsa.assignSig (ty0ListToTy bs)
      ((if true then x64Frame.retRegs else x64Frame.argRegs).drop 0) [] = some locs ∧
    TRel (x64ScalarMach.AbiHolds s) locs rets) ↔ tupAbiHolds0 s true 0 bs rets
  exact assignSig_ty0_iff true 0 bs rets s (by simpa using hbs)

theorem tupAbiHolds0_frame {s s' : MachineData} {useRet : Bool} {clob : List Reg64}
    (hkeeps : ∀ r, r ∉ clob → s'.regs.get64 r = s.regs.get64 r) :
    ∀ {i : Nat} {ts : List Ty0} {xs : Tup Val (ty0ListToTy ts)},
      (∀ j < ts.length, abiRegAt0 useRet (UInt32.ofNat (i + j)) ∉ clob) →
      tupAbiHolds0 s useRet i ts xs → tupAbiHolds0 s' useRet i ts xs
  | _, [], (), _, _ => trivial
  | i, _ :: ts, (_, xs), hdisj, ⟨h1, h2⟩ => by
    refine ⟨(hkeeps _ (by simpa [Nat.add_zero] using hdisj 0 (Nat.zero_lt_succ _))).trans h1, ?_⟩
    exact tupAbiHolds0_frame hkeeps
      (fun j hj => by
        simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hdisj (j + 1) (Nat.succ_lt_succ hj))
      h2

theorem abiRegAt0_not_in_rsp_scratch (useRet : Bool) (i : UInt32) :
    abiRegAt0 useRet i ∉ ([.rsp, .r10, .r11] : List Reg64) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  dsimp only [abiRegAt0]
  cases useRet <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> repeat' split
  all_goals rintro (c | c | c) <;> cases c

theorem calleeSaved_not_in_rsp_scratch :
    ∀ r ∈ x64Frame.calleeSaved, r ∉ ([.rsp, .r10, .r11] : List Reg64) := by
  intro r hr hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hm
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hm with c | c | c <;> cases c

theorem checkOp0_checkArgs0 {vT : List Ty0} {op : OpCode0} {args : List Arg0}
    (hc : checkOp0 vT op args = true) : checkArgs0 vT (op0ArgTys op) args = true := by
  cases op with
  | un u t =>
    dsimp only [checkOp0, checkOpArith0] at hc
    cases u <;> cases t
    all_goals first
      | contradiction
      | (rcases args with _ | ⟨a, _ | _⟩ <;> first
          | contradiction
          | (dsimp only [op0ArgTys, checkArgs0]; dsimp only at hc; rw [hc]; rfl))
  | bin b t =>
    dsimp only [checkOp0, checkOpArith0, checkBinOp0] at hc
    rcases args with _ | ⟨a, _ | ⟨bArg, _ | _⟩⟩ <;> try contradiction
    simp only [Bool.and_eq_true] at hc
    dsimp only [op0ArgTys, checkArgs0]; rw [hc.1.2, hc.2]; rfl
  | select t =>
    dsimp only [checkOp0, checkOpArith0] at hc
    rcases args with _ | ⟨c, _ | ⟨a, _ | ⟨bArg, _ | _⟩⟩⟩ <;> try contradiction
    simp only [Bool.and_eq_true] at hc
    dsimp only [op0ArgTys, checkArgs0]; rw [hc.1.1, hc.1.2, hc.2]; rfl
  | cmp _ t =>
    dsimp only [checkOp0] at hc
    rcases args with _ | ⟨a, _ | ⟨bArg, _ | _⟩⟩ <;> try contradiction
    simp only [Bool.and_eq_true] at hc
    dsimp only [op0ArgTys, checkArgs0]; rw [hc.1.2, hc.2]; rfl
  | conv c m n =>
    dsimp only [checkOp0, checkConv0] at hc
    cases c <;> rcases args with _ | ⟨a, _ | _⟩ <;> try contradiction
    all_goals simp only [Bool.and_eq_true] at hc
    all_goals (dsimp only [op0ArgTys, checkArgs0]; rw [hc.2]; rfl)
  | div _ w =>
    dsimp only [checkOp0] at hc
    rcases args with _ | ⟨a, _ | ⟨bArg, _ | _⟩⟩ <;> try contradiction
    simp only [Bool.and_eq_true] at hc
    dsimp only [op0ArgTys, checkArgs0]; rw [hc.1, hc.2]; rfl
  | umulw64 => dsimp only [checkOp0] at hc; cases hc

theorem op0ArgTys_length_le (op : OpCode0) : (op0ArgTys op).length ≤ 3 := by
  cases op with
  | conv c _ _ => cases c <;> simp [op0ArgTys]
  | _ => simp [op0ArgTys]

theorem opArgsIn0_of_regs (op : OpCode0) (argv : Tup Val (ty0ListToTy (op0ArgTys op)))
    (s : MachineData)
    (h : ∀ (j : Nat) (hj : j < (op0ArgTys op).length),
      s.regs.get64 (abiRegAt0 false (UInt32.ofNat j)) =
        (tupToCanon64s (op0ArgTys op) argv)[j]'(by rw [tupToCanon64s_length]; exact hj)) :
    OpArgsIn0 s op argv := by
  cases op with
  | un _ t =>
    rcases argv with ⟨a, ⟨⟩⟩
    exact h 0 (by simp [op0ArgTys])
  | bin _ t | cmp _ t | div _ t =>
    rcases argv with ⟨a, b, ⟨⟩⟩
    exact ⟨h 0 (by simp [op0ArgTys]), h 1 (by simp [op0ArgTys])⟩
  | select t =>
    rcases argv with ⟨c, a, b, ⟨⟩⟩
    exact ⟨h 0 (by simp [op0ArgTys]), h 1 (by simp [op0ArgTys]), h 2 (by simp [op0ArgTys])⟩
  | conv c _ _ =>
    cases c <;> rcases argv with ⟨a, ⟨⟩⟩ <;> exact h 0 (by simp [op0ArgTys])
  | umulw64 =>
    rcases argv with ⟨a, b, ⟨⟩⟩
    exact ⟨h 0 (by simp [op0ArgTys]), h 1 (by simp [op0ArgTys])⟩

/-! ## 2. Frame, Slot-Agreement, Loop-Chain, & Worklist Splitting Invariants -/

/-- Function-level stack frame invariant maintained at every block/instruction boundary. -/
@[expose] def FnFrameInv0 (ns : UInt32) (s0 : MachineData) (ra0 : Int64) (n : Nat)
    (Rf : Mem 64 → Prop) (mCur : Mem 64) (s : MachineData) (σ : List (BitVec 64)) : Prop :=
  σ.length = ns.toNat ∧
  s.regs.get64 .rsp = s0.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize ns.toNat) ∧
  (∀ r ∈ x64Frame.calleeSaved, s.regs.get64 r = s0.regs.get64 r) ∧
  (s.dmem =⋆
    Eq mCur ⋆ array64 (s.regs.get64 .rsp) σ ⋆
    x64ScalarFramePreds.Saved (s0.regs.get64 .rsp) ra0 ns.toNat ⋆
    region (s0.regs.get64 .rsp - BitVec.ofNat 64 n) (n - x64FrameSize ns.toNat) ⋆ Rf)

/-- Slot agreement for every live variable in task `(p, t)`. -/
@[expose] def SlotsAgree0 (esc : Array Nat) (preSt : PreSt0) (st : RegaSt0) (p : PreItem0)
    (t : RegaTask0) (vT : List Ty0) (vs : List ((ty : Ty) × Val ty))
    (σ : List (BitVec 64)) : Prop :=
  t.venv.length = vs.length ∧ EnvTypesOk0 vT vs ∧
  ∀ (idx : Nat) (_hi : idx < t.venv.length),
    let vid := t.venv[idx]
    LiveInTask0 esc preSt st p t vid.toNat →
    ∃ (hsl : (arrGetU0 st.vslot vid).toNat < σ.length) (hvs : idx < vs.length)
      (ht : idx < vT.length),
      HoldsCanon640 vT[idx] vs[idx] σ[(arrGetU0 st.vslot vid).toNat]

/-- Escaped outer-environment variables agree with `σ` under `vslot`. -/
@[expose] def EscOuterAgree0 (esc : Array Nat) (vslot : Array Nat) (info : LblInfo0)
    (outerVs : List ((ty : Ty) × Val ty)) (σ : List (BitVec 64)) : Prop :=
  info.outerVenv.length = outerVs.length ∧ EnvTypesOk0 info.outerVT outerVs ∧
  ∀ (idx : Nat) (_hi : idx < info.outerVenv.length),
    let vid := info.outerVenv[idx]
    esc.getD vid.toNat 0 = 1 →
    ∃ (hsl : (arrGetU0 vslot vid).toNat < σ.length) (hvs : idx < outerVs.length)
      (ht : idx < info.outerVT.length),
      HoldsCanon640 info.outerVT[idx] outerVs[idx] σ[(arrGetU0 vslot vid).toNat]

/-- Block parameter values `xs` sit in `tgts` slots of `σ`. -/
@[expose] def TupInSlots0 (σ : List (BitVec 64)) :
    List UInt32 → (ts : List Ty0) → Tup Val (ty0ListToTy ts) → Prop
  | [], [], () => True
  | s :: ss, t :: ts, (v, vs) =>
    (∃ hs : s.toNat < σ.length, σ[s.toNat] = toCanon64 t v) ∧ TupInSlots0 σ ss ts vs
  | _, _, _ => False

/-- Semantic contract for one enclosing `.group` label `info ∈ mCur.gl`. -/
@[expose] def GlEntrySem0 (h : Host) (symName : Sym0 → Sym) (post : MachineState → Prop)
    (ns : UInt32) (s0 : MachineData) (ra0 : Int64) (n : Nat) (Rf : Mem 64 → Prop)
    (esc : Array Nat) (st : RegaSt0) (cur : RegaTask0) (mCur : TaskMeta0)
    (vs : List ((ty : Ty) × Val ty)) (fnIdx : UInt32)
    (info : LblInfo0) (lentry : (ts : List Ty) × Cont ts) : Prop :=
  info.nxt.toNat ≤ cur.nextSlot.toNat ∧
  x64ScalarTarget.Defined h (label0ToSym symName (.loc fnIdx info.lbl)) ∧
  ∃ (outerVs : List ((ty : Ty) × Val ty)) (pLen : Nat),
    pLen + info.outerVenv.length = cur.venv.length ∧
    cur.venv.drop pLen = info.outerVenv ∧
    mCur.vT.drop pLen = info.outerVT ∧
    vs.drop pLen = outerVs ∧
    ∃ (J : Cont (ty0ListToTy info.pts)),
      lentry = ⟨ty0ListToTy info.pts, J⟩ ∧
      ∀ (xs : Tup Val (ty0ListToTy info.pts)) (m' : Mem 64),
        J xs m' →
        ∀ s' σ', FnFrameInv0 ns s0 ra0 n Rf m' s' σ' →
          EscOuterAgree0 esc st.vslot info outerVs σ' →
          TupInSlots0 σ' info.tgts info.pts xs →
          Eventually (x64ScalarMach.step h) post
            ⟨s', x64ScalarMach.labelAddr h (label0ToSym symName (.loc fnIdx info.lbl))⟩

/-- List pairing of `GlEntrySem0` across `mCur.gl` and `ls`. -/
@[expose] def GlEntriesSem0 (h : Host) (symName : Sym0 → Sym) (post : MachineState → Prop)
    (ns : UInt32) (s0 : MachineData) (ra0 : Int64) (n : Nat) (Rf : Mem 64 → Prop)
    (esc : Array Nat) (st : RegaSt0) (cur : RegaTask0) (mCur : TaskMeta0)
    (vs : List ((ty : Ty) × Val ty)) (fnIdx : UInt32) :
    List LblInfo0 → List ((ts : List Ty) × Cont ts) → Prop
  | [], [] => True
  | info :: glRest, lentry :: lsRest =>
    GlEntrySem0 h symName post ns s0 ra0 n Rf esc st cur mCur vs fnIdx info lentry ∧
    GlEntriesSem0 h symName post ns s0 ra0 n Rf esc st cur mCur vs fnIdx glRest lsRest
  | _, _ => False

mutual
/-- Per-AST-subtree stack & callee contract hypotheses matching `Γ` and `x64ScalarTarget`. -/
@[expose] def NodeContracts0 (h : Host) (symName : Sym0 → Sym) (Γ : Env) (ctx : LegalCtx0)
    (ns : UInt32) (n nX : Nat) : TFlat0 → Prop
  | .let1 _ _ k | .let2Umulw64 _ _ k | .load _ _ k | .store _ _ _ k =>
    NodeContracts0 h symName Γ ctx ns n nX k
  | .call fnSym as bs _ k =>
    (∃ bound, x64FrameSize ns.toNat + 8 + bound ≤ n ∧
      x64ScalarTarget.Defined h (symName fnSym) ∧
      x64ScalarTarget.FnSpec h (symName fnSym)
        (Γ (symName fnSym) (ty0ListToTy as) (ty0ListToTy bs)) bound nX) ∧
    NodeContracts0 h symName Γ ctx ns n nX k
  | .tailCall fnSym as _ =>
    ∃ bound, bound ≤ n ∧
      x64ScalarTarget.Defined h (symName fnSym) ∧
      x64ScalarTarget.FnSpec h (symName fnSym)
        (Γ (symName fnSym) (ty0ListToTy as) (ty0ListToTy ctx.curRs)) bound nX
  | .exit fnSym _ _ =>
    nX ≤ n ∧ x64ScalarTarget.Defined h (symName fnSym)
  | .jnz _ t e =>
    NodeContracts0 h symName Γ ctx ns n nX t ∧ NodeContracts0 h symName Γ ctx ns n nX e
  | .group bodies k =>
    BlocksContracts0 h symName Γ ctx ns n nX bodies ∧
    NodeContracts0 h symName Γ ctx ns n nX k
  | .jump _ _ | .ret _ | .hlt => True

/-- Block-list sibling of `NodeContracts0`. -/
@[expose] def BlocksContracts0 (h : Host) (symName : Sym0 → Sym) (Γ : Env) (ctx : LegalCtx0)
    (ns : UInt32) (n nX : Nat) : List (List Ty0 × TFlat0) → Prop
  | [] => True
  | (_, b) :: rest =>
    NodeContracts0 h symName Γ ctx ns n nX b ∧
    BlocksContracts0 h symName Γ ctx ns n nX rest
end

theorem blocksContracts0_mem {h : Host} {symName : Sym0 → Sym} {Γ : Env}
    {ctx : LegalCtx0} {ns : UInt32} {n nX : Nat} :
    ∀ {bs : List (List Ty0 × TFlat0)},
      BlocksContracts0 h symName Γ ctx ns n nX bs →
      ∀ p ∈ bs, NodeContracts0 h symName Γ ctx ns n nX p.2
  | [], _, _, hp => nomatch hp
  | _ :: _, hc, _, .head _ => by dsimp only [BlocksContracts0] at hc; exact hc.1
  | _ :: _, hc, p, .tail _ hp =>
    blocksContracts0_mem (by dsimp only [BlocksContracts0] at hc; exact hc.2) p hp

theorem nodeContracts0_lin {h : Host} {symName : Sym0 → Sym} {Γ : Env} {ctx : LegalCtx0}
    {ns : UInt32} {n nX : Nat} {node : TFlat0} (hc : NodeContracts0 h symName Γ ctx ns n nX node)
    (hlin : isTerm0 node = false) (hnj : ∀ c t e, node ≠ .jnz c t e)
    (hng : ∀ bs k, node ≠ .group bs k) :
    NodeContracts0 h symName Γ ctx ns n nX (linK0 node) := by
  cases node with
  | let1 _ _ _ | let2Umulw64 _ _ _ | load _ _ _ | store _ _ _ _ =>
    dsimp only [NodeContracts0] at hc; dsimp only [linK0]; exact hc
  | call _ _ _ _ _ => dsimp only [NodeContracts0] at hc; dsimp only [linK0]; exact hc.2
  | jnz _ _ _ => exact absurd rfl (hnj _ _ _)
  | group _ _ => exact absurd rfl (hng _ _)
  | tailCall _ _ _ | jump _ _ | ret _ | exit _ _ _ | hlt => simp [isTerm0] at hlin

theorem argSlotVal64_of_evalArg0Ty {esc : Array Nat} {preSt : PreSt0} {st : RegaSt0}
    {p : PreItem0} {t : RegaTask0} {vT : List Ty0} {vs : List ((ty : Ty) × Val ty)}
    {σ : List (BitVec 64)} {t0 : Ty0} {a : Arg0} {v : Val (ty0ToTy t0)}
    (hc : checkArg0 vT t0 a = true)
    (hag : SlotsAgree0 esc preSt st p t vT vs σ)
    (hev : evalArg0Ty vs (ty0ToTy t0) a = some v)
    (hlive : ∀ idx, a = .var idx →
      LiveInTask0 esc preSt st p t (listGetU32 t.venv idx).toNat) :
    ArgSlotVal64 t.venv st.vslot σ a (toCanon64 t0 v) := by
  cases a with
  | var idx =>
    obtain ⟨hv_len, henv, hslot⟩ := hag
    have hspec := checkArg0_spec hc
    dsimp only at hspec
    obtain ⟨hidx, hvt_eq⟩ := (listGet?_eq_some_iff9 vT idx.toNat t0).mp hspec
    have hidx_v : idx.toNat < t.venv.length := by
      have := envTypesOk0_length henv; omega
    have hidx_vs : idx.toNat < vs.length := hv_len ▸ hidx_v
    have hty_vs := envTypesOk0_getElem henv hidx hidx_vs
    dsimp only [evalArg0Ty] at hev
    have hvs_eq := lookupV_ty0_some hidx_vs (hty_vs.trans (by rw [hvt_eq])) hev
    have hvid_eq : listGetU32 t.venv idx = t.venv[idx.toNat]'hidx_v := by
      rw [listGetU32_eq_listGetD, listGetD_eq_getElem9 t.venv 0 idx.toNat hidx_v]
    have hlv := hlive idx rfl
    rw [hvid_eq] at hlv
    obtain ⟨hsl, hvs', ht', hcanon⟩ := hslot idx.toNat hidx_v hlv
    dsimp only [ArgSlotVal64]
    rw [hvid_eq]
    refine ⟨hsl, ?_⟩
    rw [hvt_eq, hvs_eq] at hcanon
    obtain ⟨v', hmk, hw⟩ := (holdsCanon640_iff (t0 := t0) rfl).mp hcanon
    rw [eq_of_heq (Sigma.mk.inj hmk).2]
    exact hw
  | immBool b =>
    have hspec := checkArg0_spec hc; dsimp only at hspec; subst hspec
    dsimp only [evalArg0Ty] at hev
    injection hev with hb; subst hb; rfl
  | immBits w val =>
    have hspec := checkArg0_spec hc; dsimp only at hspec; subst hspec
    cases w <;> (
      dsimp only [ty0ToTy, widthTy0] at hev v
      dsimp only [evalArg0Ty] at hev
      injection hev with hv
      rw [← hv]
      simp [ArgSlotVal64, toCanon64, widthTy0, Width.bits, BitVec.setWidth_eq]
      try (apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt val.isLt]))

theorem argsSlotVal64_of_evalArgs0Ty {esc : Array Nat} {preSt : PreSt0} {st : RegaSt0}
    {p : PreItem0} {t : RegaTask0} {vT : List Ty0} {vs : List ((ty : Ty) × Val ty)}
    {σ : List (BitVec 64)} :
    ∀ {ts : List Ty0} {args : List Arg0} {argv : Tup Val (ty0ListToTy ts)},
      checkArgs0 vT ts args = true →
      SlotsAgree0 esc preSt st p t vT vs σ →
      evalArgs0Ty vs (ty0ListToTy ts) args = some argv →
      (∀ a ∈ args, ∀ idx, a = .var idx →
        LiveInTask0 esc preSt st p t (listGetU32 t.venv idx).toNat) →
      ArgsSlotVal64 t.venv st.vslot σ args (tupToCanon64s ts argv)
  | [], [], (), _, _, _, _ => trivial
  | [], _ :: _, _, hc, _, _, _ => by dsimp only [checkArgs0] at hc; cases hc
  | _ :: _, [], _, hc, _, _, _ => by dsimp only [checkArgs0] at hc; cases hc
  | t0 :: ts, a :: args, argv, hc, hag, hev, hlive => by
    dsimp only [checkArgs0] at hc
    cases hca : checkArg0 vT t0 a with
    | false => simp [hca] at hc
    | true =>
      rw [hca] at hc
      rcases argv with ⟨v', restv'⟩
      change evalArgs0Ty vs (ty0ToTy t0 :: ty0ListToTy ts) (a :: args) = some (v', restv') at hev
      dsimp only [evalArgs0Ty] at hev
      cases hea : evalArg0Ty vs (ty0ToTy t0) a with
      | none => rw [hea] at hev; cases hev
      | some v =>
        cases her : evalArgs0Ty vs (ty0ListToTy ts) args with
        | none => rw [hea, her] at hev; cases hev
        | some restv =>
          rw [hea, her] at hev
          injection hev with heq
          injection heq with hv_eq hr_eq
          subst hv_eq; subst hr_eq
          exact ⟨argSlotVal64_of_evalArg0Ty hca hag hea (hlive a List.mem_cons_self),
            argsSlotVal64_of_evalArgs0Ty hc hag her fun b hb =>
              hlive b (List.mem_cons_of_mem _ hb)⟩

end LeanQbe.T.Bootstrap0
