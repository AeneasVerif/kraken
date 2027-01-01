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
open Kraken.X64
open Std Std.ExtHashMap

private theorem list_getElem_idx_eq {α : Type} {xs : List α} {i j : Nat} (h : i = j)
    (h1 : i < xs.length) (h2 : j < xs.length) : xs[i]'h1 = xs[j]'h2 := by subst h; rfl

private theorem list_getElem_eq_of_eq {α : Type} {xs ys : List α} (h : xs = ys) {i : Nat}
    (h1 : i < xs.length) (h2 : i < ys.length) : xs[i]'h1 = ys[i]'h2 := by subst h; rfl

private theorem lt32_of_lt31_9 {a : Nat} (h : a < 2 ^ 31) : a < 2 ^ 32 := by omega

private theorem sub_lt_of_lt_add9 {a b c : Nat} (h1 : b ≤ a) (h2 : a < b + c) :
    a - b < c := by omega

private theorem sub_lt_sub_right9 {a b c : Nat} (h1 : c ≤ a) (h2 : a < b) :
    a - c < b - c := by omega

private theorem sub_ne_of_ne9 {a v w : Nat} (hv : a ≤ v) (hw : a ≤ w) (hne : w ≠ v) :
    w - a ≠ v - a := fun h =>
  hne (by rw [← Nat.add_sub_of_le hw, ← Nat.add_sub_of_le hv, h])

private theorem u32_ofNat_eq_add_sub9 {a : UInt32} {v len : Nat}
    (hlo : a.toNat ≤ v) (hhi : v < a.toNat + len) (hub : a.toNat + len < 2 ^ 32) :
    UInt32.ofNat v = a + UInt32.ofNat (v - a.toNat) := by
  have h1 : a.toNat + (v - a.toNat) = v := Nat.add_sub_of_le hlo
  have hv32 : v < 2 ^ 32 := Nat.lt_trans hhi hub
  apply u32_ext7
  rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt hv32, u32_add_ofNat_lt7 (h1.symm ▸ hv32), h1]

private theorem group_sc_lt31_9 {sc bn kn rn rl bl : Nat}
    (h : sc + 2 * (1 + bn + kn + rn) < 2 ^ 31 + 2 * (rl + 1)) (hb : bl ≤ bn) (hr : rl ≤ rn) :
    sc + bl < 2 ^ 31 := by omega

private theorem group_nv_lt31_9 {nv pl bc kb rb : Nat}
    (h : nv + (bc + kb + rb) < 2 ^ 31) (hp : pl ≤ bc) : nv + pl < 2 ^ 31 := by omega

private theorem group_st_bd_step9 {nv pl bc kb rb pr : Nat}
    (h : nv + (bc + kb + rb) = pr) (hp : pl ≤ bc) : nv + pl ≤ pr := by omega

private theorem group_nl_bd9 {nl bn kn rn rl bl : Nat}
    (h : nl + (1 + bn + kn + rn) < 2 ^ 31 + (rl + 1)) (hb : bl ≤ bn) (hr : rl ≤ rn) :
    nl + bl < 2 ^ 31 := by omega

private theorem group_ctrl_nl9 {nl bn kn rn rl bl : Nat}
    (h1 : 1 ≤ nl) (h2 : nl + (1 + bn + kn + rn) < 2 ^ 31 + (rl + 1))
    (h3 : 1 + bn + kn + rn < 2 ^ 30) :
    1 ≤ nl + bl ∧ nl + bl + (kn + (bn + rn)) < 2 ^ 31 + (bl + rl + 1) ∧
    kn + (bn + rn) < 2 ^ 30 := by omega

private theorem group_maxJump_bd9 {mj bm kb rm : Nat} (h : max (max bm kb) rm ≤ mj) :
    max kb (max bm rm) ≤ mj :=
  let h1 := Nat.max_le.mp h
  let h2 := Nat.max_le.mp h1.1
  Nat.max_le.mpr ⟨h2.2, Nat.max_le.mpr ⟨h2.1, h1.2⟩⟩

private theorem group_gl_getElem9 {glNew glOld : List LblInfo0} {lenvOld : List UInt32}
    {lTOld : List (List Ty0)} {glNew' : List LblInfo0}
    (hlen' : glNew'.length = glNew.length)
    (hget' : ∀ (r : Nat) (h1 : r < glNew'.length) (h2 : r < glNew.length),
      (glNew'[r]'h1).lbl = (glNew[r]'h2).lbl ∧ (glNew'[r]'h1).pts = (glNew[r]'h2).pts)
    (hgi : ∀ (r : Nat) (h1 : r < glOld.length) (h2 : r < lenvOld.length) (h3 : r < lTOld.length),
      (glOld[r]'h1).lbl = lenvOld[r]'h2 ∧ (glOld[r]'h1).pts = lTOld[r]'h3)
    {lenvNew : List UInt32} {lTNew : List (List Ty0)}
    (hlenv : lenvNew = glNew.map LblInfo0.lbl ++ lenvOld)
    (hlT : lTNew = glNew.map LblInfo0.pts ++ lTOld)
    (r : Nat) (h1 : r < (glNew' ++ glOld).length) (h2 : r < lenvNew.length)
    (h3 : r < lTNew.length) :
    ((glNew' ++ glOld)[r]'h1).lbl = lenvNew[r]'h2 ∧
    ((glNew' ++ glOld)[r]'h1).pts = lTNew[r]'h3 := by
  have hr2' : r < (glNew.map LblInfo0.lbl ++ lenvOld).length := hlenv ▸ h2
  have hr3' : r < (glNew.map LblInfo0.pts ++ lTOld).length := hlT ▸ h3
  rw [list_getElem_eq_of_eq hlenv h2 hr2', list_getElem_eq_of_eq hlT h3 hr3']
  by_cases hrg : r < glNew.length
  · have hrg' : r < glNew'.length := hlen'.symm ▸ hrg
    rw [List.getElem_append_left hrg',
      List.getElem_append_left (by rw [List.length_map]; exact hrg),
      List.getElem_append_left (by rw [List.length_map]; exact hrg),
      List.getElem_map, List.getElem_map]
    exact hget' r hrg' hrg
  · have hge : glNew.length ≤ r := Nat.le_of_not_lt hrg
    have hr_gl : r - glNew.length < glOld.length :=
      sub_lt_of_lt_add9 hge (by rw [List.length_append, hlen'] at h1; exact h1)
    have hr_lb : r - glNew.length < lenvOld.length :=
      sub_lt_of_lt_add9 hge (by rw [hlenv, List.length_append, List.length_map] at h2; exact h2)
    have hr_pt : r - glNew.length < lTOld.length :=
      sub_lt_of_lt_add9 hge (by rw [hlT, List.length_append, List.length_map] at h3; exact h3)
    rw [List.getElem_append_right (hlen'.symm ▸ hge),
      List.getElem_append_right (by rw [List.length_map]; exact hge),
      List.getElem_append_right (by rw [List.length_map]; exact hge),
      list_getElem_idx_eq (by rw [hlen']) (by rw [hlen']; exact hr_gl) hr_gl,
      list_getElem_idx_eq (by rw [List.length_map]) (by rw [List.length_map]; exact hr_lb) hr_lb,
      list_getElem_idx_eq (by rw [List.length_map]) (by rw [List.length_map]; exact hr_pt) hr_pt]
    exact hgi (r - glNew.length) hr_gl hr_lb hr_pt

private abbrev GroupPrepFacts9 (fnMaxJump : Nat) (preRes : PreSt0) (nextSc : UInt32)
    (preSt : PreSt0) (st : RegaSt0) (ctrl : CtrlSt0) (cur : RegaTask0) (mCur : TaskMeta0)
    (bodies : List (List Ty0 × TFlat0)) (outSt : PreSt0) (gp : GroupPrepOut0)
    (glNewFwd : List LblInfo0) : Prop :=
  glNewFwd.length = bodies.length ∧
  gp.lenv = glNewFwd.reverse.map LblInfo0.lbl ++ cur.lenv ∧
  gp.st.nextVid.toNat = st.nextVid.toNat + blocksParamLen0 bodies ∧
  outSt.nextVid.toNat = preSt.nextVid.toNat + blocksParamLen0 bodies ∧
  gp.st.remUses = st.remUses ∧
  gp.ctrl.nextLbl.toNat = ctrl.nextLbl.toNat + bodies.length ∧
  (∀ l, 1 ≤ l → l < ctrl.nextLbl.toNat →
    gp.ctrl.lblSlots.getD l [] = ctrl.lblSlots.getD l []) ∧
  SlotPoolInv0 gp.free gp.nxt gp.st.maxSlots (preRes.nextVid.toNat + fnMaxJump) ∧
  cur.nextSlot.toNat ≤ gp.nxt.toNat ∧ gp.nxt.toNat ≤ gp.st.nextVid.toNat ∧
  st.maxSlots.toNat ≤ gp.st.maxSlots.toNat ∧
  (∀ x, x ∈ gp.free → x ∈ cur.freeSlots) ∧
  (∀ v < st.nextVid.toNat, arrGetU0 gp.st.vslot (UInt32.ofNat v) =
    arrGetU0 st.vslot (UInt32.ofNat v)) ∧
  (∀ info ∈ glNewFwd, LblInfoOk0 preRes.escaped gp.st gp.ctrl info ∧
    ctrl.nextLbl.toNat ≤ info.lbl.toNat ∧ info.lbl.toNat < gp.ctrl.nextLbl.toNat ∧
    info.outerVenv = cur.venv ∧ info.outerVT = mCur.vT ∧ info.waiting = true ∧
    info.nxt.toNat ≤ gp.nxt.toNat ∧
    (∀ s ∈ info.tgts, s.toNat < gp.nxt.toNat ∧ s ∉ gp.free ∧
      (s ∈ cur.freeSlots ∨ cur.nextSlot.toNat ≤ s.toNat))) ∧
  (∀ (i : Nat) (hi1 : i < glNewFwd.length) (hi2 : i < bodies.length),
    (glNewFwd[i]'hi1).pts = (bodies[i]'hi2).1 ∧
    (glNewFwd[i]'hi1).outerNextVid.toNat = blockVidOffset0 st.nextVid.toNat bodies i) ∧
  (∀ (i j : Nat) (hi : i < glNewFwd.length) (hj : j < glNewFwd.length),
    i ≠ j → (∀ s ∈ (glNewFwd[i]'hi).tgts, s ∉ (glNewFwd[j]'hj).tgts) ∧
      (glNewFwd[i]'hi).lbl ≠ (glNewFwd[j]'hj).lbl) ∧
  (∀ v < preSt.nextVid.toNat, outSt.defScope.getD v 0 = preSt.defScope.getD v 0) ∧
  (∀ v, preSt.nextVid.toNat ≤ v → v < outSt.nextVid.toNat →
    nextSc.toNat ≤ outSt.defScope.getD v 0 ∧
    outSt.defScope.getD v 0 < nextSc.toNat + bodies.length) ∧
  (∀ (i : Nat) (hi : i < bodies.length) (v : Nat),
    preSt.nextVid.toNat ≤ v → v < outSt.nextVid.toNat →
    outSt.defScope.getD v 0 = nextSc.toNat + i →
    blockVidOffset0 preSt.nextVid.toNat bodies i ≤ v ∧
      v < blockVidOffset0 preSt.nextVid.toNat bodies i + (bodies[i]'hi).1.length)

private abbrev GroupBlockLive9 (preRes : PreSt0) (nextSc : UInt32) (preSt : PreSt0)
    (curPre : PreItem0) (st : RegaSt0) (cur : RegaTask0) (bodies : List (List Ty0 × TFlat0))
    (outSt : PreSt0) (gp : GroupPrepOut0) (glNewFwd : List LblInfo0) : Prop :=
  ∀ (i : Nat) (hi1 : i < (preBlockItems0 curPre.venv preSt.nextVid nextSc bodies).length)
    (hi2 : i < (blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies).length)
    (_hi3 : i < bodies.length) (hi4 : i < glNewFwd.length) (v : Nat),
    v < gp.st.nextVid.toNat →
    LiveInTask0 preRes.escaped outSt gp.st
      ((preBlockItems0 curPre.venv preSt.nextVid nextSc bodies)[i]'hi1)
      ((blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies)[i]'hi2) v →
    (v < st.nextVid.toNat ∧ preRes.escaped.getD v 0 = 1 ∧ UInt32.ofNat v ∈ cur.venv) ∨
    ((glNewFwd[i]'hi4).outerNextVid.toNat ≤ v ∧
      v < (glNewFwd[i]'hi4).outerNextVid.toNat + (glNewFwd[i]'hi4).pts.length ∧
      arrGetU0 gp.st.vslot (UInt32.ofNat v) ∈ (glNewFwd[i]'hi4).tgts)

private theorem regaStep0_group_k_live {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest : List RegaTask0} {mCur : TaskMeta0} {restMeta : List TaskMeta0}
    {bodies : List (List Ty0 × TFlat0)} {k : TFlat0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: restPre) seenJnz st ctrl
      (cur :: rest) (mCur :: restMeta))
    (hcur_ok : TaskMetaOk0 ctx (preRes.nextVid.toNat + fnMaxJump) preRes.escaped preSt st ctrl
      curPre cur mCur)
    (hpn_g : curPre.node = .group bodies k)
    (hwfk : WfNode0 ctx mCur.vT (legalAddSigs0 bodies mCur.lT) k)
    (hfitk : k.sigLensFitU32 = true) (hnbk : k.noNegBool = true)
    {outSt : PreSt0} {gp : GroupPrepOut0} {glNewFwd : List LblInfo0}
    (hpf : GroupPrepFacts9 fnMaxJump preRes nextSc preSt st ctrl cur mCur bodies outSt gp glNewFwd)
    (hlT_eq : legalAddSigs0 bodies mCur.lT = glNewFwd.reverse.map LblInfo0.pts ++ mCur.lT) :
    let lT' := legalAddSigs0 bodies mCur.lT; let glNewRev := glNewFwd.reverse
    let mK := TaskMeta0.mk mCur.vT lT' (glNewRev ++ mCur.gl) none
    let tK := RegaTask0.mk 0 k cur.venv gp.lenv gp.free gp.nxt
    let pK := PreItem0.mk k curPre.venv (nextSc + UInt32.ofNat bodies.length)
    (∀ v < gp.st.nextVid.toNat, LiveInTask0 preRes.escaped outSt gp.st pK tK v →
      v < st.nextVid.toNat ∧ preRes.escaped.getD v 0 = 1 ∧ UInt32.ofNat v ∈ cur.venv) ∧
    GroupBlockLive9 preRes nextSc preSt curPre st cur bodies outSt gp glNewFwd ∧
    TaskMetaOk0 ctx (preRes.nextVid.toNat + fnMaxJump) preRes.escaped outSt gp.st gp.ctrl
      pK tK mK := by
  intro lT' glNewRev mK tK pK
  obtain ⟨_, hpv, hvlen, hvlt, hllen, hgl, hgi, _, _, _, _, _, hinfo_ok, hwait, _, hlive⟩ := hcur_ok
  obtain ⟨hlen_gl, hgp_lenv, hgp_nv, hout_nv, _, hgp_nl, hgp_get_old, hgp_pool, hgp_nlo, hgp_nnv,
    hgp_ms, hgp_fr, hgp_vsl, hgl_mem, hgl_at, _, hout_ds_old, hout_ds_new, hout_ds_at⟩ := hpf
  have hsc_lt : nextSc.toNat + bodies.length < 2 ^ 32 := by
    have hns := h.pre_inv.nextSc_bound; rw [List.map_cons, List.length_cons, hpn_g] at hns
    dsimp only [workNodeCount0, nodeCount0] at hns
    exact lt32_of_lt31_9 (group_sc_lt31_9 hns.1 (blocksNodeCount0_ge_len bodies)
      (workPreNodeCount0_ge_len restPre))
  have hnvb : preSt.nextVid.toNat + blocksParamLen0 bodies < 2 ^ 32 := by
    have hnv := h.pre_inv.nextVid_bound; rw [List.map_cons, hpn_g] at hnv
    dsimp only [workBinderCount0, binderCount0] at hnv
    exact lt32_of_lt31_9 (group_nv_lt31_9 hnv (blocksParamLen0_le_binderCount0 bodies))
  have hitems_at := preBlockItems0_at_lt curPre.venv bodies preSt.nextVid nextSc hnvb hsc_lt
  have hlive_k : ∀ v < gp.st.nextVid.toNat, LiveInTask0 preRes.escaped outSt gp.st pK tK v →
      v < st.nextVid.toNat ∧ preRes.escaped.getD v 0 = 1 ∧ UInt32.ofNat v ∈ cur.venv := by
    intro v hv hlv
    rcases hlv with ⟨hes, hvmem⟩ | ⟨_, hsc_v, _⟩
    · have hv' : v < st.nextVid.toNat := by
        have := hvlt (UInt32.ofNat v) hvmem
        rwa [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hv (UInt32.toNat_lt _))] at this
      exact ⟨hv', hes, hvmem⟩
    · dsimp only [pK] at hsc_v
      have hb32 : bodies.length < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hsc_lt
      have hsc_k : (nextSc + UInt32.ofNat bodies.length).toNat =
          nextSc.toNat + bodies.length := by
        rw [UInt32.toNat_add, u32_toNat_ofNat7, Nat.mod_eq_of_lt hb32, Nat.mod_eq_of_lt hsc_lt]
      rw [hsc_k] at hsc_v
      by_cases hvo : v < preSt.nextVid.toNat
      · rw [hout_ds_old v hvo] at hsc_v
        exact absurd hsc_v
          (Nat.ne_of_gt (Nat.lt_of_lt_of_le (h.pre_inv.defScope_lt v hvo) (Nat.le_add_right _ _)))
      · have hv_out : v < outSt.nextVid.toNat := by rw [hout_nv, ← h.st_nv, ← hgp_nv]; exact hv
        exact absurd hsc_v (Nat.ne_of_gt (hout_ds_new v (Nat.le_of_not_lt hvo) hv_out).2)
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
        arrGetU0 gp.st.vslot (UInt32.ofNat v) ∈ info.tgts := fun hlo hhi => by
      have hq : v - info.outerNextVid.toNat < info.pts.length := sub_lt_of_lt_add9 hlo hhi
      rw [u32_ofNat_eq_add_sub9 hlo hhi hinfo_ub, hinfo_vsl _ hq,
        listGetD_eq_getElem7 info.tgts 0 _ (hinfo_len.symm ▸ hq)]
      exact List.getElem_mem _
    by_cases hvo : v < st.nextVid.toNat
    · have hvo_nv : v < info.outerNextVid.toNat := by
        dsimp only [info]; rw [hgi_at.2, h.st_nv]
        exact Nat.lt_of_lt_of_le (h.st_nv ▸ hvo) hi_at.2.2.1
      rcases hlv with ⟨hes, hvmem⟩ | ⟨_, hsc_v, _⟩
      · rw [htb_at] at hvmem; dsimp only at hvmem
        rcases (mem_pushFreshVids0 info.pts.length info.outerNextVid cur.venv _).mp hvmem
          with hm0 | ⟨q, hq, hqe⟩
        · exact Or.inl ⟨hvo, hes, hm0⟩
        · exfalso; have hn := congrArg UInt32.toNat hqe
          rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hv (UInt32.toNat_lt _)),
            u32_add_ofNat_lt7 (Nat.lt_trans (Nat.add_lt_add_left hq _) hinfo_ub)] at hn
          exact Nat.not_lt.mpr (hn ▸ Nat.le_add_right _ _) hvo_nv
      · exfalso; rw [hout_ds_old v (h.st_nv ▸ hvo), hi_at.1] at hsc_v
        dsimp only at hsc_v; rw [hi_at.2.1] at hsc_v
        exact Nat.not_lt.mpr (Nat.le_add_right _ _)
          (hsc_v ▸ h.pre_inv.defScope_lt v (h.st_nv ▸ hvo))
    · right
      change info.outerNextVid.toNat ≤ v ∧ v < info.outerNextVid.toNat + info.pts.length ∧
        arrGetU0 gp.st.vslot (UInt32.ofNat v) ∈ info.tgts
      rcases hlv with ⟨_, hvmem⟩ | ⟨_, hsc_v, _⟩
      · rw [htb_at] at hvmem; dsimp only at hvmem
        rcases (mem_pushFreshVids0 info.pts.length info.outerNextVid cur.venv _).mp hvmem
          with hm0 | ⟨q, hq, hqe⟩
        · exfalso; have hlt := hvlt (UInt32.ofNat v) hm0
          rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hv (UInt32.toNat_lt _))] at hlt
          exact hvo hlt
        · have hn := congrArg UInt32.toNat hqe
          rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hv (UInt32.toNat_lt _)),
            u32_add_ofNat_lt7 (Nat.lt_trans (Nat.add_lt_add_left hq _) hinfo_ub)] at hn
          have hlo : info.outerNextVid.toNat ≤ v := hn ▸ Nat.le_add_right _ _
          have hhi : v < info.outerNextVid.toNat + info.pts.length :=
            hn ▸ Nat.add_lt_add_left hq _
          exact ⟨hlo, hhi, hrng_tgt hlo hhi⟩
      · rw [hi_at.1] at hsc_v; dsimp only at hsc_v; rw [hi_at.2.1] at hsc_v
        have hbd := hout_ds_at i hi3 v (Nat.le_of_not_lt (h.st_nv ▸ hvo))
          (by rw [hout_nv, ← h.st_nv, ← hgp_nv]; exact hv) hsc_v.symm
        have hov_eq : info.outerNextVid.toNat = blockVidOffset0 preSt.nextVid.toNat bodies i := by
          dsimp only [info]; rw [hgi_at.2, h.st_nv]
        have hpts_eq : info.pts.length = (bodies[i]'hi3).1.length := by
          dsimp only [info]; exact congrArg List.length hgi_at.1
        have hlo : info.outerNextVid.toNat ≤ v := hov_eq.symm ▸ hbd.1
        have hhi : v < info.outerNextVid.toNat + info.pts.length :=
          hov_eq.symm ▸ hpts_eq.symm ▸ hbd.2
        exact ⟨hlo, hhi, hrng_tgt hlo hhi⟩
  · dsimp only [pK, tK, mK, lT', glNewRev]
    refine ⟨rfl, hpv, hvlen, fun v hm => Nat.lt_of_lt_of_le (hvlt v hm)
        (hgp_nv ▸ Nat.le_add_right _ _),
      by rw [hgp_lenv, hlT_eq, List.length_append, List.length_append, List.length_map,
           List.length_map, hllen],
      by rw [hgp_lenv, List.length_append, List.length_append,
           List.length_map, List.length_reverse, hgl],
      fun j hj1 hj2 hj3 =>
        group_gl_getElem9 rfl (fun _ _ _ => ⟨rfl, rfl⟩) hgi hgp_lenv hlT_eq j hj1 hj2 hj3,
      hwfk, hfitk, hnbk, hgp_pool, hgp_nnv,
      fun info hi => by
        rcases List.mem_append.mp hi with hi1 | hi2
        · exact (hgl_mem info (List.mem_reverse.mp hi1)).1
        · exact lblInfoOk0_mono (hinfo_ok info hi2) (hgp_nl ▸ Nat.le_add_right _ _) hgp_get_old
            (hgp_nv ▸ Nat.le_add_right _ _) hgp_ms hgp_vsl,
      fun info hi hw => by
        rcases List.mem_append.mp hi with hi1 | hi2
        · have hmi := hgl_mem info (List.mem_reverse.mp hi1)
          refine ⟨fun s hs => ⟨(hmi.2.2.2.2.2.2.2 s hs).1, (hmi.2.2.2.2.2.2.2 s hs).2.1⟩,
            fun v hv hlv => ?_⟩
          obtain ⟨hvo, hes, hvmem⟩ := hlive_k v hv hlv; rw [hgp_vsl v hvo]
          have hlc := hlive v hvo (Or.inl ⟨hes, hvmem⟩); intro hm
          rcases (hmi.2.2.2.2.2.2.2 _ hm).2.2 with hfr | hge
          · exact hlc.2.1 hfr
          · exact Nat.not_lt.mpr hge hlc.1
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
    {bodies : List (List Ty0 × TFlat0)} {outSt : PreSt0} {gp : GroupPrepOut0}
    {glNewFwd : List LblInfo0}
    (hst_nv : st.nextVid = preSt.nextVid)
    (hcur_ok : TaskMetaOk0 ctx (preRes.nextVid.toNat + fnMaxJump) preRes.escaped preSt st ctrl
      curPre cur mCur)
    (hblocks : ∀ entry ∈ bodies, entry.1.length < 2 ^ 32 ∧
      WfNode0 ctx (pushTys0 entry.1 mCur.vT) (legalAddSigs0 bodies mCur.lT) entry.2 ∧
      entry.2.sigLensFitU32 = true ∧ entry.2.noNegBool = true)
    (hpf : GroupPrepFacts9 fnMaxJump preRes nextSc preSt st ctrl cur mCur bodies outSt gp glNewFwd)
    (hnvb : preSt.nextVid.toNat + blocksParamLen0 bodies < 2 ^ 32)
    (hsc_lt : nextSc.toNat + bodies.length < 2 ^ 32)
    (hlT_eq : legalAddSigs0 bodies mCur.lT = glNewFwd.reverse.map LblInfo0.pts ++ mCur.lT)
    (hlive_b : GroupBlockLive9 preRes nextSc preSt curPre st cur bodies outSt gp glNewFwd)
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
  obtain ⟨_, hpv, hvlen, hvlt, hllen, hgl, hgi, _, _, _, _, _, hinfo_ok, hwait, _, hlive⟩ := hcur_ok
  obtain ⟨hlen_gl, hgp_lenv, hgp_nv, _, _, hgp_nl, hgp_get_old, hgp_pool, hgp_nlo, hgp_nnv,
    hgp_ms, hgp_fr, hgp_vsl, hgl_mem, hgl_at, hgl_disj, _, _, _⟩ := hpf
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
      have hlt : blockVidOffset0 preSt.nextVid.toNat bodies j < 2 ^ 32 := by
        have h1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hinfo_ub
        dsimp only [info] at h1; rwa [hgi_at.2, hst_nv] at h1
      rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt hlt, hgi_at.2, hst_nv])
    rw [hpv, ← hgi_at.1, hov_b]
  · dsimp only; rw [pushFreshVids0_length, hvlen, pushTys0_eq_pushTypes, pushTypes_length]
  · dsimp only; intro v hm
    rcases (mem_pushFreshVids0 info.pts.length info.outerNextVid cur.venv v).mp hm
      with h0 | ⟨q, hq, rfl⟩
    · exact Nat.lt_of_lt_of_le (hvlt v h0) (hgp_nv ▸ Nat.le_add_right _ _)
    · rw [u32_add_ofNat_lt7 (Nat.lt_trans (Nat.add_lt_add_left hq _) hinfo_ub)]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _) hinfo_ov
  · dsimp only [lT']; rw [hgp_lenv, hlT_eq, List.length_append, List.length_append, List.length_map,
      List.length_map, hllen]
  · dsimp only [glNewRev]; rw [hgp_lenv, List.length_append, List.length_append, clearWait_length,
      List.length_map]; rw [hgl]
  · intro r hr1 hr2 hr3
    exact group_gl_getElem9 (clearWait_length ..) (fun _ h1 h2 => clearWait_getElem h1 h2)
      hgi hgp_lenv hlT_eq r hr1 hr2 hr3
  · have := hgi_at.1; dsimp only [info]; rw [this]; exact hblock_wf.2.1
  · intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact clearWait_lblInfoOk (fun inf hm => (hgl_mem inf (List.mem_reverse.mp hm)).1) hx1
    · exact lblInfoOk0_mono (hinfo_ok x hx2) (hgp_nl ▸ Nat.le_add_right _ _) hgp_get_old
        (hgp_nv ▸ Nat.le_add_right _ _) hgp_ms hgp_vsl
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
        · exact Nat.not_lt.mpr hge hlc.1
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
        · exact Nat.not_lt.mpr hge ((hwait x hx2 hw).1 _ hm).1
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
      · exact Nat.not_lt.mpr (hcol.symm ▸ hge) hlc.1
    · rw [hgp_vsl w hwo]; have hlc := hlive w hwo (Or.inl ⟨hesw, hwmem⟩)
      have hsv := hinfo_mem.2.2.2.2.2.2.2 _ hlocv.2.2; intro hcol
      rcases hsv.2.2 with hfr | hge
      · exact hlc.2.1 (hcol ▸ hfr)
      · exact Nat.not_lt.mpr (hcol ▸ hge) hlc.1
    · have hqv : v - info.outerNextVid.toNat < info.pts.length :=
        sub_lt_of_lt_add9 hlocv.1 hlocv.2.1
      have hqw : w - info.outerNextVid.toNat < info.pts.length :=
        sub_lt_of_lt_add9 hlocw.1 hlocw.2.1
      rw [u32_ofNat_eq_add_sub9 hlocv.1 hlocv.2.1 hinfo_ub,
        u32_ofNat_eq_add_sub9 hlocw.1 hlocw.2.1 hinfo_ub, hinfo_vsl _ hqv, hinfo_vsl _ hqw]
      exact list_nodup_getD_ne hinfo_nd (hinfo_len.symm ▸ hqw) (hinfo_len.symm ▸ hqv)
        (sub_ne_of_ne9 hlocv.1 hlocw.1 hne)

private theorem regaStep0_group_items_ok {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest : List RegaTask0} {mCur : TaskMeta0} {restMeta : List TaskMeta0}
    {bodies : List (List Ty0 × TFlat0)} {k : TFlat0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: restPre) seenJnz st ctrl
      (cur :: rest) (mCur :: restMeta))
    (hcur_ok : TaskMetaOk0 ctx (preRes.nextVid.toNat + fnMaxJump) preRes.escaped preSt st ctrl
      curPre cur mCur)
    (hpn_g : curPre.node = .group bodies k)
    (hwfk : WfNode0 ctx mCur.vT (legalAddSigs0 bodies mCur.lT) k)
    (hfitk : k.sigLensFitU32 = true) (hnbk : k.noNegBool = true)
    (hblocks : ∀ entry ∈ bodies, entry.1.length < 2 ^ 32 ∧
      WfNode0 ctx (pushTys0 entry.1 mCur.vT) (legalAddSigs0 bodies mCur.lT) entry.2 ∧
      entry.2.sigLensFitU32 = true ∧ entry.2.noNegBool = true)
    {outSt : PreSt0} {gp : GroupPrepOut0} {glNewFwd : List LblInfo0}
    (hpf : GroupPrepFacts9 fnMaxJump preRes nextSc preSt st ctrl cur mCur bodies outSt gp glNewFwd)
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
    GroupBlockLive9 preRes nextSc preSt curPre st cur bodies outSt gp glNewFwd ∧
    (∀ (i : Nat) (h1 : i < (pK :: (items ++ restPre)).length)
      (h2 : i < (tK :: (tBs ++ rest)).length) (h3 : i < (mK :: (mBs ++ restMeta)).length),
      TaskMetaOk0 ctx (preRes.nextVid.toNat + fnMaxJump) preRes.escaped outSt gp.st gp.ctrl
        ((pK :: (items ++ restPre))[i]'h1) ((tK :: (tBs ++ rest))[i]'h2)
        ((mK :: (mBs ++ restMeta))[i]'h3)) := by
  intro lT' glNewRev mK items tK tBs mBs pK
  have hpf' := hpf
  obtain ⟨hlen_gl, _, hgp_nv, hout_nv, hgp_rem, hgp_nl, hgp_get_old, hgp_pool, _, _, hgp_ms,
    _, hgp_vsl, _, hgl_at, _, hout_ds_old, hout_ds_new, _⟩ := hpf'
  have hsc_lt : nextSc.toNat + bodies.length < 2 ^ 32 := by
    have hns := h.pre_inv.nextSc_bound; rw [List.map_cons, List.length_cons, hpn_g] at hns
    dsimp only [workNodeCount0, nodeCount0] at hns
    exact lt32_of_lt31_9 (group_sc_lt31_9 hns.1 (blocksNodeCount0_ge_len bodies)
      (workPreNodeCount0_ge_len restPre))
  have hnvb : preSt.nextVid.toNat + blocksParamLen0 bodies < 2 ^ 32 := by
    have hnv := h.pre_inv.nextVid_bound; rw [List.map_cons, hpn_g] at hnv
    dsimp only [workBinderCount0, binderCount0] at hnv
    exact lt32_of_lt31_9 (group_nv_lt31_9 hnv (blocksParamLen0_le_binderCount0 bodies))
  have hlT_eq : lT' = glNewRev.map LblInfo0.pts ++ mCur.lT := by
    dsimp only [lT', glNewRev]
    rw [legalAddSigs0_eq_map_pts_rev]; congr 1
    rw [List.map_reverse, List.reverse_inj]
    apply List.ext_getElem (by rw [List.length_map, List.length_map, hlen_gl])
    intro i h1 h2; simp only [List.getElem_map] at h1 h2 ⊢
    exact (hgl_at i (by rw [List.length_map] at h2; exact h2)
      (by rw [List.length_map] at h1; exact h1)).1.symm
  obtain ⟨hlive_k, hlive_b, hitem_k⟩ := regaStep0_group_k_live h hcur_ok hpn_g hwfk hfitk hnbk
    hpf hlT_eq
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
    have hmb_eq : mBs.length = bodies.length := hlen_mBs.trans hlen_gl
    by_cases hj_b : j < bodies.length
    · have hj1 : j < items.length := hlen_items.symm ▸ hj_b
      have hj2 : j < tBs.length := hlen_tBs.symm ▸ hj_b
      have hj3 : j < glNewFwd.length := hlen_gl.symm ▸ hj_b
      have hj4 : j < mBs.length := hmb_eq.symm ▸ hj_b
      dsimp only [List.getElem_cons_succ]
      rw [List.getElem_append_left hj1, List.getElem_append_left hj2,
        List.getElem_append_left hj4]
      exact regaStep0_group_item_block h.st_nv hcur_ok hblocks hpf hnvb hsc_lt hlT_eq hlive_b
        hj1 hj2 hj3 hj4 hj_b
    · have hge_b : bodies.length ≤ j := Nat.le_of_not_lt hj_b
      have hj'_lt : j - bodies.length < restPre.length := sub_lt_of_lt_add9 hge_b
        (hlen_items ▸ List.length_append ▸ Nat.lt_of_succ_lt_succ h1)
      have hj'_r : j - bodies.length < rest.length := sub_lt_of_lt_add9 hge_b
        (hlen_tBs ▸ List.length_append ▸ Nat.lt_of_succ_lt_succ h2)
      have hj'_m : j - bodies.length < restMeta.length := sub_lt_of_lt_add9 hge_b
        (hmb_eq ▸ List.length_append ▸ Nat.lt_of_succ_lt_succ h3)
      dsimp only [List.getElem_cons_succ]
      rw [(List.getElem_append_right (hlen_items.symm ▸ hge_b)).trans
          (list_getElem_idx_eq (by rw [hlen_items]) _ hj'_lt),
        (List.getElem_append_right (hlen_tBs.symm ▸ hge_b)).trans
          (list_getElem_idx_eq (by rw [hlen_tBs]) _ hj'_r),
        (List.getElem_append_right (hmb_eq.symm ▸ hge_b)).trans
          (list_getElem_idx_eq (by rw [hmb_eq]) _ hj'_m)]
      have htm := h.items_ok ((j - bodies.length) + 1) (Nat.succ_lt_succ hj'_lt)
        (Nat.succ_lt_succ hj'_r) (Nat.succ_lt_succ hj'_m)
      dsimp only [List.getElem_cons_succ] at htm
      refine taskMetaOk0_mono_rest htm (fun w hw1 hw2 => by
        have hds := hout_ds_new w (h.st_nv ▸ hw1) hw2
        have hrl := hrest_lt (restPre[j - bodies.length]'hj'_lt) (List.getElem_mem hj'_lt)
        exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hrl hds.1))
        hout_ds_old (hout_nv ▸ Nat.le_add_right _ _)
        h.st_nv (u32_ext7 (by rw [hgp_nv, hout_nv, h.st_nv])) hgp_ms hgp_pool.2.2.2.1 hgp_vsl
        (hgp_nl ▸ Nat.le_add_right _ _) hgp_get_old (fun _ _ _ _ => by rw [hgp_rem])

private theorem regaStep0_group_later_live {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest : List RegaTask0} {mCur : TaskMeta0} {restMeta : List TaskMeta0}
    {bodies : List (List Ty0 × TFlat0)} {k : TFlat0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: restPre) seenJnz st ctrl
      (cur :: rest) (mCur :: restMeta))
    {outSt : PreSt0} {gp : GroupPrepOut0} {glNewFwd : List LblInfo0}
    (hpf : GroupPrepFacts9 fnMaxJump preRes nextSc preSt st ctrl cur mCur bodies outSt gp glNewFwd)
    (hrest_scopes : ∀ p ∈ restPre, p.scope ≠ curPre.scope)
    (hrest_lt : ∀ p ∈ restPre, p.scope.toNat < nextSc.toNat)
    (hlive_b : GroupBlockLive9 preRes nextSc preSt curPre st cur bodies outSt gp glNewFwd) :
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
  obtain ⟨hlen_gl, _, hgp_nv, hout_nv, hgp_rem, _, _, _, _, _, _, _, hgp_vsl, hgl_mem, _,
    hgl_disj, hout_ds_old, hout_ds_new, _⟩ := hpf
  have hlen_tBs : tBs.length = bodies.length :=
    blockTasksFwd0_len cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies hlen_gl
  have hlen_items : items.length = bodies.length :=
    (preBlockItems0_counts curPre.venv preSt.nextVid nextSc bodies).1
  have hlen_mBs : mBs.length = glNewFwd.length :=
    groupBlockMetas0_length mCur.vT lT' glNewRev mCur.gl glNewFwd
  have hmb_eq : mBs.length = bodies.length := hlen_mBs.trans hlen_gl
  have hlen_mrest : restMeta.length = rest.length := Nat.succ.inj h.len_mw
  have hrest_live : ∀ (r : Nat) (hr1 : r < restPre.length) (hr2 : r < rest.length),
      LiveInTask0 preRes.escaped outSt gp.st (restPre[r]'hr1) (rest[r]'hr2) w →
      w < st.nextVid.toNat ∧
      LiveInTask0 preRes.escaped preSt st (restPre[r]'hr1) (rest[r]'hr2) w := by
    intro r hr1 hr2 hlv
    rcases hlv with ⟨hes, hvmem⟩ | ⟨hes, hsc_v, hpos⟩
    · have htm := h.items_ok (r + 1) (Nat.succ_lt_succ hr1) (Nat.succ_lt_succ hr2)
        (Nat.succ_lt_succ (hlen_mrest.symm ▸ hr2))
      dsimp only [List.getElem_cons_succ] at htm
      have hw_lt : w < st.nextVid.toNat := by
        have := htm.2.2.2.1 (UInt32.ofNat w) hvmem
        rwa [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hw (UInt32.toNat_lt _))] at this
      exact ⟨hw_lt, Or.inl ⟨hes, hvmem⟩⟩
    · have hw_lt : w < st.nextVid.toNat := Nat.lt_of_not_le fun hge => False.elim <| by
        have hbd := hout_ds_new w (h.st_nv ▸ hge) (by rw [hout_nv, ← h.st_nv, ← hgp_nv]; exact hw)
        have hrl := hrest_lt (restPre[r]'hr1) (List.getElem_mem hr1)
        exact Nat.not_lt.mpr hbd.1 (hsc_v ▸ hrl)
      rw [hout_ds_old w (h.st_nv ▸ hw_lt)] at hsc_v; rw [hgp_rem] at hpos
      exact ⟨hw_lt, Or.inr ⟨hes, hsc_v, hpos⟩⟩
  have hcur_cov : ∀ (r : Nat) (hr1 : r < restPre.length) (hr2 : r < rest.length),
      LiveInTask0 preRes.escaped outSt gp.st (restPre[r]'hr1) (rest[r]'hr2) w →
      (w < st.nextVid.toNat ∧ preRes.escaped.getD w 0 = 1 ∧ UInt32.ofNat w ∈ cur.venv) ∨
      ∃ info ∈ mCur.gl, info.waiting = true ∧
        arrGetU0 st.vslot (UInt32.ofNat w) ∈ info.tgts := by
    intro r hr1 hr2 hlv
    obtain ⟨hw_lt, hj_old⟩ := hrest_live r hr1 hr2 hlv
    have hcov := h.later_live 0 (r + 1) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      (Nat.zero_lt_succ _) (Nat.succ_lt_succ hr1) (Nat.succ_lt_succ hr2)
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
    intro idx hi1' hi2' hi3' hi4' _ hes hvmem
    rw [blockTasksFwd0_getElem cur.venv gp.lenv gp.free gp.nxt hlen_gl hi2' hi4' hi3']
    exact Or.inl ⟨hes, (mem_pushFreshVids0 _ _ _ _).mpr (Or.inl hvmem)⟩
  cases j with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ j0 =>
    dsimp only [List.getElem_cons_succ] at hlive_j
    by_cases hj_b : j0 < bodies.length
    · have hj1' : j0 < items.length := hlen_items.symm ▸ hj_b
      have hj2' : j0 < tBs.length := hlen_tBs.symm ▸ hj_b
      have hj3' : j0 < glNewFwd.length := hlen_gl.symm ▸ hj_b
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
        have hi_lt : i0 < j0 := Nat.lt_of_succ_lt_succ hij
        have hi_b : i0 < bodies.length := Nat.lt_trans hi_lt hj_b
        have hi1' : i0 < items.length := hlen_items.symm ▸ hi_b
        have hi2' : i0 < tBs.length := hlen_tBs.symm ▸ hi_b
        have hi3' : i0 < glNewFwd.length := hlen_gl.symm ▸ hi_b
        have hi4' : i0 < mBs.length := hmb_eq.symm ▸ hi_b
        dsimp only [List.getElem_cons_succ]
        rw [List.getElem_append_left hi1', List.getElem_append_left hi2',
          List.getElem_append_left hi4']
        rw [groupBlockMetas0_getElem mCur.vT lT' glNewRev mCur.gl hi4' hi3']; dsimp only
        rcases hlj with ⟨hw_lt, hes, hvmem⟩ | hloc
        · exact Or.inl (hvenv_sub i0 hi1' hi2' hi_b hi3' hw_lt hes hvmem)
        · have hne_lbl : (glNewFwd[j0]'hj3').lbl ≠ (glNewFwd[i0]'hi3').lbl :=
            fun he => (hgl_disj i0 j0 hi3' hj3' (Nat.ne_of_lt hi_lt)).2 he.symm
          have hcw_mem : (glNewFwd[j0]'hj3') ∈
              clearWait (glNewFwd[i0]'hi3').lbl glNewRev := by
            dsimp only [clearWait]
            refine List.mem_map.mpr ⟨glNewFwd[j0]'hj3',
              List.mem_reverse.mpr (List.getElem_mem hj3'), by simp [hne_lbl]⟩
          exact Or.inr ⟨glNewFwd[j0]'hj3', List.mem_append_left _ hcw_mem,
            (hgl_mem _ (List.getElem_mem hj3')).2.2.2.2.2.1, hloc.2.2⟩
    · have hge_j : bodies.length ≤ j0 := Nat.le_of_not_lt hj_b
      have hj_r1 : j0 - bodies.length < restPre.length := sub_lt_of_lt_add9 hge_j
        (hlen_items ▸ List.length_append ▸ Nat.lt_of_succ_lt_succ hj1)
      have hj_r2 : j0 - bodies.length < rest.length := sub_lt_of_lt_add9 hge_j
        (hlen_tBs ▸ List.length_append ▸ Nat.lt_of_succ_lt_succ hj2)
      rw [(List.getElem_append_right (hlen_items.symm ▸ hge_j)).trans
          (list_getElem_idx_eq (by rw [hlen_items]) _ hj_r1),
        (List.getElem_append_right (hlen_tBs.symm ▸ hge_j)).trans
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
        · have hi1' : i0 < items.length := hlen_items.symm ▸ hi_b
          have hi2' : i0 < tBs.length := hlen_tBs.symm ▸ hi_b
          have hi3' : i0 < glNewFwd.length := hlen_gl.symm ▸ hi_b
          have hi4' : i0 < mBs.length := hmb_eq.symm ▸ hi_b
          rw [List.getElem_append_left hi1', List.getElem_append_left hi2',
            List.getElem_append_left hi4']
          rw [groupBlockMetas0_getElem mCur.vT lT' glNewRev mCur.gl hi4' hi3']; dsimp only
          rcases hcur_cov (j0 - bodies.length) hj_r1 hj_r2 hlive_j
            with ⟨hw_lt, hes, hvmem⟩ | ⟨info, hm, hwt, hsl⟩
          · exact Or.inl (hvenv_sub i0 hi1' hi2' hi_b hi3' hw_lt hes hvmem)
          · have hw_lt := (hrest_live (j0 - bodies.length) hj_r1 hj_r2 hlive_j).1
            exact Or.inr ⟨info, List.mem_append_right _ hm, hwt,
              by rw [hgp_vsl w hw_lt]; exact hsl⟩
        · have hge_i : bodies.length ≤ i0 := Nat.le_of_not_lt hi_b
          have hi_r1 : i0 - bodies.length < restPre.length := sub_lt_of_lt_add9 hge_i
            (hlen_items ▸ List.length_append ▸ Nat.lt_of_succ_lt_succ hi1)
          have hi_r2 : i0 - bodies.length < rest.length := sub_lt_of_lt_add9 hge_i
            (hlen_tBs ▸ List.length_append ▸ Nat.lt_of_succ_lt_succ hi2)
          have hi_r3 : i0 - bodies.length < restMeta.length := sub_lt_of_lt_add9 hge_i
            (hmb_eq ▸ List.length_append ▸ Nat.lt_of_succ_lt_succ hi3)
          rw [(List.getElem_append_right (hlen_items.symm ▸ hge_i)).trans
              (list_getElem_idx_eq (by rw [hlen_items]) _ hi_r1),
            (List.getElem_append_right (hlen_tBs.symm ▸ hge_i)).trans
              (list_getElem_idx_eq (by rw [hlen_tBs]) _ hi_r2),
            (List.getElem_append_right (hmb_eq.symm ▸ hge_i)).trans
              (list_getElem_idx_eq (by rw [hmb_eq]) _ hi_r3)]
          obtain ⟨hw_lt, hj_old⟩ := hrest_live (j0 - bodies.length) hj_r1 hj_r2 hlive_j
          have hcov := h.later_live ((i0 - bodies.length) + 1) ((j0 - bodies.length) + 1)
            (Nat.succ_lt_succ hi_r1) (Nat.succ_lt_succ hi_r2) (Nat.succ_lt_succ hi_r3)
            (Nat.succ_lt_succ hj_r1) (Nat.succ_lt_succ hj_r2)
            (Nat.succ_lt_succ (sub_lt_sub_right9 hge_i (Nat.lt_of_succ_lt_succ hij)))
            w hw_lt hj_old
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
  have hcur_ok := h.items_ok 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  dsimp only [List.getElem_cons_zero] at hcur_ok
  have hcur_ok' := hcur_ok
  obtain ⟨hpn, hpv, hvlen, hvlt, _, _, _, hwf, hfit, hnb, hpool, hnxt_nv,
    _, _, _, hlive⟩ := hcur_ok'
  have hpn_g : curPre.node = .group bodies k := hpn.trans hnd
  rw [hnd] at hwf hfit hnb
  have hfit_bs : blocksSigLensFitU32 bodies = true := by
    dsimp only [TFlat0.sigLensFitU32] at hfit; exact (Bool.and_eq_true _ _ |>.mp hfit).1
  obtain ⟨hwfk, hfitk, hnbk, hblocks⟩ := wfNode0_group_inv hwf hfit hnb
  have hpre_all := regaStep0_group_pre h hpn_g hpv hvlen hvlt hwfk hfitk hnbk hfit_bs hblocks
  obtain ⟨_, hout, _, hpout_nv, hsc_nb, _, hout_ds_old, hout_ds_new, hpre_inv', hpre_run'⟩ :=
    hpre_all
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
    rw [List.map_cons, hnd] at htot; dsimp only [workBinderCount0, binderCount0] at htot
    exact group_st_bd_step9 htot (blocksParamLen0_le_binderCount0 bodies)
  have hnl_bd : ctrl.nextLbl.toNat + bodies.length < 2 ^ 31 := by
    have hnl := h.ctrl_nl; rw [List.map_cons, List.length_cons, hnd] at hnl
    dsimp only [workNodeCount0, nodeCount0] at hnl
    exact group_nl_bd9 hnl.2.1 (blocksNodeCount0_ge_len bodies) (workTaskNodeCount0_ge_len rest)
  have hgp_all := regaPrepGroup0_spec bodies cur.venv mCur.vT gp0 (preRes.nextVid.toNat + fnMaxJump)
    preRes.escaped st.nextVid hvlen hvlt (hst0_eqs.1.symm ▸ Nat.le_refl _) hfit_bs
    (by rw [hst0_eqs.1, hst0_eqs.2.2.1]; exact h.st_vslot_sz)
    (hst0_eqs.1.symm ▸ Nat.lt_of_le_of_lt hst_bd_step h.preRes_nv)
    ⟨hpool.1, hpool.2.1, hst0_eqs.2.1.symm ▸ hpool.2.2.1,
      hst0_eqs.2.1.symm ▸ h.st_maxSl_le, hpool.2.2.2.2⟩
    (Nat.le_trans (Nat.add_le_add_right hnxt_nv _)
      (Nat.le_trans hst_bd_step (Nat.le_add_right _ _)))
    (hst0_eqs.1.symm ▸ hnxt_nv) h.ctrl_nl.1 hnl_bd h.seenJnz_ctrl
    (fun w hw hesc hwmem => by
      rw [hst0_eqs.2.2.1]
      have hlc := hlive w hw (Or.inl ⟨hesc, hwmem⟩)
      exact ⟨hlc.1, hlc.2.1⟩)
  dsimp only at hgp_all
  obtain ⟨glNewFwd, hlen_gl, hgp_lenv, hgp_metas, hgp_nv, hgp_vsz, hgp_rem, _, hgp_fn,
    hgp_nl, hgp_csz, hgp_get_old, hgp_pool, hgp_nlo, _, hgp_nnv, hgp_ms, hgp_fr, hgp_vsl,
    _, hgl_mem, hgl_at, hgl_disj⟩ := hgp_all
  rw [hst0_eqs.1] at hgp_nv; rw [hst0_eqs.2.1] at hgp_ms; rw [hst0_eqs.2.2.2] at hgp_rem
  have hgp_vsl' : ∀ v < st.nextVid.toNat, arrGetU0 gp.st.vslot (UInt32.ofNat v) =
      arrGetU0 st.vslot (UInt32.ofNat v) := fun v hv => by
    rw [hgp_vsl v (hst0_eqs.1.symm ▸ hv), hst0_eqs.2.2.1]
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
  have hlen_rest : restPre.length = rest.length := Nat.succ.inj h.len_pw
  have hlen_mrest : restMeta.length = rest.length := Nat.succ.inj h.len_mw
  have hpre_nv_bd : preSt.nextVid.toNat + blocksParamLen0 bodies < 2 ^ 31 := by
    have hnb' := h.pre_inv.nextVid_bound; rw [List.map_cons, hpn_g] at hnb'
    dsimp only [workBinderCount0, binderCount0] at hnb'
    exact group_nv_lt31_9 hnb' (blocksParamLen0_le_binderCount0 bodies)
  have hsc_b31 : nextSc.toNat + bodies.length < 2 ^ 31 := by
    have hns := h.pre_inv.nextSc_bound; rw [List.map_cons, List.length_cons, hpn_g] at hns
    dsimp only [workNodeCount0, nodeCount0] at hns
    exact group_sc_lt31_9 hns.1 (blocksNodeCount0_ge_len bodies) (workPreNodeCount0_ge_len restPre)
  have hout_ds_at := prePushGroup0_defScope_at curPre.venv bodies preSt nextSc [] hfit_bs
    (lt32_of_lt31_9 hpre_nv_bd) (lt32_of_lt31_9 hsc_b31)
    h.pre_inv.defScope_sz h.pre_inv.uses_sz h.pre_inv.escaped_sz
  have hgl_at' : ∀ i h1 h2, (glNewFwd[i]'h1).pts = (bodies[i]'h2).1 ∧
      (glNewFwd[i]'h1).outerNextVid.toNat = blockVidOffset0 st.nextVid.toNat bodies i := by
    simpa only [gp0, hst0_eqs.1] using hgl_at
  have hpf : GroupPrepFacts9 fnMaxJump preRes nextSc preSt st ctrl cur mCur bodies pOut.st gp
      glNewFwd :=
    ⟨hlen_gl, hgp_lenv, hgp_nv, hpout_nv, hgp_rem, hgp_nl, hgp_get_old, hgp_pool, hgp_nlo,
      hgp_nnv, hgp_ms, hgp_fr, hgp_vsl', hgl_mem, hgl_at', hgl_disj, hout_ds_old, hout_ds_new,
      hout_ds_at⟩
  have hitems_ok_all := regaStep0_group_items_ok h hcur_ok hpn_g hwfk hfitk hnbk hblocks hpf
    hrest_lt
  have hlater := regaStep0_group_later_live (k := k) h hpf hrest_scopes hrest_lt hitems_ok_all.2.1
  have hsub' := preRunAux0_sub_active hpre_inv' hpre_run'
  have hsc_b32 : nextSc.toNat + bodies.length < 2 ^ 32 := lt32_of_lt31_9 hsc_b31
  have hp_items_sc := (preBlockItems0_ok (ctx := ctx) (vT := mCur.vT)
    (lT' := lT') (venv := curPre.venv) (maxVid := pOut.st.nextVid.toNat)
    (bodies := bodies) (nv := preSt.nextVid) (sc := nextSc) (hpv.symm ▸ hvlen)
    (fun w hm => h.st_nv ▸ hvlt w (hpv ▸ hm))
    (hpout_nv.symm ▸ Nat.le_refl _) (UInt32.toNat_lt _) hsc_b32 hblocks).2.1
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
        · dsimp only [pK] at hq_sc; rw [hsc_nb] at hq_sc
          exact absurd hq_sc (Nat.ne_of_gt (Nat.lt_of_lt_of_le hdl (Nat.le_add_right _ _)))
        · rcases List.mem_append.mp hq1 with hq2 | hq3
          · exact absurd (hq_sc ▸ hdl) (Nat.not_lt.mpr (hp_items_sc q hq2))
          · exact ⟨q, hq3, hq_sc⟩
      have hact0 : ActiveDefScope0 preSt (curPre :: restPre) v :=
        ⟨h.st_nv ▸ hv_old, q, List.mem_cons_of_mem _ hq, hq_sc⟩
      have hsc_ne : preSt.defScope.getD v 0 ≠ curPre.scope.toNat := fun he =>
        hrest_scopes q hq (u32_ext7 (hq_sc.trans he))
      have hne_k : preSt.defScope.getD v 0 ≠ (nextSc + UInt32.ofNat bodies.length).toNat :=
        Nat.ne_of_lt (hsc_nb.symm ▸ Nat.lt_of_lt_of_le hdl (Nat.le_add_right _ _))
      have hzero_bs : sameScopeSpineSum0 (UInt32.ofNat v) (preSt.defScope.getD v 0)
          pOut.st.nextVid items = 0 :=
        sameScopeSpineSum0_eq_zero fun p hp =>
          Nat.ne_of_gt (Nat.lt_of_lt_of_le hdl (hp_items_sc p hp))
      have hrest_congr := sameScopeSpineSum0_congr_nv (vid := UInt32.ofNat v)
        (ds := preSt.defScope.getD v 0) (nv₁ := preSt.nextVid) (nv₂ := pOut.st.nextVid)
        (work := restPre) (by rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hv_old
          (UInt32.toNat_lt _))]; exact h.st_nv ▸ hv_old)
        (hpout_nv.symm ▸ Nat.le_add_right _ _) (by
          rw [hpout_nv]; have hnb' := h.pre_inv.nextVid_bound; rw [List.map_cons, hpn_g] at hnb'
          dsimp only [workBinderCount0, binderCount0] at hnb'
          have hpl := blocksParamLen0_le_binderCount0 bodies
          exact lt32_of_lt31_9 (Nat.lt_of_le_of_lt
            (Nat.add_le_add_right (Nat.add_le_add_left
              (Nat.le_trans hpl (Nat.le_add_right _ _)) _) _)
            ((Nat.add_assoc _ _ _).symm ▸ hnb')))
      rw [h.st_rem_active v hv_old hesc hact0]; dsimp only [sameScopeSpineSum0, pK]
      rw [sameScopeSpineSum0_append]
      simp only [hsc_ne, hne_k, ↓reduceIte, Nat.zero_add, hzero_bs, hrest_congr]
    · have hv_pre := Nat.lt_of_lt_of_le hv (hgp_nv.symm ▸ hst_bd_step)
      rw [h.st_rem_future v (Nat.le_of_not_lt hv_old) hv_pre]
      have hout_eq : preStepPush0 curPre (preNoteNode0 curPre.scope curPre.venv
          curPre.node preSt) nextSc restPre = out := rfl
      have hu_eq := hsub'.1.2.2.2.2.2 v (by
        rw [hout_eq, hout_rw]; dsimp only; rw [hpout_nv, ← h.st_nv, ← hgp_nv]; exact hv)
      rw [hout_eq, hout_rw] at hu_eq; dsimp only at hu_eq
      have hesc_v := (prePushGroup0_spec curPre.venv bodies preSt nextSc [] hfit_bs
        (lt32_of_lt31_9 hpre_nv_bd) hsc_b32
        h.pre_inv.defScope_sz h.pre_inv.uses_sz h.pre_inv.escaped_sz).2.2.2.2.2.2.2.2.1 v
      rw [ite_eq_right (h.st_nv ▸ hv_old)] at hesc_v
      rw [hesc_v, Nat.zero_add] at hu_eq; exact hu_eq
  have hout_work : out.work = pK :: (items ++ restPre) := congrArg PreOut0.work hout_rw
  have hout_st : out.st = pOut.st := by rw [hout_rw]
  have hw_len : out.work.length = (pK :: (items ++ restPre)).length :=
    congrArg List.length hout_work
  have hl_len : ls.work.length = (tK :: (tBs ++ rest)).length := congrArg List.length hls_eq.2.2
  refine ⟨glNewFwd,
    { preRes_nv := h.preRes_nv, preRes_ds_sz := h.preRes_ds_sz, preRes_us_sz := h.preRes_us_sz
      preRes_es_sz := h.preRes_es_sz, preRes_es_bit := h.preRes_es_bit, maxBd_lt := h.maxBd_lt
      preRes_us_bd := h.preRes_us_bd, pre_inv := hpre_inv', pre_run := hpre_run'
      len_pw := by rw [hout_work, hls_eq.2.2]; simp only [List.length_cons, List.length_append,
        hlen_items, hlen_tBs, hlen_rest]
      len_mw := by rw [hls_eq.2.2]; simp only [List.length_cons, List.length_append,
        groupBlockMetas0_length, hlen_tBs, hlen_gl, hlen_mrest, Nat.succ_add, Nat.add_succ,
        Nat.add_zero]
      seenJnz_ctrl := hls_eq.2.1.symm ▸ hgp_csz
      maxJump_bd := by
        rw [hls_eq.2.2]; have hm := h.maxJump_bd; rw [List.map_cons, hnd] at hm
        simp only [List.map_cons, List.map_append]; dsimp only [workMaxJumpArity0] at hm ⊢
        rw [workMaxJumpArity0_append, blockTasksFwd0_map_node _ _ _ _ _ _ hlen_gl,
          workMaxJumpArity0_map_snd]; dsimp only [maxJumpArity0, tK] at hm ⊢
        exact group_maxJump_bd9 hm
      ctrl_fn := by rw [hls_eq.2.1, hgp_fn]; exact h.ctrl_fn
      ctrl_nl := by
        rw [hls_eq.2.1, hls_eq.2.2]; have hnl := h.ctrl_nl
        rw [List.map_cons, List.length_cons, hnd] at hnl
        simp only [List.map_cons, List.map_append, List.length_cons, List.length_append]
        dsimp only [workNodeCount0] at hnl ⊢
        rw [workNodeCount0_append, blockTasksFwd0_map_node _ _ _ _ _ _ hlen_gl, hgp_nl]
        dsimp only [nodeCount0, tK, gp0] at hnl ⊢
        rw [hlen_tBs, workNodeCount0_map_snd]
        exact group_ctrl_nl9 hnl.1 hnl.2.1 hnl.2.2
      st_nv := by
        rw [hls_eq.1, hout_st]; exact u32_ext7 (by rw [hgp_nv, hpout_nv, h.st_nv])
      st_vslot_sz := hls_eq.1.symm ▸ hgp_vsz
      st_rem_sz := by rw [hls_eq.1, hgp_rem]; exact h.st_rem_sz
      st_maxSl_le := hls_eq.1.symm ▸ hgp_pool.2.2.2.1
      st_rem_le := fun v hv => by rw [hls_eq.1, hgp_rem]; exact h.st_rem_le v hv
      st_rem_future := fun v h1 h2 => by
        rw [hls_eq.1, hgp_nv] at h1; rw [hls_eq.1, hgp_rem]
        exact h.st_rem_future v (Nat.le_trans (Nat.le_add_right _ _) h1) h2
      st_rem_active := fun v hv hesc hact => by
        rw [hls_eq.1] at hv ⊢; exact hst_rem_active' v hv hesc hact
      items_ok := fun i hi1 hi2 hi3 => by
        rw [list_getElem_eq_of_eq hout_work hi1 (hw_len ▸ hi1),
          list_getElem_eq_of_eq hls_eq.2.2 hi2 (hl_len ▸ hi2), hout_st, hls_eq.1, hls_eq.2.1]
        exact hitems_ok_all.2.2 i (hw_len ▸ hi1) (hl_len ▸ hi2) hi3
      later_live := fun i j hi1 hi2 hi3 hj1 hj2 hij w hw hlive_j => by
        rw [hls_eq.1] at hw
        rw [list_getElem_eq_of_eq hout_work hj1 (hw_len ▸ hj1),
          list_getElem_eq_of_eq hls_eq.2.2 hj2 (hl_len ▸ hj2), hout_st, hls_eq.1] at hlive_j
        rw [list_getElem_eq_of_eq hout_work hi1 (hw_len ▸ hi1),
          list_getElem_eq_of_eq hls_eq.2.2 hi2 (hl_len ▸ hi2), hout_st, hls_eq.1]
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
    exact ⟨seenJnz, [], regaStep0_term h (by rw [hnd]; rfl)⟩
  | jnz c t e =>
    let mB := TaskMeta0.mk mCur.vT mCur.lT mCur.gl none
    exact ⟨true, [mB, mB], regaStep0_jnz h hnd⟩
  | group bodies k =>
    obtain ⟨_, h', _⟩ := regaStep0_group h hnd
    exact ⟨seenJnz, _, h'⟩
  | let1 _ _ _ | let2Umulw64 _ _ _ | load _ _ _ | store _ _ _ _ | call _ _ _ _ _ =>
    let m0 := TaskMeta0.mk (legalNextVenv0 cur.node mCur.vT) mCur.lT mCur.gl none
    exact ⟨seenJnz, [m0], regaStep0_lin h (by rw [hnd]; rfl)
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
        by dsimp only; rw [List.length_nil, Nat.add_zero] at hnl; exact hnl.2.1⟩
    | cons cur rest =>
      cases preWork with
      | nil => exact absurd h.len_pw (Nat.noConfusion)
      | cons curPre restPre =>
        cases metas with
        | nil => exact absurd h.len_mw (Nat.noConfusion)
        | cons mCur restMeta =>
          have hpos : 0 < N := by
            rw [← hN, List.map_cons]; dsimp only [workNodeCount0]
            exact Nat.lt_of_lt_of_le (nodeCount0_pos cur.node) (Nat.le_add_right _ _)
          have hfpos : 0 < fuel.toNat := Nat.lt_of_lt_of_le hpos hle
          have hfne : fuel ≠ 0 := fun hz => Nat.ne_of_gt hfpos (hz ▸ rfl)
          have hsub : (fuel - 1).toNat = fuel.toNat - 1 := u32_sub1_toNat7 hfpos
          let st0 := regaPrependLbl0 cur st ctrl
          let ls := regaStep0 preRes.escaped cur st0 ctrl rest
          have hdef_eq : regaRunAux0 fuel preRes.escaped st ctrl (cur :: rest) =
              regaRunAux0 (fuel - 1) preRes.escaped ls.st ls.ctrl ls.work :=
            regaRunAux0_succ hfne preRes.escaped st ctrl cur rest
          have hcnt : workNodeCount0 (ls.work.map RegaTask0.node) + 1 = N := by
            rw [← hN]
            simpa only [ls, List.map_cons] using
              regaWorkNodeCount0_children preRes.escaped cur st0 ctrl rest
          have hlt_N : workNodeCount0 (ls.work.map RegaTask0.node) < N :=
            hcnt ▸ Nat.lt_succ_self _
          obtain ⟨seenJnz', metas', h'⟩ := regaStep0_lockstep h
          dsimp only
          rw [hdef_eq]
          exact ih (workNodeCount0 (ls.work.map RegaTask0.node)) hlt_N (fuel - 1) ctx fnIdx
            fnMaxJump preRes _ _ _ seenJnz' ls.st ls.ctrl ls.work metas' rfl
            (hsub.symm ▸ Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le hlt_N hle)) h'

private theorem compileFn0_bounds_le9 {a : Nat} (h : a < 2 ^ 30) : a ≤ 2147483647 := by omega

private theorem compileFn0_maxSlots_bd9 {ms a b c : Nat} (h1 : ms ≤ a + b + c)
    (h2 : a + b + c + 1 < 2 ^ 31) : ms + 1 < 2 ^ 31 := by omega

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
    (compileFn0_bounds_le9 hbd.1.2) hinv0
  dsimp only at hrun
  dsimp only [compileFn0, compileFnFinish0]
  rw [← regaRunAux0_fst_eq_regaWorkLoop0]
  have hms := hrun.2.2.1
  rw [hpre.2.1] at hms
  exact ⟨hms, compileFn0_maxSlots_bd9 hms hbd.1.1⟩

/-! ## 1. Pure Environment, Canonical 64-Bit Value, & ABI Register Equivalences -/

theorem u32_ofNat_toNat_lt9 {n : Nat} (h : n < 2 ^ 32) :
    (UInt32.ofNat n).toNat = n := by
  rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt h]

theorem u32_add_ofNat_succ9 (a : UInt32) (k : Nat) :
    a + UInt32.ofNat (k + 1) = (a + 1) + UInt32.ofNat k := by
  apply u32_ext7
  rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_one,
    u32_toNat_ofNat7, u32_toNat_ofNat7, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_mod_mod,
    Nat.add_assoc, Nat.add_comm k 1]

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

private theorem setWidth_64_roundtrip9 {w : Nat} (hw : w ≤ 64) (v : BitVec w) :
    ((v.setWidth 64).setWidth w).setWidth 64 = v.setWidth 64 := by
  have h64 : v.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hw)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt h64]

theorem canon64_setWidth_tyWidth0 (t : Ty0) (v : Val (ty0ToTy t)) :
    ((toCanon64 t v).setWidth (tyWidth0 t).bits).setWidth 64 = toCanon64 t v := by
  cases t with
  | bool => cases v <;> rfl
  | b8 => exact setWidth_64_roundtrip9 (by decide) v
  | b16 => exact setWidth_64_roundtrip9 (by decide) v
  | b32 => exact setWidth_64_roundtrip9 (by decide) v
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
      rwa [show i + (j + 1) = i + 1 + j by rw [Nat.add_assoc, Nat.add_comm 1 j]] at hj'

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
    rwa [show i + (j + 1) = i + 1 + j by rw [Nat.add_assoc, Nat.add_comm 1 j]]

private theorem abiRegAt0_false_drop_head : ∀ (k : Nat), k < 6 →
    ∃ gs', x64Frame.argRegs.drop k = abiRegAt0 false (UInt32.ofNat k) :: gs'
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => ⟨_, rfl⟩
  | n + 6, hk => absurd hk (Nat.not_lt.mpr (Nat.le_add_left 6 n))

private theorem abiRegAt0_true_drop_head : ∀ (k : Nat), k < 7 →
    ∃ gs', x64Frame.retRegs.drop k = abiRegAt0 true (UInt32.ofNat k) :: gs'
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => ⟨_, rfl⟩
  | n + 7, hk => absurd hk (Nat.not_lt.mpr (Nat.le_add_left 7 n))

private theorem abiRegAt0_drop_tail {α : Type} :
    ∀ (k : Nat) (xs : List α) {r : α} {rs : List α},
      xs.drop k = r :: rs → xs.drop (k + 1) = rs
  | 0, [], _, _, h => by cases h
  | 0, _ :: _, _, _, h => (List.cons.inj h).2
  | k + 1, [], _, _, h => by cases h
  | k + 1, _ :: xs, _, _, h => by
    simpa [List.drop_succ_cons] using
      abiRegAt0_drop_tail k xs (by simpa [List.drop_succ_cons] using h)

private theorem assignSig_ty0_cons9 (t : Ty0) (ts : List Ty0) (r : Reg64) (gs' : List Reg64) :
    x64ScalarIsa.assignSig (ty0ListToTy (t :: ts)) (r :: gs') [] =
      Option.map (AbiReg.gpr r, ·) (x64ScalarIsa.assignSig (ty0ListToTy ts) gs' []) := by
  cases t <;> rfl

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
    have hi : i < (if useRet then 7 else 6) :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.zero_lt_succ ts.length) i) hlen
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
      (by rw [Nat.add_assoc, Nat.add_comm 1 ts.length]; exact hlen)
    constructor
    · rintro ⟨locs, hlocs, hrel⟩
      rw [hgs, assignSig_ty0_cons9] at hlocs
      cases hts' : x64ScalarIsa.assignSig (ty0ListToTy ts) gs' [] with
      | none => rw [hts'] at hlocs; cases hlocs
      | some locs' =>
        rw [hts'] at hlocs
        injection hlocs with heq; subst heq
        cases hrel with
        | cons h1 h2 =>
          refine ⟨(abiGprHolds_ty0_iff _ t v).mp h1, ih.mp ⟨locs', hgs1 ▸ hts', h2⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨locs', hlocs', hrel'⟩ := ih.mpr h2
      rw [hgs1] at hlocs'
      refine ⟨(.gpr (abiRegAt0 useRet (UInt32.ofNat i)), locs'), ?_,
        .cons (abiGprHolds_of_canon64 h1) hrel'⟩
      rw [hgs, assignSig_ty0_cons9, hlocs']; rfl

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
    cases u with
    | neg =>
      cases t with
      | bool => cases hc
      | b8 | b16 | b32 | b64 =>
        rcases args with _ | ⟨a, _ | _⟩ <;> try cases hc
        dsimp only [op0ArgTys, checkArgs0]; dsimp only at hc; rw [hc]; rfl
    | copy | not =>
      rcases args with _ | ⟨a, _ | _⟩ <;> try cases hc
      dsimp only [op0ArgTys, checkArgs0]; dsimp only at hc; rw [hc]; rfl
  | bin b t =>
    dsimp only [checkOp0, checkOpArith0, checkBinOp0] at hc
    rcases args with _ | ⟨a, _ | ⟨bArg, _ | _⟩⟩ <;> try cases hc
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hc
    dsimp only [op0ArgTys, checkArgs0]; rw [((Bool.and_eq_true _ _).mp h1).2, h2]; rfl
  | select t =>
    dsimp only [checkOp0, checkOpArith0] at hc
    rcases args with _ | ⟨c, _ | ⟨a, _ | ⟨bArg, _ | _⟩⟩⟩ <;> try cases hc
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hc
    obtain ⟨h1a, h1b⟩ := (Bool.and_eq_true _ _).mp h1
    dsimp only [op0ArgTys, checkArgs0]; rw [h1a, h1b, h2]; rfl
  | cmp _ t =>
    dsimp only [checkOp0] at hc
    rcases args with _ | ⟨a, _ | ⟨bArg, _ | _⟩⟩ <;> try cases hc
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hc
    dsimp only [op0ArgTys, checkArgs0]; rw [((Bool.and_eq_true _ _).mp h1).2, h2]; rfl
  | conv c m n =>
    dsimp only [checkOp0, checkConv0] at hc
    rcases args with _ | ⟨a, _ | _⟩ <;> try cases hc
    have h2 := ((Bool.and_eq_true _ _).mp hc).2
    cases c <;> (dsimp only [op0ArgTys, checkArgs0]; rw [h2]; rfl)
  | div _ w =>
    dsimp only [checkOp0] at hc
    rcases args with _ | ⟨a, _ | ⟨bArg, _ | _⟩⟩ <;> try cases hc
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hc
    dsimp only [op0ArgTys, checkArgs0]; rw [h1, h2]; rfl
  | umulw64 => dsimp only [checkOp0] at hc; cases hc

theorem op0ArgTys_length_le (op : OpCode0) : (op0ArgTys op).length ≤ 3 := by
  cases op with
  | conv c _ _ => cases c <;> (dsimp only [op0ArgTys, List.length_cons, List.length_nil]; decide)
  | _ => dsimp only [op0ArgTys, List.length_cons, List.length_nil]; decide

theorem opArgsIn0_of_regs (op : OpCode0) (argv : Tup Val (ty0ListToTy (op0ArgTys op)))
    (s : MachineData)
    (h : ∀ (j : Nat) (hj : j < (op0ArgTys op).length),
      s.regs.get64 (abiRegAt0 false (UInt32.ofNat j)) =
        (tupToCanon64s (op0ArgTys op) argv)[j]'(by rw [tupToCanon64s_length]; exact hj)) :
    OpArgsIn0 s op argv := by
  cases op with
  | un _ t =>
    rcases argv with ⟨a, ⟨⟩⟩
    exact h 0 (Nat.zero_lt_succ _)
  | bin _ t | cmp _ t | div _ t | umulw64 =>
    rcases argv with ⟨a, b, ⟨⟩⟩
    exact ⟨h 0 (Nat.zero_lt_succ _), h 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩
  | select t =>
    rcases argv with ⟨c, a, b, ⟨⟩⟩
    exact ⟨h 0 (Nat.zero_lt_succ _), h 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)),
      h 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))⟩
  | conv c _ _ =>
    cases c <;> rcases argv with ⟨a, ⟨⟩⟩ <;> exact h 0 (Nat.zero_lt_succ _)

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
  | tailCall _ _ _ | jump _ _ | ret _ | exit _ _ _ | hlt => cases hlin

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
    have hidx_v : idx.toNat < t.venv.length :=
      (hv_len.trans (envTypesOk0_length henv).symm) ▸ hidx
    have hidx_vs : idx.toNat < vs.length := hv_len ▸ hidx_v
    have hty_vs := envTypesOk0_getElem henv hidx hidx_vs
    dsimp only [evalArg0Ty] at hev
    have hvs_eq := lookupV_ty0_some hidx_vs (hty_vs.trans (by rw [hvt_eq])) hev
    have hvid_eq : listGetU32 t.venv idx = t.venv[idx.toNat]'hidx_v := by
      rw [listGetU32_eq_listGetD, listGetD_eq_getElem7 t.venv 0 idx.toNat hidx_v]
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
      dsimp only [ty0ToTy, widthTy0, evalArg0Ty] at hev v
      injection hev with hv; subst hv
      dsimp only [ArgSlotVal64, toCanon64, widthTy0, Width.bits])
    all_goals first | rfl | exact (BitVec.setWidth_eq _).symm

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
