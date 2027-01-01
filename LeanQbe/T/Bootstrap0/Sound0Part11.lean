module

public import LeanQbe.T.Bootstrap0.Sound0Part11a
import LeanQbe.T.TargetLemmas

/-!
# Bootstrap Stage B (`Sound0Part11`): Structured Control-Flow Runners

Proves machine-level `x64ScalarMach.Run` preservation for structured control-flow
instructions in `Rega0` (`jnz_run_ok`, `group_run_ok`), building on `Sound0Part11a`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Bootstrap0

open LeanQbe.T
open LeanQbe.T.Amd64
open Kraken.X64
open Std Std.ExtHashMap

private theorem lt32_of_lt31_11 {n : Nat} (h : n < 2 ^ 31) : n < 2 ^ 32 :=
  Nat.lt_trans h (by decide)
private theorem lt32_of_one_add_comm11 {a b : Nat} (h : 1 + a + b < 2 ^ 31) : b + a < 2 ^ 32 :=
  lt32_of_lt31_11 (Nat.add_comm a b ▸ Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.le_add_left a 1) b) h)
private theorem lt_one_add_add11 {x b k : Nat} (h : x ≤ b) : x < 1 + b + k :=
  Nat.lt_of_le_of_lt h (Nat.lt_of_lt_of_le (Nat.add_comm 1 b ▸ Nat.lt_succ_self b)
    (Nat.le_add_right _ k))
private theorem add_lt_left11 {a b c : Nat} (h : a + b < c) : a < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_right a b) h
private theorem add_le_left11 {a b c : Nat} (h : a + b = c) : a ≤ c := h ▸ Nat.le_add_right a b
private theorem add_add_lt_left11 {a b c d : Nat} (h : a + (b + c) < d) : a + b < d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right b c) a) h
private theorem add_le_lt11 {a b c d : Nat} (h1 : b ≤ c) (h2 : a + c < d) : a + b < d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left h1 a) h2
private theorem add_succ_comm11 (a b : Nat) : a + (b + 1) = a + 1 + b := by
  rw [Nat.add_comm b 1, ← Nat.add_assoc]
private theorem list_split_take11 {α : Type} (x : α) (xs ys : List α) (i : Nat) :
    x :: (xs ++ ys) = (x :: xs.take i) ++ (xs.drop i ++ ys) := by
  rw [List.cons_append, ← List.append_assoc, List.take_append_drop]
private theorem sc_jnz_ub11 {s t e r len : Nat} (ht : 1 ≤ t) (he : 1 ≤ e) (hr : len ≤ r)
    (h : s + 2 * (1 + t + e + r) < 2 ^ 31 + 2 * (len + 1)) : s + 1 < 2 ^ 32 := by
  have hte : 1 + (len + 1) ≤ 1 + t + e + r := by
    have h0 : 1 + (len + 1) = 1 + 1 + len := by rw [Nat.add_comm len 1, ← Nat.add_assoc]
    have h1 := Nat.add_le_add (Nat.add_le_add ht he) hr
    have h2 : t + e + r ≤ 1 + t + e + r :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left t 1) e) r
    exact h0 ▸ Nat.le_trans h1 h2
  have h1 : s + 2 + 2 * (len + 1) ≤ s + 2 * (1 + t + e + r) := by
    have h2 := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hte) s
    rwa [Nat.mul_add, ← Nat.add_assoc] at h2
  exact lt32_of_lt31_11 (add_le_lt11 (by decide)
    (Nat.lt_of_add_lt_add_right (Nat.lt_of_le_of_lt h1 h)))
private theorem sc_grp_ub11 {s bl b k r len : Nat} (hb : bl ≤ b) (hk : 1 ≤ k) (hr : len ≤ r)
    (h : s + 2 * (1 + b + k + r) < 2 ^ 31 + 2 * (len + 1)) : s + bl < 2 ^ 32 := by
  have h1 : bl + (len + 1) ≤ 1 + b + k + r := by
    have h2 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hb 1) hk) hr
    have h3 : bl + (len + 1) ≤ 1 + bl + 1 + len := by
      rw [Nat.add_comm len 1, ← Nat.add_assoc bl 1 len]
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left bl 1) 1) len
    exact Nat.le_trans h3 h2
  have h2 : s + bl + 2 * (len + 1) ≤ s + 2 * (1 + b + k + r) := by
    have h4 : bl + 2 * (len + 1) ≤ 2 * (bl + (len + 1)) := by
      rw [Nat.mul_add 2 bl (len + 1)]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left bl (by decide : 0 < 2)) _
    have h5 := Nat.add_le_add_left (Nat.le_trans h4 (Nat.mul_le_mul_left 2 h1)) s
    rwa [← Nat.add_assoc] at h5
  exact lt32_of_lt31_11 (Nat.lt_of_add_lt_add_right (Nat.lt_of_le_of_lt h2 h))
private theorem regaPrependLbl0_fields11 (cur : RegaTask0) (st : RegaSt0) (ctrl : CtrlSt0) :
    (regaPrependLbl0 cur st ctrl).nextVid = st.nextVid ∧
    (regaPrependLbl0 cur st ctrl).maxSlots = st.maxSlots ∧
    (regaPrependLbl0 cur st ctrl).vslot = st.vslot ∧
    (regaPrependLbl0 cur st ctrl).remUses = st.remUses := by
  dsimp only [regaPrependLbl0]
  by_cases h0 : cur.lblId = 0 <;> simp only [h0, ↓reduceIte] <;>
    exact ⟨trivial, trivial, trivial, trivial⟩
private theorem preStepPush0_jnz_eq11 {curPre : PreItem0} {c : Arg0} {t e : TFlat0}
    (hpn : curPre.node = .jnz c t e) (st1 : PreSt0) (nextSc : UInt32) (pw : List PreItem0) :
    preStepPush0 curPre st1 nextSc pw = PreOut0.mk st1 (nextSc + 2)
      (PreItem0.mk e curPre.venv (nextSc + 1) :: PreItem0.mk t curPre.venv nextSc :: pw) := by
  rcases curPre with ⟨nd, venv, sc⟩; dsimp only at hpn; subst hpn; rfl
private theorem preStepPush0_group_eq11 {curPre : PreItem0} {bodies : List (List Ty0 × TFlat0)}
    {cont : TFlat0} (hpn : curPre.node = .group bodies cont) (preSt : PreSt0) (nextSc : UInt32)
    (pw : List PreItem0) :
    let pOut := prePushGroup0 bodies curPre.venv (PreOut0.mk preSt nextSc [])
    preStepPush0 curPre (preNoteNode0 curPre.scope curPre.venv curPre.node preSt) nextSc pw =
      PreOut0.mk pOut.st (pOut.nextScope + 1)
        (PreItem0.mk cont curPre.venv pOut.nextScope :: (pOut.work.reverse ++ pw)) := by
  rcases curPre with ⟨nd, venv, sc⟩; dsimp only at hpn; subst hpn
  change preStepGroup0 bodies cont ⟨.group bodies cont, venv, sc⟩ ⟨preSt, nextSc, []⟩ pw = _
  dsimp only [preStepGroup0]; rw [preEnqueueGroup0_eq]

private theorem regaRunAux0_split2_revDirs (esc : Array Nat) (st : RegaSt0) (ctrl : CtrlSt0)
    (w1 w2 : List RegaTask0) (N1 N2 Nall : Nat)
    (h1 : workNodeCount0 (w1.map RegaTask0.node) = N1)
    (_h2 : workNodeCount0 (w2.map RegaTask0.node) = N2)
    (hall : N1 + N2 = Nall) (hlt : Nall < 2 ^ 32) :
    let r1 := regaRunAux0 (UInt32.ofNat N1) esc { st with revDirs := [] } ctrl w1
    let r2 := regaRunAux0 (UInt32.ofNat N2) esc { r1.1 with revDirs := [] } r1.2 w2
    (regaRunAux0 (UInt32.ofNat Nall) esc st ctrl (w1 ++ w2)).1.revDirs =
      r2.1.revDirs ++ (r1.1.revDirs ++ st.revDirs) := by
  intro r1 r2
  have hn1_le : N1 ≤ Nall := add_le_left11 hall
  have hs := regaRunAux0_split_and_fuel N1 (UInt32.ofNat Nall) (UInt32.ofNat N1)
    esc st ctrl w1 w2 h1 (by rw [u32_ofNat_toNat_lt10 hlt]; exact hn1_le)
    (by rw [u32_ofNat_toNat_lt10 (Nat.lt_of_le_of_lt hn1_le hlt)]; exact Nat.le_refl _)
  dsimp only at hs
  have hrev1 := regaRunAux0_revDirs_append (UInt32.ofNat N1) esc st ctrl w1
  rw [hrev1] at hs
  have hsub : UInt32.ofNat ((UInt32.ofNat Nall).toNat - N1) = UInt32.ofNat N2 := by
    rw [u32_ofNat_toNat_lt10 hlt, ← hall, Nat.add_sub_cancel_left]
  rw [hsub] at hs
  rw [hs]
  have hrev2 := regaRunAux0_revDirs_append (UInt32.ofNat N2) esc
    { r1.1 with revDirs := r1.1.revDirs ++ st.revDirs } r1.2 w2
  dsimp only at hrev2
  rw [hrev2]

/-! ## 3. Structured Control-Flow Runners (`jnz_run_ok`, `group_run_ok`) -/

theorem jnz_run_ok {h : Host} {symName : Sym0 → Sym} {Γ : Env} {ctx : LegalCtx0}
    {fnIdx : UInt32} {fnMaxJump : Nat} {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0}
    {curPre : PreItem0} {pw₂ : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {w₂ : List RegaTask0} {mCur : TaskMeta0} {m₂ : List TaskMeta0}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {rs : List Ty0} {Q : Post (ty0ListToTy rs)} {X : XPost}
    {s0 : MachineData} {ra0 : Int64} {n nX : Nat} {Rf : Mem 64 → Prop} {ns : UInt32}
    {c : Arg0} {t e : TFlat0} {k : Nat} {fuel : UInt32}
    {mCurMem : Mem 64} {s : MachineData} {σ : List (BitVec 64)}
    (hnd : cur.node = .jnz c t e)
    (hfuel : workNodeCount0 ((cur :: w₂).map RegaTask0.node) ≤ fuel.toNat)
    (hns_eq : (regaRunAux0 fuel preRes.escaped st ctrl (cur :: w₂)).1.maxSlots = ns)
    (hinv : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: pw₂) seenJnz st ctrl
      (cur :: w₂) (mCur :: m₂))
    (hlen_pw : pw₂.length = w₂.length) (hlen_mw : m₂.length = w₂.length)
    (hcode : (toAmd64Program symName (patchEpilogues0 (x64FrameSizeU0 ns)
      (emitFwd0 (regaRunAux0 (UInt32.ofNat (nodeCount0 cur.node)) preRes.escaped
        { st with revDirs := [] } ctrl [cur]).1.revDirs) [])).IsInfixAt
      (x64ScalarMach.prog h) k)
    (hu : x64ScalarTarget.LabelsUnique h)
    (hwp : wp0 Γ symName rs vs ls Q X cur.node mCurMem)
    (hfr : FnFrameInv0 ns s0 ra0 n Rf mCurMem s σ)
    (hag : SlotsAgree0 preRes.escaped preSt st curPre cur mCur.vT vs σ)
    (hgl : GlEntriesSem0 h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
      preRes.escaped st cur mCur vs fnIdx mCur.gl ls)
    (hc_node : NodeContracts0 h symName Γ ctx ns n nX cur.node)
    (hih : ∀ k_nxt nextSc' preSt' curPre' pw' seenJnz' st' ctrl' cur' w' mCur' m' fuel' s' σ'
        vs' ls' mMem',
      RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc' preSt' (curPre' :: pw') seenJnz' st' ctrl'
        (cur' :: w') (mCur' :: m') →
      pw'.length = w'.length → m'.length = w'.length →
      nodeCount0 cur'.node < nodeCount0 cur.node →
      workNodeCount0 ((cur' :: w').map RegaTask0.node) ≤ fuel'.toNat →
      (regaRunAux0 fuel' preRes.escaped st' ctrl' (cur' :: w')).1.maxSlots = ns →
      (toAmd64Program symName (patchEpilogues0 (x64FrameSizeU0 ns)
        (emitFwd0 (regaRunAux0 (UInt32.ofNat (nodeCount0 cur'.node)) preRes.escaped
          { st' with revDirs := [] } ctrl' [cur']).1.revDirs) [])).IsInfixAt
        (x64ScalarMach.prog h) k_nxt →
      wp0 Γ symName rs vs' ls' Q X cur'.node mMem' →
      FnFrameInv0 ns s0 ra0 n Rf mMem' s' σ' →
      SlotsAgree0 preRes.escaped preSt' st' curPre' cur' mCur'.vT vs' σ' →
      GlEntriesSem0 h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
        preRes.escaped st' cur' mCur' vs' fnIdx mCur'.gl ls' →
      NodeContracts0 h symName Γ ctx ns n nX cur'.node →
      x64ScalarMach.Run h k_nxt s' (fnPost0 h rs Q X s0 ra0 n nX Rf)) :
    x64ScalarMach.Run h k s (fnPost0 h rs Q X s0 ra0 n nX Rf) := by
  have hcur_ok := hinv.items_ok 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  dsimp only [List.getElem_cons_zero] at hcur_ok
  obtain ⟨hpn, hpv, hvlen, hvlt, _, _, _, hwf, _, _, _, _, hinfo_ok, _, _, _⟩ := hcur_ok
  have hcb : checkArg0 mCur.vT .bool c = true := by rw [hnd] at hwf; cases hwf; assumption
  have hc_ok : ∀ idx, c = .var idx → idx.toNat < cur.venv.length := fun idx he => by
    have hva := wfNode0_nodeArgsInVenv0 hwf; rw [← hvlen, hnd] at hva; exact hva idx he
  have hlive_c : ∀ idx, c = .var idx →
      LiveInTask0 preRes.escaped preSt st curPre cur (listGetU32 cur.venv idx).toNat :=
    fun idx he => taskMetaOk0_args_live hinv (args := [c])
      (fun x hx idx' heq => by
        rw [List.mem_singleton.mp hx] at heq; rw [hnd]; exact nodeArgsUses0_pos_lin_term heq)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hc_ok) c List.mem_cons_self idx he
  rw [hnd, wp0_jnz] at hwp
  cases hev : evalArg0Ty vs .bool c with
  | none => rw [hev] at hwp; exact False.elim hwp
  | some cv =>
    rw [hev] at hwp
    have hc_val := argSlotVal64_of_evalArg0Ty hcb hag hev hlive_c
    have hinv1 := regaStep0_jnz hinv hnd
    dsimp only at hinv1
    have hnc_bd := nodeCount0_head_lt_2p31 hinv
    have hnc_bd32 : nodeCount0 cur.node < 2 ^ 32 := lt32_of_lt31_11 hnc_bd
    have hnc_eq : nodeCount0 cur.node = 1 + nodeCount0 t + nodeCount0 e := by
      rw [hnd]; dsimp only [nodeCount0]
    have hte_eq : 1 + (nodeCount0 t + nodeCount0 e) = nodeCount0 cur.node := by
      rw [hnc_eq, Nat.add_assoc]
    have hte_lt32 : nodeCount0 t + nodeCount0 e < 2 ^ 32 :=
      Nat.lt_trans (hte_eq ▸ Nat.lt_add_of_pos_left Nat.zero_lt_one) hnc_bd32
    have hfuel_pos : 0 < fuel.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_pos_left (nodeCount0_pos cur.node) _) hfuel
    have hfuel_sub : (fuel - 1).toNat = fuel.toNat - 1 := u32_sub1_toNat7 hfuel_pos
    have hcnt_ch := regaWorkNodeCount0_children preRes.escaped cur
      (regaPrependLbl0 cur st ctrl) ctrl w₂
    let st0 := regaPrependLbl0 cur st ctrl
    let lsS := regaStep0 preRes.escaped cur st0 ctrl w₂
    let st0Clean := regaPrependLbl0 cur { st with revDirs := [] } ctrl
    let lsC := regaStep0 preRes.escaped cur st0Clean ctrl []
    have hns_next : (regaRunAux0 (fuel - 1) preRes.escaped lsS.st lsS.ctrl lsS.work).1.maxSlots =
        ns := by
      have hd := regaRunAux0_step_once (fuel := fuel) (esc := preRes.escaped) (st := st)
        (ctrl := ctrl) (cur := cur) (rest := w₂) hfuel_pos
      dsimp only at hd; rwa [← hd]
    have hfuel1 : workNodeCount0 (lsS.work.map RegaTask0.node) ≤ (fuel - 1).toNat :=
      hfuel_sub.symm ▸ Nat.le_sub_of_add_le (hcnt_ch.symm ▸ hfuel)
    let rd := jnzPrep0 preRes.escaped c cur st0 ctrl
    let rdC := jnzPrep0 preRes.escaped c cur st0Clean ctrl
    let rdZ := jnzPrep0 preRes.escaped c cur { st0Clean with revDirs := [] } ctrl
    let st2 : RegaSt0 := { st0 with remUses := rd.1.remUses, revDirs := rd.2 }
    let ctrl2 : CtrlSt0 :=
      { ctrl with nextLbl := ctrl.nextLbl + 1, lblSlots := ctrl.lblSlots.push [] }
    let tTask := RegaTask0.mk ctrl.nextLbl t cur.venv cur.lenv rd.1.free cur.nextSlot
    let eTask := RegaTask0.mk 0 e cur.venv cur.lenv rd.1.free cur.nextSlot
    let st2C : RegaSt0 := { st0Clean with remUses := rdC.1.remUses, revDirs := rdC.2 }
    let tTaskC := RegaTask0.mk ctrl.nextLbl t cur.venv cur.lenv rdC.1.free cur.nextSlot
    let eTaskC := RegaTask0.mk 0 e cur.venv cur.lenv rdC.1.free cur.nextSlot
    have hlsS_eq : lsS.st = st2 ∧ lsS.ctrl = ctrl2 ∧ lsS.work = eTask :: tTask :: w₂ := by
      dsimp only [lsS, regaStep0]; rw [hnd]; exact ⟨rfl, rfl, rfl⟩
    have hlsC_eq : lsC.st = st2C ∧ lsC.ctrl = ctrl2 ∧ lsC.work = [eTaskC, tTaskC] := by
      dsimp only [lsC, regaStep0]; rw [hnd]; exact ⟨rfl, rfl, rfl⟩
    have hst0_eqs := regaPrependLbl0_fields11 cur st ctrl
    have hst0C_eqs := regaPrependLbl0_fields11 cur { st with revDirs := [] } ctrl
    have hrd_eq : rd.1 = rdC.1 := by
      dsimp only [rd, rdC, jnzPrep0]
      rw [hst0_eqs.2.2.1, hst0_eqs.2.2.2, hst0C_eqs.2.2.1, hst0C_eqs.2.2.2]
    have htask_eq : eTask = eTaskC ∧ tTask = tTaskC := by
      dsimp only [eTask, eTaskC, tTask, tTaskC]; rw [hrd_eq]; exact ⟨rfl, rfl⟩
    have hst2C_clean : { st2C with revDirs := [] } = { st2 with revDirs := [] } := by
      dsimp only [st2C, st2]; rw [hrd_eq, hst0C_eqs.1, hst0C_eqs.2.1, hst0C_eqs.2.2.1,
        hst0_eqs.1, hst0_eqs.2.1, hst0_eqs.2.2.1]
    have hjnz_acc := jnzPrep0_revDirs preRes.escaped c cur st0Clean ctrl
    have hst2C_rev : st2C.revDirs = rdZ.2 ++ st0Clean.revDirs := by
      dsimp only [st2C]; rw [hjnz_acc.1]
    have hpat_jnz : patchEpilogues0 (x64FrameSizeU0 ns) (emitFwd0 rdZ.2) [] = emitFwd0 rdZ.2 :=
      patchEpilogues0_of_listNoSpZero0 _ (listNoSpZero0_emitFwd0 hjnz_acc.2)
    have hr_pos_f : 0 < (UInt32.ofNat (nodeCount0 cur.node)).toNat := by
      rw [u32_ofNat_toNat_lt10 hnc_bd32]; exact nodeCount0_pos cur.node
    have hr_sub : UInt32.ofNat (nodeCount0 cur.node) - 1 =
        UInt32.ofNat (nodeCount0 t + nodeCount0 e) := by
      apply u32_ext7
      rw [u32_sub1_toNat7 hr_pos_f, u32_ofNat_toNat_lt10 hnc_bd32, u32_ofNat_toNat_lt10 hte_lt32,
        ← hte_eq, Nat.add_comm 1, Nat.add_sub_cancel]
    have hstep1 := regaRunAux0_step_once (fuel := UInt32.ofNat (nodeCount0 cur.node))
      (esc := preRes.escaped) (st := { st with revDirs := [] }) (ctrl := ctrl)
      (cur := cur) (rest := []) hr_pos_f
    dsimp only at hstep1
    rw [hlsC_eq.1, hlsC_eq.2.1, hlsC_eq.2.2, hr_sub] at hstep1
    let rE := regaRunAux0 (UInt32.ofNat (nodeCount0 e)) preRes.escaped
      { st2C with revDirs := [] } ctrl2 [eTaskC]
    let rT := regaRunAux0 (UInt32.ofNat (nodeCount0 t)) preRes.escaped
      { rE.1 with revDirs := [] } rE.2 [tTaskC]
    have hsplit_et := regaRunAux0_split2_revDirs preRes.escaped st2C ctrl2 [eTaskC] [tTaskC]
      (nodeCount0 e) (nodeCount0 t) (nodeCount0 t + nodeCount0 e)
      (by rw [List.map_singleton]; dsimp only [eTaskC, workNodeCount0]; exact Nat.add_zero _)
      (by rw [List.map_singleton]; dsimp only [tTaskC, workNodeCount0]; exact Nat.add_zero _)
      (Nat.add_comm _ _) hte_lt32
    dsimp only [List.cons_append, List.nil_append] at hsplit_et
    have hfull_rev :
        (regaRunAux0 (UInt32.ofNat (nodeCount0 cur.node)) preRes.escaped
          { st with revDirs := [] } ctrl [cur]).1.revDirs =
        rT.1.revDirs ++ (rE.1.revDirs ++ (rdZ.2 ++ st0Clean.revDirs)) := by
      rw [hstep1, hsplit_et, hst2C_rev]
    rw [hfull_rev, emitFwd0_append, emitFwd0_append, emitFwd0_append,
      patchEpilogues0_append, patchEpilogues0_append, patchEpilogues0_append,
      hpat_jnz, toAmd64Program_append, toAmd64Program_append, toAmd64Program_append] at hcode
    simp only [List.append_assoc] at hcode
    refine regaPrependLbl0_run cur st ctrl (x64FrameSizeU0 ns) _ s
      (fnPost0 h rs Q X s0 ra0 n nX Rf) hu hcode fun _ hprog => ?_
    let k1 := k + (if cur.lblId = 0 then 0 else 1)
    let pJ := toAmd64Program symName (emitFwd0 rdZ.2)
    let pE := toAmd64Program symName
      (patchEpilogues0 (x64FrameSizeU0 ns) (emitFwd0 rE.1.revDirs) [])
    let pT := toAmd64Program symName
      (patchEpilogues0 (x64FrameSizeU0 ns) (emitFwd0 rT.1.revDirs) [])
    have hpJ_inf : pJ.IsInfixAt (x64ScalarMach.prog h) k1 := hprog.append.1
    have hpE_inf : pE.IsInfixAt (x64ScalarMach.prog h) (k1 + pJ.length) :=
      hprog.append.2.append.1
    have hpT_inf : pT.IsInfixAt (x64ScalarMach.prog h) (k1 + pJ.length + pE.length) := by
      dsimp only [k1]; simpa only [Nat.add_assoc] using hprog.append.2.append.2
    have hvsl_t0 : ({ st0Clean with revDirs := [] } : RegaSt0).vslot = st.vslot :=
      hst0C_eqs.2.2.1
    have hpJ_eq : pJ = toAmd64Program symName
        (emitFwd0 (jnzPrep0 preRes.escaped c cur { st with revDirs := [] } ctrl).2) := by
      dsimp only [pJ, rdZ, jnzPrep0]; rw [hvsl_t0]
    rw [hpJ_eq] at hpJ_inf
    have hnl_ne : ctrl.nextLbl ≠ 0 := fun hz =>
      Nat.not_le_of_gt Nat.zero_lt_one (by have h1 := hinv.ctrl_nl.1; rw [hz] at h1; exact h1)
    have ht_pos : 0 < (UInt32.ofNat (nodeCount0 t)).toNat := by
      rw [u32_ofNat_toNat_lt10 (add_lt_left11 hte_lt32)]; exact nodeCount0_pos t
    have hlead_T := regaRunAux0_leading_label (symName := symName) (x64FrameSizeU0 ns)
      preRes.escaped rE.1 rE.2 tTaskC [] (UInt32.ofNat (nodeCount0 t)) ht_pos hnl_ne
    have hinv_e : RegaStepInv0 ctx fnIdx fnMaxJump preRes (nextSc + 2)
        (preNoteNode0 curPre.scope curPre.venv curPre.node preSt)
        (PreItem0.mk e curPre.venv (nextSc + 1) :: PreItem0.mk t curPre.venv nextSc :: pw₂)
        true st2 ctrl2 (eTask :: tTask :: w₂)
        (TaskMeta0.mk mCur.vT mCur.lT mCur.gl none ::
          TaskMeta0.mk mCur.vT mCur.lT mCur.gl none :: m₂) := by
      rw [hlsS_eq.1, hlsS_eq.2.1, hlsS_eq.2.2,
        preStepPush0_jnz_eq11 (hpn.trans hnd)] at hinv1
      exact hinv1
    have hfuel_e : workNodeCount0 ((eTask :: tTask :: w₂).map RegaTask0.node) ≤
        (fuel - 1).toNat := hlsS_eq.2.2 ▸ hfuel1
    have hne_le_f1 : nodeCount0 e ≤ (fuel - 1).toNat :=
      Nat.le_trans (Nat.le_add_right _ _) hfuel_e
    have hp_e_pre := regaRunAux0_step_prefix_ds (N := nodeCount0 e) (fuel := fuel - 1)
      (ctx := ctx) (fnIdx := fnIdx) (fnMaxJump := fnMaxJump) (preRes := preRes)
      (nextSc := nextSc + 2) (preSt := preNoteNode0 curPre.scope curPre.venv curPre.node preSt)
      (pw₁ := [PreItem0.mk e curPre.venv (nextSc + 1)])
      (pw₂ := PreItem0.mk t curPre.venv nextSc :: pw₂)
      (seenJnz := true) (st := st2) (ctrl := ctrl2) (w₁ := [eTask]) (w₂ := tTask :: w₂)
      (m₁ := [TaskMeta0.mk mCur.vT mCur.lT mCur.gl none])
      (m₂ := TaskMeta0.mk mCur.vT mCur.lT mCur.gl none :: m₂)
      (by rw [List.map_singleton]; dsimp only [eTask, workNodeCount0]; exact Nat.add_zero _)
      hne_le_f1 rfl rfl hinv_e
    dsimp only at hp_e_pre
    obtain ⟨rE_eq, _, hrE_ms, _, hrE_vsl, seenJnz'', nextSc'', preSt'', hinv_t, _, hds_t_e⟩ :=
      hp_e_pre
    have hrE_st_eq : (regaRunAux0 (UInt32.ofNat (nodeCount0 e)) preRes.escaped
        { st2 with revDirs := [] } ctrl2 [eTask]) = rE := by
      dsimp only [rE]; rw [hst2C_clean, htask_eq.1]
    have hrE_fn : rE.2.fnIdx = ctrl.fnIdx := by
      rw [← hrE_st_eq]; exact hinv_t.ctrl_fn.trans hinv.ctrl_fn.symm
    rw [hrE_fn] at hlead_T
    have hlbl_adr := infix_labelAddr_eq hu hpT_inf hlead_T
    refine jnzPrep0_spec (symName := symName) (h := h) (k := k1)
      (j := k1 + pJ.length + pE.length) (post := fnPost0 h rs Q X s0 ra0 n nX Rf)
      preRes.escaped c cur st ctrl hc_val (fnFrameInv0_mem_slots hfr) hlbl_adr hpJ_inf
      fun s' hfr' hm' => ?_
    have hfr_s' : FnFrameInv0 ns s0 ra0 n Rf mCurMem s' σ :=
      fnFrameInv0_weaken_scratchAndAbi hfr hfr' hm'
    have hlen_j_eq : k1 + (toAmd64Program symName (emitFwd0
        (jnzPrep0 preRes.escaped c cur { st with revDirs := [] } ctrl).2)).length =
        k1 + pJ.length := by rw [← hpJ_eq]
    have hst2_eq_nv : st2.nextVid = st.nextVid := hst0_eqs.1
    have hst2_eq_vsl : st2.vslot = st.vslot := hst0_eqs.2.2.1
    have hpres_t : preSt.nextVid =
        (preNoteNode0 curPre.scope curPre.venv curPre.node preSt).nextVid :=
      (preNoteNode0_defScope ..).2.symm
    have hds_t : preSt.defScope =
        (preNoteNode0 curPre.scope curPre.venv curPre.node preSt).defScope :=
      (preNoteNode0_defScope ..).1.symm
    have hsc1 : (nextSc + 1).toNat = nextSc.toNat + 1 := by
      have hsc_b := hinv.pre_inv.nextSc_bound.1
      rw [List.length_cons, List.map_cons, hpn, hnd] at hsc_b
      dsimp only [workNodeCount0, nodeCount0] at hsc_b
      exact u32_add1_toNat7 (sc_jnz_ub11 (nodeCount0_pos t) (nodeCount0_pos e)
        (workPreNodeCount0_ge_len pw₂) hsc_b)
    refine ⟨fun ht => ?_, fun hf => ?_⟩
    · let st_t := { rE.1 with revDirs := rE.1.revDirs ++ st2.revDirs }
      have hinv_t' : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc'' preSt''
          (PreItem0.mk t curPre.venv nextSc :: pw₂) seenJnz'' st_t rE.2 (tTask :: w₂)
          (TaskMeta0.mk mCur.vT mCur.lT mCur.gl none :: m₂) := by
        simpa only [hrE_st_eq] using hinv_t
      have hns_t :
          (regaRunAux0 (UInt32.ofNat ((fuel - 1).toNat - nodeCount0 e)) preRes.escaped
            st_t rE.2 (tTask :: w₂)).1.maxSlots = ns := by
        have hm := congrArg (fun p => p.1.maxSlots) rE_eq
        rw [hrE_st_eq] at hm; rw [← hm]
        dsimp only [List.cons_append, List.nil_append]
        rw [← hlsS_eq.1, ← hlsS_eq.2.1, ← hlsS_eq.2.2]; exact hns_next
      have hfuel_t : workNodeCount0 ((tTask :: w₂).map RegaTask0.node) ≤
          (UInt32.ofNat ((fuel - 1).toNat - nodeCount0 e)).toNat := by
        rw [u32_ofNat_toNat_lt10 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (UInt32.toNat_lt _))]
        exact Nat.le_sub_of_add_le' hfuel_e
      have hinf_t' : (toAmd64Program symName (patchEpilogues0 (x64FrameSizeU0 ns)
          (emitFwd0 (regaRunAux0 (UInt32.ofNat (nodeCount0 tTask.node)) preRes.escaped
            { st_t with revDirs := [] } rE.2 [tTask]).1.revDirs) [])).IsInfixAt
          (x64ScalarMach.prog h) (k1 + pJ.length + pE.length) := by
        dsimp only [pT, rT] at hpT_inf; rw [← htask_eq.2] at hpT_inf; exact hpT_inf
      have hag_t : SlotsAgree0 preRes.escaped preSt'' st_t ⟨t, curPre.venv, nextSc⟩ tTask
          mCur.vT vs σ := by
        refine ⟨hpv ▸ hag.1, hag.2.1, fun idx hi hlv => ?_⟩
        have hvid_lt : (tTask.venv[idx]'hi).toNat < st.nextVid.toNat :=
          hvlt _ (List.getElem_mem hi)
        have hlv_old : LiveInTask0 preRes.escaped preSt st curPre cur
            (tTask.venv[idx]'hi).toNat := by
          rcases hlv with ⟨hes, hm⟩ | ⟨_, hsc, _⟩
          · exact Or.inl ⟨hes, hm⟩
          · exfalso
            have hdl := hinv.pre_inv.defScope_lt (tTask.venv[idx]'hi).toNat (hinv.st_nv ▸ hvid_lt)
            have hds_pre : preSt''.defScope.getD (tTask.venv[idx]'hi).toNat 0 =
                preSt.defScope.getD (tTask.venv[idx]'hi).toNat 0 := by
              rw [hds_t_e _ (hpres_t.symm ▸ hinv.st_nv ▸ hvid_lt), ← hds_t]
            rw [hds_pre] at hsc; exact Nat.ne_of_gt hdl hsc
        have hvsl_t : arrGetU0 st_t.vslot (tTask.venv[idx]'hi) =
            arrGetU0 st.vslot (cur.venv[idx]'hi) := by
          have h1 := hrE_vsl (cur.venv[idx]'hi).toNat (hst2_eq_nv ▸ hvid_lt)
          rw [hrE_st_eq, UInt32.ofNat_toNat] at h1
          exact h1.trans (congrArg (fun a => arrGetU0 a _) hst2_eq_vsl)
        obtain ⟨hsl, hvs, ht', hc⟩ := hag.2.2 idx hi hlv_old
        rw [hvsl_t]; exact ⟨hsl, hvs, ht', hc⟩
      have hgl_t : GlEntriesSem0 h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
          preRes.escaped st_t tTask (TaskMeta0.mk mCur.vT mCur.lT mCur.gl none) vs fnIdx
          mCur.gl ls := by
        refine glEntrySem0_eq_vslot_nextSlot hgl (Nat.le_refl _) rfl rfl fun info hi => ?_
        obtain ⟨_, _, _, _, _, hnv_o, _, _, _, _, hov_lt, _⟩ := hinfo_ok info hi
        refine ⟨st.nextVid.toNat, fun w hw => Nat.lt_of_lt_of_le (hov_lt w hw)
          (Nat.le_trans (Nat.le_add_right _ _) hnv_o), fun v hv => ?_⟩
        have h1 := hrE_vsl v (hst2_eq_nv ▸ hv)
        rw [hrE_st_eq] at h1
        exact h1.trans (congrArg (fun a => arrGetU0 a (UInt32.ofNat v)) hst2_eq_vsl)
      exact hih (k1 + pJ.length + pE.length) nextSc'' preSt'' ⟨t, curPre.venv, nextSc⟩ pw₂
        seenJnz'' st_t rE.2 tTask w₂
        (TaskMeta0.mk mCur.vT mCur.lT mCur.gl none) m₂
        (UInt32.ofNat ((fuel - 1).toNat - nodeCount0 e)) s' σ vs ls mCurMem
        hinv_t' hlen_pw hlen_mw
        (by dsimp only [tTask]; rw [hnc_eq]
            exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left Nat.zero_lt_one)
              (Nat.le_add_right _ _))
        hfuel_t hns_t hinf_t' (hwp.1 ht) hfr_s' hag_t hgl_t
        (by rw [hnd] at hc_node; exact hc_node.1)
    · rw [hlen_j_eq]
      have hns_e : (regaRunAux0 (fuel - 1) preRes.escaped st2 ctrl2
          (eTask :: tTask :: w₂)).1.maxSlots = ns := by
        rw [← hlsS_eq.1, ← hlsS_eq.2.1, ← hlsS_eq.2.2]; exact hns_next
      have hinf_e' : (toAmd64Program symName (patchEpilogues0 (x64FrameSizeU0 ns)
          (emitFwd0 (regaRunAux0 (UInt32.ofNat (nodeCount0 eTask.node)) preRes.escaped
            { st2 with revDirs := [] } ctrl2 [eTask]).1.revDirs) [])).IsInfixAt
          (x64ScalarMach.prog h) (k1 + pJ.length) := by
        dsimp only [pE, rE] at hpE_inf; rw [hst2C_clean, ← htask_eq.1] at hpE_inf; exact hpE_inf
      have hag_e : SlotsAgree0 preRes.escaped
          (preNoteNode0 curPre.scope curPre.venv curPre.node preSt) st2
          ⟨e, curPre.venv, nextSc + 1⟩ eTask mCur.vT vs σ := by
        refine ⟨hpv ▸ hag.1, hag.2.1, fun idx hi hlv => ?_⟩
        have hvid_lt : (eTask.venv[idx]'hi).toNat < st.nextVid.toNat :=
          hvlt _ (List.getElem_mem hi)
        have hlv_old : LiveInTask0 preRes.escaped preSt st curPre cur
            (eTask.venv[idx]'hi).toNat := by
          rcases hlv with ⟨hes, hm⟩ | ⟨_, hsc, _⟩
          · exact Or.inl ⟨hes, hm⟩
          · exfalso
            have hdl := hinv.pre_inv.defScope_lt (eTask.venv[idx]'hi).toNat (hinv.st_nv ▸ hvid_lt)
            rw [← hds_t] at hsc; dsimp only at hsc; rw [hsc1] at hsc
            exact Nat.ne_of_gt (Nat.lt_succ_of_lt hdl) hsc
        obtain ⟨hsl, hvs, ht', hc⟩ := hag.2.2 idx hi hlv_old
        rw [hst2_eq_vsl]; exact ⟨hsl, hvs, ht', hc⟩
      have hgl_e : GlEntriesSem0 h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
          preRes.escaped st2 eTask (TaskMeta0.mk mCur.vT mCur.lT mCur.gl none) vs fnIdx
          mCur.gl ls :=
        glEntrySem0_eq_vslot_nextSlot hgl (Nat.le_refl _) rfl rfl fun info hi =>
          ⟨st.nextVid.toNat, fun w hw => by
            obtain ⟨_, _, _, _, _, hnv_o, _, _, _, _, hov_lt, _⟩ := hinfo_ok info hi
            exact Nat.lt_of_lt_of_le (hov_lt w hw) (Nat.le_trans (Nat.le_add_right _ _) hnv_o),
            fun v _ => by rw [hst2_eq_vsl]⟩
      exact hih (k1 + pJ.length) (nextSc + 2)
        (preNoteNode0 curPre.scope curPre.venv curPre.node preSt)
        ⟨e, curPre.venv, nextSc + 1⟩ (PreItem0.mk t curPre.venv nextSc :: pw₂)
        true st2 ctrl2 eTask (tTask :: w₂)
        (TaskMeta0.mk mCur.vT mCur.lT mCur.gl none)
        (TaskMeta0.mk mCur.vT mCur.lT mCur.gl none :: m₂) (fuel - 1) s' σ vs ls mCurMem
        hinv_e (congrArg Nat.succ hlen_pw) (congrArg Nat.succ hlen_mw)
        (by dsimp only [eTask]; rw [hnc_eq]
            exact Nat.lt_add_of_pos_left (Nat.add_pos_left Nat.zero_lt_one _))
        hfuel_e hns_e hinf_e' (hwp.2 hf) hfr_s' hag_e hgl_e
        (by rw [hnd] at hc_node; exact hc_node.2)

private theorem bindBlockParams0_clean_eq :
    ∀ (pts : List Ty0) (venv : List UInt32) (stA stB : RegaSt0) (free : List UInt32)
      (nxt : UInt32),
      stA.nextVid = stB.nextVid → stA.maxSlots = stB.maxSlots →
      stA.vslot = stB.vslot → stA.remUses = stB.remUses →
      let bbA := bindBlockParams0 pts venv stA free nxt
      let bbB := bindBlockParams0 pts venv stB free nxt
      bbA.venv = bbB.venv ∧ bbA.free = bbB.free ∧ bbA.nxt = bbB.nxt ∧
      bbA.st.nextVid = bbB.st.nextVid ∧ bbA.st.maxSlots = bbB.st.maxSlots ∧
      bbA.st.vslot = bbB.st.vslot ∧ bbA.st.remUses = bbB.st.remUses ∧
      ({ bbA.st with revDirs := [] } : RegaSt0) = { bbB.st with revDirs := [] }
  | [], _, stA, stB, _, _, hnv, hms, hvsl, hrem => by
    have hcl : ({ stA with revDirs := [] } : RegaSt0) = { stB with revDirs := [] } := by
      cases stA; cases stB; dsimp only at hnv hms hvsl hrem; subst hnv hms hvsl hrem; rfl
    exact ⟨rfl, rfl, rfl, hnv, hms, hvsl, hrem, hcl⟩
  | _ :: rest, venv, stA, stB, free, nxt, hnv, hms, hvsl, hrem => by
    dsimp only [bindBlockParams0, bindOneBlockSlot0]
    have hsp : allocSlot0 free nxt stA.maxSlots = allocSlot0 free nxt stB.maxSlots := by
      rw [hms]
    have hvid : stA.nextVid = stB.nextVid := hnv
    rw [hsp, hvid, hvsl, hrem]
    exact bindBlockParams0_clean_eq rest (stB.nextVid :: venv) _ _ _ _ rfl rfl rfl rfl

private theorem pushTup_drop_aux11 :
    ∀ {tys : List Ty} (xs : Tup Val tys) (vs : List ((t : Ty) × Val t)),
      (pushTup xs vs).drop tys.length = vs
  | [], xs, vs => by cases xs; rfl
  | t :: _, xs, vs => by
    rcases xs with ⟨x, rest⟩
    dsimp only [pushTup, List.length_cons]
    have h := pushTup_drop_aux11 rest (⟨t, x⟩ :: vs)
    rw [← List.drop_drop, h, List.drop_one, List.tail_cons]

private theorem pushTup_drop11 {ts : List Ty0} (xs : Tup Val (ty0ListToTy ts))
    (vs : List ((t : Ty) × Val t)) :
    (pushTup xs vs).drop ts.length = vs := by
  have h : (ty0ListToTy ts).length = ts.length := List.length_map ..
  exact h ▸ pushTup_drop_aux11 xs vs

private theorem pushAgree0_of_list (esc remUses vslot : Array Nat) (σ : List (BitVec 64)) :
    ∀ (ts : List Ty0) (ss : List UInt32) (nv : UInt32) (xs : Tup Val (ty0ListToTy ts)),
      nv.toNat + ts.length < 2 ^ 31 → ss.length = ts.length →
      (∀ k (hk : k < ss.length), ss[k]'hk = arrGetU0 vslot (nv + UInt32.ofNat k)) →
      TupInSlots0 σ ss ts xs → PushAgree0 esc remUses vslot nv ts xs σ
  | [], [], _, (), _, _, _, _ => trivial
  | [], _ :: _, _, (), _, hlen, _, _ => by cases hlen
  | _ :: _, [], _, _, _, hlen, _, _ => by cases hlen
  | t :: rest, s :: sr, nv, (x, rx), hnv, hlen, hss, ⟨⟨hsl, heq⟩, htr⟩ => by
    simp only [List.length_cons] at hnv
    have hs0 := hss 0 (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero] at hs0
    have hnv0 : nv + UInt32.ofNat 0 = nv := by
      apply u32_ext7
      rw [UInt32.toNat_add, u32_toNat_ofNat7, Nat.zero_mod, Nat.add_zero,
        Nat.mod_eq_of_lt (UInt32.toNat_lt nv)]
    rw [hnv0] at hs0
    have hnv1 : (nv + 1).toNat = nv.toNat + 1 :=
      u32_add1_toNat7 (lt32_of_lt31_11 (add_le_lt11 (Nat.succ_le_succ (Nat.zero_le _)) hnv))
    have hpa_tail : PushAgree0 esc remUses vslot (nv + 1) rest rx σ := by
      refine pushAgree0_of_list esc remUses vslot σ rest sr (nv + 1) rx
        (hnv1.symm ▸ add_succ_comm11 nv.toNat rest.length ▸ hnv) (Nat.succ.inj hlen)
        (fun k hk => ?_) htr
      have hk1 := hss (k + 1) (Nat.succ_lt_succ hk)
      simp only [List.getElem_cons_succ] at hk1
      have hnv_eq : nv + UInt32.ofNat (k + 1) = (nv + 1) + UInt32.ofNat k := by
        apply u32_ext7
        rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_one,
          u32_toNat_ofNat7, u32_toNat_ofNat7, Nat.mod_add_mod, Nat.add_mod_mod,
          Nat.add_mod_mod, Nat.add_assoc, Nat.add_comm k 1]
      rwa [hnv_eq] at hk1
    exact ⟨fun _ => ⟨hs0 ▸ hsl, by
      have h1 : σ[(arrGetU0 vslot nv).toNat]'(hs0 ▸ hsl) = σ[s.toNat]'hsl :=
        list_getElem_eq9 σ (hs0 ▸ hsl) hsl (congrArg UInt32.toNat hs0.symm)
      exact h1.trans heq⟩, hpa_tail⟩

private theorem workNodeCount0_mem :
    ∀ {x : TFlat0} {xs : List TFlat0}, x ∈ xs → nodeCount0 x ≤ workNodeCount0 xs
  | _, [], hm => False.elim (List.not_mem_nil hm)
  | x, y :: rest, hm => by
    dsimp only [workNodeCount0]
    rcases List.mem_cons.mp hm with rfl | hr
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (workNodeCount0_mem hr) (Nat.le_add_left _ _)

private theorem list_getElem_eq_of_eq11 {α : Type} {xs ys : List α} (h : xs = ys) {i : Nat}
    (h1 : i < xs.length) (h2 : i < ys.length) : xs[i]'h1 = ys[i]'h2 := by
  subst h; rfl

private theorem bindBlockParams0_nxt_bounds :
    ∀ (pts : List Ty0) (venv : List UInt32) (st : RegaSt0) (free : List UInt32) (nxt : UInt32),
      nxt.toNat + pts.length < 2 ^ 32 →
      nxt.toNat ≤ (bindBlockParams0 pts venv st free nxt).nxt.toNat ∧
      (bindBlockParams0 pts venv st free nxt).nxt.toNat ≤ nxt.toNat + pts.length
  | [], _, _, _, _, _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | _ :: rest, venv, st, free, nxt, h => by
    dsimp only [List.length_cons] at h
    dsimp only [bindBlockParams0, bindOneBlockSlot0]
    let sp := allocSlot0 free nxt st.maxSlots
    have hsp : nxt.toNat ≤ sp.nxt.toNat ∧ sp.nxt.toNat ≤ nxt.toNat + 1 := by
      cases free with
      | nil =>
        dsimp only [sp, allocSlot0]
        rw [UInt32.toNat_add, UInt32.toNat_one,
          Nat.mod_eq_of_lt (add_le_lt11 (Nat.succ_le_succ (Nat.zero_le _)) h)]
        exact ⟨Nat.le_add_right _ _, Nat.le_refl _⟩
      | cons _ _ => exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
    have hnxt_r : sp.nxt.toNat + rest.length < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right hsp.2 rest.length)
        (add_succ_comm11 nxt.toNat rest.length ▸ h)
    have ih := bindBlockParams0_nxt_bounds rest (st.nextVid :: venv)
      (RegaSt0.mk (st.nextVid + 1) sp.maxSlots (st.vslot.push sp.slot.toNat) st.remUses
        st.revDirs)
      sp.free sp.nxt hnxt_r
    exact ⟨Nat.le_trans hsp.1 ih.1,
      Nat.le_trans ih.2 (List.length_cons ▸ (add_succ_comm11 nxt.toNat rest.length).symm ▸
        Nat.add_le_add_right hsp.2 rest.length)⟩

private theorem regaPrepGroup0_nxt_le :
    ∀ (bs : List (List Ty0 × TFlat0)) (venv : List UInt32) (gp : GroupPrepOut0),
      gp.nxt.toNat + blocksParamLen0 bs < 2 ^ 32 →
      gp.nxt.toNat ≤ (regaPrepGroup0 bs venv gp).nxt.toNat
  | [], _, _, _ => Nat.le_refl _
  | (pts, b) :: rest, venv, gp, h => by
    dsimp only [blocksParamLen0] at h
    dsimp only [regaPrepGroup0]
    let out1 := prepOneBlock0 (pts, b) venv gp
    have hbb := bindBlockParams0_nxt_bounds pts venv gp.st gp.free gp.nxt (add_add_lt_left11 h)
    have hout1 : out1.nxt = (bindBlockParams0 pts venv gp.st gp.free gp.nxt).nxt := rfl
    have ih := regaPrepGroup0_nxt_le rest venv out1
      (Nat.lt_of_le_of_lt (Nat.add_le_add_right (hout1 ▸ hbb.2) _)
        (Nat.add_assoc gp.nxt.toNat pts.length _ ▸ h))
    exact Nat.le_trans hbb.1 (hout1 ▸ ih)

private theorem regaPrepGroup0_revDirs11 :
    ∀ (bs : List (List Ty0 × TFlat0)) (venv : List UInt32) (gp : GroupPrepOut0),
      (regaPrepGroup0 bs venv gp).st.revDirs = gp.st.revDirs
  | [], _, _ => rfl
  | (pts, _) :: rest, venv, gp => by
    dsimp only [regaPrepGroup0, prepOneBlock0, prepOneBind0, prepFinishBlock0]
    rw [regaPrepGroup0_revDirs11 rest venv _]
    exact bindBlockParams0_revDirs11 pts venv gp.st gp.free gp.nxt

private theorem regaPrepGroup0_clean_eq :
    ∀ (bs : List (List Ty0 × TFlat0)) (venv : List UInt32) (gpA gpB : GroupPrepOut0),
      gpA.lenv = gpB.lenv → gpA.ctrl = gpB.ctrl → gpA.free = gpB.free → gpA.nxt = gpB.nxt →
      gpA.metas = gpB.metas → gpA.st.nextVid = gpB.st.nextVid →
      gpA.st.maxSlots = gpB.st.maxSlots → gpA.st.vslot = gpB.st.vslot →
      gpA.st.remUses = gpB.st.remUses →
      let rA := regaPrepGroup0 bs venv gpA
      let rB := regaPrepGroup0 bs venv gpB
      rA.lenv = rB.lenv ∧ rA.ctrl = rB.ctrl ∧ rA.free = rB.free ∧ rA.nxt = rB.nxt ∧
      rA.metas = rB.metas ∧ rA.st.nextVid = rB.st.nextVid ∧
      rA.st.maxSlots = rB.st.maxSlots ∧ rA.st.vslot = rB.st.vslot ∧
      rA.st.remUses = rB.st.remUses ∧
      ({ rA.st with revDirs := [] } : RegaSt0) = { rB.st with revDirs := [] }
  | [], _, gpA, gpB, hl, hc, hf, hn, hm, hnv, hms, hvsl, hrem => by
    dsimp only [regaPrepGroup0]
    rcases gpA with ⟨_, sA, _, _, _, _⟩; rcases gpB with ⟨_, sB, _, _, _, _⟩
    rcases sA; rcases sB; simp only at hl hc hf hn hm hnv hms hvsl hrem ⊢
    exact ⟨hl, hc, hf, hn, hm, hnv, hms, hvsl, hrem, by subst hnv hms hvsl hrem; rfl⟩
  | (pts, b) :: rest, venv, gpA, gpB, hl, hc, hf, hn, hm, hnv, hms, hvsl, hrem => by
    dsimp only [regaPrepGroup0, prepOneBlock0, prepOneBind0, prepFinishBlock0]
    have hbb := bindBlockParams0_clean_eq pts venv gpA.st gpB.st gpB.free gpB.nxt hnv hms hvsl hrem
    dsimp only at hbb
    have hctrl : prepUpdCtrl0 pts (bindBlockParams0 pts venv gpA.st gpA.free gpA.nxt).venv
        (bindBlockParams0 pts venv gpA.st gpA.free gpA.nxt).st.vslot gpA.ctrl =
      prepUpdCtrl0 pts (bindBlockParams0 pts venv gpB.st gpB.free gpB.nxt).venv
        (bindBlockParams0 pts venv gpB.st gpB.free gpB.nxt).st.vslot gpB.ctrl := by
      rw [hf, hn, hc, hbb.1, hbb.2.2.2.2.2.1]
    have hlbl : gpA.ctrl.nextLbl = gpB.ctrl.nextLbl := congrArg CtrlSt0.nextLbl hc
    refine regaPrepGroup0_clean_eq rest venv _ _ ?_ hctrl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hl, hlbl]
    · rw [hf, hn]; exact hbb.2.1
    · rw [hf, hn]; exact hbb.2.2.1
    · rw [hm, hlbl, hf, hn, hbb.1]
    · rw [hf, hn]; exact hbb.2.2.2.1
    · rw [hf, hn]; exact hbb.2.2.2.2.1
    · rw [hf, hn]; exact hbb.2.2.2.2.2.1
    · rw [hf, hn]; exact hbb.2.2.2.2.2.2.1

private theorem preBlockItems0_scope_ge (venv : List UInt32) :
    ∀ (bodies : List (List Ty0 × TFlat0)) (nv sc : UInt32),
      sc.toNat + bodies.length < 2 ^ 32 →
      ∀ p ∈ preBlockItems0 venv nv sc bodies, sc.toNat ≤ p.scope.toNat
  | [], _, _, _, _, hm => False.elim (List.not_mem_nil hm)
  | (pts, _) :: rest, nv, sc, hsc, p, hp => by
    dsimp only [List.length_cons] at hsc
    dsimp only [preBlockItems0] at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Nat.le_refl _
    · have hsc1 : (sc + 1).toNat = sc.toNat + 1 :=
        u32_add1_toNat7 (add_le_lt11 (Nat.succ_le_succ (Nat.zero_le _)) hsc)
      have ih := preBlockItems0_scope_ge venv rest (nv + UInt32.ofNat pts.length) (sc + 1)
        (hsc1.symm ▸ add_succ_comm11 sc.toNat rest.length ▸ hsc) p hp'
      exact Nat.le_trans (Nat.le_add_right sc.toNat 1) (hsc1 ▸ ih)

private theorem regaRunAux0_split3_revDirs (esc : Array Nat) (st : RegaSt0) (ctrl : CtrlSt0)
    (w1 w2 w3 : List RegaTask0) (N1 N2 N3 Nall : Nat)
    (h1 : workNodeCount0 (w1.map RegaTask0.node) = N1)
    (h2 : workNodeCount0 (w2.map RegaTask0.node) = N2)
    (h3 : workNodeCount0 (w3.map RegaTask0.node) = N3)
    (hall : N1 + N2 + N3 = Nall) (hlt : Nall < 2 ^ 32) :
    let r1 := regaRunAux0 (UInt32.ofNat N1) esc { st with revDirs := [] } ctrl w1
    let r2 := regaRunAux0 (UInt32.ofNat N2) esc { r1.1 with revDirs := [] } r1.2 w2
    let r3 := regaRunAux0 (UInt32.ofNat N3) esc { r2.1 with revDirs := [] } r2.2 w3
    (regaRunAux0 (UInt32.ofNat Nall) esc st ctrl (w1 ++ (w2 ++ w3))).1.revDirs =
      r3.1.revDirs ++ (r2.1.revDirs ++ (r1.1.revDirs ++ st.revDirs)) := by
  intro r1 r2 r3
  have hall1 : N1 + (N2 + N3) = Nall := (Nat.add_assoc N1 N2 N3).symm.trans hall
  have hn1_le : N1 ≤ Nall := add_le_left11 hall1
  have hs1 := regaRunAux0_split_and_fuel N1 (UInt32.ofNat Nall) (UInt32.ofNat N1)
    esc st ctrl w1 (w2 ++ w3) h1 (by rw [u32_ofNat_toNat_lt10 hlt]; exact hn1_le)
    (by rw [u32_ofNat_toNat_lt10 (Nat.lt_of_le_of_lt hn1_le hlt)]; exact Nat.le_refl _)
  dsimp only at hs1
  have hrev1 := regaRunAux0_revDirs_append (UInt32.ofNat N1) esc st ctrl w1
  rw [hrev1] at hs1
  have hsub : UInt32.ofNat ((UInt32.ofNat Nall).toNat - N1) = UInt32.ofNat (N2 + N3) := by
    rw [u32_ofNat_toNat_lt10 hlt, ← hall1, Nat.add_sub_cancel_left]
  rw [hsub] at hs1
  rw [hs1]
  exact regaRunAux0_split2_revDirs esc { r1.1 with revDirs := r1.1.revDirs ++ st.revDirs }
    r1.2 w2 w3 N2 N3 (N2 + N3) h2 h3 rfl
    (Nat.lt_of_le_of_lt (hall1 ▸ Nat.le_add_left (N2 + N3) N1) hlt)

private def makeBlockCont0 (h : Host) (symName : Sym0 → Sym) (post : MachineState → Prop)
    (ns : UInt32) (s0 : MachineData) (ra0 : Int64) (n : Nat) (Rf : Mem 64 → Prop)
    (esc : Array Nat) (vslot : Array Nat) (vs : List ((ty : Ty) × Val ty)) (fnIdx : UInt32)
    (pts : List Ty0) (info : LblInfo0) : Cont (ty0ListToTy pts) :=
  fun xs m' =>
    ∀ s' σ', FnFrameInv0 ns s0 ra0 n Rf m' s' σ' →
      EscOuterAgree0 esc vslot info vs σ' →
      TupInSlots0 σ' info.tgts pts xs →
      Eventually (x64ScalarMach.step h) post
        ⟨s', x64ScalarMach.labelAddr h (label0ToSym symName (.loc fnIdx info.lbl))⟩

private def makeBlockConts0 (h : Host) (symName : Sym0 → Sym) (post : MachineState → Prop)
    (ns : UInt32) (s0 : MachineData) (ra0 : Int64) (n : Nat) (Rf : Mem 64 → Prop)
    (esc : Array Nat) (vslot : Array Nat) (vs : List ((ty : Ty) × Val ty)) (fnIdx : UInt32) :
    (bs : List (List Ty0 × TFlat0)) → List LblInfo0 →
      Tup Cont (bs.map (fun p => ty0ListToTy p.1))
  | [], _ => ()
  | (_pts, _) :: bs, [] =>
    (fun _ _ => False,
     makeBlockConts0 h symName post ns s0 ra0 n Rf esc vslot vs fnIdx bs [])
  | (pts, _) :: bs, info :: gl =>
    (makeBlockCont0 h symName post ns s0 ra0 n Rf esc vslot vs fnIdx pts info,
     makeBlockConts0 h symName post ns s0 ra0 n Rf esc vslot vs fnIdx bs gl)

private def contList0 (h : Host) (symName : Sym0 → Sym) (post : MachineState → Prop)
    (ns : UInt32) (s0 : MachineData) (ra0 : Int64) (n : Nat) (Rf : Mem 64 → Prop)
    (esc : Array Nat) (vslot : Array Nat) (vs : List ((ty : Ty) × Val ty)) (fnIdx : UInt32) :
    List (List Ty0 × TFlat0) → List LblInfo0 → List ((ts : List Ty) × Cont ts)
  | (pts, _) :: bs, info :: gl =>
    ⟨ty0ListToTy pts, makeBlockCont0 h symName post ns s0 ra0 n Rf esc vslot vs fnIdx pts info⟩ ::
      contList0 h symName post ns s0 ra0 n Rf esc vslot vs fnIdx bs gl
  | _, _ => []

private theorem contList0_length (h : Host) (symName : Sym0 → Sym) (post : MachineState → Prop)
    (ns : UInt32) (s0 : MachineData) (ra0 : Int64) (n : Nat) (Rf : Mem 64 → Prop)
    (esc : Array Nat) (vslot : Array Nat) (vs : List ((ty : Ty) × Val ty)) (fnIdx : UInt32) :
    ∀ (bs : List (List Ty0 × TFlat0)) (gl : List LblInfo0),
      gl.length = bs.length →
      (contList0 h symName post ns s0 ra0 n Rf esc vslot vs fnIdx bs gl).length = bs.length
  | [], [], _ => rfl
  | [], _ :: _, hlen => by cases hlen
  | _ :: _, [], hlen => by cases hlen
  | (_, _) :: bs, _ :: gl, hlen => by
    dsimp only [contList0, List.length_cons]
    exact congrArg Nat.succ
      (contList0_length h symName post ns s0 ra0 n Rf esc vslot vs fnIdx bs gl (Nat.succ.inj hlen))

private theorem pushConts0_eq_contList_rev_append
    (h : Host) (symName : Sym0 → Sym) (post : MachineState → Prop)
    (ns : UInt32) (s0 : MachineData) (ra0 : Int64) (n : Nat) (Rf : Mem 64 → Prop)
    (esc : Array Nat) (vslot : Array Nat) (vs : List ((ty : Ty) × Val ty)) (fnIdx : UInt32) :
    ∀ (bs : List (List Ty0 × TFlat0)) (gl : List LblInfo0) (ls : List ((ts : List Ty) × Cont ts)),
      gl.length = bs.length →
      pushConts0 bs (makeBlockConts0 h symName post ns s0 ra0 n Rf esc vslot vs fnIdx bs gl) ls =
        (contList0 h symName post ns s0 ra0 n Rf esc vslot vs fnIdx bs gl).reverse ++ ls
  | [], [], ls, _ => rfl
  | [], _ :: _, _, hlen => by cases hlen
  | _ :: _, [], _, hlen => by cases hlen
  | (pts, _b) :: bs, info :: gl, ls, hlen => by
    dsimp only [makeBlockConts0, pushConts0, contList0]
    rw [pushConts0_eq_contList_rev_append h symName post ns s0 ra0 n Rf esc vslot vs fnIdx
      bs gl _ (Nat.succ.inj hlen)]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem glEntrySem0_setWaitingFalse {h : Host} {symName : Sym0 → Sym}
    {post : MachineState → Prop} {ns : UInt32} {s0 : MachineData} {ra0 : Int64} {n : Nat}
    {Rf : Mem 64 → Prop} {esc : Array Nat} {st : RegaSt0} {cur : RegaTask0} {mCur : TaskMeta0}
    {vs : List ((ty : Ty) × Val ty)} {fnIdx : UInt32}
    {info : LblInfo0} {le : (ts : List Ty) × Cont ts}
    (hs : GlEntrySem0 h symName post ns s0 ra0 n Rf esc st cur mCur vs fnIdx info le) :
    GlEntrySem0 h symName post ns s0 ra0 n Rf esc st cur mCur vs fnIdx
      { info with waiting := false } le :=
  hs

private theorem glEntriesSem0_clearWait_left {h : Host} {symName : Sym0 → Sym}
    {post : MachineState → Prop} {ns : UInt32} {s0 : MachineData} {ra0 : Int64} {n : Nat}
    {Rf : Mem 64 → Prop} {esc : Array Nat} {st : RegaSt0} {cur : RegaTask0} {mCur : TaskMeta0}
    {vs : List ((ty : Ty) × Val ty)} {fnIdx : UInt32} (lbl : UInt32) :
    ∀ {gl : List LblInfo0} {ls : List ((ts : List Ty) × Cont ts)},
      GlEntriesSem0 h symName post ns s0 ra0 n Rf esc st cur mCur vs fnIdx gl ls →
      GlEntriesSem0 h symName post ns s0 ra0 n Rf esc st cur mCur vs fnIdx (clearWait lbl gl) ls
  | [], [], _ => trivial
  | [], _ :: _, hgl => False.elim hgl
  | _ :: _, [], hgl => False.elim hgl
  | info :: gl, le :: ls, hgl => by
    dsimp only [clearWait, List.map_cons, GlEntriesSem0] at hgl ⊢
    refine ⟨?_, glEntriesSem0_clearWait_left lbl hgl.2⟩
    dsimp only
    by_cases hlbl : info.lbl = lbl
    · rw [ite_eq_left_iff.mpr fun h => absurd hlbl h]
      exact glEntrySem0_setWaitingFalse hgl.1
    · rw [ite_eq_right_iff.mpr fun h => absurd h hlbl]
      exact hgl.1

private theorem glEntriesSem0_append {h : Host} {symName : Sym0 → Sym}
    {post : MachineState → Prop} {ns : UInt32} {s0 : MachineData} {ra0 : Int64} {n : Nat}
    {Rf : Mem 64 → Prop} {esc : Array Nat} {st : RegaSt0} {cur : RegaTask0} {mCur : TaskMeta0}
    {vs : List ((ty : Ty) × Val ty)} {fnIdx : UInt32} :
    ∀ {gl1 gl2 : List LblInfo0} {ls1 ls2 : List ((ts : List Ty) × Cont ts)},
      gl1.length = ls1.length →
      GlEntriesSem0 h symName post ns s0 ra0 n Rf esc st cur mCur vs fnIdx gl1 ls1 →
      GlEntriesSem0 h symName post ns s0 ra0 n Rf esc st cur mCur vs fnIdx gl2 ls2 →
      GlEntriesSem0 h symName post ns s0 ra0 n Rf esc st cur mCur vs fnIdx (gl1 ++ gl2) (ls1 ++ ls2)
  | [], gl2, [], ls2, _, _, h2 => h2
  | [], _, _ :: _, _, hlen, _, _ => by cases hlen
  | _ :: _, _, [], _, hlen, _, _ => by cases hlen
  | _ :: gl1, gl2, _ :: ls1, ls2, hlen, h1, h2 => by
    dsimp only [List.cons_append, GlEntriesSem0] at h1 ⊢
    exact ⟨h1.1, glEntriesSem0_append (Nat.succ.inj hlen) h1.2 h2⟩

private theorem glEntriesSem0_makeConts_rev
    {h : Host} {symName : Sym0 → Sym} {post : MachineState → Prop}
    {ns : UInt32} {s0 : MachineData} {ra0 : Int64} {n : Nat} {Rf : Mem 64 → Prop}
    {esc : Array Nat} {st st0 : RegaSt0} {cur : RegaTask0} {mCur : TaskMeta0}
    {vs outerVs : List ((ty : Ty) × Val ty)} {fnIdx : UInt32}
    {outerVenv : List UInt32} {outerVT : List Ty0} {pLen : Nat}
    (hdrop_len : pLen + outerVenv.length = cur.venv.length)
    (hdrop_venv : cur.venv.drop pLen = outerVenv)
    (hdrop_vT : mCur.vT.drop pLen = outerVT)
    (hdrop_vs : vs.drop pLen = outerVs)
    (hv_bd : ∀ w ∈ outerVenv, w.toNat < st0.nextVid.toNat)
    (hvsl : ∀ v < st0.nextVid.toNat,
      arrGetU0 st0.vslot (UInt32.ofNat v) = arrGetU0 st.vslot (UInt32.ofNat v)) :
    ∀ (bs : List (List Ty0 × TFlat0)) (gl : List LblInfo0),
      gl.length = bs.length →
      (∀ (j : Nat) (h1 : j < gl.length) (h2 : j < bs.length),
        (gl[j]'h1).pts = (bs[j]'h2).1 ∧
        (gl[j]'h1).nxt.toNat ≤ cur.nextSlot.toNat ∧
        x64ScalarTarget.Defined h (label0ToSym symName (.loc fnIdx (gl[j]'h1).lbl)) ∧
        (gl[j]'h1).outerVenv = outerVenv ∧
        (gl[j]'h1).outerVT = outerVT) →
      GlEntriesSem0 h symName post ns s0 ra0 n Rf esc st cur mCur vs fnIdx
        gl.reverse
        (contList0 h symName post ns s0 ra0 n Rf esc st0.vslot outerVs fnIdx bs gl).reverse
  | [], [], _, _ => trivial
  | [], _ :: _, hlen, _ => by cases hlen
  | _ :: _, [], hlen, _ => by cases hlen
  | (pts, _b) :: bs, info :: gl, hlen, hprop => by
    have hlen' : gl.length = bs.length := Nat.succ.inj hlen
    dsimp only [contList0]
    rw [List.reverse_cons, List.reverse_cons]
    refine glEntriesSem0_append
      (by rw [List.length_reverse, List.length_reverse,
        contList0_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlen', hlen'])
      (glEntriesSem0_makeConts_rev (post := post) (ns := ns) (s0 := s0) (ra0 := ra0)
        (n := n) (Rf := Rf) (esc := esc) hdrop_len hdrop_venv hdrop_vT hdrop_vs hv_bd hvsl
        bs gl hlen' fun j h1 h2 => hprop (j + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      ?_
    · obtain ⟨hpts, hnxt, hdef, hov, hot⟩ :=
        hprop 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      dsimp only [List.getElem_cons_zero] at hpts hnxt hdef hov hot
      rcases hpts with rfl
      refine ⟨⟨hnxt, hdef, outerVs, pLen, hov ▸ hdrop_len, hdrop_venv.trans hov.symm,
        hdrop_vT.trans hot.symm, hdrop_vs,
        makeBlockCont0 h symName post ns s0 ra0 n Rf esc st0.vslot outerVs fnIdx info.pts info,
        rfl, fun xs m'' hJ s'' σ'' hfr'' hesc'' htup'' => ?_⟩, trivial⟩
      exact hJ s'' σ'' hfr''
        (escOuterAgree0_vslot_congr (hov ▸ hv_bd) (fun v hv => (hvsl v hv).symm) hesc'')
        htup''

private theorem group_split_idx_prog {h : Host} {symName : Sym0 → Sym} {ns : UInt32}
    {esc : Array Nat} {st : RegaSt0} {ctrl : CtrlSt0} {k1 : Nat}
    {tK : RegaTask0} {tBs : List RegaTask0} {bodies : List (List Ty0 × TFlat0)} {cont : TFlat0}
    (htk_nd : tK.node = cont)
    (htbs_nd : tBs.map RegaTask0.node = bodies.map Prod.snd)
    (hnc_lt : 1 + blocksNodeCount0 bodies + nodeCount0 cont < 2 ^ 31)
    (hprog : (toAmd64Program symName (patchEpilogues0 (x64FrameSizeU0 ns)
      (emitFwd0 (regaRunAux0 (UInt32.ofNat (nodeCount0 cont + blocksNodeCount0 bodies)) esc
        { st with revDirs := [] } ctrl (tK :: tBs)).1.revDirs) [])).IsInfixAt
      (x64ScalarMach.prog h) k1)
    {idx : Nat} (hi : idx < tBs.length) :
    let prefT := tK :: tBs.take idx
    let N_pref := workNodeCount0 (prefT.map RegaTask0.node)
    let N_b := nodeCount0 (tBs[idx]'hi).node
    let rPref := regaRunAux0 (UInt32.ofNat N_pref) esc { st with revDirs := [] } ctrl prefT
    let rB := regaRunAux0 (UInt32.ofNat N_b) esc { rPref.1 with revDirs := [] } rPref.2
      [tBs[idx]'hi]
    let pPref := toAmd64Program symName
      (patchEpilogues0 (x64FrameSizeU0 ns) (emitFwd0 rPref.1.revDirs) [])
    let pB := toAmd64Program symName
      (patchEpilogues0 (x64FrameSizeU0 ns) (emitFwd0 rB.1.revDirs) [])
    N_pref + N_b + workNodeCount0 ((tBs.drop (idx + 1)).map RegaTask0.node) =
      nodeCount0 cont + blocksNodeCount0 bodies ∧
    pB.IsInfixAt (x64ScalarMach.prog h) (k1 + pPref.length) := by
  intro prefT N_pref N_b rPref rB pPref pB
  have hsum_bs : workNodeCount0 (tBs.map RegaTask0.node) = blocksNodeCount0 bodies := by
    rw [htbs_nd, workNodeCount0_map_snd]
  have htake : tBs.take idx ++ (tBs[idx]'hi :: tBs.drop (idx + 1)) = tBs := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hsum_split : workNodeCount0 ((tBs.take idx).map RegaTask0.node) + N_b +
      workNodeCount0 ((tBs.drop (idx + 1)).map RegaTask0.node) = blocksNodeCount0 bodies := by
    have hm := congrArg (List.map RegaTask0.node) htake
    rw [List.map_append, List.map_cons] at hm
    have hw := congrArg workNodeCount0 hm
    rw [workNodeCount0_append] at hw
    dsimp only [workNodeCount0] at hw
    rw [hsum_bs] at hw
    exact (Nat.add_assoc _ _ _).trans hw
  have hN_pref_eq :
      N_pref = nodeCount0 cont + workNodeCount0 ((tBs.take idx).map RegaTask0.node) := by
    dsimp only [N_pref, prefT]; rw [List.map_cons, htk_nd]; rfl
  have hN_tot : N_pref + N_b + workNodeCount0 ((tBs.drop (idx + 1)).map RegaTask0.node) =
      nodeCount0 cont + blocksNodeCount0 bodies := by
    rw [hN_pref_eq, Nat.add_assoc (nodeCount0 cont), Nat.add_assoc (nodeCount0 cont), hsum_split]
  let stC : RegaSt0 := { st with revDirs := [] }
  have hstC_rd : stC.revDirs = [] := rfl
  have hsplit := regaRunAux0_split3_revDirs esc stC ctrl
    prefT [tBs[idx]'hi] (tBs.drop (idx + 1)) N_pref N_b
    (workNodeCount0 ((tBs.drop (idx + 1)).map RegaTask0.node))
    (nodeCount0 cont + blocksNodeCount0 bodies)
    rfl (by rw [List.map_singleton]; exact Nat.add_zero _) rfl hN_tot
    (lt32_of_one_add_comm11 hnc_lt)
  have hw_eq : prefT ++ ([tBs[idx]'hi] ++ tBs.drop (idx + 1)) = tK :: tBs := by
    dsimp only [prefT]; rw [List.cons_append, List.singleton_append, htake]
  dsimp only at hsplit
  change (regaRunAux0 (UInt32.ofNat (nodeCount0 cont + blocksNodeCount0 bodies)) esc stC ctrl
      (prefT ++ ([tBs[idx]'hi] ++ tBs.drop (idx + 1)))).1.revDirs =
    _ ++ (rB.1.revDirs ++ (rPref.1.revDirs ++ stC.revDirs)) at hsplit
  rw [hw_eq, hstC_rd, List.append_nil] at hsplit
  change (regaRunAux0 (UInt32.ofNat (nodeCount0 cont + blocksNodeCount0 bodies)) esc
      { st with revDirs := [] } ctrl (tK :: tBs)).1.revDirs =
    _ ++ (rB.1.revDirs ++ rPref.1.revDirs) at hsplit
  rw [hsplit, emitFwd0_append, emitFwd0_append, patchEpilogues0_append, patchEpilogues0_append,
    toAmd64Program_append, toAmd64Program_append] at hprog
  exact ⟨hN_tot, hprog.append.1.append.2⟩

private theorem block_defined_one0 {h : Host} {symName : Sym0 → Sym} {ctx : LegalCtx0}
    {fnIdx : UInt32} {fnMaxJump : Nat} {preRes : PreSt0} {nextSc' : UInt32} {preSt' : PreSt0}
    {pK_item : PreItem0} {items pw₂ : List PreItem0} {seenJnz : Bool} {st_gp : RegaSt0}
    {ctrl_gp : CtrlSt0} {tK : RegaTask0} {tBs w₂ : List RegaTask0} {mK : TaskMeta0}
    {mBs m₂ : List TaskMeta0} {ns : UInt32} {bodies : List (List Ty0 × TFlat0)} {cont : TFlat0}
    {k1 : Nat} {fuel1 : UInt32} {glNewFwd : List LblInfo0} {ctrlFnIdx : UInt32}
    (hinv1 : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc' preSt' (pK_item :: (items ++ pw₂))
      seenJnz st_gp ctrl_gp (tK :: (tBs ++ w₂)) ((mK :: mBs) ++ m₂))
    (hlen_gl : glNewFwd.length = bodies.length) (hlen_items : items.length = bodies.length)
    (hlen_tbs : tBs.length = bodies.length) (hlen_mbs : mBs.length = bodies.length)
    (hfuel1 : workNodeCount0 ((tK :: (tBs ++ w₂)).map RegaTask0.node) ≤ fuel1.toNat)
    (htk_nd : tK.node = cont)
    (htbs_nd : tBs.map RegaTask0.node = bodies.map Prod.snd)
    (htbs_lbl : ∀ (j : Nat) (h1 : j < tBs.length) (h2 : j < glNewFwd.length),
      (tBs[j]'h1).lblId = (glNewFwd[j]'h2).lbl ∧ (glNewFwd[j]'h2).lbl ≠ 0)
    (hctrl_fn : ctrlFnIdx = fnIdx)
    (hnc_lt : 1 + blocksNodeCount0 bodies + nodeCount0 cont < 2 ^ 31)
    (hprog : (toAmd64Program symName (patchEpilogues0 (x64FrameSizeU0 ns)
      (emitFwd0 (regaRunAux0 (UInt32.ofNat (nodeCount0 cont + blocksNodeCount0 bodies))
        preRes.escaped { st_gp with revDirs := [] } ctrl_gp (tK :: tBs)).1.revDirs) [])).IsInfixAt
      (x64ScalarMach.prog h) k1)
    {idx : Nat} (hi1 : idx < glNewFwd.length) :
    x64ScalarTarget.Defined h (label0ToSym symName (.loc ctrlFnIdx (glNewFwd[idx]'hi1).lbl)) := by
  have hi_tbs : idx < tBs.length := hlen_tbs.symm ▸ hlen_gl ▸ hi1
  have hsp := group_split_idx_prog htk_nd htbs_nd hnc_lt hprog hi_tbs
  dsimp only at hsp
  let prefT := tK :: tBs.take idx
  let N_pref := workNodeCount0 (prefT.map RegaTask0.node)
  let N_b := nodeCount0 (tBs[idx]'hi_tbs).node
  let rPref := regaRunAux0 (UInt32.ofNat N_pref) preRes.escaped
    { st_gp with revDirs := [] } ctrl_gp prefT
  have hsplit_w := list_split_take11 tK tBs w₂ idx
  have hinv_rw : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc' preSt'
      ((pK_item :: items.take idx) ++ (items.drop idx ++ pw₂)) seenJnz st_gp ctrl_gp
      (prefT ++ (tBs.drop idx ++ w₂)) ((mK :: mBs.take idx) ++ (mBs.drop idx ++ m₂)) := by
    rw [← list_split_take11 pK_item items pw₂ idx, ← hsplit_w,
      ← List.cons_append, ← list_split_take11 mK mBs m₂ idx]; exact hinv1
  have hpref_hle : N_pref ≤ fuel1.toNat := by
    rw [hsplit_w, List.map_append, workNodeCount0_append] at hfuel1
    exact Nat.le_trans (Nat.le_add_right _ _) hfuel1
  have hp_pre := regaRunAux0_step_prefix_ds (N := N_pref) (fuel := fuel1)
    (ctx := ctx) (fnIdx := fnIdx) (fnMaxJump := fnMaxJump) (preRes := preRes)
    (nextSc := nextSc') (preSt := preSt')
    (pw₁ := pK_item :: items.take idx) (pw₂ := items.drop idx ++ pw₂)
    (seenJnz := seenJnz) (st := st_gp) (ctrl := ctrl_gp)
    (w₁ := prefT) (w₂ := tBs.drop idx ++ w₂)
    (m₁ := mK :: mBs.take idx) (m₂ := mBs.drop idx ++ m₂)
    rfl hpref_hle
    (by dsimp only [prefT]; simp only [List.length_cons, List.length_take, hlen_items, hlen_tbs])
    (by dsimp only [prefT]; simp only [List.length_cons, List.length_take, hlen_mbs, hlen_tbs])
    hinv_rw
  dsimp only at hp_pre
  obtain ⟨_, _, _, _, _, _, _, _, hinv_idx, _⟩ := hp_pre
  rw [List.drop_eq_getElem_cons hi_tbs, List.cons_append] at hinv_idx
  have hrPref_fn : rPref.2.fnIdx = ctrlFnIdx := hinv_idx.ctrl_fn.trans hctrl_fn.symm
  have hnb_pos : 0 < (UInt32.ofNat N_b).toNat := by
    rw [u32_ofNat_toNat_lt10 (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_left N_b N_pref) (add_le_left11 hsp.1))
      (lt32_of_one_add_comm11 hnc_lt))]
    exact nodeCount0_pos _
  obtain ⟨hlbl_eq, hlbl_ne⟩ := htbs_lbl idx hi_tbs hi1
  have hlead := regaRunAux0_leading_label (symName := symName) (x64FrameSizeU0 ns)
    preRes.escaped rPref.1 rPref.2 (tBs[idx]'hi_tbs) [] (UInt32.ofNat N_b) hnb_pos
    (by rw [hlbl_eq]; exact hlbl_ne)
  rw [hrPref_fn, hlbl_eq] at hlead
  exact ⟨_, infix_getElem?_zero hsp.2 hlead⟩

private theorem block_closed_one0 {h : Host} {symName : Sym0 → Sym} {Γ : Env} {ctx : LegalCtx0}
    {fnIdx : UInt32} {fnMaxJump : Nat} {preRes : PreSt0} {nextSc nextSc' : UInt32}
    {preSt preSt' : PreSt0} {curPre pK_item : PreItem0}
    {items pw₂ : List PreItem0} {seenJnz : Bool} {st st_gp : RegaSt0} {ctrl ctrl_gp : CtrlSt0}
    {cur tK : RegaTask0} {tBs w₂ : List RegaTask0} {mCur mK : TaskMeta0}
    {mBs m₂ : List TaskMeta0} {vs : List ((ty : Ty) × Val ty)}
    {ls : List ((ts : List Ty) × Cont ts)} {rs : List Ty0} {Q : Post (ty0ListToTy rs)}
    {X : XPost} {s0 : MachineData} {ra0 : Int64} {n nX : Nat} {Rf : Mem 64 → Prop} {ns : UInt32}
    {bodies : List (List Ty0 × TFlat0)} {cont : TFlat0} {k1 : Nat} {fuel1 : UInt32}
    {σ : List (BitVec 64)} {glNewFwd : List LblInfo0}
    (hinv : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: pw₂) seenJnz st ctrl
      (cur :: w₂) (mCur :: m₂))
    (hinv1 : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc' preSt' (pK_item :: (items ++ pw₂))
      seenJnz st_gp ctrl_gp (tK :: (tBs ++ w₂)) ((mK :: mBs) ++ m₂))
    (hlen_pw : pw₂.length = w₂.length) (hlen_mw : m₂.length = w₂.length)
    (hlen_gl : glNewFwd.length = bodies.length) (hlen_items : items.length = bodies.length)
    (hlen_tbs : tBs.length = bodies.length) (hlen_mbs : mBs.length = bodies.length)
    (hfuel1 : workNodeCount0 ((tK :: (tBs ++ w₂)).map RegaTask0.node) ≤ fuel1.toNat)
    (hns_next : (regaRunAux0 fuel1 preRes.escaped st_gp ctrl_gp (tK :: (tBs ++ w₂))).1.maxSlots =
      ns)
    (hprog : (toAmd64Program symName (patchEpilogues0 (x64FrameSizeU0 ns)
      (emitFwd0 (regaRunAux0 (UInt32.ofNat (nodeCount0 cont + blocksNodeCount0 bodies))
        preRes.escaped { st_gp with revDirs := [] } ctrl_gp (tK :: tBs)).1.revDirs) [])).IsInfixAt
      (x64ScalarMach.prog h) k1)
    (hu : x64ScalarTarget.LabelsUnique h)
    (hag : SlotsAgree0 preRes.escaped preSt st curPre cur mCur.vT vs σ)
    (hgl : GlEntriesSem0 h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
      preRes.escaped st cur mCur vs fnIdx mCur.gl ls)
    (hc_bs : BlocksContracts0 h symName Γ ctx ns n nX bodies)
    (hcur_nd : cur.node = .group bodies cont)
    (hp_lt_st : ∀ v < preSt.nextVid.toNat, preSt'.defScope.getD v 0 = preSt.defScope.getD v 0)
    (hp_nv : preSt.nextVid.toNat ≤ preSt'.nextVid.toNat)
    (hitems_sc : ∀ p ∈ items, nextSc.toNat ≤ p.scope.toNat)
    (hgp_nv : st_gp.nextVid.toNat = st.nextVid.toNat + blocksParamLen0 bodies)
    (hgp_vsl : ∀ v < st.nextVid.toNat,
      arrGetU0 st_gp.vslot (UInt32.ofNat v) = arrGetU0 st.vslot (UInt32.ofNat v))
    (hcur_nxt_gp : cur.nextSlot.toNat ≤ tK.nextSlot.toNat)
    (htk_nd : tK.node = cont)
    (htbs_nd : tBs.map RegaTask0.node = bodies.map Prod.snd)
    (htbs_at : ∀ (j : Nat) (h1 : j < tBs.length) (h2 : j < glNewFwd.length)
      (h3 : j < bodies.length),
      (tBs[j]'h1).lblId = (glNewFwd[j]'h2).lbl ∧
      (tBs[j]'h1).node = (bodies[j]'h3).2 ∧
      (tBs[j]'h1).venv = pushFreshVids0 (glNewFwd[j]'h2).pts.length
        (glNewFwd[j]'h2).outerNextVid cur.venv ∧
      (tBs[j]'h1).nextSlot = tK.nextSlot ∧
      (glNewFwd[j]'h2).lbl ≠ 0)
    (hmbs_at : ∀ (j : Nat) (h1 : j < mBs.length) (h2 : j < glNewFwd.length),
      mBs[j]'h1 = TaskMeta0.mk (pushTys0 (glNewFwd[j]'h2).pts mCur.vT)
        (legalAddSigs0 bodies mCur.lT)
        (clearWait (glNewFwd[j]'h2).lbl glNewFwd.reverse ++ mCur.gl)
        (some { glNewFwd[j]'h2 with waiting := false }))
    (hmK_gl : mK.gl = glNewFwd.reverse ++ mCur.gl)
    (hgl_outer : ∀ inf ∈ glNewFwd, inf.outerVenv = cur.venv ∧ inf.outerVT = mCur.vT)
    (hgl_pts : ∀ (j : Nat) (h1 : j < glNewFwd.length) (h2 : j < bodies.length),
      (glNewFwd[j]'h1).pts = (bodies[j]'h2).1)
    (hgl_nxt : ∀ (j : Nat) (h1 : j < glNewFwd.length),
      (glNewFwd[j]'h1).nxt.toNat ≤ tK.nextSlot.toNat)
    (hdefs : ∀ inf ∈ glNewFwd,
      x64ScalarTarget.Defined h (label0ToSym symName (.loc ctrl.fnIdx inf.lbl)))
    (hih : ∀ k_nxt nextSc' preSt' curPre' pw' seenJnz' st' ctrl' cur' w' mCur' m' fuel' s' σ'
        vs' ls' mMem',
      RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc' preSt' (curPre' :: pw') seenJnz' st' ctrl'
        (cur' :: w') (mCur' :: m') →
      pw'.length = w'.length → m'.length = w'.length →
      nodeCount0 cur'.node < nodeCount0 cur.node →
      workNodeCount0 ((cur' :: w').map RegaTask0.node) ≤ fuel'.toNat →
      (regaRunAux0 fuel' preRes.escaped st' ctrl' (cur' :: w')).1.maxSlots = ns →
      (toAmd64Program symName (patchEpilogues0 (x64FrameSizeU0 ns)
        (emitFwd0 (regaRunAux0 (UInt32.ofNat (nodeCount0 cur'.node)) preRes.escaped
          { st' with revDirs := [] } ctrl' [cur']).1.revDirs) [])).IsInfixAt
        (x64ScalarMach.prog h) k_nxt →
      wp0 Γ symName rs vs' ls' Q X cur'.node mMem' →
      FnFrameInv0 ns s0 ra0 n Rf mMem' s' σ' →
      SlotsAgree0 preRes.escaped preSt' st' curPre' cur' mCur'.vT vs' σ' →
      GlEntriesSem0 h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
        preRes.escaped st' cur' mCur' vs' fnIdx mCur'.gl ls' →
      NodeContracts0 h symName Γ ctx ns n nX cur'.node →
      x64ScalarMach.Run h k_nxt s' (fnPost0 h rs Q X s0 ra0 n nX Rf))
    {idx : Nat} (hi1 : idx < glNewFwd.length) (hi2 : idx < bodies.length) :
    let lsGrp := (contList0 h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
      preRes.escaped st_gp.vslot vs fnIdx bodies glNewFwd).reverse ++ ls
    ∀ (xs : Tup Val (ty0ListToTy (bodies[idx]'hi2).1)) (m' : Mem 64),
      wp0 Γ symName rs (pushTup xs vs) lsGrp Q X (bodies[idx]'hi2).2 m' →
      makeBlockCont0 h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
        preRes.escaped st_gp.vslot vs fnIdx (bodies[idx]'hi2).1 (glNewFwd[idx]'hi1) xs m' := by
  have hi_tbs : idx < tBs.length := hlen_tbs.symm ▸ hlen_gl ▸ hi1
  have hi_items : idx < items.length := hlen_items.symm ▸ hlen_gl ▸ hi1
  have hi_mbs : idx < mBs.length := hlen_mbs.symm ▸ hlen_gl ▸ hi1
  have hcur_ok := hinv.items_ok 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  dsimp only [List.getElem_cons_zero] at hcur_ok
  obtain ⟨_, _, hvlen, hvlt, _, _, _, _, _, _, _, _, hinfo_ok, _⟩ := hcur_ok
  have hnc_lt := nodeCount0_head_lt_2p31 hinv
  rw [hcur_nd] at hnc_lt; dsimp only [nodeCount0] at hnc_lt
  have hsp := group_split_idx_prog htk_nd htbs_nd hnc_lt hprog hi_tbs
  dsimp only at hsp
  let prefT := tK :: tBs.take idx
  let N_pref := workNodeCount0 (prefT.map RegaTask0.node)
  let N_b := nodeCount0 (tBs[idx]'hi_tbs).node
  let rPref := regaRunAux0 (UInt32.ofNat N_pref) preRes.escaped
    { st_gp with revDirs := [] } ctrl_gp prefT
  let pPref := toAmd64Program symName
    (patchEpilogues0 (x64FrameSizeU0 ns) (emitFwd0 rPref.1.revDirs) [])
  have hsplit_w := list_split_take11 tK tBs w₂ idx
  have hinv_rw : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc' preSt'
      ((pK_item :: items.take idx) ++ (items.drop idx ++ pw₂)) seenJnz st_gp ctrl_gp
      (prefT ++ (tBs.drop idx ++ w₂)) ((mK :: mBs.take idx) ++ (mBs.drop idx ++ m₂)) := by
    rw [← list_split_take11 pK_item items pw₂ idx, ← hsplit_w,
      ← List.cons_append, ← list_split_take11 mK mBs m₂ idx]; exact hinv1
  have hpref_hle : N_pref ≤ fuel1.toNat := by
    rw [hsplit_w, List.map_append, workNodeCount0_append] at hfuel1
    exact Nat.le_trans (Nat.le_add_right _ _) hfuel1
  have hp_pre := regaRunAux0_step_prefix_ds (N := N_pref) (fuel := fuel1)
    (ctx := ctx) (fnIdx := fnIdx) (fnMaxJump := fnMaxJump) (preRes := preRes)
    (nextSc := nextSc') (preSt := preSt')
    (pw₁ := pK_item :: items.take idx) (pw₂ := items.drop idx ++ pw₂)
    (seenJnz := seenJnz) (st := st_gp) (ctrl := ctrl_gp)
    (w₁ := prefT) (w₂ := tBs.drop idx ++ w₂)
    (m₁ := mK :: mBs.take idx) (m₂ := mBs.drop idx ++ m₂)
    rfl hpref_hle
    (by dsimp only [prefT]; simp only [List.length_cons, List.length_take, hlen_items, hlen_tbs])
    (by dsimp only [prefT]; simp only [List.length_cons, List.length_take, hlen_mbs, hlen_tbs])
    hinv_rw
  dsimp only at hp_pre
  obtain ⟨hrPref_eq, _, _, _, hrPref_vsl, seenJnz_idx, nextSc_idx, preSt_idx,
    hinv_idx, hnv_idx, hds_idx⟩ := hp_pre
  let st_b := { rPref.1 with revDirs := rPref.1.revDirs ++ st_gp.revDirs }
  have hdrop_w : tBs.drop idx ++ w₂ = (tBs[idx]'hi_tbs) :: (tBs.drop (idx + 1) ++ w₂) := by
    rw [List.drop_eq_getElem_cons hi_tbs, List.cons_append]
  rw [List.drop_eq_getElem_cons hi_items, List.cons_append, hdrop_w,
    List.drop_eq_getElem_cons hi_mbs, List.cons_append] at hinv_idx
  obtain ⟨hlbl_eq, htb_nd, htb_venv, htb_nxt, hlbl_ne⟩ := htbs_at idx hi_tbs hi1 hi2
  have hadr_eq : x64ScalarMach.labelAddr h
      (label0ToSym symName (.loc fnIdx (glNewFwd[idx]'hi1).lbl)) =
      x64ScalarMach.addrOf h (k1 + pPref.length) := by
    have hnb_pos : 0 < (UInt32.ofNat N_b).toNat := by
      rw [u32_ofNat_toNat_lt10 (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_add_left N_b N_pref) (add_le_left11 hsp.1))
        (lt32_of_one_add_comm11 hnc_lt))]
      exact nodeCount0_pos _
    have hlead := regaRunAux0_leading_label (symName := symName) (x64FrameSizeU0 ns)
      preRes.escaped rPref.1 rPref.2 (tBs[idx]'hi_tbs) [] (UInt32.ofNat N_b) hnb_pos
      (by rw [hlbl_eq]; exact hlbl_ne)
    rw [hinv_idx.ctrl_fn, hlbl_eq] at hlead
    exact infix_labelAddr_eq hu hsp.2 hlead
  intro lsGrp xs m' hwp_b s' σ' hfr' hesc' htup'
  rw [hadr_eq]
  have hinf_b : (toAmd64Program symName (patchEpilogues0 (x64FrameSizeU0 ns)
      (emitFwd0 (regaRunAux0 (UInt32.ofNat (nodeCount0 (tBs[idx]'hi_tbs).node)) preRes.escaped
        { st_b with revDirs := [] } rPref.2 [tBs[idx]'hi_tbs]).1.revDirs) [])).IsInfixAt
      (x64ScalarMach.prog h) (k1 + pPref.length) := hsp.2
  have hfuel_b : workNodeCount0 (((tBs[idx]'hi_tbs) :: (tBs.drop (idx + 1) ++ w₂)).map
      RegaTask0.node) ≤ (UInt32.ofNat (fuel1.toNat - N_pref)).toNat := by
    rw [hsplit_w, hdrop_w, List.map_append, workNodeCount0_append] at hfuel1
    rw [u32_ofNat_toNat_lt10 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (UInt32.toNat_lt fuel1))]
    exact Nat.le_sub_of_add_le' hfuel1
  have hns_b : (regaRunAux0 (UInt32.ofNat (fuel1.toNat - N_pref)) preRes.escaped st_b rPref.2
      ((tBs[idx]'hi_tbs) :: (tBs.drop (idx + 1) ++ w₂))).1.maxSlots = ns := by
    have hm := congrArg (fun p => p.1.maxSlots) hrPref_eq
    rw [hsplit_w] at hns_next
    rw [← hdrop_w, ← hm]; exact hns_next
  have hpts_idx : (glNewFwd[idx]'hi1).pts = (bodies[idx]'hi2).1 := hgl_pts idx hi1 hi2
  have hk_lt_cur : nodeCount0 (tBs[idx]'hi_tbs).node < nodeCount0 cur.node := by
    rw [hcur_nd, htb_nd]; dsimp only [nodeCount0]
    have hm_nd : (bodies[idx]'hi2).2 ∈ bodies.map Prod.snd :=
      List.mem_map.mpr ⟨bodies[idx]'hi2, List.getElem_mem hi2, rfl⟩
    have hle_b := workNodeCount0_mem hm_nd
    rw [workNodeCount0_map_snd] at hle_b
    exact lt_one_add_add11 hle_b
  have hk0_meta := hinv1.items_ok 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    (List.cons_append ▸ Nat.zero_lt_succ _)
  simp only [List.cons_append, List.getElem_cons_zero] at hk0_meta
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hk0_info, _⟩ := hk0_meta
  have hinf_ok_idx : LblInfoOk0 preRes.escaped st_gp ctrl_gp (glNewFwd[idx]'hi1) := by
    apply hk0_info
    rw [hmK_gl]
    exact List.mem_append_left _ (List.mem_reverse.mpr (List.getElem_mem hi1))
  obtain ⟨_, _, _, htgts_len, _, hov_tot, hov_vsl, _, _, _, hov_bd, _⟩ := hinf_ok_idx
  have hnv_b32 : (glNewFwd[idx]'hi1).outerNextVid.toNat + (glNewFwd[idx]'hi1).pts.length <
      2 ^ 31 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hov_tot (add_le_left11 hinv1.preRes_uses_lt_bd))
      hinv1.preRes_nv
  have hpa : PushAgree0 preRes.escaped st_b.remUses st_b.vslot
      (glNewFwd[idx]'hi1).outerNextVid (bodies[idx]'hi2).1 xs σ' := by
    refine pushAgree0_of_list preRes.escaped st_b.remUses st_b.vslot σ'
      (bodies[idx]'hi2).1 (glNewFwd[idx]'hi1).tgts (glNewFwd[idx]'hi1).outerNextVid xs
      (by rw [← hpts_idx]; exact hnv_b32) (by rw [htgts_len, hpts_idx])
      (fun j hj => ?_) htup'
    rw [← listGetD_eq_getElem7 (glNewFwd[idx]'hi1).tgts 0 j hj]
    have hj' : j < (glNewFwd[idx]'hi1).pts.length := htgts_len ▸ hj
    rw [← hov_vsl j hj']
    have hsum_lt : (glNewFwd[idx]'hi1).outerNextVid.toNat + j < st_gp.nextVid.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj' _) hov_tot
    have hvj : ((glNewFwd[idx]'hi1).outerNextVid + UInt32.ofNat j).toNat < st_gp.nextVid.toNat := by
      rw [u32_add_ofNat_lt7 (lt32_of_lt31_11 (Nat.lt_trans (Nat.add_lt_add_left hj' _) hnv_b32))]
      exact hsum_lt
    have heq_v := hrPref_vsl _ hvj
    rw [UInt32.ofNat_toNat] at heq_v
    exact heq_v.symm
  have houter_eq := (hgl_outer _ (List.getElem_mem hi1)).1
  have houter_vT := (hgl_outer _ (List.getElem_mem hi1)).2
  have haux := pushFresh_slotsAgree0_aux preRes.escaped preSt_idx st_b
    (items[idx]'hi_items) (tBs[idx]'hi_tbs) σ' (bodies[idx]'hi2).1 xs
    (glNewFwd[idx]'hi1).outerNextVid cur.venv mCur.vT vs
    (by rw [← hpts_idx]; exact hnv_b32) hag.1 hag.2.1
    (fun v hm => by rw [← houter_eq] at hm; exact hov_bd v hm)
    (fun iv hi hlv => by
      have hvid_lt : (cur.venv[iv]'hi).toNat < st.nextVid.toNat :=
        hvlt _ (List.getElem_mem hi)
      have hesc_1 : preRes.escaped.getD (cur.venv[iv]'hi).toNat 0 = 1 := by
        rcases hlv with ⟨hes, _⟩ | ⟨_, hsc_v, _⟩
        · exact hes
        · exfalso
          have hvp_lt : (cur.venv[iv]'hi).toNat < preSt.nextVid.toNat := hinv.st_nv ▸ hvid_lt
          have hds1 := (hds_idx _ (Nat.lt_of_lt_of_le hvp_lt hp_nv)).trans (hp_lt_st _ hvp_lt)
          have hdl := hinv.pre_inv.defScope_lt _ hvp_lt
          have hsc_ge := hitems_sc (items[idx]'hi_items) (List.getElem_mem hi_items)
          rw [hds1] at hsc_v; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hdl hsc_ge) hsc_v.symm
      have hv_gp_lt : (cur.venv[iv]'hi).toNat < st_gp.nextVid.toNat := by
        rw [hgp_nv]; exact Nat.lt_of_lt_of_le hvid_lt (Nat.le_add_right _ _)
      obtain ⟨_, _, h3⟩ := hesc'
      have hi' : iv < (glNewFwd[idx]'hi1).outerVenv.length := by rw [houter_eq]; exact hi
      have hv_eq_elem : (glNewFwd[idx]'hi1).outerVenv[iv]'hi' = cur.venv[iv]'hi :=
        list_getElem_eq_of_eq11 houter_eq hi' hi
      have hesc_iv : preRes.escaped.getD ((glNewFwd[idx]'hi1).outerVenv[iv]'hi').toNat 0 = 1 :=
        by rwa [hv_eq_elem]
      obtain ⟨hsl, hvs', ht', hcanon⟩ := h3 iv hi' hesc_iv
      have hi_vt : iv < mCur.vT.length := by rw [← hvlen]; exact hi
      have hvt_eq_elem : (glNewFwd[idx]'hi1).outerVT[iv]'ht' = mCur.vT[iv]'hi_vt :=
        list_getElem_eq_of_eq11 houter_vT ht' hi_vt
      have hv_pref := hrPref_vsl _ hv_gp_lt
      rw [UInt32.ofNat_toNat] at hv_pref
      have hsl_stb : (arrGetU0 st_b.vslot (cur.venv[iv]'hi)).toNat < σ'.length := by
        rw [show st_b.vslot = rPref.1.vslot from rfl, hv_pref, ← hv_eq_elem]; exact hsl
      refine ⟨hsl_stb, hvs', hi_vt, ?_⟩
      have heq_pos : (arrGetU0 st_b.vslot (cur.venv[iv]'hi)).toNat =
          (arrGetU0 st_gp.vslot ((glNewFwd[idx]'hi1).outerVenv[iv]'hi')).toNat := by
        rw [show st_b.vslot = rPref.1.vslot from rfl, hv_pref, hv_eq_elem]
      rw [list_getElem_eq9 σ' hsl_stb hsl heq_pos, ← hvt_eq_elem]
      exact hcanon)
    hpa
  have hm_idx := hmbs_at idx hi_mbs hi1
  have hag_b : SlotsAgree0 preRes.escaped preSt_idx st_b (items[idx]'hi_items)
      (tBs[idx]'hi_tbs) (mBs[idx]'hi_mbs).vT (pushTup xs vs) σ' := by
    have heq_v : (tBs[idx]'hi_tbs).venv =
        pushFreshVids0 (bodies[idx]'hi2).1.length (glNewFwd[idx]'hi1).outerNextVid cur.venv := by
      rw [htb_venv, hpts_idx]
    have heq_vT : (mBs[idx]'hi_mbs).vT = pushTys0 (bodies[idx]'hi2).1 mCur.vT := by
      rw [hm_idx, hpts_idx]
    refine ⟨by rw [heq_v]; exact haux.1, by rw [heq_vT]; exact haux.2.1, fun iv hi hlv => ?_⟩
    have hi' : iv <
        (pushFreshVids0 (bodies[idx]'hi2).1.length
          (glNewFwd[idx]'hi1).outerNextVid cur.venv).length := heq_v ▸ hi
    have hev_el := list_getElem_eq_of_eq11 heq_v hi hi'
    obtain ⟨hsl, hvs', ht', hcanon⟩ := haux.2.2 iv hi' (by rw [← hev_el]; exact hlv)
    have hsl' : (arrGetU0 st_b.vslot ((tBs[idx]'hi_tbs).venv[iv]'hi)).toNat < σ'.length := by
      rw [hev_el]; exact hsl
    have ht'' : iv < (mBs[idx]'hi_mbs).vT.length := heq_vT ▸ ht'
    refine ⟨hsl', hvs', ht'', ?_⟩
    rw [list_getElem_eq9 σ' hsl' hsl (congrArg (fun v => (arrGetU0 st_b.vslot v).toNat) hev_el),
      list_getElem_eq_of_eq11 heq_vT ht'' ht']
    exact hcanon
  have hgl_b : GlEntriesSem0 h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
      preRes.escaped st_b (tBs[idx]'hi_tbs) (mBs[idx]'hi_mbs) (pushTup xs vs) fnIdx
      (mBs[idx]'hi_mbs).gl lsGrp := by
    rw [hm_idx]
    refine glEntriesSem0_append ?_ ?_ ?_
    · rw [clearWait_length, List.length_reverse, List.length_reverse,
        contList0_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlen_gl, hlen_gl]
    · apply glEntriesSem0_clearWait_left
      refine glEntriesSem0_makeConts_rev
        (post := fnPost0 h rs Q X s0 ra0 n nX Rf) (ns := ns) (s0 := s0) (ra0 := ra0)
        (n := n) (Rf := Rf) (esc := preRes.escaped)
        (st := st_b) (st0 := st_gp) (cur := tBs[idx]'hi_tbs)
        (vs := pushTup xs vs) (outerVs := vs) (fnIdx := fnIdx)
        (outerVenv := cur.venv) (outerVT := mCur.vT) (pLen := (bodies[idx]'hi2).1.length)
        (by rw [htb_venv, hpts_idx, pushFreshVids0_length]; exact Nat.add_comm _ _)
        (by rw [htb_venv, hpts_idx, pushFreshVids0_drop])
        (by dsimp only; rw [hpts_idx]; exact pushTys0_drop _ _)
        (pushTup_drop11 xs vs)
        (fun w hw => Nat.lt_of_lt_of_le (hvlt w hw) (by rw [hgp_nv]; exact Nat.le_add_right _ _))
        (fun v hv => (hrPref_vsl v hv).symm)
        bodies glNewFwd hlen_gl (fun j h1 h2 =>
          ⟨hgl_pts j h1 h2, htb_nxt ▸ hgl_nxt j h1, hinv.ctrl_fn ▸ hdefs _ (List.getElem_mem h1),
           (hgl_outer _ (List.getElem_mem h1)).1, (hgl_outer _ (List.getElem_mem h1)).2⟩)
    · refine glEntrySem0_pushTys0 hgl (htb_nxt ▸ hcur_nxt_gp)
        (by rw [htb_venv, hpts_idx]) (by dsimp only; rw [hpts_idx])
        (fun info hi => ⟨st.nextVid.toNat, fun w hw => by
          obtain ⟨_, _, _, _, _, hnv_o, _, _, _, _, hov_lt, _⟩ := hinfo_ok info hi
          exact Nat.lt_of_lt_of_le (hov_lt w hw) (Nat.le_trans (Nat.le_add_right _ _) hnv_o),
          fun v hv => by
            have hv' : v < st_gp.nextVid.toNat := by
              rw [hgp_nv]; exact Nat.lt_of_lt_of_le hv (Nat.le_add_right _ _)
            exact (hrPref_vsl v hv').trans (hgp_vsl v hv)⟩)
  exact hih (k1 + pPref.length) nextSc_idx preSt_idx (items[idx]'hi_items)
    (items.drop (idx + 1) ++ pw₂) seenJnz_idx st_b rPref.2 (tBs[idx]'hi_tbs)
    (tBs.drop (idx + 1) ++ w₂) (mBs[idx]'hi_mbs) (mBs.drop (idx + 1) ++ m₂)
    (UInt32.ofNat (fuel1.toNat - N_pref)) s' σ' (pushTup xs vs) lsGrp m'
    hinv_idx (by simp only [List.length_append, List.length_drop, hlen_items, hlen_tbs, hlen_pw])
    (by simp only [List.length_append, List.length_drop, hlen_mbs, hlen_tbs, hlen_mw])
    hk_lt_cur hfuel_b hns_b hinf_b (by rw [htb_nd]; exact hwp_b) hfr' hag_b hgl_b
    (by rw [htb_nd]; exact blocksContracts0_mem hc_bs _ (List.getElem_mem hi2))

private theorem blocks_closed0 {h : Host} {symName : Sym0 → Sym} {Γ : Env} {ctx : LegalCtx0}
    {fnIdx : UInt32} {fnMaxJump : Nat} {preRes : PreSt0} {nextSc nextSc' : UInt32}
    {preSt preSt' : PreSt0} {curPre pK_item : PreItem0}
    {items pw₂ : List PreItem0} {seenJnz : Bool} {st st_gp : RegaSt0} {ctrl ctrl_gp : CtrlSt0}
    {cur tK : RegaTask0} {tBs w₂ : List RegaTask0} {mCur mK : TaskMeta0}
    {mBs m₂ : List TaskMeta0} {vs : List ((ty : Ty) × Val ty)}
    {ls : List ((ts : List Ty) × Cont ts)} {rs : List Ty0} {Q : Post (ty0ListToTy rs)}
    {X : XPost} {s0 : MachineData} {ra0 : Int64} {n nX : Nat} {Rf : Mem 64 → Prop} {ns : UInt32}
    {bodies : List (List Ty0 × TFlat0)} {cont : TFlat0} {k1 : Nat} {fuel1 : UInt32}
    {σ : List (BitVec 64)} {glNewFwd : List LblInfo0}
    (hinv : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: pw₂) seenJnz st ctrl
      (cur :: w₂) (mCur :: m₂))
    (hinv1 : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc' preSt' (pK_item :: (items ++ pw₂))
      seenJnz st_gp ctrl_gp (tK :: (tBs ++ w₂)) ((mK :: mBs) ++ m₂))
    (hlen_pw : pw₂.length = w₂.length) (hlen_mw : m₂.length = w₂.length)
    (hlen_gl : glNewFwd.length = bodies.length) (hlen_items : items.length = bodies.length)
    (hlen_tbs : tBs.length = bodies.length) (hlen_mbs : mBs.length = bodies.length)
    (hfuel1 : workNodeCount0 ((tK :: (tBs ++ w₂)).map RegaTask0.node) ≤ fuel1.toNat)
    (hns_next : (regaRunAux0 fuel1 preRes.escaped st_gp ctrl_gp (tK :: (tBs ++ w₂))).1.maxSlots =
      ns)
    (hprog : (toAmd64Program symName (patchEpilogues0 (x64FrameSizeU0 ns)
      (emitFwd0 (regaRunAux0 (UInt32.ofNat (nodeCount0 cont + blocksNodeCount0 bodies))
        preRes.escaped { st_gp with revDirs := [] } ctrl_gp (tK :: tBs)).1.revDirs) [])).IsInfixAt
      (x64ScalarMach.prog h) k1)
    (hu : x64ScalarTarget.LabelsUnique h)
    (hag : SlotsAgree0 preRes.escaped preSt st curPre cur mCur.vT vs σ)
    (hgl : GlEntriesSem0 h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
      preRes.escaped st cur mCur vs fnIdx mCur.gl ls)
    (hc_bs : BlocksContracts0 h symName Γ ctx ns n nX bodies)
    (hcur_nd : cur.node = .group bodies cont)
    (hp_lt_st : ∀ v < preSt.nextVid.toNat, preSt'.defScope.getD v 0 = preSt.defScope.getD v 0)
    (hp_nv : preSt.nextVid.toNat ≤ preSt'.nextVid.toNat)
    (hitems_sc : ∀ p ∈ items, nextSc.toNat ≤ p.scope.toNat)
    (hgp_nv : st_gp.nextVid.toNat = st.nextVid.toNat + blocksParamLen0 bodies)
    (hgp_vsl : ∀ v < st.nextVid.toNat,
      arrGetU0 st_gp.vslot (UInt32.ofNat v) = arrGetU0 st.vslot (UInt32.ofNat v))
    (hcur_nxt_gp : cur.nextSlot.toNat ≤ tK.nextSlot.toNat)
    (htk_nd : tK.node = cont)
    (htbs_nd : tBs.map RegaTask0.node = bodies.map Prod.snd)
    (htbs_at : ∀ (j : Nat) (h1 : j < tBs.length) (h2 : j < glNewFwd.length)
      (h3 : j < bodies.length),
      (tBs[j]'h1).lblId = (glNewFwd[j]'h2).lbl ∧
      (tBs[j]'h1).node = (bodies[j]'h3).2 ∧
      (tBs[j]'h1).venv = pushFreshVids0 (glNewFwd[j]'h2).pts.length
        (glNewFwd[j]'h2).outerNextVid cur.venv ∧
      (tBs[j]'h1).nextSlot = tK.nextSlot ∧
      (glNewFwd[j]'h2).lbl ≠ 0)
    (hmbs_at : ∀ (j : Nat) (h1 : j < mBs.length) (h2 : j < glNewFwd.length),
      mBs[j]'h1 = TaskMeta0.mk (pushTys0 (glNewFwd[j]'h2).pts mCur.vT)
        (legalAddSigs0 bodies mCur.lT)
        (clearWait (glNewFwd[j]'h2).lbl glNewFwd.reverse ++ mCur.gl)
        (some { glNewFwd[j]'h2 with waiting := false }))
    (hmK_gl : mK.gl = glNewFwd.reverse ++ mCur.gl)
    (hgl_outer : ∀ inf ∈ glNewFwd, inf.outerVenv = cur.venv ∧ inf.outerVT = mCur.vT)
    (hgl_pts : ∀ (j : Nat) (h1 : j < glNewFwd.length) (h2 : j < bodies.length),
      (glNewFwd[j]'h1).pts = (bodies[j]'h2).1)
    (hgl_nxt : ∀ (j : Nat) (h1 : j < glNewFwd.length),
      (glNewFwd[j]'h1).nxt.toNat ≤ tK.nextSlot.toNat)
    (hdefs : ∀ inf ∈ glNewFwd,
      x64ScalarTarget.Defined h (label0ToSym symName (.loc ctrl.fnIdx inf.lbl)))
    (hih : ∀ k_nxt nextSc' preSt' curPre' pw' seenJnz' st' ctrl' cur' w' mCur' m' fuel' s' σ'
        vs' ls' mMem',
      RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc' preSt' (curPre' :: pw') seenJnz' st' ctrl'
        (cur' :: w') (mCur' :: m') →
      pw'.length = w'.length → m'.length = w'.length →
      nodeCount0 cur'.node < nodeCount0 cur.node →
      workNodeCount0 ((cur' :: w').map RegaTask0.node) ≤ fuel'.toNat →
      (regaRunAux0 fuel' preRes.escaped st' ctrl' (cur' :: w')).1.maxSlots = ns →
      (toAmd64Program symName (patchEpilogues0 (x64FrameSizeU0 ns)
        (emitFwd0 (regaRunAux0 (UInt32.ofNat (nodeCount0 cur'.node)) preRes.escaped
          { st' with revDirs := [] } ctrl' [cur']).1.revDirs) [])).IsInfixAt
        (x64ScalarMach.prog h) k_nxt →
      wp0 Γ symName rs vs' ls' Q X cur'.node mMem' →
      FnFrameInv0 ns s0 ra0 n Rf mMem' s' σ' →
      SlotsAgree0 preRes.escaped preSt' st' curPre' cur' mCur'.vT vs' σ' →
      GlEntriesSem0 h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
        preRes.escaped st' cur' mCur' vs' fnIdx mCur'.gl ls' →
      NodeContracts0 h symName Γ ctx ns n nX cur'.node →
      x64ScalarMach.Run h k_nxt s' (fnPost0 h rs Q X s0 ra0 n nX Rf)) :
    ∀ rem idx, idx + rem = bodies.length →
      let lsGrp := (contList0 h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
        preRes.escaped st_gp.vslot vs fnIdx bodies glNewFwd).reverse ++ ls
      closed0 Γ symName rs vs lsGrp Q X (bodies.drop idx)
        (makeBlockConts0 h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
          preRes.escaped st_gp.vslot vs fnIdx (bodies.drop idx) (glNewFwd.drop idx)) := by
  intro rem
  induction rem with
  | zero =>
    intro idx hsum
    have hidx : idx = bodies.length := (Nat.add_zero idx).symm.trans hsum
    subst hidx
    rw [List.drop_length, show glNewFwd.drop bodies.length = [] from by
      rw [← hlen_gl, List.drop_length]]
    dsimp only [makeBlockConts0]; rw [closed0_nil]; trivial
  | succ rem ih =>
    intro idx hsum
    have hi2 : idx < bodies.length := hsum ▸ Nat.lt_add_of_pos_right (Nat.zero_lt_succ rem)
    have hi1 : idx < glNewFwd.length := hlen_gl.symm ▸ hi2
    have hdb := List.drop_eq_getElem_cons hi2
    have hdg := List.drop_eq_getElem_cons hi1
    dsimp only
    rw [hdb, hdg]
    cases hpair : bodies[idx]'hi2 with
    | mk pts b =>
      dsimp only [makeBlockConts0]
      rw [closed0_cons]
      refine ⟨?_, ih (idx + 1) ((add_succ_comm11 idx rem).symm.trans hsum)⟩
      have h1 := block_closed_one0 hinv hinv1 hlen_pw hlen_mw hlen_gl hlen_items hlen_tbs hlen_mbs
        hfuel1 hns_next hprog hu hag hgl hc_bs hcur_nd hp_lt_st hp_nv hitems_sc hgp_nv hgp_vsl
        hcur_nxt_gp htk_nd htbs_nd htbs_at hmbs_at hmK_gl hgl_outer hgl_pts hgl_nxt hdefs hih
        hi1 hi2
      dsimp only at h1
      rw [hpair] at h1
      exact h1

theorem group_run_ok {h : Host} {symName : Sym0 → Sym} {Γ : Env} {ctx : LegalCtx0}
    {fnIdx : UInt32} {fnMaxJump : Nat} {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0}
    {curPre : PreItem0} {pw₂ : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {w₂ : List RegaTask0} {mCur : TaskMeta0} {m₂ : List TaskMeta0}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {rs : List Ty0} {Q : Post (ty0ListToTy rs)} {X : XPost}
    {s0 : MachineData} {ra0 : Int64} {n nX : Nat} {Rf : Mem 64 → Prop} {ns : UInt32}
    {bodies : List (List Ty0 × TFlat0)} {cont : TFlat0} {k : Nat} {fuel : UInt32}
    {mCurMem : Mem 64} {s : MachineData} {σ : List (BitVec 64)}
    (hnd : cur.node = .group bodies cont)
    (hfuel : workNodeCount0 ((cur :: w₂).map RegaTask0.node) ≤ fuel.toNat)
    (hns_eq : (regaRunAux0 fuel preRes.escaped st ctrl (cur :: w₂)).1.maxSlots = ns)
    (hinv : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: pw₂) seenJnz st ctrl
      (cur :: w₂) (mCur :: m₂))
    (hlen_pw : pw₂.length = w₂.length) (hlen_mw : m₂.length = w₂.length)
    (hcode : (toAmd64Program symName (patchEpilogues0 (x64FrameSizeU0 ns)
      (emitFwd0 (regaRunAux0 (UInt32.ofNat (nodeCount0 cur.node)) preRes.escaped
        { st with revDirs := [] } ctrl [cur]).1.revDirs) [])).IsInfixAt
      (x64ScalarMach.prog h) k)
    (hu : x64ScalarTarget.LabelsUnique h)
    (hwp : wp0 Γ symName rs vs ls Q X cur.node mCurMem)
    (hfr : FnFrameInv0 ns s0 ra0 n Rf mCurMem s σ)
    (hag : SlotsAgree0 preRes.escaped preSt st curPre cur mCur.vT vs σ)
    (hgl : GlEntriesSem0 h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
      preRes.escaped st cur mCur vs fnIdx mCur.gl ls)
    (hc_node : NodeContracts0 h symName Γ ctx ns n nX cur.node)
    (hih : ∀ k_nxt nextSc' preSt' curPre' pw' seenJnz' st' ctrl' cur' w' mCur' m' fuel' s' σ'
        vs' ls' mMem',
      RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc' preSt' (curPre' :: pw') seenJnz' st' ctrl'
        (cur' :: w') (mCur' :: m') →
      pw'.length = w'.length → m'.length = w'.length →
      nodeCount0 cur'.node < nodeCount0 cur.node →
      workNodeCount0 ((cur' :: w').map RegaTask0.node) ≤ fuel'.toNat →
      (regaRunAux0 fuel' preRes.escaped st' ctrl' (cur' :: w')).1.maxSlots = ns →
      (toAmd64Program symName (patchEpilogues0 (x64FrameSizeU0 ns)
        (emitFwd0 (regaRunAux0 (UInt32.ofNat (nodeCount0 cur'.node)) preRes.escaped
          { st' with revDirs := [] } ctrl' [cur']).1.revDirs) [])).IsInfixAt
        (x64ScalarMach.prog h) k_nxt →
      wp0 Γ symName rs vs' ls' Q X cur'.node mMem' →
      FnFrameInv0 ns s0 ra0 n Rf mMem' s' σ' →
      SlotsAgree0 preRes.escaped preSt' st' curPre' cur' mCur'.vT vs' σ' →
      GlEntriesSem0 h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
        preRes.escaped st' cur' mCur' vs' fnIdx mCur'.gl ls' →
      NodeContracts0 h symName Γ ctx ns n nX cur'.node →
      x64ScalarMach.Run h k_nxt s' (fnPost0 h rs Q X s0 ra0 n nX Rf)) :
    x64ScalarMach.Run h k s (fnPost0 h rs Q X s0 ra0 n nX Rf) := by
  have hcur_ok := hinv.items_ok 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  dsimp only [List.getElem_cons_zero] at hcur_ok
  obtain ⟨hpn, _, hvlen, hvlt, _, _, _, hwf, hfit, _, hpool, hnxt_le, hinfo_ok, _⟩ := hcur_ok
  rw [hnd] at hc_node; dsimp only [NodeContracts0] at hc_node
  obtain ⟨hc_bs, hc_k⟩ := hc_node
  obtain ⟨glNewFwd, hinv1, hls_st, hls_ctrl, hls_work, hlen_gl, hgp_nv, hgp_vsl,
    hgl_outer, hgl_at⟩ := regaStep0_group hinv hnd
  have hnc_bd := nodeCount0_head_lt_2p31 hinv
  have hnc_bd32 : nodeCount0 cur.node < 2 ^ 32 := lt32_of_lt31_11 hnc_bd
  have hnc_eq : nodeCount0 cur.node = 1 + blocksNodeCount0 bodies + nodeCount0 cont := by
    rw [hnd]; dsimp only [nodeCount0]
  have hnc_bodies_lt : 1 + blocksNodeCount0 bodies + nodeCount0 cont < 2 ^ 31 := hnc_eq ▸ hnc_bd
  have hkb_lt32 : nodeCount0 cont + blocksNodeCount0 bodies < 2 ^ 32 :=
    lt32_of_one_add_comm11 hnc_bodies_lt
  have hfuel_pos : 0 < fuel.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_pos_left (nodeCount0_pos cur.node) _) hfuel
  have hfuel1 : workNodeCount0 ((regaStep0 preRes.escaped cur (regaPrependLbl0 cur st ctrl) ctrl
      w₂).work.map RegaTask0.node) ≤ (fuel - 1).toNat := by
    have hcnt := regaWorkNodeCount0_children preRes.escaped cur
      (regaPrependLbl0 cur st ctrl) ctrl w₂
    exact (u32_sub1_toNat7 hfuel_pos).symm ▸ Nat.le_sub_of_add_le (hcnt.symm ▸ hfuel)
  have hns_next : (regaRunAux0 (fuel - 1) preRes.escaped
      (regaStep0 preRes.escaped cur (regaPrependLbl0 cur st ctrl) ctrl w₂).st
      (regaStep0 preRes.escaped cur (regaPrependLbl0 cur st ctrl) ctrl w₂).ctrl
      (regaStep0 preRes.escaped cur (regaPrependLbl0 cur st ctrl) ctrl w₂).work).1.maxSlots =
      ns := by
    have hd := regaRunAux0_step_once (fuel := fuel) (esc := preRes.escaped) (st := st)
      (ctrl := ctrl) (cur := cur) (rest := w₂) hfuel_pos
    dsimp only at hd; rwa [← hd]
  let st0 := regaPrependLbl0 cur st ctrl
  let st0Clean := regaPrependLbl0 cur { st with revDirs := [] } ctrl
  let gp := regaPrepGroup0 bodies cur.venv
    (GroupPrepOut0.mk cur.lenv st0 ctrl cur.freeSlots cur.nextSlot [])
  let gpC := regaPrepGroup0 bodies cur.venv
    (GroupPrepOut0.mk cur.lenv st0Clean ctrl cur.freeSlots cur.nextSlot [])
  have hst0_eqs := regaPrependLbl0_fields11 cur st ctrl
  have hst0C_eqs := regaPrependLbl0_fields11 cur { st with revDirs := [] } ctrl
  have hgpC_eq := regaPrepGroup0_clean_eq bodies cur.venv
    (GroupPrepOut0.mk cur.lenv st0Clean ctrl cur.freeSlots cur.nextSlot [])
    (GroupPrepOut0.mk cur.lenv st0 ctrl cur.freeSlots cur.nextSlot [])
    rfl rfl rfl rfl rfl (hst0C_eqs.1.trans hst0_eqs.1.symm)
    (hst0C_eqs.2.1.trans hst0_eqs.2.1.symm) (hst0C_eqs.2.2.1.trans hst0_eqs.2.2.1.symm)
    (hst0C_eqs.2.2.2.trans hst0_eqs.2.2.2.symm)
  dsimp only at hgpC_eq
  let lT' := legalAddSigs0 bodies mCur.lT
  let tK := RegaTask0.mk 0 cont cur.venv gp.lenv gp.free gp.nxt
  let tBs := blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies
  let mK := TaskMeta0.mk mCur.vT lT' (glNewFwd.reverse ++ mCur.gl) none
  let mBs := groupBlockMetas0 mCur.vT lT' glNewFwd.reverse mCur.gl glNewFwd
  have hgtasks : (regaGroupTasks0 gp.metas gp.lenv gp.free gp.nxt).reverse = tBs := by
    have heq := hls_work
    dsimp only [regaStep0] at heq; rw [hnd] at heq
    dsimp only [stepGroupFinish0, stepGroupPrep0, groupEnqCont0] at heq
    rw [regaEnqueueGroup0_eq] at heq
    change RegaTask0.mk 0 cont cur.venv gp.lenv gp.free gp.nxt ::
        ((regaGroupTasks0 gp.metas gp.lenv gp.free gp.nxt).reverse ++ w₂) =
      tK :: (tBs ++ w₂) at heq
    exact List.append_cancel_right (List.cons.inj heq).2
  have hlsC_eq : (regaStep0 preRes.escaped cur st0Clean ctrl []).st = gpC.st ∧
      (regaStep0 preRes.escaped cur st0Clean ctrl []).ctrl = gp.ctrl ∧
      (regaStep0 preRes.escaped cur st0Clean ctrl []).work = tK :: tBs := by
    dsimp only [regaStep0]; rw [hnd]
    dsimp only [stepGroupFinish0, stepGroupPrep0, groupEnqCont0]
    change gpC.st = gpC.st ∧ gpC.ctrl = gp.ctrl ∧
      RegaTask0.mk 0 cont cur.venv gpC.lenv gpC.free gpC.nxt ::
        regaEnqueueGroup0 gpC.metas gpC.lenv gpC.free gpC.nxt [] = tK :: tBs
    rw [regaEnqueueGroup0_eq, List.append_nil, hgpC_eq.1, hgpC_eq.2.1, hgpC_eq.2.2.1,
      hgpC_eq.2.2.2.1, hgpC_eq.2.2.2.2.1, hgtasks]
    exact ⟨rfl, rfl, rfl⟩
  have hr_pos_f : 0 < (UInt32.ofNat (nodeCount0 cur.node)).toNat := by
    rw [u32_ofNat_toNat_lt10 hnc_bd32]; exact nodeCount0_pos cur.node
  have hr_sub : UInt32.ofNat (nodeCount0 cur.node) - 1 =
      UInt32.ofNat (nodeCount0 cont + blocksNodeCount0 bodies) := by
    apply u32_ext7
    rw [u32_sub1_toNat7 hr_pos_f, u32_ofNat_toNat_lt10 hnc_bd32, u32_ofNat_toNat_lt10 hkb_lt32,
      hnc_eq, Nat.add_assoc, Nat.add_comm 1, Nat.add_sub_cancel, Nat.add_comm]
  have hstep1 := regaRunAux0_step_once (fuel := UInt32.ofNat (nodeCount0 cur.node))
    (esc := preRes.escaped) (st := { st with revDirs := [] }) (ctrl := ctrl)
    (cur := cur) (rest := []) hr_pos_f
  dsimp only at hstep1
  rw [hlsC_eq.1, hlsC_eq.2.1, hlsC_eq.2.2, hr_sub] at hstep1
  have hrev_all := regaRunAux0_revDirs_append
    (UInt32.ofNat (nodeCount0 cont + blocksNodeCount0 bodies)) preRes.escaped gpC.st gp.ctrl
    (tK :: tBs)
  have hclean_run : regaRunAux0 (UInt32.ofNat (nodeCount0 cont + blocksNodeCount0 bodies))
      preRes.escaped { gpC.st with revDirs := [] } gp.ctrl (tK :: tBs) =
      regaRunAux0 (UInt32.ofNat (nodeCount0 cont + blocksNodeCount0 bodies))
      preRes.escaped { gp.st with revDirs := [] } gp.ctrl (tK :: tBs) := by
    rw [hgpC_eq.2.2.2.2.2.2.2.2.2]
  have hgpC_rev : gpC.st.revDirs = st0Clean.revDirs := regaPrepGroup0_revDirs11 bodies cur.venv _
  rw [hclean_run, hgpC_rev] at hrev_all
  have hstep_rev :
      (regaRunAux0 (UInt32.ofNat (nodeCount0 cur.node)) preRes.escaped
        { st with revDirs := [] } ctrl [cur]).1.revDirs =
      (regaRunAux0 (UInt32.ofNat (nodeCount0 cont + blocksNodeCount0 bodies))
        preRes.escaped { gp.st with revDirs := [] } gp.ctrl (tK :: tBs)).1.revDirs ++
        st0Clean.revDirs := by rw [hstep1, hrev_all]
  rw [hstep_rev, emitFwd0_append, patchEpilogues0_append, toAmd64Program_append] at hcode
  refine regaPrependLbl0_run cur st ctrl (x64FrameSizeU0 ns) _ s
    (fnPost0 h rs Q X s0 ra0 n nX Rf) hu hcode fun _ hprog => ?_
  let k1 := k + (if cur.lblId = 0 then 0 else 1)
  have hpn_g : curPre.node = .group bodies cont := hpn.trans hnd
  have hfit_bs : blocksSigLensFitU32 bodies = true := by
    rw [hnd] at hfit; dsimp only [TFlat0.sigLensFitU32] at hfit
    exact (Bool.and_eq_true _ _ |>.mp hfit).1
  have hnv_b : preSt.nextVid.toNat + blocksParamLen0 bodies < 2 ^ 32 := by
    have hnb := hinv.pre_inv.nextVid_bound
    have hpl := blocksParamLen0_le_binderCount0 bodies
    rw [List.map_cons, hpn_g] at hnb; dsimp only [workBinderCount0, binderCount0] at hnb
    exact lt32_of_lt31_11 (add_le_lt11 hpl (add_add_lt_left11 (add_add_lt_left11 hnb)))
  have hsc_b : nextSc.toNat + bodies.length < 2 ^ 32 := by
    have hns := hinv.pre_inv.nextSc_bound.1
    rw [List.length_cons, List.map_cons, hpn_g] at hns
    dsimp only [workNodeCount0, nodeCount0] at hns
    exact sc_grp_ub11 (blocksNodeCount0_ge_len bodies) (nodeCount0_pos cont)
      (workPreNodeCount0_ge_len pw₂) hns
  have hpre_spec := prePushGroup0_spec curPre.venv bodies preSt nextSc [] hfit_bs hnv_b hsc_b
    hinv.pre_inv.defScope_sz hinv.pre_inv.uses_sz hinv.pre_inv.escaped_sz
  dsimp only at hpre_spec
  let pOut := prePushGroup0 bodies curPre.venv (PreOut0.mk preSt nextSc [])
  let items := preBlockItems0 curPre.venv preSt.nextVid nextSc bodies
  let pK_item := PreItem0.mk cont curPre.venv pOut.nextScope
  have hout_eq : preStepPush0 curPre (preNoteNode0 curPre.scope curPre.venv curPre.node preSt)
      nextSc pw₂ = PreOut0.mk pOut.st (pOut.nextScope + 1) (pK_item :: (items ++ pw₂)) := by
    rw [preStepPush0_group_eq11 hpn_g preSt nextSc pw₂]
    dsimp only [pOut, items, pK_item]
    rw [hpre_spec.1, List.append_nil, List.reverse_reverse]
  rw [hout_eq, hls_st, hls_ctrl, hls_work] at hinv1
  rw [hls_st] at hgp_vsl
  rw [hls_work] at hfuel1
  rw [hls_st, hls_ctrl, hls_work] at hns_next
  have hlen_items : items.length = bodies.length := (preBlockItems0_counts ..).1
  have hlen_tbs : tBs.length = bodies.length := blockTasksFwd0_len _ _ _ _ _ _ hlen_gl
  have hlen_mbs : mBs.length = bodies.length :=
    (groupBlockMetas0_length mCur.vT lT' glNewFwd.reverse mCur.gl glNewFwd).trans hlen_gl
  have htk_nd : tK.node = cont := rfl
  have htbs_nd : tBs.map RegaTask0.node = bodies.map Prod.snd :=
    blockTasksFwd0_map_node _ _ _ _ _ _ hlen_gl
  have hk0_meta := hinv1.items_ok 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    (List.cons_append ▸ Nat.zero_lt_succ _)
  dsimp only [List.cons_append, List.getElem_cons_zero] at hk0_meta
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hk0_info, _⟩ := hk0_meta
  have htbs_at : ∀ (j : Nat) (h1 : j < tBs.length) (h2 : j < glNewFwd.length)
      (h3 : j < bodies.length),
      (tBs[j]'h1).lblId = (glNewFwd[j]'h2).lbl ∧
      (tBs[j]'h1).node = (bodies[j]'h3).2 ∧
      (tBs[j]'h1).venv = pushFreshVids0 (glNewFwd[j]'h2).pts.length
        (glNewFwd[j]'h2).outerNextVid cur.venv ∧
      (tBs[j]'h1).nextSlot = tK.nextSlot ∧
      (glNewFwd[j]'h2).lbl ≠ 0 := by
    intro j h1 h2 h3
    have hgt := blockTasksFwd0_getElem cur.venv gp.lenv gp.free gp.nxt hlen_gl h1 h2 h3
    have hinf_mem : glNewFwd[j]'h2 ∈ mK.gl :=
      List.mem_append_left _ (List.mem_reverse.mpr (List.getElem_mem h2))
    have hlbl_pos := (hk0_info _ hinf_mem).1
    refine ⟨by rw [hgt], by rw [hgt], by rw [hgt], by rw [hgt],
      fun hz => Nat.not_le_of_gt Nat.zero_lt_one (by rw [hz] at hlbl_pos; exact hlbl_pos)⟩
  have hdefs : ∀ inf ∈ glNewFwd,
      x64ScalarTarget.Defined h (label0ToSym symName (.loc ctrl.fnIdx inf.lbl)) := by
    intro inf hinf
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hinf
    exact block_defined_one0 hinv1 hlen_gl hlen_items hlen_tbs hlen_mbs hfuel1
      htk_nd htbs_nd (fun i h1 h2 => ⟨(htbs_at i h1 h2 (hlen_gl ▸ h2)).1,
        (htbs_at i h1 h2 (hlen_gl ▸ h2)).2.2.2.2⟩)
      hinv.ctrl_fn hnc_bodies_lt hprog hj
  have hitems_sc : ∀ p ∈ items, nextSc.toNat ≤ p.scope.toNat :=
    preBlockItems0_scope_ge curPre.venv bodies preSt.nextVid nextSc hsc_b
  have hcur_nxt_gp : cur.nextSlot.toNat ≤ tK.nextSlot.toNat := by
    rw [hinv.st_nv] at hnxt_le
    exact regaPrepGroup0_nxt_le bodies cur.venv
      (GroupPrepOut0.mk cur.lenv st0 ctrl cur.freeSlots cur.nextSlot [])
      (Nat.lt_of_le_of_lt (Nat.add_le_add_right hnxt_le _) hnv_b)
  have hmbs_at : ∀ (j : Nat) (h1 : j < mBs.length) (h2 : j < glNewFwd.length),
      mBs[j]'h1 = TaskMeta0.mk (pushTys0 (glNewFwd[j]'h2).pts mCur.vT)
        (legalAddSigs0 bodies mCur.lT)
        (clearWait (glNewFwd[j]'h2).lbl glNewFwd.reverse ++ mCur.gl)
        (some { glNewFwd[j]'h2 with waiting := false }) :=
    fun j h1 h2 => groupBlockMetas0_getElem mCur.vT lT' glNewFwd.reverse mCur.gl h1 h2
  have hgl_nxt : ∀ (j : Nat) (h1 : j < glNewFwd.length),
      (glNewFwd[j]'h1).nxt.toNat ≤ tK.nextSlot.toNat := by
    intro j h1
    have hj_items : j < items.length := hlen_items.symm ▸ hlen_gl ▸ h1
    have hj_tbs : j < tBs.length := hlen_tbs.symm ▸ hlen_gl ▸ h1
    have hj_mbs : j < mBs.length := hlen_mbs.symm ▸ hlen_gl ▸ h1
    have htb_j_ok := hinv1.items_ok (j + 1)
      (Nat.succ_lt_succ (List.length_append ▸ Nat.lt_of_lt_of_le hj_items (Nat.le_add_right _ _)))
      (Nat.succ_lt_succ (List.length_append ▸ Nat.lt_of_lt_of_le hj_tbs (Nat.le_add_right _ _)))
      (List.cons_append ▸ Nat.succ_lt_succ
        (List.length_append ▸ Nat.lt_of_lt_of_le hj_mbs (Nat.le_add_right _ _)))
    change TaskMetaOk0 ctx (preRes.nextVid.toNat + fnMaxJump) preRes.escaped pOut.st gp.st
      gp.ctrl ((items ++ pw₂)[j]'_) ((tBs ++ w₂)[j]'_) ((mBs ++ m₂)[j]'_) at htb_j_ok
    rw [List.getElem_append_left hj_items, List.getElem_append_left hj_tbs,
      List.getElem_append_left hj_mbs] at htb_j_ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hj_ent, _⟩ := htb_j_ok
    rw [hmbs_at j hj_mbs h1] at hj_ent
    exact (htbs_at j hj_tbs h1 (hlen_gl ▸ h1)).2.2.2.1 ▸ hj_ent.2.2.2.2.2
  have hclosed := blocks_closed0 hinv hinv1 hlen_pw hlen_mw hlen_gl hlen_items hlen_tbs hlen_mbs
    hfuel1 hns_next hprog hu hag hgl hc_bs hnd hpre_spec.2.2.2.2.2.2.1
    (by rw [hpre_spec.2.2.1]; exact Nat.le_add_right _ _) hitems_sc hgp_nv hgp_vsl
    hcur_nxt_gp htk_nd htbs_nd htbs_at hmbs_at rfl hgl_outer
    (fun j h1 h2 => (hgl_at j h1 h2).1) hgl_nxt hdefs hih bodies.length 0 (Nat.zero_add _)
  rw [List.drop_zero, List.drop_zero, ← pushConts0_eq_contList_rev_append h symName
    (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf preRes.escaped gp.st.vslot vs fnIdx bodies
    glNewFwd ls hlen_gl] at hclosed
  let Js := makeBlockConts0 h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
    preRes.escaped gp.st.vslot vs fnIdx bodies glNewFwd
  rw [hnd, wp0_group] at hwp
  have hwp_k := hwp Js hclosed
  rw [pushConts0_eq_contList_rev_append h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
    preRes.escaped gp.st.vslot vs fnIdx bodies glNewFwd ls hlen_gl] at hwp_k
  let gpCl : RegaSt0 := { gp.st with revDirs := [] }
  have hgp_cl_rd : gpCl.revDirs = [] := rfl
  have hsplit_k := regaRunAux0_split2_revDirs preRes.escaped gpCl gp.ctrl
    [tK] tBs (nodeCount0 cont) (blocksNodeCount0 bodies)
    (nodeCount0 cont + blocksNodeCount0 bodies)
    (by rw [List.map_singleton]; dsimp only [workNodeCount0, tK]; exact Nat.add_zero _)
    (by rw [htbs_nd, workNodeCount0_map_snd]) rfl hkb_lt32
  dsimp only at hsplit_k
  change (regaRunAux0 (UInt32.ofNat (nodeCount0 cont + blocksNodeCount0 bodies)) preRes.escaped
      { gp.st with revDirs := [] } gp.ctrl (tK :: tBs)).1.revDirs =
    _ ++ (_ ++ gpCl.revDirs) at hsplit_k
  rw [hgp_cl_rd, List.append_nil] at hsplit_k
  have hprog_k := hprog
  rw [hsplit_k, emitFwd0_append, patchEpilogues0_append, toAmd64Program_append] at hprog_k
  have hinf_k : (toAmd64Program symName (patchEpilogues0 (x64FrameSizeU0 ns)
      (emitFwd0 (regaRunAux0 (UInt32.ofNat (nodeCount0 tK.node)) preRes.escaped
        { gp.st with revDirs := [] } gp.ctrl [tK]).1.revDirs) [])).IsInfixAt
      (x64ScalarMach.prog h) k1 := hprog_k.append.1
  have hag_k : SlotsAgree0 preRes.escaped pOut.st gp.st pK_item tK mK.vT vs σ := by
    refine ⟨hag.1, hag.2.1, fun iv hi hlv => ?_⟩
    have hvid_lt : (tK.venv[iv]'hi).toNat < st.nextVid.toNat := hvlt _ (List.getElem_mem hi)
    have hesc_1 : preRes.escaped.getD (tK.venv[iv]'hi).toNat 0 = 1 := by
      rcases hlv with ⟨hes, _⟩ | ⟨_, hsc_v, _⟩
      · exact hes
      · exfalso
        have hvp_lt : (tK.venv[iv]'hi).toNat < preSt.nextVid.toNat := hinv.st_nv ▸ hvid_lt
        rw [hpre_spec.2.2.2.2.2.2.1 _ hvp_lt] at hsc_v
        dsimp only [pK_item] at hsc_v
        rw [hpre_spec.2.1] at hsc_v
        exact Nat.ne_of_lt
          (Nat.lt_of_lt_of_le (hinv.pre_inv.defScope_lt _ hvp_lt) (Nat.le_add_right _ _)) hsc_v.symm
    obtain ⟨hsl, hvs', ht', hcanon⟩ :=
      hag.2.2 iv hi (Or.inl ⟨hesc_1, by rw [UInt32.ofNat_toNat]; exact List.getElem_mem hi⟩)
    have hv_eq := hgp_vsl _ hvid_lt
    rw [UInt32.ofNat_toNat] at hv_eq
    dsimp only [tK] at hv_eq ⊢; rw [hv_eq]
    exact ⟨hsl, hvs', ht', hcanon⟩
  have hgl_k : GlEntriesSem0 h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
      preRes.escaped gp.st tK mK vs fnIdx mK.gl
      ((contList0 h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
        preRes.escaped gp.st.vslot vs fnIdx bodies glNewFwd).reverse ++ ls) := by
    dsimp only [mK]
    refine glEntriesSem0_append ?_ ?_ ?_
    · rw [List.length_reverse, List.length_reverse,
        contList0_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlen_gl, hlen_gl]
    · refine glEntriesSem0_makeConts_rev
        (st := gp.st) (st0 := gp.st) (cur := tK) (mCur := mK)
        (vs := vs) (outerVs := vs) (fnIdx := fnIdx)
        (outerVenv := cur.venv) (outerVT := mCur.vT) (pLen := 0)
        (Nat.zero_add _) List.drop_zero List.drop_zero List.drop_zero
        (fun w hw => Nat.lt_of_lt_of_le (hvlt w hw) (by rw [hgp_nv]; exact Nat.le_add_right _ _))
        (fun _ _ => rfl) bodies glNewFwd hlen_gl (fun j h1 h2 =>
          ⟨(hgl_at j h1 h2).1, hgl_nxt j h1, hinv.ctrl_fn ▸ hdefs _ (List.getElem_mem h1),
           (hgl_outer _ (List.getElem_mem h1)).1, (hgl_outer _ (List.getElem_mem h1)).2⟩)
    · exact glEntrySem0_eq_vslot_nextSlot hgl hcur_nxt_gp rfl rfl fun info hi =>
        ⟨st.nextVid.toNat, fun w hw => by
          obtain ⟨_, _, _, _, _, hnv_o, _, _, _, _, hov_lt, _⟩ := hinfo_ok info hi
          exact Nat.lt_of_lt_of_le (hov_lt w hw) (Nat.le_trans (Nat.le_add_right _ _) hnv_o),
          fun v hv => hgp_vsl v hv⟩
  exact hih k1 (pOut.nextScope + 1) pOut.st pK_item (items ++ pw₂) seenJnz gp.st gp.ctrl tK
    (tBs ++ w₂) mK (mBs ++ m₂) (fuel - 1) s σ vs
    ((contList0 h symName (fnPost0 h rs Q X s0 ra0 n nX Rf) ns s0 ra0 n Rf
      preRes.escaped gp.st.vslot vs fnIdx bodies glNewFwd).reverse ++ ls)
    mCurMem hinv1
    (by simp only [List.length_append, hlen_items, hlen_tbs, hlen_pw])
    (by simp only [List.length_append, hlen_mbs, hlen_tbs, hlen_mw])
    (by dsimp only [tK]; rw [hnc_eq]
        exact Nat.lt_add_of_pos_left (Nat.add_pos_left Nat.zero_lt_one _))
    hfuel1 hns_next hinf_k hwp_k hfr hag_k hgl_k hc_k

end LeanQbe.T.Bootstrap0
