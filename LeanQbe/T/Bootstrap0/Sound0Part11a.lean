module

public import LeanQbe.T.Bootstrap0.Sound0Part10
import LeanQbe.T.TargetLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes

/-!
# Bootstrap Stage B (`Sound0Part11a`): Straight-Line `Rega0` Runners

Proves machine-level `x64ScalarMach.Run` preservation for straight-line instructions in `Rega0`:
1. Leading-label, `defScope` prefix-preservation, and call stack-region reconstruction helpers.
2. Straight-line runners (`let1_run_ok`, `umulw_run_ok`, `load_run_ok`, `store_run_ok`,
   `call_run_ok`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Bootstrap0

open LeanQbe.T
open LeanQbe.T.Amd64
open Kraken.X64
open Std Std.ExtHashMap

/-! ## 0. Compact Arithmetic & Separation-Logic Helpers -/

private theorem lt32_of_lt31_11a {n : Nat} (h : n < 2 ^ 31) : n < 2 ^ 32 :=
  Nat.lt_trans h (by decide)

private theorem add_lt_left11a {a b c : Nat} (h : a + b < c) : a < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_right a b) h

private theorem add_le_lt11a {a b c d : Nat} (h1 : b ≤ c) (h2 : a + c < d) : a + b < d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left h1 a) h2

private theorem add_add_lt_left11a {a b c d : Nat} (h : a + (b + c) < d) : a + b < d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right b c) a) h

private theorem add_succ_eq_succ_add11a (a b : Nat) : a + (b + 1) = (a + 1) + b := by
  rw [Nat.add_comm b 1, ← Nat.add_assoc]

private theorem sub1_le_sub1_11a {a b c : Nat} (h1 : a + 1 = b) (h2 : b ≤ c) : a ≤ c - 1 := by
  rw [← h1] at h2; exact Nat.le_sub_of_add_le h2

private theorem sc_grp_ub11a {s bl b k r len : Nat} (hb : bl ≤ b) (hk : 1 ≤ k) (hr : len ≤ r)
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
  exact lt32_of_lt31_11a (Nat.lt_of_add_lt_add_right (Nat.lt_of_le_of_lt h2 h))

private theorem sep_load_frame11a {m : Mem 64} {A B C D E : Mem 64 → Prop}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ E)) m :=
  sep_cast h (by ac_rfl)

private theorem sep_store_frame11a {m : Mem 64} {A B C D E : Mem 64 → Prop}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ E)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E) m :=
  sep_cast h (by ac_rfl)

private theorem sep_call_pre11a {m : Mem 64} {A B C D E F G : Mem 64 → Prop}
    (h : (A ⋆ B ⋆ C ⋆ (D ⋆ (E ⋆ F)) ⋆ G) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ F ⋆ G)) m :=
  sep_cast h (by ac_rfl)

private theorem sep_call_entry11a {m : Mem 64} {A B C D E F G : Mem 64 → Prop}
    (h : (D ⋆ (B ⋆ A ⋆ C ⋆ E ⋆ F ⋆ G)) m) : (A ⋆ (E ⋆ D) ⋆ ((C ⋆ B ⋆ F) ⋆ G)) m :=
  sep_cast h (by ac_rfl)

private theorem sep_call_exit1_11a {m : Mem 64} {A B C D E F : Mem 64 → Prop}
    (h : (A ⋆ D ⋆ ((C ⋆ B ⋆ E) ⋆ F)) m) : (A ⋆ B ⋆ C ⋆ (D ⋆ E) ⋆ F) m :=
  sep_cast h (by ac_rfl)

private theorem sep_call_err11a {m : Mem 64} {A B C D E : Mem 64 → Prop}
    (h : (A ⋆ B ⋆ C ⋆ (D ⋆ E)) m) : (A ⋆ B ⋆ (C ⋆ D) ⋆ E) m :=
  sep_cast h (by ac_rfl)

/-! ## 1. Leading-Label, `defScope` Prefix-Preservation, & Frame-Reconstruction Helpers -/

theorem nodeCount0_head_lt_2p31 {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {preWork : List PreItem0}
    {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0} {cur : RegaTask0} {rest : List RegaTask0}
    {metas : List TaskMeta0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt preWork seenJnz st ctrl
      (cur :: rest) metas) :
    nodeCount0 cur.node < 2 ^ 31 :=
  Nat.lt_trans (add_lt_left11a h.ctrl_nl.2.2) (by decide)

theorem bindBlockParams0_revDirs11 :
    ∀ (pts : List Ty0) (venv : List UInt32) (st : RegaSt0) (free : List UInt32) (nxt : UInt32),
      (bindBlockParams0 pts venv st free nxt).st.revDirs = st.revDirs := by
  intro pts
  induction pts with
  | nil => intro _ _ _ _; rfl
  | cons _ _ ih =>
    intro venv st free nxt
    dsimp only [bindBlockParams0, bindOneBlockSlot0]
    exact ih (st.nextVid :: venv) _ _ _

private theorem regaStep0_revDirs_suffix (esc : Array Nat) (cur : RegaTask0) (st : RegaSt0)
    (ctrl : CtrlSt0) (rest : List RegaTask0) :
    ∃ pfx, (regaStep0 esc cur st ctrl rest).st.revDirs = pfx ++ st.revDirs := by
  have hgp : ∀ (bs : List (List Ty0 × TFlat0)) (venv : List UInt32) (gp : GroupPrepOut0),
      (regaPrepGroup0 bs venv gp).st.revDirs = gp.st.revDirs := by
    intro bs
    induction bs with
    | nil => intro _ _; rfl
    | cons p restB ih =>
      intro venv gp; rcases p with ⟨pts, b⟩
      dsimp only [regaPrepGroup0, prepOneBlock0, prepOneBind0, prepFinishBlock0]
      rw [ih]; exact bindBlockParams0_revDirs11 pts venv gp.st gp.free gp.nxt
  have hlin_sfx : ∃ pfx, (stepLinear0 esc cur st ctrl rest).st.revDirs = pfx ++ st.revDirs := by
    dsimp only [stepLinear0, stepLinBindPush0, linBindPush0, relAndUpdateSt0]
    let rr := relNodeArgs0 esc st.vslot cur.venv cur.node (RelRes0.mk st.remUses cur.freeSlots)
    let bl0 := BindListOut0.mk cur.venv
      (RegaSt0.mk st.nextVid st.maxSlots st.vslot rr.remUses (emitLinNode0 cur st))
      rr.free cur.nextSlot
    have hbr := bindRetsN0_revDirs esc (linCnt0 cur.node).toNat (linCnt0 cur.node) 0 bl0 rfl
    have hd := (emitLinNode0_acc cur st).1
    refine ⟨(bindRetsN0 esc (linCnt0 cur.node) 0
        { bl0 with st := { bl0.st with revDirs := [] } }).st.revDirs ++
      emitLinNode0 cur { st with revDirs := [] }, ?_⟩
    dsimp only [bl0] at hbr ⊢
    rw [hbr.2.2.2.1, hd, ← List.append_assoc]
  cases hnd : cur.node with
  | jnz c t e =>
    dsimp only [regaStep0]; rw [hnd]
    dsimp only [stepJnzPush0, jnzBuildSt0, jnzWrapRes0]
    exact ⟨_, (jnzPrep0_revDirs esc c cur st ctrl).1⟩
  | group bodies k =>
    dsimp only [regaStep0]; rw [hnd]
    dsimp only [stepGroupFinish0, stepGroupPrep0]
    exact ⟨[], hgp bodies cur.venv _⟩
  | let1 _ _ _ | let2Umulw64 _ _ _ | load _ _ _ | store _ _ _ _ | call _ _ _ _ _ =>
    dsimp only [regaStep0]; rw [hnd]; exact hlin_sfx
  | tailCall fnSym as args | exit fnSym as args =>
    dsimp only [regaStep0, regaStepCtrl0]; rw [hnd]; dsimp only [stepTail0]
    rw [show ∀ xs : List Dir0, pushDImm0 1 .rsp 0 xs = .spAdd false 0 :: xs from fun _ => rfl,
      (loadRegArgs0_acc _ as args 0 st.revDirs).1]
    simp only [← List.cons_append]; exact ⟨_, rfl⟩
  | ret vs =>
    dsimp only [regaStep0, regaStepCtrl0]; rw [hnd]; dsimp only [stepRet0]
    rw [show ∀ xs : List Dir0, pushDImm0 1 .rsp 0 xs = .spAdd false 0 :: xs from fun _ => rfl,
      (loadRegArgs0_acc _ [] vs 0 st.revDirs).1]
    simp only [← List.cons_append]; exact ⟨_, rfl⟩
  | jump j args =>
    dsimp only [regaStep0, regaStepCtrl0]; rw [hnd]; dsimp only
    exact ⟨_, congrArg RegaSt0.revDirs (emitJump0_revDirs j args cur st ctrl).1⟩
  | hlt =>
    dsimp only [regaStep0, regaStepCtrl0]; rw [hnd]; exact ⟨[], rfl⟩

theorem regaRunAux0_leading_label {symName : Sym0 → Sym} (fSz : UInt64) (esc : Array Nat)
    (st : RegaSt0) (ctrl : CtrlSt0) (cur : RegaTask0) (rest : List RegaTask0) (fuel : UInt32)
    (hf : 0 < fuel.toNat) (hlbl : cur.lblId ≠ 0) :
    (toAmd64Program symName (patchEpilogues0 fSz
      (emitFwd0 (regaRunAux0 fuel esc { st with revDirs := [] } ctrl
        (cur :: rest)).1.revDirs) []))[0]? =
      some (x64Frame.label (label0ToSym symName (.loc ctrl.fnIdx cur.lblId))) := by
  have hd := regaRunAux0_step_once (fuel := fuel) (esc := esc)
    (st := { st with revDirs := [] }) (ctrl := ctrl) (cur := cur) (rest := rest) hf
  dsimp only at hd
  let st0 := regaPrependLbl0 cur { st with revDirs := [] } ctrl
  let ls := regaStep0 esc cur st0 ctrl rest
  have hr := regaRunAux0_revDirs_append (fuel - 1) esc ls.st ls.ctrl ls.work
  obtain ⟨pfx, hpfx⟩ := regaStep0_revDirs_suffix esc cur st0 ctrl rest
  have hst0_dirs : st0.revDirs = [.label (.loc ctrl.fnIdx cur.lblId)] := by
    dsimp only [st0]; rw [regaPrependLbl0_dirs_eq]; simp [hlbl]
  rw [hd, hr]
  change (toAmd64Program symName (patchEpilogues0 fSz
    (emitFwd0 (_ ++ ls.st.revDirs)) []))[0]? = _
  rw [hpfx, hst0_dirs, ← List.append_assoc, emitFwd0_append, emitFwd0_append,
    patchEpilogues0_append, patchEpilogues0_append, toAmd64Program_append,
    toAmd64Program_append]
  have hlead : toAmd64Program symName
      (patchEpilogues0 fSz (emitFwd0 [.label (.loc ctrl.fnIdx cur.lblId)]) []) =
      [x64Frame.label (label0ToSym symName (.loc ctrl.fnIdx cur.lblId))] := by
    rw [emitFwd0, List.reverse_singleton, patchEpilogues0_eq]; rfl
  rw [hlead]; rfl

theorem preNoteNode0_defScope (scope : UInt32) (venv : List UInt32) (node : TFlat0)
    (st : PreSt0) :
    (preNoteNode0 scope venv node st).defScope = st.defScope ∧
    (preNoteNode0 scope venv node st).nextVid = st.nextVid := by
  have harg : ∀ (s0 : PreSt0) (a : Arg0),
      (preNoteArg0 scope venv s0 a).defScope = s0.defScope ∧
      (preNoteArg0 scope venv s0 a).nextVid = s0.nextVid := fun s0 a => by
    cases a with
    | var _ => dsimp only [preNoteArg0]; split <;> exact ⟨rfl, rfl⟩
    | immBool _ | immBits _ _ => exact ⟨rfl, rfl⟩
  have hargs : ∀ (args : List Arg0) (s0 : PreSt0),
      (preNoteArgs0 scope venv s0 args).defScope = s0.defScope ∧
      (preNoteArgs0 scope venv s0 args).nextVid = s0.nextVid := by
    intro args; induction args with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons a rs ih =>
      intro s0; dsimp only [preNoteArgs0]
      exact ⟨(ih _).1.trans (harg s0 a).1, (ih _).2.trans (harg s0 a).2⟩
  cases node with
  | let1 _ args _ | call _ _ _ args _ | tailCall _ _ args | jump _ args | ret args
  | exit _ _ args => exact hargs args st
  | let2Umulw64 a b _ | store _ a b _ =>
    dsimp only [preNoteNode0]
    exact ⟨(harg _ b).1.trans (harg st a).1, (harg _ b).2.trans (harg st a).2⟩
  | load _ a _ | jnz a _ _ => exact harg st a
  | hlt | group _ _ => exact ⟨rfl, rfl⟩

private theorem preBindLoop0_nextVid_eq (m : Nat) (n scope : UInt32) (venv : List UInt32)
    (st : PreSt0) (hm : n.toNat = m) (hbd : st.nextVid.toNat + m < 2 ^ 32) :
    (preBindLoop0 n scope venv st).2.nextVid.toNat = st.nextVid.toNat + m := by
  induction m generalizing n venv st with
  | zero =>
    have hn0 : n = 0 := u32_ext7 hm
    subst hn0; rw [preBindLoop0.eq_def]; simp only [↓reduceDIte, Nat.add_zero]
  | succ k ih =>
    have hn_ne : n ≠ 0 := fun hz => Nat.succ_ne_zero k (hm.symm.trans (hz ▸ rfl))
    have hk : (n - 1).toNat = k := by
      rw [u32_sub1_toNat7 (hm ▸ Nat.succ_pos k), hm, Nat.add_sub_cancel]
    have hnv : (st.nextVid + 1).toNat = st.nextVid.toNat + 1 :=
      u32_add1_toNat7 (add_le_lt11a (Nat.succ_le_succ (Nat.zero_le k)) hbd)
    have hdef := preBindLoop0.eq_def n scope venv st
    simp only [hn_ne, ↓reduceDIte] at hdef
    rw [hdef]
    let st' : PreSt0 :=
      { nextVid := st.nextVid + 1
        defScope := st.defScope.push scope.toNat
        uses := st.uses.push 0
        escaped := st.escaped.push 0 }
    have hih := ih (n - 1) (st.nextVid :: venv) st' hk
      (by dsimp only [st']; rw [hnv, ← add_succ_eq_succ_add11a]; exact hbd)
    dsimp only [st'] at hih
    rw [hih, hnv, ← add_succ_eq_succ_add11a]

private theorem preBindLoop0_defScope_pres (m : Nat) (n scope : UInt32) (venv : List UInt32)
    (st : PreSt0) (hm : n.toNat = m) (hbd : st.nextVid.toNat + m < 2 ^ 32)
    (hsz : st.defScope.size = st.nextVid.toNat) (v : Nat) (hv : v < st.nextVid.toNat) :
    (preBindLoop0 n scope venv st).2.defScope.getD v 0 = st.defScope.getD v 0 := by
  induction m generalizing n venv st with
  | zero =>
    have hn0 : n = 0 := u32_ext7 hm
    subst hn0; rw [preBindLoop0.eq_def]; simp only [↓reduceDIte]
  | succ k ih =>
    have hn_ne : n ≠ 0 := fun hz => Nat.succ_ne_zero k (hm.symm.trans (hz ▸ rfl))
    have hk : (n - 1).toNat = k := by
      rw [u32_sub1_toNat7 (hm ▸ Nat.succ_pos k), hm, Nat.add_sub_cancel]
    have hnv : (st.nextVid + 1).toNat = st.nextVid.toNat + 1 :=
      u32_add1_toNat7 (add_le_lt11a (Nat.succ_le_succ (Nat.zero_le k)) hbd)
    have hdef := preBindLoop0.eq_def n scope venv st
    simp only [hn_ne, ↓reduceDIte] at hdef
    rw [hdef]
    let st' : PreSt0 :=
      { nextVid := st.nextVid + 1
        defScope := st.defScope.push scope.toNat
        uses := st.uses.push 0
        escaped := st.escaped.push 0 }
    have hih := ih (n - 1) (st.nextVid :: venv) st' hk
      (by dsimp only [st']; rw [hnv, ← add_succ_eq_succ_add11a]; exact hbd)
      (by dsimp only [st']; rw [Array.size_push, hsz, hnv])
      (by dsimp only [st']; rw [hnv]; exact Nat.lt_succ_of_lt hv)
    dsimp only [st'] at hih
    rw [hih, arrPush_getD7, hsz]
    simp only [hv, ↓reduceIte]

private def WfNode0Inv (vT : List Ty0) : TFlat0 → Prop
  | .let1 op args _ => checkOp0 vT op args = true
  | .let2Umulw64 a b _ => checkArg0 vT .b64 a = true ∧ checkArg0 vT .b64 b = true
  | .load _ addr _ => checkArg0 vT .b64 addr = true
  | .store t val addr _ => checkArg0 vT t val = true ∧ checkArg0 vT .b64 addr = true
  | .call _ as bs args _ => as.length ≤ 6 ∧ bs.length ≤ 7 ∧ checkArgs0 vT as args = true
  | _ => True

private theorem wfNode0_inv {ctx : LegalCtx0} {vT : List Ty0} {lT : List (List Ty0)}
    {node : TFlat0} (h : WfNode0 ctx vT lT node) : WfNode0Inv vT node := by
  cases h with
  | let1 hop _ => exact hop
  | let2Umulw64 ha hb _ => exact ⟨ha, hb⟩
  | load ha _ => exact ha
  | store hv ha _ => exact ⟨hv, ha⟩
  | call has hbs _ hargs _ => exact ⟨has, hbs, hargs⟩
  | _ => trivial

private theorem linCnt0_le_binderCount0 {ctx : LegalCtx0} {vT : List Ty0} {lT : List (List Ty0)}
    {node : TFlat0} (hwf : WfNode0 ctx vT lT node) :
    (linCnt0 node).toNat ≤ binderCount0 node := by
  have hz : ∀ n : TFlat0, linCnt0 n = 0 → (linCnt0 n).toNat ≤ binderCount0 n := fun _ h => by
    rw [h, UInt32.toNat_zero]; exact Nat.zero_le _
  cases node with
  | let1 _ _ _ | load _ _ _ =>
    dsimp only [linCnt0, binderCount0]; rw [UInt32.toNat_one]; exact Nat.le_add_right 1 _
  | let2Umulw64 _ _ _ =>
    dsimp only [linCnt0, binderCount0]
    rw [show (2 : UInt32).toNat = 2 from rfl]; exact Nat.le_add_right 2 _
  | call _ _ bs _ _ =>
    have hbs7 : bs.length ≤ 7 := (wfNode0_inv hwf).2.1
    dsimp only [linCnt0, binderCount0]
    rw [tyLenU0_eq_of_lt (Nat.lt_of_le_of_lt hbs7 (by decide))]
    exact Nat.le_add_right bs.length _
  | store _ _ _ _ | jnz _ _ _ | group _ _ | tailCall _ _ _ | jump _ _ | ret _ | exit _ _ _
  | hlt => exact hz _ rfl

private theorem preStepLin0_defScope_pres {ctx : LegalCtx0} {vT : List Ty0} {lT : List (List Ty0)}
    (curPre : PreItem0) (preSt preSt1 : PreSt0) (nextSc : UInt32) (pwRest : List PreItem0)
    (hwf : WfNode0 ctx vT lT curPre.node)
    (hpre_nv_bd : preSt.nextVid.toNat + binderCount0 curPre.node < 2 ^ 31)
    (hst1_ds : preSt1.defScope = preSt.defScope) (hst1_nv : preSt1.nextVid = preSt.nextVid)
    (hst1_sz : preSt1.defScope.size = preSt1.nextVid.toNat) :
    let out := preStepLin0 curPre preSt1 nextSc pwRest
    preSt.nextVid.toNat ≤ out.st.nextVid.toNat ∧
    ∀ v < preSt.nextVid.toNat, out.st.defScope.getD v 0 = preSt.defScope.getD v 0 := by
  have hbd1 : preSt1.nextVid.toNat + (linCnt0 curPre.node).toNat < 2 ^ 32 := by
    rw [hst1_nv]; exact lt32_of_lt31_11a (add_le_lt11a (linCnt0_le_binderCount0 hwf) hpre_nv_bd)
  have h1 := preBindLoop0_nextVid_eq (linCnt0 curPre.node).toNat (linCnt0 curPre.node)
    curPre.scope curPre.venv preSt1 rfl hbd1
  have h2 := preBindLoop0_defScope_pres (linCnt0 curPre.node).toNat (linCnt0 curPre.node)
    curPre.scope curPre.venv preSt1 rfl hbd1 hst1_sz
  exact ⟨by dsimp only [preStepLin0, preLinFinish0]; rw [h1, hst1_nv]; exact Nat.le_add_right _ _,
    fun v hv => by dsimp only [preStepLin0, preLinFinish0]; rw [h2 v (hst1_nv ▸ hv), hst1_ds]⟩

private theorem preStepPush0_defScope_pres {ctx : LegalCtx0} {vT : List Ty0} {lT : List (List Ty0)}
    (curPre : PreItem0) (preSt : PreSt0) (nextSc : UInt32) (pwRest : List PreItem0)
    (hwf : WfNode0 ctx vT lT curPre.node) (hfit : curPre.node.sigLensFitU32 = true)
    (hpre_nv_bd : preSt.nextVid.toNat + binderCount0 curPre.node < 2 ^ 31)
    (hnextSc_bd : nextSc.toNat + 2 * workNodeCount0 ((curPre :: pwRest).map PreItem0.node) <
      2 ^ 31 + 2 * (curPre :: pwRest).length)
    (hds_sz : preSt.defScope.size = preSt.nextVid.toNat)
    (huses_sz : preSt.uses.size = preSt.nextVid.toNat)
    (hesc_sz : preSt.escaped.size = preSt.nextVid.toNat) :
    let preSt1 := preNoteNode0 curPre.scope curPre.venv curPre.node preSt
    let out := preStepPush0 curPre preSt1 nextSc pwRest
    preSt.nextVid.toNat ≤ out.st.nextVid.toNat ∧
    ∀ v < preSt.nextVid.toNat, out.st.defScope.getD v 0 = preSt.defScope.getD v 0 := by
  intro preSt1 out
  rcases curPre with ⟨nd, venv, sc⟩
  have hst1_ds : preSt1.defScope = preSt.defScope := (preNoteNode0_defScope ..).1
  have hst1_nv : preSt1.nextVid = preSt.nextVid := (preNoteNode0_defScope ..).2
  have hst1_sz : preSt1.defScope.size = preSt1.nextVid.toNat := by
    rw [hst1_ds, hst1_nv]; exact hds_sz
  dsimp only [out]
  cases nd with
  | tailCall _ _ _ | jump _ _ | ret _ | exit _ _ _ | hlt =>
    change preSt.nextVid.toNat ≤ preSt1.nextVid.toNat ∧
      ∀ v < preSt.nextVid.toNat, preSt1.defScope.getD v 0 = preSt.defScope.getD v 0
    rw [hst1_nv, hst1_ds]; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | jnz _ _ _ =>
    change preSt.nextVid.toNat ≤ preSt1.nextVid.toNat ∧
      ∀ v < preSt.nextVid.toNat, preSt1.defScope.getD v 0 = preSt.defScope.getD v 0
    rw [hst1_nv, hst1_ds]; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | group bodies k =>
    have hfit_bs : blocksSigLensFitU32 bodies = true := by
      dsimp only [TFlat0.sigLensFitU32] at hfit
      exact (Bool.and_eq_true .. |>.mp hfit).1
    have hnv_bd : preSt1.nextVid.toNat + blocksParamLen0 bodies < 2 ^ 32 := by
      dsimp only [binderCount0] at hpre_nv_bd; rw [hst1_nv]
      exact lt32_of_lt31_11a (add_le_lt11a (blocksParamLen0_le_binderCount0 bodies)
        (add_add_lt_left11a hpre_nv_bd))
    have hsc_bd : nextSc.toNat + bodies.length < 2 ^ 32 := by
      rw [List.map_cons, List.length_cons] at hnextSc_bd
      dsimp only [workNodeCount0, nodeCount0] at hnextSc_bd
      exact sc_grp_ub11a (blocksNodeCount0_ge_len bodies) (nodeCount0_pos k)
        (workPreNodeCount0_ge_len pwRest) hnextSc_bd
    have hst1_eq : preSt1 = preSt := rfl
    have hsp := prePushGroup0_spec venv bodies preSt1 nextSc [] hfit_bs
      hnv_bd hsc_bd hst1_sz (hst1_eq ▸ huses_sz) (hst1_eq ▸ hesc_sz)
    change preSt.nextVid.toNat ≤ (prePushGroup0 bodies venv ⟨preSt1, nextSc, []⟩).st.nextVid.toNat ∧
      ∀ v < preSt.nextVid.toNat,
        (prePushGroup0 bodies venv ⟨preSt1, nextSc, []⟩).st.defScope.getD v 0 =
          preSt.defScope.getD v 0
    rw [hsp.2.2.1, hst1_nv]
    exact ⟨Nat.le_add_right _ _,
      fun v hv => by rw [hsp.2.2.2.2.2.2.1 v (hst1_nv ▸ hv), hst1_ds]⟩
  | let1 _ _ _ | let2Umulw64 _ _ _ | load _ _ _ | store _ _ _ _ | call _ _ _ _ _ =>
    exact preStepLin0_defScope_pres ⟨_, venv, sc⟩ preSt preSt1 nextSc pwRest
      hwf hpre_nv_bd hst1_ds hst1_nv hst1_sz

private theorem regaRunAux0_step_clean_eq (esc : Array Nat) (cur : RegaTask0) (st : RegaSt0)
    (ctrl : CtrlSt0) (rest₁ w₂ : List RegaTask0) (N : Nat)
    (hN_ne : UInt32.ofNat N ≠ 0)
    (hcnt_sub : UInt32.ofNat N - 1 =
      UInt32.ofNat (workNodeCount0
        ((regaStep0 esc cur (regaPrependLbl0 cur { st with revDirs := [] } ctrl) ctrl
          rest₁).work.map RegaTask0.node))) :
    let st0Clean := regaPrependLbl0 cur { st with revDirs := [] } ctrl
    let lsClean := regaStep0 esc cur st0Clean ctrl rest₁
    let lsFull := regaStep0 esc cur (regaPrependLbl0 cur st ctrl) ctrl (rest₁ ++ w₂)
    let rStep := regaRunAux0 (UInt32.ofNat (workNodeCount0 (lsClean.work.map RegaTask0.node)))
      esc { lsFull.st with revDirs := [] } lsClean.ctrl lsClean.work
    let rFull := regaRunAux0 (UInt32.ofNat N) esc { st with revDirs := [] } ctrl (cur :: rest₁)
    { rStep.1 with revDirs := rStep.1.revDirs ++ lsFull.st.revDirs } =
      { rFull.1 with revDirs := rFull.1.revDirs ++ st.revDirs } ∧
    rStep.2 = rFull.2 := by
  intro st0Clean lsClean lsFull rStep rFull
  have hcl := regaStep0_clean_append esc cur st ctrl rest₁ w₂
  dsimp only at hcl
  have hsplit_clean : rFull =
      regaRunAux0 (UInt32.ofNat (workNodeCount0 (lsClean.work.map RegaTask0.node)))
        esc lsClean.st lsClean.ctrl lsClean.work := by
    dsimp only [rFull]; rw [regaRunAux0_succ hN_ne, hcnt_sub]
  let r1' := regaRunAux0 (UInt32.ofNat (workNodeCount0 (lsClean.work.map RegaTask0.node)))
    esc { lsClean.st with revDirs := [] } lsClean.ctrl lsClean.work
  have hrev_ls :
      regaRunAux0 (UInt32.ofNat (workNodeCount0 (lsClean.work.map RegaTask0.node)))
        esc lsClean.st lsClean.ctrl lsClean.work =
      ({ r1'.1 with revDirs := r1'.1.revDirs ++ lsClean.st.revDirs }, r1'.2) :=
    regaRunAux0_revDirs_append _ _ _ _ _
  have hclean_st : { lsFull.st with revDirs := [] } = { lsClean.st with revDirs := [] } := by
    dsimp only [lsFull, lsClean, st0Clean]; rw [hcl.2.2]
  have hrStep_eq : rStep = r1' := by dsimp only [rStep, r1']; rw [hclean_st]
  have hstep_rev : { rFull.1 with revDirs := rFull.1.revDirs ++ st.revDirs } =
      { r1'.1 with revDirs := r1'.1.revDirs ++ lsClean.st.revDirs ++ st.revDirs } := by
    rw [hsplit_clean, hrev_ls]
  rw [hstep_rev, hrStep_eq]
  refine ⟨?_, by rw [hsplit_clean, hrev_ls]⟩
  dsimp only [lsFull, lsClean, st0Clean]
  rw [hcl.2.2, List.append_assoc]

theorem regaRunAux0_step_prefix_defScope :
    ∀ (N : Nat) (fuel : UInt32) (ctx : LegalCtx0) (fnIdx : UInt32) (fnMaxJump : Nat)
      (preRes : PreSt0) (nextSc : UInt32) (preSt : PreSt0) (pw₁ pw₂ : List PreItem0)
      (seenJnz : Bool) (st : RegaSt0) (ctrl : CtrlSt0) (w₁ w₂ : List RegaTask0)
      (m₁ m₂ : List TaskMeta0),
      workNodeCount0 (w₁.map RegaTask0.node) = N → N ≤ fuel.toNat →
      pw₁.length = w₁.length → m₁.length = w₁.length →
      RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (pw₁ ++ pw₂) seenJnz st ctrl
        (w₁ ++ w₂) (m₁ ++ m₂) →
      let r1 := regaRunAux0 (UInt32.ofNat N) preRes.escaped { st with revDirs := [] } ctrl w₁
      ∃ seenJnz' nextSc' preSt',
        RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc' preSt' pw₂ seenJnz'
          { r1.1 with revDirs := r1.1.revDirs ++ st.revDirs } r1.2 w₂ m₂ ∧
        preSt.nextVid.toNat ≤ preSt'.nextVid.toNat ∧
        (∀ v < preSt.nextVid.toNat, preSt'.defScope.getD v 0 = preSt.defScope.getD v 0) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro fuel ctx fnIdx fnMaxJump preRes nextSc preSt pw₁ pw₂ seenJnz st ctrl w₁ w₂ m₁ m₂
      hN hle hlen_pw hlen_mw hinv
    cases w₁ with
    | nil =>
      subst hN
      have hpw_nil : pw₁ = [] := List.eq_nil_of_length_eq_zero hlen_pw
      have hm_nil : m₁ = [] := List.eq_nil_of_length_eq_zero hlen_mw
      subst hpw_nil; subst hm_nil
      rw [List.nil_append, List.nil_append, List.nil_append] at hinv
      have h0 : workNodeCount0 (([] : List RegaTask0).map RegaTask0.node) = 0 := rfl
      rw [h0, show regaRunAux0 (UInt32.ofNat 0) preRes.escaped { st with revDirs := [] } ctrl [] =
          ({ st with revDirs := [] }, ctrl) from regaRunAux0_nil_eq ..]
      dsimp only
      have hst_id : ({ st with revDirs := [] ++ st.revDirs } : RegaSt0) = st := by cases st; rfl
      rw [hst_id]
      exact ⟨seenJnz, nextSc, preSt, hinv, Nat.le_refl _, fun _ _ => rfl⟩
    | cons cur rest₁ =>
      cases pw₁ with
      | nil => cases hlen_pw
      | cons curPre restPre₁ =>
        cases m₁ with
        | nil => cases hlen_mw
        | cons mCur restM₁ =>
          have hpos : 0 < N := by
            rw [← hN, List.map_cons]; dsimp only [workNodeCount0]
            exact Nat.lt_of_lt_of_le (nodeCount0_pos cur.node) (Nat.le_add_right _ _)
          have hN_lt32 : N < 2 ^ 32 := by
            have htot := hinv.ctrl_nl.2.2
            rw [List.map_append, workNodeCount0_append, hN] at htot
            exact Nat.lt_trans (add_lt_left11a htot) (by decide)
          have hN_ne : UInt32.ofNat N ≠ 0 := fun h =>
            Nat.ne_of_gt hpos (by
              have ht := congrArg UInt32.toNat h
              rwa [u32_ofNat_toNat_lt10 hN_lt32, UInt32.toNat_zero] at ht)
          have hN1 : (UInt32.ofNat N - 1).toNat = N - 1 := by
            rw [u32_sub1_toNat7 (by rw [u32_ofNat_toNat_lt10 hN_lt32]; exact hpos),
              u32_ofNat_toNat_lt10 hN_lt32]
          have hfl1 : (fuel - 1).toNat = fuel.toNat - 1 :=
            u32_sub1_toNat7 (Nat.lt_of_lt_of_le hpos hle)
          let st0Clean := regaPrependLbl0 cur { st with revDirs := [] } ctrl
          let lsClean := regaStep0 preRes.escaped cur st0Clean ctrl rest₁
          let preSt1 := preNoteNode0 curPre.scope curPre.venv curPre.node preSt
          let out := preStepPush0 curPre preSt1 nextSc (restPre₁ ++ pw₂)
          have hcl := regaStep0_clean_append preRes.escaped cur st ctrl rest₁ w₂
          dsimp only at hcl
          have hcnt_clean : workNodeCount0 (lsClean.work.map RegaTask0.node) + 1 = N := by
            rw [← hN]
            simpa only [lsClean, List.map_cons] using
              regaWorkNodeCount0_children preRes.escaped cur st0Clean ctrl rest₁
          have hlt_clean : workNodeCount0 (lsClean.work.map RegaTask0.node) < N :=
            hcnt_clean ▸ Nat.lt_succ_self _
          have hcnt_sub : UInt32.ofNat N - 1 =
              UInt32.ofNat (workNodeCount0 (lsClean.work.map RegaTask0.node)) := by
            apply u32_ext7
            rw [hN1, u32_ofNat_toNat_lt10 (Nat.lt_trans hlt_clean hN_lt32),
              ← hcnt_clean, Nat.add_sub_cancel]
          obtain ⟨seenJnz1, pw₁', m₁', hlen_pw', hlen_mw', hout_eq, hinv1⟩ :=
            regaStep0_prefix_split hinv (Nat.succ.inj hlen_pw) (Nat.succ.inj hlen_mw)
          rw [hcl.1, hcl.2.1, hout_eq] at hinv1
          have hcur_ok := hinv.items_ok 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
            (Nat.zero_lt_succ _)
          dsimp only [List.cons_append, List.getElem_cons_zero] at hcur_ok
          have hpn := hcur_ok.1
          have hwf := hcur_ok.2.2.2.2.2.2.2.1
          have hfit := hcur_ok.2.2.2.2.2.2.2.2.1
          have hpre_nv_bd : preSt.nextVid.toNat + binderCount0 curPre.node < 2 ^ 31 := by
            have hb := hinv.pre_inv.nextVid_bound
            rw [List.cons_append, List.map_cons] at hb
            dsimp only [workBinderCount0] at hb
            exact add_add_lt_left11a hb
          have hstep_pres := preStepPush0_defScope_pres curPre preSt nextSc (restPre₁ ++ pw₂)
            (hpn ▸ hwf) (hpn ▸ hfit) hpre_nv_bd
            (by rw [List.cons_append] at hinv; exact hinv.pre_inv.nextSc_bound.1)
            hinv.pre_inv.defScope_sz hinv.pre_inv.uses_sz hinv.pre_inv.escaped_sz
          have hih := ih (workNodeCount0 (lsClean.work.map RegaTask0.node)) hlt_clean (fuel - 1)
            ctx fnIdx fnMaxJump preRes out.nextScope out.st pw₁' pw₂ seenJnz1
            (regaStep0 preRes.escaped cur (regaPrependLbl0 cur st ctrl) ctrl (rest₁ ++ w₂)).st
            lsClean.ctrl lsClean.work w₂ m₁' m₂ rfl
            (hfl1 ▸ sub1_le_sub1_11a hcnt_clean hle) hlen_pw' hlen_mw' hinv1
          obtain ⟨seenJnz', nextSc', preSt', hinv', hnv_ih, hds_ih⟩ := hih
          have hr1_eq := regaRunAux0_step_clean_eq preRes.escaped cur st ctrl rest₁ w₂ N
            hN_ne hcnt_sub
          rw [hr1_eq.1, hr1_eq.2] at hinv'
          exact ⟨seenJnz', nextSc', preSt', hinv', Nat.le_trans hstep_pres.1 hnv_ih,
            fun v hv => (hds_ih v (Nat.lt_of_lt_of_le hv hstep_pres.1)).trans
              (hstep_pres.2 v hv)⟩

theorem regaRunAux0_step_prefix_ds {N : Nat} {fuel : UInt32} {ctx : LegalCtx0} {fnIdx : UInt32}
    {fnMaxJump : Nat} {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0}
    {pw₁ pw₂ : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {w₁ w₂ : List RegaTask0} {m₁ m₂ : List TaskMeta0}
    (hN : workNodeCount0 (w₁.map RegaTask0.node) = N) (hle : N ≤ fuel.toNat)
    (hlen_pw : pw₁.length = w₁.length) (hlen_mw : m₁.length = w₁.length)
    (hinv : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (pw₁ ++ pw₂) seenJnz st ctrl
      (w₁ ++ w₂) (m₁ ++ m₂)) :
    let r1 := regaRunAux0 (UInt32.ofNat N) preRes.escaped { st with revDirs := [] } ctrl w₁
    let rFull := regaRunAux0 fuel preRes.escaped st ctrl (w₁ ++ w₂)
    rFull = regaRunAux0 (UInt32.ofNat (fuel.toNat - N)) preRes.escaped
      { r1.1 with revDirs := r1.1.revDirs ++ st.revDirs } r1.2 w₂ ∧
    st.nextVid.toNat ≤ r1.1.nextVid.toNat ∧
    r1.1.maxSlots.toNat ≤ (regaRunAux0 fuel preRes.escaped st ctrl (w₁ ++ w₂)).1.maxSlots.toNat ∧
    st.maxSlots.toNat ≤ r1.1.maxSlots.toNat ∧
    (∀ v < st.nextVid.toNat,
      arrGetU0 r1.1.vslot (UInt32.ofNat v) = arrGetU0 st.vslot (UInt32.ofNat v)) ∧
    ∃ seenJnz' nextSc' preSt',
      RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc' preSt' pw₂ seenJnz'
        { r1.1 with revDirs := r1.1.revDirs ++ st.revDirs } r1.2 w₂ m₂ ∧
      preSt.nextVid.toNat ≤ preSt'.nextVid.toNat ∧
      (∀ v < preSt.nextVid.toNat, preSt'.defScope.getD v 0 = preSt.defScope.getD v 0) := by
  have hp := regaRunAux0_step_prefix N fuel ctx fnIdx fnMaxJump preRes nextSc preSt pw₁ pw₂
    seenJnz st ctrl w₁ w₂ m₁ m₂ hN hle hlen_pw hlen_mw hinv
  have hds := regaRunAux0_step_prefix_defScope N fuel ctx fnIdx fnMaxJump preRes nextSc preSt pw₁
    pw₂ seenJnz st ctrl w₁ w₂ m₁ m₂ hN hle hlen_pw hlen_mw hinv
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hds⟩

theorem call_reconstruct_frame_region {sp0 : BitVec 64} {n bound xSz : Nat}
    (hle : xSz + 8 + bound ≤ n) (hn : n + 8 ≤ 2 ^ 64) :
    (region ((sp0 - BitVec.ofNat 64 xSz - 8#64) - BitVec.ofNat 64 bound) (bound + 8) ⋆
      region (sp0 - BitVec.ofNat 64 n) (n - xSz - 8 - bound)) =
      region (sp0 - BitVec.ofNat 64 n) (n - xSz) := by
  have hbd8 : bound + 8 ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left bound (xSz + 8)) hle) 8) hn
  have hsp := region_split
    (a := (sp0 - BitVec.ofNat 64 xSz - 8#64) - BitVec.ofNat 64 bound)
    (n1 := bound) (n2 := 8) hbd8
  rw [BitVec.sub_add_cancel] at hsp
  rw [hsp, call_split_frame_region hle hn]
  ac_rfl

private theorem regaPrependLbl0_vslot_eq (cur : RegaTask0) (st : RegaSt0) (ctrl : CtrlSt0) :
    (regaPrependLbl0 cur st ctrl).vslot = st.vslot := by
  dsimp only [regaPrependLbl0]; split <;> rfl

/-! ## 2. Shared Straight-Line Runner Framework & Node Runners -/

private theorem nodeCount0_linK_lt {node : TFlat0} (hlin : isTerm0 node = false)
    (hnj : ∀ c t e, node ≠ .jnz c t e) (hng : ∀ bs k, node ≠ .group bs k) :
    nodeCount0 (linK0 node) < nodeCount0 node := by
  cases node with
  | let1 _ _ k | let2Umulw64 _ _ k | load _ _ k | store _ _ _ k | call _ _ _ _ k =>
    dsimp only [linK0, nodeCount0]; rw [Nat.add_comm 1]; exact Nat.lt_succ_self _
  | jnz c t e => exact absurd rfl (hnj c t e)
  | group bs k => exact absurd rfl (hng bs k)
  | tailCall _ _ _ | jump _ _ | ret _ | exit _ _ _ | hlt => cases hlin

private theorem live_single_arg11a {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {pw₂ : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0} {cur : RegaTask0}
    {w₂ : List RegaTask0} {mCur : TaskMeta0} {m₂ : List TaskMeta0} {arg : Arg0}
    (hinv : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: pw₂) seenJnz st ctrl
      (cur :: w₂) (mCur :: m₂))
    (huse : ∀ idx, arg = .var idx → 0 < nodeArgsUses0 (listGetU32 cur.venv idx) cur.venv cur.node)
    (hin : ∀ idx, arg = .var idx → idx.toNat < cur.venv.length) :
    ∀ idx, arg = .var idx →
      LiveInTask0 preRes.escaped preSt st curPre cur (listGetU32 cur.venv idx).toNat :=
  fun idx he => taskMetaOk0_args_live hinv (args := [arg])
    (fun _ hx idx' heq => huse idx' (List.mem_singleton.mp hx ▸ heq))
    (fun _ hx => List.mem_singleton.mp hx ▸ hin) arg List.mem_cons_self idx he

private theorem straightLine_run_ok {h : Host} {symName : Sym0 → Sym} {Γ : Env}
    {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat} {preRes : PreSt0} {nextSc : UInt32}
    {preSt : PreSt0} {curPre : PreItem0} {pw₂ : List PreItem0} {seenJnz : Bool}
    {st : RegaSt0} {ctrl : CtrlSt0} {cur : RegaTask0} {w₂ : List RegaTask0}
    {mCur : TaskMeta0} {m₂ : List TaskMeta0} {vs : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × Cont ts)} {rs : List Ty0} {Q : Post (ty0ListToTy rs)}
    {X : XPost} {s0 : MachineData} {ra0 : Int64} {n nX : Nat} {Rf : Mem 64 → Prop}
    {ns : UInt32} {k : Nat} {fuel : UInt32} {s : MachineData} {σ : List (BitVec 64)}
    {retTys : List Ty0} {kNode : TFlat0}
    (hret : retTys = linRetTys0 cur.node) (hk : kNode = linK0 cur.node)
    (hlin : isTerm0 cur.node = false) (hnj : ∀ c t e, cur.node ≠ .jnz c t e)
    (hng : ∀ bs k, cur.node ≠ .group bs k)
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
      x64ScalarMach.Run h k_nxt s' (fnPost0 h rs Q X s0 ra0 n nX Rf))
    (hbody :
      let st0Clean := regaPrependLbl0 cur { st with revDirs := [] } ctrl
      let pNode := toAmd64Program symName
        (emitFwd0 (emitLinNode0 cur { st0Clean with revDirs := [] }))
      let k1 := k + (if cur.lblId = 0 then 0 else 1)
      pNode.IsInfixAt (x64ScalarMach.prog h) k1 →
      ({ st0Clean with revDirs := [] } : RegaSt0).vslot = st.vslot →
      (∀ (mNew : Mem 64) (s1 : MachineData) (rvs : Tup Val (ty0ListToTy retTys)),
        wp0 Γ symName rs (pushTup rvs vs) ls Q X kNode mNew →
        FnFrameInv0 ns s0 ra0 n Rf mNew s1 σ →
        tupAbiHolds0 s1 true 0 retTys rvs →
        x64ScalarMach.Run h (k1 + pNode.length) s1 (fnPost0 h rs Q X s0 ra0 n nX Rf)) →
      x64ScalarMach.Run h k1 s (fnPost0 h rs Q X s0 ra0 n nX Rf)) :
    x64ScalarMach.Run h k s (fnPost0 h rs Q X s0 ra0 n nX Rf) := by
  subst hret; subst hk
  have hsplit := stepLinear_program_split preRes.escaped cur st ctrl ns hlin hnj hng
    (nodeCount0_head_lt_2p31 hinv) hcode
  dsimp only at hsplit
  refine regaPrependLbl0_run cur st ctrl (x64FrameSizeU0 ns) _ s
    (fnPost0 h rs Q X s0 ra0 n nX Rf) hu hsplit fun _ hprog => ?_
  refine hbody hprog.append.1 (regaPrependLbl0_vslot_eq cur { st with revDirs := [] } ctrl)
    fun mNew s1 rvs hwp' hfr1 htup1 => ?_
  exact stepLinear_bind_ok hlin hnj hng hfuel hns_eq hinv hlen_pw hlen_mw hprog.append.2
    hwp' hfr1 htup1 hag hgl
    fun k_nxt nextSc' preSt' curPre' pw' seenJnz' st' ctrl' cur' w' mCur' mMeta' fuel' s' σ'
      hinv' hpw' hmw' heq_nd hnc' hfuel' hns' hk_inf' hwp_n hfr_n hag_n hgl_n =>
    hih k_nxt nextSc' preSt' curPre' pw' seenJnz' st' ctrl' cur' w' mCur' mMeta' fuel' s' σ'
      _ ls mNew hinv' hpw' hmw' (hnc' ▸ nodeCount0_linK_lt hlin hnj hng)
      hfuel' hns' hk_inf' hwp_n hfr_n hag_n hgl_n
      (heq_nd ▸ nodeContracts0_lin hc_node hlin hnj hng)

private theorem head_task_meta11a {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {pw₂ : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0} {cur : RegaTask0}
    {w₂ : List RegaTask0} {mCur : TaskMeta0} {m₂ : List TaskMeta0}
    (hinv : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: pw₂) seenJnz st ctrl
      (cur :: w₂) (mCur :: m₂)) :
    cur.venv.length = mCur.vT.length ∧
    WfNode0 ctx mCur.vT mCur.lT cur.node ∧ cur.node.noNegBool = true :=
  let hc := hinv.items_ok 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  ⟨hc.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1⟩

private theorem let1_ne_negBool {op : OpCode0} {args : List Arg0} {cont : TFlat0}
    (h : (TFlat0.let1 op args cont).noNegBool = true) : op ≠ .un .neg .bool := by
  rintro rfl; cases h

theorem let1_run_ok {h : Host} {symName : Sym0 → Sym} {Γ : Env} {ctx : LegalCtx0}
    {fnIdx : UInt32} {fnMaxJump : Nat} {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0}
    {curPre : PreItem0} {pw₂ : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {w₂ : List RegaTask0} {mCur : TaskMeta0} {m₂ : List TaskMeta0}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {rs : List Ty0} {Q : Post (ty0ListToTy rs)} {X : XPost}
    {s0 : MachineData} {ra0 : Int64} {n nX : Nat} {Rf : Mem 64 → Prop} {ns : UInt32}
    {op : OpCode0} {args : List Arg0} {cont : TFlat0} {k : Nat} {fuel : UInt32}
    {mCurMem : Mem 64} {s : MachineData} {σ : List (BitVec 64)}
    (hnd : cur.node = .let1 op args cont)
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
  have hm := head_task_meta11a hinv
  have hop_chk : checkOp0 mCur.vT op args = true := by
    have hi := wfNode0_inv hm.2.1; rw [hnd] at hi; exact hi
  have hne_neg := let1_ne_negBool (hnd ▸ hm.2.2)
  have hvalid := validOp0_of_checkOp0 hop_chk hne_neg
  have hcargs := checkOp0_checkArgs0 hop_chk
  have hargs_len : args.length = (op0ArgTys op).length := (checkArgs0_spec hcargs).1.symm
  have hargs_ok : ∀ a ∈ args, ∀ idx, a = .var idx → idx.toNat < cur.venv.length := by
    have hva := wfNode0_nodeArgsInVenv0 hm.2.1; rw [← hm.1, hnd] at hva; exact hva
  have hlive := taskMetaOk0_args_live hinv (fun a ha idx heq => by
    rw [hnd]; exact nodeArgsUses0_pos_lin_term (heq ▸ ha)) hargs_ok
  rw [hnd, wp0_let1] at hwp
  refine straightLine_run_ok (retTys := [opRetTy0 op]) (kNode := cont)
    (by rw [hnd]; rfl) (by rw [hnd]; rfl) (by rw [hnd]; rfl)
    (fun _ _ _ he => by rw [hnd] at he; cases he) (fun _ _ he => by rw [hnd] at he; cases he)
    hfuel hns_eq hinv hlen_pw hlen_mw hcode hu hag hgl hc_node hih
    fun hprog1 hvsl0 hfin => ?_
  cases hev : evalArgs0Ty vs (ty0ListToTy (op0ArgTys op)) args with
  | none => rw [hev] at hwp; exact False.elim hwp
  | some argv =>
    rw [hev] at hwp
    have hvals := argsSlotVal64_of_evalArgs0Ty hcargs hag hev hlive
    let pLoad := emitFwd0 (loadRegArgs0 (LoadCfg0.mk false false cur.venv st.vslot) [] args 0 [])
    let pOp := emitFwd0 (emitOp0 op [])
    have hemit_eq :
        toAmd64Program symName (emitFwd0 (emitLinNode0 cur
          { regaPrependLbl0 cur { st with revDirs := [] } ctrl with revDirs := [] })) =
          toAmd64Program symName pLoad ++ toAmd64Program symName pOp := by
      dsimp only [emitLinNode0]; rw [hnd]; dsimp only
      rw [hvsl0, (emitOp0_acc op _).1, emitFwd0_append, toAmd64Program_append]
    rw [hemit_eq] at hprog1
    have hlen3 : (op0ArgTys op).length ≤ 6 := Nat.le_trans (op0ArgTys_length_le op) (by decide)
    refine loadRegArgs0_spec (symName := symName) (h := h)
      (k := k + (if cur.lblId = 0 then 0 else 1)) (post := fnPost0 h rs Q X s0 ra0 n nX Rf)
      (LoadCfg0.mk false false cur.venv st.vslot) [] args 0 (fun _ => rfl)
      (by rw [UInt32.toNat_zero, Nat.zero_add, hargs_len]; exact hlen3)
      (fun h => by cases h) hvals (fnFrameInv0_mem_slots hfr) hprog1.append.1
      fun s1 ⟨hm1, hregs1⟩ hfr1 => ?_
    have hfr1' := fnFrameInv0_weaken_scratchAndAbi hfr hfr1 hm1
    have hin : OpArgsIn0 s1 op argv := opArgsIn0_of_regs op argv s1 fun j hj => by
      have h' := hregs1 j (hargs_len ▸ hj) (by rw [tupToCanon64s_length]; exact hj)
      simpa only [UInt32.toNat_zero, Nat.zero_add] using h'
    refine emitOp0_spec (symName := symName) (h := h)
      (k := k + (if cur.lblId = 0 then 0 else 1) + (toAmd64Program symName pLoad).length)
      (post := fnPost0 h rs Q X s0 ra0 n nX Rf) op hvalid hin hwp hprog1.append.2
      fun s2 ⟨rv, hsingle, hrax, hm2⟩ hfr2 => ?_
    rw [hemit_eq, List.length_append, ← Nat.add_assoc] at hfin
    exact hfin mCurMem s2 (rv, ())
      (singleRetPost0_pushTup (K := fun vs' => wp0 Γ symName rs vs' ls Q X cont mCurMem)
        hvalid hsingle)
      (fnFrameInv0_weaken_scratchAndAbi hfr1' hfr2 hm2) ⟨hrax, trivial⟩

theorem umulw_run_ok {h : Host} {symName : Sym0 → Sym} {Γ : Env} {ctx : LegalCtx0}
    {fnIdx : UInt32} {fnMaxJump : Nat} {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0}
    {curPre : PreItem0} {pw₂ : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {w₂ : List RegaTask0} {mCur : TaskMeta0} {m₂ : List TaskMeta0}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {rs : List Ty0} {Q : Post (ty0ListToTy rs)} {X : XPost}
    {s0 : MachineData} {ra0 : Int64} {n nX : Nat} {Rf : Mem 64 → Prop} {ns : UInt32}
    {a b : Arg0} {cont : TFlat0} {k : Nat} {fuel : UInt32}
    {mCurMem : Mem 64} {s : MachineData} {σ : List (BitVec 64)}
    (hnd : cur.node = .let2Umulw64 a b cont)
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
  have hm := head_task_meta11a hinv
  have hcab : checkArg0 mCur.vT .b64 a = true ∧ checkArg0 mCur.vT .b64 b = true := by
    have hi := wfNode0_inv hm.2.1; rw [hnd] at hi; exact hi
  have hva := wfNode0_nodeArgsInVenv0 hm.2.1; rw [← hm.1, hnd] at hva
  have hlive_a := live_single_arg11a hinv
    (fun idx he => by rw [hnd]; exact nodeArgsUses0_pos_lin_term (Or.inl he)) hva.1
  have hlive_b := live_single_arg11a hinv
    (fun idx he => by rw [hnd]; exact nodeArgsUses0_pos_lin_term (Or.inr he)) hva.2
  rw [hnd, wp0_let2Umulw64] at hwp
  refine straightLine_run_ok (retTys := [.b64, .b64]) (kNode := cont)
    (by rw [hnd]; rfl) (by rw [hnd]; rfl) (by rw [hnd]; rfl)
    (fun _ _ _ he => by rw [hnd] at he; cases he) (fun _ _ he => by rw [hnd] at he; cases he)
    hfuel hns_eq hinv hlen_pw hlen_mw hcode hu hag hgl hc_node hih
    fun hprog1 hvsl0 hfin => ?_
  cases hea : evalArg0Ty vs (.bits 64) a with
  | none => rw [hea] at hwp; exact False.elim hwp
  | some va =>
    rw [hea] at hwp
    cases heb : evalArg0Ty vs (.bits 64) b with
    | none => rw [heb] at hwp; exact False.elim hwp
    | some vb =>
      rw [heb] at hwp
      have ha := argSlotVal64_of_evalArg0Ty hcab.1 hag hea hlive_a
      have hb := argSlotVal64_of_evalArg0Ty hcab.2 hag heb hlive_b
      have hemit_eq : emitLinNode0 cur
          { regaPrependLbl0 cur { st with revDirs := [] } ctrl with revDirs := [] } =
          emitLinUmulw0 a b cur { st with revDirs := [] } := by
        dsimp only [emitLinNode0, emitLinMem0]; rw [hnd]; dsimp only [emitLinUmulw0]; rw [hvsl0]
      rw [hemit_eq] at hprog1 hfin
      exact emitLinUmulw0_spec (symName := symName) (h := h)
        (k := k + (if cur.lblId = 0 then 0 else 1)) (post := fnPost0 h rs Q X s0 ra0 n nX Rf)
        a b cur st ha hb hwp (fnFrameInv0_mem_slots hfr) hprog1
        fun s2 ⟨lo, hi, hP, hrax, hrdx, hm2⟩ hfr2 =>
          hfin mCurMem s2 (lo, hi, ()) hP
            (fnFrameInv0_weaken_scratchAndAbi hfr hfr2 hm2) ⟨hrax, hrdx, trivial⟩

theorem load_run_ok {h : Host} {symName : Sym0 → Sym} {Γ : Env} {ctx : LegalCtx0}
    {fnIdx : UInt32} {fnMaxJump : Nat} {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0}
    {curPre : PreItem0} {pw₂ : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {w₂ : List RegaTask0} {mCur : TaskMeta0} {m₂ : List TaskMeta0}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {rs : List Ty0} {Q : Post (ty0ListToTy rs)} {X : XPost}
    {s0 : MachineData} {ra0 : Int64} {n nX : Nat} {Rf : Mem 64 → Prop} {ns : UInt32}
    {t : Ty0} {addr : Arg0} {cont : TFlat0} {k : Nat} {fuel : UInt32}
    {mCurMem : Mem 64} {s : MachineData} {σ : List (BitVec 64)}
    (hnd : cur.node = .load t addr cont)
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
  have hm := head_task_meta11a hinv
  have hcaddr : checkArg0 mCur.vT .b64 addr = true := by
    have hi := wfNode0_inv hm.2.1; rw [hnd] at hi; exact hi
  have hva := wfNode0_nodeArgsInVenv0 hm.2.1; rw [← hm.1, hnd] at hva
  have hlive := live_single_arg11a hinv
    (fun idx he => by rw [hnd]; exact nodeArgsUses0_pos_lin_term he) hva
  rw [hnd, wp0_load] at hwp
  refine straightLine_run_ok (retTys := [t]) (kNode := cont)
    (by rw [hnd]; rfl) (by rw [hnd]; rfl) (by rw [hnd]; rfl)
    (fun _ _ _ he => by rw [hnd] at he; cases he) (fun _ _ he => by rw [hnd] at he; cases he)
    hfuel hns_eq hinv hlen_pw hlen_mw hcode hu hag hgl hc_node hih
    fun hprog1 hvsl0 hfin => ?_
  cases hea : evalArg0Ty vs (.bits 64) addr with
  | none => rw [hea] at hwp; exact False.elim hwp
  | some addrVal =>
    rw [hea] at hwp
    obtain ⟨v, hlv, hwp'⟩ := hwp
    have ha := argSlotVal64_of_evalArg0Ty hcaddr hag hea hlive
    have hlv_s := loadVal_frame (sep_load_frame11a hfr.2.2.2) hlv
    have hemit_eq : emitLinNode0 cur
        { regaPrependLbl0 cur { st with revDirs := [] } ctrl with revDirs := [] } =
        pushDRR0 2 (tyWidth0 t) .rax .rdi (emitLoadArg0 .rdi addr cur.venv st.vslot []) := by
      dsimp only [emitLinNode0, emitLinMem0]; rw [hnd, hvsl0]
    rw [hemit_eq] at hprog1 hfin
    exact emitLinLoad0_spec (symName := symName) (h := h)
      (k := k + (if cur.lblId = 0 then 0 else 1)) (post := fnPost0 h rs Q X s0 ra0 n nX Rf)
      t addr cur st ha hlv_s (fnFrameInv0_mem_slots hfr) hprog1 fun s2 ⟨hrax, hm2⟩ hfr2 =>
      hfin mCurMem s2 (v, ()) hwp' (fnFrameInv0_weaken_scratchAndAbi hfr hfr2 hm2) ⟨hrax, trivial⟩

theorem store_run_ok {h : Host} {symName : Sym0 → Sym} {Γ : Env} {ctx : LegalCtx0}
    {fnIdx : UInt32} {fnMaxJump : Nat} {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0}
    {curPre : PreItem0} {pw₂ : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {w₂ : List RegaTask0} {mCur : TaskMeta0} {m₂ : List TaskMeta0}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {rs : List Ty0} {Q : Post (ty0ListToTy rs)} {X : XPost}
    {s0 : MachineData} {ra0 : Int64} {n nX : Nat} {Rf : Mem 64 → Prop} {ns : UInt32}
    {t : Ty0} {val addr : Arg0} {cont : TFlat0} {k : Nat} {fuel : UInt32}
    {mCurMem : Mem 64} {s : MachineData} {σ : List (BitVec 64)}
    (hnd : cur.node = .store t val addr cont)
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
  have hm := head_task_meta11a hinv
  have hcva : checkArg0 mCur.vT t val = true ∧ checkArg0 mCur.vT .b64 addr = true := by
    have hi := wfNode0_inv hm.2.1; rw [hnd] at hi; exact hi
  have hva := wfNode0_nodeArgsInVenv0 hm.2.1; rw [← hm.1, hnd] at hva
  have hlive_val := live_single_arg11a hinv
    (fun idx he => by rw [hnd]; exact nodeArgsUses0_pos_lin_term (Or.inl he)) hva.1
  have hlive_addr := live_single_arg11a hinv
    (fun idx he => by rw [hnd]; exact nodeArgsUses0_pos_lin_term (Or.inr he)) hva.2
  rw [hnd, wp0_store] at hwp
  refine straightLine_run_ok (retTys := []) (kNode := cont)
    (by rw [hnd]; rfl) (by rw [hnd]; rfl) (by rw [hnd]; rfl)
    (fun _ _ _ he => by rw [hnd] at he; cases he) (fun _ _ he => by rw [hnd] at he; cases he)
    hfuel hns_eq hinv hlen_pw hlen_mw hcode hu hag hgl hc_node hih
    fun hprog1 hvsl0 hfin => ?_
  cases hev_v : evalArg0Ty vs (ty0ToTy t) val with
  | none => rw [hev_v] at hwp; exact False.elim hwp
  | some v =>
    rw [hev_v] at hwp
    cases hev_a : evalArg0Ty vs (.bits 64) addr with
    | none => rw [hev_a] at hwp; exact False.elim hwp
    | some addrVal =>
      rw [hev_a] at hwp
      obtain ⟨hok, hwp'⟩ := hwp
      have hv := argSlotVal64_of_evalArg0Ty hcva.1 hag hev_v hlive_val
      have ha := argSlotVal64_of_evalArg0Ty hcva.2 hag hev_a hlive_addr
      have hs_mem := sep_load_frame11a hfr.2.2.2
      have hok_s := storeOk_frame hs_mem hok
      have hemit_eq : emitLinNode0 cur
          { regaPrependLbl0 cur { st with revDirs := [] } ctrl with revDirs := [] } =
          emitLinStore0 t val addr cur { st with revDirs := [] } := by
        dsimp only [emitLinNode0, emitLinMem0]; rw [hnd]; dsimp only [emitLinStore0]; rw [hvsl0]
      rw [hemit_eq] at hprog1 hfin
      refine emitLinStore0_spec (symName := symName) (h := h)
        (k := k + (if cur.lblId = 0 then 0 else 1)) (post := fnPost0 h rs Q X s0 ra0 n nX Rf)
        t val addr cur st hv ha hok_s (fnFrameInv0_mem_slots hfr) hprog1 fun s2 hm2 hfr2 => ?_
      have hrsp2 : s2.regs.get64 .rsp = s.regs.get64 .rsp :=
        hfr2.1 .rsp rsp_not_mem_scratchAndAbi
      have hfr2' : FnFrameInv0 ns s0 ra0 n Rf (storeMem mCurMem (ty0ToTy t) addrVal v) s2 σ :=
        ⟨hfr.1, hrsp2.trans hfr.2.1,
          fun r hr => (hfr2.1 r (calleeSaved_not_mem_scratchAndAbi r hr)).trans (hfr.2.2.1 r hr),
          by rw [hm2, hrsp2]; exact sep_store_frame11a (storeMem_frame hs_mem hok v)⟩
      exact hfin (storeMem mCurMem (ty0ToTy t) addrVal v) s2 () hwp' hfr2' trivial

theorem call_run_ok {h : Host} {symName : Sym0 → Sym} {Γ : Env} {ctx : LegalCtx0}
    {fnIdx : UInt32} {fnMaxJump : Nat} {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0}
    {curPre : PreItem0} {pw₂ : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {w₂ : List RegaTask0} {mCur : TaskMeta0} {m₂ : List TaskMeta0}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {rs : List Ty0} {Q : Post (ty0ListToTy rs)} {X : XPost}
    {s0 : MachineData} {ra0 : Int64} {n nX : Nat} {Rf : Mem 64 → Prop} {ns : UInt32}
    {fnSym : Sym0} {as bs : List Ty0} {args : List Arg0} {cont : TFlat0} {k : Nat} {fuel : UInt32}
    {mCurMem : Mem 64} {s : MachineData} {σ : List (BitVec 64)}
    (hnd : cur.node = .call fnSym as bs args cont)
    (hn_bd : n + 8 ≤ 2 ^ 64) (hsp0 : x64ScalarTarget.frameSpec.spEntry (s0.regs.get64 .rsp))
    (hc_node : NodeContracts0 h symName Γ ctx ns n nX cur.node)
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
  have hm := head_task_meta11a hinv
  have hcw : as.length ≤ 6 ∧ bs.length ≤ 7 ∧ checkArgs0 mCur.vT as args = true := by
    have hi := wfNode0_inv hm.2.1; rw [hnd] at hi; exact hi
  obtain ⟨bound, hbd_le, _, hfspec⟩ := (hnd ▸ hc_node : NodeContracts0 h symName Γ ctx ns n nX
    (.call fnSym as bs args cont)).1
  have hargs_len : args.length = as.length := (checkArgs0_spec hcw.2.2).1.symm
  have hargs_ok : ∀ a ∈ args, ∀ idx, a = .var idx → idx.toNat < cur.venv.length := by
    have hva := wfNode0_nodeArgsInVenv0 hm.2.1; rw [← hm.1, hnd] at hva; exact hva
  have hlive := taskMetaOk0_args_live hinv (fun a ha idx heq => by
    rw [hnd]; exact nodeArgsUses0_pos_lin_term (heq ▸ ha)) hargs_ok
  rw [hnd, wp0_call] at hwp
  refine straightLine_run_ok (retTys := bs) (kNode := cont)
    (by rw [hnd]; rfl) (by rw [hnd]; rfl) (by rw [hnd]; rfl)
    (fun _ _ _ he => by rw [hnd] at he; cases he) (fun _ _ he => by rw [hnd] at he; cases he)
    hfuel hns_eq hinv hlen_pw hlen_mw hcode hu hag hgl hc_node hih
    fun hprog1 hvsl0 hfin => ?_
  cases hev : evalArgs0Ty vs (ty0ListToTy as) args with
  | none => rw [hev] at hwp; exact False.elim hwp
  | some argv =>
    rw [hev] at hwp
    obtain ⟨P, E, hΓ, hP_cont, hE_exit⟩ := hwp
    have hvals := argsSlotVal64_of_evalArgs0Ty hcw.2.2 hag hev hlive
    let dLoad := loadRegArgs0 (LoadCfg0.mk false true cur.venv st.vslot) as args 0 []
    have hemit_eq :
        toAmd64Program symName (emitFwd0 (emitLinNode0 cur
          { regaPrependLbl0 cur { st with revDirs := [] } ctrl with revDirs := [] })) =
          toAmd64Program symName (emitFwd0 dLoad) ++ x64Frame.call (symName fnSym) := by
      dsimp only [emitLinNode0]; rw [hnd]; dsimp only
      rw [hvsl0, emitFwd0_cons, toAmd64Program_append]; rfl
    rw [hemit_eq] at hprog1 hfin
    rw [List.length_append, ← Nat.add_assoc] at hfin
    refine loadRegArgs0_spec (symName := symName) (h := h)
      (k := k + (if cur.lblId = 0 then 0 else 1)) (post := fnPost0 h rs Q X s0 ra0 n nX Rf)
      (LoadCfg0.mk false true cur.venv st.vslot) as args 0 (vals := tupToCanon64s as argv)
      (fun h => by cases h) (by rw [UInt32.toNat_zero, Nat.zero_add, hargs_len]; exact hcw.1)
      (fun _ => ⟨hargs_len.symm, fun j hj1 hj2 => tupToCanon64s_canon_ok as argv j hj1 hj2⟩)
      hvals (fnFrameInv0_mem_slots hfr) hprog1.append.1 fun s1 ⟨hm1, hregs1⟩ hfr1 => ?_
    have hfr1' := fnFrameInv0_weaken_scratchAndAbi hfr hfr1 hm1
    have hargs1 : x64ScalarTarget.ArgsIn argv s1 :=
      (argsIn_ty0_iff hcw.1 argv s1).mpr (tupAbiHolds0_of_regs false 0 as argv s1 fun j hj => by
        have h' := hregs1 j (hargs_len ▸ hj) (by rw [tupToCanon64s_length]; exact hj)
        simpa only [UInt32.toNat_zero, Nat.zero_add] using h')
    let k_call := k + (if cur.lblId = 0 then 0 else 1) +
      (toAmd64Program symName (emitFwd0 dLoad)).length
    let k_ret := k_call + (x64Frame.call (symName fnSym)).length
    let G_call :=
      array64 (s1.regs.get64 .rsp) σ ⋆ Eq mCurMem ⋆
      x64ScalarFramePreds.Saved (s0.regs.get64 .rsp) ra0 ns.toNat ⋆
      region (((s0.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize ns.toNat)) - 8#64) -
        BitVec.ofNat 64 bound) bound ⋆
      region (s0.regs.get64 .rsp - BitVec.ofNat 64 n)
        (n - x64FrameSize ns.toNat - 8 - bound) ⋆ Rf
    have hmem_call :
        s1.dmem =⋆ region (s1.regs.get64 .rsp - BitVec.ofNat 64 x64Frame.raBytes)
          x64Frame.raBytes ⋆ G_call := by
      have hm_ent := fnFrameInv0_mem_entry hfr1'
      rw [call_split_frame_region hbd_le hn_bd] at hm_ent
      have hrsp_eq : s1.regs.get64 .rsp - BitVec.ofNat 64 x64Frame.raBytes =
          (s0.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize ns.toNat)) - 8#64 := by
        rw [hfr1'.2.1]
      rw [hrsp_eq]; exact sep_call_pre11a hm_ent
    refine x64ScalarTarget.frameSpec.call_spec hprog1.append.2 hmem_call
      fun s2 hrsp2 hfr2 hra2 hm2 => ?_
    have hargs2 : x64ScalarTarget.ArgsIn argv s2 :=
      (argsIn_ty0_iff hcw.1 argv s2).mpr
        (tupAbiHolds0_frame (fun r hr => hfr2.1 r hr)
          (fun _ _ hm => abiRegAt0_not_in_rsp_scratch false _ hm)
          ((argsIn_ty0_iff hcw.1 argv s1).mp hargs1))
    have hrsp2' : s2.regs.get64 .rsp = s1.regs.get64 .rsp - 8#64 := hrsp2
    have hrsp2_eq : s2.regs.get64 .rsp =
        (s0.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize ns.toNat)) - 8#64 := by
      rw [hrsp2', hfr1'.2.1]
    have hsp2 : x64ScalarTarget.frameSpec.spEntry (s2.regs.get64 .rsp) :=
      hrsp2_eq ▸ x64ScalarTarget.frameSpec.spEntry_call (s0.regs.get64 .rsp) ns.toNat hsp0
    let F_call :=
      x64ScalarFramePreds.Saved (s0.regs.get64 .rsp) ra0 ns.toNat ⋆
      array64 (s1.regs.get64 .rsp) σ ⋆
      region (s0.regs.get64 .rsp - BitVec.ofNat 64 n) (n - x64FrameSize ns.toNat - 8 - bound)
    have hmem2_cal :
        s2.dmem =⋆ Eq mCurMem ⋆
          x64ScalarTarget.Entry (s2.regs.get64 .rsp) (x64ScalarMach.addrOf h k_ret) bound ⋆
          (F_call ⋆ Rf) := by
      change s2.dmem =⋆ Eq mCurMem ⋆
        (region (s2.regs.get64 .rsp - BitVec.ofNat 64 bound) bound ⋆
          x64ScalarFramePreds.RetAddr (s2.regs.get64 .rsp) (x64ScalarMach.addrOf h k_ret)) ⋆
        (F_call ⋆ Rf)
      have hm2' : (s2.dmem =⋆ x64ScalarFramePreds.RetAddr (s2.regs.get64 .rsp)
          (x64ScalarMach.addrOf h k_ret) ⋆ G_call) := hm2
      rw [hrsp2_eq] at hm2' ⊢; exact sep_call_entry11a hm2'
    refine eventually_trans _ _ _ _
      (hfspec argv mCurMem P E hΓ s2 (x64ScalarMach.addrOf h k_ret) (F_call ⋆ Rf)
        hargs2 hra2 hsp2 hmem2_cal) fun st_ret hst => ?_
    rcases hst with ⟨hpc, rets, mRet, hP, hrets, hrest, hm_ret⟩ |
      ⟨sym', cs, xs, mRet, hX, hdef', hpc', hargs', hsp', ra', n', F, hnx, hnbd, hra', hm'⟩
    · have hrest2 : st_ret.data.regs.get64 .rsp = s2.regs.get64 .rsp + 8#64 := hrest.2
      have hrsp_ret : st_ret.data.regs.get64 .rsp =
          s0.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize ns.toNat) := by
        rw [hrest2, hrsp2', hfr1'.2.1, BitVec.sub_add_cancel]
      have hcs_ret : ∀ r ∈ x64Frame.calleeSaved,
          st_ret.data.regs.get64 r = s0.regs.get64 r := fun r hr =>
        (hrest.1 r hr).trans
          ((hfr2.1 r (calleeSaved_not_in_rsp_scratch r hr)).trans (hfr1'.2.2.1 r hr))
      have hm_ret' : FnFrameInv0 ns s0 ra0 n Rf mRet st_ret.data σ := by
        refine ⟨hfr1'.1, hrsp_ret, hcs_ret, ?_⟩
        have h1 : (st_ret.data.dmem =⋆ Eq mRet ⋆
            region (s2.regs.get64 .rsp - BitVec.ofNat 64 bound) (bound + 8) ⋆
            (F_call ⋆ Rf)) := hm_ret
        rw [hrsp2_eq] at h1
        have h1' := sep_call_exit1_11a h1
        rw [call_reconstruct_frame_region hbd_le hn_bd, hfr1'.2.1, ← hrsp_ret] at h1'
        exact h1'
      have hst_eta : st_ret = ⟨st_ret.data, st_ret.pc⟩ := by cases st_ret; rfl
      rw [hst_eta, show st_ret.pc = x64ScalarMach.addrOf h k_ret from hpc]
      exact hfin mRet st_ret.data rets (hP_cont rets mRet hP) hm_ret'
        ((retsIn_ty0_iff hcw.2.1 rets st_ret.data).mp hrets)
    · exact Eventually.done st_ret (Or.inr ⟨sym', cs, xs, mRet, hE_exit sym' cs xs mRet hX,
        hdef', hpc', hargs', hsp', ra', n', F ⋆ F_call, hnx, hnbd, hra', sep_call_err11a hm'⟩)

end LeanQbe.T.Bootstrap0
