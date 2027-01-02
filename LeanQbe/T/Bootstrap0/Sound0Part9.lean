module

public import LeanQbe.T.Bootstrap0.Sound0Part9a
import LeanQbe.T.TargetLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Amd64.FrameLemmas

/-!
# Bootstrap Stage B (`Sound0Part9`): `Rega0` Monotonicity, Slicing, & Entry Runners

Proves `SlotsAgree0` preservation (`regaStep0_clean_append`, `regaStep0_st_mono`),
worklist slicing (`regaStep0_prefix_split`), `GlEntriesSem0` preservation, and
`bindEntryArgs0_run_spec`, building on `Sound0Part9a`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Bootstrap0

open LeanQbe.T
open LeanQbe.T.Amd64
open Kraken.X64
open Std Std.ExtHashMap

private theorem lt32_of_lt31_9b {n : Nat} (h : n < 2 ^ 31) : n < 2 ^ 32 :=
  Nat.lt_trans h (by decide)
private theorem add_lt_left9 {a b c : Nat} (h : a + b < c) : a < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_right a b) h
private theorem add_le_left9 {a b c : Nat} (h : a + b = c) : a ≤ c := h ▸ Nat.le_add_right a b
private theorem add_add_lt_left9 {a b c d : Nat} (h : a + (b + c) < d) : a + b < d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right b c) a) h
private theorem add_succ_comm9 (a b : Nat) : a + (b + 1) = a + 1 + b := by
  rw [Nat.add_comm b 1, ← Nat.add_assoc]
private theorem add_le_lt9 {a b c d : Nat} (h1 : b ≤ c) (h2 : a + c < d) : a + b < d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left h1 a) h2
private theorem u32_ne_zero_of_pos9 {x : UInt32} (h : 0 < x.toNat) : x ≠ 0 :=
  fun hz => Nat.ne_of_gt h (by rw [hz]; rfl)
private theorem u32_sub1_eq_of_succ9 {x : UInt32} {m : Nat} (h : x.toNat = m + 1) :
    (x - 1).toNat = m := by
  rw [u32_sub1_toNat7 (h ▸ Nat.zero_lt_succ m), h]; exact Nat.add_sub_cancel m 1
private theorem le_sub1_of_add1_le9 {a b : Nat} (h : a + 1 ≤ b) : a ≤ b - 1 :=
  Nat.le_sub_of_add_le h
private theorem sub1_sub_eq9 (a b : Nat) : a - 1 - b = a - (b + 1) := by
  rw [Nat.sub_sub, Nat.add_comm]

private theorem spineUses0_ge_nodeArgsUses0 (vid : UInt32) (venv : List UInt32) (nv : UInt32)
    (n : TFlat0) : nodeArgsUses0 vid venv n ≤ spineUses0 vid venv nv n := by
  cases n with
  | let1 _ _ _ | let2Umulw64 _ _ _ | load _ _ _ | store _ _ _ _ | call _ _ _ _ _ =>
    exact Nat.le_add_right _ _
  | _ => exact Nat.le_refl _

theorem liveInTask0_of_nodeArg {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest : List RegaTask0} {mCur : TaskMeta0} {restMeta : List TaskMeta0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: restPre) seenJnz st ctrl
      (cur :: rest) (mCur :: restMeta))
    {idx : UInt32} (hidx : idx.toNat < cur.venv.length)
    (huse : 0 < nodeArgsUses0 (listGetU32 cur.venv idx) cur.venv cur.node) :
    LiveInTask0 preRes.escaped preSt st curPre cur (listGetU32 cur.venv idx).toNat := by
  have hcur_ok := h.items_ok 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  dsimp only [List.getElem_cons_zero] at hcur_ok
  obtain ⟨hpn, hpv, _, hvlt, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hcur_ok
  let vid := listGetU32 cur.venv idx
  have hvid_mem : vid ∈ cur.venv := by
    dsimp only [vid]; rw [listGetU32_eq_listGetD]; exact listGetD_mem hidx
  have hvid_lt : vid.toNat < st.nextVid.toNat := hvlt vid hvid_mem
  have hvid_res : vid.toNat < preRes.nextVid.toNat :=
    Nat.lt_of_lt_of_le hvid_lt (add_le_left9 h.preRes_uses_lt_bd)
  have hvid_eq : UInt32.ofNat vid.toNat = vid := UInt32.ofNat_toNat
  rcases h.preRes_es_bit vid.toNat hvid_res with he0 | he1
  · right
    have hsub := preRunAux0_sub_active h.pre_inv h.pre_run
    have hsc : curPre.scope.toNat = preSt.defScope.getD vid.toNat 0 := by
      by_cases he : curPre.scope.toNat = preSt.defScope.getD vid.toNat 0
      · exact he
      · exfalso
        have h0 := hsub.2 vid.toNat (h.st_nv ▸ hvid_lt) he0 curPre List.mem_cons_self
        simp only [he, ↓reduceIte] at h0
        rw [hpn, hpv, ← h.st_nv, hvid_eq] at h0
        have h1 := spineUses0_le_astUses0 cur.node vid cur.venv st.nextVid
        have h2 := spineUses0_ge_nodeArgsUses0 vid cur.venv st.nextVid cur.node
        exact absurd (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le huse h2) h1)
          (Nat.not_lt_of_le (Nat.le_of_eq h0))
    have hact : ActiveDefScope0 preSt (curPre :: restPre) vid.toNat :=
      ⟨h.st_nv ▸ hvid_lt, curPre, List.mem_cons_self, hsc⟩
    have hru := h.st_rem_active vid.toNat hvid_lt he0 hact
    rw [hvid_eq, ← h.st_nv] at hru
    have hss :
        sameScopeSpineSum0 vid (preSt.defScope.getD vid.toNat 0) st.nextVid (curPre :: restPre) =
          (if preSt.defScope.getD vid.toNat 0 = curPre.scope.toNat then
            spineUses0 vid curPre.venv st.nextVid curPre.node
          else 0) +
          sameScopeSpineSum0 vid (preSt.defScope.getD vid.toNat 0) st.nextVid restPre := rfl
    simp only [hsc.symm, ↓reduceIte] at hss
    rw [hpn, hpv] at hss
    have hge := spineUses0_ge_nodeArgsUses0 vid cur.venv st.nextVid cur.node
    refine ⟨he0, hsc, ?_⟩
    rw [hru, ← hsc, hss]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le huse hge) (Nat.le_add_right _ _)
  · left; exact ⟨he1, hvid_eq.symm ▸ hvid_mem⟩

private theorem argUses0_self_pos9 (venv : List UInt32) (idx : UInt32) :
    0 < argUses0 (listGetU32 venv idx) venv (.var idx) := by
  dsimp only [argUses0]; rw [ite_eq_left_iff.mpr fun h => absurd rfl h]; exact Nat.zero_lt_one

theorem nodeArgsUses0_pos_of_mem {venv : List UInt32} {args : List Arg0} {idx : UInt32}
    (ha : .var idx ∈ args) : 0 < argsUses0 (listGetU32 venv idx) venv args := by
  induction args with
  | nil => nomatch ha
  | cons a rest ih =>
    rcases List.mem_cons.mp ha with rfl | hb
    · exact Nat.add_pos_left (argUses0_self_pos9 venv idx) _
    · exact Nat.add_pos_right _ (ih hb)

theorem nodeArgsUses0_pos_lin_term {venv : List UInt32} {node : TFlat0} {idx : UInt32} :
    (match node with
     | .let1 _ args _ | .call _ _ _ args _ | .tailCall _ _ args
     | .jump _ args | .ret args | .exit _ _ args => .var idx ∈ args
     | .let2Umulw64 a b _ | .store _ a b _ => a = .var idx ∨ b = .var idx
     | .load _ a _ | .jnz a _ _ => a = .var idx
     | _ => False) →
    0 < nodeArgsUses0 (listGetU32 venv idx) venv node := by
  intro hm
  cases node with
  | let1 _ args _ | call _ _ _ args _ | tailCall _ _ args
  | jump _ args | ret args | exit _ _ args =>
    exact nodeArgsUses0_pos_of_mem hm
  | let2Umulw64 a b _ | store _ a b _ =>
    rcases hm with rfl | rfl
    · exact Nat.add_pos_left (argUses0_self_pos9 venv idx) _
    · exact Nat.add_pos_right _ (argUses0_self_pos9 venv idx)
  | load _ a _ | jnz a _ _ =>
    subst hm; exact argUses0_self_pos9 venv idx
  | hlt | group _ _ => exact False.elim hm

theorem slotsAgree0_after_rel_drop_none (esc : Array Nat) (preSt : PreSt0)
    {st st' : RegaSt0} {p : PreItem0} {t t' : RegaTask0} {vT : List Ty0}
    {vs : List ((ty : Ty) × Val ty)} {σ : List (BitVec 64)}
    (hag : SlotsAgree0 esc preSt st p t vT vs σ)
    (htv : t'.venv = t.venv)
    (hvsl : ∀ v < st.nextVid.toNat,
      arrGetU0 st'.vslot (UInt32.ofNat v) = arrGetU0 st.vslot (UInt32.ofNat v))
    (hvlt : ∀ v ∈ t.venv, v.toNat < st.nextVid.toNat)
    (hlive : ∀ v < st.nextVid.toNat,
      LiveInTask0 esc preSt st' p t' v → LiveInTask0 esc preSt st p t v) :
    SlotsAgree0 esc preSt st' p t' vT vs σ := by
  obtain ⟨hv_len, henv, hslot⟩ := hag
  refine ⟨by rw [htv]; exact hv_len, henv, fun idx hi hlv => ?_⟩
  have hi_old : idx < t.venv.length := htv ▸ hi
  have hvid_eq : t'.venv[idx]'hi = t.venv[idx]'hi_old := by
    rcases t with ⟨_, _, _, _, _, _⟩
    rcases t' with ⟨_, _, _, _, _, _⟩
    dsimp only at htv ⊢; subst htv; rfl
  have hvid_lt : (t.venv[idx]'hi_old).toNat < st.nextVid.toNat := hvlt _ (List.getElem_mem _)
  rw [hvid_eq] at hlv ⊢
  have hlv_old := hlive _ hvid_lt hlv
  obtain ⟨hsl, hvs, ht, hcanon⟩ := hslot idx hi_old hlv_old
  have hv_e := hvsl _ hvid_lt
  rw [UInt32.ofNat_toNat] at hv_e
  rw [hv_e]
  exact ⟨hsl, hvs, ht, hcanon⟩

theorem regaPrependLbl0_clean (cur : RegaTask0) (st : RegaSt0) (ctrl : CtrlSt0) :
    let p0 := regaPrependLbl0 cur { st with revDirs := [] } ctrl
    regaPrependLbl0 cur st ctrl = { p0 with revDirs := p0.revDirs ++ st.revDirs } := by
  dsimp only [regaPrependLbl0]
  by_cases h0 : cur.lblId = 0 <;> simp only [h0, ↓reduceIte, List.nil_append, List.singleton_append]

private theorem regaPrepGroup0_clean_acc :
    ∀ (bs : List (List Ty0 × TFlat0)) (venv : List UInt32) (gp : GroupPrepOut0)
      (d : List Dir0),
      regaPrepGroup0 bs venv { gp with st := { gp.st with revDirs := gp.st.revDirs ++ d } } =
      let r := regaPrepGroup0 bs venv gp
      { r with st := { r.st with revDirs := r.st.revDirs ++ d } } := by
  intro bs
  induction bs with
  | nil => intro _ _ _; rfl
  | cons p bs ih =>
    intro venv gp d; rcases p with ⟨pts, b⟩
    have hbb : ∀ ts v (s0 : RegaSt0) f n d',
        bindBlockParams0 ts v { s0 with revDirs := s0.revDirs ++ d' } f n =
          let bb := bindBlockParams0 ts v s0 f n
          { bb with st := { bb.st with revDirs := bb.st.revDirs ++ d' } } := by
      intro ts
      induction ts with
      | nil => intro _ _ _ _ _; rfl
      | cons _ _ ihb =>
        intro v s0 f n d'
        dsimp only [bindBlockParams0, bindOneBlockSlot0]
        let s1 : RegaSt0 :=
          { s0 with
            nextVid := s0.nextVid + 1
            maxSlots := (allocSlot0 f n s0.maxSlots).maxSlots
            vslot := s0.vslot.push (allocSlot0 f n s0.maxSlots).slot.toNat }
        exact ihb (s0.nextVid :: v) s1
          (allocSlot0 f n s0.maxSlots).free (allocSlot0 f n s0.maxSlots).nxt d'
    dsimp only [regaPrepGroup0, prepOneBlock0, prepOneBind0, prepFinishBlock0, prepUpdCtrl0]
    rw [hbb]
    let bb := bindBlockParams0 pts venv gp.st gp.free gp.nxt
    let slots := slotsOfVids0 (tyLenU0 pts 0) bb.venv bb.st.vslot []
    let ctrl1 : CtrlSt0 :=
      CtrlSt0.mk gp.ctrl.fnIdx (gp.ctrl.nextLbl + 1) (gp.ctrl.lblSlots.push slots)
    let gm1 : GroupMeta0 := GroupMeta0.mk gp.ctrl.nextLbl b bb.venv
    let gp1 : GroupPrepOut0 :=
      GroupPrepOut0.mk (gp.ctrl.nextLbl :: gp.lenv) bb.st ctrl1 bb.free bb.nxt
        (gm1 :: gp.metas)
    exact ih venv gp1 d

private theorem regaEnqueueGroup0_append (lenv' free : List UInt32) (nxt : UInt32) :
    ∀ (metas : List GroupMeta0) (w₁ w₂ : List RegaTask0),
      regaEnqueueGroup0 metas lenv' free nxt (w₁ ++ w₂) =
        regaEnqueueGroup0 metas lenv' free nxt w₁ ++ w₂
  | [], _, _ => rfl
  | _ :: rest, w₁, w₂ => by
    dsimp only [regaEnqueueGroup0]
    rw [← List.cons_append]
    exact regaEnqueueGroup0_append lenv' free nxt rest _ w₂

theorem stepLinear0_clean_append (esc : Array Nat) (task : RegaTask0) (p0 : RegaSt0)
    (d : List Dir0) (ctrl : CtrlSt0) (w₁ w₂ : List RegaTask0) :
    let ls0 := stepLinear0 esc task p0 ctrl w₁
    let ls := stepLinear0 esc task { p0 with revDirs := p0.revDirs ++ d } ctrl (w₁ ++ w₂)
    ls.work = ls0.work ++ w₂ ∧ ls.ctrl = ls0.ctrl ∧
    ls.st = { ls0.st with revDirs := ls0.st.revDirs ++ d } := by
  dsimp only [stepLinear0, stepLinBindPush0, linBindPush0]
  obtain ⟨hl1, _⟩ := emitLinNode0_acc task { p0 with revDirs := p0.revDirs ++ d }
  obtain ⟨hl0, _⟩ := emitLinNode0_acc task p0
  have hl : emitLinNode0 task { p0 with revDirs := p0.revDirs ++ d } =
      emitLinNode0 task p0 ++ d := by
    rw [hl1, hl0]
    change emitLinNode0 task { p0 with revDirs := [] } ++ (p0.revDirs ++ d) =
      (emitLinNode0 task { p0 with revDirs := [] } ++ p0.revDirs) ++ d
    simp only [List.append_assoc]
  let rr := relNodeArgs0 esc p0.vslot task.venv task.node (RelRes0.mk p0.remUses task.freeSlots)
  have hbr := bindRetsN0_revDirs esc (linCnt0 task.node).toNat (linCnt0 task.node) 0
    ⟨task.venv, { p0 with remUses := rr.remUses, revDirs := emitLinNode0 task p0 },
      rr.free, task.nextSlot⟩ rfl
  have hbr_s := bindRetsN0_revDirs esc (linCnt0 task.node).toNat (linCnt0 task.node) 0
    ⟨task.venv, { p0 with remUses := rr.remUses, revDirs := emitLinNode0 task p0 ++ d },
      rr.free, task.nextSlot⟩ rfl
  dsimp only [relAndUpdateSt0] at *
  rw [hl]
  let bz := { p0 with remUses := rr.remUses, revDirs := [] }
  let stA : RegaSt0 := { p0 with remUses := rr.remUses, revDirs := emitLinNode0 task p0 ++ d }
  let stB : RegaSt0 := { p0 with remUses := rr.remUses, revDirs := emitLinNode0 task p0 }
  have hbz_eq : { stA with revDirs := [] } = bz := rfl
  have hbz_eq0 : { stB with revDirs := [] } = bz := rfl
  refine ⟨?_, rfl, ?_⟩
  · rw [← List.cons_append, hbr_s.1, hbr_s.2.1, hbr_s.2.2.1, hbz_eq, ← hbz_eq0,
      ← hbr.1, ← hbr.2.1, ← hbr.2.2.1]
  · rw [hbr_s.2.2.2.1, hbr.2.2.2.1, hbz_eq]
    dsimp only
    simp only [List.append_assoc]

theorem regaStep0_clean_append (esc : Array Nat) (cur : RegaTask0) (st : RegaSt0)
    (ctrl : CtrlSt0) (w₁ w₂ : List RegaTask0) :
    let st0 := regaPrependLbl0 cur st ctrl
    let ls := regaStep0 esc cur st0 ctrl (w₁ ++ w₂)
    let st0Clean := regaPrependLbl0 cur { st with revDirs := [] } ctrl
    let lsClean := regaStep0 esc cur st0Clean ctrl w₁
    ls.work = lsClean.work ++ w₂ ∧ ls.ctrl = lsClean.ctrl ∧
    ls.st = { lsClean.st with revDirs := lsClean.st.revDirs ++ st.revDirs } := by
  intro st0 ls st0Clean lsClean
  have hpre : st0 = { st0Clean with revDirs := st0Clean.revDirs ++ st.revDirs } :=
    regaPrependLbl0_clean cur st ctrl
  rcases cur with ⟨lbl, nd, venv, lenv, free, nextSlot⟩
  dsimp only [ls, lsClean, regaStep0] at *
  rw [hpre]
  cases nd with
  | jnz c t e =>
    dsimp only [stepJnzPush0, jnzBuildSt0, jnzWrapRes0]
    obtain ⟨hj1, _⟩ := jnzPrep0_revDirs esc c ⟨lbl, .jnz c t e, venv, lenv, free, nextSlot⟩
      { st0Clean with revDirs := st0Clean.revDirs ++ st.revDirs } ctrl
    obtain ⟨hj0, _⟩ := jnzPrep0_revDirs esc c ⟨lbl, .jnz c t e, venv, lenv, free, nextSlot⟩
      st0Clean ctrl
    have hj : (jnzPrep0 esc c ⟨lbl, .jnz c t e, venv, lenv, free, nextSlot⟩
          { st0Clean with revDirs := st0Clean.revDirs ++ st.revDirs } ctrl).2 =
        (jnzPrep0 esc c ⟨lbl, .jnz c t e, venv, lenv, free, nextSlot⟩
          st0Clean ctrl).2 ++ st.revDirs := by
      rw [hj1, hj0]
      change (jnzPrep0 esc c ⟨lbl, .jnz c t e, venv, lenv, free, nextSlot⟩
          { st0Clean with revDirs := [] } ctrl).2 ++ (st0Clean.revDirs ++ st.revDirs) = _
      simp only [List.append_assoc]
    rw [hj]
    exact ⟨rfl, rfl, rfl⟩
  | group bodies k =>
    dsimp only [stepGroupFinish0, stepGroupPrep0, groupEnqCont0]
    have hp := regaPrepGroup0_clean_acc bodies venv
      ⟨lenv, st0Clean, ctrl, free, nextSlot, []⟩ st.revDirs
    dsimp only at hp
    rw [hp, regaEnqueueGroup0_append]
    exact ⟨rfl, rfl, rfl⟩
  | let1 _ _ _ | let2Umulw64 _ _ _ | load _ _ _ | store _ _ _ _ | call _ _ _ _ _ =>
    exact stepLinear0_clean_append esc ⟨lbl, _, venv, lenv, free, nextSlot⟩
      st0Clean st.revDirs ctrl w₁ w₂
  | tailCall _ as args | exit _ as args =>
    dsimp only [regaStepCtrl0, stepTail0]
    obtain ⟨hla1, _⟩ := loadRegArgs0_acc ⟨false, true, venv, st0Clean.vslot⟩ as args 0
      (st0Clean.revDirs ++ st.revDirs)
    obtain ⟨hla0, _⟩ := loadRegArgs0_acc ⟨false, true, venv, st0Clean.vslot⟩ as args 0
      st0Clean.revDirs
    have hla : loadRegArgs0 ⟨false, true, venv, st0Clean.vslot⟩ as args 0
          (st0Clean.revDirs ++ st.revDirs) =
        loadRegArgs0 ⟨false, true, venv, st0Clean.vslot⟩ as args 0 st0Clean.revDirs ++
          st.revDirs := by rw [hla1, hla0, List.append_assoc]
    rw [hla]; exact ⟨rfl, rfl, rfl⟩
  | jump j args =>
    dsimp only [regaStepCtrl0]
    obtain ⟨hj1, _⟩ := emitJump0_revDirs j args ⟨lbl, .jump j args, venv, lenv, free, nextSlot⟩
      { st0Clean with revDirs := st0Clean.revDirs ++ st.revDirs } ctrl
    obtain ⟨hj0, _⟩ := emitJump0_revDirs j args ⟨lbl, .jump j args, venv, lenv, free, nextSlot⟩
      st0Clean ctrl
    have hj : emitJump0 j args ⟨lbl, .jump j args, venv, lenv, free, nextSlot⟩
          { st0Clean with revDirs := st0Clean.revDirs ++ st.revDirs } ctrl =
        { emitJump0 j args ⟨lbl, .jump j args, venv, lenv, free, nextSlot⟩ st0Clean ctrl with
          revDirs := (emitJump0 j args ⟨lbl, .jump j args, venv, lenv, free, nextSlot⟩
            st0Clean ctrl).revDirs ++ st.revDirs } := by
      rw [hj1, hj0]
      cases emitJump0 j args ⟨lbl, .jump j args, venv, lenv, free, nextSlot⟩
        { st0Clean with revDirs := [] } ctrl
      simp only [List.append_assoc]
    rw [hj]; exact ⟨rfl, rfl, rfl⟩
  | ret vs =>
    dsimp only [regaStepCtrl0, stepRet0]
    obtain ⟨hla1, _⟩ := loadRegArgs0_acc ⟨true, false, venv, st0Clean.vslot⟩ [] vs 0
      (st0Clean.revDirs ++ st.revDirs)
    obtain ⟨hla0, _⟩ := loadRegArgs0_acc ⟨true, false, venv, st0Clean.vslot⟩ [] vs 0
      st0Clean.revDirs
    have hla : loadRegArgs0 ⟨true, false, venv, st0Clean.vslot⟩ [] vs 0
          (st0Clean.revDirs ++ st.revDirs) =
        loadRegArgs0 ⟨true, false, venv, st0Clean.vslot⟩ [] vs 0 st0Clean.revDirs ++
          st.revDirs := by rw [hla1, hla0, List.append_assoc]
    rw [hla]; exact ⟨rfl, rfl, rfl⟩
  | hlt => dsimp only [regaStepCtrl0]; exact ⟨rfl, rfl, rfl⟩

private theorem regaPrependLbl0_fields9 (cur : RegaTask0) (st : RegaSt0) (ctrl : CtrlSt0) :
    (regaPrependLbl0 cur st ctrl).nextVid = st.nextVid ∧
    (regaPrependLbl0 cur st ctrl).maxSlots = st.maxSlots ∧
    (regaPrependLbl0 cur st ctrl).vslot = st.vslot := by
  dsimp only [regaPrependLbl0]
  by_cases h0 : cur.lblId = 0 <;> simp only [h0, ↓reduceIte] <;> exact ⟨trivial, trivial, trivial⟩

private theorem bindOneSlot0_basic9 (esc : Array Nat) (reg : Reg64) (st : RegaSt0)
    (free : List UInt32) (nxt : UInt32)
    (hsz : st.vslot.size = st.nextVid.toNat) (hnv : st.nextVid.toNat + 1 < 2 ^ 32) :
    let bo := bindOneSlot0 esc reg st free nxt
    bo.st.nextVid = st.nextVid + 1 ∧
    bo.st.nextVid.toNat = st.nextVid.toNat + 1 ∧
    bo.st.vslot.size = bo.st.nextVid.toNat ∧
    bo.st.remUses = st.remUses ∧
    st.maxSlots.toNat ≤ bo.st.maxSlots.toNat ∧
    (∀ v < st.nextVid.toNat,
      arrGetU0 bo.st.vslot (UInt32.ofNat v) = arrGetU0 st.vslot (UInt32.ofNat v)) := by
  have h1 : (st.nextVid + 1).toNat = st.nextVid.toNat + 1 := u32_add1_toNat7 hnv
  have hpres : ∀ (x : Nat) (v : Nat), v < st.nextVid.toNat →
      arrGetU0 (st.vslot.push x) (UInt32.ofNat v) = arrGetU0 st.vslot (UInt32.ofNat v) :=
    fun x v hv => by
      have hv32 : (UInt32.ofNat v).toNat = v := by
        rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hv (UInt32.toNat_lt _))]
      dsimp only [arrGetU0]; rw [hv32, arrPush_getD7, hsz]; simp only [hv, ↓reduceIte]
  dsimp only [bindOneSlot0]
  by_cases hn : (decide (0 < arrGetU0 st.remUses st.nextVid) ||
      decide (0 < arrGetU0 esc st.nextVid)) = true
  · simp only [hn, ↓reduceIte]
    refine ⟨trivial, h1, by rw [Array.size_push, hsz, h1], trivial, ?_, hpres _⟩
    cases free <;> dsimp only [allocSlot0]
    · rw [u32Max0_toNat]; exact Nat.le_max_left _ _
    · rw [u32Max0_toNat]; exact Nat.le_max_left _ _
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, h1, by rw [Array.size_push, hsz, h1], trivial, Nat.le_refl _, hpres _⟩

theorem regaStep0_st_mono (esc : Array Nat) (cur : RegaTask0) (st : RegaSt0)
    (ctrl : CtrlSt0) (rest : List RegaTask0)
    (hvsz : st.vslot.size = st.nextVid.toNat)
    (hnv_bd : st.nextVid.toNat + binderCount0 cur.node < 2 ^ 31) :
    let ls := regaStep0 esc cur (regaPrependLbl0 cur st ctrl) ctrl rest
    st.nextVid.toNat ≤ ls.st.nextVid.toNat ∧ st.maxSlots.toNat ≤ ls.st.maxSlots.toNat ∧
    (∀ v < st.nextVid.toNat,
      arrGetU0 ls.st.vslot (UInt32.ofNat v) = arrGetU0 st.vslot (UInt32.ofNat v)) := by
  have hbr_mono : ∀ (m : Nat) (rem idx : UInt32) (bl : BindListOut0),
      rem.toNat = m → bl.st.vslot.size = bl.st.nextVid.toNat →
      bl.st.nextVid.toNat + m < 2 ^ 31 →
      let bl' := bindRetsN0 esc rem idx bl
      bl.st.nextVid.toNat ≤ bl'.st.nextVid.toNat ∧
      bl.st.maxSlots.toNat ≤ bl'.st.maxSlots.toNat ∧
      (∀ v < bl.st.nextVid.toNat,
        arrGetU0 bl'.st.vslot (UInt32.ofNat v) = arrGetU0 bl.st.vslot (UInt32.ofNat v)) := by
    intro m; induction m with
    | zero =>
      intro rem idx bl hrem _ _
      have hr0 : rem = 0 := u32_ext7 hrem
      subst hr0; rw [bindRetsN0.eq_def]; simp
    | succ k ih =>
      intro rem idx bl hrem hsz hbd
      have hne : rem ≠ 0 := u32_ne_zero_of_pos9 (hrem ▸ Nat.zero_lt_succ k)
      have hsub : (rem - 1).toNat = k := u32_sub1_eq_of_succ9 hrem
      let bo := bindOneSlot0 esc (abiRegAt0 true idx) bl.st bl.free bl.nxt
      let bl1 : BindListOut0 := ⟨bo.vid :: bl.venv, bo.st, bo.free, bo.nxt⟩
      have hhd : bindRetsN0 esc rem idx bl = bindRetsN0 esc (rem - 1) (idx + 1) bl1 := by
        have hd := bindRetsN0.eq_def esc rem idx bl
        simp only [hne, ↓reduceDIte] at hd; exact hd
      obtain ⟨_, h1_nv, h1_sz, _, h1_ms, h1_pres⟩ := bindOneSlot0_basic9 esc (abiRegAt0 true idx)
        bl.st bl.free bl.nxt hsz
        (lt32_of_lt31_9b (add_le_lt9 (Nat.succ_le_succ (Nat.zero_le k)) hbd))
      have h2 := ih (rem - 1) (idx + 1) bl1 hsub h1_sz
        (by dsimp only [bl1]; rw [h1_nv, ← add_succ_comm9]; exact hbd)
      have hbo_nv : bl.st.nextVid.toNat ≤ bl1.st.nextVid.toNat := h1_nv.symm ▸ Nat.le_succ _
      dsimp only; rw [hhd]
      exact ⟨Nat.le_trans hbo_nv h2.1, Nat.le_trans h1_ms h2.2.1, fun v hv =>
        (h2.2.2 v (Nat.lt_of_lt_of_le hv hbo_nv)).trans (h1_pres v hv)⟩
  rcases cur with ⟨lbl, nd, venv, lenv, free, nextSlot⟩
  let st0 := regaPrependLbl0 ⟨lbl, nd, venv, lenv, free, nextSlot⟩ st ctrl
  have hs0 := regaPrependLbl0_fields9 ⟨lbl, nd, venv, lenv, free, nextSlot⟩ st ctrl
  have hlin_mono : ∀ (t : RegaTask0) (hcnt : (linCnt0 t.node).toNat ≤ binderCount0 t.node)
      (hbd : st.nextVid.toNat + binderCount0 t.node < 2 ^ 31),
      st.nextVid.toNat ≤ (stepLinear0 esc t st0 ctrl rest).st.nextVid.toNat ∧
      st.maxSlots.toNat ≤ (stepLinear0 esc t st0 ctrl rest).st.maxSlots.toNat ∧
      (∀ v < st.nextVid.toNat,
        arrGetU0 (stepLinear0 esc t st0 ctrl rest).st.vslot (UInt32.ofNat v) =
          arrGetU0 st.vslot (UInt32.ofNat v)) := fun t hcnt hbd => by
    dsimp only [stepLinear0, stepLinBindPush0, linBindPush0]
    let bl0 := relAndUpdateSt0 esc t st0 (emitLinNode0 t st0)
    have hres := hbr_mono (linCnt0 t.node).toNat (linCnt0 t.node) 0 bl0 rfl
      (by dsimp only [bl0, relAndUpdateSt0]; rw [hs0.1, hs0.2.2]; exact hvsz)
      (by dsimp only [bl0, relAndUpdateSt0]; rw [hs0.1]; exact add_le_lt9 hcnt hbd)
    exact ⟨hs0.1 ▸ hres.1, hs0.2.1 ▸ hres.2.1,
      fun v hv => (hres.2.2 v (hs0.1.symm ▸ hv)).trans (congrArg (fun a => arrGetU0 a _) hs0.2.2)⟩
  dsimp only [regaStep0]
  cases nd with
  | tailCall _ _ _ | exit _ _ _ | ret _ | hlt =>
    dsimp only [regaStepCtrl0, stepTail0, stepRet0]
    change st.nextVid.toNat ≤ st0.nextVid.toNat ∧ st.maxSlots.toNat ≤ st0.maxSlots.toNat ∧
      ∀ v < st.nextVid.toNat,
        arrGetU0 st0.vslot (UInt32.ofNat v) = arrGetU0 st.vslot (UInt32.ofNat v)
    rw [hs0.1, hs0.2.1, hs0.2.2]; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩
  | jump j args =>
    dsimp only [regaStepCtrl0, emitJump0]
    cases args with
    | nil =>
      change st.nextVid.toNat ≤ st0.nextVid.toNat ∧ st.maxSlots.toNat ≤ st0.maxSlots.toNat ∧ _
      rw [hs0.1, hs0.2.1, hs0.2.2]; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩
    | cons a r =>
      cases r with
      | nil =>
        dsimp only [emitJumpOne0]
        change st.nextVid.toNat ≤ st0.nextVid.toNat ∧ st.maxSlots.toNat ≤ st0.maxSlots.toNat ∧ _
        rw [hs0.1, hs0.2.1, hs0.2.2]; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩
      | cons b tl =>
        dsimp only [emitJumpMulti0]
        change st.nextVid.toNat ≤ st0.nextVid.toNat ∧
          st.maxSlots.toNat ≤ (u32Max0 st0.maxSlots _).toNat ∧
          ∀ v < st.nextVid.toNat,
            arrGetU0 st0.vslot (UInt32.ofNat v) = arrGetU0 st.vslot (UInt32.ofNat v)
        rw [hs0.1, hs0.2.1, hs0.2.2, u32Max0_toNat]
        exact ⟨Nat.le_refl _, Nat.le_max_left _ _, fun _ _ => rfl⟩
  | jnz _ _ _ =>
    dsimp only [stepJnzPush0, jnzBuildSt0, jnzWrapRes0]
    change st.nextVid.toNat ≤ st0.nextVid.toNat ∧ st.maxSlots.toNat ≤ st0.maxSlots.toNat ∧ _
    rw [hs0.1, hs0.2.1, hs0.2.2]; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩
  | group bodies k =>
    dsimp only [stepGroupFinish0, stepGroupPrep0]
    have hgp : ∀ (bs : List (List Ty0 × TFlat0)) venv' (gp : GroupPrepOut0),
        gp.st.vslot.size = gp.st.nextVid.toNat →
        gp.st.nextVid.toNat + blocksBinderCount0 bs < 2 ^ 31 →
        gp.st.nextVid.toNat ≤ (regaPrepGroup0 bs venv' gp).st.nextVid.toNat ∧
        gp.st.maxSlots.toNat ≤ (regaPrepGroup0 bs venv' gp).st.maxSlots.toNat ∧
        (∀ v < gp.st.nextVid.toNat,
          arrGetU0 (regaPrepGroup0 bs venv' gp).st.vslot (UInt32.ofNat v) =
            arrGetU0 gp.st.vslot (UInt32.ofNat v)) := by
      intro bs; induction bs with
      | nil => intro _ _ _ _; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩
      | cons p restB ihb =>
        intro venv' gp hgsz hgbd; rcases p with ⟨pts, b⟩
        have hbb : ∀ ts v (s0 : RegaSt0) f n,
            s0.vslot.size = s0.nextVid.toNat → s0.nextVid.toNat + ts.length < 2 ^ 31 →
            let bb := bindBlockParams0 ts v s0 f n
            bb.st.nextVid.toNat = s0.nextVid.toNat + ts.length ∧
            bb.st.vslot.size = s0.nextVid.toNat + ts.length ∧
            s0.maxSlots.toNat ≤ bb.st.maxSlots.toNat ∧
            (∀ w < s0.nextVid.toNat,
              arrGetU0 bb.st.vslot (UInt32.ofNat w) = arrGetU0 s0.vslot (UInt32.ofNat w)) := by
          intro ts; induction ts with
          | nil => intro _ _ _ _ hs0z _; exact ⟨rfl, hs0z, Nat.le_refl _, fun _ _ => rfl⟩
          | cons _ rts iht =>
            intro v s0 f n hs0z hbd'
            simp only [List.length_cons] at hbd'
            dsimp only [bindBlockParams0, bindOneBlockSlot0]
            let sp := allocSlot0 f n s0.maxSlots
            let s1 : RegaSt0 :=
              { s0 with
                nextVid := s0.nextVid + 1
                maxSlots := sp.maxSlots
                vslot := s0.vslot.push sp.slot.toNat }
            have hs1_nv : s1.nextVid.toNat = s0.nextVid.toNat + 1 :=
              u32_add1_toNat7 (lt32_of_lt31_9b (add_le_lt9 (Nat.succ_le_succ (Nat.zero_le _)) hbd'))
            have hs1_sz : s1.vslot.size = s1.nextVid.toNat := by
              dsimp only [s1]; rw [Array.size_push, hs0z, hs1_nv]
            have hs1_ms : s0.maxSlots.toNat ≤ s1.maxSlots.toNat := by
              cases f <;> dsimp only [s1, sp, allocSlot0] <;> rw [u32Max0_toNat] <;>
                exact Nat.le_max_left _ _
            have ih1 := iht (s0.nextVid :: v) s1 sp.free sp.nxt hs1_sz
              (by rw [hs1_nv, ← add_succ_comm9]; exact hbd')
            dsimp only [s1, sp] at ih1
            change (bindBlockParams0 rts (s0.nextVid :: v)
                { s0 with
                  nextVid := s0.nextVid + 1
                  maxSlots := (allocSlot0 f n s0.maxSlots).maxSlots
                  vslot := s0.vslot.push (allocSlot0 f n s0.maxSlots).slot.toNat }
                (allocSlot0 f n s0.maxSlots).free
                (allocSlot0 f n s0.maxSlots).nxt).st.nextVid.toNat =
              s0.nextVid.toNat + (rts.length + 1) ∧ _
            rw [hs1_nv, ← add_succ_comm9] at ih1
            refine ⟨ih1.1, ih1.2.1, Nat.le_trans hs1_ms ih1.2.2.1, fun w hw => ?_⟩
            rw [ih1.2.2.2 w (Nat.lt_succ_of_lt hw)]
            have hw32 : (UInt32.ofNat w).toNat = w := by
              rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hw (UInt32.toNat_lt _))]
            dsimp only [arrGetU0]; rw [hw32, arrPush_getD7, hs0z]; simp only [hw, ↓reduceIte]
        dsimp only [blocksBinderCount0] at hgbd
        have hbb1 := hbb pts venv' gp.st gp.free gp.nxt hgsz
          (add_add_lt_left9 (add_add_lt_left9 hgbd))
        dsimp only [regaPrepGroup0, prepOneBlock0, prepOneBind0, prepFinishBlock0, prepUpdCtrl0]
        let bb := bindBlockParams0 pts venv' gp.st gp.free gp.nxt
        let slots := slotsOfVids0 (tyLenU0 pts 0) bb.venv bb.st.vslot []
        let ctrl1 : CtrlSt0 :=
          CtrlSt0.mk gp.ctrl.fnIdx (gp.ctrl.nextLbl + 1) (gp.ctrl.lblSlots.push slots)
        let gm1 : GroupMeta0 := GroupMeta0.mk gp.ctrl.nextLbl b bb.venv
        let gp1 : GroupPrepOut0 :=
          GroupPrepOut0.mk (gp.ctrl.nextLbl :: gp.lenv) bb.st ctrl1 bb.free bb.nxt
            (gm1 :: gp.metas)
        have hg1 := ihb venv' gp1 (by dsimp only [gp1, bb]; rw [hbb1.2.1, hbb1.1]) (by
          dsimp only [gp1, bb]; rw [hbb1.1]
          have h1 : gp.st.nextVid.toNat + pts.length + blocksBinderCount0 restB ≤
              gp.st.nextVid.toNat + (pts.length + binderCount0 b + blocksBinderCount0 restB) := by
            rw [Nat.add_assoc]; exact Nat.add_le_add_left
              (Nat.add_le_add_right (Nat.le_add_right _ _) _) _
          exact Nat.lt_of_le_of_lt h1 hgbd)
        dsimp only [gp1, bb] at hg1 hbb1
        change gp.st.nextVid.toNat ≤ (regaPrepGroup0 restB venv' gp1).st.nextVid.toNat ∧
          gp.st.maxSlots.toNat ≤ (regaPrepGroup0 restB venv' gp1).st.maxSlots.toNat ∧
          ∀ v < gp.st.nextVid.toNat,
            arrGetU0 (regaPrepGroup0 restB venv' gp1).st.vslot (UInt32.ofNat v) =
              arrGetU0 gp.st.vslot (UInt32.ofNat v)
        dsimp only [gp1, bb]
        exact ⟨Nat.le_trans (hbb1.1.symm ▸ Nat.le_add_right _ _) hg1.1,
          Nat.le_trans hbb1.2.2.1 hg1.2.1,
          fun v hv => (hg1.2.2 v (hbb1.1.symm ▸ Nat.lt_of_lt_of_le hv (Nat.le_add_right _ _))).trans
            (hbb1.2.2.2 v hv)⟩
    dsimp only [binderCount0] at hnv_bd
    have hgp' := hgp bodies venv ⟨lenv, st0, ctrl, free, nextSlot, []⟩
      (by rw [hs0.1, hs0.2.2]; exact hvsz)
      (by rw [hs0.1]; exact add_add_lt_left9 hnv_bd)
    change st.nextVid.toNat ≤
        (regaPrepGroup0 bodies venv ⟨lenv, st0, ctrl, free, nextSlot, []⟩).st.nextVid.toNat ∧
      st.maxSlots.toNat ≤
        (regaPrepGroup0 bodies venv ⟨lenv, st0, ctrl, free, nextSlot, []⟩).st.maxSlots.toNat ∧
      ∀ v < st.nextVid.toNat,
        arrGetU0 (regaPrepGroup0 bodies venv
          ⟨lenv, st0, ctrl, free, nextSlot, []⟩).st.vslot (UInt32.ofNat v) =
          arrGetU0 st.vslot (UInt32.ofNat v)
    rw [← hs0.1, ← hs0.2.1, ← hs0.2.2]
    exact hgp'
  | let1 _ _ _ | load _ _ _ => exact hlin_mono _ (Nat.le_add_right 1 _) hnv_bd
  | let2Umulw64 _ _ _ => exact hlin_mono _ (Nat.le_add_right 2 _) hnv_bd
  | store _ _ _ _ => exact hlin_mono _ (Nat.zero_le _) hnv_bd
  | call fn as bs args k =>
    have hlt32 : bs.length < 2 ^ 32 :=
      lt32_of_lt31_9b (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (add_add_lt_left9 hnv_bd))
    refine hlin_mono ⟨lbl, .call fn as bs args k, venv, lenv, free, nextSlot⟩ ?_ hnv_bd
    dsimp only [linCnt0, binderCount0]; rw [tyLenU0_eq_of_lt hlt32]; exact Nat.le_add_right _ _

private theorem prePushGroup0_work_len :
    ∀ (bs : List (List Ty0 × TFlat0)) (venv : List UInt32) (out : PreOut0),
      (prePushGroup0 bs venv out).work.length = bs.length + out.work.length
  | [], _, _ => (Nat.zero_add _).symm
  | (_, _) :: bs, venv, out => by
    dsimp only [prePushGroup0, prePushOne0]
    rw [prePushGroup0_work_len bs venv _, List.length_cons, List.length_cons, ← add_succ_comm9]

private theorem regaPrepGroup0_metas_len :
    ∀ (bs : List (List Ty0 × TFlat0)) (venv : List UInt32) (gp : GroupPrepOut0),
      (regaPrepGroup0 bs venv gp).metas.length = bs.length + gp.metas.length
  | [], _, _ => (Nat.zero_add _).symm
  | (_, _) :: bs, venv, gp => by
    dsimp only [regaPrepGroup0, prepOneBlock0, prepOneBind0, prepFinishBlock0]
    rw [regaPrepGroup0_metas_len bs venv _, List.length_cons, List.length_cons, ← add_succ_comm9]

private theorem preStepPush0_prefix_len9 (curPre : PreItem0) (cur : RegaTask0) (preSt1 : PreSt0)
    (nextSc : UInt32) (restPre₁ restPre₂ : List PreItem0) (esc : Array Nat) (st0Clean : RegaSt0)
    (ctrl : CtrlSt0) (rest₁ : List RegaTask0) (hpn : curPre.node = cur.node)
    (hlpw : restPre₁.length = rest₁.length) :
    ∃ pw₁', pw₁'.length = (regaStep0 esc cur st0Clean ctrl rest₁).work.length ∧
      (preStepPush0 curPre preSt1 nextSc (restPre₁ ++ restPre₂)).work = pw₁' ++ restPre₂ := by
  rcases curPre with ⟨ndP, venvP, scP⟩
  rcases cur with ⟨lbl, nd, venv, lenv, fr, nxt⟩
  dsimp only at hpn; subst hpn
  cases ndP with
  | let1 _ _ _ | let2Umulw64 _ _ _ | load _ _ _ | store _ _ _ _ | call _ _ _ _ _ =>
    exact ⟨PreItem0.mk (linK0 _) (preBindLoop0 (linCnt0 _) scP venvP preSt1).1 scP :: restPre₁,
      congrArg Nat.succ hlpw, rfl⟩
  | tailCall _ _ _ | jump _ _ | ret _ | exit _ _ _ | hlt => exact ⟨restPre₁, hlpw, rfl⟩
  | jnz c t e =>
    exact ⟨PreItem0.mk e venvP (nextSc + 1) :: PreItem0.mk t venvP nextSc :: restPre₁,
      congrArg (· + 2) hlpw, rfl⟩
  | group bodies k =>
    let pOut := prePushGroup0 bodies venvP (PreOut0.mk preSt1 nextSc [])
    let pw₁' := PreItem0.mk k venvP pOut.nextScope :: (pOut.work.reverse ++ restPre₁)
    exact ⟨pw₁',
      by dsimp only [pw₁', pOut, regaStep0, stepGroupFinish0, stepGroupPrep0, groupEnqCont0]
         rw [regaEnqueueGroup0_eq]; dsimp only [regaGroupTasks0]
         rw [List.length_cons, List.length_cons, List.length_append, List.length_append,
           List.length_reverse, List.length_reverse, List.length_map, regaPrepGroup0_metas_len,
           prePushGroup0_work_len, List.length_nil, List.length_nil, Nat.add_zero, Nat.add_zero,
           hlpw],
      by change (preStepGroup0 bodies k ⟨.group bodies k, venvP, scP⟩
           ⟨preSt1, nextSc, []⟩ (restPre₁ ++ restPre₂)).work = pw₁' ++ restPre₂
         dsimp only [preStepGroup0, pw₁', pOut]
         rw [preEnqueueGroup0_eq, List.cons_append, List.append_assoc]⟩

theorem regaStep0_prefix_split {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre₁ restPre₂ : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest₁ w₂ : List RegaTask0} {mCur : TaskMeta0} {restM₁ m₂ : List TaskMeta0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: (restPre₁ ++ restPre₂))
      seenJnz st ctrl (cur :: (rest₁ ++ w₂)) (mCur :: (restM₁ ++ m₂)))
    (hlpw : restPre₁.length = rest₁.length) (hlmw : restM₁.length = rest₁.length) :
    let st0 := regaPrependLbl0 cur st ctrl
    let ls := regaStep0 preRes.escaped cur st0 ctrl (rest₁ ++ w₂)
    let st0Clean := regaPrependLbl0 cur { st with revDirs := [] } ctrl
    let lsClean := regaStep0 preRes.escaped cur st0Clean ctrl rest₁
    let preSt1 := preNoteNode0 curPre.scope curPre.venv curPre.node preSt
    let out := preStepPush0 curPre preSt1 nextSc (restPre₁ ++ restPre₂)
    ∃ (seenJnz' : Bool) (pw₁' : List PreItem0) (m₁' : List TaskMeta0),
      pw₁'.length = lsClean.work.length ∧ m₁'.length = lsClean.work.length ∧
      out.work = pw₁' ++ restPre₂ ∧
      RegaStepInv0 ctx fnIdx fnMaxJump preRes out.nextScope out.st out.work seenJnz'
        ls.st ls.ctrl ls.work (m₁' ++ m₂) := by
  intro st0 ls st0Clean lsClean preSt1 out
  obtain ⟨seenJnz', headMeta, hinv'⟩ := regaStep0_lockstep_head
    (by simpa only [List.cons_append] using h)
  have hcur_ok := h.items_ok 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  dsimp only [List.getElem_cons_zero] at hcur_ok
  obtain ⟨hpn, _, _, _, _, _, _, _, _, _⟩ := hcur_ok
  have hcl := regaStep0_clean_append preRes.escaped cur st ctrl rest₁ w₂
  dsimp only at hcl
  have hl_m2 : m₂.length = w₂.length := by
    have hmw := Nat.succ.inj h.len_mw
    rw [List.length_append, List.length_append, hlmw] at hmw
    exact Nat.add_left_cancel hmw
  have hl_hm : (headMeta ++ restM₁).length = lsClean.work.length := by
    have h1 := hinv'.len_mw
    have h2 := congrArg List.length hcl.1
    rw [← List.append_assoc, List.length_append, hl_m2] at h1
    rw [List.length_append] at h2
    exact Nat.add_right_cancel (h1.trans h2)
  obtain ⟨pw₁', hlpw', hout_eq⟩ := preStepPush0_prefix_len9 curPre cur preSt1 nextSc
    restPre₁ restPre₂ preRes.escaped st0Clean ctrl rest₁ hpn hlpw
  exact ⟨seenJnz', pw₁', headMeta ++ restM₁, hlpw', hl_hm, hout_eq, by
    simpa only [List.append_assoc] using hinv'⟩

/-- Worklist monotonicity & prefix splitting for `regaRunAux0` along `RegaStepInv0`. -/
theorem regaRunAux0_step_prefix :
    ∀ (N : Nat) (fuel : UInt32) (ctx : LegalCtx0) (fnIdx : UInt32) (fnMaxJump : Nat)
      (preRes : PreSt0) (nextSc : UInt32) (preSt : PreSt0) (preWork₁ preWork₂ : List PreItem0)
      (seenJnz : Bool) (st : RegaSt0) (ctrl : CtrlSt0) (w₁ w₂ : List RegaTask0)
      (m₁ m₂ : List TaskMeta0),
      workNodeCount0 (w₁.map RegaTask0.node) = N → N ≤ fuel.toNat →
      preWork₁.length = w₁.length → m₁.length = w₁.length →
      RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (preWork₁ ++ preWork₂) seenJnz st ctrl
        (w₁ ++ w₂) (m₁ ++ m₂) →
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
        RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc' preSt' preWork₂ seenJnz'
          { r1.1 with revDirs := r1.1.revDirs ++ st.revDirs } r1.2 w₂ m₂ := by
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
      rw [List.nil_append] at hinv
      rw [show workNodeCount0 (List.map RegaTask0.node []) = 0 from rfl,
        Nat.sub_zero, List.nil_append, UInt32.ofNat_toNat]
      rw [show regaRunAux0 (UInt32.ofNat 0) preRes.escaped { st with revDirs := [] } ctrl [] =
          ({ st with revDirs := [] }, ctrl) from regaRunAux0_nil _ _ _ _]
      simp only [List.nil_append]
      have hst_id : ({ st with revDirs := st.revDirs } : RegaSt0) = st := by cases st; rfl
      rw [hst_id]
      refine ⟨trivial, Nat.le_refl _, ?_, Nat.le_refl _, fun _ _ => trivial,
        seenJnz, nextSc, preSt, hinv⟩
      have aux_ms : ∀ (M : Nat) (fl : UInt32) (esc : Array Nat) (s0 : RegaSt0) (c0 : CtrlSt0)
          (wk : List RegaTask0),
          fl.toNat = M → s0.maxSlots.toNat ≤ (regaRunAux0 fl esc s0 c0 wk).1.maxSlots.toNat := by
        intro M
        induction M using Nat.strongRecOn with
        | ind M ihM =>
          intro fl esc s0 c0 wk hfl
          by_cases hfl0 : fl = 0
          · rw [hfl0, regaRunAux0_zero]; exact Nat.le_refl _
          · cases wk with
            | nil => rw [regaRunAux0_nil]; exact Nat.le_refl _
            | cons hd tl =>
              rw [regaRunAux0_succ hfl0]
              have hltM : (fl - 1).toNat < M := hfl ▸ u32Sub1Lt0 fl hfl0
              have ih1 := ihM (fl - 1).toNat hltM (fl - 1) esc
                (regaStep0 esc hd (regaPrependLbl0 hd s0 c0) c0 tl).st
                (regaStep0 esc hd (regaPrependLbl0 hd s0 c0) c0 tl).ctrl
                (regaStep0 esc hd (regaPrependLbl0 hd s0 c0) c0 tl).work rfl
              have hstep_ms : s0.maxSlots.toNat ≤
                  (regaStep0 esc hd (regaPrependLbl0 hd s0 c0) c0 tl).st.maxSlots.toNat := by
                have hs0_bd := (regaPrependLbl0_fields9 hd s0 c0).2.1
                rcases hd with ⟨lbl, nd, venv, lenv, fr, nxt⟩
                cases nd with
                | tailCall _ _ _ | exit _ _ _ | ret _ | hlt =>
                  dsimp only [regaStep0, regaStepCtrl0, stepTail0, stepRet0]; rw [hs0_bd]
                  exact Nat.le_refl _
                | jump j args =>
                  dsimp only [regaStep0, regaStepCtrl0, emitJump0]
                  cases args with
                  | nil => rw [hs0_bd]; exact Nat.le_refl _
                  | cons _ r => cases r with
                    | nil => dsimp only [emitJumpOne0]; rw [hs0_bd]; exact Nat.le_refl _
                    | cons _ _ =>
                      dsimp only [emitJumpMulti0]; rw [u32Max0_toNat, hs0_bd]
                      exact Nat.le_max_left _ _
                | jnz _ _ _ =>
                  dsimp only [regaStep0, stepJnzPush0, jnzBuildSt0, jnzWrapRes0]
                  rw [hs0_bd]; exact Nat.le_refl _
                | group bs k' =>
                  dsimp only [regaStep0, stepGroupFinish0, groupEnqCont0, stepGroupPrep0]
                  have hgp_ms : ∀ bs' venv' gp',
                      gp'.st.maxSlots.toNat ≤ (regaPrepGroup0 bs' venv' gp').st.maxSlots.toNat := by
                    intro bs'; induction bs' with
                    | nil => intro _ _; exact Nat.le_refl _
                    | cons p restB ihg =>
                      intro venv' gp'; rcases p with ⟨pts, b⟩
                      dsimp only [regaPrepGroup0, prepOneBlock0, prepOneBind0, prepFinishBlock0,
                        prepUpdCtrl0]
                      let bb := bindBlockParams0 pts venv' gp'.st gp'.free gp'.nxt
                      let gp1 : GroupPrepOut0 :=
                        ⟨gp'.ctrl.nextLbl :: gp'.lenv, bb.st,
                         ⟨gp'.ctrl.fnIdx, gp'.ctrl.nextLbl + 1,
                          gp'.ctrl.lblSlots.push
                            (slotsOfVids0 (tyLenU0 pts 0) bb.venv bb.st.vslot [])⟩,
                         bb.free, bb.nxt, ⟨gp'.ctrl.nextLbl, b, bb.venv⟩ :: gp'.metas⟩
                      exact Nat.le_trans
                        (bindBlockParams0_maxSlots_le pts venv' gp'.st gp'.free gp'.nxt)
                        (ihg venv' gp1)
                  have hms := hgp_ms bs venv ⟨lenv, regaPrependLbl0
                    { lblId := lbl, node := .group bs k', venv := venv, lenv := lenv,
                      freeSlots := fr, nextSlot := nxt } s0 c0, c0, fr, nxt, []⟩
                  dsimp only at hms
                  rwa [hs0_bd] at hms
                | let1 _ _ _ | let2Umulw64 _ _ _ | load _ _ _ | store _ _ _ _ | call _ _ _ _ _ =>
                  have lin_ms : ∀ (t0 : RegaTask0) (s1 : RegaSt0),
                      s1.maxSlots.toNat ≤ (stepLinear0 esc t0 s1 c0 tl).st.maxSlots.toNat :=
                    fun t0 s1 => bindRetsN0_maxSlots_le esc (linCnt0 t0.node).toNat
                      (linCnt0 t0.node) 0 (relAndUpdateSt0 esc t0 s1 (emitLinNode0 t0 s1)) rfl
                  dsimp only [regaStep0]
                  exact hs0_bd ▸ lin_ms _ _
              exact Nat.le_trans hstep_ms ih1
      exact aux_ms fuel.toNat fuel preRes.escaped { st with revDirs := st.revDirs } ctrl w₂ rfl
    | cons cur rest₁ =>
      cases pw₁ with
      | nil => simp at hlen_pw
      | cons curPre restPre₁ =>
        cases m₁ with
        | nil => simp at hlen_mw
        | cons mCur restM₁ =>
          have hpos : 0 < N := hN ▸ Nat.add_pos_left (nodeCount0_pos cur.node) _
          have hN_lt32 : N < 2 ^ 32 := by
            have htot := hinv.ctrl_nl.2.2
            rw [List.cons_append, List.map_cons, List.map_append] at htot
            dsimp only [workNodeCount0] at htot
            rw [workNodeCount0_append, ← Nat.add_assoc] at htot
            have hN_eq : nodeCount0 cur.node + workNodeCount0 (rest₁.map RegaTask0.node) = N := hN
            rw [hN_eq] at htot
            exact lt32_of_lt31_9b (Nat.lt_trans (add_lt_left9 htot) (by decide : 2 ^ 30 < 2 ^ 31))
          have hf_pos : 0 < fuel.toNat := Nat.lt_of_lt_of_le hpos hle
          have hf_ne : fuel ≠ 0 := u32_ne_zero_of_pos9 hf_pos
          have hN_pos32 : 0 < (UInt32.ofNat N).toNat :=
            (u32_ofNat_toNat_lt9 hN_lt32).symm ▸ hpos
          have hN_ne : UInt32.ofNat N ≠ 0 := u32_ne_zero_of_pos9 hN_pos32
          have hN1 : (UInt32.ofNat N - 1).toNat = N - 1 := by
            rw [u32_sub1_toNat7 hN_pos32, u32_ofNat_toNat_lt9 hN_lt32]
          have hfl1 : (fuel - 1).toNat = fuel.toNat - 1 := u32_sub1_toNat7 hf_pos
          let st0 := regaPrependLbl0 cur st ctrl
          let ls := regaStep0 preRes.escaped cur st0 ctrl (rest₁ ++ w₂)
          let st0Clean := regaPrependLbl0 cur { st with revDirs := [] } ctrl
          let lsClean := regaStep0 preRes.escaped cur st0Clean ctrl rest₁
          have hcl := regaStep0_clean_append preRes.escaped cur st ctrl rest₁ w₂
          dsimp only at hcl
          have hsplit_clean :
              regaRunAux0 (UInt32.ofNat N) preRes.escaped { st with revDirs := [] } ctrl
                (cur :: rest₁) =
              regaRunAux0 (UInt32.ofNat N - 1) preRes.escaped lsClean.st lsClean.ctrl
                lsClean.work :=
            regaRunAux0_succ hN_ne preRes.escaped { st with revDirs := [] } ctrl cur rest₁
          have hsplit_full1 :
              regaRunAux0 fuel preRes.escaped st ctrl (cur :: (rest₁ ++ w₂)) =
              regaRunAux0 (fuel - 1) preRes.escaped ls.st ls.ctrl ls.work :=
            regaRunAux0_succ hf_ne preRes.escaped st ctrl cur (rest₁ ++ w₂)
          have hcnt_clean : workNodeCount0 (lsClean.work.map RegaTask0.node) + 1 = N :=
            (regaWorkNodeCount0_children preRes.escaped cur st0Clean ctrl rest₁).trans hN
          have hlt_clean : workNodeCount0 (lsClean.work.map RegaTask0.node) < N :=
            hcnt_clean ▸ Nat.lt_succ_self _
          have hcnt_sub : UInt32.ofNat N - 1 =
              UInt32.ofNat (workNodeCount0 (lsClean.work.map RegaTask0.node)) :=
            u32_ext7 (by rw [hN1, u32_ofNat_toNat_lt9 (Nat.lt_trans hlt_clean hN_lt32),
              ← hcnt_clean, Nat.add_sub_cancel])
          have hcur_ok := hinv.items_ok 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
            (Nat.zero_lt_succ _)
          simp only [List.cons_append, List.getElem_cons_zero] at hcur_ok
          have hnv_bd : st.nextVid.toNat + binderCount0 cur.node < 2 ^ 31 := by
            have hb := hinv.pre_inv.nextVid_bound
            rw [List.cons_append, List.map_cons] at hb; dsimp only [workBinderCount0] at hb
            rw [hcur_ok.1, ← hinv.st_nv] at hb; exact add_add_lt_left9 hb
          have hmono1 := regaStep0_st_mono preRes.escaped cur { st with revDirs := [] } ctrl rest₁
            hinv.st_vslot_sz hnv_bd
          dsimp only at hmono1
          obtain ⟨seenJnz1, pw₁', m₁', hlen_pw', hlen_mw', hout_eq, hinv1⟩ :=
            regaStep0_prefix_split hinv (Nat.succ.inj hlen_pw) (Nat.succ.inj hlen_mw)
          rw [hcl.1, hcl.2.1, hout_eq] at hinv1
          have hih := ih (workNodeCount0 (lsClean.work.map RegaTask0.node)) hlt_clean (fuel - 1)
            ctx fnIdx fnMaxJump preRes _ _ pw₁' pw₂ seenJnz1 ls.st lsClean.ctrl lsClean.work w₂
            m₁' m₂ rfl (hfl1.symm ▸ le_sub1_of_add1_le9 (hcnt_clean.symm ▸ hle))
            hlen_pw' hlen_mw' hinv1
          dsimp only at hih
          have hz_clean : { ls.st with revDirs := [] } = { lsClean.st with revDirs := [] } := by
            rw [hcl.2.2]
          let r1' := regaRunAux0 (UInt32.ofNat (workNodeCount0 (lsClean.work.map RegaTask0.node)))
            preRes.escaped { lsClean.st with revDirs := [] } lsClean.ctrl lsClean.work
          have hrev_ls :
              regaRunAux0 (UInt32.ofNat (workNodeCount0 (lsClean.work.map RegaTask0.node)))
                preRes.escaped lsClean.st lsClean.ctrl lsClean.work =
              ({ r1'.1 with revDirs := r1'.1.revDirs ++ lsClean.st.revDirs }, r1'.2) :=
            regaRunAux0_revDirs_append
              (UInt32.ofNat (workNodeCount0 (lsClean.work.map RegaTask0.node)))
              preRes.escaped lsClean.st lsClean.ctrl lsClean.work
          have hr1_eq : regaRunAux0 (UInt32.ofNat N) preRes.escaped { st with revDirs := [] }
              ctrl (cur :: rest₁) =
              ({ r1'.1 with revDirs := r1'.1.revDirs ++ lsClean.st.revDirs }, r1'.2) := by
            rw [hsplit_clean, hcnt_sub, hrev_ls]
          have hfull_eq : regaRunAux0 fuel preRes.escaped st ctrl ((cur :: rest₁) ++ w₂) =
              regaRunAux0 (fuel - 1) preRes.escaped ls.st lsClean.ctrl (lsClean.work ++ w₂) := by
            rw [List.cons_append, hsplit_full1, hcl.1, hcl.2.1]
          have hcomb_rev :
              ({ r1'.1 with revDirs := r1'.1.revDirs ++ ls.st.revDirs }, r1'.2) =
              ({ (regaRunAux0 (UInt32.ofNat N) preRes.escaped { st with revDirs := [] } ctrl
                  (cur :: rest₁)).1 with
                revDirs :=
                  (regaRunAux0 (UInt32.ofNat N) preRes.escaped { st with revDirs := [] } ctrl
                    (cur :: rest₁)).1.revDirs ++ st.revDirs },
               (regaRunAux0 (UInt32.ofNat N) preRes.escaped { st with revDirs := [] } ctrl
                  (cur :: rest₁)).2) := by
            rw [hr1_eq, hcl.2.2]
            dsimp only [lsClean, st0Clean]
            simp only [List.append_assoc]
          have hcomb_st := congrArg Prod.fst hcomb_rev
          have hcomb_ctrl := congrArg Prod.snd hcomb_rev
          dsimp only at hcomb_st hcomb_ctrl
          have hih' :
              regaRunAux0 (fuel - 1) preRes.escaped ls.st lsClean.ctrl (lsClean.work ++ w₂) =
                regaRunAux0 (UInt32.ofNat ((fuel - 1).toNat -
                  workNodeCount0 (lsClean.work.map RegaTask0.node))) preRes.escaped
                  { r1'.1 with revDirs := r1'.1.revDirs ++ ls.st.revDirs } r1'.2 w₂ ∧
              ls.st.nextVid.toNat ≤ r1'.1.nextVid.toNat ∧
              r1'.1.maxSlots.toNat ≤
                (regaRunAux0 (fuel - 1) preRes.escaped ls.st lsClean.ctrl
                  (lsClean.work ++ w₂)).1.maxSlots.toNat ∧
              ls.st.maxSlots.toNat ≤ r1'.1.maxSlots.toNat ∧
              (∀ v < ls.st.nextVid.toNat,
                arrGetU0 r1'.1.vslot (UInt32.ofNat v) = arrGetU0 ls.st.vslot (UInt32.ofNat v)) ∧
              ∃ seenJnz' nextSc' preSt',
                RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc' preSt' pw₂ seenJnz'
                  { r1'.1 with revDirs := r1'.1.revDirs ++ ls.st.revDirs } r1'.2 w₂ m₂ := by
            rwa [hz_clean] at hih
          have hsub_fuel : (fuel - 1).toNat - workNodeCount0 (lsClean.work.map RegaTask0.node) =
              fuel.toNat - N := by
            rw [hfl1, sub1_sub_eq9, hcnt_clean]
          have hls_eq : ls.st.nextVid = lsClean.st.nextVid ∧
              ls.st.maxSlots = lsClean.st.maxSlots ∧ ls.st.vslot = lsClean.st.vslot := by
            rw [hcl.2.2]; exact ⟨rfl, rfl, rfl⟩
          refine ⟨?_, ?_, ?_, ?_, fun v hv => ?_, ?_⟩
          · rw [List.cons_append, hsplit_full1, hcl.1, hcl.2.1, hih'.1, ← hsub_fuel,
              hcomb_st, hcomb_ctrl]
          · rw [hr1_eq]; exact Nat.le_trans hmono1.1 (hls_eq.1 ▸ hih'.2.1)
          · rw [hr1_eq, hfull_eq]; exact hih'.2.2.1
          · rw [hr1_eq]; exact Nat.le_trans hmono1.2.1 (hls_eq.2.1 ▸ hih'.2.2.2.1)
          · rw [hr1_eq]
            have hv2 : v < ls.st.nextVid.toNat := hls_eq.1 ▸ Nat.lt_of_lt_of_le hv hmono1.1
            exact (hih'.2.2.2.2.1 v hv2).trans (hls_eq.2.2 ▸ hmono1.2.2 v hv)
          · rw [← hcomb_st, ← hcomb_ctrl]; exact hih'.2.2.2.2.2

/-! ### Program-Slice Helpers, `FnFrameInv0` Lemmas, & Binder Execution Specs -/

theorem compileFnFinish0_rev_eq (fn : TFlatFn0) (r : RegaSt0) :
    let fSz := x64FrameSizeU0 r.maxSlots
    revDirAux0 (emitSpAdj0 true fSz [.label (.sym fn.name)])
      (patchEpilogues0 fSz (revDirAux0 r.revDirs []) []) =
    .label (.sym fn.name) ::
      ((emitSpAdj0 true fSz []).reverse ++
        patchEpilogues0 fSz (revDirAux0 r.revDirs []) []) := by
  intro fSz
  rw [(emitSpAdj0_acc true fSz (Or.inl rfl) [.label (.sym fn.name)]).1,
    revDirAux0_eq, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.cons_append]

theorem infix_getElem?_zero {α : Type} {xs ys : List α} {k : Nat} {x : α}
    (hinf : xs.IsInfixAt ys k) (hx : xs[0]? = some x) : ys[k]? = some x := by
  cases xs with
  | nil => simp at hx
  | cons a _ =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx
    exact (List.IsInfixAt.cons hinf).1

theorem list_drop_getElem9 {α : Type} (xs ys : List α) (k j : Nat)
    (hj : j < ys.length) (hkj : k + j < xs.length) (he : xs.drop k = ys) :
    ys[j]'hj = xs[k + j]'hkj := by
  subst he; exact List.getElem_drop

theorem list_getElem_eq9 {α : Type} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (he : i = j) :
    xs[i]'hi = xs[j]'hj := by
  subst he; rfl

theorem infix_labelAddr_eq {h : Host} {prog : List Directive} {k : Nat} {l : Sym}
    (hu : x64ScalarTarget.LabelsUnique h)
    (hinf : prog.IsInfixAt (x64ScalarMach.prog h) k)
    (hl : prog[0]? = some (x64Frame.label l)) :
    x64ScalarMach.labelAddr h l = x64ScalarMach.addrOf h k := by
  have hk := infix_getElem?_zero hinf hl
  exact x64ScalarTarget.frameSpec.labelAddr_eq hk fun j hj heq =>
    absurd (hu j k l heq hk) (Nat.ne_of_lt hj)

theorem defined_labelAddr_eq {h : Host} {l : Sym}
    (hu : x64ScalarTarget.LabelsUnique h) (hd : x64ScalarTarget.Defined h l) :
    ∃ j, (x64ScalarMach.prog h)[j]? = some (x64Frame.label l) ∧
      x64ScalarMach.labelAddr h l = x64ScalarMach.addrOf h j := by
  obtain ⟨j, hj⟩ := hd
  exact ⟨j, hj, x64ScalarTarget.frameSpec.labelAddr_eq hj fun i hi heq =>
    absurd (hu i j l heq hj) (Nat.ne_of_lt hi)⟩

theorem listNoSpZero0_prependLbl (cur : RegaTask0) (st : RegaSt0) (ctrl : CtrlSt0) :
    ListNoSpZero0 (regaPrependLbl0 cur { st with revDirs := [] } ctrl).revDirs := by
  dsimp only [regaPrependLbl0]
  by_cases h0 : cur.lblId = 0
  · simp only [h0, ↓reduceIte]; exact listNoSpZero0_nil
  · simp only [h0, ↓reduceIte]
    exact listNoSpZero0_cons (fun h => Dir0.noConfusion h) listNoSpZero0_nil

theorem regaPrependLbl0_dirs_eq (cur : RegaTask0) (st : RegaSt0) (ctrl : CtrlSt0) :
    let st0 := regaPrependLbl0 cur { st with revDirs := [] } ctrl
    st0.revDirs = if cur.lblId = 0 then [] else [.label (.loc ctrl.fnIdx cur.lblId)] := by
  dsimp only [regaPrependLbl0]
  by_cases h0 : cur.lblId = 0 <;> simp only [h0, ↓reduceIte]

theorem sub_add_ofNat_le (a : BitVec 64) {n k : Nat} (hle : k ≤ n) :
    a - BitVec.ofNat 64 n + BitVec.ofNat 64 k = a - BitVec.ofNat 64 (n - k) := by
  have h1 : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - k) + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.sub_add_cancel hle]
  rw [h1, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc, BitVec.sub_add_cancel,
    ← BitVec.sub_eq_add_neg]

theorem fnFrameInv0_mem_slots {ns : UInt32} {s0 : MachineData} {ra0 : Int64} {n : Nat}
    {Rf : Mem 64 → Prop} {mCur : Mem 64} {s : MachineData} {σ : List (BitVec 64)}
    (h : FnFrameInv0 ns s0 ra0 n Rf mCur s σ) :
    s.dmem =⋆ array64 (s.regs.get64 .rsp) σ ⋆
      (Eq mCur ⋆ x64ScalarFramePreds.Saved (s0.regs.get64 .rsp) ra0 ns.toNat ⋆
        region (s0.regs.get64 .rsp - BitVec.ofNat 64 n) (n - x64FrameSize ns.toNat) ⋆ Rf) :=
  sep_cast h.2.2.2 (by ac_rfl)

theorem fnFrameInv0_of_eq {ns : UInt32} {s0 : MachineData} {ra0 : Int64} {n : Nat}
    {Rf : Mem 64 → Prop} {mCur : Mem 64} {s s' : MachineData} {σ : List (BitVec 64)}
    {clob : List Reg64} {fClob : FlagMask}
    (h : FnFrameInv0 ns s0 ra0 n Rf mCur s σ)
    (hfr : x64ScalarMach.Frame x64CondReads s s' clob [] fClob)
    (hrsp : .rsp ∉ clob) (hcs : ∀ r ∈ x64Frame.calleeSaved, r ∉ clob)
    (hmem : s'.dmem = s.dmem) :
    FnFrameInv0 ns s0 ra0 n Rf mCur s' σ := by
  obtain ⟨hlen, hr, hcal, hm⟩ := h
  have hrsp' : s'.regs.get64 .rsp = s.regs.get64 .rsp := hfr.1 .rsp hrsp
  refine ⟨hlen, hrsp'.trans hr,
    fun r hrm => (hfr.1 r (hcs r hrm)).trans (hcal r hrm), ?_⟩
  rw [hmem, hrsp']
  exact hm

theorem escOuterAgree0_of_slotsAgree0 {esc : Array Nat} {preSt : PreSt0} {st : RegaSt0}
    {p : PreItem0} {cur : RegaTask0} {vT : List Ty0} {vs : List ((ty : Ty) × Val ty)}
    {σ : List (BitVec 64)} {info : LblInfo0} {outerVs : List ((ty : Ty) × Val ty)}
    {pLen : Nat}
    (hag : SlotsAgree0 esc preSt st p cur vT vs σ)
    (hplen : pLen + info.outerVenv.length = cur.venv.length)
    (hv : cur.venv.drop pLen = info.outerVenv)
    (hvt : vT.drop pLen = info.outerVT)
    (hvs : vs.drop pLen = outerVs) :
    EscOuterAgree0 esc st.vslot info outerVs σ := by
  obtain ⟨hv_len, henv, hslot⟩ := hag
  have hov_len : info.outerVenv.length = outerVs.length := by
    rw [← hv, ← hvs, List.length_drop, List.length_drop, hv_len]
  have henv_drop : EnvTypesOk0 info.outerVT outerVs := by
    rw [← hvt, ← hvs]
    have hplen_le : pLen ≤ vT.length :=
      (envTypesOk0_length henv).trans hv_len.symm ▸ add_le_left9 hplen
    clear hvt hvs hv hplen hslot hv_len hov_len
    induction pLen generalizing vT vs with
    | zero => exact henv
    | succ k ih =>
      cases vT with
      | nil => exact absurd hplen_le (Nat.not_le_of_gt (Nat.zero_lt_succ _))
      | cons _ ts => cases vs with
        | nil => exact False.elim henv
        | cons _ ws => exact ih henv.2 (Nat.le_of_succ_le_succ hplen_le)
  refine ⟨hov_len, henv_drop, fun idx hi hesc => ?_⟩
  have hpi : pLen + idx < cur.venv.length := hplen ▸ Nat.add_lt_add_left hi pLen
  have hvid_eq : info.outerVenv[idx]'hi = cur.venv[pLen + idx]'hpi :=
    list_drop_getElem9 cur.venv info.outerVenv pLen idx hi hpi hv
  have hlv : LiveInTask0 esc preSt st p cur (cur.venv[pLen + idx]'hpi).toNat :=
    Or.inl ⟨hvid_eq ▸ hesc, by rw [UInt32.ofNat_toNat]; exact List.getElem_mem _⟩
  obtain ⟨hsl, hvs', ht', hcanon⟩ := hslot (pLen + idx) hpi hlv
  have hvs_lt : idx < outerVs.length := hov_len ▸ hi
  have ht_lt : idx < info.outerVT.length := (envTypesOk0_length henv_drop).symm ▸ hvs_lt
  have hvs_eq : outerVs[idx]'hvs_lt = vs[pLen + idx]'hvs' :=
    list_drop_getElem9 vs outerVs pLen idx hvs_lt hvs' hvs
  have hvt_eq : info.outerVT[idx]'ht_lt = vT[pLen + idx]'ht' :=
    list_drop_getElem9 vT info.outerVT pLen idx ht_lt ht' hvt
  have hsl' : (arrGetU0 st.vslot (info.outerVenv[idx]'hi)).toNat < σ.length := hvid_eq ▸ hsl
  refine ⟨hsl', hvs_lt, ht_lt, ?_⟩
  rw [list_getElem_eq9 σ hsl' hsl (congrArg UInt32.toNat (congrArg (arrGetU0 st.vslot) hvid_eq)),
    hvs_eq, hvt_eq]
  exact hcanon

theorem escOuterAgree0_vslot_congr {esc : Array Nat} {vsl1 vsl2 : Array Nat}
    {info : LblInfo0} {outerVs : List ((ty : Ty) × Val ty)} {σ : List (BitVec 64)} {bound : Nat}
    (hbd : ∀ w ∈ info.outerVenv, w.toNat < bound)
    (heq : ∀ v < bound, arrGetU0 vsl1 (UInt32.ofNat v) = arrGetU0 vsl2 (UInt32.ofNat v))
    (h : EscOuterAgree0 esc vsl1 info outerVs σ) :
    EscOuterAgree0 esc vsl2 info outerVs σ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun idx hi hesc => ?_⟩
  have hw := heq _ (hbd _ (List.getElem_mem hi))
  rw [UInt32.ofNat_toNat] at hw
  obtain ⟨hsl, hvs, ht, hcanon⟩ := h3 idx hi hesc
  have hsl' : (arrGetU0 vsl2 (info.outerVenv[idx]'hi)).toNat < σ.length := hw ▸ hsl
  refine ⟨hsl', hvs, ht, ?_⟩
  rw [list_getElem_eq9 σ hsl' hsl (congrArg UInt32.toNat hw.symm)]
  exact hcanon

theorem escOuterAgree0_mem_congr {esc : Array Nat} {vslot : Array Nat}
    {info : LblInfo0} {outerVs : List ((ty : Ty) × Val ty)} {σ σ' : List (BitVec 64)}
    (hlen : σ'.length = σ.length)
    (hmem : ∀ idx (hi : idx < info.outerVenv.length), esc.getD info.outerVenv[idx].toNat 0 = 1 →
      ∀ hsl : (arrGetU0 vslot (info.outerVenv[idx]'hi)).toNat < σ.length,
        σ'[(arrGetU0 vslot (info.outerVenv[idx]'hi)).toNat]'(hlen ▸ hsl) =
          σ[(arrGetU0 vslot (info.outerVenv[idx]'hi)).toNat]'hsl)
    (h : EscOuterAgree0 esc vslot info outerVs σ) :
    EscOuterAgree0 esc vslot info outerVs σ' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun idx hi hesc => ?_⟩
  obtain ⟨hsl, hvs, ht, hcanon⟩ := h3 idx hi hesc
  refine ⟨hlen ▸ hsl, hvs, ht, ?_⟩
  rw [hmem idx hi hesc hsl]; exact hcanon

theorem glEntrySem0_eq_vslot_nextSlot {h : Host} {symName : Sym0 → Sym}
    {post : MachineState → Prop} {ns : UInt32} {s0 : MachineData} {ra0 : Int64} {n : Nat}
    {Rf : Mem 64 → Prop} {esc : Array Nat} {st st' : RegaSt0} {cur cur' : RegaTask0}
    {mCur mCur' : TaskMeta0} {vs : List ((ty : Ty) × Val ty)} {fnIdx : UInt32} :
    ∀ {gl : List LblInfo0} {ls : List ((ts : List Ty) × Cont ts)},
      GlEntriesSem0 h symName post ns s0 ra0 n Rf esc st cur mCur vs fnIdx gl ls →
      cur.nextSlot.toNat ≤ cur'.nextSlot.toNat →
      cur'.venv = cur.venv → mCur'.vT = mCur.vT →
      (∀ info ∈ gl, ∃ N,
        (∀ w ∈ info.outerVenv, w.toNat < N) ∧
        ∀ v < N, arrGetU0 st'.vslot (UInt32.ofNat v) = arrGetU0 st.vslot (UInt32.ofNat v)) →
      GlEntriesSem0 h symName post ns s0 ra0 n Rf esc st' cur' mCur' vs fnIdx gl ls
  | [], [], _, _, _, _, _ => trivial
  | [], _ :: _, hgl, _, _, _, _ => False.elim hgl
  | _ :: _, [], hgl, _, _, _, _ => False.elim hgl
  | info :: glRest, lentry :: lsRest, hgl, hnxt, hvenv, hvT, houter => by
    refine ⟨?_, glEntrySem0_eq_vslot_nextSlot hgl.2 hnxt hvenv hvT
      fun inf hinf => houter inf (List.mem_cons_of_mem _ hinf)⟩
    obtain ⟨hn_le, hdef, outerVs, pLen, hplen, hv, hvt, hvs, J, rfl, hj⟩ := hgl.1
    obtain ⟨N, hN_bd, hN_eq⟩ := houter info List.mem_cons_self
    refine ⟨Nat.le_trans hn_le hnxt, hdef, outerVs, pLen, hvenv ▸ hplen, hvenv ▸ hv,
      hvT ▸ hvt, hvs, J, rfl, fun xs m' hJ s' σ' hfr hesc htup => ?_⟩
    exact hj xs m' hJ s' σ' hfr (escOuterAgree0_vslot_congr hN_bd hN_eq hesc) htup

theorem glEntrySem0_pushTys0 {h : Host} {symName : Sym0 → Sym}
    {post : MachineState → Prop} {ns : UInt32} {s0 : MachineData} {ra0 : Int64} {n : Nat}
    {Rf : Mem 64 → Prop} {esc : Array Nat} {st st' : RegaSt0} {cur cur' : RegaTask0}
    {mCur mCur' : TaskMeta0} {vs : List ((ty : Ty) × Val ty)} {fnIdx : UInt32}
    {bs : List Ty0} {rvs : Tup Val (ty0ListToTy bs)} {nv : UInt32} :
    ∀ {gl : List LblInfo0} {ls : List ((ts : List Ty) × Cont ts)},
      GlEntriesSem0 h symName post ns s0 ra0 n Rf esc st cur mCur vs fnIdx gl ls →
      cur.nextSlot.toNat ≤ cur'.nextSlot.toNat →
      cur'.venv = pushFreshVids0 bs.length nv cur.venv →
      mCur'.vT = pushTys0 bs mCur.vT →
      (∀ info ∈ gl, ∃ N,
        (∀ w ∈ info.outerVenv, w.toNat < N) ∧
        ∀ v < N, arrGetU0 st'.vslot (UInt32.ofNat v) = arrGetU0 st.vslot (UInt32.ofNat v)) →
      GlEntriesSem0 h symName post ns s0 ra0 n Rf esc st' cur' mCur'
        (pushTup rvs vs) fnIdx gl ls
  | [], [], _, _, _, _, _ => trivial
  | [], _ :: _, hgl, _, _, _, _ => False.elim hgl
  | _ :: _, [], hgl, _, _, _, _ => False.elim hgl
  | info :: glRest, lentry :: lsRest, hgl, hnxt, hvenv, hvT, houter => by
    refine ⟨?_, glEntrySem0_pushTys0 hgl.2 hnxt hvenv hvT
      fun inf hinf => houter inf (List.mem_cons_of_mem _ hinf)⟩
    obtain ⟨hn_le, hdef, outerVs, pLen, hplen, hv, hvt, hvs, J, rfl, hj⟩ := hgl.1
    obtain ⟨N, hN_bd, hN_eq⟩ := houter info List.mem_cons_self
    refine ⟨Nat.le_trans hn_le hnxt, hdef, outerVs, bs.length + pLen, ?_, ?_, ?_, ?_, J, rfl,
      fun xs m' hJ s' σ' hfr hesc htup => ?_⟩
    · rw [hvenv, pushFreshVids0_length, Nat.add_assoc, hplen, Nat.add_comm]
    · rw [hvenv, ← list_drop_drop9, pushFreshVids0_drop, hv]
    · rw [hvT, ← list_drop_drop9, pushTys0_drop, hvt]
    · rw [← list_drop_drop9, pushTup_drop, hvs]
    · exact hj xs m' hJ s' σ' hfr (escOuterAgree0_vslot_congr hN_bd hN_eq hesc) htup

/-- Slot agreement for freshly bound variables (`nv .. nv + ts.length - 1`). -/
@[expose] def PushAgree0 (esc : Array Nat) (remUses vslot : Array Nat) (nv : UInt32) :
    (ts : List Ty0) → Tup Val (ty0ListToTy ts) → List (BitVec 64) → Prop
  | [], (), _ => True
  | t :: rest, (x, xs), σ =>
    ((0 < remUses.getD nv.toNat 0 ∨ 0 < esc.getD nv.toNat 0) →
      ∃ hsl : (arrGetU0 vslot nv).toNat < σ.length,
        σ[(arrGetU0 vslot nv).toNat]'hsl = toCanon64 t x) ∧
    PushAgree0 esc remUses vslot (nv + 1) rest xs σ

theorem pushAgree0_mono_esc_rem {esc remUses : Array Nat} {vslot1 vslot2 : Array Nat}
    {σ : List (BitVec 64)} :
    ∀ (ts : List Ty0) (xs : Tup Val (ty0ListToTy ts)) (nv : UInt32),
      nv.toNat + ts.length < 2 ^ 31 →
      (∀ k < ts.length, arrGetU0 vslot1 (nv + UInt32.ofNat k) =
        arrGetU0 vslot2 (nv + UInt32.ofNat k)) →
      PushAgree0 esc remUses vslot1 nv ts xs σ → PushAgree0 esc remUses vslot2 nv ts xs σ
  | [], (), _, _, _, _ => trivial
  | _ :: rest, (_, xs), nv, hnv, heq, ⟨h1, h2⟩ => by
    simp only [List.length_cons] at hnv
    have heq0 := heq 0 (Nat.zero_lt_succ _)
    rw [u32_add_zero] at heq0
    refine ⟨fun hneed => by rw [← heq0]; exact h1 hneed,
      pushAgree0_mono_esc_rem rest xs (nv + 1)
        (by rw [u32_add1_toNat7 (lt32_of_lt31_9b (add_le_lt9
              (Nat.succ_le_succ (Nat.zero_le _)) hnv)), ← add_succ_comm9]; exact hnv)
        (fun k hk => by
          have h1 := heq (k + 1) (Nat.succ_lt_succ hk)
          rwa [u32_add_ofNat_succ9] at h1) h2⟩

theorem pushFresh_slotsAgree0_aux (esc : Array Nat) (preSt' : PreSt0) (st' : RegaSt0)
    (p' : PreItem0) (t' : RegaTask0) (σ : List (BitVec 64)) :
    ∀ (ts : List Ty0) (xs : Tup Val (ty0ListToTy ts)) (nv : UInt32)
      (venv : List UInt32) (vT : List Ty0) (vs : List ((ty : Ty) × Val ty)),
      nv.toNat + ts.length < 2 ^ 31 →
      venv.length = vs.length → EnvTypesOk0 vT vs →
      (∀ v ∈ venv, v.toNat < nv.toNat) →
      (∀ (idx : Nat) (_hi : idx < venv.length),
        let vid := venv[idx]
        LiveInTask0 esc preSt' st' p' t' vid.toNat →
        ∃ (hsl : (arrGetU0 st'.vslot vid).toNat < σ.length) (hvs : idx < vs.length)
          (ht : idx < vT.length),
          HoldsCanon640 vT[idx] vs[idx] σ[(arrGetU0 st'.vslot vid).toNat]) →
      PushAgree0 esc st'.remUses st'.vslot nv ts xs σ →
      (pushFreshVids0 ts.length nv venv).length = (pushTup xs vs).length ∧
      EnvTypesOk0 (pushTys0 ts vT) (pushTup xs vs) ∧
      ∀ (idx : Nat) (hi : idx < (pushFreshVids0 ts.length nv venv).length),
        let vid := (pushFreshVids0 ts.length nv venv)[idx]
        LiveInTask0 esc preSt' st' p' t' vid.toNat →
        ∃ (hsl : (arrGetU0 st'.vslot vid).toNat < σ.length)
          (hvs : idx < (pushTup xs vs).length)
          (ht : idx < (pushTys0 ts vT).length),
          HoldsCanon640 (pushTys0 ts vT)[idx] (pushTup xs vs)[idx]
            σ[(arrGetU0 st'.vslot vid).toNat] := by
  intro ts
  induction ts with
  | nil =>
    intro xs nv venv vT vs _ hlen henv _ hold _
    cases xs
    exact ⟨hlen, henv, hold⟩
  | cons t rest ih =>
    intro xs nv venv vT vs hnv hlen henv hbd hold hpa
    simp only [List.length_cons] at hnv
    rcases xs with ⟨x, restX⟩
    have hnv1 : (nv + 1).toNat = nv.toNat + 1 :=
      u32_add1_toNat7 (lt32_of_lt31_9b (add_le_lt9 (Nat.succ_le_succ (Nat.zero_le _)) hnv))
    dsimp only [PushAgree0] at hpa
    have hbd1 : ∀ v ∈ nv :: venv, v.toNat < (nv + 1).toNat := fun v hv =>
      (List.mem_cons.mp hv).elim (fun h => by subst h; rw [hnv1]; exact Nat.lt_succ_self _)
        (fun hv' => hnv1.symm ▸ Nat.lt_succ_of_lt (hbd v hv'))
    have hold1 : ∀ (idx : Nat) (_hi : idx < (nv :: venv).length),
        let vid := (nv :: venv)[idx]
        LiveInTask0 esc preSt' st' p' t' vid.toNat →
        ∃ (hsl : (arrGetU0 st'.vslot vid).toNat < σ.length)
          (hvs : idx < (⟨ty0ToTy t, x⟩ :: vs).length)
          (ht : idx < (t :: vT).length),
          HoldsCanon640 (t :: vT)[idx] (⟨ty0ToTy t, x⟩ :: vs)[idx]
            σ[(arrGetU0 st'.vslot vid).toNat] := by
      intro idx hi
      cases idx with
      | zero =>
        dsimp only [List.getElem_cons_zero]
        intro hlv
        have hneed : 0 < st'.remUses.getD nv.toNat 0 ∨ 0 < esc.getD nv.toNat 0 :=
          hlv.elim (fun ⟨hes, _⟩ => Or.inr (hes.symm ▸ Nat.zero_lt_one))
            (fun ⟨_, _, hpos⟩ => Or.inl hpos)
        obtain ⟨hsl, heq⟩ := hpa.1 hneed
        refine ⟨hsl, Nat.zero_lt_succ _, Nat.zero_lt_succ _, ?_⟩
        rw [heq]; exact holdsCanon640_mk x
      | succ idx' =>
        dsimp only [List.getElem_cons_succ]
        intro hlv
        obtain ⟨hsl, hvs, ht, hcanon⟩ := hold idx' (Nat.lt_of_succ_lt_succ hi) hlv
        exact ⟨hsl, Nat.succ_lt_succ hvs, Nat.succ_lt_succ ht, hcanon⟩
    exact ih restX (nv + 1) (nv :: venv) (t :: vT) (⟨ty0ToTy t, x⟩ :: vs)
      (by rw [hnv1, ← add_succ_comm9]; exact hnv) (congrArg Nat.succ hlen)
      (envTypesOk0_cons henv) hbd1 hold1 hpa.2

private theorem arrGetU0_eq9 (arr : Array Nat) (i : UInt32) :
    (arrGetU0 arr i).toNat = arr.getD i.toNat 0 % 2 ^ 32 := by
  dsimp only [arrGetU0]; exact u32_toNat_ofNat7 _

theorem allocSlot0_spec9 (free : List UInt32) (nxt maxSl : UInt32) (maxBd : Nat)
    (hinv : SlotPoolInv0 free nxt maxSl maxBd) (hlt : nxt.toNat + 1 ≤ maxBd) :
    let sp := allocSlot0 free nxt maxSl
    SlotPoolInv0 sp.free sp.nxt sp.maxSlots maxBd ∧
    sp.slot.toNat < sp.nxt.toNat ∧
    nxt.toNat ≤ sp.nxt.toNat ∧ sp.nxt.toNat ≤ nxt.toNat + 1 ∧
    (sp.slot ∈ free ∨ sp.slot = nxt) ∧
    (∀ x, x ∈ sp.free ↔ x ∈ free ∧ x ≠ sp.slot) := by
  cases free with
  | nil =>
    dsimp only [allocSlot0]
    obtain ⟨_, _, h1, h2, hmax_bd⟩ := hinv
    have hadd1 : (nxt + 1).toNat = nxt.toNat + 1 :=
      u32_add1_toNat7 (lt32_of_lt31_9b (Nat.lt_of_le_of_lt hlt hmax_bd))
    refine ⟨⟨List.nodup_nil, fun _ hm => False.elim (List.not_mem_nil hm), ?_, ?_, hmax_bd⟩,
      hadd1.symm ▸ Nat.lt_succ_self _, hadd1.symm ▸ Nat.le_succ _, hadd1 ▸ Nat.le_refl _,
      Or.inr rfl, fun x => ⟨fun hm => False.elim (List.not_mem_nil hm),
        fun ⟨hm, _⟩ => False.elim (List.not_mem_nil hm)⟩⟩
    · rw [u32Max0_toNat, hadd1]; exact Nat.le_max_right _ _
    · rw [u32Max0_toNat, hadd1]; exact Nat.max_le.mpr ⟨h2, hlt⟩
  | cons s rest =>
    dsimp only [allocSlot0]
    obtain ⟨hnd0, hflt0, h1, h2, hmax_bd⟩ := hinv
    obtain ⟨hnin, hnd⟩ := List.nodup_cons.mp hnd0
    have hs_lt : s.toNat < nxt.toNat := hflt0 s List.mem_cons_self
    have hs1_le : s.toNat + 1 ≤ maxBd := Nat.le_trans hs_lt (Nat.le_trans (Nat.le_succ _) hlt)
    have hadd1 : (s + 1).toNat = s.toNat + 1 :=
      u32_add1_toNat7 (lt32_of_lt31_9b (Nat.lt_of_le_of_lt hs1_le hmax_bd))
    refine ⟨⟨hnd, fun x hx => hflt0 x (List.mem_cons_of_mem _ hx), ?_, ?_, hmax_bd⟩,
      hs_lt, Nat.le_refl _, Nat.le_add_right _ _, Or.inl List.mem_cons_self, fun x => ?_⟩
    · rw [u32Max0_toNat]; exact Nat.le_trans h1 (Nat.le_max_left _ _)
    · rw [u32Max0_toNat, hadd1]; exact Nat.max_le.mpr ⟨h2, hs1_le⟩
    · exact ⟨fun hx => ⟨List.mem_cons_of_mem _ hx, fun h => hnin (h ▸ hx)⟩,
        fun ⟨hx, hne⟩ => (List.mem_cons.mp hx).elim (fun h => absurd h hne) id⟩

private theorem bindOneSlot0_pool9 (esc : Array Nat) (reg : Reg64) (st : RegaSt0)
    (free : List UInt32) (nxt : UInt32) (maxBd : Nat)
    (hpool : SlotPoolInv0 free nxt st.maxSlots maxBd) (hlt : nxt.toNat + 1 ≤ maxBd) :
    let bo := bindOneSlot0 esc reg st free nxt
    SlotPoolInv0 bo.free bo.nxt bo.st.maxSlots maxBd ∧
    nxt.toNat ≤ bo.nxt.toNat ∧ bo.nxt.toNat ≤ nxt.toNat + 1 ∧
    (∀ x, x ∈ bo.free → x ∈ free) := by
  dsimp only [bindOneSlot0]
  by_cases hn : (decide (0 < arrGetU0 st.remUses st.nextVid) ||
      decide (0 < arrGetU0 esc st.nextVid)) = true
  · simp only [hn, ↓reduceIte]
    have hs := allocSlot0_spec9 free nxt st.maxSlots maxBd hpool hlt
    exact ⟨hs.1, hs.2.2.1, hs.2.2.2.1, fun q hq => ((hs.2.2.2.2.2 q).mp hq).1⟩
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hpool, Nat.le_refl _, Nat.le_succ _, fun _ hq => hq⟩

theorem bindRetsN0_run_spec {symName : Sym0 → Sym} {h : Host} {esc : Array Nat}
    {G : Mem 64 → Prop} {post : MachineState → Prop} :
    ∀ (ts : List Ty0) (k : Nat) (rem idx : UInt32) (bl : BindListOut0)
      (xs : Tup Val (ty0ListToTy ts)) (σ : List (BitVec 64)) (s : MachineData) (maxBd : Nat),
      let bl0 : BindListOut0 := { bl with st := { bl.st with revDirs := [] } }
      let bl' := bindRetsN0 esc rem idx bl0
      rem.toNat = ts.length → idx.toNat + ts.length ≤ 7 →
      tupAbiHolds0 s true idx.toNat ts xs →
      bl.st.vslot.size = bl.st.nextVid.toNat →
      bl.st.nextVid.toNat + ts.length < 2 ^ 31 →
      SlotPoolInv0 bl.free bl.nxt bl.st.maxSlots maxBd →
      bl.nxt.toNat + ts.length ≤ maxBd →
      bl'.st.maxSlots.toNat ≤ σ.length →
      (∀ j < ts.length, esc.getD (bl.st.nextVid.toNat + j) 0 < 2 ^ 32 ∧
        bl.st.remUses.getD (bl.st.nextVid.toNat + j) 0 < 2 ^ 32) →
      (s.dmem =⋆ array64 (s.regs.get64 .rsp) σ ⋆ G) →
      x64ScalarMach.FallsTo x64CondReads h k
        (toAmd64Program symName (emitFwd0 bl'.st.revDirs)) [.r10] [] maskNone s
        (fun s' => ∃ (σ' : List (BitVec 64)) (hσ' : σ'.length = σ.length),
          (∀ q : UInt32, q.toNat < bl.nxt.toNat → q ∉ bl.free →
            ∀ hq : q.toNat < σ.length, σ'[q.toNat]'(hσ' ▸ hq) = σ[q.toNat]'hq) ∧
          PushAgree0 esc bl'.st.remUses bl'.st.vslot bl.st.nextVid ts xs σ' ∧
          (s'.dmem =⋆ array64 (s'.regs.get64 .rsp) σ' ⋆ G)) post := by
  intro ts
  induction ts with
  | nil =>
    intro k rem idx bl xs σ s maxBd bl0 bl' hrem _ _ _ _ _ _ _ _ hmem
    cases xs
    have hr0 : rem = 0 := u32_ext7 hrem
    have hrev : bl'.st.revDirs = [] := by
      dsimp only [bl', bl0]; subst hr0; rw [bindRetsN0.eq_def]; simp
    rw [hrev]
    dsimp only [emitFwd0, List.reverse_nil, toAmd64Program, List.flatMap_nil]
    refine Machine.FallsTo.nil ⟨σ, rfl, fun _ _ _ _ => rfl, trivial, hmem⟩
  | cons t rest ih =>
    intro k rem idx bl xs σ s maxBd bl0 bl' hrem hidx htup hvsz hnv hpool hnxt hms hbd hmem
    change Val (ty0ToTy t) × Tup Val (ty0ListToTy rest) at xs
    simp only [List.length_cons] at hnv hnxt
    rcases xs with ⟨x, restX⟩
    dsimp only [tupAbiHolds0] at htup
    have hrem_pos : 0 < rem.toNat := hrem ▸ Nat.zero_lt_succ _
    have hrne : rem ≠ 0 := u32_ne_zero_of_pos9 hrem_pos
    have hsub : (rem - 1).toNat = rest.length := u32_sub1_eq_of_succ9 hrem
    have hidx1_le : idx.toNat + 1 ≤ 7 :=
      Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _) hidx
    have hidx1 : (idx + 1).toNat = idx.toNat + 1 :=
      u32_add1_toNat7 (Nat.lt_of_le_of_lt hidx1_le (by decide))
    let bo := bindOneSlot0 esc (abiRegAt0 true idx) bl0.st bl0.free bl0.nxt
    let bl1 : BindListOut0 := ⟨bo.vid :: bl0.venv, bo.st, bo.free, bo.nxt⟩
    let bl1Clean : BindListOut0 := { bl1 with st := { bl1.st with revDirs := [] } }
    let bl'1 := bindRetsN0 esc (rem - 1) (idx + 1) bl1Clean
    have hbo_spec := bindRetsN0_spec esc (t :: rest).length rem idx bl0 maxBd
      hrem hvsz (by simp only [List.length_cons]; exact hnv)
      hpool (by simp only [List.length_cons]; exact hnxt) hbd
    have hbr_tail := bindRetsN0_revDirs esc rest.length (rem - 1) (idx + 1) bl1 hsub
    dsimp only at hbr_tail
    have hbl'_eq : bl' = bindRetsN0 esc (rem - 1) (idx + 1) bl1 := by
      dsimp only [bl']; rw [bindRetsN0.eq_def]; simp only [hrne, ↓reduceDIte]; rfl
    have hrev_split : bl'.st.revDirs = bl'1.st.revDirs ++ bo.st.revDirs := by
      rw [hbl'_eq, hbr_tail.2.2.2.1]
    have hbl'_st_eq : bl'.st = { bl'1.st with revDirs := bl'1.st.revDirs ++ bo.st.revDirs } := by
      rw [hbl'_eq, hbr_tail.2.2.2.1]
    have hbo_ms_le : bo.st.maxSlots.toNat ≤ bl'.st.maxSlots.toNat :=
      hbl'_eq.symm ▸ bindRetsN0_maxSlots_le esc rest.length (rem - 1) (idx + 1) bl1 hsub
    obtain ⟨h1_nv_eq, h1_nv, h1_sz, h1_rem, _, _⟩ := bindOneSlot0_basic9 esc (abiRegAt0 true idx)
      bl0.st bl0.free bl0.nxt hvsz
      (lt32_of_lt31_9b (add_le_lt9 (Nat.succ_le_succ (Nat.zero_le _)) hnv))
    have hnxt1_le : bl.nxt.toNat + 1 ≤ maxBd :=
      Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _) hnxt
    obtain ⟨h1_pool, h1_nlo, h1_nhi, h1_fr⟩ := bindOneSlot0_pool9 esc (abiRegAt0 true idx)
      bl0.st bl0.free bl0.nxt maxBd hpool hnxt1_le
    have h1_nxt_le : bl.nxt.toNat ≤ bo.nxt.toNat ∧ bo.nxt.toNat ≤ bl.nxt.toNat + 1 :=
      ⟨h1_nlo, h1_nhi⟩
    have hneed_iff :
        ((decide (0 < arrGetU0 bl0.st.remUses bl0.st.nextVid) ||
          decide (0 < arrGetU0 esc bl0.st.nextVid)) = true) ↔
        (0 < bl.st.remUses.getD bl.st.nextVid.toNat 0 ∨
          0 < esc.getD bl.st.nextVid.toNat 0) := by
      have hre := arrGetU0_eq9 bl0.st.remUses bl0.st.nextVid
      have hee := arrGetU0_eq9 esc bl0.st.nextVid
      dsimp only [bl0] at hre hee ⊢
      rw [Nat.mod_eq_of_lt (by simpa only [Nat.add_zero] using
        (hbd 0 (Nat.zero_lt_succ _)).2)] at hre
      rw [Nat.mod_eq_of_lt (by simpa only [Nat.add_zero] using
        (hbd 0 (Nat.zero_lt_succ _)).1)] at hee
      simp only [Bool.or_eq_true, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, UInt32.toNat_zero,
        hre, hee]
    have h1_nv_bd : bl1.st.nextVid.toNat + rest.length < 2 ^ 31 := by
      dsimp only [bl1]; rw [h1_nv, ← add_succ_comm9]; exact hnv
    have h1_nxt_bd : bl1.nxt.toNat + rest.length ≤ maxBd :=
      Nat.le_trans (Nat.add_le_add_right h1_nhi rest.length)
        (add_succ_comm9 bl.nxt.toNat rest.length ▸ hnxt)
    have h1_slot_spec := bindRetsN0_spec esc rest.length (rem - 1) (idx + 1) bl1Clean maxBd
      hsub h1_sz h1_nv_bd h1_pool h1_nxt_bd
      (fun j hj => by
        dsimp only [bl1Clean, bl1]; rw [h1_nv, h1_rem, Nat.add_assoc, Nat.add_comm 1 j]
        exact hbd (j + 1) (Nat.succ_lt_succ hj))
    dsimp only [bl1Clean, bl1] at h1_slot_spec
    have hbo_exec :
        x64ScalarMach.FallsTo x64CondReads h k
          (toAmd64Program symName (emitFwd0 bo.st.revDirs)) [.r10] [] maskNone s
          (fun s1 => ∃ (σ1 : List (BitVec 64)) (hσ1 : σ1.length = σ.length),
            (∀ q : UInt32, q.toNat < bl.nxt.toNat → q ∉ bl.free →
              ∀ hq : q.toNat < σ.length, σ1[q.toNat]'(hσ1 ▸ hq) = σ[q.toNat]'hq) ∧
            ((0 < bl.st.remUses.getD bl.st.nextVid.toNat 0 ∨
              0 < esc.getD bl.st.nextVid.toNat 0) →
              ∃ hsl : (arrGetU0 bl'.st.vslot bl.st.nextVid).toNat < σ1.length,
                σ1[(arrGetU0 bl'.st.vslot bl.st.nextVid).toNat]'hsl = toCanon64 t x ∧
                (arrGetU0 bl'.st.vslot bl.st.nextVid).toNat < bo.nxt.toNat ∧
                arrGetU0 bl'.st.vslot bl.st.nextVid ∉ bo.free) ∧
            tupAbiHolds0 s1 true (idx + 1).toNat rest restX ∧
            (s1.dmem =⋆ array64 (s1.regs.get64 .rsp) σ1 ⋆ G)) post := by
      dsimp only [bo, bindOneSlot0]
      by_cases hn : (decide (0 < arrGetU0 bl0.st.remUses bl0.st.nextVid) ||
          decide (0 < arrGetU0 esc bl0.st.nextVid)) = true
      · simp only [hn, ↓reduceIte]
        let sp := allocSlot0 bl0.free bl0.nxt bl0.st.maxSlots
        have hsp := allocSlot0_spec9 bl0.free bl0.nxt bl0.st.maxSlots maxBd hpool hnxt1_le
        have hsp_lt_σ : sp.slot.toNat < σ.length := by
          have hbo_n : bo.nxt = sp.nxt := by dsimp only [bo, bindOneSlot0]; simp [hn, sp]
          exact Nat.lt_of_lt_of_le (hbo_n.symm ▸ hsp.2.1)
            (Nat.le_trans h1_pool.2.2.1 (Nat.le_trans hbo_ms_le hms))
        have hst_spec := emitSlotMem0_st_spec (symName := symName) (h := h) (k := k)
          (post := post) (abiRegAt0 true idx) (abiRegAt0_ne_r10 true idx) sp.slot hsp_lt_σ hmem
        refine Machine.FallsTo.conseq hst_spec fun s1 hd1 hfr1 => ?_
        have hfr1_rsp : s1.regs.get64 .rsp = s.regs.get64 .rsp := hfr1.1 .rsp (by simp)
        have hreg_val : s.regs.get64 (abiRegAt0 true idx) = toCanon64 t x := by
          simpa [UInt32.ofNat_toNat] using htup.1
        let σ1 := σ.set sp.slot.toNat (toCanon64 t x)
        have hσ1_len : σ1.length = σ.length := List.length_set
        have hbo_vslot : arrGetU0 bo.st.vslot bl.st.nextVid = sp.slot := by
          apply u32_ext7
          dsimp only [bo, bindOneSlot0]; simp only [hn, ↓reduceIte]
          dsimp only [arrGetU0, bl0]; rw [u32_toNat_ofNat7, arrPush_getD7, hvsz]
          simp only [Nat.lt_irrefl, ↓reduceIte]
          exact Nat.mod_eq_of_lt (UInt32.toNat_lt sp.slot)
        have hslot_eq : arrGetU0 bl'.st.vslot bl.st.nextVid = sp.slot := by
          have hv_pres := h1_slot_spec.2.2.2.2.2.2.2.2.1 bl.st.nextVid.toNat
            (h1_nv.symm ▸ Nat.lt_succ_self _)
          simp only [UInt32.ofNat_toNat] at hv_pres
          have hve : bl'.st.vslot = bl'1.st.vslot := by rw [hbl'_st_eq]
          rw [hve, hv_pres, hbo_vslot]
        have hup_tup : tupAbiHolds0 s1 true (idx + 1).toNat rest restX := by
          rw [hidx1]
          refine tupAbiHolds0_frame (fun r hr => hfr1.1 r hr) (fun j hj => ?_) htup.2
          simp only [List.mem_singleton]
          exact abiRegAt0_ne_r10 true _
        refine ⟨σ1, hσ1_len, fun q hq1 hq2 hqσ => ?_, fun _ => ?_, hup_tup, ?_⟩
        · have hne : q.toNat ≠ sp.slot.toNat := fun heq => by
            have hqe : q = sp.slot := u32_ext7 heq
            rcases hsp.2.2.2.2.1 with hm | hnxt_eq
            · exact hq2 (hqe ▸ hm)
            · exact Nat.lt_irrefl _ (hqe ▸ hnxt_eq ▸ hq1)
          dsimp only [σ1]; rw [List.getElem_set_ne (Ne.symm hne)]
        · refine ⟨by rw [hslot_eq, hσ1_len]; exact hsp_lt_σ, ?_, ?_, ?_⟩
          · simp only [σ1, hslot_eq, List.getElem_set_self]
          · rw [hslot_eq]; exact hsp.2.1
          · rw [hslot_eq]; exact fun hm => ((hsp.2.2.2.2.2 sp.slot).mp hm).2 rfl
        · rw [hfr1_rsp]; dsimp only [σ1]; rw [← hreg_val]; exact hd1
      · simp only [hn, Bool.false_eq_true, ↓reduceIte]
        have hnot : ¬ (0 < bl.st.remUses.getD bl.st.nextVid.toNat 0 ∨
            0 < esc.getD bl.st.nextVid.toNat 0) := fun h => hn (hneed_iff.mpr h)
        dsimp only [emitFwd0, List.reverse_nil, toAmd64Program, List.flatMap_nil]
        refine Machine.FallsTo.nil ⟨σ, rfl, fun _ _ _ _ => rfl,
          fun h => absurd h hnot, hidx1 ▸ htup.2, hmem⟩
    have hcomp_rev :
        emitFwd0 bl'.st.revDirs = emitFwd0 bo.st.revDirs ++ emitFwd0 bl'1.st.revDirs := by
      rw [hrev_split, emitFwd0_append]
    rw [hcomp_rev, toAmd64Program_append]
    refine Machine.FallsTo.weaken (Machine.FallsTo.comp hbo_exec fun s1 hq _ => by
      rcases hq with ⟨σ1, hσ1_len, hq1, hhead1, htup1, hmem1⟩
      have hms1 : bl'1.st.maxSlots.toNat = bl'.st.maxSlots.toNat := by rw [hbl'_st_eq]
      have hih1 := ih (k + (toAmd64Program symName (emitFwd0 bo.st.revDirs)).length)
        (rem - 1) (idx + 1) bl1 restX σ1 s1 maxBd hsub
        (hidx1.symm ▸ (add_succ_comm9 idx.toNat rest.length ▸ hidx)) htup1 h1_sz
        h1_nv_bd h1_pool h1_nxt_bd (hσ1_len.symm ▸ hms1.symm ▸ hms)
        (fun j hj => by
          dsimp only [bl1]; rw [h1_nv, h1_rem, Nat.add_assoc, Nat.add_comm 1 j]
          exact hbd (j + 1) (Nat.succ_lt_succ hj))
        hmem1
      dsimp only [bl1] at hih1
      refine Machine.FallsTo.conseq hih1 fun s2 ⟨σ2, hσ2_len, hq2, htail2, hmem2⟩ _ => ?_
      refine ⟨σ2, hσ2_len.trans hσ1_len, fun q hql hqf hqσ => ?_, ?_, hmem2⟩
      · have hqσ1 : q.toNat < σ1.length := hσ1_len ▸ hqσ
        have hq_nxt1 : q.toNat < bo.nxt.toNat := Nat.lt_of_lt_of_le hql h1_nxt_le.1
        have hq_nf1 : q ∉ bo.free := fun hm => hqf (h1_fr q hm)
        exact (hq2 q hq_nxt1 hq_nf1 hqσ1).trans (hq1 q hql hqf hqσ)
      · dsimp only [PushAgree0]
        refine ⟨fun hneed => ?_, ?_⟩
        · have hneed0 : 0 < bl.st.remUses.getD bl.st.nextVid.toNat 0 ∨
              0 < esc.getD bl.st.nextVid.toNat 0 := by
            rw [hbo_spec.2.2.2.1] at hneed; exact hneed
          obtain ⟨hsl1, heq1, hsl_lt_bonxt, hnf_bo⟩ := hhead1 hneed0
          have hq_step := hq2 (arrGetU0 bl'.st.vslot bl.st.nextVid) hsl_lt_bonxt hnf_bo hsl1
          refine ⟨hσ2_len ▸ hsl1, ?_⟩
          exact hq_step.trans heq1
        · have hrem_eq' : bl'.st.remUses = bl'1.st.remUses := by rw [hbl'_st_eq]
          have hvsl_eq' : bl'.st.vslot = bl'1.st.vslot := by rw [hbl'_st_eq]
          rw [hrem_eq', hvsl_eq', ← h1_nv_eq]
          exact htail2)
      (fun r hr => by
        simp only [List.mem_append, List.mem_singleton] at hr ⊢
        rcases hr with rfl | rfl <;> rfl)
      (fun _ hv => nomatch hv) (by decide)

private theorem bindEntryArgs0_run_spec_aux {symName : Sym0 → Sym} {h : Host} {G : Mem 64 → Prop}
    {post : MachineState → Prop} :
    ∀ (ts : List Ty0) (k : Nat) (i : UInt32) (venv : List UInt32) (st : RegaSt0)
      (xs : Tup Val (ty0ListToTy ts)) (σ : List (BitVec 64)) (s : MachineData),
      let bl0 := bindEntryArgs0 ts i venv { st with revDirs := [] }
      i.toNat + ts.length ≤ 6 → (hi_σ : i.toNat + ts.length ≤ σ.length) →
      tupAbiHolds0 s false i.toNat ts xs →
      (s.dmem =⋆ array64 (s.regs.get64 .rsp) σ ⋆ G) →
      x64ScalarMach.FallsTo x64CondReads h k
        (toAmd64Program symName (emitFwd0 bl0.st.revDirs)) x64ScratchAndAbi [] maskNone s
        (fun s' => ∃ (σ' : List (BitVec 64)) (hσ' : σ'.length = σ.length),
          (∀ q : Nat, ∀ hq : q < i.toNat,
            σ'[q]'(hσ' ▸ Nat.lt_of_lt_of_le hq (Nat.le_trans (Nat.le_add_right _ _) hi_σ)) =
              σ[q]'(Nat.lt_of_lt_of_le hq (Nat.le_trans (Nat.le_add_right _ _) hi_σ))) ∧
          (∀ (j : Nat) (hj : j < ts.length),
            σ'[i.toNat + j]'(hσ' ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hi_σ) =
              (tupToCanon64s ts xs)[j]'(tupToCanon64s_length ts xs ▸ hj)) ∧
          (s'.dmem =⋆ array64 (s'.regs.get64 .rsp) σ' ⋆ G)) post := by
  intro ts
  induction ts with
  | nil =>
    intro k i venv st xs σ s bl0 _ hi_σ _ hmem
    cases xs
    dsimp only [bl0, bindEntryArgs0, emitFwd0, List.reverse_nil, toAmd64Program, List.flatMap_nil]
    refine Machine.FallsTo.nil ⟨σ, rfl, fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _),
      hmem⟩
  | cons t rest ih =>
    intro k i venv st xs σ s bl0 hi_cap hi_σ htup hmem
    change Val (ty0ToTy t) × Tup Val (ty0ListToTy rest) at xs
    rcases xs with ⟨x, restX⟩
    dsimp only [tupAbiHolds0] at htup
    have hi_cap1 : i.toNat + 1 + rest.length ≤ 6 := add_succ_comm9 i.toNat rest.length ▸ hi_cap
    have hi_σ1 : i.toNat + 1 + rest.length ≤ σ.length := add_succ_comm9 i.toNat rest.length ▸ hi_σ
    have hi_lt6 : i.toNat < 6 :=
      Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) hi_cap1)
    have hi_ltσ : i.toNat < σ.length :=
      Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) hi_σ1)
    have hi1 : (i + 1).toNat = i.toNat + 1 :=
      u32_add1_toNat7 (Nat.lt_trans (Nat.succ_lt_succ hi_lt6) (by decide))
    let st10 := bindOneEntryArg0 i t { st with revDirs := [] }
    have hacc := bindEntryArgs0_acc rest (i + 1) (st.nextVid :: venv) st10
    dsimp only at hacc
    have hst10_rev :
        st10.revDirs =
          emitSlotMem0 false (abiRegAt0 false i) i [] ++
            emitCanon0 (tyWidth0 t) (abiRegAt0 false i) [] :=
      (emitSlotMem0_acc false (abiRegAt0 false i) i _).1
    have hbl_eq :
        bl0.st.revDirs =
          (bindEntryArgs0 rest (i + 1) (st.nextVid :: venv)
            { st10 with revDirs := [] }).st.revDirs ++ st10.revDirs := by
      dsimp only [bl0, bindEntryArgs0]; rw [hacc.2.2.2.2.1]
    have hprog_eq :
        toAmd64Program symName (emitFwd0 bl0.st.revDirs) =
          (toAmd64Program symName (emitFwd0 (emitCanon0 (tyWidth0 t) (abiRegAt0 false i) [])) ++
            toAmd64Program symName (emitFwd0 (emitSlotMem0 false (abiRegAt0 false i) i []))) ++
          toAmd64Program symName (emitFwd0
            (bindEntryArgs0 rest (i + 1) (st.nextVid :: venv)
              { st10 with revDirs := [] }).st.revDirs) := by
      rw [hbl_eq, hst10_rev, emitFwd0_append, emitFwd0_append, toAmd64Program_append,
        toAmd64Program_append, List.append_assoc]
    have hreg0 : s.regs.get64 (abiRegAt0 false i) = toCanon64 t x := by
      simpa [UInt32.ofNat_toNat] using htup.1
    have hcan_spec :
        x64ScalarMach.FallsTo x64CondReads h k
          (toAmd64Program symName (emitFwd0 (emitCanon0 (tyWidth0 t) (abiRegAt0 false i) [])))
          [abiRegAt0 false i] [] maskNone s
          (fun s1 => s1.regs.get64 (abiRegAt0 false i) = toCanon64 t x ∧ s1.dmem = s.dmem) post :=
      emitCanon0_ty_spec (symName := symName) (h := h) (k := k) t (abiRegAt0 false i)
        (hreg0.symm ▸ toCanon64_toGprHolds t x)
    have hone :
        x64ScalarMach.FallsTo x64CondReads h k
          (toAmd64Program symName (emitFwd0 (emitCanon0 (tyWidth0 t) (abiRegAt0 false i) [])) ++
            toAmd64Program symName (emitFwd0 (emitSlotMem0 false (abiRegAt0 false i) i [])))
          [abiRegAt0 false i, .r10] [] maskNone s
          (fun s2 =>
            tupAbiHolds0 s2 false (i + 1).toNat rest restX ∧
            (s2.dmem =⋆ array64 (s2.regs.get64 .rsp) (σ.set i.toNat (toCanon64 t x)) ⋆ G))
          post := by
      have hc12 :
          x64ScalarMach.FallsTo x64CondReads h k
            (toAmd64Program symName (emitFwd0 (emitCanon0 (tyWidth0 t) (abiRegAt0 false i) [])) ++
              toAmd64Program symName (emitFwd0 (emitSlotMem0 false (abiRegAt0 false i) i [])))
            ([abiRegAt0 false i] ++ [.r10]) ([] ++ []) (maskNone ||| maskNone) s
            (fun s2 =>
              tupAbiHolds0 s2 false (i + 1).toNat rest restX ∧
              (s2.dmem =⋆ array64 (s2.regs.get64 .rsp) (σ.set i.toNat (toCanon64 t x)) ⋆ G))
            post :=
        Machine.FallsTo.comp hcan_spec fun s1 ⟨hr1, hm1⟩ hfr1 => by
          have hrsp1 : s1.regs.get64 .rsp = s.regs.get64 .rsp :=
            hfr1.1 .rsp fun hm => abiRegAt0_ne_rsp false i (List.mem_singleton.mp hm).symm
          have hmem1 : s1.dmem =⋆ array64 (s1.regs.get64 .rsp) σ ⋆ G := by
            rw [hm1, hrsp1]; exact hmem
          have htup1 : tupAbiHolds0 s1 false (i + 1).toNat rest restX := by
            rw [hi1]
            refine tupAbiHolds0_frame (fun r hr => hfr1.1 r hr) (fun j hj hm => ?_) htup.2
            have hj_eq := List.mem_singleton.mp hm
            have hj_lt : i.toNat + 1 + j < 6 :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hi_cap1
            have hne := abiRegAt0_inj_lt false hi_lt6 hj_lt
              (by simpa [UInt32.ofNat_toNat] using hj_eq.symm)
            exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)) hne
          have hst1 := emitSlotMem0_st_spec (symName := symName) (h := h)
            (k := k + (toAmd64Program symName (emitFwd0
              (emitCanon0 (tyWidth0 t) (abiRegAt0 false i) []))).length)
            (post := post) (abiRegAt0 false i) (abiRegAt0_ne_r10 false i) i hi_ltσ hmem1
          refine Machine.FallsTo.conseq hst1 fun s2 hm2 hfr2 => ?_
          have hrsp2 : s2.regs.get64 .rsp = s1.regs.get64 .rsp := hfr2.1 .rsp (by simp)
          refine ⟨tupAbiHolds0_frame (fun r hr => hfr2.1 r hr)
              (fun j _ hm => abiRegAt0_ne_r10 false _ (List.mem_singleton.mp hm)) htup1, ?_⟩
          rw [← hrsp2, hr1] at hm2; exact hm2
      exact Machine.FallsTo.weaken hc12
        (fun r hr => by simp at hr ⊢; exact hr) (fun _ hv => nomatch hv) (by decide)
    rw [hprog_eq]
    have hcomp := Machine.FallsTo.comp hone fun s2 ⟨htup2, hmem2⟩ _ =>
      ih (k + (toAmd64Program symName (emitFwd0 (emitCanon0 (tyWidth0 t) (abiRegAt0 false i) [])) ++
        toAmd64Program symName (emitFwd0 (emitSlotMem0 false (abiRegAt0 false i) i []))).length)
        (i + 1) (st.nextVid :: venv) st10 restX (σ.set i.toNat (toCanon64 t x)) s2
        (hi1.symm ▸ hi_cap1) (by rw [List.length_set, hi1]; exact hi_σ1) htup2 hmem2
    have hwk := Machine.FallsTo.weaken (g₂ := x64ScratchAndAbi) (v₂ := []) (f₂ := maskNone)
      hcomp (fun r hr => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with (rfl | rfl) | hr2
        · exact abiRegAt0_mem_scratchAndAbi false i
        · simp [x64ScratchAndAbi]
        · exact hr2) (fun _ hv => nomatch hv) (by decide)
    refine Machine.FallsTo.conseq hwk fun s' ⟨σ', hσ'_len, hq_lt, hj_rest, hmem'⟩ _ => ?_
    refine ⟨σ', hσ'_len.trans List.length_set, fun q hq => ?_, fun j hj => ?_, hmem'⟩
    · exact (hq_lt q (hi1.symm ▸ Nat.lt_succ_of_lt hq)).trans
        (List.getElem_set_ne (Nat.ne_of_gt hq) _)
    · cases j with
      | zero =>
        dsimp only [tupToCanon64s, List.getElem_cons_zero]
        simp only [Nat.add_zero]
        exact (hq_lt i.toNat (hi1.symm ▸ Nat.lt_succ_self _)).trans (List.getElem_set_self ..)
      | succ k' =>
        have h' := hj_rest k' (Nat.lt_of_succ_lt_succ hj)
        have h2 : k' < (tupToCanon64s rest restX).length :=
          tupToCanon64s_length rest restX ▸ Nat.lt_of_succ_lt_succ hj
        refine Eq.trans ?_ (tupToCanon64s_cons_getElem x restX k' _ h2).symm
        simpa only [hi1, Nat.add_assoc, Nat.add_comm 1 k'] using h'

theorem bindEntryArgs0_run_spec {symName : Sym0 → Sym} {h : Host} {G : Mem 64 → Prop}
    {post : MachineState → Prop} (ts : List Ty0) (k : Nat) (st : RegaSt0)
    (xs : Tup Val (ty0ListToTy ts)) (σ : List (BitVec 64)) (s : MachineData) (maxBd : Nat)
    (hcap : ts.length ≤ 6) (hvsz : st.vslot.size = st.nextVid.toNat) (hnv0 : st.nextVid = 0)
    (hmaxBd : ts.length ≤ maxBd) (hlt31 : maxBd < 2 ^ 31) (hms0 : st.maxSlots = 0)
    (hσ_len : ts.length ≤ σ.length)
    (hargs : x64ScalarTarget.ArgsIn xs s)
    (hmem : s.dmem =⋆ array64 (s.regs.get64 .rsp) σ ⋆ G) :
    let bl0 := bindEntryArgs0 ts 0 [] { st with revDirs := [] }
    x64ScalarMach.FallsTo x64CondReads h k
      (toAmd64Program symName (emitFwd0 bl0.st.revDirs)) x64ScratchAndAbi [] maskNone s
      (fun s' => ∃ (σ' : List (BitVec 64)) (hσ' : σ'.length = σ.length),
        (∀ (j : Nat) (hj : j < ts.length),
          σ'[(arrGetU0 bl0.st.vslot (UInt32.ofNat j)).toNat]'(hσ' ▸ by
            have hsp := bindEntryArgs0_spec ts 0 [] { st with revDirs := [] } maxBd
              hvsz hnv0 (by simpa using hmaxBd) hlt31 (by rw [hms0])
            have hj0 := hsp.2.2.2.2.2.2.2.2 j hj
            simp only [UInt32.toNat_zero, Nat.zero_add] at hj0
            rw [hj0, u32_toNat_ofNat7, Nat.mod_eq_of_lt (by omega)]
            omega) =
          (tupToCanon64s ts xs)[j]'(by rw [tupToCanon64s_length]; exact hj)) ∧
        (s'.dmem =⋆ array64 (s'.regs.get64 .rsp) σ' ⋆ G)) post := by
  have htup := (argsIn_ty0_iff hcap xs s).mp hargs
  have hrun := bindEntryArgs0_run_spec_aux (symName := symName) (h := h) (G := G) (post := post)
    ts k 0 [] st xs σ s (by simpa using hcap) (by simpa using hσ_len) htup hmem
  have hsp := bindEntryArgs0_spec ts 0 [] { st with revDirs := [] } maxBd
    hvsz hnv0 (by simpa using hmaxBd) hlt31 (by rw [hms0])
  refine Machine.FallsTo.conseq hrun fun s' ⟨σ', hσ'_len, _, hj_val, hmem'⟩ _ => ?_
  refine ⟨σ', hσ'_len, fun j hj => ?_, hmem'⟩
  have hslot_j := hsp.2.2.2.2.2.2.2.2 j hj
  simp only [UInt32.toNat_zero, Nat.zero_add] at hslot_j
  have heq_toNat : (arrGetU0 (bindEntryArgs0 ts 0 [] { st with revDirs := [] }).st.vslot
      (UInt32.ofNat j)).toNat = j := by
    rw [hslot_j, u32_toNat_ofNat7,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_lt_of_le hj hcap) (by decide))]
  have hj' := hj_val j hj
  simp only [UInt32.toNat_zero, Nat.zero_add] at hj'
  simpa only [heq_toNat] using hj'

end LeanQbe.T.Bootstrap0
