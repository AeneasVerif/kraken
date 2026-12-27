/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StaticKahnInst

/-!
# 3-Core Prefix Determinism & 255-Round Ladder Execution (`X25519_3Bio.KahnExecLadder`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Crypto.X25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## 1. `CoreExec` Prefix-Determinism (Breaking `cbW` and `zInv` Dependencies) -/

/-- Two `CommEvent`s agree on all core-incoming observations (excluding `.waitEv`, never used
by Core 2) and on event kind so `.push` payloads are uniquely determined. -/
private def SameIncoming : CommEvent → CommEvent → Prop
  | .local, .local => True
  | .push f1 _, .push f2 _ => f1 = f2
  | .pop f1 v1, .pop f2 v2 => f1 = f2 ∧ v1 = v2
  | .setEv m1, .setEv m2 => m1 = m2
  | .clrEv m1, .clrEv m2 => m1 = m2
  | .readClk c1, .readClk c2 => c1 = c2
  | .halt, .halt => True
  | _, _ => False

private theorem stepMatchesComm_det {ci : CoreImg} {cid : CoreId}
    {c c1 c2 : BioCoreState} {im im1 im2 : Imem} {e1 e2 : CommEvent}
    (h1 : StepMatchesComm ci cid c im c1 im1 e1)
    (h2 : StepMatchesComm ci cid c im c2 im2 e2)
    (hin : SameIncoming e1 e2) :
    c1 = c2 ∧ im1 = im2 ∧ e1 = e2 := by
  let shBase : BioSharedState :=
    { BioSystem.init.shared with imems := BioSystem.init.shared.imems.set cid im }
  have himBase : shBase.imems.get cid = im := Vec4.get_set_same ..
  cases e1 <;> cases e2
  all_goals try exact False.elim hin
  · have ha := h1.2.2.2.2.2.2.2 shBase 0#30 himBase
    have hb := h2.2.2.2.2.2.2.2 shBase 0#30 himBase
    rw [ha] at hb
    have hc : c1 = c2 := congrArg Prod.fst hb
    have hsh := congrArg (fun p => p.2.1) hb
    have himEq : im1 = im2 := by
      have := congrArg (fun s : BioSharedState => s.imems.get cid) hsh
      simpa only [Vec4.get_set_same] using this
    exact ⟨hc, himEq, rfl⟩
  · subst hin
    rename_i f v1 v2
    have hwr : (shBase.fifos.get f).writable = true := by
      rcases f with ⟨_ | _ | _ | _ | _, hf⟩ <;> try omega
      all_goals rfl
    have ha := (h1.2.2.2.2.2.2.2.2 shBase 0#30 himBase).2 hwr
    have hb := (h2.2.2.2.2.2.2.2.2 shBase 0#30 himBase).2 hwr
    rw [ha] at hb
    have hc : c1 = c2 := congrArg Prod.fst hb
    have hsh := congrArg (fun p => p.2.1) hb
    have hvEq : v1 = v2 := by
      have hfe := congrArg (fun s : BioSharedState => (s.fifos.get f).entries) hsh
      have hnil : (shBase.fifos.get f).entries = [] := by
        rcases f with ⟨_ | _ | _ | _ | _, hf⟩ <;> try omega
        all_goals rfl
      simp only [Vec4.get_set_same, BioFifo.push, hwr, ↓reduceIte, hnil, List.nil_append] at hfe
      exact (List.cons.inj hfe).1
    exact ⟨hc, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1.symm, congrArg (CommEvent.push f) hvEq⟩
  · rcases hin with ⟨rfl, rfl⟩
    rename_i f v
    let shPop : BioSharedState := { shBase with fifos := shBase.fifos.set f ⟨[v], 0#32⟩ }
    have hPopEnt : (shPop.fifos.get f).entries = [v] :=
      congrArg BioFifo.entries (Vec4.get_set_same ..)
    have ha := (h1.2.2.2.2.2.2.2.2 shPop 0#30 himBase).2 [] hPopEnt
    have hb := (h2.2.2.2.2.2.2.2.2 shPop 0#30 himBase).2 [] hPopEnt
    rw [ha] at hb
    exact ⟨congrArg Prod.fst hb, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1.symm, rfl⟩
  · subst hin
    have ha := h1.2.2.2.2.2.2.2.2 shBase 0#30 himBase
    have hb := h2.2.2.2.2.2.2.2.2 shBase 0#30 himBase
    rw [ha] at hb
    exact ⟨congrArg Prod.fst hb, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1.symm, rfl⟩
  · subst hin
    have ha := h1.2.2.2.2.2.2.2.2 shBase 0#30 himBase
    have hb := h2.2.2.2.2.2.2.2.2 shBase 0#30 himBase
    rw [ha] at hb
    exact ⟨congrArg Prod.fst hb, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1.symm, rfl⟩
  · subst hin
    have ha := h1.2.2.2.2.2.2.2.2 shBase himBase
    have hb := h2.2.2.2.2.2.2.2.2 shBase himBase
    rw [ha] at hb
    exact ⟨congrArg Prod.fst hb, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1.symm, rfl⟩
  · have ha := h1.2.2.2.2.2.2.2 shBase 0#30 himBase
    have hb := h2.2.2.2.2.2.2.2 shBase 0#30 himBase
    rw [ha] at hb
    exact ⟨congrArg Prod.fst hb, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1.symm, rfl⟩

private theorem sameIncoming_refl_noWait {e : CommEvent} (h : ∀ m o, e ≠ .waitEv m o) :
    SameIncoming e e := by
  cases e with
  | waitEv m o => exact absurd rfl (h m o)
  | «local» | push _ _ | pop _ _ | setEv _ | clrEv _ | readClk _ | halt =>
    simp [SameIncoming]

private inductive SameInList :
    List (BitVec 32 × CommEvent) → List (BitVec 32 × CommEvent) → Prop where
  | nil : SameInList [] []
  | cons {a b : BitVec 32 × CommEvent} {as bs : List (BitVec 32 × CommEvent)}
      (h : SameIncoming a.2 b.2) (hr : SameInList as bs) :
      SameInList (a :: as) (b :: bs)

private theorem coreExec_prefix_det {ci : CoreImg} {cid : CoreId}
    {p1 p2 q1 q2 : List (BitVec 32 × CommEvent)} {c c1 c2 : BioCoreState} {im im1 im2 : Imem}
    (h1 : CoreExec ci cid (p1 ++ q1) c im c1 im1)
    (h2 : CoreExec ci cid (p2 ++ q2) c im c2 im2)
    (hin : SameInList p1 p2) :
    p1 = p2 := by
  induction hin generalizing c im with
  | nil => rfl
  | cons hHd _ ih =>
    simp only [List.cons_append] at h1 h2
    cases h1 with
    | cons hs1 hr1 =>
      cases h2 with
      | cons hs2 hr2 =>
        rcases stepMatchesComm_det hs1 hs2 hHd with ⟨rfl, rfl, heq⟩
        rw [heq, ih hr1 hr2]

private theorem sameInList_refl_of_noWait {l : List (BitVec 32 × CommEvent)}
    (h : ∀ e ∈ l, ∀ m o, e.2 ≠ .waitEv m o) :
    SameInList l l := by
  induction l with
  | nil => exact .nil
  | cons hd tl ih =>
    exact .cons (sameIncoming_refl_noWait (h hd (List.mem_cons_self ..)))
      (ih fun e he => h e (List.mem_cons_of_mem _ he))

private theorem sameInList_append {a1 a2 b1 b2 : List (BitVec 32 × CommEvent)}
    (h1 : SameInList a1 a2) (h2 : SameInList b1 b2) :
    SameInList (a1 ++ b1) (a2 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr ih

private theorem c2_pushCb_sameIn (a b : List (BitVec 32)) :
    SameInList (c2PushCbEvs a) (c2PushCbEvs b) := by
  unfold c2PushCbEvs
  repeat first | exact .nil | (apply SameInList.cons; · simp [SameIncoming])

private theorem list_len8_exists {α : Type} {l : List α} (h : l.length = 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7, l = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩ | (simp at h)

private theorem c2_pushCb_inj {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8)
    (heq : c2PushCbEvs a = c2PushCbEvs b) : a = b := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := list_len8_exists ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := list_len8_exists hb
  simp only [c2PushCbEvs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD, List.cons.injEq, Prod.mk.injEq, CommEvent.push.injEq, true_and, and_true] at heq
  rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

private theorem c2_pushX16_sameIn {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    SameInList (c2PushX16Evs a) (c2PushX16Evs b) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := list_len8_exists ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := list_len8_exists hb
  unfold c2PushX16Evs c2PushX16LoopEvs
  repeat first | exact .nil | (apply SameInList.cons; · simp [SameIncoming])

private theorem c2_pushX16_inj {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8)
    (heq : c2PushX16Evs a = c2PushX16Evs b) : a = b := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := list_len8_exists ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := list_len8_exists hb
  simp only [c2PushX16Evs, c2PushX16LoopEvs, List.cons_append, List.nil_append, List.cons.injEq,
    Prod.mk.injEq, CommEvent.push.injEq, true_and, and_true] at heq
  rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

private theorem allLocal_noWait {l : List (BitVec 32 × CommEvent)} (h : AllLocalEvs l) :
    ∀ e ∈ l, ∀ m o, e.2 ≠ .waitEv m o := fun e he m o hEq => by
  rw [h e he] at hEq
  cases hEq

private theorem noWait_append {a b : List (BitVec 32 × CommEvent)}
    (ha : ∀ e ∈ a, ∀ m o, e.2 ≠ .waitEv m o) (hb : ∀ e ∈ b, ∀ m o, e.2 ≠ .waitEv m o) :
    ∀ e ∈ a ++ b, ∀ m o, e.2 ≠ .waitEv m o := fun e he => by
  rcases List.mem_append.mp he with h | h
  · exact ha e h
  · exact hb e h

private theorem allLocal_c2Loc (pcs : List Nat) : AllLocalEvs (c2LocEvs pcs) :=
  allLocalEvs_map_local pcs _

private theorem allLocal_p1Loop (pc : Nat) : AllLocalEvs (p1LoopEvs pc) := by
  have hS : ∀ p, AllLocalEvs (p1StepEvs p) := fun p =>
    allLocalEvs_append (allLocalEvs_map_local _ _) (allLocalEvs_map_local _ _)
  have hQ : ∀ p, AllLocalEvs (p1QuadEvs p) := fun p =>
    allLocalEvs_append (allLocalEvs_append (allLocalEvs_append
      (allLocalEvs_append (hS _) (hS _)) (hS _)) (hS _))
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> rfl)
  exact allLocalEvs_append (hQ pc) (hQ pc)

private theorem allLocal_p2LoopEpi (pc : Nat) : AllLocalEvs (p2LoopEpiEvs pc) := by
  have hS : ∀ p, AllLocalEvs (p2StepEvs p) := fun p =>
    allLocalEvs_append (allLocalEvs_map_local _ _) (allLocalEvs_map_local _ _)
  have hQ : ∀ p, AllLocalEvs (p2QuadEvs p) := fun p =>
    allLocalEvs_append (allLocalEvs_append (allLocalEvs_append
      (allLocalEvs_append (hS _) (hS _)) (hS _)) (hS _))
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> rfl)
  exact allLocalEvs_append (allLocalEvs_append (hQ pc) (hQ pc)) (allLocalEvs_map_local _ _)

private theorem c2_ladder_cbW_eq {im : Imem} {c c1 c2 : BioCoreState} {im1 im2 : Imem}
    {mask evBit : BitVec 32} {z3 x3New z2 bW cb1 cb2 da1 da2 : List (BitVec 32)}
    (h1 : CoreExec c2Img 2 (c2LadderRoundEvs mask evBit z3 x3New z2 bW cb1 da1) c im c1 im1)
    (h2 : CoreExec c2Img 2 (c2LadderRoundEvs mask evBit z3 x3New z2 bW cb2 da2) c im c2 im2)
    (hl1 : cb1.length = 8) (hl2 : cb2.length = 8) :
    cb1 = cb2 := by
  let pre :=
    [(0x0a90#32, CommEvent.pop 2 mask)] ++ c2PushZ3Evs z3 ++ c2PopX3Evs x3New ++
    [(0x0ad8#32, .local), (0x0ada#32, .pop 2 (z2.getD 7 0#32))] ++
    c2LocEvs [0x0adc, 0x0ae0, 0x0ae2, 0x0ae4, 0x0ae6, 0x0ae8, 0x0aec, 0x0af0, 0x0af4, 0x0af6,
      0x0af8, 0x0afc, 0x0b00] ++
    c2CLimbEvs 0x0b04 (z2.getD 0 0#32) ++ c2CLimbEvs 0x0b24 (z2.getD 1 0#32) ++
    c2CLimbEvs 0x0b44 (z2.getD 2 0#32) ++ c2CLimbEvs 0x0b64 (z2.getD 3 0#32) ++
    c2CLimbEvs 0x0b84 (z2.getD 4 0#32) ++ c2CLimbEvs 0x0ba4 (z2.getD 5 0#32) ++
    c2CLimbEvs 0x0bc4 (z2.getD 6 0#32) ++
    c2LocEvs [0x0be4, 0x0be6, 0x0be8, 0x0bea, 0x0bec] ++
    c2FeMulEvs (bW.getD 0 0#32) (bW.getD 1 0#32) (bW.getD 2 0#32) (bW.getD 3 0#32)
      (bW.getD 4 0#32) (bW.getD 5 0#32) (bW.getD 6 0#32) (bW.getD 7 0#32)
  have hSplit : ∀ cb da, ∃ suf, c2LadderRoundEvs mask evBit z3 x3New z2 bW cb da =
      (pre ++ c2PushCbEvs cb) ++ suf := fun cb da => by
    refine ⟨[(0x0c10#32, .local), (0x0c12#32, .setEv (evBit.extractLsb' 0 24)), (0x0c14#32, .local),
        (0x0c18#32, .local), (0x0c1a#32, .local), (0x0c1c#32, .pop 2 (da.getD 7 0#32))] ++
      c2LocEvs [0x0c1e, 0x0c20, 0x0c24, 0x0c26, 0x0c28, 0x0c2c, 0x0c30, 0x0c34, 0x0c38, 0x0c3c] ++
      c2DaCbLimbEvs 0x0c40 (da.getD 0 0#32) ++ c2DaCbLimbEvs 0x0c58 (da.getD 1 0#32) ++
      c2DaCbLimbEvs 0x0c70 (da.getD 2 0#32) ++ c2DaCbLimbEvs 0x0c88 (da.getD 3 0#32) ++
      c2DaCbLimbEvs 0x0ca0 (da.getD 4 0#32) ++ c2DaCbLimbEvs 0x0cb8 (da.getD 5 0#32) ++
      c2DaCbLimbEvs 0x0cd0 (da.getD 6 0#32) ++
      c2LocEvs [0x0ce8, 0x0cec, 0x0cf0] ++ feSqrRegEvs 0x04c0 0x03bc ++
      c2LocEvs [0x0cf4, 0x0cf6, 0x0cf8, 0x0cfc] ++ c2FeMulMemEvs ++
      c2LocEvs [0x0d00, 0x0d02, 0x0d06, 0x0d08], ?_⟩
    unfold c2LadderRoundEvs
    simp only [pre, List.append_assoc]
  obtain ⟨suf1, hs1⟩ := hSplit cb1 da1
  obtain ⟨suf2, hs2⟩ := hSplit cb2 da2
  rw [hs1] at h1
  rw [hs2] at h2
  have hPreNoW : ∀ e ∈ pre, ∀ m o, e.2 ≠ .waitEv m o := by
    have hC : ∀ pc v, ∀ e ∈ c2CLimbEvs pc v, ∀ m o, e.2 ≠ .waitEv m o := fun pc v =>
      noWait_append (by
        intro e he m o
        simp at he
        rcases he with rfl | rfl <;> intro h <;> cases h)
        (allLocal_noWait (allLocal_c2Loc _))
    have hFm : ∀ a0 a1 a2 a3 a4 a5 a6 a7,
        ∀ e ∈ c2FeMulEvs a0 a1 a2 a3 a4 a5 a6 a7, ∀ m o, e.2 ≠ .waitEv m o := by
      intro a0 a1 a2 a3 a4 a5 a6 a7
      unfold c2FeMulEvs
      refine noWait_append (noWait_append (noWait_append (noWait_append ?_
        (allLocal_noWait (allLocal_p1Loop _))) ?_)
        (allLocal_noWait (allLocal_p2LoopEpi _)))
        (allLocal_noWait (allLocalEvs_map_local _ _))
      · intro e he m o
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;> intro hc <;> cases hc
      · intro e he m o
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro hc <;> cases hc
    dsimp only [pre]
    refine noWait_append (noWait_append (noWait_append (noWait_append (noWait_append (noWait_append
      (noWait_append (noWait_append (noWait_append (noWait_append (noWait_append (noWait_append
      (noWait_append ?_ ?_) ?_) ?_) (allLocal_noWait (allLocal_c2Loc _)))
      (hC _ _)) (hC _ _)) (hC _ _)) (hC _ _)) (hC _ _)) (hC _ _)) (hC _ _))
      (allLocal_noWait (allLocal_c2Loc _))) (hFm _ _ _ _ _ _ _ _)
    · intro e he m o; simp at he; subst he; intro hc; cases hc
    · intro e he m o
      unfold c2PushZ3Evs at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> intro hc <;> cases hc
    · intro e he m o
      unfold c2PopX3Evs at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro hc <;> cases hc
    · intro e he m o; simp at he; rcases he with rfl | rfl <;> intro hc <;> cases hc
  have hPreEq := coreExec_prefix_det h1 h2
    (sameInList_append (sameInList_refl_of_noWait hPreNoW) (c2_pushCb_sameIn cb1 cb2))
  exact c2_pushCb_inj hl1 hl2 (List.append_cancel_left hPreEq)

public theorem c2_finish_zInv_eq {im : Imem} {c c1 c2 : BioCoreState} {im1 im2 : Imem}
    {fSign : BitVec 32} {z1 z2 o1 o2 oc1 oc2 : List (BitVec 32)}
    (h1 : CoreExec c2Img 2 (c2FinishOutEvs fSign z1 o1 oc1) c im c1 im1)
    (h2 : CoreExec c2Img 2 (c2FinishOutEvs fSign z2 o2 oc2) c im c2 im2)
    (hl1 : z1.length = 8) (hl2 : z2.length = 8) :
    z1 = z2 := by
  let pre :=
    c2LocEvs [0x0dd4, 0x0dd6] ++ c2FeFreezeEvs ++
    [(0x0dd8#32, CommEvent.pop 2 fSign)] ++ c2LocEvs [0x0dda, 0x0ddc, 0x0dde, 0x0de0] ++
    (List.replicate 8 (c2LocEvs [0x0de2, 0x0de4, 0x0de8, 0x0dec, 0x0df0, 0x0df2, 0x0df4,
      0x0df6, 0x0df8, 0x0dfa, 0x0dfc, 0x0dfe])).flatten ++
    c2LocEvs [0x0e02, 0x0e04, 0x0e06, 0x0e08]
  have hSplit : ∀ z o oc, ∃ suf, c2FinishOutEvs fSign z o oc = (pre ++ c2PushX16Evs z) ++ suf :=
    fun z o oc => by
      refine ⟨[(0x0e0a#32, .local)] ++ c2PopX18Evs o ++
        c2LocEvs [0x0e0c, 0x0e0e] ++ c2FeFreezeEvs ++
        c2LocEvs [0x0e10, 0x0e12] ++ c2OutPushLoopEvs oc ++ [(0x0e22#32, .push 0 0#32)], ?_⟩
      unfold c2FinishOutEvs
      simp only [pre, List.append_assoc]
  obtain ⟨suf1, hs1⟩ := hSplit z1 o1 oc1
  obtain ⟨suf2, hs2⟩ := hSplit z2 o2 oc2
  rw [hs1] at h1
  rw [hs2] at h2
  have hPreNoW : ∀ e ∈ pre, ∀ m o, e.2 ≠ .waitEv m o := by
    dsimp only [pre]
    refine noWait_append (noWait_append (noWait_append (noWait_append (noWait_append
      (allLocal_noWait (allLocal_c2Loc _)) (allLocal_noWait allLocal_c2FeFreezeEvs)) ?_)
      (allLocal_noWait (allLocal_c2Loc _)))
      (allLocal_noWait (allLocalEvs_flatten_replicate 8 (allLocal_c2Loc _))))
      (allLocal_noWait (allLocal_c2Loc _))
    intro e he m o; simp at he; subst he; intro hc; cases hc
  have hPreEq := coreExec_prefix_det h1 h2
    (sameInList_append (sameInList_refl_of_noWait hPreNoW) (c2_pushX16_sameIn hl1 hl2))
  exact c2_pushX16_inj hl1 hl2 (List.append_cancel_left hPreEq)

/-! ## 2. 255-Round 3-Core Montgomery Ladder Composition -/

@[expose] public section

/-- All FIFO communication payloads produced/consumed during one Montgomery ladder round `r`. -/
structure LadderRoundData where
  mask : BitVec 32
  x2W : List (BitVec 32)
  x3W : List (BitVec 32)
  z2W : List (BitVec 32)
  z3W : List (BitVec 32)
  x3New : List (BitVec 32)
  z2New : List (BitVec 32)
  aW : List (BitVec 32)
  bW : List (BitVec 32)
  eW : List (BitVec 32)
  t2W : List (BitVec 32)
  daW : List (BitVec 32)
  cbW : List (BitVec 32)

end

@[expose] public def ladderPrefix (k x1 : Nat) : Nat → LadderState → LadderState
  | 0, st => st
  | r + 1, st => ladderBitStep x1 ((k / 2 ^ (254 - r)) % 2) (ladderPrefix k x1 r st)

private theorem ladderPrefix_eq_ladderLoop_aux (k x1 : Nat) :
    ∀ n (r : Nat) (st : LadderState), n + r = 255 →
      ladderLoop k x1 n (ladderPrefix k x1 r st) = ladderPrefix k x1 255 st
  | 0, r, st, h => by
    have : r = 255 := by omega
    subst this; rfl
  | n + 1, r, st, h => by
    dsimp only [ladderLoop]
    have hSub : n = 254 - r := by omega
    have hBit : (k / 2 ^ n) % 2 = (k / 2 ^ (254 - r)) % 2 := by rw [hSub]
    rw [hBit]
    exact ladderPrefix_eq_ladderLoop_aux k x1 n (r + 1) st (by omega)

private theorem ladderPrefix_lt_p25519 (k x1 : Nat) (hx1 : x1 < p25519) :
    ∀ r, let st := ladderPrefix k x1 r ⟨1, 0, x1, 1, 0⟩
      st.x2 < p25519 ∧ st.z2 < p25519 ∧ st.x3 < p25519 ∧ st.z3 < p25519
  | 0 => by
    dsimp only [ladderPrefix]
    exact ⟨by decide, by decide, hx1, by decide⟩
  | r + 1 => by
    dsimp only [ladderPrefix, ladderBitStep, ladderArith, feMul, feSqr]
    exact ⟨Nat.mod_lt _ p25519_pos3, Nat.mod_lt _ p25519_pos3,
      Nat.mod_lt _ p25519_pos3, Nat.mod_lt _ p25519_pos3⟩

public theorem ladderPrefix_255_eq (k x1 : Nat) (st : LadderState) :
    ladderPrefix k x1 255 st = ladderLoop k x1 255 st :=
  (ladderPrefix_eq_ladderLoop_aux k x1 255 0 st rfl).symm

private theorem list_ofFn8_getD_eq {ws : List (BitVec 32)} (h : ws.length = 8) :
    (List.ofFn fun i : Fin 8 => ws.getD i.1 0#32) = ws := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
      Option.getD_some]

private theorem limbs32Val_of_cswap {a b : List (BitVec 32)} {sw : Nat}
    (ha : a.length = 8) (hb : b.length = 8) (hsw : sw < 2) :
    let mask := 0#32 - BitVec.ofNat 32 sw
    (List.ofFn fun i : Fin 8 =>
      a.getD i.1 0#32 ^^^ ((b.getD i.1 0#32 ^^^ a.getD i.1 0#32) &&& mask)) =
      (if sw = 0 then a else b) := by
  have hm : (0#32 - BitVec.ofNat 32 sw) = (if sw = 0 then 0#32 else 0xffffffff#32) := by
    have : sw = 0 ∨ sw = 1 := by omega
    rcases this with rfl | rfl <;> decide
  dsimp only
  rw [hm]
  split
  · apply List.ext_getElem (by simp [ha])
    intro i _ hi2
    simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
      Option.getD_some]
    exact cswap_word_left _ _ 0#32 (Or.inl rfl)
  · apply List.ext_getElem (by simp [hb])
    intro i _ hi2
    simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < a.length),
      List.getElem?_eq_getElem hi2, Option.getD_some]
    exact cswap_word_left _ _ 0xffffffff#32 (Or.inr rfl)

public theorem zipWith_cswap_eq {a b : List (BitVec 32)} {sw : Nat}
    (ha : a.length = 8) (hb : b.length = 8) (hsw : sw < 2) :
    let mask := 0#32 - BitVec.ofNat 32 sw
    List.zipWith (fun x y => x ^^^ ((y ^^^ x) &&& mask)) a b =
      (if sw = 0 then a else b) := by
  have hm : (0#32 - BitVec.ofNat 32 sw) = (if sw = 0 then 0#32 else 0xffffffff#32) := by
    have : sw = 0 ∨ sw = 1 := by omega
    rcases this with rfl | rfl <;> decide
  dsimp only
  rw [hm]
  split
  · apply List.ext_getElem (by simp [ha, hb])
    intro i hi1 hi2
    rw [List.getElem_zipWith]
    exact cswap_word_left _ _ 0#32 (Or.inl rfl)
  · apply List.ext_getElem (by simp [ha, hb])
    intro i hi1 hi2
    rw [List.getElem_zipWith]
    exact cswap_word_left _ _ 0xffffffff#32 (Or.inr rfl)

private theorem scalar_bit_from_kWord (kC : List (BitVec 32)) (hkLen : kC.length = 8)
    (t : Nat) (ht : t < 255) :
    ((kC.getD (t / 32) 0#32 <<< (31 - t % 32)).ushiftRight 31).toNat =
      (limbs32Val kC / 2 ^ t) % 2 := by
  have hLimb : ∀ (ws : List (BitVec 32)) (j : Nat) (hj : j < ws.length),
      (limbs32Val ws / 2 ^ (32 * j)) % 2 ^ 32 = (ws[j]'hj).toNat := by
    intro ws
    induction ws with
    | nil => intro j hj; simp at hj
    | cons w rest ih =>
      intro j hj
      cases j with
      | zero =>
        simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, limbs32Val, List.getElem_cons_zero]
        have hw := w.isLt
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw]
      | succ j' =>
        simp only [limbs32Val, List.getElem_cons_succ]
        have hPow : 2 ^ (32 * (j' + 1)) = 2 ^ 32 * 2 ^ (32 * j') := by
          rw [show 32 * (j' + 1) = 32 + 32 * j' by omega, Nat.pow_add]
        rw [hPow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 32),
          Nat.div_eq_of_lt w.isLt, Nat.zero_add]
        exact ih j' (by simp at hj; omega)
  have hjLt : t / 32 < kC.length := by omega
  have hwEq : kC.getD (t / 32) 0#32 = kC[t / 32]'hjLt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
  rw [hwEq]
  let w := kC[t / 32]'hjLt
  have h1 : (limbs32Val kC / 2 ^ t) % 2 = (w.toNat / 2 ^ (t % 32)) % 2 := by
    have hSplit : 2 ^ t = 2 ^ (32 * (t / 32)) * 2 ^ (t % 32) := by
      rw [← Nat.pow_add, show 32 * (t / 32) + t % 32 = t by omega]
    rw [hSplit, ← Nat.div_div_eq_div_mul]
    have hMod := hLimb kC (t / 32) hjLt
    have hDivMod : (limbs32Val kC / 2 ^ (32 * (t / 32))) =
        (limbs32Val kC / 2 ^ (32 * (t / 32))) % 2 ^ 32 +
        2 ^ 32 * ((limbs32Val kC / 2 ^ (32 * (t / 32))) / 2 ^ 32) := by omega
    have hPow32 : 2 ^ 32 = 2 ^ (t % 32) * (2 * 2 ^ (31 - t % 32)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]
      congr 1; omega
    conv => lhs; rw [hDivMod, hMod, hPow32, Nat.mul_assoc]
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.mul_assoc,
      Nat.add_mul_mod_self_left]
  rw [h1]
  have hw := w.isLt
  have hShift : ((w <<< (31 - t % 32)).ushiftRight 31).toNat = (w.toNat / 2 ^ (t % 32)) % 2 := by
    have hUsh : ((w <<< (31 - t % 32)).ushiftRight 31).toNat =
        (w.toNat * 2 ^ (31 - t % 32)) % 2 ^ 32 / 2 ^ 31 := by
      simp only [BitVec.ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
        Nat.shiftLeft_eq]
      rfl
    rw [hUsh]
    have hL : t % 32 < 32 := Nat.mod_lt t (by decide)
    have hPow31 : 2 ^ 31 = 2 ^ (t % 32) * 2 ^ (31 - t % 32) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hPow32 : 2 ^ 32 = 2 * 2 ^ 31 := by decide
    have hDecomp : w.toNat = w.toNat % 2 ^ (t % 32) +
        2 ^ (t % 32) * ((w.toNat / 2 ^ (t % 32)) % 2) +
        2 ^ (t % 32 + 1) * (w.toNat / 2 ^ (t % 32 + 1)) := by
      have hA : w.toNat = w.toNat % 2 ^ (t % 32) + 2 ^ (t % 32) * (w.toNat / 2 ^ (t % 32)) :=
        (Nat.mod_add_div w.toNat (2 ^ (t % 32))).symm
      have hB : w.toNat / 2 ^ (t % 32) =
          (w.toNat / 2 ^ (t % 32)) % 2 + 2 * ((w.toNat / 2 ^ (t % 32)) / 2) := by omega
      have hC : (w.toNat / 2 ^ (t % 32)) / 2 = w.toNat / 2 ^ (t % 32 + 1) := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      rw [hC] at hB
      conv => lhs; rw [hA, hB, Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.pow_succ]
    have hLoLt : w.toNat % 2 ^ (t % 32) * 2 ^ (31 - t % 32) < 2 ^ 31 := by
      have hM : w.toNat % 2 ^ (t % 32) < 2 ^ (t % 32) := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hMul := Nat.mul_lt_mul_of_pos_right hM (Nat.pow_pos (a := 2) (by decide) (n :=
        31 - t % 32))
      rwa [← hPow31] at hMul
    have hHiMul : 2 ^ (t % 32 + 1) * (w.toNat / 2 ^ (t % 32 + 1)) * 2 ^ (31 - t % 32) =
        2 ^ 32 * (w.toNat / 2 ^ (t % 32 + 1)) := by
      rw [Nat.mul_right_comm, ← Nat.pow_add, show t % 32 + 1 + (31 - t % 32) = 32 by omega]
    have hMidMul : 2 ^ (t % 32) * ((w.toNat / 2 ^ (t % 32)) % 2) * 2 ^ (31 - t % 32) =
        2 ^ 31 * ((w.toNat / 2 ^ (t % 32)) % 2) := by
      rw [Nat.mul_right_comm, ← hPow31]
    have hBitLt : (w.toNat / 2 ^ (t % 32)) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hSum : w.toNat * 2 ^ (31 - t % 32) =
        (w.toNat % 2 ^ (t % 32) * 2 ^ (31 - t % 32) + 2 ^ 31 * ((w.toNat / 2 ^ (t % 32)) % 2)) +
        2 ^ 32 * (w.toNat / 2 ^ (t % 32 + 1)) := by
      conv => lhs; rw [hDecomp]
      rw [Nat.add_mul, Nat.add_mul, hHiMul, hMidMul]
    rw [hSum, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : w.toNat % 2 ^ (t % 32) * 2 ^ (31 - t % 32) +
        2 ^ 31 * ((w.toNat / 2 ^ (t % 32)) % 2) < 2 ^ 32),
      Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 31), Nat.div_eq_of_lt hLoLt, Nat.zero_add]
  exact hShift

private theorem ladderEvBit_toggle (r : Nat) : ladderEvBit r ^^^ 6#32 = ladderEvBit (r + 1) := by
  unfold ladderEvBit
  by_cases h : r % 2 = 0
  · have h1 : (r + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (r + 1) % 2 = 0 := by omega
    simp [h, h1]

private theorem ladderEvBit_ne_zero (r : Nat) : ladderEvBit r ≠ 0#32 := by
  unfold ladderEvBit
  split <;> decide

private theorem c0_kp_sub4 (w : Nat) (hw : 0 < w) (hw8 : w < 8) :
    0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * w) + 0xfffffffc#32 =
      0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * (w - 1)) := by
  rcases w with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | decide

private theorem and_0x7fffffff_eq (w : BitVec 32) :
    w &&& 0x7fffffff#32 = (w <<< 1).ushiftRight 1 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (w &&& 0x7fffffff#32).toNat = w.toNat % 2 ^ 31 := by
    rw [BitVec.toNat_and, show (0x7fffffff#32 : BitVec 32).toNat = 2 ^ 31 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  have h2 : ((w <<< 1).ushiftRight 1).toNat = w.toNat % 2 ^ 31 := by
    change ((w.toNat <<< 1) % 2 ^ 32) >>> 1 = w.toNat % 2 ^ 31
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have := w.isLt
    omega
  exact h1.trans h2.symm

private theorem clampScalarWords_length {kW : List (BitVec 32)} (h : kW.length = 8) :
    (clampScalarWords kW).length = 8 := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := list_len8_exists h; rfl

private theorem limbs32Val_clampScalarWords {kW : List (BitVec 32)} (h : kW.length = 8) :
    limbs32Val (clampScalarWords kW) = clampScalarNat (limbs32Val kW) := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := list_len8_exists h
  dsimp only [clampScalarWords]
  rw [and_0x7fffffff_eq w7]
  exact clampScalarWords_eq w0 w1 w2 w3 w4 w5 w6 w7

public theorem clearTopBitWords_length {uW : List (BitVec 32)} (h : uW.length = 8) :
    (clearTopBitWords uW).length = 8 := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := list_len8_exists h; rfl

private theorem limbs32Val_clearTopBitWords_mod {uW : List (BitVec 32)} (h : uW.length = 8) :
    limbs32Val (clearTopBitWords uW) % p25519 = decodeUNat (limbs32Val uW) % p25519 := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := list_len8_exists h
  dsimp only [clearTopBitWords, decodeUNat]
  rw [and_0x7fffffff_eq w7, clearTopBitWords_eq w0 w1 w2 w3 w4 w5 w6 w7, Nat.mod_mod]

private theorem bitvec_shl_shl1 (w : BitVec 32) (n : Nat) :
    (w <<< n) <<< 1 = w <<< (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.pow_one, Nat.pow_succ 2 n, ← Nat.mul_assoc]
  exact Nat.mod_mul_mod ..

private theorem ladder_round_3core
    {kW uW : List (BitVec 32)} {clk0 : BitVec 30} {r : Nat} (hr : r < 255)
    {c0 c1 c2 : BioCoreState} {im0 im1 im2 : Imem}
    (hkLen : kW.length = 8) (huLen : uW.length = 8)
    (hld0 : c0Img.Loaded im0) (hld1 : c1Img.Loaded im1) (hld2 : c2Img.Loaded im2)
    (ht0 : c0.trapped = false) (hp0 : c0.pendingWb = none)
    (hpc0 : c0.pc = 0x0bc8#32) (hsp0 : c0.regs.X2 = 0x0f6c#32)
    (ht1 : c1.trapped = false) (hp1 : c1.pendingWb = none)
    (hpc1 : c1.pc = 0x0c28#32) (hsp1 : c1.regs.X2 = 0x0f9c#32)
    (ht2 : c2.trapped = false) (hp2 : c2.pendingWb = none)
    (hpc2 : c2.pc = 0x0a90#32) (hsp2 : c2.regs.X2 = 0x0f78#32)
    (hKMem : ∀ i : Fin 7, im0.readWord ((0x0f6c#32 + BitVec.ofNat 32 (96 + 4 *
      i.1)).extractLsb' 2 10) =
      (clampScalarWords kW).getD i.1 0#32)
    (hKw : im0.readWord ((0x0f6c#32 + 124#32).extractLsb' 2 10) =
      (clampScalarWords kW).getD ((254 - r) / 32) 0#32 <<< (31 - (254 - r) % 32))
    (hIn : im0.readWord ((0x0f6c#32 + 128#32).extractLsb' 2 10) =
      BitVec.ofNat 32 ((254 - r) % 32 + 1))
    (hSw : im0.readWord ((0x0f6c#32 + 132#32).extractLsb' 2 10) =
      BitVec.ofNat 32 (ladderPrefix (clampScalarNat (limbs32Val kW))
        (decodeUNat (limbs32Val uW)) r ⟨1, 0, decodeUNat (limbs32Val uW), 1, 0⟩).swap)
    (hKp : im0.readWord ((0x0f6c#32 + 136#32).extractLsb' 2 10) =
      0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * ((254 - r) / 32)))
    (hCyc : im0.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) = 0#2 ++ clk0)
    (hEv0 : im0.readWord ((0x0f6c#32 + 144#32).extractLsb' 2 10) = ladderEvBit r)
    (hIt1 : im1.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) = BitVec.ofNat 32 (255 - r))
    (hX1_2 : readWords im2 (0x0f78#32 + 96#32) 8 = clearTopBitWords uW)
    (hIt2 : im2.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = BitVec.ofNat 32 (255 - r))
    (hEv2 : im2.readWord ((0x0f78#32 + 132#32).extractLsb' 2 10) = ladderEvBit r)
    (hStSw : (ladderPrefix (clampScalarNat (limbs32Val kW)) (decodeUNat (limbs32Val uW)) r
      ⟨1, 0, decodeUNat (limbs32Val uW), 1, 0⟩).swap < 2)
    (hModX2 : limbs32Val (readWords im0 0x0f6c#32 8) % p25519 =
      (ladderPrefix (clampScalarNat (limbs32Val kW)) (decodeUNat (limbs32Val uW)) r
        ⟨1, 0, decodeUNat (limbs32Val uW), 1, 0⟩).x2 % p25519)
    (hModZ2 : limbs32Val (readWords im1 (0x0f9c#32 + 32#32) 8) % p25519 =
      (ladderPrefix (clampScalarNat (limbs32Val kW)) (decodeUNat (limbs32Val uW)) r
        ⟨1, 0, decodeUNat (limbs32Val uW), 1, 0⟩).z2 % p25519)
    (hModX3 : limbs32Val (readWords im1 0x0f9c#32 8) % p25519 =
      (ladderPrefix (clampScalarNat (limbs32Val kW)) (decodeUNat (limbs32Val uW)) r
        ⟨1, 0, decodeUNat (limbs32Val uW), 1, 0⟩).x3 % p25519)
    (hModZ3 : limbs32Val (readWords im2 0x0f78#32 8) % p25519 =
      (ladderPrefix (clampScalarNat (limbs32Val kW)) (decodeUNat (limbs32Val uW)) r
        ⟨1, 0, decodeUNat (limbs32Val uW), 1, 0⟩).z3 % p25519) :
    let stNext := ladderPrefix (clampScalarNat (limbs32Val kW)) (decodeUNat (limbs32Val uW)) (r + 1)
      ⟨1, 0, decodeUNat (limbs32Val uW), 1, 0⟩
    ∃ (rd : LadderRoundData) (c0' c1' c2' : BioCoreState) (im0' im1' im2' : Imem),
      rd.x2W.length = 8 ∧ rd.x3W.length = 8 ∧ rd.z2W.length = 8 ∧ rd.z3W.length = 8 ∧
      rd.x3New.length = 8 ∧ rd.z2New.length = 8 ∧ rd.aW.length = 8 ∧ rd.bW.length = 8 ∧
      rd.eW.length = 8 ∧ rd.t2W.length = 8 ∧ rd.daW.length = 8 ∧ rd.cbW.length = 8 ∧
      CoreExec c0Img 0
        (c0LadderRoundEvs rd.mask (ladderEvBit r) (ladderWaitObs r) rd.x2W rd.x3W rd.z2New
          rd.aW rd.bW rd.eW rd.t2W (c0LadderTailKind r)) c0 im0 c0' im0' ∧
      CoreExec c1Img 1
        (c1LadderRoundEvs rd.mask rd.x3W rd.x2W rd.x3New rd.z2W rd.z3W rd.z2New rd.aW rd.daW
          rd.cbW rd.t2W rd.eW) c1 im1 c1' im1' ∧
      CoreExec c2Img 2
        (c2LadderRoundEvs rd.mask (ladderEvBit r) rd.z3W rd.x3New rd.z2W rd.bW rd.cbW rd.daW)
        c2 im2 c2' im2' ∧
      c0Img.Loaded im0' ∧ c1Img.Loaded im1' ∧ c2Img.Loaded im2' ∧
      c0'.trapped = false ∧ c0'.pendingWb = none ∧ c0'.regs.X2 = 0x0f6c#32 ∧
      c0'.pc = (if r = 254 then 0x0df8#32 else 0x0bc8#32) ∧
      c1'.trapped = false ∧ c1'.pendingWb = none ∧ c1'.regs.X2 = 0x0f9c#32 ∧
      c1'.pc = (if r = 254 then 0x0f00#32 else 0x0c28#32) ∧
      c2'.trapped = false ∧ c2'.pendingWb = none ∧ c2'.regs.X2 = 0x0f78#32 ∧
      c2'.pc = (if r = 254 then 0x0d0c#32 else 0x0a90#32) ∧
      (∀ i : Fin 7, im0'.readWord ((0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * i.1)).extractLsb' 2 10) =
        (clampScalarWords kW).getD i.1 0#32) ∧
      im0'.readWord ((0x0f6c#32 + 132#32).extractLsb' 2 10) = BitVec.ofNat 32 stNext.swap ∧
      im0'.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) = 0#2 ++ clk0 ∧
      im0'.readWord ((0x0f6c#32 + 144#32).extractLsb' 2 10) = ladderEvBit (r + 1) ∧
      (r < 254 →
        im0'.readWord ((0x0f6c#32 + 124#32).extractLsb' 2 10) =
          (clampScalarWords kW).getD ((254 - (r + 1)) / 32) 0#32 <<< (31 - (254 - (r + 1)) % 32) ∧
        im0'.readWord ((0x0f6c#32 + 128#32).extractLsb' 2 10) =
          BitVec.ofNat 32 ((254 - (r + 1)) % 32 + 1) ∧
        im0'.readWord ((0x0f6c#32 + 136#32).extractLsb' 2 10) =
          0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * ((254 - (r + 1)) / 32))) ∧
      im1'.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) = BitVec.ofNat 32 (255 - (r + 1)) ∧
      readWords im2' (0x0f78#32 + 96#32) 8 = clearTopBitWords uW ∧
      im2'.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = BitVec.ofNat 32 (255 - (r + 1)) ∧
      im2'.readWord ((0x0f78#32 + 132#32).extractLsb' 2 10) = ladderEvBit (r + 1) ∧
      stNext.swap < 2 ∧
      limbs32Val (readWords im0' 0x0f6c#32 8) % p25519 = stNext.x2 % p25519 ∧
      limbs32Val (readWords im1' (0x0f9c#32 + 32#32) 8) % p25519 = stNext.z2 % p25519 ∧
      limbs32Val (readWords im1' 0x0f9c#32 8) % p25519 = stNext.x3 % p25519 ∧
      limbs32Val (readWords im2' 0x0f78#32 8) % p25519 = stNext.z3 % p25519 := by
  let kC := clampScalarWords kW
  let x1W := clearTopBitWords uW
  let kNat := clampScalarNat (limbs32Val kW)
  let x1Nat := decodeUNat (limbs32Val uW)
  let st := ladderPrefix kNat x1Nat r ⟨1, 0, x1Nat, 1, 0⟩
  have hkCLen : kC.length = 8 := clampScalarWords_length hkLen
  have hkCVal : limbs32Val kC = kNat := limbs32Val_clampScalarWords hkLen
  have hx1Mod : limbs32Val x1W % p25519 = x1Nat % p25519 := limbs32Val_clearTopBitWords_mod huLen
  let kWord := kC.getD ((254 - r) / 32) 0#32 <<< (31 - (254 - r) % 32)
  let ktBv := kWord.ushiftRight 31
  have hKtToNat : ktBv.toNat = (kNat / 2 ^ (254 - r)) % 2 := by
    rw [← hkCVal]
    exact scalar_bit_from_kWord kC hkCLen (254 - r) (by omega)
  have hKtLt : (kNat / 2 ^ (254 - r)) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hKtBvEq : ktBv = BitVec.ofNat 32 ((kNat / 2 ^ (254 - r)) % 2) :=
    BitVec.eq_of_toNat_eq (by
      rw [hKtToNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hKtLt (by decide))])
  let ktNat := (kNat / 2 ^ (254 - r)) % 2
  let swap1 := if st.swap = ktNat then 0 else 1
  have hSw1Lt : swap1 < 2 := by dsimp only [swap1]; split <;> decide
  have hMaskEq : 0#32 - (BitVec.ofNat 32 st.swap ^^^ ktBv) = 0#32 - BitVec.ofNat 32 swap1 := by
    rw [hKtBvEq]
    change 0#32 - (BitVec.ofNat 32 st.swap ^^^ BitVec.ofNat 32 ktNat) = 0#32 - BitVec.ofNat 32 swap1
    have h1 : st.swap = 0 ∨ st.swap = 1 := by dsimp only [st, kNat, x1Nat]; omega
    have h2 : ktNat = 0 ∨ ktNat = 1 := by dsimp only [ktNat]; omega
    dsimp only [swap1]
    rcases h1 with hs | hs <;> rcases h2 with hk | hk
    all_goals rw [hs, hk]; decide
  let mask := 0#32 - (BitVec.ofNat 32 st.swap ^^^ ktBv)
  let x2W := readWords im0 0x0f6c#32 8
  let x3W := readWords im1 0x0f9c#32 8
  let z2W := readWords im1 (0x0f9c#32 + 32#32) 8
  let z3W := readWords im2 0x0f78#32 8
  have hx2Len : x2W.length = 8 := readWords_length ..
  have hx3Len : x3W.length = 8 := readWords_length ..
  have hz2Len : z2W.length = 8 := readWords_length ..
  have hz3Len : z3W.length = 8 := readWords_length ..
  let x2New := List.ofFn fun i : Fin 8 =>
    x2W.getD i.1 0#32 ^^^ ((x3W.getD i.1 0#32 ^^^ x2W.getD i.1 0#32) &&& mask)
  let x3New := List.ofFn fun i : Fin 8 =>
    x3W.getD i.1 0#32 ^^^ ((x2W.getD i.1 0#32 ^^^ x3W.getD i.1 0#32) &&& mask)
  let z2New := List.ofFn fun i : Fin 8 =>
    z2W.getD i.1 0#32 ^^^ ((z3W.getD i.1 0#32 ^^^ z2W.getD i.1 0#32) &&& mask)
  let z3New := List.ofFn fun i : Fin 8 =>
    z3W.getD i.1 0#32 ^^^ ((z2W.getD i.1 0#32 ^^^ z3W.getD i.1 0#32) &&& mask)
  have hx3NewLen : x3New.length = 8 := by simp [x3New]
  have hz2NewLen : z2New.length = 8 := by simp [z2New]
  have hTailEq : (if 1 < (254 - r) % 32 + 1 then 0 else if 0 < (254 - r) / 32 then 1 else 2) =
      c0LadderTailKind r := by
    unfold c0LadderTailKind
    by_cases h1 : (254 - r) % 32 = 0
    · simp [h1]
    · simp [h1, show 1 < (254 - r) % 32 + 1 by omega]
  -- 1. Execute Core 0 round `r`
  obtain ⟨aW, bW, eW, t2W, c0', im0', haLen, hbLen, heLen, ht2Len, hModA, hModB, hModE, hModT2,
    hModX2', he0, hld0', ht0', hp0', hpc0', hsp0', hKMem', hCyc', hSw', hEv0', hKw', hIn', hKp'⟩ :=
    c0_ladder_round_exec (c := c0) (im := im0) (kWord := kWord) (swapPrev :=
      BitVec.ofNat 32 st.swap)
      (evBit := ladderEvBit r) (waitObs := ladderWaitObs r)
      (innerCnt := (254 - r) % 32 + 1) (wordIdx := (254 - r) / 32)
      (x3W := x3W) (z2New := z2New)
      hld0 ht0 hp0 hpc0 hsp0 (by omega) (by omega) (by omega) (ladderEvBit_ne_zero r)
      hKw hIn hSw hKp hEv0 hx3Len
  -- 2. Execute Core 2 with dummy `daW := z8` to extract deterministic `cbW`
  obtain ⟨cbW, _, _, hcbLen, _, he2Dum, _, _, _, _, _, _, _, _, _⟩ :=
    c2_ladder_round_exec (c := c2) (im := im2) (iter := 255 - r) (mask := mask)
      (evBit := ladderEvBit r) (x3New := x3New) (z2W := z2W) (bW := bW) (daW := z8)
      hld2 ht2 hp2 hpc2 hsp2 (by omega) (by omega) hIt2 hEv2
  -- 3. Execute Core 1 round `r` with `cbW` to produce `daW`
  obtain ⟨daW, c1', im1', hdaLen, hModDa, he1, hld1', ht1', hp1', hpc1', hsp1', hIt1',
    hModX3', hModZ2'⟩ :=
    c1_ladder_round_exec (c := c1) (im := im1) (iter := 255 - r) (mask := mask)
      (x2W := x2W) (z3W := z3W) (aW := aW) (cbW := cbW) (t2W := t2W) (eW := eW)
      hld1 ht1 hp1 hpc1 hsp1 (by omega) (by omega) hIt1
  -- 4. Execute Core 2 round `r` with real `daW`, and deduce `cbW' = cbW` by prefix determinism!
  obtain ⟨cbW', c2', im2', hcbLen', hModCb', he2', hld2', ht2', hp2', hpc2', hsp2',
    hX1_2', hIt2', hEv2', hModZ3'⟩ :=
    c2_ladder_round_exec (c := c2) (im := im2) (iter := 255 - r) (mask := mask)
      (evBit := ladderEvBit r) (x3New := x3New) (z2W := z2W) (bW := bW) (daW := daW)
      hld2 ht2 hp2 hpc2 hsp2 (by omega) (by omega) hIt2 hEv2
  have hCbEq : cbW' = cbW := c2_ladder_cbW_eq he2' he2Dum hcbLen' hcbLen
  rw [hCbEq] at he2' hModCb' hcbLen' hModZ3'
  -- 5. Algebraic congruence to `ladderBitStep` via `ladderArith_mod_congr`
  have hx2NewEq : x2New = if swap1 = 0 then x2W else x3W := by
    dsimp only [x2New, mask]; rw [hMaskEq]; exact limbs32Val_of_cswap hx2Len hx3Len hSw1Lt
  have hx3NewEq : x3New = if swap1 = 0 then x3W else x2W := by
    dsimp only [x3New, mask]; rw [hMaskEq]; exact limbs32Val_of_cswap hx3Len hx2Len hSw1Lt
  have hz2NewEq : z2New = if swap1 = 0 then z2W else z3W := by
    dsimp only [z2New, mask]; rw [hMaskEq]; exact limbs32Val_of_cswap hz2Len hz3Len hSw1Lt
  have hz3NewEq : z3New = if swap1 = 0 then z3W else z2W := by
    dsimp only [z3New, mask]; rw [hMaskEq]; exact limbs32Val_of_cswap hz3Len hz2Len hSw1Lt
  have hSw01 : swap1 = 0 ∨ swap1 = 1 := by omega
  have hCswapMods :
      limbs32Val x2New % p25519 = (cswapNat swap1 st.x2 st.x3).1 % p25519 ∧
      limbs32Val z2New % p25519 = (cswapNat swap1 st.z2 st.z3).1 % p25519 ∧
      limbs32Val x3New % p25519 = (cswapNat swap1 st.x2 st.x3).2 % p25519 ∧
      limbs32Val z3New % p25519 = (cswapNat swap1 st.z2 st.z3).2 % p25519 := by
    rw [hx2NewEq, hx3NewEq, hz2NewEq, hz3NewEq]
    rcases hSw01 with h0 | h1
    · rw [h0]; exact ⟨hModX2, hModZ2, hModX3, hModZ3⟩
    · rw [h1]; exact ⟨hModX3, hModZ3, hModX2, hModZ2⟩
  rw [list_ofFn8_getD_eq hz2NewLen] at hModA hModB
  have hz3Xor : (List.ofFn fun i : Fin 8 =>
      z3W.getD i.1 0#32 ^^^ ((z3W.getD i.1 0#32 ^^^ z2W.getD i.1 0#32) &&& mask)) = z3New := by
    apply List.ext_getElem (by simp [z3New])
    intro i hi1 hi2
    simp only [List.getElem_ofFn, z3New]
    rw [BitVec.xor_comm (z3W.getD i 0#32) (z2W.getD i 0#32)]
  rw [list_ofFn8_getD_eq haLen, hz3Xor] at hModDa
  rw [list_ofFn8_getD_eq hcbLen] at hModX3'
  rw [list_ofFn8_getD_eq ht2Len, list_ofFn8_getD_eq heLen] at hModZ2'
  rw [list_ofFn8_getD_eq hbLen, list_ofFn8_getD_eq hx3NewLen] at hModCb'
  rw [list_ofFn8_getD_eq hdaLen, hX1_2] at hModZ3'
  have hSubMod : ∀ x y : Nat, ((x + (p25519 - y % p25519)) + y) % p25519 = x % p25519 := by
    intro x y
    have hy := Nat.mod_lt y p25519_pos3
    have hd := (Nat.mod_add_div y p25519).symm
    have h1 : (x + (p25519 - y % p25519)) + y = x + p25519 * (y / p25519 + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [h1, Nat.add_mul_mod_self_left]
  have hArith := ladderArith_mod_congr
    (x1 := limbs32Val x1W) (x2 := limbs32Val x2New) (z2 := limbs32Val z2New)
    (x3 := limbs32Val x3New) (z3 := limbs32Val z3New)
    (A := limbs32Val aW) (B := limbs32Val bW)
    (C := limbs32Val z3New + limbs32Val x3New)
    (D := limbs32Val x3New + (p25519 - limbs32Val z3New % p25519))
    (AA := limbs32Val aW * limbs32Val aW) (BB := limbs32Val bW * limbs32Val bW)
    (E := limbs32Val eW) (t2 := limbs32Val t2W)
    (DA := limbs32Val daW) (CB := limbs32Val cbW)
    (x2' := limbs32Val (readWords im0' 0x0f6c#32 8))
    (z2' := limbs32Val (readWords im1' (0x0f9c#32 + 32#32) 8))
    (x3' := limbs32Val (readWords im1' 0x0f9c#32 8))
    (z3' := limbs32Val (readWords im2' 0x0f78#32 8))
    (stX1 := x1Nat)
    (stX2 := (cswapNat swap1 st.x2 st.x3).1) (stZ2 := (cswapNat swap1 st.z2 st.z3).1)
    (stX3 := (cswapNat swap1 st.x2 st.x3).2) (stZ3 := (cswapNat swap1 st.z2 st.z3).2)
    hx1Mod hCswapMods.1 hCswapMods.2.1 hCswapMods.2.2.1 hCswapMods.2.2.2
    hModA hModB (by rw [Nat.add_comm]) (hSubMod _ _) rfl rfl hModE hModT2
    hModDa hModCb' hModX2' hModZ2' hModX3'
    ⟨limbs32Val daW + (p25519 - limbs32Val cbW % p25519), hSubMod _ _, hModZ3'⟩
  have hx1Lt : x1Nat < p25519 := Nat.mod_lt _ p25519_pos3
  have hStLt := ladderPrefix_lt_p25519 kNat x1Nat hx1Lt r
  have hCsLt : (cswapNat swap1 st.x2 st.x3).1 < p25519 ∧
      (cswapNat swap1 st.z2 st.z3).1 < p25519 ∧
      (cswapNat swap1 st.x2 st.x3).2 < p25519 ∧
      (cswapNat swap1 st.z2 st.z3).2 < p25519 := by
    rcases hSw01 with h0 | h1
    · rw [h0]; exact hStLt
    · rw [h1]; exact ⟨hStLt.2.2.1, hStLt.2.2.2, hStLt.1, hStLt.2.1⟩
  rw [Nat.mod_eq_of_lt hx1Lt, Nat.mod_eq_of_lt hCsLt.1, Nat.mod_eq_of_lt hCsLt.2.1,
    Nat.mod_eq_of_lt hCsLt.2.2.1, Nat.mod_eq_of_lt hCsLt.2.2.2] at hArith
  have hArithLt : ∀ a b c d e : Nat,
      let res := ladderArith a b c d e
      res.1 % p25519 = res.1 ∧ res.2.1 % p25519 = res.2.1 ∧
      res.2.2.1 % p25519 = res.2.2.1 ∧ res.2.2.2 % p25519 = res.2.2.2 := fun a b c d e => by
    dsimp only [ladderArith, feMul, feSqr]
    exact ⟨Nat.mod_mod _ _, Nat.mod_mod _ _, Nat.mod_mod _ _, Nat.mod_mod _ _⟩
  rw [hTailEq] at he0 hpc0' hKw' hIn' hKp'
  have hPc0Eq : (if c0LadderTailKind r = 2 then (0x0df8#32 : BitVec 32) else 0x0bc8#32) =
      if r = 254 then 0x0df8#32 else 0x0bc8#32 := by
    unfold c0LadderTailKind
    by_cases h254 : r = 254
    · subst h254; rfl
    · have hne : (254 - r) % 32 ≠ 0 ∨ 0 < (254 - r) / 32 := by omega
      rcases hne with h | h
      · simp [h, h254]
      · split
        · simp
        · simp
  have hPc1Eq : (if 255 - r = 1 then (0x0f00#32 : BitVec 32) else 0x0c28#32) =
      if r = 254 then 0x0f00#32 else 0x0c28#32 := by
    by_cases h254 : r = 254 <;> simp [h254, show 255 - r = 1 ↔ r = 254 by omega]
  have hPc2Eq : (if 255 - r = 1 then (0x0d0c#32 : BitVec 32) else 0x0a90#32) =
      if r = 254 then 0x0d0c#32 else 0x0a90#32 := by
    by_cases h254 : r = 254 <;> simp [h254, show 255 - r = 1 ↔ r = 254 by omega]
  refine ⟨⟨mask, x2W, x3W, z2W, z3W, x3New, z2New, aW, bW, eW, t2W, daW, cbW⟩,
    c0', c1', c2', im0', im1', im2',
    hx2Len, hx3Len, hz2Len, hz3Len, hx3NewLen, hz2NewLen, haLen, hbLen, heLen, ht2Len, hdaLen,
      hcbLen,
    he0, he1, he2', hld0', hld1', hld2', ht0', hp0', hsp0', hpc0'.trans hPc0Eq,
    ht1', hp1', hsp1', hpc1'.trans hPc1Eq, ht2', hp2', hsp2', hpc2'.trans hPc2Eq,
    fun i => (hKMem' i).trans (hKMem i),
    hSw'.trans hKtBvEq, hCyc'.trans hCyc, hEv0'.trans (ladderEvBit_toggle r), ?_,
    by rwa [show 255 - r - 1 = 255 - (r + 1) by omega] at hIt1',
    hX1_2'.trans hX1_2,
    by rwa [show 255 - r - 1 = 255 - (r + 1) by omega] at hIt2',
    hEv2'.trans (ladderEvBit_toggle r),
    hKtLt, ?_, ?_, ?_, ?_⟩
  · intro hrLt
    have hTail01 : c0LadderTailKind r = 0 ∨ c0LadderTailKind r = 1 := by
      unfold c0LadderTailKind
      by_cases hmod : (254 - r) % 32 = 0
      · have hdiv : 0 < (254 - r) / 32 := by omega
        simp [hmod, hdiv]
      · simp [hmod]
    rcases hTail01 with hT0 | hT1
    · have hModNz : (254 - r) % 32 ≠ 0 := by
        unfold c0LadderTailKind at hT0
        intro h
        simp [h] at hT0
        split at hT0 <;> cases hT0
      have hDivEq : (254 - (r + 1)) / 32 = (254 - r) / 32 := by omega
      have hModEq : (254 - (r + 1)) % 32 = (254 - r) % 32 - 1 := by omega
      rw [hT0] at hKw' hIn' hKp'
      simp only [show (0 : Nat) = 1 ↔ False from by decide, ↓reduceIte] at hKw' hIn' hKp'
      refine ⟨?_, ?_, ?_⟩
      · rw [hKw', hDivEq, hModEq]
        dsimp only [kWord]
        rw [bitvec_shl_shl1, show 31 - (254 - r) % 32 + 1 = 31 - ((254 - r) % 32 - 1) by omega]
      · rw [hIn', hModEq]; exact congrArg (BitVec.ofNat 32) (by omega)
      · rw [hKp', hDivEq]
    · have hMod0 : (254 - r) % 32 = 0 := by
        unfold c0LadderTailKind at hT1
        by_cases h : (254 - r) % 32 = 0
        · exact h
        · simp [h] at hT1
      have hDivPos : 0 < (254 - r) / 32 := by omega
      have hDivEq : (254 - (r + 1)) / 32 = (254 - r) / 32 - 1 := by omega
      have hModEq : (254 - (r + 1)) % 32 = 31 := by omega
      rw [hT1] at hKw' hIn' hKp'
      simp only [↓reduceIte, show (1 : Nat) = 0 ↔ False from by decide] at hKw' hIn' hKp'
      refine ⟨?_, ?_, ?_⟩
      · rw [hKw', hDivEq, hModEq, Nat.sub_self, BitVec.shiftLeft_zero]
        exact hKMem ⟨(254 - r) / 32 - 1, by omega⟩
      · rw [hIn', hModEq]
      · rw [hKp', hDivEq]
        exact c0_kp_sub4 ((254 - r) / 32) hDivPos (by omega)
  · simp only [ladderPrefix, ladderBitStep, st, kNat, x1Nat, ktNat, swap1] at hArith ⊢
    rw [(hArithLt _ _ _ _ _).1]; exact hArith.1
  · simp only [ladderPrefix, ladderBitStep, st, kNat, x1Nat, ktNat, swap1] at hArith ⊢
    rw [(hArithLt _ _ _ _ _).2.1]; exact hArith.2.1
  · simp only [ladderPrefix, ladderBitStep, st, kNat, x1Nat, ktNat, swap1] at hArith ⊢
    rw [(hArithLt _ _ _ _ _).2.2.1]; exact hArith.2.2.1
  · simp only [ladderPrefix, ladderBitStep, st, kNat, x1Nat, ktNat, swap1] at hArith ⊢
    rw [(hArithLt _ _ _ _ _).2.2.2]; exact hArith.2.2.2

public theorem ofFn_succ_append {α : Type} (n : Nat) (f : Fin (n + 1) → α) :
    List.ofFn f = List.ofFn (fun i : Fin n => f ⟨i.1, by omega⟩) ++ [f ⟨n, Nat.lt_succ_self n⟩] :=
      by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    rw [List.getElem_ofFn]
    by_cases h : i < n
    · rw [List.getElem_append_left (by simp [h]), List.getElem_ofFn]
    · have hiEq : i = n := by omega
      subst hiEq
      rw [List.getElem_append_right (by simp)]
      simp

public theorem ladder_prefix_exec
    {kW uW : List (BitVec 32)} {clk0 : BitVec 30}
    (hkLen : kW.length = 8) (huLen : uW.length = 8)
    {c0 c1 c2 : BioCoreState} {im0 im1 im2 : Imem}
    (hld0 : c0Img.Loaded im0) (hld1 : c1Img.Loaded im1) (hld2 : c2Img.Loaded im2)
    (ht0 : c0.trapped = false) (hp0 : c0.pendingWb = none)
    (hpc0 : c0.pc = 0x0bc8#32) (hsp0 : c0.regs.X2 = 0x0f6c#32)
    (ht1 : c1.trapped = false) (hp1 : c1.pendingWb = none)
    (hpc1 : c1.pc = 0x0c28#32) (hsp1 : c1.regs.X2 = 0x0f9c#32)
    (ht2 : c2.trapped = false) (hp2 : c2.pendingWb = none)
    (hpc2 : c2.pc = 0x0a90#32) (hsp2 : c2.regs.X2 = 0x0f78#32)
    (hX2_0 : readWords im0 0x0f6c#32 8 = [1#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32])
    (hKMem : ∀ i : Fin 7, im0.readWord ((0x0f6c#32 + BitVec.ofNat 32 (96 + 4 *
      i.1)).extractLsb' 2 10) =
      (clampScalarWords kW).getD i.1 0#32)
    (hKw : im0.readWord ((0x0f6c#32 + 124#32).extractLsb' 2 10) =
      (clampScalarWords kW).getD 7 0#32 <<< 1)
    (hIn : im0.readWord ((0x0f6c#32 + 128#32).extractLsb' 2 10) = 31#32)
    (hSw : im0.readWord ((0x0f6c#32 + 132#32).extractLsb' 2 10) = 0#32)
    (hKp : im0.readWord ((0x0f6c#32 + 136#32).extractLsb' 2 10) = 0x0f6c#32 + 124#32)
    (hCyc : im0.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) = 0#2 ++ clk0)
    (hEv0 : im0.readWord ((0x0f6c#32 + 144#32).extractLsb' 2 10) = 2#32)
    (hX3_0 : readWords im1 0x0f9c#32 8 = clearTopBitWords uW)
    (hZ2_0 : readWords im1 (0x0f9c#32 + 32#32) 8 = List.replicate 8 0#32)
    (hIt1 : im1.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) = 255#32)
    (hZ3_0 : readWords im2 0x0f78#32 8 = [1#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32])
    (hX1_2 : readWords im2 (0x0f78#32 + 96#32) 8 = clearTopBitWords uW)
    (hIt2 : im2.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = 255#32)
    (hEv2 : im2.readWord ((0x0f78#32 + 132#32).extractLsb' 2 10) = 2#32) :
    ∀ n (_hn : n ≤ 255),
      let st := ladderPrefix (clampScalarNat (limbs32Val kW)) (decodeUNat (limbs32Val uW)) n
        ⟨1, 0, decodeUNat (limbs32Val uW), 1, 0⟩
      ∃ (rds : Fin n → LadderRoundData) (c0' c1' c2' : BioCoreState) (im0' im1' im2' : Imem),
        (∀ i : Fin n,
          (rds i).x2W.length = 8 ∧ (rds i).x3W.length = 8 ∧ (rds i).z2W.length = 8 ∧
          (rds i).z3W.length = 8 ∧ (rds i).x3New.length = 8 ∧ (rds i).z2New.length = 8 ∧
          (rds i).aW.length = 8 ∧ (rds i).bW.length = 8 ∧ (rds i).eW.length = 8 ∧
          (rds i).t2W.length = 8 ∧ (rds i).daW.length = 8 ∧ (rds i).cbW.length = 8) ∧
        CoreExec c0Img 0 (List.ofFn fun i : Fin n =>
          let d := rds i
          c0LadderRoundEvs d.mask (ladderEvBit i.1) (ladderWaitObs i.1) d.x2W d.x3W d.z2New
            d.aW d.bW d.eW d.t2W (c0LadderTailKind i.1)).flatten c0 im0 c0' im0' ∧
        CoreExec c1Img 1 (List.ofFn fun i : Fin n =>
          let d := rds i
          c1LadderRoundEvs d.mask d.x3W d.x2W d.x3New d.z2W d.z3W d.z2New d.aW d.daW
            d.cbW d.t2W d.eW).flatten c1 im1 c1' im1' ∧
        CoreExec c2Img 2 (List.ofFn fun i : Fin n =>
          let d := rds i
          c2LadderRoundEvs d.mask (ladderEvBit i.1) d.z3W d.x3New d.z2W d.bW d.cbW d.daW).flatten
          c2 im2 c2' im2' ∧
        c0Img.Loaded im0' ∧ c1Img.Loaded im1' ∧ c2Img.Loaded im2' ∧
        c0'.trapped = false ∧ c0'.pendingWb = none ∧ c0'.regs.X2 = 0x0f6c#32 ∧
        c0'.pc = (if n = 255 then 0x0df8#32 else 0x0bc8#32) ∧
        c1'.trapped = false ∧ c1'.pendingWb = none ∧ c1'.regs.X2 = 0x0f9c#32 ∧
        c1'.pc = (if n = 255 then 0x0f00#32 else 0x0c28#32) ∧
        c2'.trapped = false ∧ c2'.pendingWb = none ∧ c2'.regs.X2 = 0x0f78#32 ∧
        c2'.pc = (if n = 255 then 0x0d0c#32 else 0x0a90#32) ∧
        (∀ i : Fin 7, im0'.readWord ((0x0f6c#32 + BitVec.ofNat 32 (96 + 4 *
          i.1)).extractLsb' 2 10) =
          (clampScalarWords kW).getD i.1 0#32) ∧
        im0'.readWord ((0x0f6c#32 + 132#32).extractLsb' 2 10) = BitVec.ofNat 32 st.swap ∧
        im0'.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) = 0#2 ++ clk0 ∧
        im0'.readWord ((0x0f6c#32 + 144#32).extractLsb' 2 10) = ladderEvBit n ∧
        (n < 255 →
          im0'.readWord ((0x0f6c#32 + 124#32).extractLsb' 2 10) =
            (clampScalarWords kW).getD ((254 - n) / 32) 0#32 <<< (31 - (254 - n) % 32) ∧
          im0'.readWord ((0x0f6c#32 + 128#32).extractLsb' 2 10) =
            BitVec.ofNat 32 ((254 - n) % 32 + 1) ∧
          im0'.readWord ((0x0f6c#32 + 136#32).extractLsb' 2 10) =
            0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * ((254 - n) / 32))) ∧
        im1'.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) = BitVec.ofNat 32 (255 - n) ∧
        readWords im2' (0x0f78#32 + 96#32) 8 = clearTopBitWords uW ∧
        im2'.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = BitVec.ofNat 32 (255 - n) ∧
        im2'.readWord ((0x0f78#32 + 132#32).extractLsb' 2 10) = ladderEvBit n ∧
        st.swap < 2 ∧
        limbs32Val (readWords im0' 0x0f6c#32 8) % p25519 = st.x2 % p25519 ∧
        limbs32Val (readWords im1' (0x0f9c#32 + 32#32) 8) % p25519 = st.z2 % p25519 ∧
        limbs32Val (readWords im1' 0x0f9c#32 8) % p25519 = st.x3 % p25519 ∧
        limbs32Val (readWords im2' 0x0f78#32 8) % p25519 = st.z3 % p25519 := by
  intro n
  induction n with
  | zero =>
    intro _
    have hx1Mod : limbs32Val (clearTopBitWords uW) % p25519 =
        decodeUNat (limbs32Val uW) % p25519 := limbs32Val_clearTopBitWords_mod huLen
    refine ⟨(fun i => nomatch i), c0, c1, c2, im0, im1, im2,
      (fun i => nomatch i), .nil _ _, .nil _ _, .nil _ _,
      hld0, hld1, hld2, ht0, hp0, hsp0, hpc0, ht1, hp1, hsp1, hpc1, ht2, hp2, hsp2, hpc2,
      hKMem, hSw, hCyc, hEv0, fun _ => ⟨hKw, hIn, hKp⟩,
      hIt1, hX1_2, hIt2, hEv2, by dsimp only [ladderPrefix]; decide,
      by rw [hX2_0]; dsimp only [ladderPrefix]; exact congrArg (· % p25519) (by decide),
      by rw [hZ2_0]; dsimp only [ladderPrefix]; exact congrArg (· % p25519) (by decide),
      by rw [hX3_0]; exact hx1Mod,
      by rw [hZ3_0]; dsimp only [ladderPrefix]; exact congrArg (· % p25519) (by decide)⟩
  | succ r ih =>
    intro hrLe
    have hr : r < 255 := by omega
    obtain ⟨rds, ca0, ca1, ca2, ima0, ima1, ima2, hLens, he0A, he1A, he2A,
      hld0A, hld1A, hld2A, ht0A, hp0A, hsp0A, hpc0A, ht1A, hp1A, hsp1A, hpc1A,
      ht2A, hp2A, hsp2A, hpc2A, hKMemA, hSwA, hCycA, hEv0A, hPreA,
      hIt1A, hX1A, hIt2A, hEv2A, hSwLtA, hModX2A, hModZ2A, hModX3A, hModZ3A⟩ := ih (by omega)
    have hNe255 : r ≠ 255 := by omega
    simp only [hNe255, ↓reduceIte] at hpc0A hpc1A hpc2A
    obtain ⟨hKwA, hInA, hKpA⟩ := hPreA hr
    obtain ⟨rdR, cb0, cb1, cb2, imb0, imb1, imb2, hx2L, hx3L, hz2L, hz3L, hx3NL, hz2NL,
      haL, hbL, heL, ht2L, hdaL, hcbL, he0B, he1B, he2B,
      hld0B, hld1B, hld2B, ht0B, hp0B, hsp0B, hpc0B, ht1B, hp1B, hsp1B, hpc1B,
      ht2B, hp2B, hsp2B, hpc2B, hKMemB, hSwB, hCycB, hEv0B, hPreB,
      hIt1B, hX1B, hIt2B, hEv2B, hSwLtB, hModX2B, hModZ2B, hModX3B, hModZ3B⟩ :=
      ladder_round_3core hr hkLen huLen hld0A hld1A hld2A ht0A hp0A hpc0A hsp0A
        ht1A hp1A hpc1A hsp1A ht2A hp2A hpc2A hsp2A hKMemA hKwA hInA hSwA hKpA hCycA hEv0A
        hIt1A hX1A hIt2A hEv2A hSwLtA hModX2A hModZ2A hModX3A hModZ3A
    let rds' : Fin (r + 1) → LadderRoundData := fun i =>
      if h : i.1 < r then rds ⟨i.1, h⟩ else rdR
    have hEqPc : (r = 254) ↔ (r + 1 = 255) := by omega
    refine ⟨rds', cb0, cb1, cb2, imb0, imb1, imb2, ?_, ?_, ?_, ?_,
      hld0B, hld1B, hld2B, ht0B, hp0B, hsp0B, by simp only [← hEqPc]; exact hpc0B,
      ht1B, hp1B, hsp1B, by simp only [← hEqPc]; exact hpc1B,
      ht2B, hp2B, hsp2B, by simp only [← hEqPc]; exact hpc2B,
      hKMemB, hSwB, hCycB, hEv0B, fun h => hPreB (by omega),
      hIt1B, hX1B, hIt2B, hEv2B, hSwLtB, hModX2B, hModZ2B, hModX3B, hModZ3B⟩
    · intro i
      dsimp only [rds']
      split
      · exact hLens _
      · exact ⟨hx2L, hx3L, hz2L, hz3L, hx3NL, hz2NL, haL, hbL, heL, ht2L, hdaL, hcbL⟩
    · rw [ofFn_succ_append, List.flatten_append, List.flatten_singleton]
      simp only [rds', Fin.is_lt, ↓reduceDIte, Nat.lt_irrefl]
      exact he0A.trans he0B
    · rw [ofFn_succ_append, List.flatten_append, List.flatten_singleton]
      simp only [rds', Fin.is_lt, ↓reduceDIte, Nat.lt_irrefl]
      exact he1A.trans he1B
    · rw [ofFn_succ_append, List.flatten_append, List.flatten_singleton]
      simp only [rds', Fin.is_lt, ↓reduceDIte, Nat.lt_irrefl]
      exact he2A.trans he2B


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
