/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.FuseAmodeFoldLemmas

/-!
# Stage-2 Dead-Elimination & Top-Level `fuseAmode` Soundness (`FuseAmodeLemmas`)

Proves `elimDeadProg1_wf`, `elimDeadProg1_closed`, `elimDeadProg1_fn_spec`, `elimDeadProg1_sound`,
and top-level `fuseAmode_wf`, `fuseAmode_closed`, `fuseAmode_fn_spec`, `fuseAmode_sound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## 4. Stage 2 Soundness (`elimDeadProg1_wf`, `elimDeadProg1_closed`, `elimDeadProg1_sound`) -/

private theorem amodeRemapFnSlice_eq (slice : Array Instr) (oldEntry newEntry : Nat) :
    amodeRemapFnSlice slice oldEntry newEntry = remapFnSlice slice oldEntry newEntry := by
  unfold amodeRemapFnSlice remapFnSlice
  by_cases he : (oldEntry == newEntry) = true
  · simp only [he, ↓reduceIte]
  · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]
    congr 1; funext ins; unfold jmpTgtLocal? jmpSetTgt
    cases instrTgt? ins with
    | none => rfl
    | some tgt =>
      by_cases hc : (tgt.toNat ≥ oldEntry && tgt.toNat - oldEntry < slice.size) = true
      · simp only [hc, ↓reduceIte]; cases ins <;> rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]

private theorem amodePackSlices0_eq (fnNames : Array String) (fns : Array FnInfo)
    (slices : Array (Array Instr)) (callTables : Array (Array UInt32)) :
    amodePackSlices0 fnNames fns slices callTables =
      packSlicesZero fnNames fns slices callTables := by
  unfold amodePackSlices0 packSlicesZero
  suffices h : ∀ i newEntry codeAcc fnsAcc,
      amodePackSlices0.go fnNames fns slices callTables i newEntry codeAcc fnsAcc =
      packSlicesZero.go fnNames fns slices callTables i newEntry codeAcc fnsAcc from h 0 0 _ _
  intro i
  induction hn : fns.size - i generalizing i with
  | zero =>
    intro _ _ _; unfold amodePackSlices0.go packSlicesZero.go
    have hge : ¬(i < fns.size) := by omega
    simp [hge]
  | succ d ih =>
    intro _ _ _; unfold amodePackSlices0.go packSlicesZero.go
    have hi : i < fns.size := by omega
    simp only [hi, ↓reduceDIte, amodeRemapFnSlice_eq]; exact ih (i + 1) (by omega) _ _ _

private theorem amodeTotalCodeLen_eq (P : Prog) : amodeTotalCodeLen P = totalCodeLen P := rfl

private theorem elimDeadSlice0Checked_size_le (fns : Array FnInfo) (fn : FnInfo)
    (slice : Array Instr) (prot : Array Bool) :
    (elimDeadSlice0Checked fns fn slice prot).1.size ≤ slice.size := by
  unfold elimDeadSlice0Checked; dsimp only
  split
  · next h =>
    simp only [Bool.and_eq_true, verifyDeadElim0, decide_eq_true_eq] at h; exact h.2.1.1.1.1.1.1.2
  · exact Nat.le_refl _

private theorem prefixSliceSum_elimDead_le (P : Prog) (prot : Array (Array Bool))
    (wholeFn : Array Bool) :
    ∀ k ≤ P.fns.size,
      prefixSliceSum (elimDeadSlices0 P prot wholeFn) k ≤
        prefixSliceSum (initSlices0 P) k := by
  intro k hk
  induction k with
  | zero => simp [prefixSliceSum]
  | succ k' ih =>
    have hlt : k' < P.fns.size := by omega
    have hih := ih (by omega)
    have hle_k : ((elimDeadSlices0 P prot wholeFn).getD k' #[]).size ≤
        ((initSlices0 P).getD k' #[]).size := by
      rw [array_getD_lt _ #[] (by simp [elimDeadSlices0, hlt]),
        array_getD_lt _ #[] (by simp [initSlices0, hlt])]
      simp only [elimDeadSlices0, initSlices0, Array.getElem_ofFn, amodeRemapFnSlice_eq]
      split
      · exact Nat.le_refl _
      · exact elimDeadSlice0Checked_size_le P.fns P.fns[k']
          (remapFnSlice (extractSlice P.code P.fns[k']) P.fns[k'].entry.toNat 0) (prot.getD k' #[])
    simp only [prefixSliceSum]
    omega

/-- Per-function witness relating `0`-based original slice `s0` to `elimDeadSlice0Checked`. -/
private def ElimFnRel (fns : Array FnInfo) (fn : FnInfo) (s0 out : Array Instr) : Prop :=
  out = s0 ∨ ∃ liveIn pcMap, verifyDeadElim0 fns fn s0 out liveIn pcMap = true

private theorem elimDeadSlices0_rel (P : Prog) (prot : Array (Array Bool)) (wholeFn : Array Bool)
    {i : Nat} (hi : i < P.fns.size) :
    ElimFnRel P.fns P.fns[i] ((initSlices0 P).getD i #[])
      ((elimDeadSlices0 P prot wholeFn).getD i #[]) := by
  rw [array_getD_lt _ #[] (by simp [initSlices0, hi]),
    array_getD_lt _ #[] (by simp [elimDeadSlices0, hi])]
  simp only [initSlices0, elimDeadSlices0, Array.getElem_ofFn, amodeRemapFnSlice_eq]
  split
  · exact Or.inl rfl
  · unfold elimDeadSlice0Checked; dsimp only
    split
    · next h => simp only [Bool.and_eq_true] at h; exact Or.inr ⟨_, _, h.2⟩
    · exact Or.inl rfl

/-- Frame/PC agreement between `0`-based original slice `s0` and `out` under `ElimFnRel`. -/
private def ElimSliceAgree (fns : Array FnInfo) (fn : FnInfo) (s0 out : Array Instr)
    (k j : Nat) (f f' : List UInt64) : Prop :=
  (out = s0 ∧ j = k ∧ f = f' ∧ f.length = fn.numSlots.toNat) ∨
  (∃ liveIn pcMap, verifyDeadElim0 fns fn s0 out liveIn pcMap = true ∧
    j = pcMap.getD k out.size ∧ j < out.size ∧
    (k > 0 && isValidSelfJs8At s0 out (computeTargets 0 s0) liveIn pcMap (k - 1)) = false ∧
    FrameAgree fn.numSlots.toNat (liveIn.getD k #[]) f f')

private theorem verifyDeadElim0_spec {fns : Array FnInfo} {fn : FnInfo} {s0 out : Array Instr}
    {liveIn : Array (Array Bool)} {pcMap : Array Nat}
    (h : verifyDeadElim0 fns fn s0 out liveIn pcMap = true) :
    0 < s0.size ∧ 0 < out.size ∧ out.size ≤ s0.size ∧
    pcMap.size = s0.size ∧
    checkFnLive fns { fn with entry := 0, codeLen := UInt32.ofNat s0.size } s0 liveIn = true ∧
    pcMap.getD 0 1 = 0 ∧
    ∀ k (hk : k < s0.size),
      let j := pcMap.getD k out.size
      j < out.size ∧
      (((k > 0 && isValidSelfJs8At s0 out (computeTargets 0 s0) liveIn pcMap (k - 1)) = true) ∨
       (isValidSelfJs8At s0 out (computeTargets 0 s0) liveIn pcMap k = true) ∨
       (isValidSelfJs8At s0 out (computeTargets 0 s0) liveIn pcMap k = false ∧
        ((∃ d, isElimPure s0[k] = some d ∧ k + 1 < s0.size ∧
            deadAt liveIn (k + 1) d = true ∧ pcMap.getD (k + 1) out.size = j) ∨
         (∃ (hk2 : k + 2 < s0.size) (d : Slot),
            isSelfTruncStorePair s0[k]
              (s0[k + 1]'(Nat.lt_trans (Nat.lt_succ_self _) hk2)) = some d ∧
            deadAt liveIn (k + 2) d = true ∧ pcMap.getD (k + 1) out.size = j) ∨
         (out[j]! = remapInstr pcMap 0 0 s0[k] ∧
          (isTerm s0[k] = false →
            k + 1 < s0.size ∧ j + 1 < out.size ∧ pcMap.getD (k + 1) out.size = j + 1) ∧
          (∀ tgt, instrTgt? s0[k] = some tgt →
            tgt.toNat < s0.size ∧ pcMap.getD tgt.toNat out.size < out.size))))) := by
  unfold verifyDeadElim0 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, ho⟩, hle⟩, hpm⟩, hlive⟩, hpm0⟩, _⟩, _⟩, hall⟩ := h
  refine ⟨hn, ho, hle, hpm, hlive, hpm0, fun k hk => ?_⟩
  have hk1 := (allBelow_iff s0.size _).mp hall k hk
  by_cases hj : pcMap.getD k out.size < out.size
  · simp only [hj, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk1
    refine ⟨hj, ?_⟩
    by_cases hprev :
        k > 0 ∧ isValidSelfJs8At s0 out (computeTargets 0 s0) liveIn pcMap (k - 1) = true
    · exact Or.inl (by simp [hprev.1, hprev.2])
    · simp only [hprev, ↓reduceIte] at hk1
      cases hcur : isValidSelfJs8At s0 out (computeTargets 0 s0) liveIn pcMap k with
      | true => exact Or.inr (Or.inl rfl)
      | false =>
        simp only [hcur, Bool.false_eq_true, ↓reduceIte] at hk1
        refine Or.inr (Or.inr ⟨rfl, ?_⟩)
        rw [show s0[k]! = s0[k] by simp [getElem!_pos, hk]] at hk1
        have hsplit : ∀ {P : Prop} [Decidable P] {b : Bool},
            (if P then true else b) = true → P ∨ b = true :=
          fun {P} [_] {_} h => if hp : P then Or.inl hp else Or.inr (by simpa [hp] using h)
        rcases hsplit hk1 with hdropped | hk1
        · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdropped
          rcases hdropped with hpure | ⟨hk2, hpairM⟩
          · cases hep : isElimPure s0[k] with
            | none => rw [hep] at hpure; cases hpure
            | some d =>
              rw [hep] at hpure
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpure
              exact Or.inl ⟨d, rfl, hpure.1.1, hpure.1.2, hpure.2⟩
          · have hk1_lt : k + 1 < s0.size := Nat.lt_trans (Nat.lt_succ_self _) hk2
            rw [array_getD_lt s0 .trap hk1_lt] at hpairM
            cases hpair : isSelfTruncStorePair s0[k] (s0[k + 1]'hk1_lt) with
            | none => rw [hpair] at hpairM; cases hpairM
            | some d =>
              rw [hpair] at hpairM
              simp only [Bool.and_eq_true, beq_iff_eq] at hpairM
              exact Or.inr (Or.inl ⟨hk2, d, hpair, hpairM.1, hpairM.2⟩)
        · simp only [Bool.and_eq_true, beq_iff_eq] at hk1
          refine Or.inr (Or.inr ⟨hk1.1.1, fun hnt => ?_, fun tgt htgt => ?_⟩)
          · have hfo := hk1.1.2
            simp only [hnt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
              decide_eq_true_eq, beq_iff_eq] at hfo
            exact ⟨hfo.1.1, hfo.1.2, hfo.2⟩
          · have hto := hk1.2; rw [htgt] at hto
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hto; exact hto
  · simp only [hj, decide_false, Bool.not_false, ↓reduceIte] at hk1
    cases hk1

private theorem checkFnLive_at {fns : Array FnInfo} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} (h : checkFnLive fns fn slice liveIn = true)
    {k : Nat} (hk : k < slice.size) :
    (liveIn.getD k #[]).size = fn.numSlots.toNat ∧
    forEachUse fns fn slice[k] (fun u => (liveIn.getD k #[]).getD u false) = true ∧
    ∀ s ∈ instrSuccs fn.entry.toNat slice.size k slice[k],
      s < slice.size ∧ (liveIn.getD s #[]).size = fn.numSlots.toNat ∧
      ∀ v, v < fn.numSlots.toNat → (liveIn.getD s #[]).getD v false = true →
        isDefSlot fns slice[k] v = false → (liveIn.getD k #[]).getD v false = true := by
  unfold checkFnLive at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hci := (allBelow_iff slice.size _).mp h.2 k hk
  unfold checkInstLive at hci
  rw [array_getD_lt slice .trap hk] at hci
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hci
  refine ⟨hci.1.1, hci.1.2, fun s hs => ?_⟩
  have hsucc := hci.2 s hs
  simp only [decide_eq_true_eq] at hsucc
  have hcis := (allBelow_iff slice.size _).mp h.2 s hsucc.1
  unfold checkInstLive at hcis
  simp only [Bool.and_eq_true, beq_iff_eq] at hcis
  refine ⟨hsucc.1, hcis.1.1, fun v hv hls hnd => ?_⟩
  have hallv := (allBelow_iff fn.numSlots.toNat _).mp hsucc.2 v hv
  simp only [hls, hnd] at hallv
  exact hallv

/-- Simulation stack relation between `P0 = packSlicesZero ... (initSlices0 P)` and
`P' = packSlicesZero ... slices0`. -/
private inductive ElimStackRel (P : Prog) (s0s outs : Array (Array Instr)) :
    Nat → List AVM.SavedFrame → List AVM.SavedFrame → Prop where
  | nil (rc : Nat) : ElimStackRel P s0s outs rc [] []
  | cons {rc : Nat} {sf sf' : AVM.SavedFrame} {rest rest' : List AVM.SavedFrame}
      (cIdx : Nat) (hcIdx : cIdx < P.fns.size)
      (rk rj : Nat) (hrk : rk < (s0s.getD cIdx #[]).size) (hrj : rj < (outs.getD cIdx #[]).size)
      (hpc : sf.pc = prefixSliceSum s0s cIdx + rk)
      (hpc' : sf'.pc = prefixSliceSum outs cIdx + rj)
      (hrc : sf.retCount = P.fns[cIdx].retCount.toNat)
      (hrc' : sf'.retCount = P.fns[cIdx].retCount.toNat)
      (hrb : sf'.retBase = sf.retBase)
      (hrb_le : sf.retBase.toNat + rc ≤ P.fns[cIdx].numSlots.toNat)
      (hwr : ∀ res : List UInt64, res.length = rc →
        ElimSliceAgree P.fns P.fns[cIdx] (s0s.getD cIdx #[]) (outs.getD cIdx #[]) rk rj
          (AVM.writeSlice sf.frame sf.retBase.toNat res)
          (AVM.writeSlice sf'.frame sf'.retBase.toNat res))
      (hrest : ElimStackRel P s0s outs sf.retCount rest rest') :
      ElimStackRel P s0s outs rc (sf :: rest) (sf' :: rest')

/-- Simulation state relation between `P0` and `P'`. -/
private structure ElimStateRel (P : Prog) (s0s outs : Array (Array Instr))
    (s s' : AVM.State) where
  idx : Nat
  hidx : idx < P.fns.size
  k : Nat
  j : Nat
  hk : k < (s0s.getD idx #[]).size
  hj : j < (outs.getD idx #[]).size
  hpc : s.pc = prefixSliceSum s0s idx + k
  hpc' : s'.pc = prefixSliceSum outs idx + j
  hrc : s.retCount = P.fns[idx].retCount.toNat
  hrc' : s'.retCount = P.fns[idx].retCount.toNat
  hmem : s'.mem = s.mem
  hag : ElimSliceAgree P.fns P.fns[idx] (s0s.getD idx #[]) (outs.getD idx #[]) k j s.frame s'.frame
  hstk : ElimStackRel P s0s outs s.retCount s.stk s'.stk

private theorem elimSliceAgree_init {fns : Array FnInfo} {fn : FnInfo} {s0 out : Array Instr}
    (hrel : ElimFnRel fns fn s0 out) {f : List UInt64} (hlen : f.length = fn.numSlots.toNat) :
    ElimSliceAgree fns fn s0 out 0 0 f f := by
  rcases hrel with rfl | ⟨liveIn, pcMap, hv⟩
  · exact Or.inl ⟨rfl, rfl, rfl, hlen⟩
  · have ⟨hn, ho, _, _, hlive, hpm0, _⟩ := verifyDeadElim0_spec hv
    have hpm0' : pcMap.getD 0 out.size = 0 := by
      rw [array_getD_lt _ out.size (by have := (verifyDeadElim0_spec hv).2.2.2.1; omega)]
      rw [array_getD_lt _ 1 (by have := (verifyDeadElim0_spec hv).2.2.2.1; omega)] at hpm0
      exact hpm0
    have ⟨hr0, _, _⟩ := checkFnLive_at hlive hn
    exact Or.inr ⟨liveIn, pcMap, hv, hpm0'.symm, by omega, rfl, ⟨hlen, hlen, hr0, fun _ _ _ => rfl⟩⟩

/-- Map any branch/jump target in `d : Descr` through `f : UInt32 → UInt32`. -/
private abbrev descrMapTgt (f : UInt32 → UInt32) : Descr → Descr := amodeDescrMapTgt f

private theorem descrMapTgt_zero_id (d : Descr) :
    descrMapTgt (fun tgt => UInt32.ofNat (0 + tgt.toNat)) d = d := by
  cases d with
  | br oc tgt => exact congrArg (Descr.br oc) (by simp only [Nat.zero_add, UInt32.ofNat_toNat])
  | brc p a b tgt =>
    exact congrArg (Descr.brc p a b) (by simp only [Nat.zero_add, UInt32.ofNat_toNat])
  | brcI p a imm tgt =>
    exact congrArg (Descr.brcI p a imm) (by simp only [Nat.zero_add, UInt32.ofNat_toNat])
  | brv p b i tgt =>
    exact congrArg (Descr.brv p b i) (by simp only [Nat.zero_add, UInt32.ofNat_toNat])
  | incbr i lim tgt =>
    exact congrArg (Descr.incbr i lim) (by simp only [Nat.zero_add, UInt32.ofNat_toNat])
  | _ => rfl

private theorem descrMapTgt_eq_of_tgt {d : Descr} {tgt : UInt32}
    (ht : descrTgt? d = some tgt) {f g : UInt32 → UInt32} (hfg : f tgt = g tgt) :
    descrMapTgt f d = descrMapTgt g d := by
  cases d <;> cases ht
  · exact congrArg (Descr.br _) hfg
  · exact congrArg (Descr.brc _ _ _) hfg
  · exact congrArg (Descr.brcI _ _ _) hfg
  · exact congrArg (Descr.brv _ _ _) hfg
  · exact congrArg (Descr.incbr _ _) hfg

private theorem descrTgt?_descrRemap0 {d : Descr} {pcMap : Array Nat} {tgt : UInt32}
    (ht : descrTgt? (descrRemap pcMap 0 0 d) = some tgt) :
    ∃ tgt0, descrTgt? d = some tgt0 ∧ tgt = UInt32.ofNat (pcMap.getD tgt0.toNat 0) := by
  cases d <;> cases ht <;> exact ⟨_, rfl, by simp⟩

private theorem descrMapTgt_descrRemap0 (d : Descr) (pcMap : Array Nat) (e' : Nat)
    (ht_ok : ∀ tgt, descrTgt? d = some tgt → pcMap.getD tgt.toNat 0 < 2 ^ 32) :
    descrMapTgt (fun tgt => UInt32.ofNat (e' + tgt.toNat)) (descrRemap pcMap 0 0 d) =
      descrMapTgt (fun tgt => UInt32.ofNat (e' + pcMap.getD tgt.toNat 0)) d := by
  have harg : ∀ tgt, descrTgt? d = some tgt →
      UInt32.ofNat (e' + (UInt32.ofNat (0 + pcMap.getD (tgt.toNat - 0) 0)).toNat) =
        UInt32.ofNat (e' + pcMap.getD tgt.toNat 0) := fun tgt ht => by
    have h1 := ht_ok tgt ht
    rw [Nat.sub_zero, Nat.zero_add, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h1]
  cases d with
  | br oc tgt => exact congrArg (Descr.br oc) (harg tgt rfl)
  | brc p a b tgt => exact congrArg (Descr.brc p a b) (harg tgt rfl)
  | brcI p a imm tgt => exact congrArg (Descr.brcI p a imm) (harg tgt rfl)
  | brv p b i tgt => exact congrArg (Descr.brv p b i) (harg tgt rfl)
  | incbr i lim tgt => exact congrArg (Descr.incbr i lim) (harg tgt rfl)
  | _ => rfl

private theorem ins_jmpSetTgt_descr {ins : Instr} {t0 t1 : UInt32}
    (ht : instrTgt? ins = some t0) :
    (jmpSetTgt ins t1).sem = descrMapTgt (fun _ => t1) ins.sem := by
  cases ins <;> cases ht <;> rfl

private theorem ins_descrMapTgt_id {ins : Instr} (hnone : instrTgt? ins = none)
    (f : UInt32 → UInt32) :
    descrMapTgt f ins.sem = ins.sem := by
  cases ins <;> first | rfl | cases hnone

private theorem ins_remapFnSlice0_descr {sl : Array Instr} {k e : Nat} (hk : k < sl.size)
    (ht_lt : ∀ tgt, instrTgt? sl[k] = some tgt → tgt.toNat < sl.size) :
    ((remapFnSlice sl 0 e)[k]'(by rw [remapFnSlice_size]; exact hk)).sem =
      descrMapTgt (fun tgt => UInt32.ofNat (e + tgt.toNat)) sl[k].sem := by
  unfold remapFnSlice
  by_cases he : (0 == e) = true
  · have he0 : e = 0 := (beq_iff_eq.mp he).symm
    subst he0
    simp only [beq_self_eq_true, ↓reduceIte]
    exact (descrMapTgt_zero_id _).symm
  · simp only [he, Bool.false_eq_true, ↓reduceIte, Array.getElem_map]
    cases ht : instrTgt? sl[k] with
    | none =>
      unfold jmpTgtLocal?; rw [ht]
      exact (ins_descrMapTgt_id ht _).symm
    | some tgt =>
      have hlt := ht_lt tgt ht
      have hjl : jmpTgtLocal? 0 sl.size sl[k] = some tgt.toNat := by
        unfold jmpTgtLocal?; rw [ht]; dsimp only
        rw [Nat.sub_zero]
        simp only [Nat.zero_le, decide_true, Bool.true_and, hlt, ↓reduceIte]
      rw [hjl]
      dsimp only
      rw [ins_jmpSetTgt_descr ht]
      exact descrMapTgt_eq_of_tgt (ins_tgt_descr _ ▸ ht) rfl

private theorem ins_remapInstr_remapFnSlice_descr {out : Array Instr} {pcMap : Array Nat}
    {ins : Instr} {j e' : Nat} (hj : j < out.size) (hout_lt : out.size < 2 ^ 32)
    (houtj : out[j] = remapInstr pcMap 0 0 ins)
    (ht_ok : ∀ tgt, instrTgt? ins = some tgt → pcMap.getD tgt.toNat 0 < out.size) :
    ((remapFnSlice out 0 e')[j]'(by rw [remapFnSlice_size]; exact hj)).sem =
      descrMapTgt (fun tgt => UInt32.ofNat (e' + pcMap.getD tgt.toNat 0)) ins.sem := by
  have hlt_out : ∀ tgt, instrTgt? out[j] = some tgt → tgt.toNat < out.size := by
    intro tgt ht
    rw [houtj, ins_tgt_descr, ins_remap_descr] at ht
    obtain ⟨tgt0, ht0, rfl⟩ := descrTgt?_descrRemap0 ht
    have h0 := ht_ok tgt0 (ins_tgt_descr _ ▸ ht0)
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact h0
  rw [ins_remapFnSlice0_descr hj hlt_out, houtj, ins_remap_descr]
  exact descrMapTgt_descrRemap0 ins.sem pcMap e' fun tgt ht =>
    Nat.lt_trans (ht_ok tgt (ins_tgt_descr _ ▸ ht)) hout_lt

private def DStepCallBody (P0 P' : Prog) (ns : Nat) (s s' s1 s1' : AVM.State)
    (hfns0 : P0.fns.size = P'.fns.size) (fnIdx : UInt32) (rb : Slot)
    (hc : fnIdx.toNat < P0.fns.size) : Prop :=
  s1.pc = P0.fns[fnIdx.toNat].entry.toNat ∧
  s1'.pc = (P'.fns[fnIdx.toNat]'(hfns0 ▸ hc)).entry.toNat ∧
  s1.retCount = P0.fns[fnIdx.toNat].retCount.toNat ∧
  s1'.retCount = (P'.fns[fnIdx.toNat]'(hfns0 ▸ hc)).retCount.toNat ∧
  s1'.frame = s1.frame ∧
  s1.frame.length = P0.fns[fnIdx.toNat].numSlots.toNat ∧
  s1.stk = ({ pc := s.pc + 1, frame := s.frame, retBase := rb,
              retCount := s.retCount } : AVM.SavedFrame) :: s.stk ∧
  s1'.stk = ({ pc := s'.pc + 1, frame := s'.frame, retBase := rb,
               retCount := s'.retCount } : AVM.SavedFrame) :: s'.stk ∧
  rb.toNat + P0.fns[fnIdx.toNat].retCount.toNat ≤ ns

private def DStepSimBody (P0 P' : Prog) (ns : Nat) (row : Array Bool)
    (f0 f1 : UInt32 → UInt32) (s s' s1 s1' : AVM.State)
    (hfns0 : P0.fns.size = P'.fns.size) : Descr → Prop
  | .call fnIdx _ rb =>
    ∃ (hc : fnIdx.toNat < P0.fns.size), DStepCallBody P0 P' ns s s' s1 s1' hfns0 fnIdx rb hc
  | .callTable _ _ _ rb _ retCount =>
    ∃ (fnIdx : UInt32) (hc : fnIdx.toNat < P0.fns.size),
      P0.fns[fnIdx.toNat].retCount = retCount ∧
      DStepCallBody P0 P' ns s s' s1 s1' hfns0 fnIdx rb hc
  | .ret _ =>
    ∃ (sf sf' : AVM.SavedFrame) (rs : List UInt64),
      s.stk = sf :: s1.stk ∧ s'.stk = sf' :: s1'.stk ∧
      rs.length = s.retCount ∧
      s1.pc = sf.pc ∧ s1'.pc = sf'.pc ∧
      s1.retCount = sf.retCount ∧ s1'.retCount = sf'.retCount ∧
      s1.frame = AVM.writeSlice sf.frame sf.retBase.toNat rs ∧
      s1'.frame = AVM.writeSlice sf'.frame sf'.retBase.toNat rs
  | d =>
    s1.stk = s.stk ∧ s1'.stk = s'.stk ∧ s1.retCount = s.retCount ∧ s1'.retCount = s'.retCount ∧
    ((s1.pc = s.pc + 1 ∧ s1'.pc = s'.pc + 1) ∨
     (∃ tgt, descrTgt? d = some tgt ∧ s1.pc = (f0 tgt).toNat ∧ s1'.pc = (f1 tgt).toNat)) ∧
    (s1.frame.length = ns ∧ s1'.frame.length = ns ∧
     ∀ (row' : Array Bool), row'.size = ns →
       (∀ v, v < ns → row'.getD v false = true →
         descrDef P0.fns d v = false → row.getD v false = true) →
       FrameAgree ns row' s1.frame s1'.frame)

private theorem dstep_fall_set1 {P0 P' : Prog} {ns : Nat} {row : Array Bool}
    {f0 f1 : UInt32 → UInt32} {s s' : AVM.State} {d : Descr}
    {hfns0 : P0.fns.size = P'.fns.size}
    (hcall : ∀ fn ab rb, d ≠ .call fn ab rb) (hret : ∀ r, d ≠ .ret r)
    {dst : Slot} (hdst : dst.toNat < ns) (v : UInt64)
    (hfa : FrameAgree ns row s.frame s'.frame) (hmem : s'.mem = s.mem)
    (hdef : ∀ u, u ≠ dst.toNat → descrDef P0.fns d u = false)
    (hct : ∀ t i a r ar rc, d ≠ .callTable t i a r ar rc := by intro _ _ _ _ _ _ h; cases h) :
    let s1 := { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst v }
    let s1' := { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame dst v }
    s1'.mem = s1.mem ∧ DStepSimBody P0 P' ns row f0 f1 s s' s1 s1' hfns0 d := by
  cases d with
  | call fn ab rb => exact absurd rfl (hcall fn ab rb)
  | callTable t i a r ar rc => exact absurd rfl (hct t i a r ar rc)
  | ret r => exact absurd rfl (hret r)
  | _ =>
    exact ⟨hmem, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩,
      by simpa [AVM.frameSet] using hfa.f_len, by simpa [AVM.frameSet] using hfa.f'_len,
      fun row' hr' hstep => frameAgree_set_both hfa hr' hdst v fun u hu hru hne =>
        hstep u hu hru (hdef u hne)⟩

private theorem dstep_fall_set2 {P0 P' : Prog} {ns : Nat} {row : Array Bool}
    {f0 f1 : UInt32 → UInt32} {s s' : AVM.State} {d : Descr}
    {hfns0 : P0.fns.size = P'.fns.size}
    (hcall : ∀ fn ab rb, d ≠ .call fn ab rb) (hret : ∀ r, d ≠ .ret r)
    {d0 d1 : Slot} (hd0 : d0.toNat < ns) (hd1 : d1.toNat < ns) (r0 r1 : UInt64)
    (hfa : FrameAgree ns row s.frame s'.frame) (hmem : s'.mem = s.mem)
    (hdef : ∀ u, u ≠ d0.toNat → u ≠ d1.toNat → descrDef P0.fns d u = false)
    (hct : ∀ t i a r ar rc, d ≠ .callTable t i a r ar rc := by intro _ _ _ _ _ _ h; cases h) :
    let f2 := AVM.frameSet (AVM.frameSet s.frame d0 r0) d1 r1
    let f2' := AVM.frameSet (AVM.frameSet s'.frame d0 r0) d1 r1
    let s1 := { s with pc := s.pc + 1, frame := f2 }
    let s1' := { s' with pc := s'.pc + 1, frame := f2' }
    s1'.mem = s1.mem ∧ DStepSimBody P0 P' ns row f0 f1 s s' s1 s1' hfns0 d := by
  cases d with
  | call fn ab rb => exact absurd rfl (hcall fn ab rb)
  | callTable t i a r ar rc => exact absurd rfl (hct t i a r ar rc)
  | ret r => exact absurd rfl (hret r)
  | _ =>
    refine ⟨hmem, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩,
      by simpa [AVM.frameSet] using hfa.f_len, by simpa [AVM.frameSet] using hfa.f'_len,
      fun row' hr' hstep => ?_⟩
    let mid : Array Bool :=
      Array.ofFn (n := ns) fun u => row.getD u.1 false || decide (u.1 = d0.toNat)
    have hmid_sz : mid.size = ns := by simp [mid]
    have hmid_get : ∀ u, u < ns →
        mid.getD u false = (row.getD u false || decide (u = d0.toNat)) := by
      intro u hu; rw [array_getD_lt _ false (by omega)]; simp [mid]
    have hfa1 : FrameAgree ns mid (AVM.frameSet s.frame d0 r0) (AVM.frameSet s'.frame d0 r0) :=
      frameAgree_set_both hfa hmid_sz hd0 r0 fun u hu hm hne => by
        rw [hmid_get u hu] at hm; simpa [hne] using hm
    exact frameAgree_set_both hfa1 hr' hd1 r1 fun u hu hru hne1 => by
      rw [hmid_get u hu]
      by_cases h0 : u = d0.toNat
      · simp [h0]
      · simp [hstep u hu hru (hdef u h0 hne1)]

private theorem dstep_fall_mem {P0 P' : Prog} {ns : Nat} {row : Array Bool}
    {f0 f1 : UInt32 → UInt32} {s s' : AVM.State} {d : Descr}
    {hfns0 : P0.fns.size = P'.fns.size}
    (hcall : ∀ fn ab rb, d ≠ .call fn ab rb) (hret : ∀ r, d ≠ .ret r)
    (m1 : Mem 64) (hfa : FrameAgree ns row s.frame s'.frame)
    (hdef : ∀ u, descrDef P0.fns d u = false)
    (hct : ∀ t i a r ar rc, d ≠ .callTable t i a r ar rc := by intro _ _ _ _ _ _ h; cases h) :
    let s1 := { s with pc := s.pc + 1, mem := m1 }
    let s1' := { s' with pc := s'.pc + 1, mem := m1 }
    s1'.mem = s1.mem ∧ DStepSimBody P0 P' ns row f0 f1 s s' s1 s1' hfns0 d := by
  cases d with
  | call fn ab rb => exact absurd rfl (hcall fn ab rb)
  | callTable t i a r ar rc => exact absurd rfl (hct t i a r ar rc)
  | ret r => exact absurd rfl (hret r)
  | _ =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, hfa.f_len, hfa.f'_len,
      fun row' hr' hstep => frameAgree_mono hfa hr' fun u hu hru => hstep u hu hru (hdef u)⟩

private theorem dstep_br_cond {P0 P' : Prog} {ns : Nat} {row : Array Bool}
    {f0 f1 : UInt32 → UInt32} {s s' : AVM.State} {d : Descr}
    {hfns0 : P0.fns.size = P'.fns.size}
    (hcall : ∀ fn ab rb, d ≠ .call fn ab rb) (hret : ∀ r, d ≠ .ret r)
    {tgt : UInt32} (htgt : descrTgt? d = some tgt) (cond : Bool)
    (hfa : FrameAgree ns row s.frame s'.frame) (hmem : s'.mem = s.mem)
    (hdef : ∀ u, descrDef P0.fns d u = false)
    (hct : ∀ t i a r ar rc, d ≠ .callTable t i a r ar rc := by intro _ _ _ _ _ _ h; cases h) :
    let s1 := { s with pc := if cond then (f0 tgt).toNat else s.pc + 1 }
    let s1' := { s' with pc := if cond then (f1 tgt).toNat else s'.pc + 1 }
    s1'.mem = s1.mem ∧ DStepSimBody P0 P' ns row f0 f1 s s' s1 s1' hfns0 d := by
  cases d with
  | call fn ab rb => exact absurd rfl (hcall fn ab rb)
  | callTable t i a r ar rc => exact absurd rfl (hct t i a r ar rc)
  | ret r => exact absurd rfl (hret r)
  | _ =>
    refine ⟨hmem, rfl, rfl, rfl, rfl, ?_, hfa.f_len, hfa.f'_len,
      fun row' hr' hstep => frameAgree_mono hfa hr' fun u hu hru => hstep u hu hru (hdef u)⟩
    cases cond
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨tgt, htgt, rfl, rfl⟩

private theorem dstep_descr_sim_pure {P0 P' : Prog} {ns rc : Nat} {row : Array Bool}
    {s s' : AVM.State} {d : Descr} {f0 f1 : UInt32 → UInt32}
    (hfns0 : P0.fns.size = P'.fns.size)
    (hdwf : descrWf P0.fns
      ({ entry := 0, codeLen := 1, arity := 0,
         retCount := UInt16.ofNat rc, numSlots := UInt16.ofNat ns } : FnInfo) d = true)
    (hns_u16 : (UInt16.ofNat ns).toNat = ns)
    (hduse : descrUse P0.fns
      ({ entry := 0, codeLen := 1, arity := 0,
         retCount := UInt16.ofNat rc, numSlots := UInt16.ofNat ns } : FnInfo) d
      (fun u => row.getD u false) = true)
    (hfa : FrameAgree ns row s.frame s'.frame) (hmem : s'.mem = s.mem)
    (hpure : match d with
      | .const .. | .un .. | .bin .. | .binI .. | .binTrap ..
      | .tern .. | .bin2 .. | .tern2 .. => True
      | _ => False) :
    match AVM.dstep P0 (descrMapTgt f0 d) s, AVM.dstep P' (descrMapTgt f1 d) s' with
    | .done rs1 m1, .done rs2 m2 => rs2 = rs1 ∧ m2 = m1
    | .trap, .trap => True
    | .next s1, .next s1' =>
      s1'.mem = s1.mem ∧ DStepSimBody P0 P' ns row f0 f1 s s' s1 s1' hfns0 d
    | _, _ => False := by
  have hget : ∀ (sl : Slot), sl.toNat < ns → row.getD sl.toNat false = true →
      AVM.frameGet s.frame sl = AVM.frameGet s'.frame sl :=
    fun sl hsl hl => frameAgree_get hfa hsl hl
  cases d with
  | un op dst a =>
    dsimp only [descrWf, descrUse] at hdwf hduse
    simp only [hns_u16, Bool.and_eq_true, decide_eq_true_eq] at hdwf hduse
    dsimp only [AVM.dstep]
    rw [hget a hdwf.2 hduse]
    exact dstep_fall_set1 (fun _ _ _ h => by cases h) (fun _ h => by cases h)
      hdwf.1 _ hfa hmem fun u hne => by dsimp only [descrDef]; exact beq_false_of_ne hne
  | binI op dst a imm =>
    dsimp only [descrWf, descrUse] at hdwf hduse
    simp only [hns_u16, Bool.and_eq_true, decide_eq_true_eq] at hdwf hduse
    dsimp only [AVM.dstep]
    rw [hget a hdwf.2 hduse]
    exact dstep_fall_set1 (fun _ _ _ h => by cases h) (fun _ h => by cases h)
      hdwf.1 _ hfa hmem fun u hne => by dsimp only [descrDef]; exact beq_false_of_ne hne
  | bin op dst a b =>
    dsimp only [descrWf, descrUse] at hdwf hduse
    simp only [hns_u16, Bool.and_eq_true, decide_eq_true_eq] at hdwf hduse
    dsimp only [AVM.dstep]
    rw [hget a hdwf.1.2 hduse.1, hget b hdwf.2 hduse.2]
    exact dstep_fall_set1 (fun _ _ _ h => by cases h) (fun _ h => by cases h)
      hdwf.1.1 _ hfa hmem fun u hne => by dsimp only [descrDef]; exact beq_false_of_ne hne
  | tern op dst c a b =>
    dsimp only [descrWf, descrUse] at hdwf hduse
    simp only [hns_u16, Bool.and_eq_true, decide_eq_true_eq] at hdwf hduse
    dsimp only [AVM.dstep]
    rw [hget c hdwf.1.1.2 hduse.1.1, hget a hdwf.1.2 hduse.1.2, hget b hdwf.2 hduse.2]
    exact dstep_fall_set1 (fun _ _ _ h => by cases h) (fun _ h => by cases h)
      hdwf.1.1.1 _ hfa hmem fun u hne => by dsimp only [descrDef]; exact beq_false_of_ne hne
  | const dst v =>
    dsimp only [descrWf] at hdwf
    simp only [hns_u16, decide_eq_true_eq] at hdwf
    dsimp only [AVM.dstep]
    exact dstep_fall_set1 (fun _ _ _ h => by cases h) (fun _ h => by cases h)
      hdwf v hfa hmem fun u hne => by dsimp only [descrDef]; exact beq_false_of_ne hne
  | bin2 op d0 d1 a b =>
    dsimp only [descrWf, descrUse] at hdwf hduse
    simp only [hns_u16, Bool.and_eq_true, decide_eq_true_eq] at hdwf hduse
    dsimp only [AVM.dstep]
    rw [hget a hdwf.1.2 hduse.1, hget b hdwf.2 hduse.2]
    exact dstep_fall_set2 (fun _ _ _ h => by cases h) (fun _ h => by cases h)
      hdwf.1.1.1 hdwf.1.1.2 _ _ hfa hmem fun u h0 h1 => by
        dsimp only [descrDef]; simp [beq_false_of_ne h0, beq_false_of_ne h1]
  | tern2 op d0 d1 a b c =>
    dsimp only [descrWf, descrUse] at hdwf hduse
    simp only [hns_u16, Bool.and_eq_true, decide_eq_true_eq] at hdwf hduse
    dsimp only [AVM.dstep]
    rw [hget a hdwf.1.1.2 hduse.1.1, hget b hdwf.1.2 hduse.1.2, hget c hdwf.2 hduse.2]
    exact dstep_fall_set2 (fun _ _ _ h => by cases h) (fun _ h => by cases h)
      hdwf.1.1.1.1 hdwf.1.1.1.2 _ _ hfa hmem fun u h0 h1 => by
        dsimp only [descrDef]; simp [beq_false_of_ne h0, beq_false_of_ne h1]
  | binTrap op dst a b =>
    dsimp only [descrWf, descrUse] at hdwf hduse
    simp only [hns_u16, Bool.and_eq_true, decide_eq_true_eq] at hdwf hduse
    dsimp only [AVM.dstep]
    rw [hget a hdwf.1.2 hduse.1, hget b hdwf.2 hduse.2]
    cases op (AVM.frameGet s'.frame a) (AVM.frameGet s'.frame b) with
    | none => trivial
    | some v =>
      exact dstep_fall_set1 (fun _ _ _ h => by cases h) (fun _ h => by cases h)
        hdwf.1.1 v hfa hmem fun u hne => by dsimp only [descrDef]; exact beq_false_of_ne hne
  | _ => exact False.elim hpure

private theorem dstep_descr_sim_mem {P0 P' : Prog} {ns rc : Nat} {row : Array Bool}
    {s s' : AVM.State} {d : Descr} {f0 f1 : UInt32 → UInt32}
    (hfns0 : P0.fns.size = P'.fns.size)
    (hdwf : descrWf P0.fns
      ({ entry := 0, codeLen := 1, arity := 0,
         retCount := UInt16.ofNat rc, numSlots := UInt16.ofNat ns } : FnInfo) d = true)
    (hns_u16 : (UInt16.ofNat ns).toNat = ns)
    (hduse : descrUse P0.fns
      ({ entry := 0, codeLen := 1, arity := 0,
         retCount := UInt16.ofNat rc, numSlots := UInt16.ofNat ns } : FnInfo) d
      (fun u => row.getD u false) = true)
    (hfa : FrameAgree ns row s.frame s'.frame) (hmem : s'.mem = s.mem)
    (hmemOp : match d with
      | .ld .. | .ldx .. | .ldd .. | .st .. | .stx .. | .std .. => True
      | _ => False) :
    match AVM.dstep P0 (descrMapTgt f0 d) s, AVM.dstep P' (descrMapTgt f1 d) s' with
    | .done rs1 m1, .done rs2 m2 => rs2 = rs1 ∧ m2 = m1
    | .trap, .trap => True
    | .next s1, .next s1' =>
      s1'.mem = s1.mem ∧ DStepSimBody P0 P' ns row f0 f1 s s' s1 s1' hfns0 d
    | _, _ => False := by
  have hget : ∀ (sl : Slot), sl.toNat < ns → row.getD sl.toNat false = true →
      AVM.frameGet s.frame sl = AVM.frameGet s'.frame sl :=
    fun sl hsl hl => frameAgree_get hfa hsl hl
  cases d with
  | ld k isB dst a m =>
    dsimp only [descrWf, descrUse] at hdwf hduse
    simp only [hns_u16, Bool.and_eq_true, decide_eq_true_eq] at hdwf hduse
    dsimp only [AVM.dstep]
    have hml : AVM.memLoad s'.mem k isB (AVM.frameGet s'.frame a) m =
        AVM.memLoad s.mem k isB (AVM.frameGet s'.frame a) m := by rw [hmem]
    rw [hget a hdwf.2 hduse, hml]
    cases AVM.memLoad s.mem k isB (AVM.frameGet s'.frame a) m with
    | none => trivial
    | some v =>
      dsimp only
      exact dstep_fall_set1 (fun _ _ _ h => by cases h) (fun _ h => by cases h)
        hdwf.1 v hfa hmem fun u hne => by dsimp only [descrDef]; exact beq_false_of_ne hne
  | ldx k sh dst b i disp m =>
    dsimp only [descrWf, descrUse] at hdwf hduse
    simp only [hns_u16, Bool.and_eq_true, decide_eq_true_eq] at hdwf hduse
    dsimp only [AVM.dstep]
    have hml : AVM.memLoad s'.mem k false
        (AVM.frameGet s'.frame b + (AVM.frameGet s'.frame i <<< sh) + disp) m =
        AVM.memLoad s.mem k false
          (AVM.frameGet s'.frame b + (AVM.frameGet s'.frame i <<< sh) + disp) m := by rw [hmem]
    rw [hget b hdwf.1.2 hduse.1, hget i hdwf.2 hduse.2, hml]
    cases AVM.memLoad s.mem k false
        (AVM.frameGet s'.frame b + (AVM.frameGet s'.frame i <<< sh) + disp) m with
    | none => trivial
    | some v =>
      dsimp only
      exact dstep_fall_set1 (fun _ _ _ h => by cases h) (fun _ h => by cases h)
        hdwf.1.1 v hfa hmem fun u hne => by dsimp only [descrDef]; exact beq_false_of_ne hne
  | ldd k dst b disp m =>
    dsimp only [descrWf, descrUse] at hdwf hduse
    simp only [hns_u16, Bool.and_eq_true, decide_eq_true_eq] at hdwf hduse
    dsimp only [AVM.dstep]
    have hml : AVM.memLoad s'.mem k false (AVM.frameGet s'.frame b + disp) m =
        AVM.memLoad s.mem k false (AVM.frameGet s'.frame b + disp) m := by rw [hmem]
    rw [hget b hdwf.2 hduse, hml]
    cases AVM.memLoad s.mem k false (AVM.frameGet s'.frame b + disp) m with
    | none => trivial
    | some v =>
      dsimp only
      exact dstep_fall_set1 (fun _ _ _ h => by cases h) (fun _ h => by cases h)
        hdwf.1 v hfa hmem fun u hne => by dsimp only [descrDef]; exact beq_false_of_ne hne
  | st k v a =>
    dsimp only [descrWf, descrUse] at hdwf hduse
    simp only [hns_u16, Bool.and_eq_true, decide_eq_true_eq] at hdwf hduse
    dsimp only [AVM.dstep]
    rw [hget v hdwf.1 hduse.1, hget a hdwf.2 hduse.2, hmem]
    cases AVM.memStore s.mem k (AVM.frameGet s'.frame a) (AVM.frameGet s'.frame v) with
    | none => trivial
    | some m' =>
      exact dstep_fall_mem (fun _ _ _ h => by cases h) (fun _ h => by cases h) m' hfa fun _ => rfl
  | stx k sh v b i disp =>
    dsimp only [descrWf, descrUse] at hdwf hduse
    simp only [hns_u16, Bool.and_eq_true, decide_eq_true_eq] at hdwf hduse
    dsimp only [AVM.dstep]
    rw [hget v hdwf.1.1 hduse.1.1, hget b hdwf.1.2 hduse.1.2, hget i hdwf.2 hduse.2, hmem]
    cases AVM.memStore s.mem k
        (AVM.frameGet s'.frame b + (AVM.frameGet s'.frame i <<< sh) + disp)
        (AVM.frameGet s'.frame v) with
    | none => trivial
    | some m' =>
      exact dstep_fall_mem (fun _ _ _ h => by cases h) (fun _ h => by cases h) m' hfa fun _ => rfl
  | std k v b disp =>
    dsimp only [descrWf, descrUse] at hdwf hduse
    simp only [hns_u16, Bool.and_eq_true, decide_eq_true_eq] at hdwf hduse
    dsimp only [AVM.dstep]
    rw [hget v hdwf.1 hduse.1, hget b hdwf.2 hduse.2, hmem]
    cases AVM.memStore s.mem k (AVM.frameGet s'.frame b + disp) (AVM.frameGet s'.frame v) with
    | none => trivial
    | some m' =>
      exact dstep_fall_mem (fun _ _ _ h => by cases h) (fun _ h => by cases h) m' hfa fun _ => rfl
  | _ => exact False.elim hmemOp

private theorem dstep_descr_sim_ctrl {P0 P' : Prog} {ns rc : Nat} {row : Array Bool}
    {s s' : AVM.State} {d : Descr} {f0 f1 : UInt32 → UInt32}
    (hfns0 : P0.fns.size = P'.fns.size)
    (hct_eq : P0.callTables = P'.callTables)
    (hfns_sig : ∀ c (hc : c < P0.fns.size),
      P0.fns[c].arity = (P'.fns[c]'(hfns0 ▸ hc)).arity ∧
      P0.fns[c].retCount = (P'.fns[c]'(hfns0 ▸ hc)).retCount ∧
      P0.fns[c].numSlots = (P'.fns[c]'(hfns0 ▸ hc)).numSlots)
    (hfn_wf : ∀ c (hc : c < P0.fns.size), P0.fns[c].arity.toNat ≤ P0.fns[c].numSlots.toNat)
    (hdwf : descrWf P0.fns
      ({ entry := 0, codeLen := 1, arity := 0,
         retCount := UInt16.ofNat rc, numSlots := UInt16.ofNat ns } : FnInfo) d = true)
    (hns_u16 : (UInt16.ofNat ns).toNat = ns) (hrc_u16 : (UInt16.ofNat rc).toNat = rc)
    (hduse : descrUse P0.fns
      ({ entry := 0, codeLen := 1, arity := 0,
         retCount := UInt16.ofNat rc, numSlots := UInt16.ofNat ns } : FnInfo) d
      (fun u => row.getD u false) = true)
    (hfa : FrameAgree ns row s.frame s'.frame)
    (hmem : s'.mem = s.mem) (hrc : s.retCount = rc) (hrc' : s'.retCount = rc)
    (hstk_nil : s.stk = [] ↔ s'.stk = [])
    (hctrl : match d with
      | .br .. | .brc .. | .brcI .. | .brv .. | .incbr ..
      | .call .. | .callTable .. | .ret _ | .trap => True
      | _ => False) :
    match AVM.dstep P0 (descrMapTgt f0 d) s, AVM.dstep P' (descrMapTgt f1 d) s' with
    | .done rs1 m1, .done rs2 m2 => rs2 = rs1 ∧ m2 = m1
    | .trap, .trap => True
    | .next s1, .next s1' =>
      s1'.mem = s1.mem ∧ DStepSimBody P0 P' ns row f0 f1 s s' s1 s1' hfns0 d
    | _, _ => False := by
  have hget : ∀ (sl : Slot), sl.toNat < ns → row.getD sl.toNat false = true →
      AVM.frameGet s.frame sl = AVM.frameGet s'.frame sl :=
    fun sl hsl hl => frameAgree_get hfa hsl hl
  cases d with
  | br oc tgt =>
    cases oc with
    | none =>
      dsimp only [AVM.dstep]
      exact ⟨hmem, rfl, rfl, rfl, rfl, Or.inr ⟨tgt, rfl, rfl, rfl⟩, hfa.f_len, hfa.f'_len,
        fun row' hr' hstep => frameAgree_mono hfa hr' fun u hu hru => hstep u hu hru rfl⟩
    | some c =>
      dsimp only [descrWf, descrUse] at hdwf hduse
      simp only [hns_u16, decide_eq_true_eq] at hdwf
      dsimp only [AVM.dstep]
      rw [hget c hdwf hduse]
      exact dstep_br_cond (fun _ _ _ h => by cases h) (fun _ h => by cases h)
        rfl _ hfa hmem fun _ => rfl
  | brc p a b tgt =>
    dsimp only [descrWf, descrUse] at hdwf hduse
    simp only [hns_u16, Bool.and_eq_true, decide_eq_true_eq] at hdwf hduse
    dsimp only [AVM.dstep]
    rw [hget a hdwf.1 hduse.1, hget b hdwf.2 hduse.2]
    exact dstep_br_cond (fun _ _ _ h => by cases h) (fun _ h => by cases h)
      rfl _ hfa hmem fun _ => rfl
  | brcI p a imm tgt =>
    dsimp only [descrWf, descrUse] at hdwf hduse
    simp only [hns_u16, decide_eq_true_eq] at hdwf
    dsimp only [AVM.dstep]
    rw [hget a hdwf hduse]
    exact dstep_br_cond (fun _ _ _ h => by cases h) (fun _ h => by cases h)
      rfl _ hfa hmem fun _ => rfl
  | brv p b i tgt =>
    dsimp only [descrWf, descrUse] at hdwf hduse
    simp only [hns_u16, Bool.and_eq_true, decide_eq_true_eq] at hdwf hduse
    dsimp only [AVM.dstep]
    have hml : AVM.memLoad s'.mem 1 false (AVM.frameGet s'.frame b + AVM.frameGet s'.frame i) 0xff =
        AVM.memLoad s.mem 1 false (AVM.frameGet s'.frame b + AVM.frameGet s'.frame i) 0xff := by
      rw [hmem]
    rw [hget b hdwf.1 hduse.1, hget i hdwf.2 hduse.2, hml]
    cases AVM.memLoad s.mem 1 false (AVM.frameGet s'.frame b + AVM.frameGet s'.frame i) 0xff with
    | none => trivial
    | some v =>
      dsimp only
      exact dstep_br_cond (fun _ _ _ h => by cases h) (fun _ h => by cases h)
        rfl (p v) hfa hmem fun _ => rfl
  | incbr i lim tgt =>
    dsimp only [descrWf, descrUse] at hdwf hduse
    simp only [hns_u16, Bool.and_eq_true, decide_eq_true_eq] at hdwf hduse
    dsimp only [AVM.dstep]
    rw [hget i hdwf.1 hduse.1]
    have hfl1 : (AVM.frameSet s.frame i (AVM.frameGet s'.frame i + 1)).length = ns := by
      simpa [AVM.frameSet] using hfa.f_len
    have hfl2 : (AVM.frameSet s'.frame i (AVM.frameGet s'.frame i + 1)).length = ns := by
      simpa [AVM.frameSet] using hfa.f'_len
    have hlim_eq : AVM.frameGet (AVM.frameSet s.frame i (AVM.frameGet s'.frame i + 1)) lim =
        AVM.frameGet (AVM.frameSet s'.frame i (AVM.frameGet s'.frame i + 1)) lim := by
      by_cases hli : lim.toNat = i.toNat
      · have hli' : lim = i := UInt16.toNat.inj hli
        subst hli'
        have hl1 : lim.toNat < s.frame.length := hfa.f_len ▸ hdwf.1
        have hl2 : lim.toNat < s'.frame.length := hfa.f'_len ▸ hdwf.1
        simp [AVM.frameGet, AVM.frameSet, hl1, hl2]
      · have hne : i.toNat ≠ lim.toNat := fun h => hli h.symm
        simp only [AVM.frameGet, AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set, hne,
          ↓reduceIte]
        simpa [AVM.frameGet, List.getD_eq_getElem?_getD] using hget lim hdwf.2 hduse.2
    rw [hlim_eq]
    refine ⟨hmem, rfl, rfl, rfl, rfl, ?_, hfl1, hfl2,
      fun row' hr' hstep => frameAgree_set_both hfa hr' hdwf.1 _ fun u hu hru hne =>
        hstep u hu hru (by dsimp only [descrDef]; exact beq_false_of_ne hne)⟩
    by_cases hlt : AVM.frameGet s'.frame i + 1 <
        AVM.frameGet (AVM.frameSet s'.frame i (AVM.frameGet s'.frame i + 1)) lim
    · simp only [hlt, ↓reduceIte]; exact Or.inr ⟨tgt, rfl, rfl, rfl⟩
    · simp only [hlt, ↓reduceIte]
      refine Or.inl ⟨?_, ?_⟩ <;> first | exact trivial | rfl
  | call fnIdx ab rb =>
    dsimp only [descrWf, descrUse, AVM.dstep] at hdwf hduse ⊢
    cases hcf : P0.fns[fnIdx.toNat]? with
    | none => rw [hcf] at hdwf; cases hdwf
    | some callee0 =>
      have hc : fnIdx.toNat < P0.fns.size := (Array.getElem?_eq_some_iff.mp hcf).1
      have hcal0 : P0.fns[fnIdx.toNat]'hc = callee0 := (Array.getElem?_eq_some_iff.mp hcf).2
      have hcf' : P'.fns[fnIdx.toNat]? = some (P'.fns[fnIdx.toNat]'(hfns0 ▸ hc)) :=
        Array.getElem?_eq_getElem (hfns0 ▸ hc)
      rw [hcf] at hdwf hduse
      simp only [hns_u16, Bool.and_eq_true, decide_eq_true_eq] at hdwf
      rw [hcf']
      obtain ⟨har, hrcC, hnsC⟩ := hfns_sig fnIdx.toNat hc
      have hargs : AVM.readSlice s.frame ab.toNat callee0.arity.toNat =
          AVM.readSlice s'.frame ab.toNat callee0.arity.toNat :=
        frameAgree_readSlice hfa ab.toNat callee0.arity.toNat hdwf.1 hduse
      have hinitLen : (AVM.initFrame callee0.numSlots.toNat
          (AVM.readSlice s.frame ab.toNat callee0.arity.toNat)).length =
          callee0.numSlots.toNat := by
        unfold AVM.initFrame
        rw [List.length_append, List.length_take, readSlice_length, List.length_replicate]
        have := hfn_wf fnIdx.toNat hc; rw [hcal0] at this; omega
      refine ⟨hmem, hc, by rw [hcal0], rfl, by rw [hcal0], rfl, ?_, by rw [hcal0]; exact hinitLen,
        rfl, rfl, by rw [hcal0]; exact hdwf.2⟩
      dsimp only; rw [← hnsC, ← har, hcal0, hargs]
  | callTable tblIdx idxSlot ab rb arity retCount =>
    dsimp only [descrWf, descrUse, AVM.dstep] at hdwf hduse ⊢
    simp only [hns_u16, Bool.and_eq_true, decide_eq_true_eq] at hdwf hduse
    rw [hget idxSlot hdwf.1.1 hduse.1, ← hct_eq]
    by_cases hv32 : (AVM.frameGet s'.frame idxSlot).toNat < 2 ^ 32
    · simp only [hv32, ↓reduceIte]
      cases htbl : P0.callTables[tblIdx.toNat]? with
      | none => trivial
      | some tbl =>
        dsimp only
        cases hfnI : tbl[(AVM.frameGet s'.frame idxSlot).toNat]? with
        | none => trivial
        | some fnIdx =>
          dsimp only
          cases hcf : P0.fns[fnIdx.toNat]? with
          | none =>
            have hge : P0.fns.size ≤ fnIdx.toNat :=
              Nat.le_of_not_lt fun hlt => by rw [Array.getElem?_eq_getElem hlt] at hcf; cases hcf
            rw [Array.getElem?_eq_none (hfns0 ▸ hge)]; trivial
          | some callee0 =>
            have hc : fnIdx.toNat < P0.fns.size := (Array.getElem?_eq_some_iff.mp hcf).1
            have hcal0 : P0.fns[fnIdx.toNat]'hc = callee0 := (Array.getElem?_eq_some_iff.mp hcf).2
            rw [Array.getElem?_eq_getElem (hfns0 ▸ hc)]; dsimp only
            obtain ⟨har, hrcC, hnsC⟩ := hfns_sig fnIdx.toNat hc
            rw [← hcal0, ← har, ← hrcC]
            by_cases hsig :
                (P0.fns[fnIdx.toNat].arity == arity &&
                  P0.fns[fnIdx.toNat].retCount == retCount) = true
            · simp only [hsig, ↓reduceIte]
              simp only [Bool.and_eq_true, beq_iff_eq] at hsig
              have hargs : AVM.readSlice s.frame ab.toNat P0.fns[fnIdx.toNat].arity.toNat =
                  AVM.readSlice s'.frame ab.toNat P0.fns[fnIdx.toNat].arity.toNat := by
                rw [hsig.1]; exact frameAgree_readSlice hfa ab.toNat arity.toNat hdwf.1.2 hduse.2
              have hinitLen : (AVM.initFrame P0.fns[fnIdx.toNat].numSlots.toNat
                  (AVM.readSlice s.frame ab.toNat P0.fns[fnIdx.toNat].arity.toNat)).length =
                  P0.fns[fnIdx.toNat].numSlots.toNat := by
                unfold AVM.initFrame
                rw [List.length_append, List.length_take, readSlice_length, List.length_replicate]
                have := hfn_wf fnIdx.toNat hc; omega
              refine ⟨hmem, fnIdx, hc, hsig.2, rfl, rfl, rfl, congrArg UInt16.toNat hrcC, ?_,
                hinitLen, rfl, rfl, by rw [hsig.2]; exact hdwf.2⟩
              dsimp only; rw [← hnsC, hargs]
            · simp only [hsig, Bool.false_eq_true, ↓reduceIte]
    · simp only [hv32, ↓reduceIte]
  | ret resBase =>
    dsimp only [descrWf, descrUse, AVM.dstep] at hdwf hduse ⊢
    simp only [hns_u16, hrc_u16, decide_eq_true_eq] at hdwf hduse
    have hrs : AVM.readSlice s.frame resBase.toNat rc = AVM.readSlice s'.frame resBase.toNat rc :=
      frameAgree_readSlice hfa resBase.toNat rc hdwf hduse
    rw [hrc, hrc', hrs, hmem]
    cases hs : s.stk with
    | nil => rw [hstk_nil.mp hs]; exact ⟨rfl, rfl⟩
    | cons sf rest =>
      cases hs' : s'.stk with
      | nil => exact absurd (hstk_nil.mpr hs') (by rw [hs]; intro h; cases h)
      | cons sf' rest' =>
        exact ⟨rfl, sf, sf', AVM.readSlice s'.frame resBase.toNat rc,
          hs, hs', by rw [readSlice_length, hrc], rfl, rfl, rfl, rfl, rfl, rfl⟩
  | trap => trivial
  | _ => exact False.elim hctrl

private theorem dstep_descr_sim {P0 P' : Prog} {ns rc : Nat} {row : Array Bool}
    {s s' : AVM.State} {d : Descr} {f0 f1 : UInt32 → UInt32}
    (hfns0 : P0.fns.size = P'.fns.size)
    (hct_eq : P0.callTables = P'.callTables)
    (hfns_sig : ∀ c (hc : c < P0.fns.size),
      P0.fns[c].arity = (P'.fns[c]'(hfns0 ▸ hc)).arity ∧
      P0.fns[c].retCount = (P'.fns[c]'(hfns0 ▸ hc)).retCount ∧
      P0.fns[c].numSlots = (P'.fns[c]'(hfns0 ▸ hc)).numSlots)
    (hfn_wf : ∀ c (hc : c < P0.fns.size), P0.fns[c].arity.toNat ≤ P0.fns[c].numSlots.toNat)
    (hdwf : descrWf P0.fns
      ({ entry := 0, codeLen := 1, arity := 0,
         retCount := UInt16.ofNat rc, numSlots := UInt16.ofNat ns } : FnInfo) d = true)
    (hns32 : ns < 65536) (hrc32 : rc < 65536)
    (hduse : descrUse P0.fns
      ({ entry := 0, codeLen := 1, arity := 0,
         retCount := UInt16.ofNat rc, numSlots := UInt16.ofNat ns } : FnInfo) d
      (fun u => row.getD u false) = true)
    (hfa : FrameAgree ns row s.frame s'.frame)
    (hmem : s'.mem = s.mem) (hrc : s.retCount = rc) (hrc' : s'.retCount = rc)
    (hstk_nil : s.stk = [] ↔ s'.stk = []) :
    match AVM.dstep P0 (descrMapTgt f0 d) s, AVM.dstep P' (descrMapTgt f1 d) s' with
    | .done rs1 m1, .done rs2 m2 => rs2 = rs1 ∧ m2 = m1
    | .trap, .trap => True
    | .next s1, .next s1' =>
      s1'.mem = s1.mem ∧ DStepSimBody P0 P' ns row f0 f1 s s' s1 s1' hfns0 d
    | _, _ => False := by
  have hns_u16 : (UInt16.ofNat ns).toNat = ns := by
    rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt hns32
  have hrc_u16 : (UInt16.ofNat rc).toNat = rc := by
    rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt hrc32
  cases d <;> first
    | exact dstep_descr_sim_pure (f0 := f0) (f1 := f1)
        hfns0 hdwf hns_u16 hduse hfa hmem trivial
    | exact dstep_descr_sim_mem (f0 := f0) (f1 := f1)
        hfns0 hdwf hns_u16 hduse hfa hmem trivial
    | exact dstep_descr_sim_ctrl (f0 := f0) (f1 := f1)
        hfns0 hct_eq hfns_sig hfn_wf hdwf hns_u16 hrc_u16 hduse hfa hmem hrc hrc' hstk_nil trivial

private theorem descrWf_congr_fn {fns : Array FnInfo} {fn1 fn2 : FnInfo} {d : Descr}
    (hrc : fn1.retCount = fn2.retCount) (hns : fn1.numSlots = fn2.numSlots)
    (h : descrWf fns fn1 d = true) : descrWf fns fn2 d = true := by
  cases d <;> first
    | exact h
    | (dsimp only [descrWf] at h ⊢; simp only [hrc, hns] at h ⊢; exact h)

private theorem descrUse_congr {fns1 fns2 : Array FnInfo} {fn1 fn2 : FnInfo} {d : Descr}
    {f : Nat → Bool}
    (hsz : fns1.size = fns2.size)
    (har : ∀ c (hc : c < fns1.size), fns1[c].arity = (fns2[c]'(hsz ▸ hc)).arity)
    (hrc : fn1.retCount = fn2.retCount)
    (h : descrUse fns1 fn1 d f = true) : descrUse fns2 fn2 d f = true := by
  cases d with
  | br oc _ => cases oc <;> exact h
  | call fnIdx ab rb =>
    dsimp only [descrUse] at h ⊢
    cases hcf : fns1[fnIdx.toNat]? with
    | none => rw [hcf] at h; cases h
    | some callee =>
      have hc : fnIdx.toNat < fns1.size := (Array.getElem?_eq_some_iff.mp hcf).1
      have hce : fns1[fnIdx.toNat]'hc = callee := (Array.getElem?_eq_some_iff.mp hcf).2
      rw [hcf] at h
      rw [Array.getElem?_eq_getElem (hsz ▸ hc)]
      dsimp only
      rw [← har fnIdx.toNat hc, hce]; exact h
  | ret _ => dsimp only [descrUse] at h ⊢; rw [← hrc]; exact h
  | _ => exact h

private theorem descrDef_congr_fns {fns1 fns2 : Array FnInfo} {d : Descr} {u : Nat}
    (hsz : fns1.size = fns2.size)
    (hrc : ∀ c (hc : c < fns1.size), fns1[c].retCount = (fns2[c]'(hsz ▸ hc)).retCount) :
    descrDef fns2 d u = descrDef fns1 d u := by
  cases d <;> try rfl
  case call fnIdx ab rb =>
    dsimp only [descrDef]
    cases hcf : fns1[fnIdx.toNat]? with
    | none =>
      have hge : fns1.size ≤ fnIdx.toNat := by
        rcases Nat.lt_or_ge fnIdx.toNat fns1.size with hlt | hge
        · rw [Array.getElem?_eq_getElem hlt] at hcf; cases hcf
        · exact hge
      rw [Array.getElem?_eq_none (by omega : fns2.size ≤ fnIdx.toNat)]
    | some callee =>
      have hc : fnIdx.toNat < fns1.size := (Array.getElem?_eq_some_iff.mp hcf).1
      have hce : fns1[fnIdx.toNat]'hc = callee := (Array.getElem?_eq_some_iff.mp hcf).2
      rw [Array.getElem?_eq_getElem (hsz ▸ hc)]
      dsimp only
      rw [← hrc fnIdx.toNat hc, hce]

private theorem sem_eq_call {ins : Instr} {fnIdx : UInt32} {ab rb : Slot}
    (h : ins.sem = .call fnIdx ab rb) : ins = .call fnIdx ab rb := by
  cases ins <;> cases h <;> rfl

private theorem sem_eq_callTable {ins : Instr} {tblIdx : UInt32} {idxSlot ab rb : Slot}
    {arity retCount : UInt16}
    (h : ins.sem = .callTable tblIdx idxSlot ab rb arity retCount) :
    ins = .callTable tblIdx idxSlot ab rb arity retCount := by
  cases ins <;> cases h <;> rfl

private theorem isTerm_false_of_sem_fall {ins : Instr}
    (hbr : ∀ t, ins.sem ≠ .br none t) (hret : ∀ r, ins.sem ≠ .ret r) (htrap : ins.sem ≠ .trap) :
    isTerm ins = false := by
  cases ins with
  | jmp t => exact absurd rfl (hbr t)
  | ret r => exact absurd rfl (hret r)
  | trap => exact absurd rfl htrap
  | _ => rfl

private theorem isElimPure_cases {ins : Instr} {d : Slot} (h : isElimPure ins = some d) :
    (∃ a b m, ins = .addM d a b m) ∨
    (∃ a imm m, ins = .addI d a imm m) ∨
    (∃ a amt m, ins = .shlI d a amt m) ∨
    (∃ a m, ins = .trunc d a m) ∨
    (∃ a m, ins = .andI d a m) ∨
    (∃ o a imm, ins = .cmpI o d a imm 56) := by
  unfold isElimPure at h
  split at h
  · cases h; exact Or.inl ⟨_, _, _, rfl⟩
  · cases h; exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
  · cases h; exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))
  · split at h <;> cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
  · split at h <;> cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
  · split at h <;> cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩))))
  · cases h

private theorem isElimPure_not_term {ins : Instr} {d : Slot} (h : isElimPure ins = some d) :
    isTerm ins = false := by
  rcases isElimPure_cases h with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

private theorem isElimPure_dstep {P : Prog} {s : AVM.State} {ins : Instr} {d : Slot}
    {f : UInt32 → UInt32} (h : isElimPure ins = some d) :
    ∃ v : UInt64,
      AVM.dstep P (descrMapTgt f ins.sem) s =
        .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v } := by
  rcases isElimPure_cases h with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact ⟨_, rfl⟩

private theorem isElimPure_isDefSlot {fns : Array FnInfo} {ins : Instr} {d : Slot} {u : Nat}
    (h : isElimPure ins = some d) (hne : u ≠ d.toNat) :
    isDefSlot fns ins u = false := by
  rcases isElimPure_cases h with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact beq_false_of_ne hne

private theorem selfTruncWidth?_props {fns : Array FnInfo} {fn : FnInfo} {P : Prog}
    {s : AVM.State} {ins1 : Instr} {d : Slot} {w : UInt8} {f : UInt32 → UInt32}
    {p : Nat → Bool}
    (h : selfTruncWidth? ins1 = some (d, w))
    (hwf : ins1.wf fns fn = true)
    (huse : forEachUse fns fn ins1 p = true) :
    ∃ m : UInt64,
      ((w = 4 ∧ m = 0xffffffff) ∨ (w = 1 ∧ m = 0xff)) ∧
      isTerm ins1 = false ∧
      d.toNat < fn.numSlots.toNat ∧
      p d.toNat = true ∧
      (∀ u, u ≠ d.toNat → isDefSlot fns ins1 u = false) ∧
      AVM.dstep P (descrMapTgt f ins1.sem) s =
        .next { s with pc := s.pc + 1,
                       frame := AVM.frameSet s.frame d (AVM.frameGet s.frame d &&& m) } := by
  cases ins1 <;> dsimp only [selfTruncWidth?] at h <;> try cases h
  case trunc d0 a m | andI d0 a m =>
    split at h
    · rename_i hda
      simp only [Bool.and_eq_true, beq_iff_eq] at hda
      obtain ⟨hd_eq, _⟩ := hda
      subst hd_eq
      dsimp only [Instr.wf, forEachUse] at hwf huse
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      split at h
      · rename_i hm4
        cases h
        exact ⟨m, Or.inl ⟨rfl, beq_iff_eq.mp hm4⟩, rfl, hwf.1, huse,
          fun _ hne => beq_false_of_ne hne, rfl⟩
      · split at h
        · rename_i hm1
          cases h
          exact ⟨m, Or.inr ⟨rfl, beq_iff_eq.mp hm1⟩, rfl, hwf.1, huse,
            fun _ hne => beq_false_of_ne hne, rfl⟩
        · cases h
    · cases h

private theorem isNarrowStoreOf_not_drop {d : Slot} {w : UInt8} {ins2 : Instr}
    (h : isNarrowStoreOf d w ins2 = true) :
    isElimPure ins2 = none ∧ ∀ x, isSelfTruncStorePair ins2 x = none := by
  cases ins2 <;> first | exact Bool.noConfusion h | exact ⟨rfl, fun _ => rfl⟩

private theorem isNarrowStoreOf_meta {d : Slot} {w : UInt8} {ins2 : Instr} {pcMap : Array Nat}
    (h : isNarrowStoreOf d w ins2 = true) :
    isTerm ins2 = false ∧ instrTgt? ins2 = none ∧ remapInstr pcMap 0 0 ins2 = ins2 ∧
    ∀ fns u, isDefSlot fns ins2 u = false := by
  cases ins2 <;> first | exact Bool.noConfusion h | exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem isNarrowStoreOf_dstep_eq {fns : Array FnInfo} {fn : FnInfo}
    {P0 P' : Prog} {d : Slot} {w : UInt8} {m : UInt64} {ins2 : Instr}
    {row1 : Array Bool} {f1 f' : List UInt64} {mem : Mem 64}
    {pc1 pc' rc1 rc' : Nat} {stk1 stk' : List AVM.SavedFrame}
    (hns : isNarrowStoreOf d w ins2 = true)
    (hm : (w = 4 ∧ m = 0xffffffff) ∨ (w = 1 ∧ m = 0xff))
    (hwf2 : ins2.wf fns fn = true)
    (huse2 : forEachUse fns fn ins2 (fun u => row1.getD u false) = true)
    (hd_eq : AVM.frameGet f1 d = (AVM.frameGet f' d &&& m))
    (hother_eq : ∀ (u : Slot), u.toNat < fn.numSlots.toNat →
      row1.getD u.toNat false = true → u ≠ d → AVM.frameGet f1 u = AVM.frameGet f' u) :
    ∃ optMem : Option (Mem 64),
      AVM.dstep P0 ins2.sem ⟨pc1, f1, rc1, mem, stk1⟩ =
        (match optMem with
         | none => .trap
         | some m2 => .next ⟨pc1 + 1, f1, rc1, m2, stk1⟩) ∧
      AVM.dstep P' ins2.sem ⟨pc', f', rc', mem, stk'⟩ =
        (match optMem with
         | none => .trap
         | some m2 => .next ⟨pc' + 1, f', rc', m2, stk'⟩) := by
  cases ins2 <;> try (exact Bool.noConfusion hns)
  case st4 v p | st4d v p disp =>
    dsimp only [isNarrowStoreOf, Instr.wf, forEachUse] at hns hwf2 huse2
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hns hwf2 huse2
    obtain ⟨⟨hw4, rfl⟩, hp_ne⟩ := hns
    have hm4 : m = 0xffffffff := by
      rcases hm with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · rw [hw4] at h1; cases h1
    subst hm4
    dsimp only [Instr.sem, AVM.dstep]
    rw [hother_eq p hwf2.2 huse2.2 hp_ne, hd_eq, memStore_and_mask _ _ _ 0xffffffff 4 (by decide)]
    exact ⟨_, rfl, rfl⟩
  case st4x v b i disp =>
    dsimp only [isNarrowStoreOf, Instr.wf, forEachUse] at hns hwf2 huse2
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hns hwf2 huse2
    obtain ⟨⟨⟨hw4, rfl⟩, hb_ne⟩, hi_ne⟩ := hns
    have hm4 : m = 0xffffffff := by
      rcases hm with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · rw [hw4] at h1; cases h1
    subst hm4
    dsimp only [Instr.sem, AVM.dstep]
    rw [hother_eq b hwf2.1.2 huse2.1.2 hb_ne, hother_eq i hwf2.2 huse2.2 hi_ne, hd_eq,
      memStore_and_mask _ _ _ 0xffffffff 4 (by decide)]
    exact ⟨_, rfl, rfl⟩
  case st1 v p | st1d v p disp =>
    dsimp only [isNarrowStoreOf, Instr.wf, forEachUse] at hns hwf2 huse2
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq] at hns hwf2 huse2
    obtain ⟨⟨_, rfl⟩, hp_ne⟩ := hns
    dsimp only [Instr.sem, AVM.dstep]
    rw [hother_eq p hwf2.2 huse2.2 hp_ne, hd_eq]
    rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [memStore_and_mask _ _ _ 0xffffffff 1 (by decide)]; exact ⟨_, rfl, rfl⟩
    · rw [memStore_and_mask _ _ _ 0xff 1 (by decide)]; exact ⟨_, rfl, rfl⟩
  case st1x v b i disp =>
    dsimp only [isNarrowStoreOf, Instr.wf, forEachUse] at hns hwf2 huse2
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq] at hns hwf2 huse2
    obtain ⟨⟨⟨_, rfl⟩, hb_ne⟩, hi_ne⟩ := hns
    dsimp only [Instr.sem, AVM.dstep]
    rw [hother_eq b hwf2.1.2 huse2.1.2 hb_ne, hother_eq i hwf2.2 huse2.2 hi_ne, hd_eq]
    rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [memStore_and_mask _ _ _ 0xffffffff 1 (by decide)]; exact ⟨_, rfl, rfl⟩
    · rw [memStore_and_mask _ _ _ 0xff 1 (by decide)]; exact ⟨_, rfl, rfl⟩

private theorem forEachUse_eq_descrUse (fns : Array FnInfo) (caller : FnInfo) (ins : Instr)
    (p : Nat → Bool) :
    forEachUse fns caller ins p = descrUse fns caller ins.sem p := by
  cases ins <;> rfl

private theorem descrUse_of_wf_allTrue {fns : Array FnInfo} {fn : FnInfo} {d : Descr}
    (hwf : descrWf fns fn d = true) :
    descrUse fns fn d
      (fun u => (Array.replicate fn.numSlots.toNat true).getD u false) = true := by
  have hgetT : ∀ u, u < fn.numSlots.toNat →
      (Array.replicate fn.numSlots.toNat true).getD u false = true := by
    intro u hu; rw [array_getD_lt _ false (by simp [hu])]; simp
  cases d with
  | const _ _ | trap => rfl
  | br oc _ =>
    cases oc with
    | none => rfl
    | some _ => dsimp only [descrWf, descrUse] at hwf ⊢; exact hgetT _ (of_decide_eq_true hwf)
  | un _ _ _ | binI _ _ _ _ | ld _ _ _ _ _ | ldd _ _ _ _ _ =>
    dsimp only [descrWf, descrUse] at hwf ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact hgetT _ hwf.2
  | brcI _ _ _ _ =>
    dsimp only [descrWf, descrUse] at hwf ⊢
    exact hgetT _ (of_decide_eq_true hwf)
  | bin _ _ _ _ | binTrap _ _ _ _ | ldx _ _ _ _ _ _ _ =>
    dsimp only [descrWf, descrUse] at hwf ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact Bool.and_eq_true _ _ |>.mpr ⟨hgetT _ hwf.1.2, hgetT _ hwf.2⟩
  | st _ _ _ | std _ _ _ _ | brc _ _ _ _ | brv _ _ _ _ | incbr _ _ _ =>
    dsimp only [descrWf, descrUse] at hwf ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact Bool.and_eq_true _ _ |>.mpr ⟨hgetT _ hwf.1, hgetT _ hwf.2⟩
  | tern _ _ _ _ _ =>
    dsimp only [descrWf, descrUse] at hwf ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [Bool.and_eq_true]
    exact ⟨⟨hgetT _ hwf.1.1.2, hgetT _ hwf.1.2⟩, hgetT _ hwf.2⟩
  | bin2 _ _ _ _ _ =>
    dsimp only [descrWf, descrUse] at hwf ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact Bool.and_eq_true _ _ |>.mpr ⟨hgetT _ hwf.1.2, hgetT _ hwf.2⟩
  | tern2 _ _ _ _ _ _ =>
    dsimp only [descrWf, descrUse] at hwf ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [Bool.and_eq_true]
    exact ⟨⟨hgetT _ hwf.1.1.2, hgetT _ hwf.1.2⟩, hgetT _ hwf.2⟩
  | stx _ _ _ _ _ _ =>
    dsimp only [descrWf, descrUse] at hwf ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [Bool.and_eq_true]
    exact ⟨⟨hgetT _ hwf.1.1, hgetT _ hwf.1.2⟩, hgetT _ hwf.2⟩
  | call fnIdx ab _ =>
    dsimp only [descrWf, descrUse] at hwf ⊢
    cases hcf : fns[fnIdx.toNat]? with
    | none => rw [hcf] at hwf; cases hwf
    | some callee =>
      rw [hcf] at hwf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      exact (rangeAll_iff ab.toNat callee.arity.toNat _).mpr fun u _ hu2 => hgetT u (by omega)
  | callTable _ idxSlot ab _ arity _ =>
    dsimp only [descrWf, descrUse] at hwf ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf ⊢
    exact ⟨hgetT _ hwf.1.1,
      (rangeAll_iff ab.toNat arity.toNat _).mpr fun u _ hu2 => hgetT u (by omega)⟩
  | ret rb =>
    dsimp only [descrWf, descrUse] at hwf ⊢
    rw [decide_eq_true_eq] at hwf
    exact (rangeAll_iff rb.toNat fn.retCount.toNat _).mpr fun u _ hu2 => hgetT u (by omega)

private theorem forEachUse_of_wf_allTrue {fns : Array FnInfo} {fn : FnInfo} {ins : Instr}
    (hwf : ins.wf fns fn = true) :
    forEachUse fns fn ins
      (fun u => (Array.replicate fn.numSlots.toNat true).getD u false) = true := by
  rw [forEachUse_eq_descrUse]
  exact descrUse_of_wf_allTrue (ins_wf_descr hwf)

private theorem elimDead_keptStep_next {P : Prog} (hwf : P.wf = true)
    (hcl : P.closed = true) (prot : Array (Array Bool)) (wholeFn : Array Bool)
    (htot0 : prefixSliceSum (initSlices0 P) P.fns.size < 2 ^ 32) :
    let s0s := initSlices0 P
    let outs := elimDeadSlices0 P prot wholeFn
    let P0 := packSlicesZero P.fnNames P.fns s0s P.callTables
    let P' := packSlicesZero P.fnNames P.fns outs P.callTables
    ∀ {nPred : Nat} {s s' s1 s1' : AVM.State} {rs : List UInt64} {m' : Mem 64}
      (hrel : ElimStateRel P s0s outs s s')
      (_hrun : AVM.run P0 nPred s1 = .done rs m')
      (_ih : ∀ m < nPred + 1, ∀ s1 s1' rs1 m1',
        ElimStateRel P s0s outs s1 s1' →
        AVM.run P0 m s1 = .done rs1 m1' →
        ∃ n', AVM.run P' n' s1' = .done rs1 m1')
      (row : Array Bool) (pcMap : Array Nat)
      (hfns0 : P0.fns.size = P'.fns.size),
      AVM.step P0 s = AVM.dstep P0
          (descrMapTgt (fun tgt => UInt32.ofNat (prefixSliceSum s0s hrel.idx + tgt.toNat))
            ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk).sem) s →
        AVM.step P' s' = AVM.dstep P'
          (descrMapTgt (fun tgt =>
            UInt32.ofNat (prefixSliceSum outs hrel.idx + pcMap.getD tgt.toNat 0))
            ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk).sem) s' →
        AVM.step P0 s = .next s1 → AVM.step P' s' = .next s1' →
        s1'.mem = s1.mem →
        DStepSimBody P0 P' (P.fns[hrel.idx]'hrel.hidx).numSlots.toNat row
          (fun tgt => UInt32.ofNat (prefixSliceSum s0s hrel.idx + tgt.toNat))
          (fun tgt => UInt32.ofNat (prefixSliceSum outs hrel.idx + pcMap.getD tgt.toNat 0))
          s s' s1 s1' hfns0
          ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk).sem →
        (isTerm ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) = false →
          ∃ (_hk1 : hrel.k + 1 < (s0s.getD hrel.idx #[]).size)
            (_hj1 : hrel.j + 1 < (outs.getD hrel.idx #[]).size),
            ∀ f1 f1',
              f1.length = (P.fns[hrel.idx]'hrel.hidx).numSlots.toNat →
              f1'.length = (P.fns[hrel.idx]'hrel.hidx).numSlots.toNat →
              (∀ row', row'.size = (P.fns[hrel.idx]'hrel.hidx).numSlots.toNat →
                (∀ v, v < (P.fns[hrel.idx]'hrel.hidx).numSlots.toNat →
                  row'.getD v false = true →
                  descrDef P0.fns ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk).sem v = false →
                  row.getD v false = true) →
                FrameAgree (P.fns[hrel.idx]'hrel.hidx).numSlots.toNat row' f1 f1') →
              ElimSliceAgree P.fns (P.fns[hrel.idx]'hrel.hidx) (s0s.getD hrel.idx #[])
                (outs.getD hrel.idx #[]) (hrel.k + 1) (hrel.j + 1) f1 f1') →
        (∀ (rb : Slot) (rc : Nat),
          isTerm ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) = false →
          rb.toNat + rc ≤ (P.fns[hrel.idx]'hrel.hidx).numSlots.toNat →
          (∀ v, (v < rb.toNat ∨ rb.toNat + rc ≤ v) →
            isDefSlot P.fns ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) v = false) →
          ∃ (_hk1 : hrel.k + 1 < (s0s.getD hrel.idx #[]).size)
            (_hj1 : hrel.j + 1 < (outs.getD hrel.idx #[]).size),
            ∀ res : List UInt64, res.length = rc →
              ElimSliceAgree P.fns (P.fns[hrel.idx]'hrel.hidx) (s0s.getD hrel.idx #[])
                (outs.getD hrel.idx #[]) (hrel.k + 1) (hrel.j + 1)
                (AVM.writeSlice s.frame rb.toNat res)
                (AVM.writeSlice s'.frame rb.toNat res)) →
        (∀ tgt, instrTgt? ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) = some tgt →
          ∃ (_hkt : tgt.toNat < (s0s.getD hrel.idx #[]).size)
            (_hjt : pcMap.getD tgt.toNat 0 < (outs.getD hrel.idx #[]).size),
            (UInt32.ofNat (prefixSliceSum s0s hrel.idx + tgt.toNat)).toNat =
              prefixSliceSum s0s hrel.idx + tgt.toNat ∧
            (UInt32.ofNat (prefixSliceSum outs hrel.idx + pcMap.getD tgt.toNat 0)).toNat =
              prefixSliceSum outs hrel.idx + pcMap.getD tgt.toNat 0 ∧
            ∀ f1 f1',
              f1.length = (P.fns[hrel.idx]'hrel.hidx).numSlots.toNat →
              f1'.length = (P.fns[hrel.idx]'hrel.hidx).numSlots.toNat →
              (∀ row', row'.size = (P.fns[hrel.idx]'hrel.hidx).numSlots.toNat →
                (∀ v, v < (P.fns[hrel.idx]'hrel.hidx).numSlots.toNat →
                  row'.getD v false = true →
                  descrDef P0.fns ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk).sem v = false →
                  row.getD v false = true) →
                FrameAgree (P.fns[hrel.idx]'hrel.hidx).numSlots.toNat row' f1 f1') →
              ElimSliceAgree P.fns (P.fns[hrel.idx]'hrel.hidx) (s0s.getD hrel.idx #[])
                (outs.getD hrel.idx #[]) tgt.toNat (pcMap.getD tgt.toNat 0) f1 f1') →
        ∃ n', AVM.run P' n' s1' = .done rs m' := by
  intro s0s outs P0 P' nPred s s' s1 s1' rs m' hrel hrun ih row pcMap hfns0
    hstep0_eq hstep'_eq hs0 hs' hm1 hbody hfall_next hcall_wr htgt_next
  have hidx := hrel.hidx
  have htot' := Nat.lt_of_le_of_lt
    (prefixSliceSum_elimDead_le P prot wholeFn P.fns.size (Nat.le_refl _)) htot0
  have hP0_props := packSlicesZero_props P.fnNames P.fns s0s htot0 P.callTables
  have hP'_props := packSlicesZero_props P.fnNames P.fns outs htot' P.callTables
  generalize hd_eq : ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk).sem = d0 at hbody
  have doOther :
      (∀ t, d0 ≠ .br none t) → (∀ r, d0 ≠ .ret r) → d0 ≠ .trap →
      (s1.stk = s.stk ∧ s1'.stk = s'.stk ∧
       s1.retCount = s.retCount ∧ s1'.retCount = s'.retCount ∧
       ((s1.pc = s.pc + 1 ∧ s1'.pc = s'.pc + 1) ∨
        ∃ tgt, descrTgt? d0 = some tgt ∧
          s1.pc = (UInt32.ofNat (prefixSliceSum s0s hrel.idx + tgt.toNat)).toNat ∧
          s1'.pc = (UInt32.ofNat (prefixSliceSum outs hrel.idx + pcMap.getD tgt.toNat 0)).toNat) ∧
       s1.frame.length = P.fns[hrel.idx].numSlots.toNat ∧
       s1'.frame.length = P.fns[hrel.idx].numSlots.toNat ∧
       (∀ row', row'.size = P.fns[hrel.idx].numSlots.toNat →
         (∀ v, v < P.fns[hrel.idx].numSlots.toNat → row'.getD v false = true →
           descrDef P0.fns d0 v = false → row.getD v false = true) →
         FrameAgree P.fns[hrel.idx].numSlots.toNat row' s1.frame s1'.frame)) →
      ∃ n', AVM.run P' n' s1' = .done rs m' := by
    intro hne_br hne_ret hne_trap ⟨hst1, hst1', hrc1, hrc1', hpc_cases, hlen1, hlen1', hfa1⟩
    rcases hpc_cases with ⟨hpc1, hpc1'⟩ | ⟨tgt, htgt, hpc1, hpc1'⟩
    · have hnt : isTerm ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) = false :=
        isTerm_false_of_sem_fall (hd_eq ▸ hne_br) (hd_eq ▸ hne_ret) (hd_eq ▸ hne_trap)
      obtain ⟨hk1, hj1, hag1⟩ := hfall_next hnt
      exact ih nPred (Nat.lt_succ_self nPred) s1 s1' rs m'
        ⟨hrel.idx, hidx, hrel.k + 1, hrel.j + 1, hk1, hj1,
         by rw [hpc1, hrel.hpc]; omega, by rw [hpc1', hrel.hpc']; omega,
         hrc1.trans hrel.hrc, hrc1'.trans hrel.hrc', hm1,
         hag1 s1.frame s1'.frame hlen1 hlen1' (fun row' hr' hs =>
           hfa1 row' hr' (fun v hv hrv hd => hs v hv hrv (hd_eq ▸ hd))),
         hst1 ▸ hst1' ▸ hrc1 ▸ hrel.hstk⟩ hrun
    · have htgt' : instrTgt? ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) = some tgt := by
        rw [ins_tgt_descr, hd_eq]; exact htgt
      obtain ⟨hkt, hjt, hu0, hu1, hag1⟩ := htgt_next tgt htgt'
      exact ih nPred (Nat.lt_succ_self nPred) s1 s1' rs m'
        ⟨hrel.idx, hidx, tgt.toNat, pcMap.getD tgt.toNat 0, hkt, hjt,
         hpc1.trans hu0, hpc1'.trans hu1,
         hrc1.trans hrel.hrc, hrc1'.trans hrel.hrc', hm1,
         hag1 s1.frame s1'.frame hlen1 hlen1' (fun row' hr' hs =>
           hfa1 row' hr' (fun v hv hrv hd => hs v hv hrv (hd_eq ▸ hd))),
         hst1 ▸ hst1' ▸ hrc1 ▸ hrel.hstk⟩ hrun
  have doCall : ∀ (fnIdx : UInt32) (rb : Slot) (hc0 : fnIdx.toNat < P0.fns.size),
      DStepCallBody P0 P' (P.fns[hrel.idx]'hrel.hidx).numSlots.toNat s s' s1 s1' hfns0
        fnIdx rb hc0 →
      isTerm ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) = false →
      (∀ v, (v < rb.toNat ∨
          rb.toNat + (P.fns[fnIdx.toNat]'(hP0_props.2.1 ▸ hc0)).retCount.toNat ≤ v) →
        isDefSlot P.fns ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) v = false) →
      ∃ n', AVM.run P' n' s1' = .done rs m' := by
    intro fnIdx rb hc0 ⟨hpc1, hpc1', hrc1, hrc1', hfr1, hlen1, hstk1, hstk1', hrb_le⟩ hnt hdef
    have hc : fnIdx.toNat < P.fns.size := hP0_props.2.1 ▸ hc0
    have hp0c := hP0_props.2.2.2 fnIdx.toNat hc
    have hp'c := hP'_props.2.2.2 fnIdx.toNat hc
    have hrb_le' : rb.toNat + P.fns[fnIdx.toNat].retCount.toNat ≤
        (P.fns[hrel.idx]'hrel.hidx).numSlots.toNat := by
      rw [← hp0c.2.2.2.1]; exact hrb_le
    obtain ⟨hk1, hj1, hwr⟩ := hcall_wr rb P.fns[fnIdx.toNat].retCount.toNat hnt hrb_le' hdef
    have hc_wf := initSlices0_wf hwf hcl fnIdx.toNat hc
    have hout_pos : 0 < (outs.getD fnIdx.toNat #[]).size := by
      rcases elimDeadSlices0_rel P prot wholeFn hc with heq | ⟨_, _, hv⟩
      · rw [heq]; exact hc_wf.1
      · exact (verifyDeadElim0_spec hv).2.1
    have hstkr : ElimStackRel P s0s outs s1.retCount s1.stk s1'.stk := by
      rw [hstk1, hstk1']
      refine .cons hrel.idx hidx (hrel.k + 1) (hrel.j + 1) hk1 hj1
        (by dsimp only; rw [hrel.hpc]; omega) (by dsimp only; rw [hrel.hpc']; omega)
        hrel.hrc hrel.hrc' rfl (by dsimp only; rw [hrc1]; exact hrb_le)
        (fun res hrl => hwr res (by rw [hrc1, hp0c.2.2.2.1] at hrl; exact hrl))
        (by dsimp only; exact hrel.hstk)
    exact ih nPred (Nat.lt_succ_self nPred) s1 s1' rs m'
      ⟨fnIdx.toNat, hc, 0, 0, hc_wf.1, hout_pos,
       by rw [hpc1, hp0c.1]; omega, by rw [hpc1', hp'c.1]; omega,
       by rw [hrc1, hp0c.2.2.2.1], by rw [hrc1', hp'c.2.2.2.1], hm1,
       by rw [hfr1]; exact elimSliceAgree_init (elimDeadSlices0_rel P prot wholeFn hc)
            (by rw [hlen1, hp0c.2.2.2.2.1]),
       hstkr⟩ hrun
  cases d0 with
  | call fnIdx ab rb =>
    obtain ⟨hc0, hcb⟩ := hbody
    have hcall := sem_eq_call hd_eq
    have hc : fnIdx.toNat < P.fns.size := hP0_props.2.1 ▸ hc0
    exact doCall fnIdx rb hc0 hcb (by rw [hcall]; rfl) fun v hv => by
      rw [hcall]; dsimp only [isDefSlot]; rw [Array.getElem?_eq_getElem hc]
      unfold inRange; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  | callTable tblIdx idxSlot ab rb arity retCount =>
    obtain ⟨fnIdx, hc0, hrcMatch, hcb⟩ := hbody
    have hct := sem_eq_callTable hd_eq
    have hc : fnIdx.toNat < P.fns.size := hP0_props.2.1 ▸ hc0
    have hrcEq : P.fns[fnIdx.toNat].retCount = retCount :=
      (hP0_props.2.2.2 fnIdx.toNat hc).2.2.2.1.symm.trans hrcMatch
    exact doCall fnIdx rb hc0 hcb (by rw [hct]; rfl) fun v hv => by
      rw [hct]; dsimp only [isDefSlot]
      unfold inRange
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; rw [← hrcEq]; omega
  | ret resBase =>
    dsimp only [DStepSimBody] at hbody
    obtain ⟨sf, sf', rsV, hst1, hst1', hrsL,
      hpc1, hpc1', hrc1, hrc1', hfr1, hfr1'⟩ := hbody
    have hstk_r := hrel.hstk
    rw [hst1, hst1'] at hstk_r
    cases hstk_r with
    | cons cIdx hcIdx rk rj hrk hrj hpcC hpcC' hrcC hrcC' hrb hrb_le hwr hrest =>
      exact ih nPred (Nat.lt_succ_self nPred) s1 s1' rs m'
        ⟨cIdx, hcIdx, rk, rj, hrk, hrj, hpc1.trans hpcC, hpc1'.trans hpcC',
         hrc1.trans hrcC, hrc1'.trans hrcC', hm1,
         by rw [hfr1, hfr1']; exact hwr rsV hrsL,
         by rw [hrc1]; exact hrest⟩ hrun
  | trap =>
    rw [hstep0_eq, hd_eq] at hs0; cases hs0
  | br oc tgt0 =>
    dsimp only [DStepSimBody] at hbody
    cases oc with
    | none =>
      obtain ⟨hst1, hst1', hrc1, hrc1', hpc_cases, hlen1, hlen1', hfa1⟩ := hbody
      rcases hpc_cases with ⟨hpc1, _⟩ | ⟨tgt, htgt, hpc1, hpc1'⟩
      · rw [hstep0_eq, hd_eq] at hs0
        dsimp only [AVM.dstep] at hs0; cases hs0
        have htgt' : instrTgt? ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) = some tgt0 := by
          rw [ins_tgt_descr, hd_eq]; rfl
        obtain ⟨hkt, hjt, hu0, hu1, hag1⟩ := htgt_next tgt0 htgt'
        rw [hstep'_eq, hd_eq] at hs'
        dsimp only [AVM.dstep] at hs'; cases hs'
        exact ih nPred (Nat.lt_succ_self nPred) _ _ rs m'
          ⟨hrel.idx, hidx, tgt0.toNat, pcMap.getD tgt0.toNat 0, hkt, hjt,
           hu0, hu1, hrc1.trans hrel.hrc, hrc1'.trans hrel.hrc', hm1,
           hag1 s.frame s'.frame hlen1 hlen1' (fun row' hr' hs =>
             hfa1 row' hr' (fun v hv hrv hd => hs v hv hrv (hd_eq ▸ hd))),
           hst1 ▸ hst1' ▸ hrc1 ▸ hrel.hstk⟩ hrun
      · have htgt' : instrTgt? ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) = some tgt := by
          rw [ins_tgt_descr, hd_eq]; exact htgt
        obtain ⟨hkt, hjt, hu0, hu1, hag1⟩ := htgt_next tgt htgt'
        exact ih nPred (Nat.lt_succ_self nPred) s1 s1' rs m'
          ⟨hrel.idx, hidx, tgt.toNat, pcMap.getD tgt.toNat 0, hkt, hjt,
           hpc1.trans hu0, hpc1'.trans hu1,
           hrc1.trans hrel.hrc, hrc1'.trans hrel.hrc', hm1,
           hag1 s1.frame s1'.frame hlen1 hlen1' (fun row' hr' hs =>
             hfa1 row' hr' (fun v hv hrv hd => hs v hv hrv (hd_eq ▸ hd))),
           hst1 ▸ hst1' ▸ hrc1 ▸ hrel.hstk⟩ hrun
    | some c =>
      exact doOther (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h) hbody
  | _ =>
    dsimp only [DStepSimBody] at hbody
    exact doOther (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h) hbody

private theorem packSlicesZero_elimDead_keptStep {P : Prog} (hwf : P.wf = true)
    (hcl : P.closed = true) (prot : Array (Array Bool)) (wholeFn : Array Bool)
    (htot0 : prefixSliceSum (initSlices0 P) P.fns.size < 2 ^ 32) :
    let s0s := initSlices0 P
    let outs := elimDeadSlices0 P prot wholeFn
    let P0 := packSlicesZero P.fnNames P.fns s0s P.callTables
    let P' := packSlicesZero P.fnNames P.fns outs P.callTables
    ∀ {n : Nat} {s s' : AVM.State} {rs : List UInt64} {m' : Mem 64}
      (hrel : ElimStateRel P s0s outs s s')
      (_hrun : AVM.run P0 n s = .done rs m')
      (_ih : ∀ m < n, ∀ s1 s1' rs1 m1',
        ElimStateRel P s0s outs s1 s1' →
        AVM.run P0 m s1 = .done rs1 m1' →
        ∃ n', AVM.run P' n' s1' = .done rs1 m1')
      (row : Array Bool) (pcMap : Array Nat),
      let fn := P.fns[hrel.idx]'hrel.hidx
      FrameAgree fn.numSlots.toNat row s.frame s'.frame →
      forEachUse P.fns
        { fn with entry := 0, codeLen := UInt32.ofNat (s0s.getD hrel.idx #[]).size }
        ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) (fun u => row.getD u false) = true →
      AVM.step P' s' = AVM.dstep P'
        (descrMapTgt (fun tgt =>
          UInt32.ofNat (prefixSliceSum outs hrel.idx + pcMap.getD tgt.toNat 0))
          ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk).sem) s' →
      (isTerm ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) = false →
        ∃ (_hk1 : hrel.k + 1 < (s0s.getD hrel.idx #[]).size)
          (_hj1 : hrel.j + 1 < (outs.getD hrel.idx #[]).size),
          ∀ f1 f1',
            f1.length = fn.numSlots.toNat →
            f1'.length = fn.numSlots.toNat →
            (∀ row', row'.size = fn.numSlots.toNat →
              (∀ v, v < fn.numSlots.toNat → row'.getD v false = true →
                descrDef P0.fns ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk).sem v = false →
                row.getD v false = true) →
              FrameAgree fn.numSlots.toNat row' f1 f1') →
            ElimSliceAgree P.fns fn (s0s.getD hrel.idx #[])
              (outs.getD hrel.idx #[]) (hrel.k + 1) (hrel.j + 1) f1 f1') →
      (∀ (rb : Slot) (rc : Nat),
        isTerm ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) = false →
        rb.toNat + rc ≤ fn.numSlots.toNat →
        (∀ v, (v < rb.toNat ∨ rb.toNat + rc ≤ v) →
          isDefSlot P.fns ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) v = false) →
        ∃ (_hk1 : hrel.k + 1 < (s0s.getD hrel.idx #[]).size)
          (_hj1 : hrel.j + 1 < (outs.getD hrel.idx #[]).size),
          ∀ res : List UInt64, res.length = rc →
            ElimSliceAgree P.fns fn (s0s.getD hrel.idx #[])
              (outs.getD hrel.idx #[]) (hrel.k + 1) (hrel.j + 1)
              (AVM.writeSlice s.frame rb.toNat res)
              (AVM.writeSlice s'.frame rb.toNat res)) →
      (∀ tgt, instrTgt? ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) = some tgt →
        ∃ (_hkt : tgt.toNat < (s0s.getD hrel.idx #[]).size)
          (_hjt : pcMap.getD tgt.toNat 0 < (outs.getD hrel.idx #[]).size),
          (UInt32.ofNat (prefixSliceSum s0s hrel.idx + tgt.toNat)).toNat =
            prefixSliceSum s0s hrel.idx + tgt.toNat ∧
          (UInt32.ofNat (prefixSliceSum outs hrel.idx + pcMap.getD tgt.toNat 0)).toNat =
            prefixSliceSum outs hrel.idx + pcMap.getD tgt.toNat 0 ∧
          ∀ f1 f1',
            f1.length = fn.numSlots.toNat →
            f1'.length = fn.numSlots.toNat →
            (∀ row', row'.size = fn.numSlots.toNat →
              (∀ v, v < fn.numSlots.toNat → row'.getD v false = true →
                descrDef P0.fns ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk).sem v = false →
                row.getD v false = true) →
              FrameAgree fn.numSlots.toNat row' f1 f1') →
            ElimSliceAgree P.fns fn (s0s.getD hrel.idx #[])
              (outs.getD hrel.idx #[]) tgt.toNat (pcMap.getD tgt.toNat 0) f1 f1') →
      ∃ n', AVM.run P' n' s' = .done rs m' := by
  intro s0s outs P0 P' n s s' rs m' hrel hrun ih row pcMap fn
    hfa huse hstep'_eq hfall_next hcall_wr htgt_next
  have htot0' : prefixSliceSum s0s P.fns.size < 2 ^ 32 := htot0
  have htot' : prefixSliceSum outs P.fns.size < 2 ^ 32 :=
    Nat.lt_of_le_of_lt
      (prefixSliceSum_elimDead_le P prot wholeFn P.fns.size (Nat.le_refl _)) htot0
  have hP0_props := packSlicesZero_props P.fnNames P.fns s0s htot0 P.callTables
  have hP'_props := packSlicesZero_props P.fnNames P.fns outs htot' P.callTables
  have hidx := hrel.hidx
  have hper0 := hP0_props.2.2.2 hrel.idx hidx
  have hs0_wf := initSlices0_wf hwf hcl hrel.idx hidx
  have hfn_wf_all : ∀ c (hc : c < P0.fns.size),
      P0.fns[c].arity.toNat ≤ P0.fns[c].numSlots.toNat := by
    intro c hc
    have hc' : c < P.fns.size := hP0_props.2.1 ▸ hc
    have hp := hP0_props.2.2.2 c hc'
    rw [hp.2.2.1, hp.2.2.2.2.1]
    exact (prog_fn_wf hwf hc').2.2.1
  have hfns_eq_sz : P0.fns.size = P'.fns.size := by
    rw [hP0_props.2.1, hP'_props.2.1]
  have hfns_sig : ∀ c (hc : c < P0.fns.size),
      P0.fns[c].arity = (P'.fns[c]'(hfns_eq_sz ▸ hc)).arity ∧
      P0.fns[c].retCount = (P'.fns[c]'(hfns_eq_sz ▸ hc)).retCount ∧
      P0.fns[c].numSlots = (P'.fns[c]'(hfns_eq_sz ▸ hc)).numSlots := by
    intro c hc
    have hc' : c < P.fns.size := hP0_props.2.1 ▸ hc
    have hp0 := hP0_props.2.2.2 c hc'
    have hp' := hP'_props.2.2.2 c hc'
    exact ⟨hp0.2.2.1.trans hp'.2.2.1.symm, hp0.2.2.2.1.trans hp'.2.2.2.1.symm,
      hp0.2.2.2.2.1.trans hp'.2.2.2.2.1.symm⟩
  have hs0_get_wf : ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk).wf P.fns
      { P.fns[hrel.idx] with
        entry := 0, codeLen := UInt32.ofNat (s0s.getD hrel.idx #[]).size } = true := by
    have ⟨_, _, hwr⟩ := hs0_wf
    have ⟨ins0, hg0, hwf0⟩ := wfRange_get 0 (s0s.getD hrel.idx #[]).size hrel.k hwr hrel.hk
    rw [Nat.zero_add, Array.getElem?_eq_getElem hrel.hk] at hg0
    exact Option.some.inj hg0 ▸ hwf0
  have hwf_P0 : ∀ (ins : Instr), ins.wf P.fns
      { P.fns[hrel.idx] with
        entry := 0, codeLen := UInt32.ofNat (s0s.getD hrel.idx #[]).size } = true →
      ins.wf P0.fns
      { P.fns[hrel.idx] with
        entry := 0, codeLen := UInt32.ofNat (s0s.getD hrel.idx #[]).size } = true := by
    intro ins h
    cases ins <;> first | exact h | skip
    case call fnIdx ab rb =>
      dsimp only [Instr.wf] at h ⊢
      cases hcf : P.fns[fnIdx.toNat]? with
      | none => rw [hcf] at h; cases h
      | some callee =>
        have hc : fnIdx.toNat < P.fns.size := (Array.getElem?_eq_some_iff.mp hcf).1
        have hce : P.fns[fnIdx.toNat]'hc = callee := (Array.getElem?_eq_some_iff.mp hcf).2
        rw [hcf] at h
        rw [Array.getElem?_eq_getElem (hP0_props.2.1.symm ▸ hc)]
        dsimp only
        have hp := hP0_props.2.2.2 fnIdx.toNat hc
        rw [hp.2.2.1, hp.2.2.2.1, hce]; exact h
  have hs0_size_lt : (s0s.getD hrel.idx #[]).size < 2 ^ 32 := by
    have hm := prefixSliceSum_mono s0s (hrel.idx + 1) P.fns.size (by omega)
    simp only [prefixSliceSum] at hm; omega
  have hcode0 : P0.code[s.pc]? = some ((remapFnSlice (s0s.getD hrel.idx #[]) 0
      (prefixSliceSum s0s hrel.idx))[hrel.k]'(by rw [remapFnSlice_size]; exact hrel.hk)) := by
    rw [hrel.hpc, hper0.2.2.2.2.2 hrel.k hrel.hk,
      Array.getElem?_eq_getElem (by rw [remapFnSlice_size]; exact hrel.hk)]
  have ht0_lt : ∀ tgt, instrTgt? ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) = some tgt →
      tgt.toNat < (s0s.getD hrel.idx #[]).size := by
    intro tgt ht
    have h := jmpTgtLocal?_wf hs0_get_wf ht
    dsimp only at h
    simp only [UInt32.toNat_zero, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hs0_size_lt] at h; omega
  have hstep0_eq : AVM.step P0 s = AVM.dstep P0
      (descrMapTgt (fun tgt => UInt32.ofNat (prefixSliceSum s0s hrel.idx + tgt.toNat))
        ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk).sem) s := by
    unfold AVM.step; rw [hcode0]; dsimp only; rw [ins_remapFnSlice0_descr hrel.hk ht0_lt]
  have hstk_nil : s.stk = [] ↔ s'.stk = [] := by
    generalize hs1 : s.stk = stk1
    generalize hs2 : s'.stk = stk2
    have h := hrel.hstk
    rw [hs1, hs2] at h
    cases h <;> simp
  have hns32 : P.fns[hrel.idx].numSlots.toNat < 65536 := P.fns[hrel.idx].numSlots.toNat_lt
  have hrc32 : P.fns[hrel.idx].retCount.toNat < 65536 := P.fns[hrel.idx].retCount.toNat_lt
  have huse0 : descrUse P0.fns
      ({ entry := 0, codeLen := 1, arity := 0,
         retCount := UInt16.ofNat P.fns[hrel.idx].retCount.toNat,
         numSlots := UInt16.ofNat P.fns[hrel.idx].numSlots.toNat } : FnInfo)
      ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk).sem (fun u => row.getD u false) = true :=
    descrUse_congr hP0_props.2.1.symm
      (fun c hc => (hP0_props.2.2.2 c hc).2.2.1.symm)
      (by simp [fn, UInt16.ofNat_toNat]) (ins_use_descr huse)
  have hdwf0 : descrWf P0.fns
      ({ entry := 0, codeLen := 1, arity := 0,
         retCount := UInt16.ofNat P.fns[hrel.idx].retCount.toNat,
         numSlots := UInt16.ofNat P.fns[hrel.idx].numSlots.toNat } : FnInfo)
      ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk).sem = true :=
    descrWf_congr_fn (by simp [UInt16.ofNat_toNat]) (by simp [UInt16.ofNat_toNat])
      (ins_wf_descr (hwf_P0 _ hs0_get_wf))
  have hct_eq_P : P0.callTables = P'.callTables :=
    (packSlicesZero_callTables P.fnNames P.fns s0s P.callTables).trans
      (packSlicesZero_callTables P.fnNames P.fns outs P.callTables).symm
  have hsim := dstep_descr_sim hfns_eq_sz hct_eq_P hfns_sig hfn_wf_all hdwf0 hns32 hrc32 huse0 hfa
    hrel.hmem hrel.hrc hrel.hrc' hstk_nil
    (f0 := fun tgt => UInt32.ofNat (prefixSliceSum s0s hrel.idx + tgt.toNat))
    (f1 := fun tgt => UInt32.ofNat (prefixSliceSum outs hrel.idx + pcMap.getD tgt.toNat 0))
  rw [← hstep0_eq, ← hstep'_eq] at hsim
  cases hs0 : AVM.step P0 s with
  | done rs0 m0 =>
    rw [hs0] at hsim
    cases hs' : AVM.step P' s' with
    | done rs' m'' =>
      rw [hs'] at hsim
      cases n with
      | zero => cases hrun
      | succ _ =>
        simp only [AVM.run, hs0] at hrun; cases hrun
        exact ⟨1, by simp [AVM.run, hs', hsim.1, hsim.2]⟩
    | trap => rw [hs'] at hsim; cases hsim
    | next _ => rw [hs'] at hsim; cases hsim
  | trap =>
    cases n with
    | zero => cases hrun
    | succ _ => simp [AVM.run, hs0] at hrun
  | next s1 =>
    rw [hs0] at hsim
    cases hs' : AVM.step P' s' with
    | done _ _ => rw [hs'] at hsim; cases hsim
    | trap => rw [hs'] at hsim; cases hsim
    | next s1' =>
      rw [hs'] at hsim
      cases n with
      | zero => cases hrun
      | succ nPred =>
        simp only [AVM.run, hs0] at hrun
        obtain ⟨n', hn'⟩ := elimDead_keptStep_next hwf hcl prot wholeFn htot0
          hrel hrun ih row pcMap (by rw [hP0_props.2.1, hP'_props.2.1])
          hstep0_eq hstep'_eq hs0 hs' hsim.1 hsim.2
          hfall_next hcall_wr htgt_next
        exact ⟨n' + 1, by dsimp only [AVM.run]; rw [hs']; exact hn'⟩

private theorem elimDead_selfTruncStore_step {P : Prog} (hwf : P.wf = true)
    (hcl : P.closed = true) (prot : Array (Array Bool)) (wholeFn : Array Bool)
    (htot0 : prefixSliceSum (initSlices0 P) P.fns.size < 2 ^ 32) :
    let s0s := initSlices0 P
    let outs := elimDeadSlices0 P prot wholeFn
    let P0 := packSlicesZero P.fnNames P.fns s0s P.callTables
    let P' := packSlicesZero P.fnNames P.fns outs P.callTables
    ∀ {n : Nat} {s s' : AVM.State} {rs : List UInt64} {m' : Mem 64}
      (hrel : ElimStateRel P s0s outs s s'),
      AVM.run P0 n s = .done rs m' →
      (∀ m < n, ∀ s1 s1' rs1 m1',
        ElimStateRel P s0s outs s1 s1' →
        AVM.run P0 m s1 = .done rs1 m1' →
        ∃ n', AVM.run P' n' s1' = .done rs1 m1') →
      ∀ {liveIn : Array (Array Bool)} {pcMap : Array Nat},
      verifyDeadElim0 P.fns (P.fns[hrel.idx]'hrel.hidx)
        (s0s.getD hrel.idx #[]) (outs.getD hrel.idx #[]) liveIn pcMap = true →
      hrel.j = pcMap.getD hrel.k (outs.getD hrel.idx #[]).size →
      FrameAgree (P.fns[hrel.idx]'hrel.hidx).numSlots.toNat
        (liveIn.getD hrel.k #[]) s.frame s'.frame →
      isValidSelfJs8At (s0s.getD hrel.idx #[]) (outs.getD hrel.idx #[])
        (computeTargets 0 (s0s.getD hrel.idx #[])) liveIn pcMap hrel.k = false →
      ∀ {d : Slot} (hk2 : hrel.k + 2 < (s0s.getD hrel.idx #[]).size),
      isSelfTruncStorePair ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk)
        ((s0s.getD hrel.idx #[])[hrel.k + 1]'(Nat.lt_trans (Nat.lt_succ_self _) hk2)) = some d →
      deadAt liveIn (hrel.k + 2) d = true →
      pcMap.getD (hrel.k + 1) (outs.getD hrel.idx #[]).size =
        pcMap.getD hrel.k (outs.getD hrel.idx #[]).size →
      ∃ n', AVM.run P' n' s' = .done rs m' := by
  intro s0s outs P0 P' n s s' rs m' hrel hrun ih liveIn pcMap hv hj_eq hfa hno_js8_k d hk2 hpair
    hdead2 hpm_k1
  have hidx := hrel.hidx
  have hk1 : hrel.k + 1 < (s0s.getD hrel.idx #[]).size := Nat.lt_trans (Nat.lt_succ_self _) hk2
  have htot0' : prefixSliceSum s0s P.fns.size < 2 ^ 32 := htot0
  have htot' := Nat.lt_of_le_of_lt
    (prefixSliceSum_elimDead_le P prot wholeFn P.fns.size (Nat.le_refl _)) htot0
  have hP0_props := packSlicesZero_props P.fnNames P.fns s0s htot0 P.callTables
  have hP'_props := packSlicesZero_props P.fnNames P.fns outs htot' P.callTables
  have hper0 := hP0_props.2.2.2 hrel.idx hidx
  have hper' := hP'_props.2.2.2 hrel.idx hidx
  have hs0_wf := initSlices0_wf hwf hcl hrel.idx hidx
  have ⟨_, _, _, _, hlive, _, hall_k⟩ := verifyDeadElim0_spec hv
  have ⟨_, huse_k, hsucc_k⟩ := checkFnLive_at hlive hrel.hk
  have ⟨_, huse_k1, hsucc_k1⟩ := checkFnLive_at hlive hk1
  have hs0_k_wf : ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk).wf P.fns
      { P.fns[hrel.idx] with
        entry := 0, codeLen := UInt32.ofNat (s0s.getD hrel.idx #[]).size } = true := by
    have ⟨ins0, hg0, hwf0⟩ := wfRange_get 0 (s0s.getD hrel.idx #[]).size hrel.k hs0_wf.2.2 hrel.hk
    rw [Nat.zero_add, Array.getElem?_eq_getElem hrel.hk] at hg0
    exact Option.some.inj hg0 ▸ hwf0
  have hs0_k1_wf : ((s0s.getD hrel.idx #[])[hrel.k + 1]'hk1).wf P.fns
      { P.fns[hrel.idx] with
        entry := 0, codeLen := UInt32.ofNat (s0s.getD hrel.idx #[]).size } = true := by
    have ⟨ins1, hg1, hwf1⟩ := wfRange_get 0 (s0s.getD hrel.idx #[]).size (hrel.k + 1) hs0_wf.2.2 hk1
    rw [Nat.zero_add, Array.getElem?_eq_getElem hk1] at hg1
    exact Option.some.inj hg1 ▸ hwf1
  -- Unpack `isSelfTruncStorePair` at `(k, k + 1)`
  have hno_js8_k1 :
      ((hrel.k + 2 > 0) &&
        isValidSelfJs8At (s0s.getD hrel.idx #[]) (outs.getD hrel.idx #[])
          (computeTargets 0 (s0s.getD hrel.idx #[])) liveIn pcMap ((hrel.k + 2) - 1)) = false :=
    isValidSelfJs8At_false_of_selfTrunc hk2 hpair
  unfold isSelfTruncStorePair at hpair
  cases hstw : selfTruncWidth? ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) with
  | none => rw [hstw] at hpair; cases hpair
  | some dw =>
    rcases dw with ⟨d0, w⟩
    rw [hstw] at hpair; dsimp only at hpair
    by_cases hns : isNarrowStoreOf d0 w ((s0s.getD hrel.idx #[])[hrel.k + 1]'hk1) = true
    · simp only [hns, ↓reduceIte, Option.some.injEq] at hpair
      subst hpair
      have ⟨hno_ep2, hno_st2⟩ := isNarrowStoreOf_not_drop hns
      have ⟨hnt2, hnotgt2, hrem2, hnodef2⟩ := isNarrowStoreOf_meta (pcMap := pcMap) hns
      -- Extract `kept` witness at `k + 1` from `verifyDeadElim0_spec`
      have ⟨hj1_ok, hcase1⟩ := hall_k (hrel.k + 1) hk1
      have ⟨hout_j, hfall1, _⟩ :
          (outs.getD hrel.idx #[])[pcMap.getD (hrel.k + 1) (outs.getD hrel.idx #[]).size]! =
            remapInstr pcMap 0 0 ((s0s.getD hrel.idx #[])[hrel.k + 1]'hk1) ∧
          (isTerm ((s0s.getD hrel.idx #[])[hrel.k + 1]'hk1) = false →
            (hrel.k + 1) + 1 < (s0s.getD hrel.idx #[]).size ∧
            pcMap.getD (hrel.k + 1) (outs.getD hrel.idx #[]).size + 1 <
              (outs.getD hrel.idx #[]).size ∧
            pcMap.getD ((hrel.k + 1) + 1) (outs.getD hrel.idx #[]).size =
              pcMap.getD (hrel.k + 1) (outs.getD hrel.idx #[]).size + 1) ∧
          (∀ tgt, instrTgt? ((s0s.getD hrel.idx #[])[hrel.k + 1]'hk1) = some tgt →
            tgt.toNat < (s0s.getD hrel.idx #[]).size ∧
            pcMap.getD tgt.toNat (outs.getD hrel.idx #[]).size <
              (outs.getD hrel.idx #[]).size) := by
        rcases hcase1 with hprev1 | hcur1 | ⟨_, ⟨_, hep2, _⟩ | ⟨_, _, hp2, _⟩ | hkept1⟩
        · rw [Nat.add_sub_cancel, hno_js8_k] at hprev1; simp at hprev1
        · rw [show (hrel.k + 2) - 1 = hrel.k + 1 by omega, hcur1] at hno_js8_k1
          simp [show hrel.k + 2 > 0 by omega] at hno_js8_k1
        · rw [hno_ep2] at hep2; cases hep2
        · rw [hno_st2] at hp2; cases hp2
        · exact hkept1
      have ⟨_, hj_plus1_lt, hpm_k2⟩ := hfall1 hnt2
      have hj_k1 : pcMap.getD (hrel.k + 1) (outs.getD hrel.idx #[]).size = hrel.j :=
        hpm_k1.trans hj_eq.symm
      rw [hj_k1] at hj_plus1_lt hpm_k2 hout_j
      have hout_j_eq : (outs.getD hrel.idx #[])[hrel.j]'hrel.hj =
          (s0s.getD hrel.idx #[])[hrel.k + 1]'hk1 := by
        simp only [getElem!_pos, hrel.hj, hrem2] at hout_j; exact hout_j
      -- Step 1 of `P0` at `k`
      have hs0_size_lt : (s0s.getD hrel.idx #[]).size < 2 ^ 32 := by
        have hm := prefixSliceSum_mono s0s (hrel.idx + 1) P.fns.size (by omega)
        simp only [prefixSliceSum] at hm; omega
      have ht0_lt : ∀ tgt, instrTgt? ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) = some tgt →
          tgt.toNat < (s0s.getD hrel.idx #[]).size := by
        intro tgt ht
        have h := jmpTgtLocal?_wf hs0_k_wf ht
        dsimp only at h
        simp only [UInt32.toNat_zero, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hs0_size_lt] at h
        omega
      have hcode0 : P0.code[s.pc]? = some ((remapFnSlice (s0s.getD hrel.idx #[]) 0
          (prefixSliceSum s0s hrel.idx))[hrel.k]'(by rw [remapFnSlice_size]; exact hrel.hk)) := by
        rw [hrel.hpc, hper0.2.2.2.2.2 hrel.k hrel.hk,
          Array.getElem?_eq_getElem (by rw [remapFnSlice_size]; exact hrel.hk)]
      obtain ⟨m, hm_cases, hnt1, hd_lt, hd_live_k, hdef1, hdstep1⟩ :=
        selfTruncWidth?_props (P := P0) (s := s)
          (f := fun tgt => UInt32.ofNat (prefixSliceSum s0s hrel.idx + tgt.toNat))
          hstw hs0_k_wf huse_k
      have hstep1 : AVM.step P0 s =
          .next { s with pc := s.pc + 1,
                         frame := AVM.frameSet s.frame d0 (AVM.frameGet s.frame d0 &&& m) } := by
        unfold AVM.step; rw [hcode0]; dsimp only
        rw [ins_remapFnSlice0_descr hrel.hk ht0_lt]; exact hdstep1
      cases n with
      | zero => cases hrun
      | succ n1 =>
        simp only [AVM.run, hstep1] at hrun
        let s1 : AVM.State :=
          { s with pc := s.pc + 1,
                   frame := AVM.frameSet s.frame d0 (AVM.frameGet s.frame d0 &&& m) }
        change AVM.run P0 n1 s1 = .done rs m' at hrun
        -- Step 2 of `P0` at `k + 1` vs Step 1 of `P'` at `j`
        have hcode1 : P0.code[s1.pc]? = some ((remapFnSlice (s0s.getD hrel.idx #[]) 0
            (prefixSliceSum s0s hrel.idx))[hrel.k + 1]'
              (by rw [remapFnSlice_size]; exact hk1)) := by
          have hpc1 : s1.pc = prefixSliceSum s0s hrel.idx + (hrel.k + 1) := by
            dsimp only [s1]; rw [hrel.hpc]; omega
          rw [hpc1, hper0.2.2.2.2.2 (hrel.k + 1) hk1,
            Array.getElem?_eq_getElem (by rw [remapFnSlice_size]; exact hk1)]
        have hcode' : P'.code[s'.pc]? = some ((remapFnSlice (outs.getD hrel.idx #[]) 0
            (prefixSliceSum outs hrel.idx))[hrel.j]'
              (by rw [remapFnSlice_size]; exact hrel.hj)) := by
          rw [hrel.hpc', hper'.2.2.2.2.2 hrel.j hrel.hj,
            Array.getElem?_eq_getElem (by rw [remapFnSlice_size]; exact hrel.hj)]
        have hstep2_eq : AVM.step P0 s1 =
            AVM.dstep P0 ((s0s.getD hrel.idx #[])[hrel.k + 1]'hk1).sem s1 := by
          unfold AVM.step; rw [hcode1]; dsimp only
          rw [ins_remapFnSlice0_descr hk1 (fun _ ht => by rw [hnotgt2] at ht; cases ht),
            ins_descrMapTgt_id hnotgt2]
        have hstep'_eq : AVM.step P' s' =
            AVM.dstep P' ((s0s.getD hrel.idx #[])[hrel.k + 1]'hk1).sem s' := by
          unfold AVM.step; rw [hcode']; dsimp only
          have hnotgt_out : instrTgt? ((outs.getD hrel.idx #[])[hrel.j]'hrel.hj) = none := by
            rw [hout_j_eq]; exact hnotgt2
          rw [ins_remapFnSlice0_descr hrel.hj (fun _ ht => by rw [hnotgt_out] at ht; cases ht),
            ins_descrMapTgt_id hnotgt_out, hout_j_eq]
        have hsucc_k_1 := hsucc_k (hrel.k + 1)
          (descr_succ_fall (by rw [← ins_isTerm_descr]; exact hnt1) hk1)
        have hsucc_k1_2 := hsucc_k1 (hrel.k + 2)
          (descr_succ_fall (by rw [← ins_isTerm_descr]; exact hnt2) hk2)
        have hd_val : AVM.frameGet s1.frame d0 = (AVM.frameGet s'.frame d0 &&& m) := by
          dsimp only [s1]
          rw [frameGet_frameSet_self _ (hfa.f_len ▸ hd_lt), frameAgree_get hfa hd_lt hd_live_k]
        have hother_val : ∀ (u : Slot),
            u.toNat < P.fns[hrel.idx].numSlots.toNat →
            (liveIn.getD (hrel.k + 1) #[]).getD u.toNat false = true →
            u ≠ d0 → AVM.frameGet s1.frame u = AVM.frameGet s'.frame u := by
          intro u hu_lt hu_live1 hu_ne
          have hu_ne_nat : u.toNat ≠ d0.toNat := fun h => hu_ne (UInt16.toNat.inj h)
          dsimp only [s1]
          rw [frameGet_frameSet_ne _ hu_ne_nat.symm]
          exact frameAgree_get hfa hu_lt (hsucc_k_1.2.2 u.toNat hu_lt hu_live1 (hdef1 _ hu_ne_nat))
        obtain ⟨optMem, hds0, hds'⟩ :=
          isNarrowStoreOf_dstep_eq (P0 := P0) (P' := P') (mem := s.mem)
            (pc1 := s1.pc) (pc' := s'.pc) (rc1 := s1.retCount) (rc' := s'.retCount)
            (stk1 := s1.stk) (stk' := s'.stk)
            hns hm_cases hs0_k1_wf huse_k1 hd_val hother_val
        have hs1_eta : (⟨s1.pc, s1.frame, s1.retCount, s.mem, s1.stk⟩ : AVM.State) = s1 := rfl
        have hs'_eta : (⟨s'.pc, s'.frame, s'.retCount, s.mem, s'.stk⟩ : AVM.State) = s' := by
          have hm_eq := hrel.hmem
          cases s'; dsimp only at hm_eq ⊢; subst hm_eq; rfl
        rw [hs1_eta] at hds0
        rw [hs'_eta] at hds'
        rw [hds0] at hstep2_eq
        rw [hds'] at hstep'_eq
        cases optMem with
        | none =>
          cases n1 with
          | zero => cases hrun
          | succ _ => simp [AVM.run, hstep2_eq] at hrun
        | some mem2 =>
          cases n1 with
          | zero => cases hrun
          | succ n2 =>
            simp only [AVM.run, hstep2_eq] at hrun
            have hfa2 : FrameAgree P.fns[hrel.idx].numSlots.toNat (liveIn.getD (hrel.k + 2) #[])
                s1.frame s'.frame :=
              frameAgree_set_left_dead hfa hsucc_k1_2.2.1 _ fun u hu hru => by
                have hne : u ≠ d0.toNat := by
                  intro heq; subst heq
                  simp only [deadAt, liveAt, Bool.not_eq_true'] at hdead2
                  rw [hru] at hdead2; cases hdead2
                have hl1 := hsucc_k1_2.2.2 u hu hru (hnodef2 P.fns u)
                exact ⟨hne, hsucc_k_1.2.2 u hu hl1 (hdef1 u hne)⟩
            have hrel2 : ElimStateRel P s0s outs
                ⟨s1.pc + 1, s1.frame, s1.retCount, mem2, s1.stk⟩
                ⟨s'.pc + 1, s'.frame, s'.retCount, mem2, s'.stk⟩ :=
              ⟨hrel.idx, hidx, hrel.k + 2, hrel.j + 1, hk2, hj_plus1_lt,
                by dsimp only [s1]; rw [hrel.hpc]; omega,
                by dsimp only; rw [hrel.hpc']; omega,
                hrel.hrc, hrel.hrc', rfl,
                Or.inr ⟨liveIn, pcMap, hv, hpm_k2.symm, hj_plus1_lt, hno_js8_k1, hfa2⟩, hrel.hstk⟩
            obtain ⟨n', hn'⟩ := ih n2 (by omega) _ _ rs m' hrel2 hrun
            exact ⟨n' + 1, by dsimp only [AVM.run]; rw [hstep'_eq]; exact hn'⟩
    · simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpair; cases hpair

private theorem packSlicesZero_elimDead_aux {P : Prog} (hwf : P.wf = true) (hcl : P.closed = true)
    (prot : Array (Array Bool)) (wholeFn : Array Bool)
    (htot0 : prefixSliceSum (initSlices0 P) P.fns.size < 2 ^ 32) :
    let s0s := initSlices0 P
    let outs := elimDeadSlices0 P prot wholeFn
    let P0 := packSlicesZero P.fnNames P.fns s0s P.callTables
    let P' := packSlicesZero P.fnNames P.fns outs P.callTables
    ∀ n s s' rs m',
      ElimStateRel P s0s outs s s' →
      AVM.run P0 n s = .done rs m' →
      ∃ n', AVM.run P' n' s' = .done rs m' := by
  intro s0s outs P0 P' n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s s' rs m' hrel hrun
    have htot0' : prefixSliceSum s0s P.fns.size < 2 ^ 32 := htot0
    have htot' : prefixSliceSum outs P.fns.size < 2 ^ 32 :=
      Nat.lt_of_le_of_lt
        (prefixSliceSum_elimDead_le P prot wholeFn P.fns.size (Nat.le_refl _)) htot0
    have hP0_props := packSlicesZero_props P.fnNames P.fns s0s htot0 P.callTables
    have hP'_props := packSlicesZero_props P.fnNames P.fns outs htot' P.callTables
    have hidx := hrel.hidx
    have hper0 := hP0_props.2.2.2 hrel.idx hidx
    have hper' := hP'_props.2.2.2 hrel.idx hidx
    have hs0_wf := initSlices0_wf hwf hcl hrel.idx hidx
    have hs0_get_wf : ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk).wf P.fns
        { P.fns[hrel.idx] with
          entry := 0, codeLen := UInt32.ofNat (s0s.getD hrel.idx #[]).size } = true := by
      have ⟨_, _, hwr⟩ := hs0_wf
      have ⟨ins0, hg0, hwf0⟩ := wfRange_get 0 (s0s.getD hrel.idx #[]).size hrel.k hwr hrel.hk
      rw [Nat.zero_add, Array.getElem?_eq_getElem hrel.hk] at hg0
      exact Option.some.inj hg0 ▸ hwf0
    have hs0_size_lt : (s0s.getD hrel.idx #[]).size < 2 ^ 32 := by
      have hm := prefixSliceSum_mono s0s (hrel.idx + 1) P.fns.size (by omega)
      simp only [prefixSliceSum] at hm; omega
    have hout_size_lt : (outs.getD hrel.idx #[]).size < 2 ^ 32 := by
      have hm := prefixSliceSum_mono outs (hrel.idx + 1) P.fns.size (by omega)
      simp only [prefixSliceSum] at hm; omega
    have hcode0 : P0.code[s.pc]? = some ((remapFnSlice (s0s.getD hrel.idx #[]) 0
        (prefixSliceSum s0s hrel.idx))[hrel.k]'(by rw [remapFnSlice_size]; exact hrel.hk)) := by
      rw [hrel.hpc, hper0.2.2.2.2.2 hrel.k hrel.hk,
        Array.getElem?_eq_getElem (by rw [remapFnSlice_size]; exact hrel.hk)]
    have hcode' : P'.code[s'.pc]? = some ((remapFnSlice (outs.getD hrel.idx #[]) 0
        (prefixSliceSum outs hrel.idx))[hrel.j]'(by rw [remapFnSlice_size]; exact hrel.hj)) := by
      rw [hrel.hpc', hper'.2.2.2.2.2 hrel.j hrel.hj,
        Array.getElem?_eq_getElem (by rw [remapFnSlice_size]; exact hrel.hj)]
    have ht0_lt : ∀ tgt, instrTgt? ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) = some tgt →
        tgt.toNat < (s0s.getD hrel.idx #[]).size := by
      intro tgt ht
      have h := jmpTgtLocal?_wf hs0_get_wf ht
      dsimp only at h
      simp only [UInt32.toNat_zero, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hs0_size_lt] at h; omega
    have hstep0_eq : AVM.step P0 s = AVM.dstep P0
        (descrMapTgt (fun tgt => UInt32.ofNat (prefixSliceSum s0s hrel.idx + tgt.toNat))
          ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk).sem) s := by
      unfold AVM.step; rw [hcode0]; dsimp only; rw [ins_remapFnSlice0_descr hrel.hk ht0_lt]
    let doKeptStep := packSlicesZero_elimDead_keptStep hwf hcl prot wholeFn htot0 hrel hrun ih
    -- Now split on `hrel.hag`: unchanged slice vs `verifyDeadElim0`!
    rcases hrel.hag with
      ⟨hout_eq, hj_eq, hfr_eq, hlen⟩ | ⟨liveIn, pcMap, hv, hj_eq, hj_lt, hno_prev_js8, hfa⟩
    · -- Case A: unchanged function (`outs[idx] = s0s[idx]`, exact frame equality)
      let allTrue := Array.replicate P.fns[hrel.idx].numSlots.toNat true
      have hall_fa : FrameAgree P.fns[hrel.idx].numSlots.toNat allTrue s.frame s'.frame :=
        ⟨hlen, hfr_eq ▸ hlen, by simp [allTrue], fun _ _ _ => by rw [hfr_eq]⟩
      have hall_use : forEachUse P.fns
          { P.fns[hrel.idx] with
            entry := 0,
            codeLen := UInt32.ofNat (s0s.getD hrel.idx #[]).size }
          ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) (fun u => allTrue.getD u false) = true :=
        forEachUse_of_wf_allTrue hs0_get_wf
      let idMap := Array.range (s0s.getD hrel.idx #[]).size
      have hid_get : ∀ t, t < (s0s.getD hrel.idx #[]).size → idMap.getD t 0 = t := by
        intro t ht
        have hsz : idMap.size = (s0s.getD hrel.idx #[]).size := by simp [idMap]
        rw [array_getD_lt _ 0 (hsz ▸ ht)]; simp [idMap]
      have hstep'_eq : AVM.step P' s' = AVM.dstep P'
          (descrMapTgt (fun tgt =>
            UInt32.ofNat (prefixSliceSum outs hrel.idx + idMap.getD tgt.toNat 0))
            ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk).sem) s' := by
        unfold AVM.step
        rw [hcode']
        dsimp only
        have hgj : (outs.getD hrel.idx #[])[hrel.j]'hrel.hj =
            (s0s.getD hrel.idx #[])[hrel.k]'hrel.hk := by
          have h1 : (outs.getD hrel.idx #[])[hrel.j]? = (s0s.getD hrel.idx #[])[hrel.k]? := by
            rw [hout_eq, hj_eq]
          rw [Array.getElem?_eq_getElem hrel.hj, Array.getElem?_eq_getElem hrel.hk] at h1
          exact Option.some.inj h1
        have ht'_lt : ∀ tgt, instrTgt? ((outs.getD hrel.idx #[])[hrel.j]'hrel.hj) = some tgt →
            tgt.toNat < (outs.getD hrel.idx #[]).size := by
          intro tgt ht; rw [hgj] at ht; rw [hout_eq]; exact ht0_lt tgt ht
        rw [ins_remapFnSlice0_descr hrel.hj ht'_lt, hgj]
        cases ht : instrTgt? ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) with
        | none => rw [ins_descrMapTgt_id ht, ins_descrMapTgt_id ht]
        | some tgt =>
          have hlt := ht0_lt tgt ht
          have h1 : ∀ d, descrTgt? d = some tgt →
              descrMapTgt (fun t => UInt32.ofNat (prefixSliceSum outs hrel.idx + t.toNat)) d =
              descrMapTgt (fun t =>
                UInt32.ofNat (prefixSliceSum outs hrel.idx + idMap.getD t.toNat 0)) d := by
            intro d hd; cases d <;> simp only [descrTgt?] at hd <;> try cases hd
            all_goals simp only [descrMapTgt, amodeDescrMapTgt, hid_get tgt.toNat hlt]
          rw [h1 _ (by rw [← ins_tgt_descr]; exact ht)]
      have hframe_eq_of_fa : ∀ f1 f1',
          f1.length = P.fns[hrel.idx].numSlots.toNat → f1'.length = P.fns[hrel.idx].numSlots.toNat →
          FrameAgree P.fns[hrel.idx].numSlots.toNat allTrue f1 f1' → f1 = f1' := by
        intro f1 f1' hl1 hl2 hfa'
        apply List.ext_getElem (hl1.trans hl2.symm)
        intro u hu1 hu2
        have h := hfa'.agree u (hl1 ▸ hu1)
          (by rw [array_getD_lt _ false (by simp [allTrue]; omega)]; simp [allTrue])
        simpa [List.getD_eq_getElem?_getD, hu1, hu2] using h
      have hk1_of_nt :
          isTerm ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) = false →
            hrel.k + 1 < (s0s.getD hrel.idx #[]).size := by
        intro hnt
        rcases Nat.lt_or_ge (hrel.k + 1) (s0s.getD hrel.idx #[]).size with hlt | hge
        · exact hlt
        · exfalso
          have hlast : isTerm ((s0s.getD hrel.idx #[]).getD
              ((s0s.getD hrel.idx #[]).size - 1) .trap) = true := hs0_wf.2.1
          have hk_lt := hrel.hk
          have hk_eq : hrel.k = (s0s.getD hrel.idx #[]).size - 1 := by omega
          rw [array_getD_lt (s0s.getD hrel.idx #[]) .trap (by omega)] at hlast
          have hget : (s0s.getD hrel.idx #[])[(s0s.getD hrel.idx #[]).size - 1]'(by omega) =
              (s0s.getD hrel.idx #[])[hrel.k]'hrel.hk := by simp only [hk_eq]
          rw [hget] at hlast; rw [hlast] at hnt; cases hnt
      exact doKeptStep allTrue idMap hall_fa hall_use hstep'_eq
        (fun hnt =>
          let hk1 := hk1_of_nt hnt
          ⟨hk1, by rw [hout_eq, hj_eq]; exact hk1, fun f1 f1' hl1 hl2 hmk =>
            Or.inl ⟨hout_eq, by omega, hframe_eq_of_fa f1 f1' hl1 hl2
              (hmk allTrue (by simp [allTrue]) (fun _ _ hr _ => hr)), hl1⟩⟩)
        (fun _ _ hnt _ _ =>
          let hk1 := hk1_of_nt hnt
          ⟨hk1, by rw [hout_eq, hj_eq]; exact hk1, fun _ _ =>
            Or.inl ⟨hout_eq, by omega, by rw [hfr_eq], by rw [writeSlice_length]; exact hlen⟩⟩)
        (fun tgt ht => by
          have hlt := ht0_lt tgt ht
          have hsz_eq : (outs.getD hrel.idx #[]).size = (s0s.getD hrel.idx #[]).size :=
            congrArg Array.size hout_eq
          have hm0 := prefixSliceSum_mono s0s (hrel.idx + 1) P.fns.size (by omega)
          have hm' := prefixSliceSum_mono outs (hrel.idx + 1) P.fns.size (by omega)
          simp only [prefixSliceSum] at hm0 hm'
          have hlt0 : prefixSliceSum (initSlices0 P) hrel.idx + tgt.toNat < 2 ^ 32 := by
            change prefixSliceSum s0s hrel.idx + tgt.toNat < 2 ^ 32; omega
          have hlt' : prefixSliceSum (elimDeadSlices0 P prot wholeFn) hrel.idx + tgt.toNat <
              2 ^ 32 := by
            change prefixSliceSum outs hrel.idx + tgt.toNat < 2 ^ 32; omega
          refine ⟨hlt, by rw [hid_get tgt.toNat hlt, hout_eq]; exact hlt,
            by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt0],
            by rw [hid_get tgt.toNat hlt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt'],
            fun f1 f1' hl1 hl2 hmk =>
              Or.inl ⟨hout_eq, hid_get tgt.toNat hlt, hframe_eq_of_fa f1 f1' hl1 hl2
                (hmk allTrue (by simp [allTrue]) (fun _ _ hr _ => hr)), hl1⟩⟩)
    · -- Case B: `verifyDeadElim0 P.fns P.fns[idx] s0 out liveIn pcMap = true`
      have ⟨hn, ho, hle, hpm_sz, hlive, _, hall_k⟩ := verifyDeadElim0_spec hv
      have ⟨hj_ok, hcase⟩ := hall_k hrel.k hrel.hk
      have ⟨hrk_sz, huse_k, hsucc_k⟩ := checkFnLive_at hlive hrel.hk
      rcases hcase with hprev_js8 | hv_js8 | ⟨hno_js8_k,
          ⟨d, hep, hk1, hdead, hpm_k1⟩ | ⟨hk2, d, hpair, hdead2, hpm_k1⟩ |
          ⟨hout_j, hfall_ok, htgt_ok⟩⟩
      · rw [hno_prev_js8] at hprev_js8; cases hprev_js8
      · -- Subcase B0: 2-to-1 self-`JS8-NORM` branch fusion (`P0` steps 2, `P'` steps 1!)
        obtain ⟨hk2, d, repBr, tgt, hj1_lt, hpair, hkt, hdead2, hdeadt, _, hpm2, hjt, hout_j,
          hhit_t, hno_js8_k2⟩ := isValidSelfJs8At_spec hv_js8
        have hk1 : hrel.k + 1 < (s0s.getD hrel.idx #[]).size := by omega
        have ⟨_, _, hsucc_k1⟩ := checkFnLive_at hlive hk1
        have hpm_get0 : ∀ t, t < (s0s.getD hrel.idx #[]).size →
            pcMap.getD t 0 = pcMap.getD t (outs.getD hrel.idx #[]).size :=
          fun t ht => by rw [array_getD_lt _ 0 (by omega), array_getD_lt _ _ (by omega)]
        obtain ⟨hnt1, _, hnt2, htgt2, _, htgtR_uniq, _, hdef1, hdef2, vd, cond,
          hdstep1, hdstep2, hdstep'⟩ :=
          isSelfJs8BrPair_sim (P0 := P0) (P' := P')
            (f0 := fun t => UInt32.ofNat (prefixSliceSum s0s hrel.idx + t.toNat))
            (f1 := fun t => UInt32.ofNat (prefixSliceSum outs hrel.idx + pcMap.getD t.toNat 0))
            (s := s) (s' := s') hpair hs0_get_wf huse_k hfa
        have hstep1 : AVM.step P0 s =
            .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d vd } :=
          hstep0_eq.trans hdstep1
        cases n with
        | zero => cases hrun
        | succ n1 =>
          simp only [AVM.run, hstep1] at hrun
          have hcode1 : P0.code[s.pc + 1]? = some ((remapFnSlice (s0s.getD hrel.idx #[]) 0
              (prefixSliceSum s0s hrel.idx))[hrel.k + 1]'
                (by rw [remapFnSlice_size]; exact hk1)) := by
            rw [show s.pc + 1 = prefixSliceSum s0s hrel.idx + (hrel.k + 1) by
                  rw [hrel.hpc]; omega,
              hper0.2.2.2.2.2 (hrel.k + 1) hk1,
              Array.getElem?_eq_getElem (by rw [remapFnSlice_size]; exact hk1)]
          have hstep2 : AVM.step P0
              { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d vd } =
              .next { s with
                pc := if cond then (UInt32.ofNat (prefixSliceSum s0s hrel.idx + tgt.toNat)).toNat
                      else (s.pc + 1) + 1,
                frame := AVM.frameSet s.frame d vd } := by
            unfold AVM.step; dsimp only; rw [hcode1]; dsimp only
            rw [ins_remapFnSlice0_descr hk1
              (fun t ht => Option.some.inj (ht.symm.trans htgt2) ▸ hkt)]
            exact hdstep2
          have hout_j' : (outs.getD hrel.idx #[])[hrel.j]'hrel.hj =
              remapInstr pcMap 0 0 repBr := by
            simp only [getElem!_pos, hj_ok] at hout_j; simpa [hj_eq] using hout_j
          have hstep' : AVM.step P' s' =
              .next { s' with
                pc := if cond then
                        (UInt32.ofNat (prefixSliceSum outs hrel.idx + pcMap.getD tgt.toNat 0)).toNat
                      else s'.pc + 1 } := by
            unfold AVM.step; rw [hcode']; dsimp only
            rw [ins_remapInstr_remapFnSlice_descr hrel.hj hout_size_lt hout_j' fun t ht => by
              rw [htgtR_uniq t ht, hpm_get0 tgt.toNat hkt]; exact hjt]
            exact hdstep'
          cases n1 with
          | zero => cases hrun
          | succ n2 =>
            simp only [AVM.run, hstep2] at hrun
            have ⟨_, _, hprop_k_1⟩ := hsucc_k (hrel.k + 1)
              (descr_succ_fall (by rw [← ins_isTerm_descr]; exact hnt1) hk1)
            cases cond
            · simp only [Bool.false_eq_true, ↓reduceIte] at hrun hstep'
              have ⟨_, hr2_sz, hprop_1_2⟩ := hsucc_k1 (hrel.k + 2)
                (descr_succ_fall (by rw [← ins_isTerm_descr]; exact hnt2) hk2)
              have hfa2 : FrameAgree P.fns[hrel.idx].numSlots.toNat (liveIn.getD (hrel.k + 2) #[])
                  (AVM.frameSet s.frame d vd) s'.frame :=
                frameAgree_set_left_dead hfa hr2_sz vd fun u hu hru => by
                  have hne : u ≠ d.toNat := fun heq => by
                    subst heq; simp only [deadAt, liveAt, Bool.not_eq_true'] at hdead2
                    rw [hru] at hdead2; cases hdead2
                  exact ⟨hne, hprop_k_1 u hu (hprop_1_2 u hu hru (hdef2 u)) (hdef1 u hne)⟩
              have hj1_lt' : hrel.j + 1 < (outs.getD hrel.idx #[]).size := hj_eq.symm ▸ hj1_lt
              obtain ⟨n', hn'⟩ := ih n2 (by omega)
                { s with pc := (s.pc + 1) + 1, frame := AVM.frameSet s.frame d vd }
                { s' with pc := s'.pc + 1 } rs m'
                ⟨hrel.idx, hidx, hrel.k + 2, hrel.j + 1, hk2, hj1_lt',
                  by dsimp only; rw [hrel.hpc]; omega, by dsimp only; rw [hrel.hpc']; omega,
                  hrel.hrc, hrel.hrc', hrel.hmem,
                  Or.inr ⟨liveIn, pcMap, hv, (hj_eq ▸ hpm2).symm, hj1_lt', hno_js8_k2, hfa2⟩,
                  hrel.hstk⟩ hrun
              exact ⟨n' + 1, by dsimp only [AVM.run]; rw [hstep']; exact hn'⟩
            · simp only [↓reduceIte] at hrun hstep'
              have ⟨_, hrt_sz, hprop_1_t⟩ := hsucc_k1 tgt.toNat
                (by have hst := descr_succ_tgt (entry := 0)
                      (codeLen := (s0s.getD hrel.idx #[]).size) (k := hrel.k + 1)
                      (by rw [← ins_tgt_descr]; exact htgt2)
                    rw [Nat.sub_zero] at hst; exact hst)
              have hfat : FrameAgree P.fns[hrel.idx].numSlots.toNat (liveIn.getD tgt.toNat #[])
                  (AVM.frameSet s.frame d vd) s'.frame :=
                frameAgree_set_left_dead hfa hrt_sz vd fun u hu hru => by
                  have hne : u ≠ d.toNat := fun heq => by
                    subst heq; simp only [deadAt, liveAt, Bool.not_eq_true'] at hdeadt
                    rw [hru] at hdeadt; cases hdeadt
                  exact ⟨hne, hprop_k_1 u hu (hprop_1_t u hu hru (hdef2 u)) (hdef1 u hne)⟩
              have hgt0 := hpm_get0 tgt.toNat hkt
              have hm0 := prefixSliceSum_mono s0s (hrel.idx + 1) P.fns.size (by omega)
              have hm' := prefixSliceSum_mono outs (hrel.idx + 1) P.fns.size (by omega)
              simp only [prefixSliceSum] at hm0 hm'
              have hlt0 : prefixSliceSum s0s hrel.idx + tgt.toNat < 2 ^ 32 := by omega
              have hlt' : prefixSliceSum outs hrel.idx + pcMap.getD tgt.toNat 0 < 2 ^ 32 := by
                rw [hgt0]; omega
              obtain ⟨n', hn'⟩ := ih n2 (by omega)
                { s with pc := (UInt32.ofNat (prefixSliceSum s0s hrel.idx + tgt.toNat)).toNat,
                         frame := AVM.frameSet s.frame d vd }
                { s' with
                  pc := (UInt32.ofNat
                    (prefixSliceSum outs hrel.idx + pcMap.getD tgt.toNat 0)).toNat }
                rs m'
                ⟨hrel.idx, hidx, tgt.toNat, pcMap.getD tgt.toNat 0, hkt, hgt0.symm ▸ hjt,
                  by dsimp only; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt0],
                  by dsimp only; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt'],
                  hrel.hrc, hrel.hrc', hrel.hmem,
                  Or.inr ⟨liveIn, pcMap, hv, hgt0, hgt0.symm ▸ hjt,
                    isValidSelfJs8At_false_of_target hkt hhit_t, hfat⟩,
                  hrel.hstk⟩ hrun
              exact ⟨n' + 1, by dsimp only [AVM.run]; rw [hstep']; exact hn'⟩
      · -- Subcase B1a: DROPPED pure instruction (`P0` steps 1, `P'` takes 0 steps!)
        have hno_next :
            ((hrel.k + 1 > 0) &&
              isValidSelfJs8At (s0s.getD hrel.idx #[]) (outs.getD hrel.idx #[])
                (computeTargets 0 (s0s.getD hrel.idx #[])) liveIn pcMap ((hrel.k + 1) - 1)) =
            false := by
          rw [Nat.add_sub_cancel, hno_js8_k]; simp
        have hnt : isTerm ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) = false :=
          isElimPure_not_term hep
        have hmem_succ : hrel.k + 1 ∈ instrSuccs 0 (s0s.getD hrel.idx #[]).size hrel.k
            ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) :=
          descr_succ_fall (by rw [← ins_isTerm_descr]; exact hnt) hk1
        have ⟨_, hrk1_sz, hprop_k1⟩ := hsucc_k (hrel.k + 1) hmem_succ
        cases n with
        | zero => cases hrun
        | succ nPred =>
          have ⟨v, hstep_pure⟩ : ∃ v : UInt64,
              AVM.step P0 s =
                .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v } := by
            rw [hstep0_eq]; exact isElimPure_dstep hep
          simp only [AVM.run, hstep_pure] at hrun
          have hfa1 : FrameAgree P.fns[hrel.idx].numSlots.toNat (liveIn.getD (hrel.k + 1) #[])
              (AVM.frameSet s.frame d v) s'.frame :=
            frameAgree_set_left_dead hfa hrk1_sz v fun u hu hru => by
              have hne : u ≠ d.toNat := by
                intro heq; subst heq
                simp only [deadAt, liveAt, Bool.not_eq_true'] at hdead
                rw [hru] at hdead; cases hdead
              exact ⟨hne, hprop_k1 u hu hru (isElimPure_isDefSlot hep hne)⟩
          have hrel1 : ElimStateRel P s0s outs
              { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v } s' :=
            ⟨hrel.idx, hidx, hrel.k + 1, hrel.j, hk1, hrel.hj,
              by dsimp only; rw [hrel.hpc]; omega, hrel.hpc', hrel.hrc, hrel.hrc', hrel.hmem,
              Or.inr ⟨liveIn, pcMap, hv, hj_eq.trans hpm_k1.symm, hrel.hj, hno_next, hfa1⟩,
              hrel.hstk⟩
          exact ih nPred (Nat.lt_succ_self nPred) _ s' rs m' hrel1 hrun
      · -- Subcase B1b: DROPPED self-truncation before narrow store (`P0` steps 2, `P'` steps 1!)
        exact elimDead_selfTruncStore_step hwf hcl prot wholeFn htot0 hrel hrun ih hv hj_eq hfa
          hno_js8_k hk2 hpair hdead2 hpm_k1
      · -- Subcase B2: KEPT instruction (`P0` and `P'` step 1-to-1!)
        have hno_next :
            ((hrel.k + 1 > 0) &&
              isValidSelfJs8At (s0s.getD hrel.idx #[]) (outs.getD hrel.idx #[])
                (computeTargets 0 (s0s.getD hrel.idx #[])) liveIn pcMap ((hrel.k + 1) - 1)) =
            false := by
          rw [Nat.add_sub_cancel, hno_js8_k]; simp
        have hj_eq' : hrel.j = pcMap.getD hrel.k (outs.getD hrel.idx #[]).size := hj_eq
        have hout_j' : (outs.getD hrel.idx #[])[hrel.j]'hrel.hj =
            remapInstr pcMap 0 0 ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) := by
          have := hout_j
          simp only [getElem!_pos, hj_ok] at this
          simpa [hj_eq'] using this
        have hpm_get0 : ∀ t, t < (s0s.getD hrel.idx #[]).size →
            pcMap.getD t 0 = pcMap.getD t (outs.getD hrel.idx #[]).size := by
          intro t ht
          rw [array_getD_lt _ 0 (by omega), array_getD_lt _ _ (by omega)]
        have hstep'_eq : AVM.step P' s' = AVM.dstep P'
            (descrMapTgt (fun tgt =>
              UInt32.ofNat (prefixSliceSum outs hrel.idx + pcMap.getD tgt.toNat 0))
              ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk).sem) s' := by
          unfold AVM.step; rw [hcode']; dsimp only
          rw [ins_remapInstr_remapFnSlice_descr hrel.hj hout_size_lt hout_j' fun tgt ht => by
            have ⟨hlt, hlt2⟩ := htgt_ok tgt ht
            rw [hpm_get0 tgt.toNat hlt]; exact hlt2]
        have hdef_P0 : ∀ u, descrDef P0.fns ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk).sem u =
            isDefSlot P.fns ((s0s.getD hrel.idx #[])[hrel.k]'hrel.hk) u := by
          intro u
          rw [ins_def_descr]
          exact descrDef_congr_fns hP0_props.2.1.symm
            (fun c hc => (hP0_props.2.2.2 c hc).2.2.2.1.symm)
        exact doKeptStep (liveIn.getD hrel.k #[]) pcMap hfa huse_k hstep'_eq
          (fun hnt => by
            have ⟨hk1, hj1, hpm1⟩ := hfall_ok hnt
            have ⟨_, hr1_sz, hprop1⟩ := hsucc_k (hrel.k + 1)
              (descr_succ_fall (by rw [← ins_isTerm_descr]; exact hnt) hk1)
            refine ⟨hk1, by rw [hj_eq']; exact hj1, fun f1 f1' _ _ hmk =>
              Or.inr ⟨liveIn, pcMap, hv, by rw [hj_eq', hpm1], by rw [hj_eq']; exact hj1,
                hno_next,
                hmk (liveIn.getD (hrel.k + 1) #[]) hr1_sz fun v hv' hrv hd =>
                  hprop1 v hv' hrv (hdef_P0 v ▸ hd)⟩⟩)
          (fun rb rc hnt hrb_le hdef => by
            have ⟨hk1, hj1, hpm1⟩ := hfall_ok hnt
            have ⟨_, hr1_sz, hprop1⟩ := hsucc_k (hrel.k + 1)
              (descr_succ_fall (by rw [← ins_isTerm_descr]; exact hnt) hk1)
            refine ⟨hk1, by rw [hj_eq']; exact hj1, fun res hrl =>
              Or.inr ⟨liveIn, pcMap, hv, by rw [hj_eq', hpm1], by rw [hj_eq']; exact hj1,
                hno_next,
                frameAgree_writeSlice_both s.frame s'.frame rb.toNat res hfa hr1_sz
                  (by omega) fun v hv' hrv hnotIn =>
                    hprop1 v hv' hrv (hdef v (by omega))⟩⟩)
          (fun tgt ht => by
            have ⟨hkt, hjt⟩ := htgt_ok tgt ht
            have ⟨_, hrt_sz, hpropt⟩ := hsucc_k tgt.toNat
              (by have hst := descr_succ_tgt (entry := 0) (codeLen := (s0s.getD hrel.idx #[]).size)
                    (k := hrel.k) (by rw [← ins_tgt_descr]; exact ht)
                  rw [Nat.sub_zero] at hst; exact hst)
            have hhit_t :
                (computeTargets 0 (s0s.getD hrel.idx #[])).getD tgt.toNat false = true := by
              simpa using computeTargets_hit 0 (s0s.getD hrel.idx #[]) hrel.k hrel.hk tgt ht
                (by simpa using hkt)
            have hm0 := prefixSliceSum_mono s0s (hrel.idx + 1) P.fns.size (by omega)
            have hm' := prefixSliceSum_mono outs (hrel.idx + 1) P.fns.size (by omega)
            simp only [prefixSliceSum] at hm0 hm'
            have hgt0 := hpm_get0 tgt.toNat hkt
            have hlt0 : prefixSliceSum (initSlices0 P) hrel.idx + tgt.toNat < 2 ^ 32 := by
              change prefixSliceSum s0s hrel.idx + tgt.toNat < 2 ^ 32; omega
            have hlt' : prefixSliceSum (elimDeadSlices0 P prot wholeFn) hrel.idx +
                pcMap.getD tgt.toNat (outs.getD hrel.idx #[]).size < 2 ^ 32 := by
              change prefixSliceSum outs hrel.idx +
                pcMap.getD tgt.toNat (outs.getD hrel.idx #[]).size < 2 ^ 32; omega
            refine ⟨hkt, by rw [hgt0]; exact hjt,
              by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt0],
              by rw [hgt0, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt'],
              fun f1 f1' _ _ hmk =>
                Or.inr ⟨liveIn, pcMap, hv, hgt0, by rw [hgt0]; exact hjt,
                  isValidSelfJs8At_false_of_target hkt hhit_t,
                  hmk (liveIn.getD tgt.toNat #[]) hrt_sz fun v hv' hrv hd =>
                    hpropt v hv' hrv (hdef_P0 v ▸ hd)⟩⟩)

public theorem elimDeadProg1_wf (P : Prog) (prot : Array (Array Bool)) (wholeFn : Array Bool)
    (hwf : P.wf = true) : (elimDeadProg1 P prot wholeFn).1.wf = true := by
  unfold elimDeadProg1; split
  · exact hwf
  · dsimp only; split
    · exact hwf
    · split
      · next h => exact (Bool.and_eq_true .. |>.mp h).1
      · exact hwf

public theorem elimDeadProg1_closed (P : Prog) (prot : Array (Array Bool)) (wholeFn : Array Bool)
    (hc : P.closed = true) : (elimDeadProg1 P prot wholeFn).1.closed = true := by
  unfold elimDeadProg1; split
  · exact hc
  · dsimp only; split
    · exact hc
    · split
      · next h => rw [← progClosed_eq_closed]; exact (Bool.and_eq_true .. |>.mp h).2
      · exact hc

public theorem elimDeadProg1_fn_spec (P : Prog) (prot : Array (Array Bool)) (wholeFn : Array Bool)
    (name : String) {idx : Nat} {fn : FnInfo}
    (hfind : P.findFn name = some idx) (hfn : P.fns[idx]? = some fn) :
    let P' := (elimDeadProg1 P prot wholeFn).1
    let fn' := P'.fns[idx]?.getD default
    P'.findFn name = some idx ∧ P'.fns[idx]? = some fn' ∧
    fn'.arity = fn.arity ∧ fn'.retCount = fn.retCount ∧ fn'.numSlots = fn.numSlots := by
  dsimp only; unfold elimDeadProg1
  by_cases hg : (!P.wf || !progClosed P || P.fns.size == 0 || 2 ^ 32 ≤ amodeTotalCodeLen P) = true
  · simp only [hg, ↓reduceIte, hfind, hfn, Option.getD_some, and_self]
  · have hgf : (!P.wf || !progClosed P || P.fns.size == 0 ||
        decide (2 ^ 32 ≤ amodeTotalCodeLen P)) = false := Bool.eq_false_iff.mpr hg
    simp only [hgf, Bool.false_eq_true, ↓reduceIte]; split
    · simp only [hfind, hfn, Option.getD_some, and_self]
    · split
      · have htot_lt : totalCodeLen P < 2 ^ 32 := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgf
          rw [← amodeTotalCodeLen_eq]; omega
        have hsum0_lt : prefixSliceSum (initSlices0 P) P.fns.size < 2 ^ 32 := by
          rw [prefixSliceSum_initSlices0 P P.fns.size (Nat.le_refl _),
            ← totalCodeLen_eq_prefixOrigSum P]; exact htot_lt
        have hsum'_lt : prefixSliceSum (elimDeadSlices0 P prot wholeFn) P.fns.size < 2 ^ 32 :=
          Nat.lt_of_le_of_lt (prefixSliceSum_elimDead_le P prot wholeFn P.fns.size (Nat.le_refl _))
            hsum0_lt
        have hidx : idx < P.fns.size := (Array.getElem?_eq_some_iff.mp hfn).1
        have hfn_eq : P.fns[idx]'hidx = fn := (Array.getElem?_eq_some_iff.mp hfn).2
        rw [amodePackSlices0_eq]
        obtain ⟨hfnNames, hfns_eq, _, hper⟩ :=
          packSlicesZero_props P.fnNames P.fns (elimDeadSlices0 P prot wholeFn) hsum'_lt
            P.callTables
        have hget' := Array.getElem?_eq_getElem (hfns_eq ▸ hidx)
        have hp := hper idx hidx
        refine ⟨by unfold Prog.findFn; rw [hfnNames]; exact hfind, by simp [hget'], ?_, ?_, ?_⟩
        · simp only [hget', Option.getD_some]; exact hp.2.2.1.trans (congrArg FnInfo.arity hfn_eq)
        · simp only [hget', Option.getD_some]
          exact hp.2.2.2.1.trans (congrArg FnInfo.retCount hfn_eq)
        · simp only [hget', Option.getD_some]
          exact hp.2.2.2.2.1.trans (congrArg FnInfo.numSlots hfn_eq)
      · simp only [hfind, hfn, Option.getD_some, and_self]

public theorem elimDeadProg1_sound {P : Prog} {prot : Array (Array Bool)} {wholeFn : Array Bool}
    {fn : String} {args : List UInt64} {m m' : Mem 64} {n : Nat} {rs : List UInt64}
    (hwf : P.wf = true)
    (hrun : AVM.run P n (AVM.init P fn args m) = .done rs m') :
    ∃ n', AVM.run (elimDeadProg1 P prot wholeFn).1 n'
      (AVM.init (elimDeadProg1 P prot wholeFn).1 fn args m) = .done rs m' := by
  unfold elimDeadProg1
  by_cases hg : (!P.wf || !progClosed P || P.fns.size == 0 || 2 ^ 32 ≤ amodeTotalCodeLen P) = true
  · simp only [hg, ↓reduceIte]; exact ⟨n, hrun⟩
  · have hgf : (!P.wf || !progClosed P || P.fns.size == 0 ||
        decide (2 ^ 32 ≤ amodeTotalCodeLen P)) = false := Bool.eq_false_iff.mpr hg
    simp only [hgf, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', beq_eq_false_iff_ne,
      decide_eq_false_iff_not] at hgf
    have hcl : P.closed = true := progClosed_eq_closed P ▸ hgf.1.1.2
    have hpos : 0 < P.fns.size := Nat.pos_of_ne_zero hgf.1.2
    have htot_lt : totalCodeLen P < 2 ^ 32 := by rw [← amodeTotalCodeLen_eq]; omega
    split
    · exact ⟨n, hrun⟩
    · split
      · rw [amodePackSlices0_eq]
        obtain ⟨n0, hrun0⟩ := packSlicesZero_init hwf hcl hpos htot_lt hrun
        have hsum0_lt : prefixSliceSum (initSlices0 P) P.fns.size < 2 ^ 32 := by
          rw [prefixSliceSum_initSlices0 P P.fns.size (Nat.le_refl _),
            ← totalCodeLen_eq_prefixOrigSum P]; exact htot_lt
        have hsum'_lt : prefixSliceSum (elimDeadSlices0 P prot wholeFn) P.fns.size < 2 ^ 32 :=
          Nat.lt_of_le_of_lt (prefixSliceSum_elimDead_le P prot wholeFn P.fns.size (Nat.le_refl _))
            hsum0_lt
        let P0 := packSlicesZero P.fnNames P.fns (initSlices0 P) P.callTables
        let P' := packSlicesZero P.fnNames P.fns (elimDeadSlices0 P prot wholeFn) P.callTables
        have hP0 := packSlicesZero_props P.fnNames P.fns (initSlices0 P) hsum0_lt P.callTables
        have hP' := packSlicesZero_props P.fnNames P.fns (elimDeadSlices0 P prot wholeFn)
          hsum'_lt P.callTables
        cases hfind : P.findFn fn with
        | none => exact False.elim (run_of_init_none_false fn args m m' n rs hfind hrun)
        | some idx =>
          have hfind0 : P0.findFn fn = some idx := by unfold Prog.findFn; rw [hP0.1]; exact hfind
          have hfind' : P'.findFn fn = some idx := by unfold Prog.findFn; rw [hP'.1]; exact hfind
          cases hfn : P.fns[idx]? with
          | none =>
            have h0 : P0.fns[idx]? = none := Array.getElem?_eq_none <| by
              rw [hP0.2.1]
              exact Nat.le_of_not_lt fun hlt => by
                rw [Array.getElem?_eq_getElem hlt] at hfn; cases hfn
            unfold AVM.init at hrun0; rw [hfind0] at hrun0; dsimp only at hrun0; rw [h0] at hrun0
            exact False.elim (by
              cases n0
              · cases hrun0
              · simp [AVM.run, AVM.step] at hrun0)
          | some info =>
            have hidx : idx < P.fns.size := (Array.getElem?_eq_some_iff.mp hfn).1
            have hper0 := hP0.2.2.2 idx hidx
            have hper' := hP'.2.2.2 idx hidx
            have hc_wf := initSlices0_wf hwf hcl idx hidx
            have hout_pos : 0 < ((elimDeadSlices0 P prot wholeFn).getD idx #[]).size := by
              rcases elimDeadSlices0_rel P prot wholeFn hidx with heq | ⟨_, _, hv⟩
              · rw [heq]; exact hc_wf.1
              · exact (verifyDeadElim0_spec hv).2.1
            have hinitLen : (AVM.initFrame P.fns[idx].numSlots.toNat args).length =
                P.fns[idx].numSlots.toNat := by
              unfold AVM.initFrame; simp [List.length_take]; omega
            have hrel0 : ElimStateRel P (initSlices0 P) (elimDeadSlices0 P prot wholeFn)
                (AVM.init P0 fn args m) (AVM.init P' fn args m) := by
              unfold AVM.init; rw [hfind0, hfind']; dsimp only
              rw [Array.getElem?_eq_getElem (hP0.2.1.symm ▸ hidx),
                Array.getElem?_eq_getElem (hP'.2.1.symm ▸ hidx)]
              dsimp only; rw [hper0.2.2.2.2.1, hper'.2.2.2.2.1]
              exact ⟨idx, hidx, 0, 0, hc_wf.1, hout_pos,
                by dsimp only; rw [hper0.1]; omega, by dsimp only; rw [hper'.1]; omega,
                by dsimp only; rw [hper0.2.2.2.1], by dsimp only; rw [hper'.2.2.2.1], rfl,
                elimSliceAgree_init (elimDeadSlices0_rel P prot wholeFn hidx) hinitLen, .nil _⟩
            exact packSlicesZero_elimDead_aux hwf hcl prot wholeFn hsum0_lt n0 _ _ rs m' hrel0 hrun0
      · exact ⟨n, hrun⟩

/-! ## 5. Top-Level `fuseAmode` Soundness Theorems -/

private theorem fuseAmode_step_eq (P : Prog) :
    fuseAmode P = P ∨
    ∃ (prot : Array (Array Bool)) (wholeFn : Array Bool)
      (P1 : Prog) (r2 r3 r4 r5 : Prog × Array (Array Bool) × Bool),
      P1 = foldAmodeProg P prot wholeFn ∧
      r2 = elimDeadProg1 P1 prot wholeFn ∧ r3 = elimDeadProg1 r2.1 r2.2.1 wholeFn ∧
      r4 = elimDeadProg1 r3.1 r3.2.1 wholeFn ∧ r5 = elimDeadProg1 r4.1 r4.2.1 wholeFn ∧
      (fuseAmode P = r2.1 ∨ fuseAmode P = r3.1 ∨ fuseAmode P = r4.1 ∨ fuseAmode P = r5.1) := by
  unfold fuseAmode; split
  · exact Or.inl rfl
  · right; refine ⟨(computeKernelProt P).1, (computeKernelProt P).2, _, _, _, _, _,
      rfl, rfl, rfl, rfl, rfl, ?_⟩
    dsimp only; split
    · exact Or.inl rfl
    · split
      · exact Or.inr (Or.inl rfl)
      · split
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))

public theorem fuseAmode_wf (P : Prog) (hwf : P.wf = true) : (fuseAmode P).wf = true := by
  rcases fuseAmode_step_eq P with h | ⟨p, w, P1, r2, r3, r4, r5, h1, h2, h3, h4, h5, h⟩
  · rw [h]; exact hwf
  · have w1 := h1 ▸ foldAmodeProg_wf P p w hwf
    have w2 := h2 ▸ elimDeadProg1_wf P1 p w w1
    have w3 := h3 ▸ elimDeadProg1_wf r2.1 r2.2.1 w w2
    have w4 := h4 ▸ elimDeadProg1_wf r3.1 r3.2.1 w w3
    have w5 := h5 ▸ elimDeadProg1_wf r4.1 r4.2.1 w w4
    rcases h with h | h | h | h <;> rw [h] <;> assumption

public theorem fuseAmode_closed (P : Prog) (hc : P.closed = true) :
    (fuseAmode P).closed = true := by
  rcases fuseAmode_step_eq P with h | ⟨p, w, P1, r2, r3, r4, r5, h1, h2, h3, h4, h5, h⟩
  · rw [h]; exact hc
  · have c1 := h1 ▸ foldAmodeProg_closed P p w hc
    have c2 := h2 ▸ elimDeadProg1_closed P1 p w c1
    have c3 := h3 ▸ elimDeadProg1_closed r2.1 r2.2.1 w c2
    have c4 := h4 ▸ elimDeadProg1_closed r3.1 r3.2.1 w c3
    have c5 := h5 ▸ elimDeadProg1_closed r4.1 r4.2.1 w c4
    rcases h with h | h | h | h <;> rw [h] <;> assumption

public theorem fuseAmode_fn_spec (P : Prog) (name : String) {idx : Nat} {fn : FnInfo}
    (hfind : P.findFn name = some idx) (hfn : P.fns[idx]? = some fn) :
    let fn' := (fuseAmode P).fns[idx]?.getD default
    (fuseAmode P).findFn name = some idx ∧ (fuseAmode P).fns[idx]? = some fn' ∧
    fn'.arity = fn.arity ∧ fn'.retCount = fn.retCount ∧ fn'.numSlots = fn.numSlots := by
  dsimp only
  rcases fuseAmode_step_eq P with h | ⟨p, w, P1, r2, r3, r4, r5, h1, h2, h3, h4, h5, h⟩
  · rw [h]; simp only [hfind, hfn, Option.getD_some, and_self]
  · obtain ⟨f1, n1, a1, r1, s1⟩ := foldAmodeProg_fn_spec P p w name hfind hfn
    rw [← h1] at f1 n1 a1 r1 s1
    obtain ⟨f2, n2, a2, r2', s2⟩ := elimDeadProg1_fn_spec P1 p w name f1 n1
    rw [← h2] at f2 n2 a2 r2' s2
    obtain ⟨f3, n3, a3, r3', s3⟩ := elimDeadProg1_fn_spec r2.1 r2.2.1 w name f2 n2
    rw [← h3] at f3 n3 a3 r3' s3
    obtain ⟨f4, n4, a4, r4', s4⟩ := elimDeadProg1_fn_spec r3.1 r3.2.1 w name f3 n3
    rw [← h4] at f4 n4 a4 r4' s4
    obtain ⟨f5, n5, a5, r5', s5⟩ := elimDeadProg1_fn_spec r4.1 r4.2.1 w name f4 n4
    rw [← h5] at f5 n5 a5 r5' s5
    rcases h with h | h | h | h <;> rw [h]
    · exact ⟨f2, n2, a2.trans a1, r2'.trans r1, s2.trans s1⟩
    · exact ⟨f3, n3, a3.trans (a2.trans a1), r3'.trans (r2'.trans r1), s3.trans (s2.trans s1)⟩
    · exact ⟨f4, n4, a4.trans (a3.trans (a2.trans a1)),
        r4'.trans (r3'.trans (r2'.trans r1)), s4.trans (s3.trans (s2.trans s1))⟩
    · exact ⟨f5, n5, a5.trans (a4.trans (a3.trans (a2.trans a1))),
        r5'.trans (r4'.trans (r3'.trans (r2'.trans r1))),
        s5.trans (s4.trans (s3.trans (s2.trans s1)))⟩

public theorem fuseAmode_sound {P : Prog} {fn : String} {args : List UInt64} {m m' : Mem 64}
    {n : Nat} {rs : List UInt64} (hwf : P.wf = true)
    (hrun : AVM.run P n (AVM.init P fn args m) = .done rs m') :
    ∃ n', AVM.run (fuseAmode P) n' (AVM.init (fuseAmode P) fn args m) = .done rs m' := by
  rcases fuseAmode_step_eq P with h | ⟨p, w, P1, r2, r3, r4, r5, h1, h2, h3, h4, h5, h⟩
  · rw [h]; exact ⟨n, hrun⟩
  · have w1 := h1 ▸ foldAmodeProg_wf P p w hwf
    obtain ⟨n1, u1⟩ := foldAmodeProg_sound (prot := p) (wholeFn := w) hwf hrun; rw [← h1] at u1
    have w2 := h2 ▸ elimDeadProg1_wf P1 p w w1
    obtain ⟨n2, u2⟩ := elimDeadProg1_sound (prot := p) (wholeFn := w) w1 u1; rw [← h2] at u2
    have w3 := h3 ▸ elimDeadProg1_wf r2.1 r2.2.1 w w2
    obtain ⟨n3, u3⟩ := elimDeadProg1_sound (prot := r2.2.1) (wholeFn := w) w2 u2; rw [← h3] at u3
    have w4 := h4 ▸ elimDeadProg1_wf r3.1 r3.2.1 w w3
    obtain ⟨n4, u4⟩ := elimDeadProg1_sound (prot := r3.2.1) (wholeFn := w) w3 u3; rw [← h4] at u4
    obtain ⟨n5, u5⟩ := elimDeadProg1_sound (prot := r4.2.1) (wholeFn := w) w4 u4; rw [← h5] at u5
    rcases h with h | h | h | h <;> rw [h]
    · exact ⟨n2, u2⟩
    · exact ⟨n3, u3⟩
    · exact ⟨n4, u4⟩
    · exact ⟨n5, u5⟩

end LeanQbe.T.FastInterp
