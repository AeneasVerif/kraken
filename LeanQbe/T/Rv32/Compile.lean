module

public import LeanQbe.T.Rv32.CompileDefs

/-!
# Direct Slot-Backed `TFlat` → `Kraken.RISCV.Program` Compiler (`LeanQbe.T.Rv32.Compile`)

Re-exports all compiler definitions, checkers, lowering functions, and instruction-hygiene lemmas
from `LeanQbe.T.Rv32.CompileDefs`, and proves:

1. **Label Uniqueness (`compileTFlatFn_labels_unique`, `compileTFlatModule_labels_unique`)**.
2. **Completeness on Checked Inputs (`compileTFlatFn_isSome_of_check`,
   `compileTFlatModule_isSome_of_check`)**.
3. **Closed Labels & Acyclic Stack Bounds (`compileTFlatModule_usedLabels_subset`,
   `fnStackBound_callee_le`)**.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Rv32

open Kraken.RISCV

/-! ## 6. Label Uniqueness (`compileTFlatFn_labels_unique`, `compileTFlatModule_labels_unique`) -/

private theorem digitChar_toNat {d : Nat} (hd : d < 10) : (Nat.digitChar d).toNat = 48 + d := by
  match d, hd with
  | 0, _ => rw [Nat.digitChar_eq_zero.mpr rfl]; rfl
  | 1, _ => rw [Nat.digitChar_eq_one.mpr rfl]; rfl
  | 2, _ => rw [Nat.digitChar_eq_two.mpr rfl]; rfl
  | 3, _ => rw [Nat.digitChar_eq_three.mpr rfl]; rfl
  | 4, _ => rw [Nat.digitChar_eq_four.mpr rfl]; rfl
  | 5, _ => rw [Nat.digitChar_eq_five.mpr rfl]; rfl
  | 6, _ => rw [Nat.digitChar_eq_six.mpr rfl]; rfl
  | 7, _ => rw [Nat.digitChar_eq_seven.mpr rfl]; rfl
  | 8, _ => rw [Nat.digitChar_eq_eight.mpr rfl]; rfl
  | 9, _ => rw [Nat.digitChar_eq_nine.mpr rfl]; rfl

private theorem digitChar_ne_L {d : Nat} (hd : d < 10) : Nat.digitChar d ≠ 'L' := by
  intro h
  have hn := congrArg Char.toNat h
  rw [digitChar_toNat hd] at hn
  have hL : 'L'.toNat = 76 := rfl
  omega

private theorem digitChar_inj {a b : Nat} (ha : a < 10) (hb : b < 10)
    (h : Nat.digitChar a = Nat.digitChar b) : a = b := by
  have hn := congrArg Char.toNat h
  rw [digitChar_toNat ha, digitChar_toNat hb] at hn
  omega

private theorem nat_repr_no_L : ∀ n : Nat, 'L' ∉ (Nat.repr n).toList := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h10 : n < 10
    · rw [Nat.repr_of_lt h10]
      simp [digitChar_ne_L h10, Ne.symm]
    · have hge : 10 ≤ n := Nat.le_of_not_lt h10
      rw [Nat.repr_of_ge hge]
      simp only [String.toList_append, List.mem_append, not_or]
      refine ⟨ih (n / 10) (Nat.div_lt_self (by omega) (by decide)), ?_⟩
      simp [digitChar_ne_L (Nat.mod_lt n (by decide)), Ne.symm]

private theorem nat_repr_toList_length_pos (n : Nat) : 0 < (Nat.repr n).toList.length := by
  by_cases h10 : n < 10
  · rw [Nat.repr_of_lt h10]; simp
  · rw [Nat.repr_of_ge (Nat.le_of_not_lt h10)]; simp

private theorem nat_repr_inj : ∀ {m n : Nat}, Nat.repr m = Nat.repr n → m = n := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro n h
    have hlist : (Nat.repr m).toList = (Nat.repr n).toList := congrArg String.toList h
    by_cases hm : m < 10 <;> by_cases hn : n < 10
    · rw [Nat.repr_of_lt hm, Nat.repr_of_lt hn] at hlist
      simp only [String.toList_singleton, List.cons.injEq, and_true] at hlist
      exact digitChar_inj hm hn hlist
    · rw [Nat.repr_of_lt hm, Nat.repr_of_ge (Nat.le_of_not_lt hn)] at hlist
      have hlen := congrArg List.length hlist
      simp only [String.toList_singleton, String.toList_append, List.length_singleton,
        List.length_append] at hlen
      have hpos := nat_repr_toList_length_pos (n / 10)
      omega
    · rw [Nat.repr_of_ge (Nat.le_of_not_lt hm), Nat.repr_of_lt hn] at hlist
      have hlen := congrArg List.length hlist
      simp only [String.toList_singleton, String.toList_append, List.length_singleton,
        List.length_append] at hlen
      have hpos := nat_repr_toList_length_pos (m / 10)
      omega
    · have hmge : 10 ≤ m := Nat.le_of_not_lt hm
      have hnge : 10 ≤ n := Nat.le_of_not_lt hn
      rw [Nat.repr_of_ge hmge, Nat.repr_of_ge hnge] at hlist
      simp only [String.toList_append, String.toList_singleton] at hlist
      have hpair := List.append_inj_right' hlist (by simp)
      have hpre := List.append_inj_left' hlist (by simp)
      simp only [List.cons.injEq, and_true] at hpair
      have hmod : m % 10 = n % 10 :=
        digitChar_inj (Nat.mod_lt m (by decide)) (Nat.mod_lt n (by decide)) hpair
      have hdiv : m / 10 = n / 10 :=
        ih (m / 10) (Nat.div_lt_self (by omega) (by decide)) (String.ext hpre)
      omega

private theorem list_split_last_sep {α : Type} {c : α} :
    ∀ {xs1 ds1 xs2 ds2 : List α},
      c ∉ ds1 → c ∉ ds2 →
      xs1 ++ c :: ds1 = xs2 ++ c :: ds2 →
      xs1 = xs2 ∧ ds1 = ds2 := by
  intro xs1 ds1 xs2 ds2 h1 h2 heq
  have hrev := congrArg List.reverse heq
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append] at hrev
  have go : ∀ (r1 r2 y1 y2 : List α),
      c ∉ r1 → c ∉ r2 → r1 ++ c :: y1 = r2 ++ c :: y2 → r1 = r2 ∧ y1 = y2 := by
    intro r1
    induction r1 with
    | nil =>
      intro r2 y1 y2 _ hr2 h
      cases r2 with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, true_and] at h
        exact ⟨rfl, h⟩
      | cons a r2' =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ List.mem_cons_self ..) hr2
    | cons a r1' ih =>
      intro r2 y1 y2 hr1 hr2 h
      cases r2 with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        exact absurd (h.1.symm ▸ List.mem_cons_self ..) hr1
      | cons b r2' =>
        simp only [List.cons_append, List.cons.injEq] at h
        have hr1' : c ∉ r1' := fun hm => hr1 (List.mem_cons_of_mem _ hm)
        have hr2' : c ∉ r2' := fun hm => hr2 (List.mem_cons_of_mem _ hm)
        have ⟨he1, he2⟩ := ih r2' y1 y2 hr1' hr2' h.2
        exact ⟨by rw [h.1, he1], he2⟩
  have hr1 : c ∉ ds1.reverse := by simpa using h1
  have hr2 : c ∉ ds2.reverse := by simpa using h2
  have ⟨hd, hx⟩ := go ds1.reverse ds2.reverse xs1.reverse xs2.reverse hr1 hr2 hrev
  exact ⟨List.reverse_inj.mp hx, List.reverse_inj.mp hd⟩

/-- `mkBlockLabel` is injective in both function name and numeric label ID. -/
theorem mkBlockLabel_inj {f1 f2 : Sym} {n1 n2 : Nat}
    (h : mkBlockLabel f1 n1 = mkBlockLabel f2 n2) : f1 = f2 ∧ n1 = n2 := by
  unfold mkBlockLabel at h
  have hlist : (f1.toList ++ ['_']) ++ 'L' :: (Nat.repr n1).toList =
               (f2.toList ++ ['_']) ++ 'L' :: (Nat.repr n2).toList := by
    have hl := congrArg String.toList h
    simpa [String.toList_append, List.append_assoc] using hl
  have ⟨hpre, hdig⟩ := list_split_last_sep (nat_repr_no_L n1) (nat_repr_no_L n2) hlist
  have hf := List.append_inj_left' hpre rfl
  exact ⟨String.ext hf, nat_repr_inj (String.ext hdig)⟩

private theorem listIsPrefixOf_append {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs ys : List α), listIsPrefixOf xs (xs ++ ys) = true
  | [], _ => rfl
  | a :: as, ys => by simp [listIsPrefixOf, listIsPrefixOf_append as ys]

private theorem mkBlockLabel_ne_of_noInternalCollision {pfx name : Sym} {id : Nat}
    (h : noInternalCollision pfx name = true) : name ≠ mkBlockLabel pfx id := by
  intro heq
  subst heq
  unfold noInternalCollision mkBlockLabel at h
  simp only [Bool.not_eq_true', String.toList_append] at h
  rw [listIsPrefixOf_append] at h
  cases h

private theorem program_labels_append (p1 p2 : Program) :
    Kraken.Program.labels (p1 ++ p2) = Kraken.Program.labels p1 ++ Kraken.Program.labels p2 := by
  simp [Kraken.Program.labels, List.filterMap_append]

private theorem program_labels_cons_label (l : Label) (p : Program) :
    Kraken.Program.labels (.label l :: p) = l :: Kraken.Program.labels p := by
  simp [Kraken.Program.labels]

private theorem program_labels_cons_instr (ins : Instr) (p : Program) :
    Kraken.Program.labels (.instr ins :: p) = Kraken.Program.labels p := by
  simp [Kraken.Program.labels]

private theorem nodup_append_of_disjoint {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ x ∈ l1, x ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons a as ih =>
    simp only [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    refine ⟨⟨h1.1, hdisj a (List.mem_cons_self ..)⟩,
      ih h1.2 (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))⟩

/-- Every label emitted by `compileTFlat` lies strictly inside `[nextLbl, nextLbl')` with prefix
`fnName`, and all emitted labels are duplicate-free. -/
private def LabelsInRange (fnName : Sym) (lo hi : Nat) (p : Program) : Prop :=
  lo ≤ hi ∧
  (Kraken.Program.labels p).Nodup ∧
  ∀ l ∈ Kraken.Program.labels p, ∃ k, lo ≤ k ∧ k < hi ∧ l = mkBlockLabel fnName k

private theorem labelsInRange_weaken {fnName : Sym} {lo1 lo2 hi1 hi2 : Nat} {p : Program}
    (hlo : lo1 ≤ lo2) (hhi : hi1 ≤ hi2) (h : LabelsInRange fnName lo2 hi1 p) :
    LabelsInRange fnName lo1 hi2 p :=
  ⟨by have := h.1; omega, h.2.1, fun l hl =>
    let ⟨k, hk1, hk2, heq⟩ := h.2.2 l hl
    ⟨k, by omega, by omega, heq⟩⟩

private theorem labelsInRange_append {fnName : Sym} {lo mid hi : Nat} {p1 p2 : Program}
    (h1 : LabelsInRange fnName lo mid p1) (h2 : LabelsInRange fnName mid hi p2) :
    LabelsInRange fnName lo hi (p1 ++ p2) := by
  refine ⟨Nat.le_trans h1.1 h2.1, ?_, ?_⟩
  · rw [program_labels_append]
    apply nodup_append_of_disjoint h1.2.1 h2.2.1
    intro l hl1 hl2
    obtain ⟨k1, _, hk1, rfl⟩ := h1.2.2 l hl1
    obtain ⟨k2, hk2, _, heq⟩ := h2.2.2 _ hl2
    have ⟨_, hk⟩ := mkBlockLabel_inj heq
    omega
  · intro l hl
    rw [program_labels_append, List.mem_append] at hl
    rcases hl with hl1 | hl2
    · obtain ⟨k, hk1, hk2, heq⟩ := h1.2.2 l hl1
      exact ⟨k, hk1, Nat.lt_of_lt_of_le hk2 h2.1, heq⟩
    · obtain ⟨k, hk1, hk2, heq⟩ := h2.2.2 l hl2
      exact ⟨k, Nat.le_trans h1.1 hk1, hk2, heq⟩

private theorem labelsInRange_of_no_labels {fnName : Sym} {lo : Nat} {p : Program}
    (h : Kraken.Program.labels p = []) : LabelsInRange fnName lo lo p := by
  refine ⟨Nat.le_refl _, by rw [h]; exact List.nodup_nil, fun l hl => by rw [h] at hl; cases hl⟩

private theorem allocBlockLabels_length (fnName : Sym) (dstBase nextLbl : Nat) :
    ∀ n : Nat, (allocBlockLabels fnName dstBase nextLbl n).length = n
  | 0 => rfl
  | n + 1 => by simp [allocBlockLabels, allocBlockLabels_length fnName dstBase (nextLbl + 1) n]

mutual
private theorem compileTFlat_labels_range {fnName : Sym} {tmpBase numSlots fb : Nat}
    {rs : List Ty} :
    ∀ (tf : TFlat rs) (nv : Nat) (lblStack : List (Label × Nat)) (nextLbl : Nat)
      {prog : Program} {nextLbl' : Nat},
      compileTFlat fnName tmpBase numSlots fb tf nv lblStack nextLbl = some (prog, nextLbl') →
      LabelsInRange fnName nextLbl nextLbl' prog
  | .let_ (ts := ts) op k, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hop : emitOp op.code op.args (rangeFrom nv ts.length) (slotOfDepth nv) with
    | none => simp [hop] at h
    | some cOp =>
      cases hk : compileTFlat fnName tmpBase numSlots fb k (nv + ts.length) lblStack nextLbl with
      | none => simp [hop, hk] at h
      | some res =>
        rcases res with ⟨cK, nl'⟩
        simp only [hop, hk, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact labelsInRange_append
          (labelsInRange_of_no_labels (isStraightRv32im_emitOp hop).2.1)
          (compileTFlat_labels_range k (nv + ts.length) lblStack nextLbl hk)
  | .load t a k, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hl : emitLoadHeap t a nv (slotOfDepth nv) with
    | none => simp [hl] at h
    | some cL =>
      cases hk : compileTFlat fnName tmpBase numSlots fb k (nv + 1) lblStack nextLbl with
      | none => simp [hl, hk] at h
      | some res =>
        rcases res with ⟨cK, nl'⟩
        simp only [hl, hk, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact labelsInRange_append
          (labelsInRange_of_no_labels (isStraightRv32im_emitLoadHeap hl).2.1)
          (compileTFlat_labels_range k (nv + 1) lblStack nextLbl hk)
  | .store v a k, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hs : emitStoreHeap _ v a (slotOfDepth nv) with
    | none => simp [hs] at h
    | some cS =>
      cases hk : compileTFlat fnName tmpBase numSlots fb k nv lblStack nextLbl with
      | none => simp [hs, hk] at h
      | some res =>
        rcases res with ⟨cK, nl'⟩
        simp only [hs, hk, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact labelsInRange_append
          (labelsInRange_of_no_labels (isStraightRv32im_emitStoreHeap hs).2.1)
          (compileTFlat_labels_range k nv lblStack nextLbl hk)
  | .call g bs args k _, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases ha : emitLoadArgsToRegs (slotOfDepth nv) argRegs args with
    | none => simp [ha] at h
    | some cA =>
      cases hr : emitStoreRegsToSlots retRegs nv bs.length with
      | none => simp [ha, hr] at h
      | some cR =>
        cases hk : compileTFlat fnName tmpBase numSlots fb k (nv + bs.length) lblStack nextLbl with
        | none => simp [ha, hr, hk] at h
        | some res =>
          rcases res with ⟨cK, nl'⟩
          simp only [ha, hr, hk, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hpre : Kraken.Program.labels (cA ++ [.instr ⟨.JAL .ra (.label g)⟩] ++ cR) = [] := by
            rw [program_labels_append, program_labels_append,
              (isStraightRv32im_emitLoadArgsToRegs ha).2.1,
              (isStraightRv32im_emitStoreRegsToSlots hr).2.1,
              program_labels_cons_instr]
            rfl
          exact labelsInRange_append (labelsInRange_of_no_labels hpre)
            (compileTFlat_labels_range k (nv + bs.length) lblStack nextLbl hk)
  | .jnz c t e, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hc : emitLoadArg .t0 .bool c (slotOfDepth nv) with
    | none => simp [hc] at h
    | some cC =>
      cases he : compileTFlat fnName tmpBase numSlots fb e nv lblStack (nextLbl + 1) with
      | none => simp [hc, he] at h
      | some resE =>
        rcases resE with ⟨cE, nl1⟩
        simp only [hc, he] at h
        cases ht : compileTFlat fnName tmpBase numSlots fb t nv lblStack nl1 with
        | none => simp [ht] at h
        | some resT =>
          rcases resT with ⟨cT, nl2⟩
          simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hE := compileTFlat_labels_range e nv lblStack (nextLbl + 1) he
          have hT := compileTFlat_labels_range t nv lblStack nl1 ht
          have hC : Kraken.Program.labels
              (cC ++ [.instr ⟨.BNE .t0 .x0 (.label (mkBlockLabel fnName nextLbl))⟩]) = [] := by
            rw [program_labels_append, (isStraightRv32im_emitLoadArg hc).2.1,
              program_labels_cons_instr]
            rfl
          have hE1 := hE.1
          have hT1 := hT.1
          refine ⟨by omega, ?_, ?_⟩
          · rw [program_labels_append, program_labels_append, program_labels_append,
              hC, List.nil_append, program_labels_cons_label]
            simp only [Kraken.Program.labels, List.filterMap_nil, List.append_assoc,
              List.singleton_append]
            have hnodupE := hE.2.1
            have hnodupT := hT.2.1
            have hlt_notin : ∀ {p : Program}, LabelsInRange fnName (nextLbl + 1) nl2 p →
                mkBlockLabel fnName nextLbl ∉ Kraken.Program.labels p := by
              intro p hp hm
              obtain ⟨k, hk1, _, heq⟩ := hp.2.2 _ hm
              have ⟨_, hk⟩ := mkBlockLabel_inj heq
              omega
            have hnotE : mkBlockLabel fnName nextLbl ∉ Kraken.Program.labels cE :=
              hlt_notin (labelsInRange_weaken (Nat.le_refl _) hT.1 hE)
            have hnotT : mkBlockLabel fnName nextLbl ∉ Kraken.Program.labels cT :=
              hlt_notin (labelsInRange_weaken hE.1 (Nat.le_refl _) hT)
            apply nodup_append_of_disjoint hnodupE
              (List.nodup_cons.mpr ⟨hnotT, hnodupT⟩)
            intro l hl hm
            rcases List.mem_cons.mp hm with rfl | hlT
            · exact hnotE hl
            · obtain ⟨k1, _, hk1, rfl⟩ := hE.2.2 l hl
              obtain ⟨k2, hk2, _, heq⟩ := hT.2.2 _ hlT
              have ⟨_, hk⟩ := mkBlockLabel_inj heq
              omega
          · intro l hl
            rw [program_labels_append, program_labels_append, program_labels_append,
              hC, List.nil_append, program_labels_cons_label] at hl
            simp only [Kraken.Program.labels, List.filterMap_nil, List.mem_append,
              List.mem_singleton] at hl
            rcases hl with (hlE | rfl) | hlT
            · obtain ⟨k, hk1, hk2, heq⟩ := hE.2.2 l hlE
              exact ⟨k, by omega, Nat.lt_of_lt_of_le hk2 hT.1, heq⟩
            · exact ⟨nextLbl, Nat.le_refl _, by omega, rfl⟩
            · obtain ⟨k, hk1, hk2, heq⟩ := hT.2.2 l hlT
              exact ⟨k, by omega, hk2, heq⟩
  | .jump j args, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hl : listGet? lblStack j with
    | none => simp [hl] at h
    | some entry =>
      rcases entry with ⟨lbl, dstBase⟩
      simp only [hl] at h
      cases hm : emitParallelArgMoves args (slotOfDepth nv) dstBase tmpBase with
      | none => simp [hm] at h
      | some cM =>
        simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        apply labelsInRange_of_no_labels
        rw [program_labels_append, (isStraightRv32im_emitParallelArgMoves hm).2.1,
          program_labels_cons_instr]
        rfl
  | .ret vs, nv, _, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hr : emitLoadArgsToRegs (slotOfDepth nv) retRegs vs with
    | none => simp [hr] at h
    | some cR =>
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      apply labelsInRange_of_no_labels
      rw [program_labels_append, program_labels_append, program_labels_append,
        (isStraightRv32im_emitLoadArgsToRegs hr).2.1,
        (isStraightRv32im_emitLoadSlot .ra numSlots).2.1,
        (isStraightRv32im_emitAddSpImm .sp .sp (fb : Int)).2.1,
        program_labels_cons_instr]
      rfl
  | .exit _ _, _, _, _, _, _, h => by cases h
  | .hlt, _, _, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    apply labelsInRange_of_no_labels
    simp [Kraken.Program.labels]
  | .group (sig := sig) bodies k, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hk : compileTFlat fnName tmpBase numSlots fb k nv
        (pushTypes (allocBlockLabels fnName nv nextLbl sig.length) lblStack)
        (nextLbl + sig.length) with
    | none => simp [hk] at h
    | some resK =>
      rcases resK with ⟨cK, nl2⟩
      simp only [hk] at h
      cases hb : compileTBlocks fnName tmpBase numSlots fb bodies nv
          (pushTypes (allocBlockLabels fnName nv nextLbl sig.length) lblStack)
          (allocBlockLabels fnName nv nextLbl sig.length) nl2 with
      | none => simp [hb] at h
      | some resB =>
        rcases resB with ⟨cB, nl3⟩
        simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hK := compileTFlat_labels_range k nv _ (nextLbl + sig.length) hk
        have hB := compileTBlocks_labels_range bodies nv _ nextLbl nl2 hK.1 hb
        refine ⟨Nat.le_trans (Nat.le_add_right nextLbl sig.length) (Nat.le_trans hK.1 hB.1),
          ?_, ?_⟩
        · rw [program_labels_append]
          apply nodup_append_of_disjoint hK.2.1 hB.2.1
          intro l hlK hlB
          obtain ⟨k1, hk1lo, hk1hi, rfl⟩ := hK.2.2 l hlK
          obtain ⟨k2, hk2range, heq⟩ := hB.2.2 _ hlB
          have ⟨_, hk⟩ := mkBlockLabel_inj heq
          rcases hk2range with ⟨_, hk2hi⟩ | ⟨hk2lo, _⟩ <;> omega
        · intro l hl
          rw [program_labels_append, List.mem_append] at hl
          rcases hl with hlK | hlB
          · obtain ⟨k1, hk1lo, hk1hi, heq⟩ := hK.2.2 l hlK
            exact ⟨k1, by omega, Nat.lt_of_lt_of_le hk1hi hB.1, heq⟩
          · obtain ⟨k2, hk2range, heq⟩ := hB.2.2 l hlB
            have hK1 := hK.1
            have hB1 := hB.1
            rcases hk2range with ⟨hk2lo, hk2hi⟩ | ⟨hk2lo, hk2hi⟩
            · exact ⟨k2, hk2lo, by omega, heq⟩
            · exact ⟨k2, by omega, hk2hi, heq⟩

private theorem compileTBlocks_labels_range {fnName : Sym} {tmpBase numSlots fb : Nat}
    {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (nv : Nat)
      (lblStack : List (Label × Nat)) (hdrStart bodyStart : Nat),
      hdrStart + sig.length ≤ bodyStart →
      ∀ {prog : Program} {nextLbl' : Nat},
      compileTBlocks fnName tmpBase numSlots fb bs nv lblStack
          (allocBlockLabels fnName nv hdrStart sig.length) bodyStart = some (prog, nextLbl') →
      bodyStart ≤ nextLbl' ∧
      (Kraken.Program.labels prog).Nodup ∧
      ∀ l ∈ Kraken.Program.labels prog,
        ∃ k, ((hdrStart ≤ k ∧ k < hdrStart + sig.length) ∨
              (bodyStart ≤ k ∧ k < nextLbl')) ∧ l = mkBlockLabel fnName k
  | [], .nil, _, _, hdrStart, bodyStart, _, prog, nextLbl', h => by
    simp only [List.length_nil, allocBlockLabels, compileTBlocks, Option.some.injEq,
      Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨Nat.le_refl _, List.nodup_nil, fun l hl => by simp [Kraken.Program.labels] at hl⟩
  | ts :: sig, .cons b bs, nv, lblStack, hdrStart, bodyStart, hsep, prog, nextLbl', h => by
    simp only [List.length_cons] at hsep h
    simp only [allocBlockLabels, compileTBlocks] at h
    cases hb : compileTFlat fnName tmpBase numSlots fb b (nv + ts.length) lblStack bodyStart with
    | none => simp [hb] at h
    | some resB =>
      rcases resB with ⟨cB, nl1⟩
      simp only [hb] at h
      have hB := compileTFlat_labels_range b (nv + ts.length) lblStack bodyStart hb
      have hsep' : (hdrStart + 1) + sig.length ≤ nl1 := by
        have := hB.1; omega
      cases hbs : compileTBlocks fnName tmpBase numSlots fb bs nv lblStack
          (allocBlockLabels fnName nv (hdrStart + 1) sig.length) nl1 with
      | none => simp [hbs] at h
      | some resBs =>
        rcases resBs with ⟨cBs, nl2⟩
        simp only [hbs, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hBs := compileTBlocks_labels_range bs nv lblStack (hdrStart + 1) nl1 hsep' hbs
        refine ⟨Nat.le_trans hB.1 hBs.1, ?_, ?_⟩
        · rw [program_labels_cons_label, program_labels_append, List.nodup_cons]
          refine ⟨?_, nodup_append_of_disjoint hB.2.1 hBs.2.1 ?_⟩
          · intro hm
            rw [List.mem_append] at hm
            rcases hm with hmB | hmBs
            · obtain ⟨k, hk1, _, heq⟩ := hB.2.2 _ hmB
              have ⟨_, hk⟩ := mkBlockLabel_inj heq
              omega
            · obtain ⟨k, hkrange, heq⟩ := hBs.2.2 _ hmBs
              have ⟨_, hk⟩ := mkBlockLabel_inj heq
              rcases hkrange with ⟨hk1, _⟩ | ⟨hk1, _⟩ <;> omega
          · intro l hlB hlBs
            obtain ⟨k1, hk1lo, hk1hi, rfl⟩ := hB.2.2 l hlB
            obtain ⟨k2, hkrange, heq⟩ := hBs.2.2 _ hlBs
            have ⟨_, hk⟩ := mkBlockLabel_inj heq
            rcases hkrange with ⟨_, hk2hi⟩ | ⟨hk2lo, _⟩ <;> omega
        · intro l hl
          rw [program_labels_cons_label, program_labels_append, List.mem_cons,
            List.mem_append] at hl
          simp only [List.length_cons]
          rcases hl with rfl | hlB | hlBs
          · exact ⟨hdrStart, Or.inl ⟨Nat.le_refl _, by omega⟩, rfl⟩
          · obtain ⟨k, hklo, hkhi, heq⟩ := hB.2.2 l hlB
            exact ⟨k, Or.inr ⟨hklo, Nat.lt_of_lt_of_le hkhi hBs.1⟩, heq⟩
          · obtain ⟨k, hkrange, heq⟩ := hBs.2.2 l hlBs
            rcases hkrange with ⟨hklo, hkhi⟩ | ⟨hklo, hkhi⟩
            · exact ⟨k, Or.inl ⟨by omega, by omega⟩, heq⟩
            · exact ⟨k, Or.inr ⟨Nat.le_trans hB.1 hklo, hkhi⟩, heq⟩
end

/-- Every label emitted by `compileTFlatFn f` is of the form `mkBlockLabel f.name k` and
all labels in `prog` are pairwise distinct. -/
theorem compileTFlatFn_labels_unique_and_prefixed {f : TFlatFn} {prog : Program}
    (h : compileTFlatFn f = some prog) :
    (Kraken.Program.labels prog).Nodup ∧
    ∀ l ∈ Kraken.Program.labels prog, ∃ k, l = mkBlockLabel f.name k := by
  unfold compileTFlatFn at h
  cases hs : emitStoreRegsToSlots argRegs 0 f.as.length with
  | none => simp [hs] at h
  | some storeArgs =>
    cases hb : compileTFlat f.name (fnVarSlots f) (fnNumSlots f) (fnFrameBytes f)
        f.body f.as.length [] 0 with
    | none => simp [hs, hb] at h
    | some res =>
      rcases res with ⟨codeBody, nl'⟩
      simp only [hs, hb, Option.some.injEq] at h
      subst h
      have hr := compileTFlat_labels_range f.body f.as.length [] 0 hb
      have hlab : Kraken.Program.labels
          (emitAddSpImm .sp .sp (-(fnFrameBytes f : Int)) ++
           emitStoreSlot .ra (fnNumSlots f) ++ storeArgs ++ codeBody) =
          Kraken.Program.labels codeBody := by
        simp [program_labels_append,
          (isStraightRv32im_emitAddSpImm .sp .sp _).2.1,
          (isStraightRv32im_emitStoreSlot .ra _).2.1,
          (isStraightRv32im_emitStoreRegsToSlots hs).2.1]
      rw [hlab]
      exact ⟨hr.2.1, fun l hl => let ⟨k, _, _, heq⟩ := hr.2.2 l hl; ⟨k, heq⟩⟩

/-- All labels emitted by `compileTFlatFn f` are pairwise distinct (`Nodup`). -/
theorem compileTFlatFn_labels_unique {f : TFlatFn} {prog : Program}
    (h : compileTFlatFn f = some prog) :
    (Kraken.Program.labels prog).Nodup :=
  (compileTFlatFn_labels_unique_and_prefixed h).1

private theorem compileTFlatModule_labels_mem {fns : List TFlatFn} {prog : Program}
    (h : compileTFlatModule fns = some prog) :
    ∀ l ∈ Kraken.Program.labels prog,
      ∃ f ∈ fns, l = f.name ∨ ∃ k, l = mkBlockLabel f.name k := by
  induction fns generalizing prog with
  | nil =>
    simp only [compileTFlatModule, Option.some.injEq] at h
    subst h; intro l hl; simp [Kraken.Program.labels] at hl
  | cons f rest ih =>
    simp only [compileTFlatModule] at h
    cases hf : compileTFlatFn f with
    | none => simp [hf] at h
    | some cF =>
      cases hr : compileTFlatModule rest with
      | none => simp [hf, hr] at h
      | some cR =>
        simp only [hf, hr, Option.some.injEq] at h
        subst h
        intro l hl
        rw [program_labels_cons_label, program_labels_append, List.mem_cons,
          List.mem_append] at hl
        rcases hl with rfl | hlF | hlR
        · exact ⟨f, List.mem_cons_self .., Or.inl rfl⟩
        · obtain ⟨k, hk⟩ := (compileTFlatFn_labels_unique_and_prefixed hf).2 l hlF
          exact ⟨f, List.mem_cons_self .., Or.inr ⟨k, hk⟩⟩
        · obtain ⟨g, hg, hgl⟩ := ih hr l hlR
          exact ⟨g, List.mem_cons_of_mem _ hg, hgl⟩

private theorem compileTFlatModule_labels_unique_aux :
    ∀ {fns : List TFlatFn} {prog : Program},
      (fns.map TFlatFn.name).Nodup →
      (∀ f1 ∈ fns, ∀ f2 ∈ fns, noInternalCollision f1.name f2.name = true) →
      compileTFlatModule fns = some prog →
      (Kraken.Program.labels prog).Nodup
  | [], _, _, _, h => by
    simp only [compileTFlatModule, Option.some.injEq] at h
    subst h; exact List.nodup_nil
  | f :: rest, prog, hnd, hnocoll, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    simp only [compileTFlatModule] at h
    cases hf : compileTFlatFn f with
    | none => simp [hf] at h
    | some cF =>
      cases hr : compileTFlatModule rest with
      | none => simp [hf, hr] at h
      | some cR =>
        simp only [hf, hr, Option.some.injEq] at h
        subst h
        have hF := compileTFlatFn_labels_unique_and_prefixed hf
        have hR := compileTFlatModule_labels_unique_aux hnd.2
          (fun f1 hf1 f2 hf2 => hnocoll f1 (List.mem_cons_of_mem _ hf1)
            f2 (List.mem_cons_of_mem _ hf2)) hr
        rw [program_labels_cons_label, program_labels_append, List.nodup_cons]
        refine ⟨?_, nodup_append_of_disjoint hF.1 hR ?_⟩
        · intro hm
          rw [List.mem_append] at hm
          rcases hm with hmF | hmR
          · obtain ⟨k, heq⟩ := hF.2 _ hmF
            exact mkBlockLabel_ne_of_noInternalCollision
              (hnocoll f (List.mem_cons_self ..) f (List.mem_cons_self ..)) heq
          · obtain ⟨g, hg, hgl⟩ := compileTFlatModule_labels_mem hr _ hmR
            rcases hgl with heq | ⟨k, heq⟩
            · exact hnd.1 g hg heq.symm
            · exact mkBlockLabel_ne_of_noInternalCollision
                (hnocoll g (List.mem_cons_of_mem _ hg) f (List.mem_cons_self ..)) heq
        · intro l hlF hlR
          obtain ⟨k1, rfl⟩ := hF.2 l hlF
          obtain ⟨g, hg, hgl⟩ := compileTFlatModule_labels_mem hr _ hlR
          rcases hgl with heq | ⟨k2, heq⟩
          · exact mkBlockLabel_ne_of_noInternalCollision
              (hnocoll f (List.mem_cons_self ..) g (List.mem_cons_of_mem _ hg)) heq.symm
          · have ⟨hfg, _⟩ := mkBlockLabel_inj heq
            exact hnd.1 g hg hfg.symm

/-- All labels emitted by `compileTFlatModule fns` are pairwise distinct (`Nodup`) whenever
`checkTFlatModule fns = true`. -/
theorem compileTFlatModule_labels_unique {fns : List TFlatFn} {prog : Program}
    (hchk : checkTFlatModule fns = true) (h : compileTFlatModule fns = some prog) :
    (Kraken.Program.labels prog).Nodup := by
  simp only [checkTFlatModule, Bool.and_eq_true, List.all_eq_true] at hchk
  exact compileTFlatModule_labels_unique_aux (listNodup_nodup hchk.1.1) hchk.1.2 h

/-! ## 7. Completeness on Checked Inputs (`check = true → compile = some _`) -/

private theorem emitLoadArg_isSome_of_check {rd : Reg} {t : Ty} {a : Arg K t}
    {slotOf : Nat → Nat} (h : checkRv32Arg t a = true) :
    (emitLoadArg rd t a slotOf).isSome = true := by
  cases a with
  | var idx =>
    simp only [checkRv32Arg] at h
    simp [emitLoadArg, h]
  | imm c =>
    simp only [checkRv32Arg, Bool.and_eq_true] at h
    cases hw : rv32ValToWord t c with
    | none => simp [hw] at h
    | some w => simp [emitLoadArg, h.1, hw]

private theorem emitBinOp_isSome_of_check {t : Ty} {a b : Arg K t} {body : List Directive}
    {dstSlot : Nat} {slotOf : Nat → Nat}
    (ha : checkRv32Arg t a = true) (hb : checkRv32Arg t b = true) :
    (emitBinOp t a b body dstSlot slotOf).isSome = true := by
  have h0 := emitLoadArg_isSome_of_check (rd := .t0) (slotOf := slotOf) ha
  have h1 := emitLoadArg_isSome_of_check (rd := .t1) (slotOf := slotOf) hb
  cases e0 : emitLoadArg .t0 t a slotOf <;> simp [e0] at h0
  cases e1 : emitLoadArg .t1 t b slotOf <;> simp [e1] at h1
  simp [emitBinOp, e0, e1]

private theorem emitUnOp_isSome_of_check {t : Ty} {a : Arg K t} {body : List Directive}
    {dstSlot : Nat} {slotOf : Nat → Nat}
    (ha : checkRv32Arg t a = true) :
    (emitUnOp t a body dstSlot slotOf).isSome = true := by
  have h0 := emitLoadArg_isSome_of_check (rd := .t0) (slotOf := slotOf) ha
  cases e0 : emitLoadArg .t0 t a slotOf <;> simp [e0] at h0
  simp [emitUnOp, e0]

private theorem emitOp_isSome_of_check {sig rs : List Ty} {code : OpCode sig rs}
    {args : Tup (Arg K) sig} {dstSlot : Nat} {slotOf : Nat → Nat}
    (hsup : rv32SupportedOp code = true) (hargs : checkRv32Args args = true) :
    (emitOp code args [dstSlot] slotOf).isSome = true := by
  cases code with
  | copy t =>
    rcases args with ⟨a, ⟨⟩⟩
    simp only [checkRv32Args, Bool.and_true] at hargs
    exact emitUnOp_isSome_of_check hargs
  | add t | sub t | mul t | and t | or t | xor t | shl t | lshr t | ashr t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    simp only [checkRv32Args, Bool.and_eq_true, Bool.and_true] at hargs
    cases t with
    | bool =>
      first | exact absurd hsup (by decide) | exact emitBinOp_isSome_of_check hargs.1 hargs.2
    | bits n =>
      match n with
      | 8 | 16 | 32 => exact emitBinOp_isSome_of_check hargs.1 hargs.2
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
      | _ + 33 => cases hsup
    | float _ | pair _ _ => cases hsup
  | neg t | not t =>
    rcases args with ⟨a, ⟨⟩⟩
    simp only [checkRv32Args, Bool.and_true] at hargs
    cases t with
    | bool =>
      first | exact absurd hsup (by decide) | exact emitUnOp_isSome_of_check hargs
    | bits n =>
      match n with
      | 8 | 16 | 32 => exact emitUnOp_isSome_of_check hargs
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
      | _ + 33 => cases hsup
    | float _ | pair _ _ => cases hsup
  | udiv n | sdiv n | urem n | srem n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    simp only [checkRv32Args, Bool.and_eq_true, Bool.and_true] at hargs
    match n with
    | 8 | 16 | 32 => exact emitBinOp_isSome_of_check hargs.1 hargs.2
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
    | _ + 33 => cases hsup
  | cmp o t m hm =>
    rcases args with ⟨a, b, ⟨⟩⟩
    simp only [checkRv32Args, Bool.and_eq_true, Bool.and_true] at hargs
    cases t with
    | bits n =>
      match n with
      | 8 | 16 | 32 => exact emitBinOp_isSome_of_check hargs.1 hargs.2
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
      | _ + 33 => cases hsup
    | bool | float _ | pair _ _ => cases hsup
  | select t =>
    rcases args with ⟨c, a, b, ⟨⟩⟩
    simp only [checkRv32Args, Bool.and_eq_true, Bool.and_true] at hargs
    have h0 := emitLoadArg_isSome_of_check (rd := .t0) (slotOf := slotOf) hargs.1
    have h1 := emitLoadArg_isSome_of_check (rd := .t1) (slotOf := slotOf) hargs.2.1
    have h2 := emitLoadArg_isSome_of_check (rd := .t2) (slotOf := slotOf) hargs.2.2
    cases e0 : emitLoadArg .t0 .bool c slotOf <;> simp [e0] at h0
    cases e1 : emitLoadArg .t1 t a slotOf <;> simp [e1] at h1
    cases e2 : emitLoadArg .t2 t b slotOf <;> simp [e2] at h2
    dsimp only [emitOp]
    rw [e0, e1, e2]
    rfl
  | ofBool n =>
    rcases args with ⟨c, ⟨⟩⟩
    simp only [checkRv32Args, Bool.and_true] at hargs
    match n with
    | 8 | 16 | 32 => exact emitUnOp_isSome_of_check hargs
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
    | _ + 33 => cases hsup
  | zext m n =>
    rcases args with ⟨a, ⟨⟩⟩
    simp only [checkRv32Args, Bool.and_true] at hargs
    match m with
    | 8 =>
      match n with
      | 16 | 32 | 64 => exact emitUnOp_isSome_of_check hargs
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
      | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47
      | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63
      | _ + 65 => cases hsup
    | 16 =>
      match n with
      | 32 | 64 => exact emitUnOp_isSome_of_check hargs
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
      | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47
      | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63
      | _ + 65 => cases hsup
    | 32 =>
      match n with
      | 64 => exact emitUnOp_isSome_of_check hargs
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
      | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47
      | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63
      | _ + 65 => cases hsup
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
    | _ + 33 => cases hsup
  | sext m n =>
    rcases args with ⟨a, ⟨⟩⟩
    simp only [checkRv32Args, Bool.and_true] at hargs
    match m with
    | 8 =>
      match n with
      | 16 | 32 => exact emitUnOp_isSome_of_check hargs
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
      | _ + 33 => cases hsup
    | 16 =>
      match n with
      | 32 => exact emitUnOp_isSome_of_check hargs
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
      | _ + 33 => cases hsup
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | _ + 17 => cases hsup
  | trunc m n =>
    rcases args with ⟨a, ⟨⟩⟩
    simp only [checkRv32Args, Bool.and_true] at hargs
    match m with
    | 64 =>
      match n with
      | 32 | 16 | 8 => exact emitUnOp_isSome_of_check hargs
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
      | _ + 33 => cases hsup
    | 32 =>
      match n with
      | 16 | 8 => exact emitUnOp_isSome_of_check hargs
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | _ + 17 => cases hsup
    | 16 =>
      match n with
      | 8 => exact emitUnOp_isSome_of_check hargs
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 9 => cases hsup
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
    | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47
    | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63
    | _ + 65 => cases hsup
  | _ => cases hsup

private theorem emitLoadHeap_isSome_of_check {t : Ty} {a : Arg K i64} {dstSlot : Nat}
    {slotOf : Nat → Nat} (ht : rv32LoadLegalTy t = true) (ha : checkRv32Arg i64 a = true) :
    (emitLoadHeap t a dstSlot slotOf).isSome = true := by
  have h0 := emitLoadArg_isSome_of_check (rd := .t0) (slotOf := slotOf) ha
  cases e0 : emitLoadArg .t0 i64 a slotOf <;> simp [e0] at h0
  cases t with
  | bool => simp [emitLoadHeap, e0]
  | bits n =>
    match n with
    | 8 | 16 | 32 => simp [emitLoadHeap, e0]
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
    | _ + 33 => cases ht
  | float _ | pair _ _ => cases ht

private theorem emitStoreHeap_isSome_of_check {t : Ty} {v : Arg K t} {a : Arg K i64}
    {slotOf : Nat → Nat} (ht : rv32StoreLegalTy t = true)
    (hv : checkRv32Arg t v = true) (ha : checkRv32Arg i64 a = true) :
    (emitStoreHeap t v a slotOf).isSome = true := by
  cases t with
  | bits n =>
    match n with
    | 32 =>
      have h0 := emitLoadArg_isSome_of_check (rd := .t0) (slotOf := slotOf) ha
      have h1 := emitLoadArg_isSome_of_check (rd := .t1) (slotOf := slotOf) hv
      cases e0 : emitLoadArg .t0 i64 a slotOf <;> simp [e0] at h0
      cases e1 : emitLoadArg .t1 (.bits 32) v slotOf <;> simp [e1] at h1
      simp [emitStoreHeap, e0, e1]
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
    | _ + 33 => cases ht
  | bool | float _ | pair _ _ => cases ht

private theorem emitStoreRegsToSlots_isSome :
    ∀ {regs : List Reg} {slot n : Nat},
      n ≤ regs.length → (emitStoreRegsToSlots regs slot n).isSome = true
  | _, _, 0, _ => by simp [emitStoreRegsToSlots]
  | [], _, _ + 1, h => by simp at h
  | r :: rs, slot, n + 1, h => by
    have h' : n ≤ rs.length := by simp at h; omega
    have ih := emitStoreRegsToSlots_isSome (regs := rs) (slot := slot + 1) h'
    cases e : emitStoreRegsToSlots rs (slot + 1) n <;> simp [e] at ih
    simp [emitStoreRegsToSlots, e]

private theorem emitLoadArgsToRegs_isSome {slotOf : Nat → Nat} :
    ∀ {regs : List Reg} {ts : List Ty} {args : Tup (Arg K) ts},
      ts.length ≤ regs.length → checkRv32Args args = true →
      (emitLoadArgsToRegs slotOf regs args).isSome = true
  | _, [], (), _, _ => by simp [emitLoadArgsToRegs]
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | r :: rs, t :: ts, (a, as), hlen, hchk => by
    simp only [checkRv32Args, Bool.and_eq_true] at hchk
    have h0 := emitLoadArg_isSome_of_check (rd := r) (slotOf := slotOf) hchk.1
    have hrest := emitLoadArgsToRegs_isSome (slotOf := slotOf) (regs := rs)
      (by simp at hlen; omega) hchk.2
    cases e0 : emitLoadArg r t a slotOf <;> simp [e0] at h0
    cases er : emitLoadArgsToRegs slotOf rs as <;> simp [er] at hrest
    simp [emitLoadArgsToRegs, e0, er]

private theorem emitArgsToTmp_isSome {slotOf : Nat → Nat} :
    ∀ {ts : List Ty} {args : Tup (Arg K) ts} (tmpSlot : Nat),
      checkRv32Args args = true → (emitArgsToTmp slotOf args tmpSlot).isSome = true
  | [], (), _, _ => rfl
  | t :: _, (a, as), tmpSlot, hchk => by
    simp only [checkRv32Args, Bool.and_eq_true] at hchk
    have h0 := emitLoadArg_isSome_of_check (rd := .t0) (slotOf := slotOf) hchk.1
    have hrest := emitArgsToTmp_isSome (slotOf := slotOf) (tmpSlot + 1) hchk.2
    cases e0 : emitLoadArg .t0 t a slotOf <;> simp [e0] at h0
    cases er : emitArgsToTmp slotOf as (tmpSlot + 1) <;> simp [er] at hrest
    simp [emitArgsToTmp, e0, er]

private theorem listGet?_isSome_of_lt {α : Type} :
    ∀ {xs : List α} {i : Nat}, i < xs.length → (listGet? xs i).isSome = true
  | [], _, h => by simp at h
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, h => listGet?_isSome_of_lt (xs := xs) (by simp at h; omega)

private theorem lt_of_listGet?_isSome {α : Type} :
    ∀ {xs : List α} {i : Nat} {x : α}, listGet? xs i = some x → i < xs.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, i + 1, _, h => Nat.succ_lt_succ (lt_of_listGet?_isSome h)

private theorem pushTypes_length {α : Type} :
    ∀ (xs acc : List α), (pushTypes xs acc).length = xs.length + acc.length
  | [], acc => by simp [pushTypes]
  | x :: xs, acc => by
    simp only [pushTypes, pushTypes_length xs (x :: acc), List.length_cons]
    omega

mutual
private theorem compileTFlat_isSome_of_check (fnName : Sym) (tmpBase numSlots fb : Nat)
    {allowed : List SigEntry} {rs : List Ty} (hrs : rs.length ≤ 8) :
    ∀ (tf : TFlat rs) (Γ : List Ty) (Δ : List (List Ty))
      (nv : Nat) (lblStack : List (Label × Nat)) (nextLbl : Nat),
      lblStack.length = Δ.length →
      tf.wfCheck Γ Δ = true →
      checkTFlat allowed tf = true →
      (compileTFlat fnName tmpBase numSlots fb tf nv lblStack nextLbl).isSome = true
  | .let_ (ts := ts) op k, Γ, Δ, nv, lblStack, nextLbl, hlen, hwf, hchk => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    simp only [checkTFlat, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hsup, hts1⟩, _⟩, hargs⟩, hkchk⟩
    have hrange : rangeFrom nv ts.length = [nv] := by rw [hts1]; rfl
    have hop := emitOp_isSome_of_check (dstSlot := nv) (slotOf := slotOfDepth nv) hsup hargs
    have hk := compileTFlat_isSome_of_check fnName tmpBase numSlots fb hrs k (pushTypes ts Γ) Δ
      (nv + ts.length) lblStack nextLbl hlen hwf.2 hkchk
    simp only [compileTFlat, hrange]
    cases eop : emitOp op.code op.args [nv] (slotOfDepth nv) <;> simp [eop] at hop
    cases ek : compileTFlat fnName tmpBase numSlots fb k (nv + ts.length) lblStack nextLbl <;>
      simp [ek] at hk
    rfl
  | .load t a k, Γ, Δ, nv, lblStack, nextLbl, hlen, hwf, hchk => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    simp only [checkTFlat, Bool.and_eq_true] at hchk
    have hl := emitLoadHeap_isSome_of_check (dstSlot := nv) (slotOf := slotOfDepth nv)
      hchk.1.1 hchk.1.2
    have hk := compileTFlat_isSome_of_check fnName tmpBase numSlots fb hrs k (t :: Γ) Δ
      (nv + 1) lblStack nextLbl hlen hwf.2 hchk.2
    simp only [compileTFlat]
    cases el : emitLoadHeap t a nv (slotOfDepth nv) <;> simp [el] at hl
    cases ek : compileTFlat fnName tmpBase numSlots fb k (nv + 1) lblStack nextLbl <;>
      simp [ek] at hk
    rfl
  | .store v a k, Γ, Δ, nv, lblStack, nextLbl, hlen, hwf, hchk => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    simp only [checkTFlat, Bool.and_eq_true] at hchk
    have hs := emitStoreHeap_isSome_of_check (slotOf := slotOfDepth nv)
      hchk.1.1.1 hchk.1.1.2 hchk.1.2
    have hk := compileTFlat_isSome_of_check fnName tmpBase numSlots fb hrs k Γ Δ
      nv lblStack nextLbl hlen hwf.2 hchk.2
    simp only [compileTFlat]
    cases es : emitStoreHeap _ v a (slotOfDepth nv) <;> simp [es] at hs
    cases ek : compileTFlat fnName tmpBase numSlots fb k nv lblStack nextLbl <;> simp [ek] at hk
    rfl
  | .call g (as := as) bs args k _, Γ, Δ, nv, lblStack, nextLbl, hlen, hwf, hchk => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    simp only [checkTFlat, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨has8, hbs8⟩, _⟩, _⟩, _⟩, hargs⟩, hkchk⟩
    have ha := emitLoadArgsToRegs_isSome (slotOf := slotOfDepth nv) (regs := argRegs) has8 hargs
    have hr := emitStoreRegsToSlots_isSome (regs := retRegs) (slot := nv) hbs8
    have hk := compileTFlat_isSome_of_check fnName tmpBase numSlots fb hrs k (pushTypes bs Γ) Δ
      (nv + bs.length) lblStack nextLbl hlen hwf.2 hkchk
    simp only [compileTFlat]
    cases ea : emitLoadArgsToRegs (slotOfDepth nv) argRegs args <;> simp [ea] at ha
    cases er : emitStoreRegsToSlots retRegs nv bs.length <;> simp [er] at hr
    cases ek : compileTFlat fnName tmpBase numSlots fb k (nv + bs.length) lblStack nextLbl <;>
      simp [ek] at hk
    rfl
  | .jnz c t e, Γ, Δ, nv, lblStack, nextLbl, hlen, hwf, hchk => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    simp only [checkTFlat, Bool.and_eq_true] at hchk
    have hc := emitLoadArg_isSome_of_check (rd := .t0) (slotOf := slotOfDepth nv) hchk.1.1
    have he := compileTFlat_isSome_of_check fnName tmpBase numSlots fb hrs e Γ Δ nv lblStack
      (nextLbl + 1) hlen hwf.2 hchk.2
    simp only [compileTFlat]
    cases ec : emitLoadArg .t0 .bool c (slotOfDepth nv) <;> simp [ec] at hc
    cases ee : compileTFlat fnName tmpBase numSlots fb e nv lblStack (nextLbl + 1) with
    | none => simp [ee] at he
    | some resE =>
      rcases resE with ⟨cE, nl1⟩
      have ht := compileTFlat_isSome_of_check fnName tmpBase numSlots fb hrs t Γ Δ nv lblStack
        nl1 hlen hwf.1.2 hchk.1.2
      cases et : compileTFlat fnName tmpBase numSlots fb t nv lblStack nl1 <;> simp [et] at ht
      simp [et]
  | .jump j args, Γ, Δ, nv, lblStack, nextLbl, hlen, hwf, hchk => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    simp only [checkTFlat, Bool.and_eq_true] at hchk
    have hjlt : j < lblStack.length := by
      rw [hlen]
      cases hg : listGet? Δ j with
      | none => simp [hg] at hwf
      | some _ => exact lt_of_listGet?_isSome hg
    have hl := listGet?_isSome_of_lt hjlt
    have hm := emitArgsToTmp_isSome (slotOf := slotOfDepth nv) (args := args) tmpBase hchk.2
    simp only [compileTFlat, emitParallelArgMoves]
    cases el : listGet? lblStack j <;> simp [el] at hl
    cases em : emitArgsToTmp (slotOfDepth nv) args tmpBase <;> simp [em] at hm
    rfl
  | .ret vs, _, _, nv, _, _, _, _, hchk => by
    simp only [checkTFlat] at hchk
    have hr := emitLoadArgsToRegs_isSome (slotOf := slotOfDepth nv) (regs := retRegs) hrs hchk
    simp only [compileTFlat]
    cases er : emitLoadArgsToRegs (slotOfDepth nv) retRegs vs <;> simp [er] at hr
    rfl
  | .exit _ _, _, _, _, _, _, _, _, hchk => by cases hchk
  | .hlt, _, _, _, _, _, _, _, _ => rfl
  | .group (sig := sig) bodies k, Γ, Δ, nv, lblStack, nextLbl, hlen, hwf, hchk => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    simp only [checkTFlat, Bool.and_eq_true] at hchk
    have hlen' : (pushTypes (allocBlockLabels fnName nv nextLbl sig.length) lblStack).length =
        (pushTypes sig Δ).length := by
      rw [pushTypes_length, pushTypes_length, allocBlockLabels_length, hlen]
    have hk := compileTFlat_isSome_of_check fnName tmpBase numSlots fb hrs k Γ (pushTypes sig Δ) nv
      (pushTypes (allocBlockLabels fnName nv nextLbl sig.length) lblStack)
      (nextLbl + sig.length) hlen' hwf.2 hchk.2
    simp only [compileTFlat]
    cases ek : compileTFlat fnName tmpBase numSlots fb k nv
        (pushTypes (allocBlockLabels fnName nv nextLbl sig.length) lblStack)
        (nextLbl + sig.length) with
    | none => simp [ek] at hk
    | some resK =>
      rcases resK with ⟨cK, nl2⟩
      have hb := compileTBlocks_isSome_of_check fnName tmpBase numSlots fb hrs bodies Γ
        (pushTypes sig Δ) nv
        (pushTypes (allocBlockLabels fnName nv nextLbl sig.length) lblStack)
        (allocBlockLabels fnName nv nextLbl sig.length) nl2
        hlen' (allocBlockLabels_length _ _ _ _) hwf.1 hchk.1.2
      cases eb : compileTBlocks fnName tmpBase numSlots fb bodies nv
          (pushTypes (allocBlockLabels fnName nv nextLbl sig.length) lblStack)
          (allocBlockLabels fnName nv nextLbl sig.length) nl2 <;> simp [eb] at hb
      simp [eb]

private theorem compileTBlocks_isSome_of_check (fnName : Sym) (tmpBase numSlots fb : Nat)
    {allowed : List SigEntry} {rs : List Ty} (hrs : rs.length ≤ 8) :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (Γ : List Ty) (Δ : List (List Ty))
      (nv : Nat) (lblStack entries : List (Label × Nat)) (nextLbl : Nat),
      lblStack.length = Δ.length →
      entries.length = sig.length →
      bs.wfCheck Γ Δ = true →
      checkTBlocks allowed bs = true →
      (compileTBlocks fnName tmpBase numSlots fb bs nv lblStack entries nextLbl).isSome = true
  | [], .nil, _, _, _, _, [], _, _, _, _, _ => rfl
  | [], .nil, _, _, _, _, _ :: _, _, _, he, _, _ => by simp at he
  | _ :: _, .cons _ _, _, _, _, _, [], _, _, he, _, _ => by simp at he
  | ts :: sig, .cons b bs, Γ, Δ, nv, lblStack, (lbl, db) :: rest, nextLbl,
      hlen, he, hwf, hchk => by
    simp only [TBlocks.wfCheck, Bool.and_eq_true] at hwf
    simp only [checkTBlocks, Bool.and_eq_true] at hchk
    have hb := compileTFlat_isSome_of_check fnName tmpBase numSlots fb hrs b (pushTypes ts Γ) Δ
      (nv + ts.length) lblStack nextLbl hlen hwf.1 hchk.1
    simp only [compileTBlocks]
    cases eb : compileTFlat fnName tmpBase numSlots fb b (nv + ts.length) lblStack nextLbl with
    | none => simp [eb] at hb
    | some resB =>
      rcases resB with ⟨cB, nl1⟩
      have hbs := compileTBlocks_isSome_of_check fnName tmpBase numSlots fb hrs bs Γ Δ nv
        lblStack rest nl1 hlen (by simp at he; omega) hwf.2 hchk.2
      cases ebs : compileTBlocks fnName tmpBase numSlots fb bs nv lblStack rest nl1 <;>
        simp [ebs] at hbs
      simp [ebs]
end

/-- Every function passing `checkTFlatFn` compiles successfully (`some prog`). -/
theorem compileTFlatFn_isSome_of_check {allowed : List SigEntry} {f : TFlatFn}
    (h : checkTFlatFn allowed f = true) :
    (compileTFlatFn f).isSome = true := by
  simp only [checkTFlatFn, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨_, _⟩, has8⟩, hrs8⟩, hwf⟩, hbody⟩
  have hst := emitStoreRegsToSlots_isSome (regs := argRegs) (slot := 0) has8
  have hb := compileTFlat_isSome_of_check f.name (fnVarSlots f) (fnNumSlots f) (fnFrameBytes f)
    hrs8 f.body (pushTypes f.as []) [] f.as.length [] 0 rfl hwf hbody
  unfold compileTFlatFn
  dsimp only
  cases es : emitStoreRegsToSlots argRegs 0 f.as.length <;> simp [es] at hst
  cases eb : compileTFlat f.name (fnVarSlots f) (fnNumSlots f) (fnFrameBytes f)
      f.body f.as.length [] 0 <;> simp [eb] at hb
  rfl

private theorem compileTFlatModule_isSome_of_acyclic :
    ∀ {allowed : List SigEntry} {fns : List TFlatFn},
      checkTFlatFnsAcyclic allowed fns = true →
      (compileTFlatModule fns).isSome = true
  | _, [], _ => rfl
  | allowed, f :: rest, h => by
    simp only [checkTFlatFnsAcyclic, Bool.and_eq_true] at h
    have hf := compileTFlatFn_isSome_of_check h.1
    have hr := compileTFlatModule_isSome_of_acyclic h.2
    simp only [compileTFlatModule]
    cases ef : compileTFlatFn f <;> simp [ef] at hf
    cases er : compileTFlatModule rest <;> simp [er] at hr
    rfl

/-- Every module passing `checkTFlatModule` compiles successfully (`some prog`). -/
theorem compileTFlatModule_isSome_of_check {fns : List TFlatFn}
    (h : checkTFlatModule fns = true) :
    (compileTFlatModule fns).isSome = true := by
  simp only [checkTFlatModule, Bool.and_eq_true] at h
  exact compileTFlatModule_isSome_of_acyclic h.2

/-! ## 8. Closed Labels (`usedLabels ⊆ labels`) & Exact Acyclic Stack Bounds -/

private theorem program_usedLabels_append (p1 p2 : Program) :
    Program.usedLabels (p1 ++ p2) = Program.usedLabels p1 ++ Program.usedLabels p2 := by
  simp [Program.usedLabels, List.flatMap_append]

private theorem listGet?_mem {α : Type} :
    ∀ {xs : List α} {i : Nat} {x : α}, listGet? xs i = some x → x ∈ xs
  | [], _, _, h => by cases h
  | a :: _, 0, _, h => by
    simp only [listGet?, Option.some.injEq] at h; subst h; exact List.mem_cons_self ..
  | _ :: xs, i + 1, _, h => List.mem_cons_of_mem _ (listGet?_mem h)

private theorem mem_pushTypes_iff {α : Type} :
    ∀ {xs acc : List α} {x : α}, x ∈ pushTypes xs acc ↔ x ∈ xs ∨ x ∈ acc
  | [], acc, x => by simp [pushTypes]
  | a :: xs, acc, x => by
    simp only [pushTypes, mem_pushTypes_iff, List.mem_cons]
    constructor
    · rintro (hxs | rfl | hacc)
      · exact Or.inl (Or.inr hxs)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hacc
    · rintro ((rfl | hxs) | hacc)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hxs
      · exact Or.inr (Or.inr hacc)

mutual
private theorem compileTFlat_usedLabels_mem {fnName : Sym} {tmpBase numSlots fb : Nat}
    {rs : List Ty} :
    ∀ (tf : TFlat rs) (nv : Nat) (lblStack : List (Label × Nat)) (nextLbl : Nat)
      {prog : Program} {nextLbl' : Nat},
      compileTFlat fnName tmpBase numSlots fb tf nv lblStack nextLbl = some (prog, nextLbl') →
      ∀ l ∈ Program.usedLabels prog,
        l ∈ Kraken.Program.labels prog ∨
        l ∈ lblStack.map Prod.fst ∨
        l ∈ flatCallees tf
  | .let_ (ts := ts) op k, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hop : emitOp op.code op.args (rangeFrom nv ts.length) (slotOfDepth nv) with
    | none => simp [hop] at h
    | some cOp =>
      cases hk : compileTFlat fnName tmpBase numSlots fb k (nv + ts.length) lblStack nextLbl with
      | none => simp [hop, hk] at h
      | some res =>
        rcases res with ⟨cK, nl'⟩
        simp only [hop, hk, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro l hl
        rw [program_usedLabels_append, (isStraightRv32im_emitOp hop).2.2, List.nil_append] at hl
        rcases compileTFlat_usedLabels_mem k (nv + ts.length) lblStack nextLbl hk l hl with
          h1 | h2 | h3
        · exact Or.inl (by rw [program_labels_append]; exact List.mem_append_right _ h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
  | .load t a k, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hl : emitLoadHeap t a nv (slotOfDepth nv) with
    | none => simp [hl] at h
    | some cL =>
      cases hk : compileTFlat fnName tmpBase numSlots fb k (nv + 1) lblStack nextLbl with
      | none => simp [hl, hk] at h
      | some res =>
        rcases res with ⟨cK, nl'⟩
        simp only [hl, hk, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro l hlu
        rw [program_usedLabels_append, (isStraightRv32im_emitLoadHeap hl).2.2,
          List.nil_append] at hlu
        rcases compileTFlat_usedLabels_mem k (nv + 1) lblStack nextLbl hk l hlu with h1 | h2 | h3
        · exact Or.inl (by rw [program_labels_append]; exact List.mem_append_right _ h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
  | .store v a k, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hs : emitStoreHeap _ v a (slotOfDepth nv) with
    | none => simp [hs] at h
    | some cS =>
      cases hk : compileTFlat fnName tmpBase numSlots fb k nv lblStack nextLbl with
      | none => simp [hs, hk] at h
      | some res =>
        rcases res with ⟨cK, nl'⟩
        simp only [hs, hk, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro l hlu
        rw [program_usedLabels_append, (isStraightRv32im_emitStoreHeap hs).2.2,
          List.nil_append] at hlu
        rcases compileTFlat_usedLabels_mem k nv lblStack nextLbl hk l hlu with h1 | h2 | h3
        · exact Or.inl (by rw [program_labels_append]; exact List.mem_append_right _ h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
  | .call g bs args k _, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases ha : emitLoadArgsToRegs (slotOfDepth nv) argRegs args with
    | none => simp [ha] at h
    | some cA =>
      cases hr : emitStoreRegsToSlots retRegs nv bs.length with
      | none => simp [ha, hr] at h
      | some cR =>
        cases hk : compileTFlat fnName tmpBase numSlots fb k (nv + bs.length) lblStack nextLbl with
        | none => simp [ha, hr, hk] at h
        | some res =>
          rcases res with ⟨cK, nl'⟩
          simp only [ha, hr, hk, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          intro l hlu
          have hJal : Program.usedLabels [.instr ⟨.JAL .ra (.label g)⟩] = [g] := rfl
          rw [program_usedLabels_append, program_usedLabels_append, program_usedLabels_append,
            (isStraightRv32im_emitLoadArgsToRegs ha).2.2,
            (isStraightRv32im_emitStoreRegsToSlots hr).2.2, hJal] at hlu
          simp only [List.nil_append, List.append_nil, List.mem_append,
            List.mem_singleton] at hlu
          rcases hlu with rfl | hlk
          · exact Or.inr (Or.inr (List.mem_cons_self ..))
          · rcases compileTFlat_usedLabels_mem k (nv + bs.length) lblStack nextLbl hk l hlk with
              h1 | h2 | h3
            · exact Or.inl (by rw [program_labels_append]; exact List.mem_append_right _ h1)
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
  | .jnz c t e, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hc : emitLoadArg .t0 .bool c (slotOfDepth nv) with
    | none => simp [hc] at h
    | some cC =>
      cases he : compileTFlat fnName tmpBase numSlots fb e nv lblStack (nextLbl + 1) with
      | none => simp [hc, he] at h
      | some resE =>
        rcases resE with ⟨cE, nl1⟩
        simp only [hc, he] at h
        cases ht : compileTFlat fnName tmpBase numSlots fb t nv lblStack nl1 with
        | none => simp [ht] at h
        | some resT =>
          rcases resT with ⟨cT, nl2⟩
          simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          intro l hlu
          simp only [program_usedLabels_append, (isStraightRv32im_emitLoadArg hc).2.2,
            List.nil_append, List.mem_append] at hlu
          have hBne : Program.usedLabels
              [.instr ⟨.BNE .t0 .x0 (.label (mkBlockLabel fnName nextLbl))⟩] =
              [mkBlockLabel fnName nextLbl] := rfl
          have hLbl : Program.usedLabels [.label (mkBlockLabel fnName nextLbl)] = [] := rfl
          rw [hBne, hLbl] at hlu
          simp only [List.mem_singleton, List.not_mem_nil, or_false] at hlu
          rcases hlu with (rfl | hlE) | hlT
          · exact Or.inl (by
              simp only [program_labels_append, program_labels_cons_label, List.mem_append,
                List.mem_cons, true_or, or_true])
          · rcases compileTFlat_usedLabels_mem e nv lblStack (nextLbl + 1) he l hlE with
              h1 | h2 | h3
            · exact Or.inl (by
                simp only [program_labels_append, List.mem_append, h1, true_or, or_true])
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (by simp [flatCallees, h3]))
          · rcases compileTFlat_usedLabels_mem t nv lblStack nl1 ht l hlT with h1 | h2 | h3
            · exact Or.inl (by
                simp only [program_labels_append, List.mem_append, h1, or_true])
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (by simp [flatCallees, h3]))
  | .jump j args, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hl : listGet? lblStack j with
    | none => simp [hl] at h
    | some entry =>
      rcases entry with ⟨lbl, dstBase⟩
      simp only [hl] at h
      cases hm : emitParallelArgMoves args (slotOfDepth nv) dstBase tmpBase with
      | none => simp [hm] at h
      | some cM =>
        simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro l hlu
        have hJal : Program.usedLabels [.instr ⟨.JAL .x0 (.label lbl)⟩] = [lbl] := rfl
        rw [program_usedLabels_append, (isStraightRv32im_emitParallelArgMoves hm).2.2,
          hJal, List.nil_append] at hlu
        simp only [List.mem_singleton] at hlu
        subst hlu
        exact Or.inr (Or.inl (List.mem_map.mpr ⟨(l, dstBase), listGet?_mem hl, rfl⟩))
  | .ret vs, nv, _, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hr : emitLoadArgsToRegs (slotOfDepth nv) retRegs vs with
    | none => simp [hr] at h
    | some cR =>
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      intro l hlu
      have hJalr : Program.usedLabels [.instr ⟨.JALR .x0 .ra (.int64 0)⟩] = [] := rfl
      rw [program_usedLabels_append, program_usedLabels_append, program_usedLabels_append,
        (isStraightRv32im_emitLoadArgsToRegs hr).2.2,
        (isStraightRv32im_emitLoadSlot .ra numSlots).2.2,
        (isStraightRv32im_emitAddSpImm .sp .sp (fb : Int)).2.2, hJalr] at hlu
      simp at hlu
  | .exit _ _, _, _, _, _, _, h => by cases h
  | .hlt, _, _, _, prog, _, h => by
    simp only [compileTFlat, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    intro l hlu
    dsimp only [Program.usedLabels, Directive.usedLabels, Instr.usedLabels,
      Operation.usedLabels] at hlu
    cases hlu
  | .group (sig := sig) bodies k, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hk : compileTFlat fnName tmpBase numSlots fb k nv
        (pushTypes (allocBlockLabels fnName nv nextLbl sig.length) lblStack)
        (nextLbl + sig.length) with
    | none => simp [hk] at h
    | some resK =>
      rcases resK with ⟨cK, nl2⟩
      simp only [hk] at h
      cases hb : compileTBlocks fnName tmpBase numSlots fb bodies nv
          (pushTypes (allocBlockLabels fnName nv nextLbl sig.length) lblStack)
          (allocBlockLabels fnName nv nextLbl sig.length) nl2 with
      | none => simp [hb] at h
      | some resB =>
        rcases resB with ⟨cB, nl3⟩
        simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hhdr : ∀ e ∈ allocBlockLabels fnName nv nextLbl sig.length,
            e.1 ∈ Kraken.Program.labels cB :=
          compileTBlocks_headers_in_labels bodies nv _ _ nl2 hb
        intro l hlu
        rw [program_usedLabels_append, List.mem_append] at hlu
        rcases hlu with hlK | hlB
        · rcases compileTFlat_usedLabels_mem k nv _ _ hk l hlK with h1 | h2 | h3
          · exact Or.inl (by rw [program_labels_append]; exact List.mem_append_left _ h1)
          · rw [List.mem_map] at h2
            obtain ⟨e, he, rfl⟩ := h2
            rcases mem_pushTypes_iff.mp he with heNew | heOld
            · exact Or.inl
                (by rw [program_labels_append]; exact List.mem_append_right _ (hhdr e heNew))
            · exact Or.inr (Or.inl (List.mem_map.mpr ⟨e, heOld, rfl⟩))
          · exact Or.inr (Or.inr (by simp [flatCallees, h3]))
        · rcases compileTBlocks_usedLabels_mem bodies nv _ _ nl2 hb l hlB with h1 | h2 | h3
          · exact Or.inl (by rw [program_labels_append]; exact List.mem_append_right _ h1)
          · rw [List.mem_map] at h2
            obtain ⟨e, he, rfl⟩ := h2
            rcases mem_pushTypes_iff.mp he with heNew | heOld
            · exact Or.inl
                (by rw [program_labels_append]; exact List.mem_append_right _ (hhdr e heNew))
            · exact Or.inr (Or.inl (List.mem_map.mpr ⟨e, heOld, rfl⟩))
          · exact Or.inr (Or.inr (by simp [flatCallees, h3]))

private theorem compileTBlocks_headers_in_labels {fnName : Sym} {tmpBase numSlots fb : Nat}
    {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (nv : Nat)
      (lblStack entries : List (Label × Nat)) (nextLbl : Nat)
      {prog : Program} {nextLbl' : Nat},
      compileTBlocks fnName tmpBase numSlots fb bs nv lblStack entries nextLbl =
        some (prog, nextLbl') →
      ∀ e ∈ entries, e.1 ∈ Kraken.Program.labels prog
  | _, .nil, _, _, [], _, _, _, h => by intro e he; cases he
  | _, .nil, _, _, _ :: _, _, _, _, h => by cases h
  | _, .cons _ _, _, _, [], _, _, _, h => by cases h
  | _, .cons (ts := ts) b bs, nv, lblStack, (lbl, db) :: rest, nextLbl, prog, nextLbl', h => by
    simp only [compileTBlocks] at h
    cases hb : compileTFlat fnName tmpBase numSlots fb b (nv + ts.length) lblStack nextLbl with
    | none => simp [hb] at h
    | some resB =>
      rcases resB with ⟨cB, nl1⟩
      simp only [hb] at h
      cases hbs : compileTBlocks fnName tmpBase numSlots fb bs nv lblStack rest nl1 with
      | none => simp [hbs] at h
      | some resBs =>
        rcases resBs with ⟨cBs, nl2⟩
        simp only [hbs, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro e he
        rw [program_labels_cons_label, program_labels_append, List.mem_cons, List.mem_append]
        rcases List.mem_cons.mp he with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr (Or.inr
            (compileTBlocks_headers_in_labels bs nv lblStack rest nl1 hbs e hrest))

private theorem compileTBlocks_usedLabels_mem {fnName : Sym} {tmpBase numSlots fb : Nat}
    {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (nv : Nat)
      (lblStack entries : List (Label × Nat)) (nextLbl : Nat)
      {prog : Program} {nextLbl' : Nat},
      compileTBlocks fnName tmpBase numSlots fb bs nv lblStack entries nextLbl =
        some (prog, nextLbl') →
      ∀ l ∈ Program.usedLabels prog,
        l ∈ Kraken.Program.labels prog ∨
        l ∈ lblStack.map Prod.fst ∨
        l ∈ blocksCallees bs
  | _, .nil, _, _, [], _, _, _, h => by
    simp only [compileTBlocks, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; intro l hl; cases hl
  | _, .nil, _, _, _ :: _, _, _, _, h => by cases h
  | _, .cons _ _, _, _, [], _, _, _, h => by cases h
  | _, .cons (ts := ts) b bs, nv, lblStack, (lbl, db) :: rest, nextLbl, prog, nextLbl', h => by
    simp only [compileTBlocks] at h
    cases hb : compileTFlat fnName tmpBase numSlots fb b (nv + ts.length) lblStack nextLbl with
    | none => simp [hb] at h
    | some resB =>
      rcases resB with ⟨cB, nl1⟩
      simp only [hb] at h
      cases hbs : compileTBlocks fnName tmpBase numSlots fb bs nv lblStack rest nl1 with
      | none => simp [hbs] at h
      | some resBs =>
        rcases resBs with ⟨cBs, nl2⟩
        simp only [hbs, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro l hlu
        have hlab0 : Program.usedLabels [.label lbl] = [] := rfl
        have hcons : Program.usedLabels (.label lbl :: (cB ++ cBs)) =
            Program.usedLabels cB ++ Program.usedLabels cBs := by
          simp [Program.usedLabels, Directive.usedLabels, List.flatMap_append]
        rw [hcons, List.mem_append] at hlu
        rcases hlu with hlB | hlBs
        · rcases compileTFlat_usedLabels_mem b (nv + ts.length) lblStack nextLbl hb l hlB with
            h1 | h2 | h3
          · exact Or.inl (by
              rw [program_labels_cons_label, program_labels_append]
              exact List.mem_cons_of_mem _ (List.mem_append_left _ h1))
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (by simp [blocksCallees, h3]))
        · rcases compileTBlocks_usedLabels_mem bs nv lblStack rest nl1 hbs l hlBs with
            h1 | h2 | h3
          · exact Or.inl (by
              rw [program_labels_cons_label, program_labels_append]
              exact List.mem_cons_of_mem _ (List.mem_append_right _ h1))
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (by simp [blocksCallees, h3]))
end

mutual
private theorem flatCallees_in_allowed {allowed : List SigEntry} {rs : List Ty} :
    ∀ (tf : TFlat rs), checkTFlat allowed tf = true →
      ∀ g ∈ flatCallees tf, g ∈ allowed.map Prod.fst
  | .let_ _ k, h => by
    simp only [checkTFlat, Bool.and_eq_true] at h
    exact flatCallees_in_allowed k h.2
  | .load _ _ k, h => by
    simp only [checkTFlat, Bool.and_eq_true] at h
    exact flatCallees_in_allowed k h.2
  | .store _ _ k, h => by
    simp only [checkTFlat, Bool.and_eq_true] at h
    exact flatCallees_in_allowed k h.2
  | .call g as_bs args k _, h => by
    simp only [checkTFlat, Bool.and_eq_true, List.any_eq_true, SigEntry.beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨s, hs, heq⟩⟩, _⟩, hk⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact List.mem_map.mpr ⟨s, hs, congrArg Prod.fst heq.symm⟩
    · exact flatCallees_in_allowed k hk x hx'
  | .jnz _ t e, h => by
    simp only [checkTFlat, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_append.mp hx with ht | he
    · exact flatCallees_in_allowed t h.1.2 x ht
    · exact flatCallees_in_allowed e h.2 x he
  | .jump _ _, _ => fun _ hx => nomatch hx
  | .ret _, _ => fun _ hx => nomatch hx
  | .exit _ _, h => by cases h
  | .hlt, _ => fun _ hx => nomatch hx
  | .group bodies k, h => by
    simp only [checkTFlat, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_append.mp hx with hb | hk
    · exact blocksCallees_in_allowed bodies h.1.2 x hb
    · exact flatCallees_in_allowed k h.2 x hk

private theorem blocksCallees_in_allowed {allowed : List SigEntry} {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig), checkTBlocks allowed bs = true →
      ∀ g ∈ blocksCallees bs, g ∈ allowed.map Prod.fst
  | _, .nil, _ => fun _ hx => nomatch hx
  | _, .cons b bs, h => by
    simp only [checkTBlocks, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_append.mp hx with hb | hbs
    · exact flatCallees_in_allowed b h.1 x hb
    · exact blocksCallees_in_allowed bs h.2 x hbs
end

private theorem compileTFlatFn_usedLabels_mem {f : TFlatFn} {prog : Program}
    (h : compileTFlatFn f = some prog) :
    ∀ l ∈ Program.usedLabels prog, l ∈ Kraken.Program.labels prog ∨ l ∈ flatCallees f.body := by
  unfold compileTFlatFn at h
  cases hs : emitStoreRegsToSlots argRegs 0 f.as.length with
  | none => simp [hs] at h
  | some storeArgs =>
    cases hb : compileTFlat f.name (fnVarSlots f) (fnNumSlots f) (fnFrameBytes f)
        f.body f.as.length [] 0 with
    | none => simp [hs, hb] at h
    | some res =>
      rcases res with ⟨codeBody, nl'⟩
      simp only [hs, hb, Option.some.injEq] at h
      subst h
      intro l hlu
      simp only [program_usedLabels_append,
        (isStraightRv32im_emitAddSpImm .sp .sp _).2.2,
        (isStraightRv32im_emitStoreSlot .ra _).2.2,
        (isStraightRv32im_emitStoreRegsToSlots hs).2.2, List.nil_append] at hlu
      rcases compileTFlat_usedLabels_mem f.body f.as.length [] 0 hb l hlu with h1 | h2 | h3
      · exact Or.inl (by simp [program_labels_append, h1])
      · cases h2
      · exact Or.inr h3

private theorem compileTFlatModule_fnNames_in_labels :
    ∀ {fns : List TFlatFn} {prog : Program},
      compileTFlatModule fns = some prog →
      ∀ f ∈ fns, f.name ∈ Kraken.Program.labels prog
  | [], _, _, _, hf => nomatch hf
  | f :: rest, prog, h, g, hg => by
    simp only [compileTFlatModule] at h
    cases hf : compileTFlatFn f with
    | none => simp [hf] at h
    | some cF =>
      cases hr : compileTFlatModule rest with
      | none => simp [hf, hr] at h
      | some cR =>
        simp only [hf, hr, Option.some.injEq] at h
        subst h
        rw [program_labels_cons_label, program_labels_append]
        rcases List.mem_cons.mp hg with rfl | hrest
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _
            (List.mem_append_right _ (compileTFlatModule_fnNames_in_labels hr g hrest))

private theorem compileTFlatModule_usedLabels_aux :
    ∀ {allowed : List SigEntry} {fns : List TFlatFn} {prog : Program},
      checkTFlatFnsAcyclic allowed fns = true →
      compileTFlatModule fns = some prog →
      ∀ l ∈ Program.usedLabels prog,
        l ∈ Kraken.Program.labels prog ∨ l ∈ allowed.map Prod.fst
  | _, [], _, _, h => by
    simp only [compileTFlatModule, Option.some.injEq] at h
    subst h; intro l hl; cases hl
  | allowed, f :: rest, prog, hchk, h => by
    simp only [checkTFlatFnsAcyclic, Bool.and_eq_true] at hchk
    simp only [compileTFlatModule] at h
    cases hf : compileTFlatFn f with
    | none => simp [hf] at h
    | some cF =>
      cases hr : compileTFlatModule rest with
      | none => simp [hf, hr] at h
      | some cR =>
        simp only [hf, hr, Option.some.injEq] at h
        subst h
        intro l hlu
        have hcons : Program.usedLabels (.label f.name :: (cF ++ cR)) =
            Program.usedLabels cF ++ Program.usedLabels cR := by
          simp [Program.usedLabels, Directive.usedLabels, List.flatMap_append]
        rw [hcons, List.mem_append] at hlu
        rcases hlu with hlF | hlR
        · rcases compileTFlatFn_usedLabels_mem hf l hlF with h1 | h2
          · exact Or.inl (by
              rw [program_labels_cons_label, program_labels_append]
              exact List.mem_cons_of_mem _ (List.mem_append_left _ h1))
          · simp only [checkTFlatFn, Bool.and_eq_true] at hchk
            exact Or.inr (flatCallees_in_allowed f.body hchk.1.2 l h2)
        · rcases compileTFlatModule_usedLabels_aux hchk.2 hr l hlR with h1 | h2
          · exact Or.inl (by
              rw [program_labels_cons_label, program_labels_append]
              exact List.mem_cons_of_mem _ (List.mem_append_right _ h1))
          · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
              List.mem_singleton] at h2
            rcases h2 with h2a | rfl
            · exact Or.inr h2a
            · exact Or.inl (by rw [program_labels_cons_label]; exact List.mem_cons_self ..)

/-- Every label referenced anywhere in `compileTFlatModule fns` is defined in
`(compileTFlatModule fns).labels` whenever `checkTFlatModule fns = true`. -/
theorem compileTFlatModule_usedLabels_subset {fns : List TFlatFn} {prog : Program}
    (hchk : checkTFlatModule fns = true) (h : compileTFlatModule fns = some prog) :
    Program.usedLabels prog ⊆ Kraken.Program.labels prog := by
  simp only [checkTFlatModule, Bool.and_eq_true] at hchk
  intro l hl
  rcases compileTFlatModule_usedLabels_aux hchk.2 h l hl with h1 | h2
  · exact h1
  · cases h2

private theorem checkTFlatFnsAcyclic_split :
    ∀ (seen rest pre : List TFlatFn) (f : TFlatFn) (post : List TFlatFn),
      checkTFlatFnsAcyclic (seen.map fun h => (h.name, h.as, h.rs)) rest = true →
      rest = pre ++ f :: post →
      checkTFlatFn ((seen ++ pre).map fun h => (h.name, h.as, h.rs)) f = true
  | _, [], pre, _, _, _, hsplit => by cases pre <;> simp at hsplit
  | seen, g :: rest, [], f, post, hchk, hsplit => by
    simp only [List.nil_append, List.cons.injEq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    simp only [checkTFlatFnsAcyclic, Bool.and_eq_true] at hchk
    simpa [List.append_nil] using hchk.1
  | seen, g :: rest, g' :: pre', f, post, hchk, hsplit => by
    simp only [List.cons_append, List.cons.injEq] at hsplit
    rcases hsplit with ⟨rfl, hrest⟩
    simp only [checkTFlatFnsAcyclic, Bool.and_eq_true] at hchk
    have hnext := hchk.2
    rw [show (seen.map fun h => (h.name, h.as, h.rs)) ++ [(g.name, g.as, g.rs)] =
        (seen ++ [g]).map (fun h => (h.name, h.as, h.rs)) by simp] at hnext
    have ih := checkTFlatFnsAcyclic_split (seen ++ [g]) rest pre' f post hnext hrest
    simpa [List.append_assoc] using ih

private theorem findFlatFn_mem_and_name :
    ∀ {fns : List TFlatFn} {g : Sym} {f : TFlatFn},
      findFlatFn fns g = some f → f ∈ fns ∧ f.name = g
  | [], _, _, h => by cases h
  | x :: rest, g, f, h => by
    simp only [findFlatFn] at h
    split at h
    · next heq =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self .., beq_iff_eq.mp heq⟩
    · have ⟨hm, hn⟩ := findFlatFn_mem_and_name h
      exact ⟨List.mem_cons_of_mem _ hm, hn⟩

private theorem findFlatFn_eq_of_mem_nodup {fns : List TFlatFn} {f : TFlatFn}
    (hnd : (fns.map TFlatFn.name).Nodup) (hf : f ∈ fns) :
    findFlatFn fns f.name = some f := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
  exact findFlatFn_of_append_nodup hnd

private theorem calleesBound_stabilizes {fns : List TFlatFn}
    (hchk : checkTFlatModule fns = true) :
    ∀ (k : Nat) (f : TFlatFn),
      f ∈ fns.take k →
      ∀ (fuel : Nat), k ≤ fuel →
        calleesBound fns fuel (flatCallees f.body) = calleesBound fns k (flatCallees f.body) := by
  simp only [checkTFlatModule, Bool.and_eq_true] at hchk
  have hnd : (fns.map TFlatFn.name).Nodup := listNodup_nodup hchk.1.1
  have hacyc := hchk.2
  intro k
  induction k with
  | zero => intro f hf; simp at hf
  | succ k ih =>
    intro f hf fuel hge
    have hsplit_all : ∀ {g : TFlatFn}, g ∈ fns.take (k + 1) →
        ∀ c ∈ flatCallees g.body, ∃ callee ∈ fns.take k, findFlatFn fns c = some callee := by
      intro g hg c hc
      rw [List.mem_iff_getElem] at hg
      obtain ⟨i, hi, rfl⟩ := hg
      have hi_lt : i < fns.length := by simp at hi; omega
      have hik : i ≤ k := by simp at hi; omega
      have hfull : fns = fns.take i ++ fns[i] :: fns.drop (i + 1) := by
        rw [← List.drop_eq_getElem_cons hi_lt, List.take_append_drop]
      have hfnchk := checkTFlatFnsAcyclic_split [] fns (fns.take i) fns[i] (fns.drop (i + 1))
        (by simpa using hacyc) hfull
      simp only [List.nil_append, checkTFlatFn, Bool.and_eq_true] at hfnchk
      have heq_elem : (fns.take (k + 1))[i] = fns[i] := List.getElem_take
      rw [heq_elem] at hc
      have hc' : c ∈ (fns.take i).map TFlatFn.name := by
        have hm := flatCallees_in_allowed fns[i].body hfnchk.2 c hc
        simpa [List.map_map, Function.comp_def] using hm
      rw [List.mem_map] at hc'
      obtain ⟨callee, hcal_mem, rfl⟩ := hc'
      have hcal_fns : callee ∈ fns := List.mem_of_mem_take hcal_mem
      have hcal_takek : callee ∈ fns.take k := by
        have hsub : fns.take i = (fns.take k).take i := by
          rw [List.take_take, Nat.min_eq_left hik]
        rw [hsub] at hcal_mem
        exact List.mem_of_mem_take hcal_mem
      exact ⟨callee, hcal_takek, findFlatFn_eq_of_mem_nodup hnd hcal_fns⟩
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp only [calleesBound]
      apply listMaxBy_congr
      intro c hc
      obtain ⟨callee, hcal_k, hfind⟩ := hsplit_all hf c hc
      rw [hfind]
      dsimp only
      rw [ih callee hcal_k fuel' (by omega)]

/-- In any checked acyclic module `fns`, every direct call `g ∈ flatCallees f.body` resolves to
an internal function `callee ∈ fns` whose static stack bound plus `fnFrameBytes f` fits within
`fnStackBound fns f`. -/
theorem fnStackBound_callee_le {fns : List TFlatFn} (hchk : checkTFlatModule fns = true)
    {f : TFlatFn} (hf : f ∈ fns) {g : Sym} (hg : g ∈ flatCallees f.body) :
    ∃ callee ∈ fns,
      findFlatFn fns g = some callee ∧
      fnFrameBytes f + fnStackBound fns callee ≤ fnStackBound fns f := by
  have hchk' := hchk
  simp only [checkTFlatModule, Bool.and_eq_true] at hchk'
  have hnd : (fns.map TFlatFn.name).Nodup := listNodup_nodup hchk'.1.1
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hf
  have hfnchk := checkTFlatFnsAcyclic_split [] fns pre f post (by simpa using hchk'.2) hsplit
  simp only [List.nil_append, checkTFlatFn, Bool.and_eq_true] at hfnchk
  have hg' : g ∈ pre.map TFlatFn.name := by
    have hm := flatCallees_in_allowed f.body hfnchk.2 g hg
    simpa [List.map_map, Function.comp_def] using hm
  rw [List.mem_map] at hg'
  obtain ⟨callee, hcal_pre, rfl⟩ := hg'
  have hcal_fns : callee ∈ fns := by rw [hsplit]; exact List.mem_append_left _ hcal_pre
  have hfind : findFlatFn fns callee.name = some callee := findFlatFn_eq_of_mem_nodup hnd hcal_fns
  refine ⟨callee, hcal_fns, hfind, ?_⟩
  unfold fnStackBound
  have hstab := calleesBound_stabilizes hchk fns.length callee
    (by simpa [List.take_length] using hcal_fns) (fns.length + 1) (Nat.le_succ _)
  have hle : fnFrameBytes callee + calleesBound fns fns.length (flatCallees callee.body) ≤
      calleesBound fns (fns.length + 1) (flatCallees f.body) := by
    simp only [calleesBound]
    refine Nat.le_trans (Nat.le_of_eq ?_) (listMaxBy_le hg)
    simp [hfind]
  omega

/-! ## 9. Kernel-Reducible Smoke Checks & Axiom Hygiene (`<= std3`) -/

private def smokeLeafFn : TFlatFn :=
  { name := "leaf_add"
    as := [.bits 32, .bits 32]
    rs := [.bits 32]
    body :=
      .let_ ⟨.add (.bits 32), (.var 1, .var 0, ())⟩
        (.ret (.var 0, ())) }

private def smokeCallerFn : TFlatFn :=
  { name := "caller_loop"
    as := [.bits 32]
    rs := [.bits 32]
    body :=
      .group (sig := [[.bits 32, .bits 32]])
        (.cons
          (.let_ ⟨.cmp .eq (.bits 32) .bool rfl, (.var 1, .imm 0#32, ())⟩
            (.jnz (.var 0)
              (.ret (.var 1, ()))
              (.call "leaf_add" (as := [.bits 32, .bits 32]) [.bits 32] (.var 1, .imm 1#32, ())
                (.let_ ⟨.sub (.bits 32), (.var 3, .imm 1#32, ())⟩
                  (.jump (ts := [.bits 32, .bits 32]) 0 (.var 0, .var 1, ()))))))
          .nil)
        (.jump (ts := [.bits 32, .bits 32]) 0 (.var 0, .imm 0#32, ())) }

private def smokeMod : List TFlatFn := [smokeLeafFn, smokeCallerFn]

example : checkTFlatModule smokeMod = true := rfl
example : (compileTFlatModule smokeMod).isSome = true := rfl
example : moduleStackBounds smokeMod = [("leaf_add", 16), ("caller_loop", 64)] := rfl

/-- info: 'LeanQbe.T.Rv32.compileTFlatFn_labels_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compileTFlatFn_labels_unique

/-- info: 'LeanQbe.T.Rv32.compileTFlatModule_labels_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compileTFlatModule_labels_unique

/-- info: 'LeanQbe.T.Rv32.compileTFlatFn_all_instrs_rv32im' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compileTFlatFn_all_instrs_rv32im

/-- info: 'LeanQbe.T.Rv32.compileTFlatModule_all_instrs_rv32im' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compileTFlatModule_all_instrs_rv32im

/-- info: 'LeanQbe.T.Rv32.compileTFlatFn_isSome_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compileTFlatFn_isSome_of_check

/-- info: 'LeanQbe.T.Rv32.compileTFlatModule_usedLabels_subset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compileTFlatModule_usedLabels_subset

/-- info: 'LeanQbe.T.Rv32.fnStackBound_callee_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fnStackBound_callee_le

end LeanQbe.T.Rv32
