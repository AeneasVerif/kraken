module

public import LeanQbe.T.CopyWiden
import LeanQbe.T.ZeroPeelLemmas1
import LeanQbe.T.ZeroPeelLemmas2
import LeanQbe.T.ZeroPeelLemmas4
public import LeanQbe.T.Wf
import LeanQbe.T.TFlatShiftKitLemmas
public import LeanQbe.T.PassFlatKit
import LeanQbe.T.StepSimp
import LeanQbe.T.OptUtilLemmas

/-!
# WF, Inversion & Static Call-Closure Helpers for `LeanQbe.T.CopyWiden` (`Part 0b`)

Proves:
1. Shallow signature/jump matcher inversions (`matchIvShape_eq_some`, `castListTy_eq_some`,
   `matchJump0As_eq_some`).
2. `BaseOffEnvWf` invariant and `evalBaseOffOp_wf`.
3. WF and `CallsOk` preservation for `trySmallDisjointCopy`, `tryNormSmallFillSingle`, and
   `ZeroPeel.trySmallConstFillSingle`.
4. `widenFillVec16Single` inversion and syntactic WF preservation (`wfCheck_widenFillVec16Single`).
-/

set_option autoImplicit false

namespace LeanQbe.T

open TFlatShiftKit
open ZeroPeel

namespace CopyWiden

/-! ## Section 0: Shallow Loop-Signature & Jump Inversion Helpers -/

public theorem matchIvShape_eq_some {ts0 : List Ty} {is32 isTwo : Bool}
    (h : matchIvShape ts0 = some (is32, isTwo)) :
    ts0 = ivSig (ivW is32) isTwo := by
  cases ts0 with
  | nil => cases h
  | cons t0 tl =>
    cases tl with
    | nil =>
      dsimp only [matchIvShape] at h
      by_cases h32 : (t0 == i32) = true
      · rw [ite_eq_left h32] at h; cases h; rw [beq_iff_eq.mp h32]; rfl
      · rw [ite_eq_right h32] at h
        by_cases h64 : (t0 == i64) = true
        · rw [ite_eq_left h64] at h; cases h; rw [beq_iff_eq.mp h64]; rfl
        · rw [ite_eq_right h64] at h; cases h
    | cons t1 tl2 =>
      cases tl2 with
      | cons _ _ => cases h
      | nil =>
        dsimp only [matchIvShape] at h
        by_cases h32 : (t0 == i32 && t1 == i32) = true
        · rw [ite_eq_left h32] at h; cases h
          obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h32
          rw [beq_iff_eq.mp h0, beq_iff_eq.mp h1]; rfl
        · rw [ite_eq_right h32] at h
          by_cases h64 : (t0 == i64 && t1 == i64) = true
          · rw [ite_eq_left h64] at h; cases h
            obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h64
            rw [beq_iff_eq.mp h0, beq_iff_eq.mp h1]; rfl
          · rw [ite_eq_right h64] at h; cases h

public theorem castListTy_eq_some {f : List Ty → Type} {ts1 ts2 : List Ty}
    {x : f ts1} {y : f ts2} (h : castListTy ts1 ts2 x = some y) :
    ∃ hEq : ts1 = ts2, hEq ▸ x = y := by
  dsimp only [castListTy] at h
  cases hdec : listTyDecEq ts1 ts2 with
  | isFalse _ => rw [hdec] at h; cases h
  | isTrue hEq => rw [hdec] at h; subst hEq; cases h; exact ⟨rfl, rfl⟩

public theorem matchJump0As_eq_some {rs tsExpected : List Ty} {k : TFlat rs}
    {args : Tup (Arg K) tsExpected} (h : matchJump0As tsExpected k = some args) :
    k = .jump (ts := tsExpected) 0 args := by
  cases k with
  | @jump ts j a =>
    dsimp only [matchJump0As] at h
    by_cases hj : (j == 0) = true
    · rw [ite_eq_left hj] at h
      obtain rfl := beq_iff_eq.mp hj
      obtain ⟨rfl, rfl⟩ := castListTy_eq_some h
      rfl
    · rw [ite_eq_right hj] at h; cases h
  | _ => cases h

/-! ## Section 1: `BaseOffEnvWf` Invariant -/

public def BaseKeyOk (G : List Ty) (d : Nat) : BaseKey → Prop
  | .local lvl => lvl < d ∧ checkArg G i64 (.var (d - 1 - lvl)) = true
  | .param idx => checkArg G i64 (.var (d + idx)) = true

private theorem baseKeyOk_checkArg {G : List Ty} {d : Nat} {key : BaseKey}
    (h : BaseKeyOk G d key) : checkArg G i64 (baseKeyToArg d key) = true := by
  cases key with
  | «local» _ => exact h.2
  | param _ => exact h

private theorem baseKeyOk_push {G : List Ty} {t : Ty} {d : Nat} {key : BaseKey}
    (h : BaseKeyOk G d key) : BaseKeyOk (t :: G) (d + 1) key := by
  cases key with
  | «local» lvl =>
    refine ⟨by have := h.1; omega, ?_⟩
    rw [show d + 1 - 1 - lvl = (d - 1 - lvl) + 1 by have := h.1; omega]
    exact h.2
  | param idx =>
    dsimp only [BaseKeyOk] at h ⊢
    rw [show d + 1 + idx = (d + idx) + 1 by omega]
    exact h

public def BaseOffEnvWf (G : List Ty) (benv : BaseOffEnv) : Prop :=
  benv.size ≤ G.length ∧
  ∀ (lvl : Nat) (hl : lvl < benv.size) (key : BaseKey) (off : BitVec 64),
    benv[lvl] = some (key, off) → BaseKeyOk G benv.size key

public theorem baseOffEnvWf_empty {G : List Ty} : BaseOffEnvWf G #[] :=
  ⟨Nat.zero_le _, fun _ hl _ _ _ => by simp at hl⟩

private theorem resolveBaseOff_wf {G : List Ty} {benv : BaseOffEnv}
    (hWf : BaseOffEnvWf G benv) {a : Arg K i64} (ha : checkArg G i64 a = true)
    {key : BaseKey} {off : BitVec 64}
    (hr : resolveBaseOff benv a = some (key, off)) :
    BaseKeyOk G benv.size key := by
  cases a with
  | imm _ => cases hr
  | var idx =>
    dsimp only [K] at idx
    dsimp only [resolveBaseOff] at hr
    by_cases hlt : idx < benv.size
    · rw [ite_eq_left hlt] at hr
      have hLvlLt : benv.size - 1 - idx < benv.size := by omega
      rw [getElem!_pos benv (benv.size - 1 - idx) hLvlLt] at hr
      cases hE : benv[benv.size - 1 - idx]'hLvlLt with
      | some p =>
        rw [hE] at hr; cases hr
        exact hWf.2 (benv.size - 1 - idx) hLvlLt key off hE
      | none =>
        rw [hE] at hr; cases hr
        refine ⟨hLvlLt, ?_⟩
        rwa [show benv.size - 1 - (benv.size - 1 - idx) = idx by omega]
    · rw [ite_eq_right hlt] at hr; cases hr
      dsimp only [BaseKeyOk]
      rwa [show benv.size + (idx - benv.size) = idx by omega]

public theorem baseOffEnvWf_push {G : List Ty} {benv : BaseOffEnv}
    (hWf : BaseOffEnvWf G benv) (t : Ty) (entry : Option (BaseKey × BitVec 64))
    (hEntry : ∀ key off, entry = some (key, off) → BaseKeyOk G benv.size key) :
    BaseOffEnvWf (t :: G) (benv.push entry) := by
  refine ⟨by simp; have := hWf.1; omega, fun lvl hl key off he => ?_⟩
  by_cases hlt : lvl < benv.size
  · rw [Array.getElem_push_lt hlt] at he
    simpa [Array.size_push] using baseKeyOk_push (t := t) (hWf.2 lvl hlt key off he)
  · have hEq : lvl = benv.size := by simp at hl; omega
    subst hEq
    rw [Array.getElem_push_eq] at he
    simpa [Array.size_push] using baseKeyOk_push (t := t) (hEntry key off he)

public theorem baseOffEnvWf_push_nones {G : List Ty} {benv : BaseOffEnv}
    (hWf : BaseOffEnvWf G benv) : ∀ (ts : List Ty),
    BaseOffEnvWf (pushTypes ts G) (benv ++ (ts.map fun _ => none).toArray)
  | [] => by simpa [pushTypes] using hWf
  | t :: ts => by
    rw [pushTypes_cons_eq, List.map_cons, List.toArray_cons, ← Array.append_assoc]
    have h1 : BaseOffEnvWf (t :: G) (benv ++ #[none]) := by
      rw [← Array.push_eq_append]
      exact baseOffEnvWf_push hWf t none (fun _ _ h => by cases h)
    exact baseOffEnvWf_push_nones h1 ts

/-- Elimination helper for `evalBaseOffOp1 benv op = some (key, off)`. -/
public theorem evalBaseOffOp1_elim {benv : BaseOffEnv} {ts : List Ty} {op : Op K ts}
    {key : BaseKey} {off : BitVec 64} {P : {ts : List Ty} → Op K ts → Prop}
    (he : evalBaseOffOp1 benv op = some (key, off))
    (hCopy : ∀ (a : Arg K i64),
      resolveBaseOff benv a = some (key, off) → P ⟨.copy i64, (a, ())⟩)
    (hAddR : ∀ (a : Arg K i64) (c o' : BitVec 64),
      resolveBaseOff benv a = some (key, o') → off = o' + c → P ⟨.add i64, (a, .imm c, ())⟩)
    (hAddL : ∀ (c : BitVec 64) (b : Arg K i64) (o' : BitVec 64),
      resolveBaseOff benv b = some (key, o') → off = o' + c → P ⟨.add i64, (.imm c, b, ())⟩)
    (hSub : ∀ (a : Arg K i64) (c o' : BitVec 64),
      resolveBaseOff benv a = some (key, o') → off = o' - c → P ⟨.sub i64, (a, .imm c, ())⟩) :
    P op := by
  rcases op with ⟨code, args⟩
  cases code with
  | copy t =>
    dsimp only [evalBaseOffOp1] at he
    by_cases ht : t = i64
    · subst ht; rcases args with ⟨a, ⟨⟩⟩; rw [dite_eq_left rfl] at he; exact hCopy a he
    · rw [dite_eq_right ht] at he; cases he
  | add t =>
    dsimp only [evalBaseOffOp1] at he
    by_cases ht : t = i64
    · subst ht; rcases args with ⟨a, b, ⟨⟩⟩; rw [dite_eq_left rfl] at he
      cases a <;> cases b <;> dsimp only at he <;> try cases he
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at he
        obtain ⟨⟨k', o'⟩, hr', rfl, hO⟩ := he
        exact hAddR _ _ o' hr' hO.symm
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at he
        obtain ⟨⟨k', o'⟩, hr', rfl, hO⟩ := he
        exact hAddL _ _ o' hr' hO.symm
    · rw [dite_eq_right ht] at he; cases he
  | sub t =>
    dsimp only [evalBaseOffOp1] at he
    by_cases ht : t = i64
    · subst ht; rcases args with ⟨a, b, ⟨⟩⟩; rw [dite_eq_left rfl] at he
      cases b with
      | var _ => cases he
      | imm c =>
        dsimp only at he
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at he
        obtain ⟨⟨k', o'⟩, hr', rfl, hO⟩ := he
        exact hSub a c o' hr' hO.symm
    · rw [dite_eq_right ht] at he; cases he
  | _ => dsimp only [evalBaseOffOp1] at he; cases he

private theorem evalBaseOffOp1_wf {G : List Ty} {benv : BaseOffEnv}
    (hWf : BaseOffEnvWf G benv) {ts : List Ty} (op : Op K ts)
    (hOp : checkArgs G op.args = true) {key : BaseKey} {off : BitVec 64}
    (he : evalBaseOffOp1 benv op = some (key, off)) :
    BaseKeyOk G benv.size key := by
  refine evalBaseOffOp1_elim (P := fun {ts} (op' : Op K ts) => checkArgs G op'.args = true →
    BaseKeyOk G benv.size key) he ?_ ?_ ?_ ?_ hOp
  · intro a hr hA
    dsimp only [checkArgs] at hA; rw [Bool.and_true] at hA
    exact resolveBaseOff_wf hWf hA hr
  · intro a _ _ hr _ hA
    rw [checkArgs_pair_eq, Bool.and_eq_true] at hA; exact resolveBaseOff_wf hWf hA.1 hr
  · intro _ b _ hr _ hA
    rw [checkArgs_pair_eq, Bool.and_eq_true] at hA; exact resolveBaseOff_wf hWf hA.2 hr
  · intro a _ _ hr _ hA
    rw [checkArgs_pair_eq, Bool.and_eq_true] at hA; exact resolveBaseOff_wf hWf hA.1 hr

public theorem evalBaseOffOp_wf {G : List Ty} {benv : BaseOffEnv}
    (hWf : BaseOffEnvWf G benv) {ts : List Ty} (op : Op K ts)
    (hOp : checkArgs G op.args = true) :
    BaseOffEnvWf (pushTypes ts G) (benv ++ (evalBaseOffOp benv op).toArray) := by
  cases ts with
  | nil => exact baseOffEnvWf_push_nones hWf []
  | cons t ts' =>
    cases ts' with
    | cons t2 ts'' => exact baseOffEnvWf_push_nones hWf (t :: t2 :: ts'')
    | nil =>
      dsimp only [evalBaseOffOp]
      by_cases ht : (t == i64) = true
      · rw [ite_eq_left ht]
        obtain rfl := beq_iff_eq.mp ht
        rw [pushTypes_cons_eq, pushTypes_nil_eq]
        have hArr : ([evalBaseOffOp1 benv op]).toArray = #[evalBaseOffOp1 benv op] := rfl
        rw [hArr, ← Array.push_eq_append]
        exact baseOffEnvWf_push hWf i64 (evalBaseOffOp1 benv op) fun _ _ he =>
          evalBaseOffOp1_wf hWf op hOp he
      · rw [ite_eq_right ht]
        exact baseOffEnvWf_push_nones hWf [t]

/-! ## Section 2: `mkPtrOff`, `emitCopyChunk4`, `mkSmallDisjointCopy` WF & `CallsOk` -/

private theorem checkArg_i64_lvl {GLocal GOuter : List Ty} {lvl : Nat}
    (hLt : lvl < GLocal.length) (hTy : listGet? GLocal (GLocal.length - 1 - lvl) = some i64) :
    checkArg (GLocal ++ GOuter) i64 (.var (GLocal.length - 1 - lvl)) = true := by
  apply PassFlatKit.checkArg_var_of_listGet?
  rw [PassFlatKit.listGet?_append_left (by omega)]
  exact hTy

private theorem listGet?_append_lvl {GExtra GLocal : List Ty} {lvl : Nat}
    (_hLt : lvl < GLocal.length) (hTy : listGet? GLocal (GLocal.length - 1 - lvl) = some i64) :
    listGet? (GExtra ++ GLocal) ((GExtra ++ GLocal).length - 1 - lvl) = some i64 := by
  have hLt : lvl < GLocal.length := _hLt
  rw [List.length_append,
    show GExtra.length + GLocal.length - 1 - lvl = GExtra.length + (GLocal.length - 1 - lvl) by
      omega,
    listGet?_eq_getElem?, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, ← listGet?_eq_getElem?]
  exact hTy

private theorem wfCheck_mkPtrOff {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {ptrLvl byteOff : Nat} {norm0? : Option (Nat × BitVec 64)}
    {cont : Arg K i64 → Nat → TFlat rs} {GLocal : List Ty}
    (hPtrLt : ptrLvl < GLocal.length)
    (hPtrTy : listGet? GLocal (GLocal.length - 1 - ptrLvl) = some i64)
    (hNorm : ∀ bl off0, norm0? = some (bl, off0) →
      bl < GLocal.length ∧ listGet? GLocal (GLocal.length - 1 - bl) = some i64)
    (hCont : ∀ (GExtra : List Ty) (a : Arg K i64),
      checkArg (GExtra ++ GLocal ++ GOuter) i64 a = true →
      (cont a (GLocal.length + GExtra.length)).wfCheck (GExtra ++ GLocal ++ GOuter) D = true) :
    (mkPtrOff ptrLvl GLocal.length byteOff cont norm0?).wfCheck (GLocal ++ GOuter) D = true := by
  dsimp only [mkPtrOff]
  by_cases hb0 : (byteOff == 0) = true
  · rw [ite_eq_left hb0]
    cases hN : norm0? with
    | none =>
      simpa using hCont [] (.var (GLocal.length - 1 - ptrLvl)) (checkArg_i64_lvl hPtrLt hPtrTy)
    | some p =>
      rcases p with ⟨bl, off0⟩
      obtain ⟨hBlLt, hBlTy⟩ := hNorm bl off0 hN
      simp only [t_step_simp, and_true]
      exact ⟨checkArg_i64_lvl hBlLt hBlTy,
        by simpa using hCont [i64] (.var 0) (by simp [t_step_simp])⟩
  · rw [ite_eq_right hb0]
    simp only [t_step_simp, and_true]
    exact ⟨checkArg_i64_lvl hPtrLt hPtrTy,
      by simpa using hCont [i64] (.var 0) (by simp [t_step_simp])⟩

private theorem wfCheck_mkPtrOff_load_i64 {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {ptrLvl byteOff : Nat} {norm0? : Option (Nat × BitVec 64)}
    {cont : Nat → TFlat rs} {GLocal : List Ty}
    (hPtrLt : ptrLvl < GLocal.length)
    (hPtrTy : listGet? GLocal (GLocal.length - 1 - ptrLvl) = some i64)
    (hNorm : ∀ bl off0, norm0? = some (bl, off0) →
      bl < GLocal.length ∧ listGet? GLocal (GLocal.length - 1 - bl) = some i64)
    (hCont : ∀ (GEx : List Ty),
      (cont (GLocal.length + GEx.length)).wfCheck (((i64 :: GEx) ++ GLocal) ++ GOuter) D = true) :
    (mkPtrOff ptrLvl GLocal.length byteOff (fun a d1 => .load i64 a (cont d1)) norm0?).wfCheck
      (GLocal ++ GOuter) D = true := by
  refine wfCheck_mkPtrOff hPtrLt hPtrTy hNorm fun GE a ha => ?_
  simp only [t_step_simp]
  exact ⟨ha, by simpa [List.cons_append] using hCont GE⟩

private theorem wfCheck_mkPtrOff_store_i64 {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {dstLvl vLvl byteOff : Nat} {norm0? : Option (Nat × BitVec 64)}
    {cont : Nat → TFlat rs} {GLocal : List Ty}
    (hDstLt : dstLvl < GLocal.length)
    (hDstTy : listGet? GLocal (GLocal.length - 1 - dstLvl) = some i64)
    (hVLt : vLvl < GLocal.length)
    (hVTy : listGet? GLocal (GLocal.length - 1 - vLvl) = some i64)
    (hNorm : ∀ bl off0, norm0? = some (bl, off0) →
      bl < GLocal.length ∧ listGet? GLocal (GLocal.length - 1 - bl) = some i64)
    (hCont : ∀ (GEx : List Ty),
      (cont (GEx ++ GLocal).length).wfCheck ((GEx ++ GLocal) ++ GOuter) D = true) :
    (mkPtrOff dstLvl GLocal.length byteOff
      (fun b d' => .store (t := i64) (.var (d' - 1 - vLvl)) b (cont d'))
      norm0?).wfCheck (GLocal ++ GOuter) D = true := by
  refine wfCheck_mkPtrOff hDstLt hDstTy hNorm fun GE b hb => ?_
  simp only [t_step_simp]
  rw [show GLocal.length + GE.length = (GE ++ GLocal).length by simp; omega]
  exact ⟨checkArg_i64_lvl (by simp; omega) (listGet?_append_lvl hVLt hVTy), hb, hCont GE⟩

private theorem i64_lvl_up {GEx GLocal : List Ty} {lvl : Nat}
    (hLt : lvl < GLocal.length) (hTy : listGet? GLocal (GLocal.length - 1 - lvl) = some i64) :
    lvl < (GEx ++ GLocal).length ∧
    listGet? (GEx ++ GLocal) ((GEx ++ GLocal).length - 1 - lvl) = some i64 :=
  ⟨by rw [List.length_append]; omega, listGet?_append_lvl hLt hTy⟩

private theorem i64_var0_lvl (GPre GLocal : List Ty) :
    GLocal.length + GPre.length < ((i64 :: GPre) ++ GLocal).length ∧
    listGet? ((i64 :: GPre) ++ GLocal)
      (((i64 :: GPre) ++ GLocal).length - 1 - (GLocal.length + GPre.length)) = some i64 := by
  have hL : GLocal.length + GPre.length = (GPre ++ GLocal).length := by
    rw [List.length_append, Nat.add_comm]
  exact ⟨by rw [hL]; simp, by rw [show ((i64 :: GPre) ++ GLocal).length - 1 -
    (GLocal.length + GPre.length) = 0 by rw [hL]; simp]; rfl⟩

private theorem wfCheck_emitCopyChunk4 {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {srcLvl dstLvl byteOff : Nat} {srcNorm0? dstNorm0? : Option (Nat × BitVec 64)}
    {cont : Nat → TFlat rs} {GLocal : List Ty}
    (hSrcLt : srcLvl < GLocal.length)
    (hSrcTy : listGet? GLocal (GLocal.length - 1 - srcLvl) = some i64)
    (hDstLt : dstLvl < GLocal.length)
    (hDstTy : listGet? GLocal (GLocal.length - 1 - dstLvl) = some i64)
    (hSN : ∀ bl off0, srcNorm0? = some (bl, off0) →
      bl < GLocal.length ∧ listGet? GLocal (GLocal.length - 1 - bl) = some i64)
    (hDN : ∀ bl off0, dstNorm0? = some (bl, off0) →
      bl < GLocal.length ∧ listGet? GLocal (GLocal.length - 1 - bl) = some i64)
    (hCont : ∀ (GExtra : List Ty),
      (cont (GLocal.length + GExtra.length)).wfCheck (GExtra ++ GLocal ++ GOuter) D = true) :
    (emitCopyChunk4 srcLvl dstLvl byteOff GLocal.length cont srcNorm0? dstNorm0?).wfCheck
      (GLocal ++ GOuter) D = true := by
  dsimp only [emitCopyChunk4]
  refine wfCheck_mkPtrOff_load_i64 hSrcLt hSrcTy hSN fun GE1 => ?_
  let GL1 := (i64 :: GE1) ++ GLocal
  have hS1 := i64_lvl_up (GEx := i64 :: GE1) hSrcLt hSrcTy
  have hV0_1 := i64_var0_lvl GE1 GLocal
  rw [show GLocal.length + GE1.length + 1 = GL1.length by simp [GL1]; omega]
  refine wfCheck_mkPtrOff_load_i64 (GLocal := GL1) (norm0? := none)
    hS1.1 hS1.2 (fun _ _ h => by cases h) fun GE2 => ?_
  let GL2 := (i64 :: GE2) ++ GL1
  have hS2 := i64_lvl_up (GEx := i64 :: GE2) hS1.1 hS1.2
  have hV0_2 := i64_lvl_up (GEx := i64 :: GE2) hV0_1.1 hV0_1.2
  have hV1_2 := i64_var0_lvl GE2 GL1
  rw [show GL1.length + GE2.length + 1 = GL2.length by simp [GL2]; omega]
  refine wfCheck_mkPtrOff_load_i64 (GLocal := GL2) (norm0? := none)
    hS2.1 hS2.2 (fun _ _ h => by cases h) fun GE3 => ?_
  let GL3 := (i64 :: GE3) ++ GL2
  have hS3 := i64_lvl_up (GEx := i64 :: GE3) hS2.1 hS2.2
  have hV0_3 := i64_lvl_up (GEx := i64 :: GE3) hV0_2.1 hV0_2.2
  have hV1_3 := i64_lvl_up (GEx := i64 :: GE3) hV1_2.1 hV1_2.2
  have hV2_3 := i64_var0_lvl GE3 GL2
  rw [show GL2.length + GE3.length + 1 = GL3.length by simp [GL3]; omega]
  refine wfCheck_mkPtrOff_load_i64 (GLocal := GL3) (norm0? := none)
    hS3.1 hS3.2 (fun _ _ h => by cases h) fun GE4 => ?_
  let GL4 := (i64 :: GE4) ++ GL3
  have hEq4 : GL4 = ((i64 :: GE4) ++ (i64 :: GE3) ++ (i64 :: GE2) ++ (i64 :: GE1)) ++ GLocal := by
    simp only [GL4, GL3, GL2, GL1, List.append_assoc]
  have hV0_4 := i64_lvl_up (GEx := i64 :: GE4) hV0_3.1 hV0_3.2
  have hV1_4 := i64_lvl_up (GEx := i64 :: GE4) hV1_3.1 hV1_3.2
  have hV2_4 := i64_lvl_up (GEx := i64 :: GE4) hV2_3.1 hV2_3.2
  have hV3_4 := i64_var0_lvl GE4 GL3
  have hP4 : ∀ {lvl}, lvl < GLocal.length → listGet? GLocal (GLocal.length - 1 - lvl) = some i64 →
      lvl < GL4.length ∧ listGet? GL4 (GL4.length - 1 - lvl) = some i64 :=
    fun hL hT => hEq4 ▸ i64_lvl_up hL hT
  have hD4 := hP4 hDstLt hDstTy
  rw [show GL3.length + GE4.length + 1 = GL4.length by simp [GL4]; omega]
  refine wfCheck_mkPtrOff_store_i64 (GLocal := GL4) hD4.1 hD4.2 hV0_4.1 hV0_4.2
    (fun bl off0 hN => hP4 (hDN bl off0 hN).1 (hDN bl off0 hN).2) fun GE5 => ?_
  let GL5 := GE5 ++ GL4
  have hD5 := i64_lvl_up (GEx := GE5) hD4.1 hD4.2
  have hV1_5 := i64_lvl_up (GEx := GE5) hV1_4.1 hV1_4.2
  have hV2_5 := i64_lvl_up (GEx := GE5) hV2_4.1 hV2_4.2
  have hV3_5 := i64_lvl_up (GEx := GE5) hV3_4.1 hV3_4.2
  refine wfCheck_mkPtrOff_store_i64 (GLocal := GL5) (norm0? := none) hD5.1 hD5.2 hV1_5.1 hV1_5.2
    (fun _ _ h => by cases h) fun GE6 => ?_
  let GL6 := GE6 ++ GL5
  have hD6 := i64_lvl_up (GEx := GE6) hD5.1 hD5.2
  have hV2_6 := i64_lvl_up (GEx := GE6) hV2_5.1 hV2_5.2
  have hV3_6 := i64_lvl_up (GEx := GE6) hV3_5.1 hV3_5.2
  refine wfCheck_mkPtrOff_store_i64 (GLocal := GL6) (norm0? := none) hD6.1 hD6.2 hV2_6.1 hV2_6.2
    (fun _ _ h => by cases h) fun GE7 => ?_
  let GL7 := GE7 ++ GL6
  have hD7 := i64_lvl_up (GEx := GE7) hD6.1 hD6.2
  have hV3_7 := i64_lvl_up (GEx := GE7) hV3_6.1 hV3_6.2
  refine wfCheck_mkPtrOff_store_i64 (GLocal := GL7) (norm0? := none) hD7.1 hD7.2 hV3_7.1 hV3_7.2
    (fun _ _ h => by cases h) fun GE8 => ?_
  let GAll := GE8 ++ GE7 ++ GE6 ++ GE5 ++ (i64 :: GE4) ++ (i64 :: GE3) ++ (i64 :: GE2) ++
    (i64 :: GE1)
  have hEq : GE8 ++ GL7 = GAll ++ GLocal := by
    simp only [GAll, GL7, GL6, GL5, hEq4, List.append_assoc]
  rw [hEq, List.length_append, Nat.add_comm]
  exact hCont GAll

private theorem wfCheck_emitCopyChunks4 {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    (srcLvl dstLvl : Nat) (srcNorm0? dstNorm0? : Option (Nat × BitVec 64)) :
    ∀ (n byteOff : Nat) (cont : Nat → Nat → TFlat rs) (GLocal : List Ty),
      srcLvl < GLocal.length → listGet? GLocal (GLocal.length - 1 - srcLvl) = some i64 →
      dstLvl < GLocal.length → listGet? GLocal (GLocal.length - 1 - dstLvl) = some i64 →
      (∀ bl off0, srcNorm0? = some (bl, off0) →
        bl < GLocal.length ∧ listGet? GLocal (GLocal.length - 1 - bl) = some i64) →
      (∀ bl off0, dstNorm0? = some (bl, off0) →
        bl < GLocal.length ∧ listGet? GLocal (GLocal.length - 1 - bl) = some i64) →
      (∀ (GExtra : List Ty) (off' : Nat),
        (cont off' (GLocal.length + GExtra.length)).wfCheck (GExtra ++ GLocal ++ GOuter) D = true) →
      (emitCopyChunks4 srcLvl dstLvl srcNorm0? dstNorm0? n byteOff GLocal.length cont).wfCheck
        (GLocal ++ GOuter) D = true
  | 0, byteOff, cont, _, _, _, _, _, _, _, hCont => by
    dsimp only [emitCopyChunks4]; simpa using hCont [] byteOff
  | n + 1, byteOff, cont, GLocal, hSL, hST, hDL, hDT, hSN, hDN, hCont => by
    dsimp only [emitCopyChunks4]
    refine wfCheck_emitCopyChunk4 hSL hST hDL hDT hSN hDN fun GEx1 => ?_
    rw [show GLocal.length + GEx1.length = (GEx1 ++ GLocal).length by simp; omega]
    refine wfCheck_emitCopyChunks4 srcLvl dstLvl srcNorm0? dstNorm0? n (byteOff + 32) cont
      (GEx1 ++ GLocal) (by simp; omega) (listGet?_append_lvl hSL hST)
      (by simp; omega) (listGet?_append_lvl hDL hDT)
      (fun bl off0 h => i64_lvl_up (hSN bl off0 h).1 (hSN bl off0 h).2)
      (fun bl off0 h => i64_lvl_up (hDN bl off0 h).1 (hDN bl off0 h).2)
      fun GEx2 off' => ?_
    simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      List.append_assoc] using hCont (GEx2 ++ GEx1) off'

private theorem wfCheck_emitCopyRem64 {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    (srcLvl dstLvl : Nat) (srcNorm0? dstNorm0? : Option (Nat × BitVec 64)) :
    ∀ (n byteOff : Nat) (cont : Nat → Nat → TFlat rs) (GLocal : List Ty),
      srcLvl < GLocal.length → listGet? GLocal (GLocal.length - 1 - srcLvl) = some i64 →
      dstLvl < GLocal.length → listGet? GLocal (GLocal.length - 1 - dstLvl) = some i64 →
      (∀ bl off0, srcNorm0? = some (bl, off0) →
        bl < GLocal.length ∧ listGet? GLocal (GLocal.length - 1 - bl) = some i64) →
      (∀ bl off0, dstNorm0? = some (bl, off0) →
        bl < GLocal.length ∧ listGet? GLocal (GLocal.length - 1 - bl) = some i64) →
      (∀ (GExtra : List Ty) (off' : Nat),
        (cont off' (GLocal.length + GExtra.length)).wfCheck (GExtra ++ GLocal ++ GOuter) D = true) →
      (emitCopyRem64 srcLvl dstLvl srcNorm0? dstNorm0? n byteOff GLocal.length cont).wfCheck
        (GLocal ++ GOuter) D = true
  | 0, byteOff, cont, _, _, _, _, _, _, _, hCont => by
    dsimp only [emitCopyRem64]; simpa using hCont [] byteOff
  | n + 1, byteOff, cont, GLocal, hSL, hST, hDL, hDT, hSN, hDN, hCont => by
    dsimp only [emitCopyRem64]
    refine wfCheck_mkPtrOff_load_i64 hSL hST hSN fun GE1 => ?_
    let GL1 := (i64 :: GE1) ++ GLocal
    have hV0 := i64_var0_lvl GE1 GLocal
    have hD1 := i64_lvl_up (GEx := i64 :: GE1) hDL hDT
    rw [show GLocal.length + GE1.length + 1 = GL1.length by simp [GL1]; omega]
    refine wfCheck_mkPtrOff_store_i64 (GLocal := GL1) hD1.1 hD1.2 hV0.1 hV0.2
      (fun bl off0 h => i64_lvl_up (hDN bl off0 h).1 (hDN bl off0 h).2) fun GE2 => ?_
    let GL2 := GE2 ++ GL1
    have hEq2 : GL2 = (GE2 ++ i64 :: GE1) ++ GLocal := by simp [GL2, GL1, List.append_assoc]
    refine wfCheck_emitCopyRem64 srcLvl dstLvl srcNorm0? dstNorm0? n (byteOff + 8) cont GL2
      (hEq2 ▸ (i64_lvl_up hSL hST).1) (hEq2 ▸ (i64_lvl_up hSL hST).2)
      (hEq2 ▸ (i64_lvl_up hDL hDT).1) (hEq2 ▸ (i64_lvl_up hDL hDT).2)
      (fun bl off0 h => hEq2 ▸ i64_lvl_up (hSN bl off0 h).1 (hSN bl off0 h).2)
      (fun bl off0 h => hEq2 ▸ i64_lvl_up (hDN bl off0 h).1 (hDN bl off0 h).2)
      fun GE3 off' => ?_
    simpa [hEq2, List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      List.append_assoc] using hCont (GE3 ++ GE2 ++ i64 :: GE1) off'

private theorem normWf_ite_lt (pre : List Ty) {o : BitVec 64} :
    ∀ bl off0, (if o == 0#64 then none else some (0, o)) = some (bl, off0) →
      bl < (pre ++ [i64, i64, i64]).length ∧
      listGet? (pre ++ [i64, i64, i64]) ((pre ++ [i64, i64, i64]).length - 1 - bl) = some i64 := by
  intro bl off0 h
  by_cases hz : (o == 0#64) = true
  · rw [ite_eq_left hz] at h; cases h
  · rw [ite_eq_right hz] at h; cases h
    have h0Lt : (0 : Nat) < ([i64, i64, i64] : List Ty).length := Nat.zero_lt_succ 2
    exact i64_lvl_up h0Lt rfl

private theorem wfCheck_mkSmallDisjointCopy_body {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {w : Nat} (initVal : BitVec w) (trip : Nat) {st : CopyStream}
    (srcOff dstOff : BitVec 64) {fls : TFlat rs}
    (hEnd : ∀ (GPre : List Ty),
      (TFlat.let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
        (shiftTFlat 1 GPre.length (unshiftLabelsTFlat 0 fls))).wfCheck (GPre ++ GOuter) DOuter =
          true) :
    (emitCopyChunks4 1 2
      (if srcOff == 0#64 then none else some (0, srcOff))
      (if dstOff == 0#64 then none else some (0, dstOff))
      (trip * (1 <<< st.shift) / 32) 0 3 fun off1 d1 =>
        emitCopyRem64 1 2
          (if srcOff == 0#64 then none else some (0, srcOff))
          (if dstOff == 0#64 then none else some (0, dstOff))
          (trip * (1 <<< st.shift) % 32 / 8) off1 d1 fun byteOff d =>
            if (trip * (1 <<< st.shift) % 8 == 4) = true then
              mkPtrOff 1 d byteOff (fun a d1 =>
                .load i32 a (mkPtrOff 2 (d1 + 1) byteOff (fun b d2 =>
                  .store (t := i32) (.var (d2 - 1 - d1)) b
                    (.let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
                      (shiftTFlat 1 d2 (unshiftLabelsTFlat 0 fls))))
                  (if dstOff == 0#64 then none else some (0, dstOff))))
                (if srcOff == 0#64 then none else some (0, srcOff))
            else
              .let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
                (shiftTFlat 1 d (unshiftLabelsTFlat 0 fls))).wfCheck
      ([i64, i64, i64] ++ GOuter) DOuter = true := by
  have h1Lt3 : (1 : Nat) < ([i64, i64, i64] : List Ty).length := by decide
  have h2Lt3 : (2 : Nat) < ([i64, i64, i64] : List Ty).length := by decide
  have hLenComm : ∀ (a b : List Ty), b.length + a.length = (a ++ b).length := fun a b =>
    (List.length_append.trans (Nat.add_comm _ _)).symm
  refine wfCheck_emitCopyChunks4 1 2 _ _ _ 0 _ [i64, i64, i64]
    h1Lt3 rfl h2Lt3 rfl (normWf_ite_lt []) (normWf_ite_lt []) fun GE1 off1 => ?_
  rw [hLenComm]
  refine wfCheck_emitCopyRem64 1 2 _ _ _ off1 _ (GE1 ++ [i64, i64, i64])
    (i64_lvl_up h1Lt3 rfl).1 (i64_lvl_up h1Lt3 rfl).2
    (i64_lvl_up h2Lt3 rfl).1 (i64_lvl_up h2Lt3 rfl).2
    (normWf_ite_lt GE1) (normWf_ite_lt GE1) fun GE2 byteOff => ?_
  let G2 := GE2 ++ (GE1 ++ [i64, i64, i64])
  rw [hLenComm GE2]
  by_cases hRem : (trip * (1 <<< st.shift) % 8 == 4) = true
  · rw [ite_eq_left hRem]
    have hG2Eq : G2 = (GE2 ++ GE1) ++ [i64, i64, i64] := (List.append_assoc GE2 GE1 _).symm
    refine wfCheck_mkPtrOff (GLocal := G2)
      (hG2Eq ▸ (i64_lvl_up (GEx := GE2 ++ GE1) h1Lt3 rfl).1)
      (hG2Eq ▸ (i64_lvl_up (GEx := GE2 ++ GE1) h1Lt3 rfl).2)
      (hG2Eq ▸ normWf_ite_lt (GE2 ++ GE1)) fun GE3 a ha => ?_
    simp only [t_step_simp]; refine ⟨ha, ?_⟩
    let G3' := i32 :: (GE3 ++ G2)
    have hL3 : G2.length + GE3.length + 1 = G3'.length := by simp [G3']; omega
    rw [← List.cons_append, hL3]
    have hG3Eq : G3' = (i32 :: (GE3 ++ (GE2 ++ GE1))) ++ [i64, i64, i64] := by
      simp only [G3', hG2Eq, List.cons_append, List.append_assoc]
    refine wfCheck_mkPtrOff (GLocal := G3')
      (hG3Eq ▸ (i64_lvl_up (GEx := i32 :: (GE3 ++ (GE2 ++ GE1))) h2Lt3 rfl).1)
      (hG3Eq ▸ (i64_lvl_up (GEx := i32 :: (GE3 ++ (GE2 ++ GE1))) h2Lt3 rfl).2)
      (hG3Eq ▸ normWf_ite_lt (i32 :: (GE3 ++ (GE2 ++ GE1)))) fun GE4 b hb => ?_
    simp only [t_step_simp, true_and]
    have hV3 : checkArg (GE4 ++ G3' ++ GOuter) i32 (.var (G3'.length +
        GE4.length - 1 - (G2.length + GE3.length))) = true := by
      rw [show G3'.length + GE4.length - 1 - (G2.length + GE3.length) = GE4.length by
        simp [G3']; omega]
      apply PassFlatKit.checkArg_var_of_listGet?
      rw [List.append_assoc, listGet?_eq_getElem?, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self]; rfl
    exact ⟨hV3, hb, hLenComm GE4 G3' ▸ hEnd (GE4 ++ G3')⟩
  · rw [ite_eq_right hRem]; exact hEnd G2

private theorem wfCheck_mkSmallDisjointCopy {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {w : Nat} (initVal : BitVec w) (trip : Nat) {st : CopyStream}
    (o1 o2 : BitVec 64) {baseArg : Arg K i64} (srcOff dstOff : BitVec 64) {fls : TFlat rs}
    (hBase : checkArg GOuter i64 baseArg = true)
    (hSrc : checkArg GOuter i64 st.src.base = true)
    (hDst : checkArg GOuter i64 st.dst.base = true)
    (hFls : fls.wfCheck ([.bits w] ++ GOuter) ([.bits w] :: DOuter) = true)
    (hJmp0 : zpJumps 0 fls = 0) :
    (mkSmallDisjointCopy w initVal trip st o1 o2 baseArg srcOff dstOff fls).wfCheck
      GOuter DOuter = true := by
  dsimp only [mkSmallDisjointCopy]
  have hUn : (unshiftLabelsTFlat 0 fls).wfCheck ([.bits w] ++ GOuter) DOuter = true := by
    have h0 := wfCheck_unshiftLabelsTFlat ([.bits w] ++ GOuter) [.bits w] [] DOuter fls hJmp0
    simpa only [List.length_nil, List.nil_append] using h0 |>.trans hFls
  have hEnd : ∀ (GPre : List Ty),
      (TFlat.let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
        (shiftTFlat 1 GPre.length (unshiftLabelsTFlat 0 fls))).wfCheck (GPre ++ GOuter) DOuter =
          true := fun GPre => by
    simp only [t_step_simp, true_and]
    simpa using (wfCheck_shiftTFlat [.bits w] GPre GOuter DOuter (unshiftLabelsTFlat 0 fls)).trans
      hUn
  simp only [t_step_simp]; refine ⟨hBase, ?_⟩
  have hSrc1 : checkArg ([i64] ++ GOuter) i64 (tArgShift 1 st.src.base) = true :=
    (wfCheck_tArgShift [i64] GOuter st.src.base).trans hSrc
  have hDst2 : checkArg ([i64, i64] ++ GOuter) i64 (tArgShift 2 st.dst.base) = true :=
    (wfCheck_tArgShift [i64, i64] GOuter st.dst.base).trans hDst
  have hBody := wfCheck_mkSmallDisjointCopy_body initVal trip (st := st) srcOff dstOff hEnd
  have hBindDst : ∀ (bodyT : TFlat rs), bodyT.wfCheck ([i64, i64, i64] ++ GOuter) DOuter = true →
      (if ((initVal.setWidth 64 + o2) <<< st.shift == 0#64) = true then
        TFlat.let_ (op1 (.copy i64) (tArgShift 2 st.dst.base)) bodyT
      else TFlat.let_ (op2 (.add i64) (tArgShift 2 st.dst.base)
        (.imm ((initVal.setWidth 64 + o2) <<< st.shift))) bodyT).wfCheck
      ([i64, i64] ++ GOuter) DOuter = true := fun bodyT hBT => by
    split <;> simp only [t_step_simp, and_true] <;> exact ⟨hDst2, hBT⟩
  split <;> simp only [t_step_simp, and_true] <;> exact ⟨hSrc1, hBindDst _ hBody⟩

private theorem p_ite_none_some {α : Type _} {P : Prop} [Decidable P] {t : Option α} {x : α}
    (h : (if P then none else t) = some x) : ¬ P ∧ t = some x := by
  by_cases hc : P
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem ite_none_some {α : Type _} {c : Bool} {t : Option α} {x : α}
    (h : (if c then none else t) = some x) : c = false ∧ t = some x := by
  by_cases hc : c = true
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨Bool.eq_false_iff.mpr hc, h⟩

private theorem ite_some_none {α : Type _} {c : Bool} {t : Option α} {x : α}
    (h : (if c then t else none) = some x) : c = true ∧ t = some x := by
  by_cases hc : c = true
  · rw [ite_eq_left hc] at h; exact ⟨hc, h⟩
  · rw [ite_eq_right hc] at h; cases h

private theorem trySmallDisjointCopy_match1_some {rs : List Ty} (w : Nat)
    {x1? x2? : Option (BitVec w)} {x3? x4? : Option (BaseKey × BitVec 64)}
    {x5? x6? : Option (BitVec 64)}
    {f : BitVec w → BitVec w → BaseKey → BitVec 64 → BaseKey → BitVec 64 →
         BitVec 64 → BitVec 64 → Option (TFlat rs)} {y : TFlat rs}
    (h : trySmallDisjointCopy.match_1 w (fun _ _ _ _ _ _ => Option (TFlat rs))
      x1? x2? x3? x4? x5? x6? f (fun _ _ _ _ _ _ => none) = some y) :
    ∃ a1 a2 k1 c1 k2 c2 a5 a6,
      x1? = some a1 ∧ x2? = some a2 ∧ x3? = some (k1, c1) ∧
      x4? = some (k2, c2) ∧ x5? = some a5 ∧ x6? = some a6 ∧
      f a1 a2 k1 c1 k2 c2 a5 a6 = some y := by
  cases x1? with | none => cases h | some a1 =>
  cases x2? with | none => cases h | some a2 =>
  cases x3? with | none => cases h | some p3 =>
  cases x4? with | none => cases h | some p4 =>
  cases x5? with | none => cases h | some a5 =>
  cases x6? with | none => cases h | some a6 =>
    rcases p3 with ⟨k1, c1⟩; rcases p4 with ⟨k2, c2⟩
    exact ⟨a1, a2, k1, c1, k2, c2, a5, a6, rfl, rfl, rfl, rfl, rfl, rfl, h⟩

public theorem trySmallDisjointCopy_eq_some {rs : List Ty} {cenv : ZeroPeel.ConstEnv}
    {benv : BaseOffEnv} {w : Nat} {isLt : Bool} {initArg bnd : Arg K (.bits w)}
    {st : CopyStream} {body res : TFlat rs}
    (ht : trySmallDisjointCopy cenv benv w isLt initArg bnd st body = some res) :
    zpJumps 0 (ZeroPeel.stripJnzFalse body) = 0 ∧
    ∃ (iv bv : BitVec w) (k : BaseKey) (c1 c2 o1 o2 : BitVec 64) (trip : Nat),
      ZeroPeel.resolveConstVal cenv initArg = some iv ∧
      ZeroPeel.resolveConstVal cenv bnd = some bv ∧
      resolveBaseOff benv st.src.base = some (k, c1) ∧
      resolveBaseOff benv st.dst.base = some (k, c2) ∧
      resolveOptConst64 cenv st.src.off? = some o1 ∧
      resolveOptConst64 cenv st.dst.off? = some o2 ∧
      ZeroPeel.constTripCount? w isLt iv bv = some trip ∧
      let srcOff := c1 + ((iv.setWidth 64 + o1) <<< st.shift)
      let dstOff := c2 + ((iv.setWidth 64 + o2) <<< st.shift)
      1 ≤ trip ∧ trip ≤ 16 ∧ trip * (1 <<< st.shift) ≤ 128 ∧
      trip * (1 <<< st.shift) ≤ (dstOff - srcOff).toNat ∧
      trip * (1 <<< st.shift) ≤ (srcOff - dstOff).toNat ∧
      res = mkSmallDisjointCopy w iv trip st o1 o2 (baseKeyToArg benv.size k)
        srcOff dstOff (ZeroPeel.stripJnzFalse body) := by
  dsimp only [trySmallDisjointCopy] at ht
  obtain ⟨hnzF, ht1⟩ := p_ite_none_some ht
  have hJmp0 : zpJumps 0 (ZeroPeel.stripJnzFalse body) = 0 := Nat.eq_zero_of_not_pos hnzF
  obtain ⟨iv, bv, k1, c1, k2, c2, o1, o2, hResI, hResB, hRes1, hRes2, hO1, hO2, ht2⟩ :=
    trySmallDisjointCopy_match1_some w ht1
  obtain ⟨hK, ht3⟩ := ite_some_none ht2
  obtain rfl := beq_iff_eq.mp hK
  cases hTrip : ZeroPeel.constTripCount? w isLt iv bv with
  | none => rw [hTrip] at ht3; cases ht3
  | some trip =>
    rw [hTrip] at ht3; dsimp only at ht3
    obtain ⟨hCond, ht5⟩ := ite_some_none ht3
    cases ht5
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hCond
    exact ⟨hJmp0, iv, bv, k1, c1, c2, o1, o2, trip,
      hResI, hResB, hRes1, hRes2, hO1, hO2, hTrip, h1, h2, h3, h4, h5, rfl⟩

public theorem wfCheck_trySmallDisjointCopy {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)}
    {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv} {w : Nat} {isLt : Bool}
    {initArg bnd : Arg K (.bits w)} {st : CopyStream} {body res : TFlat rs}
    (hBenv : BaseOffEnvWf GOuter benv)
    (hBody : body.wfCheck ([.bits w] ++ GOuter) ([.bits w] :: DOuter) = true)
    (hSrc : checkArg GOuter i64 st.src.base = true)
    (hDst : checkArg GOuter i64 st.dst.base = true)
    (ht : trySmallDisjointCopy cenv benv w isLt initArg bnd st body = some res) :
    res.wfCheck GOuter DOuter = true := by
  obtain ⟨hJmp0, iv, _, _, _, _, o1, o2, trip, _, _, hr1, _, _, _, _, _, _, _, _, _, rfl⟩ :=
    trySmallDisjointCopy_eq_some ht
  exact wfCheck_mkSmallDisjointCopy iv trip o1 o2 _ _
    (baseKeyOk_checkArg (resolveBaseOff_wf hBenv hSrc hr1)) hSrc hDst
    (wfCheck_stripJnzFalse body _ _ hBody) hJmp0

section CallsOkSmallCopy
open PassFlatKit (callsOkTF)

private theorem callsOk_mkPtrOff {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {ptrLvl d byteOff : Nat} {norm0? : Option (Nat × BitVec 64)}
    {cont : Arg K i64 → Nat → TFlat rs}
    (hCont : ∀ a d', callsOkTF allowed exits (cont a d')) :
    callsOkTF allowed exits (mkPtrOff ptrLvl d byteOff cont norm0?) := by
  dsimp only [mkPtrOff]
  split
  · cases norm0? <;> exact hCont _ _
  · exact hCont _ _

private theorem callsOk_emitCopyChunk4 {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {srcLvl dstLvl byteOff d : Nat} {srcNorm0? dstNorm0? : Option (Nat × BitVec 64)}
    {cont : Nat → TFlat rs}
    (hCont : ∀ d', callsOkTF allowed exits (cont d')) :
    callsOkTF allowed exits (emitCopyChunk4 srcLvl dstLvl byteOff d cont srcNorm0? dstNorm0?) := by
  dsimp only [emitCopyChunk4]
  refine callsOk_mkPtrOff fun _ _ => callsOk_mkPtrOff fun _ _ => callsOk_mkPtrOff fun _ _ =>
    callsOk_mkPtrOff fun _ _ => callsOk_mkPtrOff fun _ _ => callsOk_mkPtrOff fun _ _ =>
    callsOk_mkPtrOff fun _ _ => callsOk_mkPtrOff fun _ _ => hCont _

private theorem callsOk_emitCopyChunks4 {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (srcLvl dstLvl : Nat) (srcNorm0? dstNorm0? : Option (Nat × BitVec 64)) :
    ∀ (n byteOff d : Nat) (cont : Nat → Nat → TFlat rs),
      (∀ off' d', callsOkTF allowed exits (cont off' d')) →
      callsOkTF allowed exits (emitCopyChunks4 srcLvl dstLvl srcNorm0? dstNorm0? n byteOff d cont)
  | 0, _, _, _, hCont => hCont _ _
  | n + 1, _, _, _, hCont =>
    callsOk_emitCopyChunk4 fun _ =>
      callsOk_emitCopyChunks4 srcLvl dstLvl srcNorm0? dstNorm0? n _ _ _ hCont

private theorem callsOk_emitCopyRem64 {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (srcLvl dstLvl : Nat) (srcNorm0? dstNorm0? : Option (Nat × BitVec 64)) :
    ∀ (n byteOff d : Nat) (cont : Nat → Nat → TFlat rs),
      (∀ off' d', callsOkTF allowed exits (cont off' d')) →
      callsOkTF allowed exits (emitCopyRem64 srcLvl dstLvl srcNorm0? dstNorm0? n byteOff d cont)
  | 0, _, _, _, hCont => hCont _ _
  | n + 1, _, _, _, hCont =>
    callsOk_mkPtrOff fun _ _ => callsOk_mkPtrOff fun _ _ =>
      callsOk_emitCopyRem64 srcLvl dstLvl srcNorm0? dstNorm0? n _ _ _ hCont

private theorem callsOk_mkSmallDisjointCopy {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {w : Nat} (initVal : BitVec w) (trip : Nat) (st : CopyStream)
    (o1 o2 : BitVec 64) (baseArg : Arg K i64) (srcOff dstOff : BitVec 64) {fls : TFlat rs}
    (hFls : callsOkTF allowed exits fls) :
    callsOkTF allowed exits
      (mkSmallDisjointCopy w initVal trip st o1 o2 baseArg srcOff dstOff fls) := by
  dsimp only [mkSmallDisjointCopy]
  have hEnd : ∀ dEnd, callsOkTF allowed exits
      (shiftTFlat 1 dEnd (unshiftLabelsTFlat 0 fls)) := fun dEnd =>
    callsOk_shiftTFlat 1 dEnd _ (callsOk_unshiftLabelsTFlat 0 fls hFls)
  simp only [PassFlatKit.callsOkTF_let]
  split <;> simp only [PassFlatKit.callsOkTF_let] <;>
    (split <;> simp only [PassFlatKit.callsOkTF_let] <;>
      refine callsOk_emitCopyChunks4 _ _ _ _ _ _ _ _ fun _ _ =>
        callsOk_emitCopyRem64 _ _ _ _ _ _ _ _ fun _ _ => by
          split
          · exact callsOk_mkPtrOff fun _ _ => callsOk_mkPtrOff fun _ _ => hEnd _
          · exact hEnd _)

public theorem callsOk_trySmallDisjointCopy {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty}
    {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv} {w : Nat} {isLt : Bool}
    {initArg bnd : Arg K (.bits w)} {st : CopyStream} {body res : TFlat rs}
    (hBody : callsOkTF allowed exits body)
    (ht : trySmallDisjointCopy cenv benv w isLt initArg bnd st body = some res) :
    callsOkTF allowed exits res := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
    trySmallDisjointCopy_eq_some ht
  exact callsOk_mkSmallDisjointCopy _ _ _ _ _ _ _ _ (callsOk_stripJnzFalse body hBody)

end CallsOkSmallCopy

/-! ## Section 3: `mkNormSmallFill`, `tryNormSmallFillSingle`, `trySmallConstFillSingle` WF -/

private theorem wfCheck_mkNormSmallFill {rs : List Ty} {GOuter : List Ty} {DOuter : List (List Ty)}
    {w : Nat} (initVal : BitVec w) (trip : Nat) {st : ZeroPeel.StoreSpec}
    {baseArg : Arg K i64} (constOff : BitVec 64) {fls : TFlat rs}
    (hBase : checkArg GOuter i64 baseArg = true)
    (hStBase : checkArg GOuter i64 st.base = true)
    (hFls : fls.wfCheck ([.bits w] ++ GOuter) ([.bits w] :: DOuter) = true)
    (hJmp0 : zpJumps 0 fls = 0) :
    (mkNormSmallFill w initVal trip st baseArg constOff fls).wfCheck GOuter DOuter = true := by
  dsimp only [mkNormSmallFill]
  have hUn : (unshiftLabelsTFlat 0 fls).wfCheck ([.bits w] ++ GOuter) DOuter = true := by
    have h0 := wfCheck_unshiftLabelsTFlat ([.bits w] ++ GOuter) [.bits w] [] DOuter fls hJmp0
    simpa only [List.length_nil, List.nil_append] using h0 |>.trans hFls
  have hEnd : ∀ (GPre : List Ty),
      (TFlat.let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
        (shiftTFlat 1 GPre.length (unshiftLabelsTFlat 0 fls))).wfCheck (GPre ++ GOuter) DOuter =
          true := fun GPre => by
    simp only [t_step_simp, true_and]
    exact (wfCheck_shiftTFlat [.bits w] GPre GOuter DOuter (unshiftLabelsTFlat 0 fls)).trans hUn
  simp only [t_step_simp]
  refine ⟨hBase, (wfCheck_tArgShift [i64] GOuter st.base).trans hStBase, ?_⟩
  have hOne : ∀ (GEx : List Ty) (off1 : Nat) (t : Ty) (v : Val t) (stride : Nat),
      listGet? (GEx ++ [i64, i64] ++ GOuter) GEx.length = some i64 →
      (ZeroPeel.mkConstStoreRun t v stride (trip % (8 >>> st.shift)) GEx.length off1 fun p2 _ =>
        .let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
          (shiftTFlat 1 (2 + p2) (unshiftLabelsTFlat 0 fls))).wfCheck
        (GEx ++ [i64, i64] ++ GOuter) DOuter = true := fun GEx off1 t v stride hPtr =>
    ZeroPeel.wfCheck_mkConstStoreRun t v stride DOuter _ _ GEx.length off1
      (GEx ++ [i64, i64] ++ GOuter) hPtr fun GEx2 _ => by
        simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
          List.append_assoc] using hEnd (GEx2 ++ GEx ++ [i64, i64])
  dsimp only [op1] at hOne
  cases trip / (8 >>> st.shift) with
  | zero =>
    cases hSh : st.shift with
    | zero => rw [hSh] at hOne; exact hOne [] 0 _ _ _ rfl
    | succ s1 => cases s1 with
      | zero => rw [hSh] at hOne; exact hOne [] 0 _ _ _ rfl
      | succ s2 => cases s2 <;> (rw [hSh] at hOne; exact hOne [] 0 _ _ _ rfl)
  | succ r =>
    simp only [t_step_simp, true_and, and_true]
    refine ZeroPeel.wfCheck_mkConstStoreRun i64 st.fill64 8 DOuter _ r 1 8
      (i64 :: i64 :: i64 :: GOuter) rfl fun GEx1 off1 => ?_
    have hPtr1 : listGet? ((GEx1 ++ [i64]) ++ [i64, i64] ++ GOuter) (GEx1 ++ [i64]).length =
        some i64 := by
      rw [List.append_assoc, listGet?_eq_getElem?, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self]; rfl
    have hLen1 : (GEx1 ++ [i64]).length = 1 + GEx1.length := by simp; omega
    have hSub : ∀ {t : Ty} {v : Val t} {stride : Nat},
        (ZeroPeel.mkConstStoreRun t v stride (trip % (8 >>> st.shift)) (1 + GEx1.length) off1
          fun p2 _ => .let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
            (shiftTFlat 1 (2 + p2) (unshiftLabelsTFlat 0 fls))).wfCheck
          (GEx1 ++ i64 :: i64 :: i64 :: GOuter) DOuter = true := fun {t v stride} => by
      rw [← hLen1]; simpa [op1, List.append_assoc] using hOne (GEx1 ++ [i64]) off1 t v stride hPtr1
    dsimp only [op1] at hSub
    cases hSh : st.shift with
    | zero => rw [hSh] at hSub; exact hSub
    | succ s1 => cases s1 with
      | zero => rw [hSh] at hSub; exact hSub
      | succ s2 => cases s2 <;> (rw [hSh] at hSub; exact hSub)

private theorem tryNormSmallFillOne_match1_some {w : Nat} {γ : Type}
    {x1? x2? : Option (BitVec w)} {x3? : Option (BaseKey × BitVec 64)}
    {f : BitVec w → BitVec w → BaseKey → BitVec 64 → Option γ} {y : γ}
    (h : tryNormSmallFillOne.match_1 w (fun _ _ _ => Option γ)
      x1? x2? x3? f (fun _ _ _ => none) = some y) :
    ∃ a1 a2 k off,
      x1? = some a1 ∧ x2? = some a2 ∧ x3? = some (k, off) ∧ f a1 a2 k off = some y := by
  cases x1? with | none => cases h | some a1 =>
  cases x2? with | none => cases h | some a2 =>
  cases x3? with | none => cases h | some p3 =>
    rcases p3 with ⟨k, off⟩
    exact ⟨a1, a2, k, off, rfl, rfl, rfl, h⟩

private theorem tryNormSmallFillOne_eq_some {rs : List Ty} {cenv : ZeroPeel.ConstEnv}
    {benv : BaseOffEnv} {w : Nat} {isLt : Bool} {initArg bnd : Arg K (.bits w)}
    {st : ZeroPeel.StoreSpec} {body res : TFlat rs}
    (h1 : tryNormSmallFillOne cenv benv w isLt initArg bnd st body = some res) :
    zpJumps 0 (ZeroPeel.stripJnzFalse body) = 0 ∧
    st.off? = none ∧
    ∃ (bv : BitVec w) (key : BaseKey) (off : BitVec 64) (trip : Nat),
      ZeroPeel.resolveConstVal cenv initArg = some 0#w ∧
      ZeroPeel.resolveConstVal cenv bnd = some bv ∧
      resolveBaseOff benv st.base = some (key, off) ∧
      off ≠ 0#64 ∧
      ZeroPeel.constTripCount? w isLt 0#w bv = some trip ∧
      1 ≤ trip ∧ trip * (1 <<< st.shift) ≤ 128 ∧
      res = mkNormSmallFill w 0#w trip st (baseKeyToArg benv.size key) off
        (ZeroPeel.stripJnzFalse body) := by
  dsimp only [tryNormSmallFillOne] at h1
  obtain ⟨hnz, h1⟩ := ite_none_some h1
  have ⟨hJ, hO⟩ := Bool.or_eq_false_iff.mp hnz
  have hJmp0 : zpJumps 0 (ZeroPeel.stripJnzFalse body) = 0 :=
    Nat.eq_zero_of_not_pos (decide_eq_false_iff_not.mp hJ)
  have hOffNone : st.off? = none := by cases hSt : st.off? <;> simp_all
  obtain ⟨iv, bv, key, off, hResI, hResB, hResBase, h1⟩ := tryNormSmallFillOne_match1_some h1
  obtain ⟨hZeroOff, h1⟩ := ite_some_none h1
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hZeroOff
  rcases hZeroOff with ⟨rfl, hOffNe⟩
  cases hTrip : ZeroPeel.constTripCount? w isLt 0#w bv with
  | none => rw [hTrip] at h1; cases h1
  | some trip =>
    rw [hTrip] at h1; dsimp only at h1
    obtain ⟨hBnd, h1⟩ := ite_some_none h1
    cases h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
    exact ⟨hJmp0, hOffNone, bv, key, off, trip,
      hResI, hResB, hResBase, hOffNe, hTrip, hBnd.1, hBnd.2, rfl⟩

/-- Case-inversion lemma for `tryNormSmallFillSingle`, shared with `CopyWidenLemmas3b`. -/
public theorem tryNormSmallFillSingle_eq_some {rs : List Ty} {cenv : ZeroPeel.ConstEnv}
    {benv : BaseOffEnv} {ts0 : List Ty} {body k res : TFlat rs}
    (ht : tryNormSmallFillSingle cenv benv ts0 body k = some res) :
    zpJumps 0 (ZeroPeel.stripJnzFalse body) = 0 ∧
    ((∃ (isLt : Bool) (initArg bnd : Arg K i32) (st : ZeroPeel.StoreSpec)
        (bv : BitVec 32) (key : BaseKey) (off : BitVec 64) (trip : Nat),
        ts0 = [i32] ∧ k = .jump (ts := [i32]) 0 (initArg, ()) ∧
        ZeroPeel.matchMultiFillBody true #[] body = some (.b32 isLt bnd, [st]) ∧
        st.off? = none ∧
        ZeroPeel.resolveConstVal cenv initArg = some 0#32 ∧
        ZeroPeel.resolveConstVal cenv bnd = some bv ∧
        resolveBaseOff benv st.base = some (key, off) ∧
        off ≠ 0#64 ∧
        ZeroPeel.constTripCount? 32 isLt 0#32 bv = some trip ∧
        1 ≤ trip ∧ trip * (1 <<< st.shift) ≤ 128 ∧
        res = mkNormSmallFill 32 0#32 trip st (baseKeyToArg benv.size key) off
          (ZeroPeel.stripJnzFalse body)) ∨
     (∃ (initArg : Arg K i64) (spec : ZeroPeel.FillSpec)
        (bv : BitVec 64) (key : BaseKey) (off : BitVec 64) (trip : Nat),
        ts0 = [i64] ∧ k = .jump (ts := [i64]) 0 (initArg, ()) ∧
        ZeroPeel.matchFillBody #[] body = some spec ∧
        spec.off? = none ∧
        ZeroPeel.resolveConstVal cenv initArg = some 0#64 ∧
        ZeroPeel.resolveConstVal cenv spec.bound = some bv ∧
        resolveBaseOff benv spec.base = some (key, off) ∧
        off ≠ 0#64 ∧
        ZeroPeel.constTripCount? 64 spec.isLt 0#64 bv = some trip ∧
        1 ≤ trip ∧ trip * (1 <<< spec.shift) ≤ 128 ∧
        res = mkNormSmallFill 64 0#64 trip
          { base := spec.base, off? := spec.off?, shift := spec.shift, fill64 := spec.fill64 }
          (baseKeyToArg benv.size key) off (ZeroPeel.stripJnzFalse body))) := by
  dsimp only [tryNormSmallFillSingle] at ht
  cases hIv : matchIvShape ts0 with
  | none => rw [hIv] at ht; cases ht
  | some p =>
    rcases p with ⟨is32, isTwo⟩
    cases isTwo with
    | true => cases is32 <;> (rw [hIv] at ht; cases ht)
    | false =>
      rw [hIv] at ht
      have hts := matchIvShape_eq_some hIv
      cases is32 with
      | true =>
        dsimp only at ht
        cases hJ : matchJump0As [i32] k with
        | none => rw [hJ] at ht; cases ht
        | some args =>
          rcases args with ⟨initArg, ⟨⟩⟩
          cases hm : ZeroPeel.matchMultiFillBody true #[] body with
          | none => rw [hJ, hm] at ht; cases ht
          | some p2 =>
            rcases p2 with ⟨fb, stores⟩
            cases fb with
            | b64 _ _ => rw [hJ, hm] at ht; cases ht
            | b32 isLt bnd =>
              cases stores with
              | nil => rw [hJ, hm] at ht; cases ht
              | cons st rest =>
                cases rest with
                | cons _ _ => rw [hJ, hm] at ht; cases ht
                | nil =>
                  rw [hJ, hm] at ht; dsimp only at ht
                  obtain ⟨hJmp0, hOffNone, bv, key, off, trip, hRI, hRB, hRBase, hOffNe, hTrip,
                    h1, h2, hRes⟩ := tryNormSmallFillOne_eq_some ht
                  exact ⟨hJmp0, Or.inl ⟨isLt, initArg, bnd, st, bv, key, off, trip,
                    hts, matchJump0As_eq_some hJ, rfl, hOffNone, hRI, hRB, hRBase, hOffNe, hTrip,
                    h1, h2, hRes⟩⟩
      | false =>
        dsimp only at ht
        cases hJ : matchJump0As [i64] k with
        | none => rw [hJ] at ht; cases ht
        | some args =>
          rcases args with ⟨initArg, ⟨⟩⟩
          cases hm : ZeroPeel.matchFillBody #[] body with
          | none => rw [hJ, hm] at ht; cases ht
          | some spec =>
            rw [hJ, hm] at ht; dsimp only at ht
            obtain ⟨hJmp0, hOffNone, bv, key, off, trip, hRI, hRB, hRBase, hOffNe, hTrip,
              h1, h2, hRes⟩ := tryNormSmallFillOne_eq_some ht
            exact ⟨hJmp0, Or.inr ⟨initArg, spec, bv, key, off, trip,
              hts, matchJump0As_eq_some hJ, rfl, hOffNone, hRI, hRB, hRBase, hOffNe, hTrip,
              h1, h2, hRes⟩⟩

public theorem wfCheck_tryNormSmallFillSingle {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv}
    {ts0 : List Ty} {body k res : TFlat rs}
    (hBenv : BaseOffEnvWf GOuter benv)
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (ht : tryNormSmallFillSingle cenv benv ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  simp only [t_step_simp, and_true] at hwf
  obtain ⟨hJmp0, hCase⟩ := tryNormSmallFillSingle_eq_some ht
  rcases hCase with ⟨_, _, _, st, _, _, off, trip, rfl, _, hm, _, _, _, hBase, _, _, _, _, rfl⟩ |
    ⟨_, spec, _, _, off, trip, rfl, _, hm, _, _, _, hBase, _, _, _, _, rfl⟩
  · have hB1 : body.wfCheck ([] ++ i32 :: GOuter) ([i32] :: DOuter) = true := by
      simpa [t_step_simp] using hwf.1
    have hStWf := (ZeroPeel.matchMultiFillBody_wf body ⟨rfl, fun _ h => by cases h⟩ hB1 hm).2
      st (List.Mem.head _)
    exact wfCheck_mkNormSmallFill 0#32 trip off
      (baseKeyOk_checkArg (resolveBaseOff_wf hBenv hStWf.1 hBase)) hStWf.1
      (wfCheck_stripJnzFalse body _ _ hwf.1) hJmp0
  · have hSpecWf := ZeroPeel.matchFillBody_wf_empty body hwf.1 hm
    exact wfCheck_mkNormSmallFill 0#64 trip off
      (baseKeyOk_checkArg (resolveBaseOff_wf hBenv hSpecWf.2.1 hBase)) hSpecWf.2.1
      (wfCheck_stripJnzFalse body _ _ hwf.1) hJmp0

private theorem callsOk_mkNormSmallFill {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {w : Nat} (initVal : BitVec w) (trip : Nat) (st : ZeroPeel.StoreSpec)
    (baseArg : Arg K i64) (constOff : BitVec 64) {fls : TFlat rs}
    (hFls : PassFlatKit.callsOkTF allowed exits fls) :
    PassFlatKit.callsOkTF allowed exits (mkNormSmallFill w initVal trip st baseArg constOff fls) :=
      by
  dsimp only [mkNormSmallFill]
  have hEnd : ∀ p, PassFlatKit.callsOkTF allowed exits
      (TFlat.let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
        (shiftTFlat 1 p (unshiftLabelsTFlat 0 fls))) := fun p => by
    simp only [PassFlatKit.callsOkTF_let]
    exact callsOk_shiftTFlat 1 p _ (callsOk_unshiftLabelsTFlat 0 fls hFls)
  simp only [PassFlatKit.callsOkTF_let]
  have hRem : ∀ p1 off1, PassFlatKit.callsOkTF allowed exits
      (match st.shift with
       | 0 => ZeroPeel.mkConstStoreRun (.bits 8) (st.fill64.setWidth 8) 1
                (trip % (8 >>> st.shift)) p1 off1 (fun p2 _ => .let_ (op1 (.copy (.bits w))
                  (.imm (initVal + BitVec.ofNat w trip)))
                  (shiftTFlat 1 (2 + p2) (unshiftLabelsTFlat 0 fls)))
       | 1 => ZeroPeel.mkConstStoreRun (.bits 16) (st.fill64.setWidth 16) 2
                (trip % (8 >>> st.shift)) p1 off1 (fun p2 _ => .let_ (op1 (.copy (.bits w))
                  (.imm (initVal + BitVec.ofNat w trip)))
                  (shiftTFlat 1 (2 + p2) (unshiftLabelsTFlat 0 fls)))
       | 2 => ZeroPeel.mkConstStoreRun (.bits 32) (st.fill64.setWidth 32) 4
                (trip % (8 >>> st.shift)) p1 off1 (fun p2 _ => .let_ (op1 (.copy (.bits w))
                  (.imm (initVal + BitVec.ofNat w trip)))
                  (shiftTFlat 1 (2 + p2) (unshiftLabelsTFlat 0 fls)))
       | _ => ZeroPeel.mkConstStoreRun i64 st.fill64 8 (trip % (8 >>> st.shift)) p1 off1
                (fun p2 _ => .let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
                  (shiftTFlat 1 (2 + p2) (unshiftLabelsTFlat 0 fls)))) := fun p1 off1 => by
    cases st.shift with
    | zero => exact ZeroPeel.callsOk_mkConstStoreRun _ _ _ _ (fun p2 _ => hEnd (2 + p2)) _ _ _
    | succ s1 => cases s1 with
      | zero => exact ZeroPeel.callsOk_mkConstStoreRun _ _ _ _ (fun p2 _ => hEnd (2 + p2)) _ _ _
      | succ s2 =>
        cases s2 <;>
          exact ZeroPeel.callsOk_mkConstStoreRun _ _ _ _ (fun p2 _ => hEnd (2 + p2)) _ _ _
  cases trip / (8 >>> st.shift) with
  | zero => exact hRem 0 0
  | succ _ =>
    simp only [PassFlatKit.callsOkTF_let, PassFlatKit.callsOkTF_store]
    exact ZeroPeel.callsOk_mkConstStoreRun i64 st.fill64 8 _ hRem _ 1 8

public theorem callsOk_tryNormSmallFillSingle {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv}
    {ts0 : List Ty} {body k res : TFlat rs}
    (hBody : PassFlatKit.callsOkTF allowed exits body)
    (ht : tryNormSmallFillSingle cenv benv ts0 body k = some res) :
    PassFlatKit.callsOkTF allowed exits res := by
  obtain ⟨_, hCase⟩ := tryNormSmallFillSingle_eq_some ht
  rcases hCase with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ <;>
    exact callsOk_mkNormSmallFill _ _ _ _ _ (callsOk_stripJnzFalse body hBody)

private theorem unrollCountedSingle_match7_elim {rs : List Ty}
    {f32 : Arg K i32 → Option (TFlat rs)} {f64 : Arg K i64 → Option (TFlat rs)}
    {ts0 : List Ty} {k : TFlat rs} {res : TFlat rs}
    (ht : ZeroPeel.unrollCountedSingle.match_7 (fun _ _ => Option (TFlat rs)) ts0 k f32 f64
      (fun _ _ => none) = some res) :
    (∃ initArg : Arg K i32, ts0 = [i32] ∧ k = .jump (ts := [i32]) 0 (initArg, ()) ∧
      f32 initArg = some res) ∨
    (∃ initArg : Arg K i64, ts0 = [i64] ∧ k = .jump (ts := [i64]) 0 (initArg, ()) ∧
      f64 initArg = some res) := by
  unfold ZeroPeel.unrollCountedSingle.match_7 at ht
  cases ts0 with
  | nil => cases ht
  | cons t0 ts0' =>
    cases t0 with
    | bool | float _ | pair _ _ => cases ht
    | bits w =>
      cases ts0' with
      | cons _ _ =>
        dsimp only [ZeroPeel.zpLoops._sparseCasesOn_1, ZeroPeel.argToSym64._sparseCasesOn_1,
          ZeroPeel.zpLoops._sparseCasesOn_2] at ht
        by_cases h32 : w = 32
        · subst h32; rw [dite_eq_left rfl] at ht; cases ht
        · rw [dite_eq_right h32] at ht
          by_cases h64 : w = 64
          · subst h64; rw [dite_eq_left rfl] at ht; cases ht
          · rw [dite_eq_right h64] at ht; cases ht
      | nil =>
        dsimp only [ZeroPeel.zpLoops._sparseCasesOn_1, ZeroPeel.argToSym64._sparseCasesOn_1,
          ZeroPeel.zpLoops._sparseCasesOn_2] at ht
        by_cases h32 : w = 32
        · subst h32; rw [dite_eq_left rfl] at ht; dsimp only at ht
          cases k with
          | @jump ts' j args =>
            dsimp only [ZeroPeel.isCopyLikeSingle._sparseCasesOn_1] at ht
            cases ts' with
            | nil => cases ht
            | cons t' ts'' =>
              cases t' with
              | bool | float _ | pair _ _ => cases ht
              | bits w' =>
                dsimp only [ZeroPeel.zpLoops._sparseCasesOn_1,
                  ZeroPeel.argToSym64._sparseCasesOn_1, ZeroPeel.zpLoops._sparseCasesOn_2] at ht
                by_cases hw' : w' = 32
                · subst hw'; rw [dite_eq_left rfl] at ht; dsimp only at ht
                  cases ts'' with
                  | cons _ _ => cases ht
                  | nil =>
                    dsimp only [ZeroPeel.zpLoops._sparseCasesOn_2] at ht
                    cases j with
                    | succ _ => rw [dite_eq_right (Nat.succ_ne_zero _)] at ht; cases ht
                    | zero =>
                      rcases args with ⟨initArg, ⟨⟩⟩
                      rw [dite_eq_left rfl] at ht
                      exact Or.inl ⟨initArg, rfl, rfl, ht⟩
                · rw [dite_eq_right hw'] at ht; cases ht
          | _ =>
            rw [ZeroPeel.isCopyLikeSingle._sparseCasesOn_1.else_eq _ _ _
              (by dsimp only [TFlat.ctorIdx, Nat.hasNotBit]
                  exact Nat.ne_of_beq_eq_false rfl)] at ht
            cases ht
        · rw [dite_eq_right h32] at ht
          by_cases h64 : w = 64
          · subst h64; rw [dite_eq_left rfl] at ht; dsimp only at ht
            cases k with
            | @jump ts' j args =>
              dsimp only [ZeroPeel.isCopyLikeSingle._sparseCasesOn_1] at ht
              cases ts' with
              | nil => cases ht
              | cons t' ts'' =>
                cases t' with
                | bool | float _ | pair _ _ => cases ht
                | bits w' =>
                  dsimp only [ZeroPeel.zpLoops._sparseCasesOn_1,
                    ZeroPeel.argToSym64._sparseCasesOn_1, ZeroPeel.zpLoops._sparseCasesOn_2] at ht
                  by_cases hw' : w' = 64
                  · subst hw'; rw [dite_eq_left rfl] at ht; dsimp only at ht
                    cases ts'' with
                    | cons _ _ => cases ht
                    | nil =>
                      dsimp only [ZeroPeel.zpLoops._sparseCasesOn_2] at ht
                      cases j with
                      | succ _ => rw [dite_eq_right (Nat.succ_ne_zero _)] at ht; cases ht
                      | zero =>
                        rcases args with ⟨initArg, ⟨⟩⟩
                        rw [dite_eq_left rfl] at ht
                        exact Or.inr ⟨initArg, rfl, rfl, ht⟩
                  · rw [dite_eq_right hw'] at ht; cases ht
            | _ =>
              rw [ZeroPeel.isCopyLikeSingle._sparseCasesOn_1.else_eq _ _ _
                (by dsimp only [TFlat.ctorIdx, Nat.hasNotBit]
                    exact Nat.ne_of_beq_eq_false rfl)] at ht
              cases ht
          · rw [dite_eq_right h64] at ht; cases ht

private theorem trySmallConstFillSingle_eq_some {rs : List Ty} {unrollN : Nat}
    {cenv : ZeroPeel.ConstEnv} {ts0 : List Ty} {body k res : TFlat rs}
    (ht : ZeroPeel.trySmallConstFillSingle unrollN cenv ts0 body k = some res) :
    (∃ (isLt : Bool) (initArg bnd : Arg K i32) (st : ZeroPeel.StoreSpec),
      ts0 = [i32] ∧ k = .jump (ts := [i32]) 0 (initArg, ()) ∧
      ZeroPeel.matchMultiFillBody true #[] body = some (.b32 isLt bnd, [st]) ∧
      ZeroPeel.trySmallConstFill unrollN cenv 32 isLt initArg bnd st body = some res) ∨
    (∃ (initArg : Arg K i64) (spec : ZeroPeel.FillSpec),
      ts0 = [i64] ∧ k = .jump (ts := [i64]) 0 (initArg, ()) ∧
      ZeroPeel.matchFillBody #[] body = some spec ∧
      ZeroPeel.trySmallConstFill unrollN cenv 64 spec.isLt initArg spec.bound
        { base := spec.base, off? := spec.off?, shift := spec.shift, fill64 := spec.fill64 }
        body = some res) := by
  dsimp only [ZeroPeel.trySmallConstFillSingle] at ht
  obtain ⟨_, ht⟩ := ite_none_some ht
  rcases unrollCountedSingle_match7_elim ht with ⟨initArg, rfl, rfl, ht⟩ | ⟨initArg, rfl, rfl, ht⟩
  · cases hm : ZeroPeel.matchMultiFillBody true #[] body with
    | none => rw [hm] at ht; cases ht
    | some p =>
      rcases p with ⟨fb, stores⟩
      cases fb with
      | b64 _ _ => rw [hm] at ht; cases ht
      | b32 isLt bnd =>
        cases stores with
        | nil => rw [hm] at ht; cases ht
        | cons st rest =>
          cases rest with
          | cons _ _ => rw [hm] at ht; cases ht
          | nil => rw [hm] at ht; exact Or.inl ⟨isLt, initArg, bnd, st, rfl, rfl, rfl, ht⟩
  · cases hm : ZeroPeel.matchFillBody #[] body with
    | none => rw [hm] at ht; cases ht
    | some spec => rw [hm] at ht; exact Or.inr ⟨initArg, spec, rfl, rfl, rfl, ht⟩

public theorem wfCheck_trySmallConstFillSingle {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {unrollN : Nat} {cenv : ZeroPeel.ConstEnv}
    {ts0 : List Ty} {body k res : TFlat rs}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (ht : ZeroPeel.trySmallConstFillSingle unrollN cenv ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  simp only [t_step_simp, and_true] at hwf
  rcases trySmallConstFillSingle_eq_some ht with
    ⟨_, _, _, st, rfl, _, hm, ht1⟩ | ⟨_, spec, rfl, _, hm, ht1⟩
  · have hB1 : body.wfCheck ([] ++ i32 :: GOuter) ([i32] :: DOuter) = true := by
      simpa [t_step_simp] using hwf.1
    have hStWf := (ZeroPeel.matchMultiFillBody_wf body ⟨rfl, fun _ h => by cases h⟩ hB1 hm).2
      st (List.Mem.head _)
    exact ZeroPeel.wfCheck_trySmallConstFill hwf.1 hStWf.1 hStWf.2.1 ht1
  · have hSpecWf := ZeroPeel.matchFillBody_wf_empty body hwf.1 hm
    exact ZeroPeel.wfCheck_trySmallConstFill hwf.1 hSpecWf.2.1 hSpecWf.2.2.1 ht1

public theorem callsOk_trySmallConstFillSingle {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {unrollN : Nat} {cenv : ZeroPeel.ConstEnv}
    {ts0 : List Ty} {body k res : TFlat rs}
    (hBody : PassFlatKit.callsOkTF allowed exits body)
    (ht : ZeroPeel.trySmallConstFillSingle unrollN cenv ts0 body k = some res) :
    PassFlatKit.callsOkTF allowed exits res := by
  rcases trySmallConstFillSingle_eq_some ht with
    ⟨_, _, _, _, _, _, _, ht1⟩ | ⟨_, _, _, _, _, ht1⟩ <;>
    exact ZeroPeel.callsOk_trySmallConstFill hBody ht1

/-! ## Section 5: `widenFillVec16Single` Inversion & Syntactic WF Preservation -/

public theorem widenFillVec16Single_eq_some {cfg : CopyWidenConfig} {rs : List Ty}
    {ts0 : List Ty} {body k g : TFlat rs}
    (h : widenFillVec16Single cfg ts0 body k = some g) :
    ∃ (sp : FillVec16Spec) (initArg : Arg K (.bits sp.w)),
      ts0 = [.bits sp.w] ∧ k = .jump (ts := [.bits sp.w]) 0 (initArg, ()) ∧
      matchFillVec16Header sp.w 0 body = some sp ∧
      g = letBindTup (ts := [.bits sp.w]) (initArg, ()) 0
        (buildFillVec16Entry sp initArg
          (buildFillVec16Body sp (1 + sp.hdrDepth + sp.preDepth + 2) 1 body)
          (1 + sp.hdrDepth + sp.preDepth + 2) body) := by
  dsimp only [widenFillVec16Single] at h
  by_cases hnv : (!cfg.useVec16) = true
  · rw [ite_eq_left hnv] at h; cases h
  · rw [ite_eq_right hnv] at h
    cases hIv : matchIvShape ts0 with
    | none => rw [hIv] at h; cases h
    | some p =>
      rcases p with ⟨is32, isTwo⟩
      cases isTwo with
      | true => rw [hIv] at h; cases h
      | false =>
        rw [hIv] at h; dsimp only at h
        have hts := matchIvShape_eq_some hIv
        cases hJ : matchJump0As [.bits (ivW is32)] k with
        | none => rw [hJ] at h; cases h
        | some args =>
          rcases args with ⟨initArg, ⟨⟩⟩
          cases hm : matchFillVec16Header (ivW is32) 0 body with
          | none => rw [hJ, hm] at h; cases h
          | some sp =>
            rw [hJ, hm] at h; dsimp only at h
            by_cases hsp : sp.w = ivW is32
            · rw [dite_eq_left hsp] at h
              cases sp with
              | mk w0 hd pd pi f64 hn ii st =>
                dsimp only at hsp; subst hsp; cases h
                exact ⟨⟨ivW is32, hd, pd, pi, f64, hn, ii, st⟩, initArg, hts,
                  matchJump0As_eq_some hJ, hm, rfl⟩
            · rw [dite_eq_right hsp] at h; cases h

public theorem matchAddVarImm_eq_some {w p : Nat} {off : BitVec w} {ts : List Ty} {op : Op K ts}
    (h : matchAddVarImm w op = some (p, off)) :
    ∃ hts : ts = [.bits w],
      hts ▸ op = op2 (.add (.bits w)) (.var p) (.imm off) ∨
      hts ▸ op = op2 (.add (.bits w)) (.imm off) (.var p) := by
  rcases op with ⟨code, args⟩
  cases code with
  | add t =>
    dsimp only [matchAddVarImm] at h
    by_cases ht : t = .bits w
    · subst ht; rw [dite_eq_left rfl] at h
      rcases args with ⟨a, b, ⟨⟩⟩
      cases a <;> cases b <;> dsimp only at h
      · cases h
      · cases h; exact ⟨rfl, Or.inl rfl⟩
      · cases h; exact ⟨rfl, Or.inr rfl⟩
      · cases h
    · rw [dite_eq_right ht] at h; cases h
  | _ => cases h

public theorem matchAddImm64_eq_true {targetIdx : Nat} {targetOff : BitVec 64} {ts : List Ty}
    {op : Op K ts} (h : matchAddImm64 targetIdx targetOff op = true) :
    ∃ hts : ts = [i64],
      hts ▸ op = op2 (.add i64) (.var targetIdx) (.imm targetOff) ∨
      hts ▸ op = op2 (.add i64) (.imm targetOff) (.var targetIdx) := by
  dsimp only [matchAddImm64] at h
  cases hm : matchAddVarImm 64 op with
  | none => rw [hm] at h; cases h
  | some r =>
    rcases r with ⟨p, off⟩
    rw [hm] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩
    exact matchAddVarImm_eq_some hm

public theorem matchStepTail_eq_some {rs : List Ty} {w iIdx : Nat} {step : BitVec w} {tf : TFlat rs}
    (hm : matchStepTail w tf = some (iIdx, step)) :
    tf = .let_ (op2 (.add (.bits w)) (.var iIdx) (.imm step))
      (.jump (ts := [.bits w]) 0 (.var 0, ())) ∨
    tf = .let_ (op2 (.add (.bits w)) (.imm step) (.var iIdx))
      (.jump (ts := [.bits w]) 0 (.var 0, ())) := by
  cases tf with
  | let_ op k =>
    dsimp only [matchStepTail] at hm
    cases hAdd : matchAddVarImm w op with
    | none => rw [hAdd] at hm; cases hm
    | some r =>
      rcases r with ⟨p, off⟩; rw [hAdd] at hm
      cases hJ : matchJump0As [.bits w] k with
      | none => rw [hJ] at hm; cases hm
      | some jargs =>
        rcases jargs with ⟨a0, ⟨⟩⟩
        cases a0 with
        | imm _ => rw [hJ] at hm; cases hm
        | var idx =>
          rw [hJ] at hm; dsimp only at hm
          by_cases hz : (idx == 0) = true
          · rw [ite_eq_left hz] at hm; cases hm
            obtain rfl := beq_iff_eq.mp hz
            obtain rfl := matchJump0As_eq_some hJ
            obtain ⟨rfl, hOp | hOp⟩ := matchAddVarImm_eq_some hAdd <;> dsimp only at hOp
            · exact Or.inl (by rw [hOp])
            · exact Or.inr (by rw [hOp])
          · rw [ite_eq_right hz] at hm; cases hm
  | _ => cases hm

public theorem matchFillVec16Prefix_store_inv {rs : List Ty} {w hdrDepth preDepth : Nat}
    {t0 : Ty} {v : Arg K t0} {a : Arg K i64} {rest : TFlat rs} {sp : FillVec16Spec}
    (hm : matchFillVec16Prefix w hdrDepth preDepth (.store (t := t0) v a rest) = some sp) :
    ∃ (ht : t0 = i64) (fill64 : BitVec 64) (ptrIdx halfN iIdx : Nat) (step : BitVec w),
      ht ▸ v = (Arg.imm fill64 : Arg K i64) ∧
      a = .var ptrIdx ∧
      ptrIdx < 1 + hdrDepth + preDepth ∧
      matchContigI64Stores w fill64 ptrIdx 1 rest = some (halfN, iIdx, step) ∧
      2 * halfN - 1 ≤ iIdx ∧ iIdx < 2 * halfN - 1 + preDepth + hdrDepth + 1 ∧
      sp = { w, hdrDepth, preDepth, ptrIdx, fill64, halfN, iIdx, step } := by
  dsimp only [matchFillVec16Prefix] at hm
  by_cases ht : t0 = i64
  · subst ht; rw [dite_eq_left rfl] at hm; dsimp only at hm
    cases v with
    | var _ => cases hm
    | imm fill64 =>
      cases a with
      | imm _ => cases hm
      | var ptrIdx =>
        dsimp only at hm
        by_cases hptr : ptrIdx < 1 + hdrDepth + preDepth
        · dsimp only [K] at hptr; rw [ite_eq_left hptr] at hm
          cases hmc : matchContigI64Stores w fill64 ptrIdx 1 rest with
          | none => rw [hmc] at hm; cases hm
          | some r =>
            rcases r with ⟨halfN, iIdx, step⟩; rw [hmc] at hm; dsimp only at hm
            by_cases hiBnd : (2 * halfN - 1 ≤ iIdx &&
                iIdx < 2 * halfN - 1 + preDepth + hdrDepth + 1) = true
            · rw [ite_eq_left hiBnd] at hm; cases hm
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hiBnd
              exact ⟨rfl, fill64, ptrIdx, halfN, iIdx, step,
                rfl, rfl, hptr, hmc, hiBnd.1, hiBnd.2, rfl⟩
            · rw [ite_eq_right hiBnd] at hm; cases hm
        · rw [ite_eq_right hptr] at hm; cases hm
  · rw [dite_eq_right ht] at hm; cases hm

private theorem matchStepTail_wf {rs : List Ty} {w iIdx : Nat} {step : BitVec w}
    {G : List Ty} {D : List (List Ty)} {tf : TFlat rs}
    (hwf : tf.wfCheck G D = true) (hm : matchStepTail w tf = some (iIdx, step)) :
    listGet? G iIdx = some (.bits w) := by
  rcases matchStepTail_eq_some hm with rfl | rfl <;>
    (simp only [t_step_simp, eq_self, true_and, and_true] at hwf
     exact PassFlatKit.checkArg_var_iff.mp hwf.1)

private theorem matchContigI64Stores_tail_wf {rs : List Ty} {w halfN iIdx k : Nat}
    {step : BitVec w} {D : List (List Ty)} {tf : TFlat rs} {GTemps GBase : List Ty}
    (hk64 : k ≤ 64) (hlen : GTemps.length = k - 1)
    (hwf : tf.wfCheck (GTemps ++ GBase) D = true)
    (ht : (if 4 ≤ k && k % 2 == 0 then
        (matchStepTail w tf).map fun (iIdx', step') => (k / 2, iIdx', step') else none) =
      some (halfN, iIdx, step)) :
    2 ≤ halfN ∧ halfN ≤ 32 ∧
      (2 * halfN - 1 ≤ iIdx → listGet? GBase (iIdx - (2 * halfN - 1)) = some (.bits w)) := by
  by_cases hcond : (4 ≤ k && k % 2 == 0) = true
  · rw [ite_eq_left hcond] at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases Option.map_eq_some_iff.mp ht with ⟨⟨iIdx', step'⟩, hst, heq⟩; cases heq
    have hget := matchStepTail_wf hwf hst
    refine ⟨by omega, by omega, fun hge => ?_⟩
    rwa [listGet?_append_drop GTemps GBase iIdx (by omega),
      show iIdx - GTemps.length = iIdx - (2 * (k / 2) - 1) by omega] at hget
  · rw [ite_eq_right hcond] at ht; cases ht

private theorem matchContigI64Stores_wf {rs : List Ty} {w ptrIdx halfN iIdx : Nat}
    {fill64 : BitVec 64} {step : BitVec w} {D : List (List Ty)} :
    ∀ (k : Nat) (tf : TFlat rs) (GTemps GBase : List Ty),
      1 ≤ k → k ≤ 64 → GTemps.length = k - 1 →
      tf.wfCheck (GTemps ++ GBase) D = true →
      matchContigI64Stores w fill64 ptrIdx k tf = some (halfN, iIdx, step) →
      2 ≤ halfN ∧ halfN ≤ 32 ∧
        (2 * halfN - 1 ≤ iIdx → listGet? GBase (iIdx - (2 * halfN - 1)) = some (.bits w))
  | k, .let_ op k1, GTemps, GBase, _, hk64, hlen, hwf, hm => by
    cases k1 with
    | store v a rest =>
      rename_i t
      dsimp only [matchContigI64Stores] at hm
      by_cases ht : t = i64
      · subst ht; rw [dite_eq_left rfl] at hm; dsimp only at hm
        cases v with
        | var _ => cases hm
        | imm c =>
          cases a with
          | imm _ => cases hm
          | var idx =>
            dsimp only at hm
            by_cases hcond : (idx == 0 && k < 64 &&
                matchAddImm64 (ptrIdx + (k - 1)) (BitVec.ofNat 64 (8 * k)) op && c == fill64) = true
            · rw [ite_eq_left hcond] at hm
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
              simp only [t_step_simp] at hwf
              obtain rfl := (matchAddImm64_eq_true hcond.1.2).1
              exact matchContigI64Stores_wf (k + 1) rest (i64 :: GTemps) GBase
                (by omega) (by omega) (by simp [hlen]; omega) hwf.2.2.2 hm
            · rw [ite_eq_right hcond] at hm; cases hm
      · rw [dite_eq_right ht] at hm; cases hm
    | _ => exact matchContigI64Stores_tail_wf hk64 hlen hwf hm
  | _, .roAddr .., _, _, _, hk64, hlen, hwf, hm | _, .fnAddr .., _, _, _, hk64, hlen, hwf, hm
  | _, .load .., _, _, _, hk64, hlen, hwf, hm | _, .store .., _, _, _, hk64, hlen, hwf, hm
  | _, .call .., _, _, _, hk64, hlen, hwf, hm | _, .callTable .., _, _, _, hk64, hlen, hwf, hm
  | _, .callInd .., _, _, _, hk64, hlen, hwf, hm | _, .stackalloc .., _, _, _, hk64, hlen, hwf, hm
  | _, .jnz .., _, _, _, hk64, hlen, hwf, hm | _, .jump .., _, _, _, hk64, hlen, hwf, hm
  | _, .ret .., _, _, _, hk64, hlen, hwf, hm | _, .exit .., _, _, _, hk64, hlen, hwf, hm
  | _, .hlt, _, _, _, hk64, hlen, hwf, hm | _, .group .., _, _, _, hk64, hlen, hwf, hm =>
    matchContigI64Stores_tail_wf hk64 hlen hwf hm

private theorem wfCheck_mkV4i32StoreChainGo {rs : List Ty} {D : List (List Ty)}
    (vfill0 ptr0 : Nat) :
    ∀ (m r : Nat) (tail : TFlat rs) (G : List Ty),
      1 ≤ m → listGet? G (ptr0 + (m - 1)) = some i64 →
      listGet? G (vfill0 + (m - 1)) = some v4i32 →
      (∀ GAdd : List Ty, GAdd.length = r → tail.wfCheck (GAdd ++ G) D = true) →
      (mkV4i32StoreChainGo vfill0 ptr0 m r tail).wfCheck G D = true
  | _, 0, _, _, _, _, _, htail => htail [] rfl
  | m, r + 1, tail, G, _, hp, hv, htail => by
    dsimp only [mkV4i32StoreChainGo]
    simp only [t_step_simp, eq_self, true_and, and_true]
    exact ⟨PassFlatKit.checkArg_var_iff.mpr hp,
      PassFlatKit.checkArg_var_iff.mpr
        (by rw [show vfill0 + m = (vfill0 + (m - 1)) + 1 by omega]; exact hv),
      wfCheck_mkV4i32StoreChainGo vfill0 ptr0 (m + 1) r tail (i64 :: G) (by omega)
        (by rw [show ptr0 + (m + 1 - 1) = (ptr0 + (m - 1)) + 1 by omega]; exact hp)
        (by rw [show vfill0 + (m + 1 - 1) = (vfill0 + (m - 1)) + 1 by omega]; exact hv)
        fun GAdd hlen => by
          have h := htail (GAdd ++ [i64]) (by simp [hlen]); rwa [List.append_assoc] at h⟩

private theorem wfCheck_mkV4i32StoreChain {rs : List Ty} {D : List (List Ty)}
    {vfill0 ptr0 halfN : Nat} {tail : TFlat rs} {G : List Ty}
    (hPos : 1 ≤ halfN) (hp : listGet? G ptr0 = some i64) (hv : listGet? G vfill0 = some v4i32)
    (htail : ∀ GAdd : List Ty, GAdd.length = halfN - 1 → tail.wfCheck (GAdd ++ G) D = true) :
    (mkV4i32StoreChain vfill0 ptr0 halfN tail).wfCheck G D = true := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : halfN ≠ 0)
  dsimp only [mkV4i32StoreChain]; simp only [t_step_simp]
  exact ⟨PassFlatKit.checkArg_var_iff.mpr hv, PassFlatKit.checkArg_var_iff.mpr hp,
    wfCheck_mkV4i32StoreChainGo vfill0 ptr0 1 r tail G (by omega)
      (by simpa using hp) (by simpa using hv) (by simpa using htail)⟩

private theorem wfCheck_buildFillVec16Prefix {rs : List Ty} {w hdrDepth : Nat}
    {sp : FillVec16Spec} {GExtra GOuter : List Ty} {D : List (List Ty)} :
    ∀ (t : TFlat rs) (GLocal : List Ty) (preDepth : Nat),
      GLocal.length = 1 + hdrDepth + preDepth → listGet? GExtra 0 = some v4i32 →
      t.wfCheck (GLocal ++ GOuter) ([.bits w] :: D) = true →
      matchFillVec16Prefix w hdrDepth preDepth t = some sp →
      sp.w = w ∧ sp.hdrDepth = hdrDepth ∧
        (buildFillVec16Prefix sp GExtra.length GLocal.length t).wfCheck
          (GLocal ++ (GExtra ++ GOuter)) ([.bits w] :: D) = true
  | .let_ (ts := ts) op k, GLocal, preDepth, hlen, hv0, hwf, hm => by
    dsimp only [matchFillVec16Prefix] at hm
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm; simp only [t_step_simp] at hwf
      dsimp only [buildFillVec16Prefix]
      have hsub := wfCheck_buildFillVec16Prefix k (pushTypes ts GLocal) (preDepth + ts.length)
        (by rw [pushTypes_length]; omega) hv0 (by rw [← pushTypes_append]; exact hwf.2) hm
      refine ⟨hsub.1, hsub.2.1, ?_⟩
      simp only [t_step_simp]
      rw [pushTypes_append, show GLocal.length + ts.length = (pushTypes ts GLocal).length by
        rw [pushTypes_length, Nat.add_comm]]
      exact ⟨by rw [checkArgs_shiftTupAbove]; exact hwf.1, hsub.2.2⟩
    · rw [ite_eq_right hpure] at hm; cases hm
  | .store v a rest, GLocal, preDepth, hlen, hv0, hwf, hm => by
    obtain ⟨rfl, fill64, ptrIdx, halfN, iIdx, step, rfl, rfl, hptr, hmc, hiLo, hiHi, rfl⟩ :=
      matchFillVec16Prefix_store_inv hm
    simp only [t_step_simp] at hwf
    have hptrGet : listGet? GLocal ptrIdx = some i64 := by
      have hg := PassFlatKit.checkArg_var_iff.mp hwf.2.1
      rwa [PassFlatKit.listGet?_append_left (by omega)] at hg
    have hmcWf := matchContigI64Stores_wf 1 rest [] (GLocal ++ GOuter)
      (by omega) (by omega) rfl hwf.2.2 hmc
    have hiGet : listGet? GLocal (iIdx - (2 * halfN - 1)) = some (.bits w) := by
      have hg := hmcWf.2.2 hiLo
      rwa [PassFlatKit.listGet?_append_left (by omega)] at hg
    refine ⟨rfl, rfl, ?_⟩; dsimp only [buildFillVec16Prefix]
    refine wfCheck_mkV4i32StoreChain (by have := hmcWf.1; omega)
      (by rw [PassFlatKit.listGet?_append_left (by omega)]; exact hptrGet) ?_ ?_
    · rw [listGet?_append_drop GLocal _ GLocal.length (Nat.le_refl _), Nat.sub_self,
        PassFlatKit.listGet?_append_left (by cases GExtra with
          | nil => cases hv0 | cons _ _ => exact Nat.succ_pos _)]; exact hv0
    · intro GAdd hAdd
      simp only [t_step_simp, eq_self, true_and, and_true]
      refine ⟨PassFlatKit.checkArg_var_iff.mpr ?_,
        StepSimp.checkArgs_cons_eq_true _ _ _ |>.mpr ⟨by simp [t_step_simp], rfl⟩⟩
      rw [listGet?_append_drop GAdd _ _ (by have := hmcWf.1; omega),
        show iIdx - halfN - GAdd.length = iIdx - (2 * halfN - 1) by have := hmcWf.1; omega,
        PassFlatKit.listGet?_append_left (by omega)]
      exact hiGet
  | .roAddr .., _, _, _, _, _, hm | .fnAddr .., _, _, _, _, _, hm | .load .., _, _, _, _, _, hm
  | .call .., _, _, _, _, _, hm | .callTable .., _, _, _, _, _, hm | .callInd .., _, _, _, _, _, hm
  | .stackalloc .., _, _, _, _, _, hm
  | .jnz .., _, _, _, _, _, hm | .jump .., _, _, _, _, _, hm | .ret .., _, _, _, _, _, hm
  | .exit .., _, _, _, _, _, hm | .hlt, _, _, _, _, _, hm
  | .group .., _, _, _, _, _, hm => by cases hm

private theorem wfCheck_buildFillVec16Body {rs : List Ty} {w : Nat}
    {sp : FillVec16Spec} {GExtra GOuter : List Ty} {D : List (List Ty)} :
    ∀ (body : TFlat rs) (GLocal : List Ty) (hdrDepth : Nat),
      GLocal.length = 1 + hdrDepth → listGet? GExtra 0 = some v4i32 →
      body.wfCheck (GLocal ++ GOuter) ([.bits w] :: D) = true →
      matchFillVec16Header w hdrDepth body = some sp →
      sp.w = w ∧
        (buildFillVec16Body sp GExtra.length GLocal.length body).wfCheck
          (GLocal ++ (GExtra ++ GOuter)) ([.bits w] :: D) = true
  | .let_ (ts := ts) op k, GLocal, hdrDepth, hlen, hv0, hwf, hm => by
    dsimp only [matchFillVec16Header] at hm
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm; simp only [t_step_simp] at hwf
      dsimp only [buildFillVec16Body]
      have hsub := wfCheck_buildFillVec16Body k (pushTypes ts GLocal) (hdrDepth + ts.length)
        (by rw [pushTypes_length]; omega) hv0 (by rw [← pushTypes_append]; exact hwf.2) hm
      refine ⟨hsub.1, ?_⟩; simp only [t_step_simp]
      refine ⟨by rw [checkArgs_shiftTupAbove]; exact hwf.1, ?_⟩
      rw [pushTypes_append, show GLocal.length + ts.length = (pushTypes ts GLocal).length by
        rw [pushTypes_length, Nat.add_comm]]
      exact hsub.2
    · rw [ite_eq_right hpure] at hm; cases hm
  | .jnz c t e, GLocal, hdrDepth, hlen, hv0, hwf, hm => by
    dsimp only [matchFillVec16Header] at hm
    by_cases hcond : (zpJumps 0 e == 0 && noCallsBool e) = true
    · rw [ite_eq_left hcond] at hm; simp only [t_step_simp] at hwf
      have hp := wfCheck_buildFillVec16Prefix t GLocal 0 hlen hv0 hwf.2.1 hm
      dsimp only [buildFillVec16Body]; simp only [t_step_simp]
      exact ⟨hp.1, by rw [checkArg_shiftArgAbove]; exact hwf.1, hp.2.2,
        by rw [wfCheck_shiftTFlat]; exact hwf.2.2⟩
    · rw [ite_eq_right hcond] at hm; cases hm
  | .roAddr .., _, _, _, _, _, hm | .fnAddr .., _, _, _, _, _, hm | .load .., _, _, _, _, _, hm
  | .store .., _, _, _, _, _, hm | .call .., _, _, _, _, _, hm | .callTable .., _, _, _, _, _, hm
  | .callInd .., _, _, _, _, _, hm
  | .stackalloc .., _, _, _, _, _, hm | .jump .., _, _, _, _, _, hm | .ret .., _, _, _, _, _, hm
  | .exit .., _, _, _, _, _, hm | .hlt, _, _, _, _, _, hm
  | .group .., _, _, _, _, _, hm => by cases hm

private theorem wfCheck_buildFillVec16EntryPrefix {rs : List Ty} {w hdrDepth : Nat}
    {sp : FillVec16Spec} {initArg : Arg K (.bits sp.w)} {vecBody : TFlat rs}
    {GOuter : List Ty} {D : List (List Ty)} (hspW : sp.w = w)
    (hInit : checkArg GOuter (.bits sp.w) initArg = true)
    (hVec : ∀ GExtra : List Ty, GExtra.length = 1 + sp.hdrDepth + sp.preDepth + 2 →
      listGet? GExtra 0 = some v4i32 →
      vecBody.wfCheck ([.bits sp.w] ++ (GExtra ++ GOuter)) ([.bits sp.w] :: D) = true) :
    ∀ (t : TFlat rs) (GLocal : List Ty) (preDepth : Nat),
      GLocal.length = 1 + hdrDepth + preDepth →
      t.wfCheck (GLocal ++ GOuter) ([.bits w] :: D) = true →
      matchFillVec16Prefix w hdrDepth preDepth t = some sp →
      (buildFillVec16EntryPrefix sp initArg vecBody (1 + sp.hdrDepth + sp.preDepth + 2) t).wfCheck
        (GLocal ++ GOuter) D = true
  | .let_ (ts := ts) op k, GLocal, preDepth, hlen, hwf, hm => by
    dsimp only [matchFillVec16Prefix] at hm
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm; simp only [t_step_simp] at hwf
      dsimp only [buildFillVec16EntryPrefix]; simp only [t_step_simp]; rw [pushTypes_append]
      exact ⟨hwf.1, wfCheck_buildFillVec16EntryPrefix hspW hInit hVec k (pushTypes ts GLocal)
        (preDepth + ts.length) (by rw [pushTypes_length]; omega)
        (by rw [← pushTypes_append]; exact hwf.2) hm⟩
    · rw [ite_eq_right hpure] at hm; cases hm
  | .store v a rest, GLocal, preDepth, hlen, hwf, hm => by
    obtain ⟨rfl, fill64, ptrIdx, halfN, iIdx, step, rfl, rfl, _, _, _, _, rfl⟩ :=
      matchFillVec16Prefix_store_inv hm
    simp only [t_step_simp] at hwf
    have hptrOk : checkArg (GLocal ++ GOuter) i64 (.var ptrIdx) = true := hwf.2.1
    dsimp only [buildFillVec16EntryPrefix]
    simp only [t_step_simp, eq_self, true_and, and_true]
    let GExtra := v4i32 :: i64 :: GLocal
    have hExtraLen : GExtra.length = 1 + hdrDepth + preDepth + 2 := by simp [GExtra, hlen]
    refine ⟨hptrOk, hptrOk, hptrOk, hVec GExtra hExtraLen rfl,
      StepSimp.checkArgs_cons_eq_true _ _ _ |>.mpr ⟨?_, rfl⟩⟩
    change checkArg (GExtra ++ GOuter) (.bits w)
      (tArgShift (1 + hdrDepth + preDepth + 2) initArg) = true
    rw [← hExtraLen, wfCheck_tArgShift]; exact hInit
  | .roAddr .., _, _, _, _, hm | .fnAddr .., _, _, _, _, hm | .load .., _, _, _, _, hm
  | .call .., _, _, _, _, hm | .callTable .., _, _, _, _, hm | .callInd .., _, _, _, _, hm
  | .stackalloc .., _, _, _, _, hm
  | .jnz .., _, _, _, _, hm | .jump .., _, _, _, _, hm | .ret .., _, _, _, _, hm
  | .exit .., _, _, _, _, hm | .hlt, _, _, _, _, hm | .group .., _, _, _, _, hm => by cases hm

private theorem wfCheck_buildFillVec16Entry {rs : List Ty} {w : Nat}
    {sp : FillVec16Spec} {initArg : Arg K (.bits sp.w)} {vecBody : TFlat rs}
    {GOuter : List Ty} {D : List (List Ty)} (hspW : sp.w = w)
    (hInit : checkArg GOuter (.bits sp.w) initArg = true)
    (hVec : ∀ GExtra : List Ty, GExtra.length = 1 + sp.hdrDepth + sp.preDepth + 2 →
      listGet? GExtra 0 = some v4i32 →
      vecBody.wfCheck ([.bits sp.w] ++ (GExtra ++ GOuter)) ([.bits sp.w] :: D) = true) :
    ∀ (body : TFlat rs) (GLocal : List Ty) (hdrDepth : Nat),
      GLocal.length = 1 + hdrDepth →
      body.wfCheck (GLocal ++ GOuter) ([.bits w] :: D) = true →
      matchFillVec16Header w hdrDepth body = some sp →
      (buildFillVec16Entry sp initArg vecBody (1 + sp.hdrDepth + sp.preDepth + 2) body).wfCheck
        (GLocal ++ GOuter) D = true
  | .let_ (ts := ts) op k, GLocal, hdrDepth, hlen, hwf, hm => by
    dsimp only [matchFillVec16Header] at hm
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm; simp only [t_step_simp] at hwf
      dsimp only [buildFillVec16Entry]; simp only [t_step_simp]; rw [pushTypes_append]
      exact ⟨hwf.1, wfCheck_buildFillVec16Entry hspW hInit hVec k (pushTypes ts GLocal)
        (hdrDepth + ts.length) (by rw [pushTypes_length]; omega)
        (by rw [← pushTypes_append]; exact hwf.2) hm⟩
    · rw [ite_eq_right hpure] at hm; cases hm
  | .jnz c t e, GLocal, hdrDepth, hlen, hwf, hm => by
    dsimp only [matchFillVec16Header] at hm
    by_cases hcond : (zpJumps 0 e == 0 && noCallsBool e) = true
    · rw [ite_eq_left hcond] at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      simp only [t_step_simp] at hwf
      dsimp only [buildFillVec16Entry]; simp only [t_step_simp]
      refine ⟨hwf.1, wfCheck_buildFillVec16EntryPrefix hspW hInit hVec t GLocal 0 hlen
        hwf.2.1 hm, ?_⟩
      have hu := wfCheck_unshiftLabelsTFlat (GLocal ++ GOuter) [.bits w] [] D e hcond.1
      simpa using hu.trans hwf.2.2
    · rw [ite_eq_right hcond] at hm; cases hm
  | .roAddr .., _, _, _, _, hm | .fnAddr .., _, _, _, _, hm | .load .., _, _, _, _, hm
  | .store .., _, _, _, _, hm | .call .., _, _, _, _, hm | .callTable .., _, _, _, _, hm
  | .callInd .., _, _, _, _, hm | .stackalloc .., _, _, _, _, hm
  | .jump .., _, _, _, _, hm | .ret .., _, _, _, _, hm | .exit .., _, _, _, _, hm
  | .hlt, _, _, _, _, hm | .group .., _, _, _, _, hm => by cases hm

public theorem wfCheck_widenFillVec16Single {cfg : CopyWidenConfig} {rs : List Ty}
    {ts0 : List Ty} {body k g : TFlat rs} {G : List Ty} {D : List (List Ty)}
    (hwfB : body.wfCheck (pushTypes ts0 G) (ts0 :: D) = true)
    (hwfK : k.wfCheck G (ts0 :: D) = true)
    (h : widenFillVec16Single cfg ts0 body k = some g) :
    g.wfCheck G D = true := by
  obtain ⟨sp, initArg, rfl, rfl, hm, rfl⟩ := widenFillVec16Single_eq_some h
  simp only [t_step_simp] at hwfK
  have hInit : checkArg G (.bits sp.w) initArg = true :=
    (StepSimp.checkArgs_cons_eq_true _ _ _ |>.mp hwfK.2).1
  have hVec : ∀ GExtra : List Ty, GExtra.length = 1 + sp.hdrDepth + sp.preDepth + 2 →
      listGet? GExtra 0 = some v4i32 →
      (buildFillVec16Body sp (1 + sp.hdrDepth + sp.preDepth + 2) 1 body).wfCheck
        ([.bits sp.w] ++ (GExtra ++ G)) ([.bits sp.w] :: D) = true := fun GExtra hlen hv0 => by
    have hb := wfCheck_buildFillVec16Body (GExtra := GExtra) (GOuter := G) (D := D)
      body [.bits sp.w] 0 rfl hv0 hwfB hm
    rw [← hlen]; exact hb.2
  exact wfCheck_letBindTup (ts := [.bits sp.w]) (initArg, ()) [] G _ hwfK.2
    (wfCheck_buildFillVec16Entry (GOuter := G) (D := D) rfl hInit hVec body [.bits sp.w] 0 rfl
      hwfB hm)

end CopyWiden
end LeanQbe.T
