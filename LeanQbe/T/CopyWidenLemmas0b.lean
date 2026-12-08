module

public import LeanQbe.T.CopyWiden
public import LeanQbe.T.ZeroPeelLemmas1
public import LeanQbe.T.ZeroPeelLemmas2
public import LeanQbe.T.ZeroPeelLemmas4
public import LeanQbe.T.Wf
public import LeanQbe.T.TFlatShiftKitLemmas
public import LeanQbe.T.PassFlatKit
import LeanQbe.T.OptUtilLemmas

/-!
# WF & Static Call-Closure Helpers for `LeanQbe.T.CopyWiden` Additions (`PR-W8-2`)

Proves:
1. `BaseKeyOk` / `BaseOffEnvWf` invariant and `resolveBaseOff_wf` / `evalBaseOffOp_wf`.
2. WF and `CallsOk` preservation for `mkPtrOff`, `emitCopyChunk4`, `emitCopyChunks4`,
   `emitCopyRem64`, `mkSmallDisjointCopy`, and `trySmallDisjointCopy`.
3. WF and `CallsOk` preservation for `mkNormSmallFill`, `tryNormSmallFillSingle`, and
   `ZeroPeel.trySmallConstFillSingle`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open TFlatShiftKit
open ZeroPeel

namespace CopyWiden

/-! ## Section 1: `BaseOffEnvWf` Invariant -/

@[expose] public def BaseKeyOk (G : List Ty) (d : Nat) : BaseKey → Prop
  | .local lvl => lvl < d ∧ checkArg G i64 (.var (d - 1 - lvl)) = true
  | .param idx => checkArg G i64 (.var (d + idx)) = true

public theorem baseKeyOk_checkArg {G : List Ty} {d : Nat} {key : BaseKey}
    (h : BaseKeyOk G d key) : checkArg G i64 (baseKeyToArg d key) = true := by
  cases key with
  | «local» _ => exact h.2
  | param _ => exact h

public theorem baseKeyOk_push {G : List Ty} {t : Ty} {d : Nat} {key : BaseKey}
    (h : BaseKeyOk G d key) : BaseKeyOk (t :: G) (d + 1) key := by
  cases key with
  | «local» lvl =>
    have hLt : lvl < d := h.1
    refine ⟨by omega, ?_⟩
    have hSub : d + 1 - 1 - lvl = (d - 1 - lvl) + 1 := by omega
    dsimp only [checkArg] at h ⊢
    rw [hSub, listGet?_cons_succ_eq]; exact h.2
  | param idx =>
    dsimp only [BaseKeyOk, checkArg] at h ⊢
    rw [show d + 1 + idx = (d + idx) + 1 by omega, listGet?_cons_succ_eq]; exact h

@[expose] public def BaseOffEnvWf (G : List Ty) (benv : BaseOffEnv) : Prop :=
  benv.size ≤ G.length ∧
  ∀ (lvl : Nat) (hl : lvl < benv.size) (key : BaseKey) (off : BitVec 64),
    benv[lvl] = some (key, off) → BaseKeyOk G benv.size key

public theorem baseOffEnvWf_empty {G : List Ty} : BaseOffEnvWf G #[] :=
  ⟨Nat.zero_le _, fun _ hl _ _ _ => by simp at hl⟩

public theorem resolveBaseOff_wf {G : List Ty} {benv : BaseOffEnv}
    (hWf : BaseOffEnvWf G benv) {a : Arg K i64} (ha : checkArg G i64 a = true)
    {key : BaseKey} {off : BitVec 64}
    (hr : resolveBaseOff benv a = some (key, off)) :
    BaseKeyOk G benv.size key := by
  cases a with
  | imm _ => simp [resolveBaseOff] at hr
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
        have hSub : benv.size - 1 - (benv.size - 1 - idx) = idx := by omega
        rw [hSub]; exact ha
    · rw [ite_eq_right hlt] at hr; cases hr
      dsimp only [BaseKeyOk]
      have hAdd : benv.size + (idx - benv.size) = idx := by omega
      rw [hAdd]; exact ha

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

public theorem evalBaseOffOp1_wf {G : List Ty} {benv : BaseOffEnv}
    (hWf : BaseOffEnvWf G benv) {ts : List Ty} (op : Op K ts)
    (hOp : checkArgs G op.args = true) {key : BaseKey} {off : BitVec 64}
    (he : evalBaseOffOp1 benv op = some (key, off)) :
    BaseKeyOk G benv.size key := by
  rcases op with ⟨code, args⟩
  cases code with
  | copy t =>
    dsimp only [evalBaseOffOp1] at he
    split at he
    · next ht =>
      subst ht; rcases args with ⟨a, ⟨⟩⟩
      dsimp only [checkArgs] at hOp; rw [Bool.and_true] at hOp
      exact resolveBaseOff_wf hWf hOp he
    · cases he
  | add t =>
    dsimp only [evalBaseOffOp1] at he
    split at he
    · next ht =>
      subst ht; rcases args with ⟨a, b, ⟨⟩⟩
      rw [checkArgs_pair_eq, Bool.and_eq_true] at hOp
      cases a <;> cases b <;> dsimp only at he
      · cases he
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at he
        obtain ⟨⟨k', o'⟩, hr', rfl, _⟩ := he
        exact resolveBaseOff_wf hWf hOp.1 hr'
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at he
        obtain ⟨⟨k', o'⟩, hr', rfl, _⟩ := he
        exact resolveBaseOff_wf hWf hOp.2 hr'
      · cases he
    · cases he
  | sub t =>
    dsimp only [evalBaseOffOp1] at he
    split at he
    · next ht =>
      subst ht; rcases args with ⟨a, b, ⟨⟩⟩
      rw [checkArgs_pair_eq, Bool.and_eq_true] at hOp
      cases b <;> dsimp only at he
      · cases he
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at he
        obtain ⟨⟨k', o'⟩, hr', rfl, _⟩ := he
        exact resolveBaseOff_wf hWf hOp.1 hr'
    · cases he
  | _ => dsimp only [evalBaseOffOp1] at he; cases he

public theorem evalBaseOffOp_wf {G : List Ty} {benv : BaseOffEnv}
    (hWf : BaseOffEnvWf G benv) {ts : List Ty} (op : Op K ts)
    (hOp : checkArgs G op.args = true) :
    BaseOffEnvWf (pushTypes ts G) (benv ++ (evalBaseOffOp benv op).toArray) := by
  cases ts with
  | nil => exact baseOffEnvWf_push_nones hWf []
  | cons t ts' =>
    cases ts' with
    | cons t2 ts'' =>
      have hEq : evalBaseOffOp benv op = (t :: t2 :: ts'').map fun _ => none := by
        dsimp only [evalBaseOffOp]
        split
        · next _ _ _ h _ => cases h
        · rfl
      rw [hEq]; exact baseOffEnvWf_push_nones hWf (t :: t2 :: ts'')
    | nil =>
      cases t with
      | bits w =>
        by_cases hw : w = 64
        · subst hw
          rw [pushTypes_cons_eq, pushTypes_nil_eq]
          have hArr : (evalBaseOffOp benv op).toArray = #[evalBaseOffOp1 benv op] := rfl
          rw [hArr, ← Array.push_eq_append]
          exact baseOffEnvWf_push hWf i64 (evalBaseOffOp1 benv op) fun key off he =>
            evalBaseOffOp1_wf hWf op hOp he
        · have hEq : evalBaseOffOp benv op = [none] := by
            dsimp only [evalBaseOffOp]
            split
            · next _ _ _ h _ => injection h with h1 _; injection h1 with h2; exact (hw h2).elim
            · rfl
          rw [hEq]; exact baseOffEnvWf_push_nones hWf [.bits w]
      | float _ | bool | pair _ _ => exact baseOffEnvWf_push_nones hWf _

/-! ## Section 2: `mkPtrOff`, `emitCopyChunk4`, `mkSmallDisjointCopy` WF & `CallsOk` -/

private theorem checkArg_i64_lvl {GLocal GOuter : List Ty} {lvl : Nat}
    (hLt : lvl < GLocal.length) (hTy : listGet? GLocal (GLocal.length - 1 - lvl) = some i64) :
    checkArg (GLocal ++ GOuter) i64 (.var (GLocal.length - 1 - lvl)) = true := by
  dsimp only [checkArg]
  rw [listGet?_eq_getElem?, List.getElem?_append_left (by omega), ← listGet?_eq_getElem?, hTy]
  rfl

private theorem listGet?_cons_lvl {GLocal : List Ty} {t : Ty} {lvl : Nat}
    (hLt : lvl < GLocal.length) (hTy : listGet? GLocal (GLocal.length - 1 - lvl) = some i64) :
    listGet? (t :: GLocal) ((t :: GLocal).length - 1 - lvl) = some i64 := by
  have hSub : (t :: GLocal).length - 1 - lvl = (GLocal.length - 1 - lvl) + 1 := by simp; omega
  rw [hSub, listGet?_cons_succ_eq]; exact hTy

public theorem wfCheck_mkPtrOff {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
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
      have h0 := hCont [] (.var (GLocal.length - 1 - ptrLvl)) (checkArg_i64_lvl hPtrLt hPtrTy)
      simpa using h0
    | some p =>
      rcases p with ⟨bl, off0⟩
      obtain ⟨hBlLt, hBlTy⟩ := hNorm bl off0 hN
      rw [wfCheck_let_eq]; dsimp only [op2]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨checkArg_i64_lvl hBlLt hBlTy, rfl⟩, ?_⟩
      have h1 := hCont [i64] (.var 0) (by dsimp only [checkArg, listGet?]; rfl)
      simpa [pushTypes_cons_eq, pushTypes_nil_eq] using h1
  · rw [ite_eq_right hb0]
    rw [wfCheck_let_eq]; dsimp only [op2]
    rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨checkArg_i64_lvl hPtrLt hPtrTy, rfl⟩, ?_⟩
    have h1 := hCont [i64] (.var 0) (by dsimp only [checkArg, listGet?]; rfl)
    simpa [pushTypes_cons_eq, pushTypes_nil_eq] using h1

private theorem listGet?_append_lvl {GExtra GLocal : List Ty} {lvl : Nat}
    (hLt : lvl < GLocal.length) (hTy : listGet? GLocal (GLocal.length - 1 - lvl) = some i64) :
    listGet? (GExtra ++ GLocal) ((GExtra ++ GLocal).length - 1 - lvl) = some i64 := by
  induction GExtra with
  | nil => simpa using hTy
  | cons t rest ih =>
    simpa [List.cons_append] using listGet?_cons_lvl (t := t) (by simp; omega) ih

public theorem wfCheck_emitCopyChunk4 {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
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
  have hUp : ∀ (GEx : List Ty) (lvl : Nat), lvl < GLocal.length →
      listGet? GLocal (GLocal.length - 1 - lvl) = some i64 →
      lvl < (GEx ++ GLocal).length ∧
      listGet? (GEx ++ GLocal) ((GEx ++ GLocal).length - 1 - lvl) = some i64 :=
    fun GEx lvl hL hT => ⟨by simp; omega, listGet?_append_lvl hL hT⟩
  have hLenEq : ∀ (GEx : List Ty), GLocal.length + GEx.length = (GEx ++ GLocal).length := by
    intro GEx; simp; omega
  refine wfCheck_mkPtrOff hSrcLt hSrcTy hSN fun GE1 a0 ha0 => ?_
  rw [wfCheck_load_eq, Bool.and_eq_true]; refine ⟨ha0, ?_⟩
  let GL1 := i64 :: (GE1 ++ GLocal)
  have hV0Lvl : GLocal.length + GE1.length < GL1.length := by simp [GL1]; omega
  have hV0Ty : listGet? GL1 (GL1.length - 1 - (GLocal.length + GE1.length)) = some i64 := by
    have h0 : GL1.length - 1 - (GLocal.length + GE1.length) = 0 := by simp [GL1]; omega
    rw [h0]; rfl
  have hL1 : GLocal.length + GE1.length + 1 = GL1.length := by simp [GL1]; omega
  rw [← List.cons_append, hL1]
  refine wfCheck_mkPtrOff (GLocal := GL1) (by simp [GL1]; omega)
    (hUp (i64 :: GE1) srcLvl hSrcLt hSrcTy).2 (fun _ _ h => by cases h) fun GE2 a1 ha1 => ?_
  rw [wfCheck_load_eq, Bool.and_eq_true]; refine ⟨ha1, ?_⟩
  let GL2 := i64 :: (GE2 ++ GL1)
  have hV1Lvl : GL1.length + GE2.length < GL2.length := by simp [GL2]; omega
  have hV1Ty : listGet? GL2 (GL2.length - 1 - (GL1.length + GE2.length)) = some i64 := by
    have h0 : GL2.length - 1 - (GL1.length + GE2.length) = 0 := by simp [GL2]; omega
    rw [h0]; rfl
  have hL2 : GL1.length + GE2.length + 1 = GL2.length := by simp [GL2]; omega
  rw [← List.cons_append, hL2]
  refine wfCheck_mkPtrOff (GLocal := GL2) (by simp [GL2, GL1]; omega)
    (by simpa [GL2, GL1,
      List.append_assoc] using (hUp (i64 :: GE2 ++ i64 :: GE1) srcLvl hSrcLt hSrcTy).2)
    (fun _ _ h => by cases h) fun GE3 a2 ha2 => ?_
  rw [wfCheck_load_eq, Bool.and_eq_true]; refine ⟨ha2, ?_⟩
  let GL3 := i64 :: (GE3 ++ GL2)
  have hV2Lvl : GL2.length + GE3.length < GL3.length := by simp [GL3]; omega
  have hV2Ty : listGet? GL3 (GL3.length - 1 - (GL2.length + GE3.length)) = some i64 := by
    have h0 : GL3.length - 1 - (GL2.length + GE3.length) = 0 := by simp [GL3]; omega
    rw [h0]; rfl
  have hL3 : GL2.length + GE3.length + 1 = GL3.length := by simp [GL3]; omega
  rw [← List.cons_append, hL3]
  refine wfCheck_mkPtrOff (GLocal := GL3) (by simp [GL3, GL2, GL1]; omega)
    (by simpa [GL3, GL2, GL1, List.append_assoc] using
      (hUp (i64 :: GE3 ++ i64 :: GE2 ++ i64 :: GE1) srcLvl hSrcLt hSrcTy).2)
    (fun _ _ h => by cases h) fun GE4 a3 ha3 => ?_
  rw [wfCheck_load_eq, Bool.and_eq_true]; refine ⟨ha3, ?_⟩
  let GL4 := i64 :: (GE4 ++ GL3)
  have hV3Lvl : GL3.length + GE4.length < GL4.length := by simp [GL4]; omega
  have hV3Ty : listGet? GL4 (GL4.length - 1 - (GL3.length + GE4.length)) = some i64 := by
    have h0 : GL4.length - 1 - (GL3.length + GE4.length) = 0 := by simp [GL4]; omega
    rw [h0]; rfl
  have hL4 : GL3.length + GE4.length + 1 = GL4.length := by simp [GL4]; omega
  rw [← List.cons_append, hL4]
  let GPre4 := i64 :: GE4 ++ i64 :: GE3 ++ i64 :: GE2 ++ i64 :: GE1
  have hGL4Eq : GL4 = GPre4 ++ GLocal := by simp [GL4, GL3, GL2, GL1, GPre4, List.append_assoc]
  refine wfCheck_mkPtrOff (GLocal := GL4) (by rw [hGL4Eq]; simp; omega)
    (by rw [hGL4Eq]; exact (hUp GPre4 dstLvl hDstLt hDstTy).2)
    (fun bl off0 hN => by rw [hGL4Eq]; exact hUp GPre4 bl (hDN bl off0 hN).1 (hDN bl off0 hN).2)
    fun GE5 b0 hb0 => ?_
  let GL5 := GE5 ++ GL4
  have hL5 : GL4.length + GE5.length = GL5.length := by simp [GL5]; omega
  rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hV0_5 : checkArg (GL5 ++ GOuter) i64 (.var (GL4.length + GE5.length - 1 - (GLocal.length +
    GE1.length))) = true := by
    rw [hL5]
    have hEq5 : GL5 = (GE5 ++ i64 :: GE4 ++ i64 :: GE3 ++ i64 :: GE2) ++ GL1 := by
      simp [GL5, GL4, GL3, GL2, List.append_assoc]
    rw [hEq5]
    exact checkArg_i64_lvl (by simp; omega) (listGet?_append_lvl hV0Lvl hV0Ty)
  refine ⟨⟨hV0_5, hb0⟩, ?_⟩
  rw [hL5]
  have hGL5Eq : GL5 = (GE5 ++ GPre4) ++ GLocal := by simp [GL5, hGL4Eq, List.append_assoc]
  refine wfCheck_mkPtrOff (GLocal := GL5) (by rw [hGL5Eq]; simp; omega)
    (by rw [hGL5Eq]; exact (hUp (GE5 ++ GPre4) dstLvl hDstLt hDstTy).2)
    (fun _ _ h => by cases h) fun GE6 b1 hb1 => ?_
  let GL6 := GE6 ++ GL5
  have hL6 : GL5.length + GE6.length = GL6.length := by simp [GL6]; omega
  rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hV1_6 : checkArg (GL6 ++ GOuter) i64 (.var (GL5.length + GE6.length - 1 - (GL1.length +
    GE2.length))) = true := by
    rw [hL6]
    have hEq6 : GL6 = (GE6 ++ GE5 ++ i64 :: GE4 ++ i64 :: GE3) ++ GL2 := by
      simp [GL6, GL5, GL4, GL3, List.append_assoc]
    rw [hEq6]
    exact checkArg_i64_lvl (by simp; omega) (listGet?_append_lvl hV1Lvl hV1Ty)
  refine ⟨⟨hV1_6, hb1⟩, ?_⟩
  rw [hL6]
  have hGL6Eq : GL6 = (GE6 ++ GE5 ++ GPre4) ++ GLocal := by
    simp [GL6, GL5, hGL4Eq, List.append_assoc]
  refine wfCheck_mkPtrOff (GLocal := GL6) (by rw [hGL6Eq]; simp; omega)
    (by rw [hGL6Eq]; exact (hUp (GE6 ++ GE5 ++ GPre4) dstLvl hDstLt hDstTy).2)
    (fun _ _ h => by cases h) fun GE7 b2 hb2 => ?_
  let GL7 := GE7 ++ GL6
  have hL7 : GL6.length + GE7.length = GL7.length := by simp [GL7]; omega
  rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hV2_7 : checkArg (GL7 ++ GOuter) i64 (.var (GL6.length + GE7.length - 1 - (GL2.length +
    GE3.length))) = true := by
    rw [hL7]
    have hEq7 : GL7 = (GE7 ++ GE6 ++ GE5 ++ i64 :: GE4) ++ GL3 := by
      simp [GL7, GL6, GL5, GL4, List.append_assoc]
    rw [hEq7]
    exact checkArg_i64_lvl (by simp; omega) (listGet?_append_lvl hV2Lvl hV2Ty)
  refine ⟨⟨hV2_7, hb2⟩, ?_⟩
  rw [hL7]
  have hGL7Eq : GL7 = (GE7 ++ GE6 ++ GE5 ++ GPre4) ++ GLocal := by
    simp [GL7, GL6, GL5, hGL4Eq, List.append_assoc]
  refine wfCheck_mkPtrOff (GLocal := GL7) (by rw [hGL7Eq]; simp; omega)
    (by rw [hGL7Eq]; exact (hUp (GE7 ++ GE6 ++ GE5 ++ GPre4) dstLvl hDstLt hDstTy).2)
    (fun _ _ h => by cases h) fun GE8 b3 hb3 => ?_
  let GL8 := GE8 ++ GL7
  have hL8 : GL7.length + GE8.length = GL8.length := by simp [GL8]; omega
  rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hV3_8 : checkArg (GL8 ++ GOuter) i64 (.var (GL7.length + GE8.length - 1 - (GL3.length +
    GE4.length))) = true := by
    rw [hL8]
    have hEq8 : GL8 = (GE8 ++ GE7 ++ GE6 ++ GE5) ++ GL4 := by
      simp [GL8, GL7, GL6, GL5, List.append_assoc]
    rw [hEq8]
    exact checkArg_i64_lvl (by simp; omega) (listGet?_append_lvl hV3Lvl hV3Ty)
  refine ⟨⟨hV3_8, hb3⟩, ?_⟩
  let GAll := GE8 ++ GE7 ++ GE6 ++ GE5 ++ GPre4
  have hEqAll : GL8 = GAll ++ GLocal := by simp [GL8, GL7, GL6, GL5, hGL4Eq, GAll,
    List.append_assoc]
  have hLenAll : GL7.length + GE8.length = GLocal.length + GAll.length := by
    rw [hL8, hEqAll, List.length_append]; omega
  rw [hLenAll, show GE8 ++ GL7 ++ GOuter = GAll ++ GLocal ++ GOuter by rw [← hEqAll]]
  exact hCont GAll

public theorem wfCheck_emitCopyChunks4 {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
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
  | 0, byteOff, cont, GLocal, _, _, _, _, _, _, hCont => by
    dsimp only [emitCopyChunks4]
    simpa using hCont [] byteOff
  | n + 1, byteOff, cont, GLocal, hSL, hST, hDL, hDT, hSN, hDN, hCont => by
    dsimp only [emitCopyChunks4]
    refine wfCheck_emitCopyChunk4 hSL hST hDL hDT hSN hDN fun GEx1 => ?_
    have hLen1 : GLocal.length + GEx1.length = (GEx1 ++ GLocal).length := by simp; omega
    rw [hLen1]
    refine wfCheck_emitCopyChunks4 srcLvl dstLvl srcNorm0? dstNorm0? n (byteOff + 32) cont
      (GEx1 ++ GLocal) (by simp; omega) (listGet?_append_lvl hSL hST)
      (by simp; omega) (listGet?_append_lvl hDL hDT)
      (fun bl off0 h => ⟨by have := (hSN bl off0 h).1; simp; omega,
        listGet?_append_lvl (hSN bl off0 h).1 (hSN bl off0 h).2⟩)
      (fun bl off0 h => ⟨by have := (hDN bl off0 h).1; simp; omega,
        listGet?_append_lvl (hDN bl off0 h).1 (hDN bl off0 h).2⟩)
      fun GEx2 off' => ?_
    have h0 := hCont (GEx2 ++ GEx1) off'
    simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      List.append_assoc] using h0

public theorem wfCheck_emitCopyRem64 {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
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
  | 0, byteOff, cont, GLocal, _, _, _, _, _, _, hCont => by
    dsimp only [emitCopyRem64]
    simpa using hCont [] byteOff
  | n + 1, byteOff, cont, GLocal, hSL, hST, hDL, hDT, hSN, hDN, hCont => by
    dsimp only [emitCopyRem64]
    refine wfCheck_mkPtrOff hSL hST hSN fun GE1 a ha => ?_
    rw [wfCheck_load_eq, Bool.and_eq_true]; refine ⟨ha, ?_⟩
    let GL1 := i64 :: (GE1 ++ GLocal)
    have hV0Lvl : GLocal.length + GE1.length < GL1.length := by simp [GL1]; omega
    have hV0Ty : listGet? GL1 (GL1.length - 1 - (GLocal.length + GE1.length)) = some i64 := by
      have h0 : GL1.length - 1 - (GLocal.length + GE1.length) = 0 := by simp [GL1]; omega
      rw [h0]; rfl
    have hL1 : GLocal.length + GE1.length + 1 = GL1.length := by simp [GL1]; omega
    rw [← List.cons_append, hL1]
    refine wfCheck_mkPtrOff (GLocal := GL1) (by simp [GL1]; omega)
      (by simpa [GL1] using listGet?_append_lvl (GExtra := i64 :: GE1) hDL hDT)
      (fun bl off0 h => ⟨by have := (hDN bl off0 h).1; simp [GL1]; omega,
        by simpa [GL1] using listGet?_append_lvl (GExtra :=
          i64 :: GE1) (hDN bl off0 h).1 (hDN bl off0 h).2⟩)
      fun GE2 b hb => ?_
    let GL2 := GE2 ++ GL1
    have hL2 : GL1.length + GE2.length = GL2.length := by simp [GL2]; omega
    rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hV0_2 : checkArg (GL2 ++ GOuter) i64 (.var (GL1.length + GE2.length - 1 - (GLocal.length +
      GE1.length))) = true := by
      rw [hL2]
      exact checkArg_i64_lvl (by simp [GL2]; omega) (listGet?_append_lvl hV0Lvl hV0Ty)
    refine ⟨⟨hV0_2, hb⟩, ?_⟩
    rw [hL2]
    have hEq2 : GL2 = (GE2 ++ i64 :: GE1) ++ GLocal := by simp [GL2, GL1, List.append_assoc]
    refine wfCheck_emitCopyRem64 srcLvl dstLvl srcNorm0? dstNorm0? n (byteOff + 8) cont GL2
      (by rw [hEq2]; simp; omega) (by rw [hEq2]; exact listGet?_append_lvl hSL hST)
      (by rw [hEq2]; simp; omega) (by rw [hEq2]; exact listGet?_append_lvl hDL hDT)
      (fun bl off0 h => ⟨by rw [hEq2]; have := (hSN bl off0 h).1; simp; omega,
        by rw [hEq2]; exact listGet?_append_lvl (hSN bl off0 h).1 (hSN bl off0 h).2⟩)
      (fun bl off0 h => ⟨by rw [hEq2]; have := (hDN bl off0 h).1; simp; omega,
        by rw [hEq2]; exact listGet?_append_lvl (hDN bl off0 h).1 (hDN bl off0 h).2⟩)
      fun GE3 off' => ?_
    have h0 := hCont (GE3 ++ GE2 ++ i64 :: GE1) off'
    simpa [hEq2, List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      List.append_assoc] using h0

public theorem wfCheck_mkSmallDisjointCopy {rs : List Ty} {GOuter : List Ty} {DOuter : List (List
  Ty)}
    {w : Nat} (initVal : BitVec w) (trip : Nat) {st : CopyStream} (o1 o2 : BitVec 64)
    {baseArg : Arg K i64} (srcOff dstOff : BitVec 64) {fls : TFlat rs}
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
          true := by
    intro GPre
    rw [wfCheck_let_eq]; dsimp only [op1, checkArgs]; rw [Bool.and_true, Bool.and_eq_true]
    refine ⟨rfl, ?_⟩
    rw [pushTypes_cons_eq, pushTypes_nil_eq]
    have hSh := wfCheck_shiftTFlat [.bits w] GPre GOuter DOuter (unshiftLabelsTFlat 0 fls)
    simpa using hSh.trans hUn
  rw [wfCheck_let_eq]; dsimp only [op1, checkArgs]; rw [Bool.and_true, Bool.and_eq_true]
  refine ⟨hBase, ?_⟩
  rw [pushTypes_cons_eq, pushTypes_nil_eq]
  have hSrc1 : checkArg ([i64] ++ GOuter) i64 (tArgShift 1 st.src.base) = true :=
    (wfCheck_tArgShift [i64] GOuter st.src.base).trans hSrc
  have hDst2 : checkArg ([i64, i64] ++ GOuter) i64 (tArgShift 2 st.dst.base) = true :=
    (wfCheck_tArgShift [i64, i64] GOuter st.dst.base).trans hDst
  have hBody : ∀ (G3 : List Ty), G3 = [i64, i64, i64] →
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
        (G3 ++ GOuter) DOuter = true := by
    intro G3 hG3; subst hG3
    have hN : ∀ (o : BitVec 64) bl off0,
        (if o == 0#64 then none else some (0, o)) = some (bl, off0) →
        bl < ([i64, i64, i64] : List Ty).length ∧
        listGet? ([i64, i64, i64] : List Ty) (([i64, i64,
          i64] : List Ty).length - 1 - bl) = some i64 := by
      intro o bl off0 h; split at h <;> cases h; exact ⟨by decide, rfl⟩
    refine wfCheck_emitCopyChunks4 1 2 _ _ _ 0 _ [i64, i64, i64]
      (by decide) rfl (by decide) rfl (hN srcOff) (hN dstOff) fun GE1 off1 => ?_
    have hL1 : ([i64, i64, i64] : List Ty).length + GE1.length = (GE1 ++ [i64, i64,
      i64]).length := by
      simp; omega
    rw [hL1]
    refine wfCheck_emitCopyRem64 1 2 _ _ _ off1 _ (GE1 ++ [i64, i64, i64])
      (by simp) (listGet?_append_lvl (by decide) rfl)
      (by simp) (listGet?_append_lvl (by decide) rfl)
      (fun bl off0 h => ⟨by have := (hN srcOff bl off0 h).1; simp only [List.length_append,
        List.length_cons, List.length_nil] at *; omega,
        listGet?_append_lvl (hN srcOff bl off0 h).1 (hN srcOff bl off0 h).2⟩)
      (fun bl off0 h => ⟨by have := (hN dstOff bl off0 h).1; simp only [List.length_append,
        List.length_cons, List.length_nil] at *; omega,
        listGet?_append_lvl (hN dstOff bl off0 h).1 (hN dstOff bl off0 h).2⟩)
      fun GE2 byteOff => ?_
    let G2 := GE2 ++ (GE1 ++ [i64, i64, i64])
    have hL2 : (GE1 ++ [i64, i64, i64]).length + GE2.length = G2.length := by simp [G2]; omega
    rw [hL2]
    split
    · have hG2Eq : G2 = (GE2 ++ GE1) ++ [i64, i64, i64] := by simp [G2, List.append_assoc]
      refine wfCheck_mkPtrOff (GLocal := G2)
        (by rw [hG2Eq]; simp; omega) (by rw [hG2Eq]; exact listGet?_append_lvl (by decide) rfl)
        (fun bl off0 h =>
          ⟨(by rw [hG2Eq]; have := (hN srcOff bl off0 h).1
               simp only [List.length_append, List.length_cons, List.length_nil] at *; omega),
           (by rw [hG2Eq]; exact listGet?_append_lvl (hN srcOff bl off0 h).1
                 (hN srcOff bl off0 h).2)⟩)
        fun GE3 a ha => ?_
      rw [wfCheck_load_eq, Bool.and_eq_true]; refine ⟨ha, ?_⟩
      let G3' := i32 :: (GE3 ++ G2)
      have hL3 : G2.length + GE3.length + 1 = G3'.length := by simp [G3']; omega
      rw [← List.cons_append, hL3]
      have hG3Eq : G3' = (i32 :: GE3 ++ GE2 ++ GE1) ++ [i64, i64, i64] := by
        simp [G3', hG2Eq, List.append_assoc]
      refine wfCheck_mkPtrOff (GLocal := G3')
        (by rw [hG3Eq]; simp; omega) (by rw [hG3Eq]; exact listGet?_append_lvl (by decide) rfl)
        (fun bl off0 h =>
          ⟨(by rw [hG3Eq]; have := (hN dstOff bl off0 h).1
               simp only [List.length_append, List.length_cons, List.length_nil] at *; omega),
           (by rw [hG3Eq]; exact listGet?_append_lvl (hN dstOff bl off0 h).1
                 (hN dstOff bl off0 h).2)⟩)
        fun GE4 b hb => ?_
      rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true]
      have hV3 : checkArg (GE4 ++ G3' ++ GOuter) i32 (.var (G3'.length +
        GE4.length - 1 - (G2.length + GE3.length))) = true := by
        have hIdx : G3'.length + GE4.length - 1 - (G2.length + GE3.length) = GE4.length := by
          simp [G3']; omega
        rw [hIdx]; dsimp only [checkArg]
        rw [List.append_assoc, listGet?_eq_getElem?, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self]; rfl
      refine ⟨⟨hV3, hb⟩, ?_⟩
      have hL4 : G3'.length + GE4.length = (GE4 ++ G3').length := by simp; omega
      rw [hL4]; exact hEnd (GE4 ++ G3')
    · exact hEnd G2
  have hBindDst : ∀ (bodyT : TFlat rs), bodyT.wfCheck ([i64, i64, i64] ++ GOuter) DOuter = true →
      (if ((initVal.setWidth 64 + o2) <<< st.shift == 0#64) = true then
        TFlat.let_ (op1 (.copy i64) (tArgShift 2 st.dst.base)) bodyT
      else TFlat.let_ (op2 (.add i64) (tArgShift 2 st.dst.base) (.imm ((initVal.setWidth 64 +
        o2) <<< st.shift))) bodyT).wfCheck
      ([i64, i64] ++ GOuter) DOuter = true := by
    intro bodyT hBT
    split
    · rw [wfCheck_let_eq]; dsimp only [op1, checkArgs]; rw [Bool.and_true, Bool.and_eq_true]
      exact ⟨hDst2, hBT⟩
    · rw [wfCheck_let_eq]; dsimp only [op2]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨hDst2, rfl⟩, hBT⟩
  split
  · rw [wfCheck_let_eq]; dsimp only [op1, checkArgs]; rw [Bool.and_true, Bool.and_eq_true]
    exact ⟨hSrc1, hBindDst _ (hBody [i64, i64, i64] rfl)⟩
  · rw [wfCheck_let_eq]; dsimp only [op2]
    rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hSrc1, rfl⟩, hBindDst _ (hBody [i64, i64, i64] rfl)⟩

public theorem wfCheck_trySmallDisjointCopy {rs : List Ty} {GOuter : List Ty} {DOuter : List (List
  Ty)}
    {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv} {w : Nat} {isLt : Bool}
    {initArg bnd : Arg K (.bits w)} {st : CopyStream} {body res : TFlat rs}
    (hBenv : BaseOffEnvWf GOuter benv)
    (hBody : body.wfCheck ([.bits w] ++ GOuter) ([.bits w] :: DOuter) = true)
    (hSrc : checkArg GOuter i64 st.src.base = true)
    (hDst : checkArg GOuter i64 st.dst.base = true)
    (ht : trySmallDisjointCopy cenv benv w isLt initArg bnd st body = some res) :
    res.wfCheck GOuter DOuter = true := by
  dsimp only [trySmallDisjointCopy] at ht
  split at ht
  · cases ht
  · next hnz =>
    have hJmp0 : zpJumps 0 (stripJnzFalse body) = 0 := by simp at hnz; omega
    split at ht
    · next iv bv k1 c1 k2 c2 o1 o2 _ _ hr1 _ _ _ =>
      split at ht
      · split at ht
        · next trip _ =>
          split at ht
          · cases ht
            have hKey := baseKeyOk_checkArg (resolveBaseOff_wf hBenv hSrc hr1)
            exact wfCheck_mkSmallDisjointCopy iv trip o1 o2 _ _ hKey hSrc hDst
              (wfCheck_stripJnzFalse body _ _ hBody) hJmp0
          · cases ht
        · cases ht
      · cases ht
    · cases ht

section CallsOkSmallCopy
open PassFlatKit (callsOkTF)

public theorem callsOk_mkPtrOff {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {ptrLvl d byteOff : Nat} {norm0? : Option (Nat × BitVec 64)}
    {cont : Arg K i64 → Nat → TFlat rs}
    (hCont : ∀ a d', callsOkTF allowed exits (cont a d')) :
    callsOkTF allowed exits (mkPtrOff ptrLvl d byteOff cont norm0?) := by
  dsimp only [mkPtrOff]
  split
  · cases norm0? with
    | none => exact hCont _ _
    | some _ => simp only [PassFlatKit.callsOkTF_let]; exact hCont _ _
  · simp only [PassFlatKit.callsOkTF_let]; exact hCont _ _

public theorem callsOk_emitCopyChunk4 {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {srcLvl dstLvl byteOff d : Nat} {srcNorm0? dstNorm0? : Option (Nat × BitVec 64)}
    {cont : Nat → TFlat rs}
    (hCont : ∀ d', callsOkTF allowed exits (cont d')) :
    callsOkTF allowed exits (emitCopyChunk4 srcLvl dstLvl byteOff d cont srcNorm0? dstNorm0?) := by
  dsimp only [emitCopyChunk4]
  refine callsOk_mkPtrOff fun _ _ => ?_; simp only [PassFlatKit.callsOkTF_load]
  refine callsOk_mkPtrOff fun _ _ => ?_; simp only [PassFlatKit.callsOkTF_load]
  refine callsOk_mkPtrOff fun _ _ => ?_; simp only [PassFlatKit.callsOkTF_load]
  refine callsOk_mkPtrOff fun _ _ => ?_; simp only [PassFlatKit.callsOkTF_load]
  refine callsOk_mkPtrOff fun _ _ => ?_; simp only [PassFlatKit.callsOkTF_store]
  refine callsOk_mkPtrOff fun _ _ => ?_; simp only [PassFlatKit.callsOkTF_store]
  refine callsOk_mkPtrOff fun _ _ => ?_; simp only [PassFlatKit.callsOkTF_store]
  refine callsOk_mkPtrOff fun _ _ => ?_; simp only [PassFlatKit.callsOkTF_store]
  exact hCont _

public theorem callsOk_emitCopyChunks4 {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (srcLvl dstLvl : Nat) (srcNorm0? dstNorm0? : Option (Nat × BitVec 64)) :
    ∀ (n byteOff d : Nat) (cont : Nat → Nat → TFlat rs),
      (∀ off' d', callsOkTF allowed exits (cont off' d')) →
      callsOkTF allowed exits (emitCopyChunks4 srcLvl dstLvl srcNorm0? dstNorm0? n byteOff d cont)
  | 0, _, _, _, hCont => hCont _ _
  | n + 1, _, _, _, hCont =>
    callsOk_emitCopyChunk4 fun _ =>
      callsOk_emitCopyChunks4 srcLvl dstLvl srcNorm0? dstNorm0? n _ _ _ hCont

public theorem callsOk_emitCopyRem64 {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (srcLvl dstLvl : Nat) (srcNorm0? dstNorm0? : Option (Nat × BitVec 64)) :
    ∀ (n byteOff d : Nat) (cont : Nat → Nat → TFlat rs),
      (∀ off' d', callsOkTF allowed exits (cont off' d')) →
      callsOkTF allowed exits (emitCopyRem64 srcLvl dstLvl srcNorm0? dstNorm0? n byteOff d cont)
  | 0, _, _, _, hCont => hCont _ _
  | n + 1, _, _, _, hCont =>
    callsOk_mkPtrOff fun _ _ => by
      simp only [PassFlatKit.callsOkTF_load]
      refine callsOk_mkPtrOff fun _ _ => by
        simp only [PassFlatKit.callsOkTF_store]
        exact callsOk_emitCopyRem64 srcLvl dstLvl srcNorm0? dstNorm0? n _ _ _ hCont

public theorem callsOk_mkSmallDisjointCopy {allowed : List SigEntry} {exits : List Sym} {rs : List
  Ty}
    {w : Nat} (initVal : BitVec w) (trip : Nat) (st : CopyStream) (o1 o2 : BitVec 64)
    (baseArg : Arg K i64) (srcOff dstOff : BitVec 64) {fls : TFlat rs}
    (hFls : callsOkTF allowed exits fls) :
    callsOkTF allowed exits (mkSmallDisjointCopy w initVal trip st o1 o2 baseArg srcOff dstOff
      fls) := by
  dsimp only [mkSmallDisjointCopy]
  have hEnd : ∀ dEnd, callsOkTF allowed exits
      (TFlat.let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
        (shiftTFlat 1 dEnd (unshiftLabelsTFlat 0 fls))) := fun dEnd => by
    simp only [PassFlatKit.callsOkTF_let]
    exact callsOk_shiftTFlat 1 dEnd _ (callsOk_unshiftLabelsTFlat 0 fls hFls)
  simp only [PassFlatKit.callsOkTF_let]
  split <;> simp only [PassFlatKit.callsOkTF_let] <;>
    (split <;> simp only [PassFlatKit.callsOkTF_let] <;>
      refine callsOk_emitCopyChunks4 _ _ _ _ _ _ _ _ fun _ _ =>
        callsOk_emitCopyRem64 _ _ _ _ _ _ _ _ fun _ _ => by
          split
          · refine callsOk_mkPtrOff fun _ _ => by
              simp only [PassFlatKit.callsOkTF_load]
              refine callsOk_mkPtrOff fun _ _ => by
                simp only [PassFlatKit.callsOkTF_store]; exact hEnd _
          · exact hEnd _)

public theorem callsOk_trySmallDisjointCopy {allowed : List SigEntry} {exits : List Sym} {rs : List
  Ty}
    {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv} {w : Nat} {isLt : Bool}
    {initArg bnd : Arg K (.bits w)} {st : CopyStream} {body res : TFlat rs}
    (hBody : callsOkTF allowed exits body)
    (ht : trySmallDisjointCopy cenv benv w isLt initArg bnd st body = some res) :
    callsOkTF allowed exits res := by
  dsimp only [trySmallDisjointCopy] at ht
  split at ht
  · cases ht
  · split at ht
    · split at ht
      · split at ht
        · split at ht
          · cases ht
            exact callsOk_mkSmallDisjointCopy _ _ _ _ _ _ _ _ (callsOk_stripJnzFalse body hBody)
          · cases ht
        · cases ht
      · cases ht
    · cases ht

end CallsOkSmallCopy

/-! ## Section 3: `mkNormSmallFill`, `tryNormSmallFillSingle`, & `trySmallConstFillSingle` WF &
`CallsOk` -/

public theorem wfCheck_mkNormSmallFill {rs : List Ty} {GOuter : List Ty} {DOuter : List (List Ty)}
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
          true := by
    intro GPre
    rw [wfCheck_let_eq]; dsimp only [op1, checkArgs]; rw [Bool.and_true, Bool.and_eq_true]
    refine ⟨rfl, ?_⟩
    rw [pushTypes_cons_eq, pushTypes_nil_eq]
    exact (wfCheck_shiftTFlat [.bits w] GPre GOuter DOuter (unshiftLabelsTFlat 0 fls)).trans hUn
  rw [wfCheck_let_eq]; dsimp only [op1, checkArgs]; rw [Bool.and_true, Bool.and_eq_true]
  refine ⟨hBase, ?_⟩
  rw [pushTypes_cons_eq, pushTypes_nil_eq, wfCheck_let_eq]; dsimp only [op1, checkArgs]
  rw [Bool.and_true, Bool.and_eq_true]
  refine ⟨(wfCheck_tArgShift [i64] GOuter st.base).trans hStBase, ?_⟩
  rw [pushTypes_cons_eq, pushTypes_nil_eq]
  have hOne : ∀ (GEx : List Ty) (off1 : Nat) (t : Ty) (v : Val t) (stride : Nat),
      listGet? (GEx ++ [i64, i64] ++ GOuter) GEx.length = some i64 →
      (ZeroPeel.mkConstStoreRun t v stride (trip % (8 >>> st.shift)) GEx.length off1 fun p2 _ =>
        .let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
          (shiftTFlat 1 (2 + p2) (unshiftLabelsTFlat 0 fls))).wfCheck
        (GEx ++ [i64, i64] ++ GOuter) DOuter = true := fun GEx off1 t v stride hPtr => by
    refine ZeroPeel.wfCheck_mkConstStoreRun t v stride DOuter _ _ GEx.length off1
      (GEx ++ [i64, i64] ++ GOuter) hPtr fun GEx2 _ => ?_
    have h0 := hEnd (GEx2 ++ GEx ++ [i64, i64])
    simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      List.append_assoc] using h0
  cases trip / (8 >>> st.shift) with
  | zero =>
    dsimp only
    split <;> exact hOne [] 0 _ _ _ rfl
  | succ r =>
    rw [wfCheck_let_eq]; dsimp only [op2]
    rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨by dsimp only [checkArg, listGet?]; rfl, rfl⟩, ?_⟩
    rw [pushTypes_cons_eq, pushTypes_nil_eq, wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨rfl, by dsimp only [checkArg, listGet?]; rfl⟩, ?_⟩
    refine ZeroPeel.wfCheck_mkConstStoreRun i64 st.fill64 8 DOuter _ r 1 8
      (i64 :: i64 :: i64 :: GOuter) rfl fun GEx1 off1 => ?_
    have hPtr1 : listGet? ((GEx1 ++ [i64]) ++ [i64,
      i64] ++ GOuter) (GEx1 ++ [i64]).length = some i64 := by
      rw [List.append_assoc, listGet?_eq_getElem?, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self]; rfl
    have hLen1 : (GEx1 ++ [i64]).length = 1 + GEx1.length := by simp; omega
    split <;> (rw [← hLen1]; simpa [op1,
      List.append_assoc] using hOne (GEx1 ++ [i64]) off1 _ _ _ hPtr1)

public theorem wfCheck_tryNormSmallFillSingle {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv}
    {ts0 : List Ty} {body k res : TFlat rs}
    (hBenv : BaseOffEnvWf GOuter benv)
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (ht : tryNormSmallFillSingle cenv benv ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true] at hwf
  have hTryOne : ∀ {w : Nat} (isLt : Bool) (initArg bnd : Arg K (.bits w)) (st :
    ZeroPeel.StoreSpec),
      body.wfCheck ([.bits w] ++ GOuter) ([.bits w] :: DOuter) = true →
      checkArg GOuter i64 st.base = true →
      (let fls := ZeroPeel.stripJnzFalse body
       if zpJumps 0 fls > 0 || st.off?.isSome then none
       else
         match ZeroPeel.resolveConstVal cenv initArg, ZeroPeel.resolveConstVal cenv bnd,
               resolveBaseOff benv st.base with
         | some iv, some bv, some (key, off) =>
           if iv == 0#w && off != 0#64 then
             match ZeroPeel.constTripCount? w isLt iv bv with
             | some trip =>
               if 1 ≤ trip && trip * (1 <<< st.shift) ≤ 128 then
                 some (mkNormSmallFill w iv trip st (baseKeyToArg benv.size key) off fls)
               else none
             | none => none
           else none
         | _, _, _ => none) = some res →
      res.wfCheck GOuter DOuter = true := by
    intro w isLt initArg bnd st hB hStB h1
    dsimp only at h1
    split at h1
    · cases h1
    · next hnz =>
      have hJmp0 : zpJumps 0 (stripJnzFalse body) = 0 := by simp at hnz; omega
      split at h1
      · next iv bv key off _ _ hr =>
        split at h1
        · split at h1
          · next trip _ =>
            split at h1
            · cases h1
              have hKey := baseKeyOk_checkArg (resolveBaseOff_wf hBenv hStB hr)
              exact wfCheck_mkNormSmallFill iv trip off hKey hStB
                (wfCheck_stripJnzFalse body _ _ hB) hJmp0
            · cases h1
          · cases h1
        · cases h1
      · cases h1
  dsimp only [tryNormSmallFillSingle] at ht
  split at ht
  · next initArg =>
    split at ht
    · next isLt bnd st hm =>
      have hB1 : body.wfCheck ([] ++ i32 :: GOuter) ([i32] :: DOuter) = true := by
        simpa [pushTypes_cons_eq, pushTypes_nil_eq] using hwf.1
      have hStWf := (ZeroPeel.matchMultiFillBody_wf body ⟨rfl, fun _ h => by cases h⟩ hB1 hm).2
        st (List.Mem.head _)
      exact hTryOne (w := 32) isLt initArg bnd st hwf.1 hStWf.1 ht
    · cases ht
  · next initArg =>
    split at ht
    · next spec hm =>
      have hSpecWf := ZeroPeel.matchFillBody_wf_empty body hwf.1 hm
      exact hTryOne (w := 64) spec.isLt initArg spec.bound
        { base := spec.base, off? := spec.off?, shift := spec.shift, fill64 := spec.fill64 }
        hwf.1 hSpecWf.2.1 ht
    · cases ht
  · cases ht

public theorem callsOk_mkNormSmallFill {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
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
  split
  · split <;> exact ZeroPeel.callsOk_mkConstStoreRun _ _ _ _ (fun p2 _ => hEnd (2 + p2)) _ _ _
  · simp only [PassFlatKit.callsOkTF_let, PassFlatKit.callsOkTF_store]
    refine ZeroPeel.callsOk_mkConstStoreRun i64 st.fill64 8 _ (fun p1 off1 => ?_) _ 1 8
    split <;> exact ZeroPeel.callsOk_mkConstStoreRun _ _ _ _ (fun p2 _ => hEnd (2 + p2)) _ _ _

public theorem callsOk_tryNormSmallFillSingle {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv}
    {ts0 : List Ty} {body k res : TFlat rs}
    (hBody : PassFlatKit.callsOkTF allowed exits body)
    (ht : tryNormSmallFillSingle cenv benv ts0 body k = some res) :
    PassFlatKit.callsOkTF allowed exits res := by
  have hTryOne : ∀ {w : Nat} (isLt : Bool) (initArg bnd : Arg K (.bits w)) (st :
    ZeroPeel.StoreSpec),
      (let fls := ZeroPeel.stripJnzFalse body
       if zpJumps 0 fls > 0 || st.off?.isSome then none
       else
         match ZeroPeel.resolveConstVal cenv initArg, ZeroPeel.resolveConstVal cenv bnd,
               resolveBaseOff benv st.base with
         | some iv, some bv, some (key, off) =>
           if iv == 0#w && off != 0#64 then
             match ZeroPeel.constTripCount? w isLt iv bv with
             | some trip =>
               if 1 ≤ trip && trip * (1 <<< st.shift) ≤ 128 then
                 some (mkNormSmallFill w iv trip st (baseKeyToArg benv.size key) off fls)
               else none
             | none => none
           else none
         | _, _, _ => none) = some res →
      PassFlatKit.callsOkTF allowed exits res := by
    intro w isLt initArg bnd st h1
    dsimp only at h1
    split at h1
    · cases h1
    · split at h1
      · split at h1
        · split at h1
          · split at h1
            · cases h1
              exact callsOk_mkNormSmallFill _ _ _ _ _ (callsOk_stripJnzFalse body hBody)
            · cases h1
          · cases h1
        · cases h1
      · cases h1
  dsimp only [tryNormSmallFillSingle] at ht
  split at ht
  · split at ht
    · exact hTryOne (w := 32) _ _ _ _ ht
    · cases ht
  · split at ht
    · next spec _ =>
      exact hTryOne (w := 64) spec.isLt _ spec.bound
        { base := spec.base, off? := spec.off?, shift := spec.shift, fill64 := spec.fill64 } ht
    · cases ht
  · cases ht

public theorem wfCheck_trySmallConstFillSingle {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {unrollN : Nat} {cenv : ZeroPeel.ConstEnv}
    {ts0 : List Ty} {body k res : TFlat rs}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (ht : ZeroPeel.trySmallConstFillSingle unrollN cenv ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true] at hwf
  dsimp only [ZeroPeel.trySmallConstFillSingle] at ht
  split at ht
  · cases ht
  · split at ht
    · next initArg =>
      split at ht
      · next isLt bnd st hm =>
        have hB1 : body.wfCheck ([] ++ i32 :: GOuter) ([i32] :: DOuter) = true := by
          simpa [pushTypes_cons_eq, pushTypes_nil_eq] using hwf.1
        have hStWf := (ZeroPeel.matchMultiFillBody_wf body ⟨rfl, fun _ h => by cases h⟩ hB1 hm).2
          st (List.Mem.head _)
        exact ZeroPeel.wfCheck_trySmallConstFill hwf.1 hStWf.1 hStWf.2.1 ht
      · cases ht
    · next initArg =>
      split at ht
      · next spec hm =>
        have hSpecWf := ZeroPeel.matchFillBody_wf_empty body hwf.1 hm
        exact ZeroPeel.wfCheck_trySmallConstFill hwf.1 hSpecWf.2.1 hSpecWf.2.2.1 ht
      · cases ht
    · cases ht

public theorem callsOk_trySmallConstFillSingle {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {unrollN : Nat} {cenv : ZeroPeel.ConstEnv}
    {ts0 : List Ty} {body k res : TFlat rs}
    (hBody : PassFlatKit.callsOkTF allowed exits body)
    (ht : ZeroPeel.trySmallConstFillSingle unrollN cenv ts0 body k = some res) :
    PassFlatKit.callsOkTF allowed exits res := by
  dsimp only [ZeroPeel.trySmallConstFillSingle] at ht
  split at ht
  · cases ht
  · split at ht
    · split at ht
      · exact ZeroPeel.callsOk_trySmallConstFill hBody ht
      · cases ht
    · split at ht
      · exact ZeroPeel.callsOk_trySmallConstFill hBody ht
      · cases ht
    · cases ht

end CopyWiden
end LeanQbe.T
