module

public import LeanQbe.T.CopyWiden
import LeanQbe.T.ZeroPeelLemmas1
import LeanQbe.T.ZeroPeelLemmas2
import LeanQbe.T.ZeroPeelLemmas4
public import LeanQbe.T.Wf
import LeanQbe.T.TFlatShiftKitLemmas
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
    have hLt : lvl < d := h.1
    refine ⟨by omega, ?_⟩
    have hSub : d + 1 - 1 - lvl = (d - 1 - lvl) + 1 := by omega
    dsimp only [checkArg] at h ⊢
    rw [hSub, listGet?_cons_succ_eq]; exact h.2
  | param idx =>
    dsimp only [BaseKeyOk, checkArg] at h ⊢
    rw [show d + 1 + idx = (d + idx) + 1 by omega, listGet?_cons_succ_eq]; exact h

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
  | imm _ => dsimp only [resolveBaseOff] at hr; cases hr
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
    · subst ht; rcases args with ⟨a, ⟨⟩⟩
      rw [dite_eq_left rfl] at he
      exact hCopy a he
    · rw [dite_eq_right ht] at he; cases he
  | add t =>
    dsimp only [evalBaseOffOp1] at he
    by_cases ht : t = i64
    · subst ht; rcases args with ⟨a, b, ⟨⟩⟩
      rw [dite_eq_left rfl] at he
      cases a with
      | var _ =>
        cases b with
        | var _ => dsimp only at he; cases he
        | imm c =>
          dsimp only at he
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at he
          obtain ⟨⟨k', o'⟩, hr', hK, hO⟩ := he
          subst hK
          exact hAddR _ c o' hr' hO.symm
      | imm c =>
        cases b with
        | var _ =>
          dsimp only at he
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at he
          obtain ⟨⟨k', o'⟩, hr', hK, hO⟩ := he
          subst hK
          exact hAddL c _ o' hr' hO.symm
        | imm _ => dsimp only at he; cases he
    · rw [dite_eq_right ht] at he; cases he
  | sub t =>
    dsimp only [evalBaseOffOp1] at he
    by_cases ht : t = i64
    · subst ht; rcases args with ⟨a, b, ⟨⟩⟩
      rw [dite_eq_left rfl] at he
      cases b with
      | var _ => dsimp only at he; cases he
      | imm c =>
        dsimp only at he
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at he
        obtain ⟨⟨k', o'⟩, hr', hK, hO⟩ := he
        subst hK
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
  · intro a c o' hr _ hA
    rw [checkArgs_pair_eq, Bool.and_eq_true] at hA
    exact resolveBaseOff_wf hWf hA.1 hr
  · intro c b o' hr _ hA
    rw [checkArgs_pair_eq, Bool.and_eq_true] at hA
    exact resolveBaseOff_wf hWf hA.2 hr
  · intro a c o' hr _ hA
    rw [checkArgs_pair_eq, Bool.and_eq_true] at hA
    exact resolveBaseOff_wf hWf hA.1 hr

/-- When `w ≠ 64`, `evalBaseOffOp` produces `[none]`. -/
public theorem evalBaseOffOp_bits_ne64 (benv : BaseOffEnv) {w : Nat} (hw : w ≠ 64)
    (op : Op K [.bits w]) : evalBaseOffOp benv op = [none] := by
  dsimp only [evalBaseOffOp]
  unfold evalBaseOffOp.match_1
  dsimp only [copyStride._sparseCasesOn_1, argToSym._sparseCasesOn_1]
  rw [dite_eq_right hw]; rfl

/-- When `ts` has at least two elements, `evalBaseOffOp` produces all `none`s. -/
public theorem evalBaseOffOp_cons_cons (benv : BaseOffEnv) (t t2 : Ty) (ts'' : List Ty)
    (op : Op K (t :: t2 :: ts'')) :
    evalBaseOffOp benv op = (t :: t2 :: ts'').map fun _ => none := by
  dsimp only [evalBaseOffOp]
  unfold evalBaseOffOp.match_1
  cases t with
  | bits n =>
    by_cases hn : n = 64
    · subst hn
      dsimp only [copyStride._sparseCasesOn_1, argToSym._sparseCasesOn_1,
        copyStride._sparseCasesOn_2]
      rw [dite_eq_left rfl]
    · dsimp only [copyStride._sparseCasesOn_1, argToSym._sparseCasesOn_1]
      rw [dite_eq_right hn]
  | _ => dsimp only [copyStride._sparseCasesOn_1]

public theorem evalBaseOffOp_wf {G : List Ty} {benv : BaseOffEnv}
    (hWf : BaseOffEnvWf G benv) {ts : List Ty} (op : Op K ts)
    (hOp : checkArgs G op.args = true) :
    BaseOffEnvWf (pushTypes ts G) (benv ++ (evalBaseOffOp benv op).toArray) := by
  cases ts with
  | nil => exact baseOffEnvWf_push_nones hWf []
  | cons t ts' =>
    cases ts' with
    | cons t2 ts'' =>
      rw [evalBaseOffOp_cons_cons]
      exact baseOffEnvWf_push_nones hWf (t :: t2 :: ts'')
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
        · rw [evalBaseOffOp_bits_ne64 benv hw op]
          exact baseOffEnvWf_push_nones hWf [.bits w]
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

private theorem wfCheck_mkPtrOff_load_i64 {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {ptrLvl byteOff : Nat} {norm0? : Option (Nat × BitVec 64)}
    {cont : Nat → TFlat rs} {GLocal : List Ty}
    (hPtrLt : ptrLvl < GLocal.length)
    (hPtrTy : listGet? GLocal (GLocal.length - 1 - ptrLvl) = some i64)
    (hNorm : ∀ bl off0, norm0? = some (bl, off0) →
      bl < GLocal.length ∧ listGet? GLocal (GLocal.length - 1 - bl) = some i64)
    (hCont : ∀ (GEx : List Ty),
      let GL1 := (i64 :: GEx) ++ GLocal
      (cont (GLocal.length + GEx.length)).wfCheck (GL1 ++ GOuter) D = true) :
    (mkPtrOff ptrLvl GLocal.length byteOff (fun a d1 => .load i64 a (cont d1)) norm0?).wfCheck
      (GLocal ++ GOuter) D = true := by
  refine wfCheck_mkPtrOff hPtrLt hPtrTy hNorm fun GE a ha => ?_
  rw [wfCheck_load_eq, Bool.and_eq_true]
  refine ⟨ha, ?_⟩
  have h0 := hCont GE
  dsimp only at h0
  rw [List.cons_append] at h0
  exact h0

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
  rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hLen : GLocal.length + GE.length = (GE ++ GLocal).length := by simp; omega
  rw [hLen]
  exact ⟨⟨checkArg_i64_lvl (by simp; omega) (listGet?_append_lvl hVLt hVTy), hb⟩, hCont GE⟩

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
  have hSub : ((i64 :: GPre) ++ GLocal).length - 1 - (GLocal.length + GPre.length) = 0 := by
    rw [hL]; simp
  exact ⟨by rw [hL]; simp, by rw [hSub]; rfl⟩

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
  have hL1 : GLocal.length + GE1.length + 1 = GL1.length := by simp [GL1]; omega
  have hS1 := i64_lvl_up (GEx := i64 :: GE1) hSrcLt hSrcTy
  have hV0_1 := i64_var0_lvl GE1 GLocal
  rw [hL1]
  refine wfCheck_mkPtrOff_load_i64 (GLocal := GL1) (norm0? := none)
    hS1.1 hS1.2 (fun _ _ h => by cases h) fun GE2 => ?_
  let GL2 := (i64 :: GE2) ++ GL1
  have hL2 : GL1.length + GE2.length + 1 = GL2.length := by simp [GL2]; omega
  have hS2 := i64_lvl_up (GEx := i64 :: GE2) hS1.1 hS1.2
  have hV0_2 := i64_lvl_up (GEx := i64 :: GE2) hV0_1.1 hV0_1.2
  have hV1_2 := i64_var0_lvl GE2 GL1
  rw [hL2]
  refine wfCheck_mkPtrOff_load_i64 (GLocal := GL2) (norm0? := none)
    hS2.1 hS2.2 (fun _ _ h => by cases h) fun GE3 => ?_
  let GL3 := (i64 :: GE3) ++ GL2
  have hL3 : GL2.length + GE3.length + 1 = GL3.length := by simp [GL3]; omega
  have hS3 := i64_lvl_up (GEx := i64 :: GE3) hS2.1 hS2.2
  have hV0_3 := i64_lvl_up (GEx := i64 :: GE3) hV0_2.1 hV0_2.2
  have hV1_3 := i64_lvl_up (GEx := i64 :: GE3) hV1_2.1 hV1_2.2
  have hV2_3 := i64_var0_lvl GE3 GL2
  rw [hL3]
  refine wfCheck_mkPtrOff_load_i64 (GLocal := GL3) (norm0? := none)
    hS3.1 hS3.2 (fun _ _ h => by cases h) fun GE4 => ?_
  let GL4 := (i64 :: GE4) ++ GL3
  have hL4 : GL3.length + GE4.length + 1 = GL4.length := by simp [GL4]; omega
  have hV0_4 := i64_lvl_up (GEx := i64 :: GE4) hV0_3.1 hV0_3.2
  have hV1_4 := i64_lvl_up (GEx := i64 :: GE4) hV1_3.1 hV1_3.2
  have hV2_4 := i64_lvl_up (GEx := i64 :: GE4) hV2_3.1 hV2_3.2
  have hV3_4 := i64_var0_lvl GE4 GL3
  have hP4 : ∀ {lvl}, lvl < GLocal.length → listGet? GLocal (GLocal.length - 1 - lvl) = some i64 →
      lvl < GL4.length ∧ listGet? GL4 (GL4.length - 1 - lvl) = some i64 := by
    intro lvl hL hT
    exact i64_lvl_up (i64_lvl_up (i64_lvl_up (i64_lvl_up hL hT).1 (i64_lvl_up hL hT).2).1
      (i64_lvl_up (i64_lvl_up hL hT).1 (i64_lvl_up hL hT).2).2).1
      (i64_lvl_up (i64_lvl_up (i64_lvl_up hL hT).1 (i64_lvl_up hL hT).2).1
      (i64_lvl_up (i64_lvl_up hL hT).1 (i64_lvl_up hL hT).2).2).2
  have hD4 := hP4 hDstLt hDstTy
  rw [hL4]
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
    simp only [GAll, GL7, GL6, GL5, GL4, GL3, GL2, GL1, List.append_assoc]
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
  | 0, byteOff, cont, GLocal, _, _, _, _, _, _, hCont => by
    dsimp only [emitCopyRem64]
    simpa using hCont [] byteOff
  | n + 1, byteOff, cont, GLocal, hSL, hST, hDL, hDT, hSN, hDN, hCont => by
    dsimp only [emitCopyRem64]
    refine wfCheck_mkPtrOff_load_i64 hSL hST hSN fun GE1 => ?_
    let GL1 := (i64 :: GE1) ++ GLocal
    have hL1 : GLocal.length + GE1.length + 1 = GL1.length := by simp [GL1]; omega
    have hV0 := i64_var0_lvl GE1 GLocal
    have hD1 := i64_lvl_up (GEx := i64 :: GE1) hDL hDT
    rw [hL1]
    refine wfCheck_mkPtrOff_store_i64 (GLocal := GL1) hD1.1 hD1.2 hV0.1 hV0.2
      (fun bl off0 h => i64_lvl_up (hDN bl off0 h).1 (hDN bl off0 h).2) fun GE2 => ?_
    let GL2 := GE2 ++ GL1
    have hEq2 : GL2 = (GE2 ++ i64 :: GE1) ++ GLocal := by simp [GL2, GL1, List.append_assoc]
    refine wfCheck_emitCopyRem64 srcLvl dstLvl srcNorm0? dstNorm0? n (byteOff + 8) cont GL2
      (by rw [hEq2]; exact (i64_lvl_up hSL hST).1)
      (by rw [hEq2]; exact (i64_lvl_up hSL hST).2)
      (by rw [hEq2]; exact (i64_lvl_up hDL hDT).1)
      (by rw [hEq2]; exact (i64_lvl_up hDL hDT).2)
      (fun bl off0 h => by rw [hEq2]; exact i64_lvl_up (hSN bl off0 h).1 (hSN bl off0 h).2)
      (fun bl off0 h => by rw [hEq2]; exact i64_lvl_up (hDN bl off0 h).1 (hDN bl off0 h).2)
      fun GE3 off' => ?_
    have h0 := hCont (GE3 ++ GE2 ++ i64 :: GE1) off'
    simpa [hEq2, List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      List.append_assoc] using h0

private theorem normWf_ite_lt (pre : List Ty) {o : BitVec 64} :
    ∀ bl off0, (if o == 0#64 then none else some (0, o)) = some (bl, off0) →
      bl < (pre ++ [i64, i64, i64]).length ∧
      listGet? (pre ++ [i64, i64, i64]) ((pre ++ [i64, i64, i64]).length - 1 - bl) = some i64 := by
  intro bl off0 h
  by_cases hz : (o == 0#64) = true
  · rw [ite_eq_left hz] at h; cases h
  · rw [ite_eq_right hz] at h; cases h
    have h0Lt : (0 : Nat) < ([i64, i64, i64] : List Ty).length := Nat.zero_lt_succ 2
    exact ⟨Nat.lt_of_lt_of_le h0Lt (List.length_append ▸ Nat.le_add_left _ _),
      listGet?_append_lvl h0Lt rfl⟩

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
  have h1Lt3 : (1 : Nat) < ([i64, i64, i64] : List Ty).length :=
    Nat.lt_succ_of_lt (Nat.lt_succ_self 1)
  have h2Lt3 : (2 : Nat) < ([i64, i64, i64] : List Ty).length := Nat.lt_succ_self 2
  have h1LtApp : ∀ pre : List Ty, 1 < (pre ++ [i64, i64, i64]).length := fun pre =>
    Nat.lt_of_lt_of_le h1Lt3 (List.length_append ▸ Nat.le_add_left _ _)
  have h2LtApp : ∀ pre : List Ty, 2 < (pre ++ [i64, i64, i64]).length := fun pre =>
    Nat.lt_of_lt_of_le h2Lt3 (List.length_append ▸ Nat.le_add_left _ _)
  have hLenComm : ∀ (a b : List Ty), b.length + a.length = (a ++ b).length := fun a b =>
    (List.length_append.trans (Nat.add_comm _ _)).symm
  refine wfCheck_emitCopyChunks4 1 2 _ _ _ 0 _ [i64, i64, i64]
    h1Lt3 rfl h2Lt3 rfl (normWf_ite_lt []) (normWf_ite_lt []) fun GE1 off1 => ?_
  rw [hLenComm]
  refine wfCheck_emitCopyRem64 1 2 _ _ _ off1 _ (GE1 ++ [i64, i64, i64])
    (h1LtApp GE1) (listGet?_append_lvl h1Lt3 rfl)
    (h2LtApp GE1) (listGet?_append_lvl h2Lt3 rfl)
    (normWf_ite_lt GE1) (normWf_ite_lt GE1) fun GE2 byteOff => ?_
  let G2 := GE2 ++ (GE1 ++ [i64, i64, i64])
  rw [hLenComm GE2]
  by_cases hRem : (trip * (1 <<< st.shift) % 8 == 4) = true
  · rw [ite_eq_left hRem]
    have hG2Eq : G2 = (GE2 ++ GE1) ++ [i64, i64, i64] := List.append_assoc GE2 GE1 _ |>.symm
    refine wfCheck_mkPtrOff (GLocal := G2)
      (hG2Eq ▸ h1LtApp (GE2 ++ GE1))
      (hG2Eq ▸ listGet?_append_lvl (GExtra := GE2 ++ GE1) h1Lt3 rfl)
      (hG2Eq ▸ normWf_ite_lt (GE2 ++ GE1)) fun GE3 a ha => ?_
    rw [wfCheck_load_eq, Bool.and_eq_true]; refine ⟨ha, ?_⟩
    let G3' := i32 :: (GE3 ++ G2)
    have hL3 : G2.length + GE3.length + 1 = G3'.length := by
      dsimp only [G3']
      rw [List.length_cons, List.length_append (as := GE3) (bs := G2), Nat.add_comm GE3.length]
    rw [← List.cons_append, hL3]
    have hG3Eq : G3' = (i32 :: (GE3 ++ (GE2 ++ GE1))) ++ [i64, i64, i64] := by
      simp only [G3', hG2Eq, List.cons_append, List.append_assoc]
    refine wfCheck_mkPtrOff (GLocal := G3')
      (hG3Eq ▸ h2LtApp (i32 :: (GE3 ++ (GE2 ++ GE1))))
      (hG3Eq ▸ listGet?_append_lvl (GExtra := i32 :: (GE3 ++ (GE2 ++ GE1))) h2Lt3 rfl)
      (hG3Eq ▸ normWf_ite_lt (i32 :: (GE3 ++ (GE2 ++ GE1)))) fun GE4 b hb => ?_
    rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hV3 : checkArg (GE4 ++ G3' ++ GOuter) i32 (.var (G3'.length +
        GE4.length - 1 - (G2.length + GE3.length))) = true := by
      have hIdx : G3'.length + GE4.length - 1 - (G2.length + GE3.length) = GE4.length := by
        dsimp only [G3']; rw [List.length_cons, List.length_append (as := GE3) (bs := G2)]; omega
      rw [hIdx]; dsimp only [checkArg]
      rw [List.append_assoc, listGet?_eq_getElem?, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self]; rfl
    refine ⟨⟨hV3, hb⟩, ?_⟩
    rw [hLenComm GE4 G3']; exact hEnd (GE4 ++ G3')
  · rw [ite_eq_right hRem]; exact hEnd G2

private theorem wfCheck_mkSmallDisjointCopy {rs : List Ty} {GOuter : List Ty} {DOuter : List (List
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
  have hBody := wfCheck_mkSmallDisjointCopy_body initVal trip (st := st) srcOff dstOff hEnd
  have hBindDst : ∀ (bodyT : TFlat rs), bodyT.wfCheck ([i64, i64, i64] ++ GOuter) DOuter = true →
      (if ((initVal.setWidth 64 + o2) <<< st.shift == 0#64) = true then
        TFlat.let_ (op1 (.copy i64) (tArgShift 2 st.dst.base)) bodyT
      else TFlat.let_ (op2 (.add i64) (tArgShift 2 st.dst.base) (.imm ((initVal.setWidth 64 +
        o2) <<< st.shift))) bodyT).wfCheck
      ([i64, i64] ++ GOuter) DOuter = true := by
    intro bodyT hBT
    by_cases hC : ((initVal.setWidth 64 + o2) <<< st.shift == 0#64) = true
    · rw [ite_eq_left hC]
      rw [wfCheck_let_eq]; dsimp only [op1, checkArgs]; rw [Bool.and_true, Bool.and_eq_true]
      exact ⟨hDst2, hBT⟩
    · rw [ite_eq_right hC]
      rw [wfCheck_let_eq]; dsimp only [op2]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨hDst2, rfl⟩, hBT⟩
  by_cases hC : ((initVal.setWidth 64 + o1) <<< st.shift == 0#64) = true
  · rw [ite_eq_left hC]
    rw [wfCheck_let_eq]; dsimp only [op1, checkArgs]; rw [Bool.and_true, Bool.and_eq_true]
    exact ⟨hSrc1, hBindDst _ hBody⟩
  · rw [ite_eq_right hC]
    rw [wfCheck_let_eq]; dsimp only [op2]
    rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hSrc1, rfl⟩, hBindDst _ hBody⟩

/-- Case-inversion lemma for `trySmallDisjointCopy`. -/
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

private theorem matchOffLoop_match1_some {β : Type} (x? : Option Nat) {f : Nat → Option β} {y : β}
    (h : matchOffLoop.match_1 (fun _ => Option β) x? f (fun _ => none) = some y) :
    ∃ a, x? = some a ∧ f a = some y := by
  cases x? with
  | some a => exact ⟨a, rfl, h⟩
  | none => cases h

private theorem trySmallDisjointCopy_match1_some {rs : List Ty} (w : Nat)
    {x1? : Option (BitVec w)} {x2? : Option (BitVec w)}
    {x3? : Option (BaseKey × BitVec 64)} {x4? : Option (BaseKey × BitVec 64)}
    {x5? : Option (BitVec 64)} {x6? : Option (BitVec 64)}
    {f : BitVec w → BitVec w → BaseKey → BitVec 64 → BaseKey → BitVec 64 →
         BitVec 64 → BitVec 64 → Option (TFlat rs)}
    {y : TFlat rs}
    (h : trySmallDisjointCopy.match_1 w (fun _ _ _ _ _ _ => Option (TFlat rs))
      x1? x2? x3? x4? x5? x6? f (fun _ _ _ _ _ _ => none) = some y) :
    ∃ a1 a2 k1 c1 k2 c2 a5 a6,
      x1? = some a1 ∧ x2? = some a2 ∧ x3? = some (k1, c1) ∧
      x4? = some (k2, c2) ∧ x5? = some a5 ∧ x6? = some a6 ∧
      f a1 a2 k1 c1 k2 c2 a5 a6 = some y := by
  cases x1? with
  | none => cases h
  | some a1 =>
    cases x2? with
    | none => cases h
    | some a2 =>
      cases x3? with
      | none => cases h
      | some p3 =>
        cases x4? with
        | none => cases h
        | some p4 =>
          cases x5? with
          | none => cases h
          | some a5 =>
            cases x6? with
            | none => cases h
            | some a6 =>
              rcases p3 with ⟨k1, c1⟩
              rcases p4 with ⟨k2, c2⟩
              exact ⟨a1, a2, k1, c1, k2, c2, a5, a6, rfl, rfl, rfl, rfl, rfl, rfl, h⟩

private theorem tryNormSmallFillSingle_match1_some {w : Nat} {γ : Type}
    {x1? : Option (BitVec w)} {x2? : Option (BitVec w)}
    {x3? : Option (BaseKey × BitVec 64)}
    {f : BitVec w → BitVec w → BaseKey → BitVec 64 → Option γ} {y : γ}
    (h : tryNormSmallFillSingle.match_1 (fun _ _ _ => Option γ)
      x1? x2? x3? f (fun _ _ _ => none) = some y) :
    ∃ a1 a2 k off,
      x1? = some a1 ∧ x2? = some a2 ∧ x3? = some (k, off) ∧ f a1 a2 k off = some y := by
  cases x1? with
  | none => cases h
  | some a1 =>
    cases x2? with
    | none => cases h
    | some a2 =>
      cases x3? with
      | none => cases h
      | some p3 =>
        rcases p3 with ⟨k, off⟩
        exact ⟨a1, a2, k, off, rfl, rfl, rfl, h⟩

private theorem tryNormSmallFillSingle_match6_some {γ : Type}
    (x? : Option ZeroPeel.FillSpec) {f : ZeroPeel.FillSpec → Option γ} {y : γ}
    (h : tryNormSmallFillSingle.match_6 (fun _ => Option γ) x? f (fun _ => none) = some y) :
    ∃ a, x? = some a ∧ f a = some y := by
  cases x? with
  | some a => exact ⟨a, rfl, h⟩
  | none => cases h

private theorem trySmallConstFillSingle_match3_some {γ : Type}
    (x? : Option ZeroPeel.FillSpec) {f : ZeroPeel.FillSpec → Option γ} {y : γ}
    (h : ZeroPeel.trySmallConstFillSingle.match_3
      (fun _ => Option γ) x? f (fun _ => none) = some y) :
    ∃ a, x? = some a ∧ f a = some y := by
  cases x? with
  | some a => exact ⟨a, rfl, h⟩
  | none => cases h

private theorem fill32_match_some {β : Type _}
    {x? : Option (ZeroPeel.FillBound × List ZeroPeel.StoreSpec)}
    {f : Bool → Arg K i32 → ZeroPeel.StoreSpec → Option β} {y : β}
    (h : (match x? with | some (.b32 isLt bnd, [st]) => f isLt bnd st | _ => none) = some y) :
    ∃ isLt bnd st, x? = some (.b32 isLt bnd, [st]) ∧ f isLt bnd st = some y := by
  cases x? with
  | none => cases h
  | some p =>
    rcases p with ⟨fb, stores⟩
    cases fb with
    | b64 _ _ => cases h
    | b32 isLt bnd =>
      cases stores with
      | nil => cases h
      | cons st rest =>
        cases rest with
        | cons _ _ => cases h
        | nil => exact ⟨isLt, bnd, st, rfl, h⟩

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
  have hkEq : k1 = k2 := beq_iff_eq.mp hK; subst hkEq
  obtain ⟨trip, hTrip, ht4⟩ := matchOffLoop_match1_some _ ht3
  obtain ⟨hCond, ht5⟩ := ite_some_none ht4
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
  obtain ⟨hJmp0, iv, bv, k, c1, c2, o1, o2, trip, _, _, hr1, _, _, _, _, _, _, _, _, _, rfl⟩ :=
    trySmallDisjointCopy_eq_some ht
  have hKey := baseKeyOk_checkArg (resolveBaseOff_wf hBenv hSrc hr1)
  exact wfCheck_mkSmallDisjointCopy iv trip o1 o2 _ _ hKey hSrc hDst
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
  · cases norm0? with
    | none => exact hCont _ _
    | some _ => simp only [PassFlatKit.callsOkTF_let]; exact hCont _ _
  · simp only [PassFlatKit.callsOkTF_let]; exact hCont _ _

private theorem callsOk_emitCopyChunk4 {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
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
    callsOk_mkPtrOff fun _ _ => by
      simp only [PassFlatKit.callsOkTF_load]
      refine callsOk_mkPtrOff fun _ _ => by
        simp only [PassFlatKit.callsOkTF_store]
        exact callsOk_emitCopyRem64 srcLvl dstLvl srcNorm0? dstNorm0? n _ _ _ hCont

private theorem callsOk_mkSmallDisjointCopy {allowed : List SigEntry} {exits : List Sym} {rs : List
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

public theorem callsOk_trySmallDisjointCopy {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty}
    {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv} {w : Nat} {isLt : Bool}
    {initArg bnd : Arg K (.bits w)} {st : CopyStream} {body res : TFlat rs}
    (hBody : callsOkTF allowed exits body)
    (ht : trySmallDisjointCopy cenv benv w isLt initArg bnd st body = some res) :
    callsOkTF allowed exits res := by
  obtain ⟨_, iv, bv, k, c1, c2, o1, o2, trip, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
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
  dsimp only [op1] at hOne
  cases trip / (8 >>> st.shift) with
  | zero =>
    cases hSh : st.shift with
    | zero => rw [hSh] at hOne; exact hOne [] 0 _ _ _ rfl
    | succ s1 =>
      cases s1 with
      | zero => rw [hSh] at hOne; exact hOne [] 0 _ _ _ rfl
      | succ s2 =>
        cases s2 with
        | zero => rw [hSh] at hOne; exact hOne [] 0 _ _ _ rfl
        | succ s3 => rw [hSh] at hOne; exact hOne [] 0 _ _ _ rfl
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
    have hOneSub : ∀ {t : Ty} {v : Val t} {stride : Nat},
        (ZeroPeel.mkConstStoreRun t v stride (trip % (8 >>> st.shift)) (1 + GEx1.length) off1
          fun p2 _ => .let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
            (shiftTFlat 1 (2 + p2) (unshiftLabelsTFlat 0 fls))).wfCheck
          (GEx1 ++ i64 :: i64 :: i64 :: GOuter) DOuter = true := fun {t v stride} => by
      rw [← hLen1]
      simpa [op1, List.append_assoc] using hOne (GEx1 ++ [i64]) off1 t v stride hPtr1
    dsimp only [op1] at hOneSub
    cases hSh : st.shift with
    | zero => rw [hSh] at hOneSub; exact hOneSub
    | succ s1 =>
      cases s1 with
      | zero => rw [hSh] at hOneSub; exact hOneSub
      | succ s2 =>
        cases s2 with
        | zero => rw [hSh] at hOneSub; exact hOneSub
        | succ s3 => rw [hSh] at hOneSub; exact hOneSub

private theorem tryNormSmallFillOne_eq_some {rs : List Ty} {cenv : ZeroPeel.ConstEnv}
    {benv : BaseOffEnv} {w : Nat} {isLt : Bool} {initArg bnd : Arg K (.bits w)}
    {st : ZeroPeel.StoreSpec} {body res : TFlat rs}
    (h1 : (let fls := ZeroPeel.stripJnzFalse body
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
        | _, _, _ => none) = some res) :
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
  dsimp only at h1
  obtain ⟨hnz, h1⟩ := ite_none_some h1
  have ⟨hJ, hO⟩ := Bool.or_eq_false_iff.mp hnz
  have hJmp0 : zpJumps 0 (ZeroPeel.stripJnzFalse body) = 0 :=
    Nat.eq_zero_of_not_pos (decide_eq_false_iff_not.mp hJ)
  have hOffNone : st.off? = none := by
    cases hSt : st.off? with
    | none => rfl
    | some _ => simp [hSt] at hO
  obtain ⟨iv, bv, key, off, hResI, hResB, hResBase, h1⟩ :=
    tryNormSmallFillSingle_match1_some h1
  obtain ⟨hZeroOff, h1⟩ := ite_some_none h1
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hZeroOff
  rcases hZeroOff with ⟨rfl, hOffNe⟩
  obtain ⟨trip, hTrip, h1⟩ := matchOffLoop_match1_some _ h1
  obtain ⟨hBnd, h1⟩ := ite_some_none h1
  cases h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
  exact ⟨hJmp0, hOffNone, bv, key, off, trip,
    hResI, hResB, hResBase, hOffNe, hTrip, hBnd.1, hBnd.2, rfl⟩

private theorem jump0_cases_neg {rs : List Ty} (ts0 : List Ty) (k : TFlat rs)
    (h32 : ¬ ∃ initArg : Arg K i32, ts0 = [i32] ∧ k = .jump (ts := [i32]) 0 (initArg, ()))
    (h64 : ¬ ∃ initArg : Arg K i64, ts0 = [i64] ∧ k = .jump (ts := [i64]) 0 (initArg, ()))
    {P : List Ty → TFlat rs → Prop}
    (hNil : P [] k)
    (hNotBits : ∀ t ts', (∀ w, t ≠ .bits w) → P (t :: ts') k)
    (hBadWidth : ∀ w ts', w ≠ 32 → w ≠ 64 → P (.bits w :: ts') k)
    (hMulti : ∀ w t1 ts', (w = 32 ∨ w = 64) → P (.bits w :: t1 :: ts') k)
    (hNonJump : ∀ w, (w = 32 ∨ w = 64) →
      (∀ ts' j args, k ≠ @TFlat.jump rs ts' j args) → P [.bits w] k)
    (hJumpNil : ∀ w j args, (w = 32 ∨ w = 64) → P [.bits w] (@TFlat.jump rs [] j args))
    (hJumpNotBits : ∀ w j t' ts'' args, (w = 32 ∨ w = 64) → (∀ w', t' ≠ .bits w') →
      P [.bits w] (@TFlat.jump rs (t' :: ts'') j args))
    (hJumpBadWidth : ∀ w w' j ts'' args, (w = 32 ∨ w = 64) → w' ≠ w →
      P [.bits w] (@TFlat.jump rs (.bits w' :: ts'') j args))
    (hJumpMulti : ∀ w j t'' ts'' args, (w = 32 ∨ w = 64) →
      P [.bits w] (@TFlat.jump rs (.bits w :: t'' :: ts'') j args))
    (hJumpNe0 : ∀ w n args, (w = 32 ∨ w = 64) →
      P [.bits w] (.jump (ts := [.bits w]) (n + 1) args)) :
    P ts0 k := by
  have hAbs : ∀ {w'' : Nat} (a : Arg K (.bits w'')), ts0 = [.bits w''] →
      k = .jump (ts := [.bits w'']) 0 (a, ()) → w'' = 32 ∨ w'' = 64 → False := by
    rintro w'' a rfl rfl (rfl | rfl)
    · exact h32 ⟨a, rfl, rfl⟩
    · exact h64 ⟨a, rfl, rfl⟩
  cases ts0 with
  | nil => exact hNil
  | cons t0 ts0' =>
    cases t0 with
    | bool | float _ | pair _ _ => exact hNotBits _ ts0' fun _ h => by cases h
    | bits w =>
      by_cases hw : w = 32 ∨ w = 64
      · cases ts0' with
        | cons t1 ts1 => exact hMulti w t1 ts1 hw
        | nil =>
          cases k with
          | @jump ts' j args =>
            cases ts' with
            | nil => exact hJumpNil w j args hw
            | cons t' ts'' =>
              cases t' with
              | bool | float _ | pair _ _ =>
                exact hJumpNotBits w j _ ts'' args hw fun _ h => by cases h
              | bits w' =>
                by_cases hw' : w' = w
                · subst hw'
                  cases ts'' with
                  | cons t'' ts3 => exact hJumpMulti w' j t'' ts3 args hw
                  | nil =>
                    cases j with
                    | succ n => exact hJumpNe0 w' n args hw
                    | zero => rcases args with ⟨a, ⟨⟩⟩; exact (hAbs a rfl rfl hw).elim
                · exact hJumpBadWidth w w' j ts'' args hw hw'
          | _ => exact hNonJump w hw fun ts' j args h => by cases h
      · rw [not_or] at hw; exact hBadWidth w ts0' hw.1 hw.2

private theorem tryNormSmallFillSingle_match8_neg {rs : List Ty}
    (f32 : Arg K i32 → Option (TFlat rs)) (f64 : Arg K i64 → Option (TFlat rs))
    {ts0 : List Ty} {k : TFlat rs}
    (h32 : ¬ ∃ initArg : Arg K i32, ts0 = [i32] ∧ k = .jump (ts := [i32]) 0 (initArg, ()))
    (h64 : ¬ ∃ initArg : Arg K i64, ts0 = [i64] ∧ k = .jump (ts := [i64]) 0 (initArg, ())) :
    tryNormSmallFillSingle.match_8 (fun _ _ => Option (TFlat rs)) ts0 k f32 f64
      (fun _ _ => none) = none := by
  refine jump0_cases_neg ts0 k h32 h64
    (P := fun a b => tryNormSmallFillSingle.match_8 (fun _ _ => Option (TFlat rs)) a b f32 f64
      (fun _ _ => none) = none) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · intro t ts' hNot
    cases t with
    | bits _ => exact absurd rfl (hNot _)
    | _ => rfl
  · intro w ts' h32' h64'
    unfold tryNormSmallFillSingle.match_8
    dsimp only [copyStride._sparseCasesOn_1, argToSym._sparseCasesOn_1]
    rw [dite_eq_right h32', dite_eq_right h64']
  · rintro w t1 ts' (rfl | rfl) <;> rfl
  · rintro w hw hNJ
    have hNB : Nat.hasNotBit 256 k.ctorIdx := by
      cases k with
      | @jump ts' j args => exact absurd rfl (hNJ ts' j args)
      | _ => dsimp only [TFlat.ctorIdx, Nat.hasNotBit]; exact Nat.ne_of_beq_eq_false rfl
    rcases hw with rfl | rfl <;>
    (unfold tryNormSmallFillSingle.match_8
     dsimp only [copyStride._sparseCasesOn_1, argToSym._sparseCasesOn_1,
       copyStride._sparseCasesOn_2]
     try rw [dite_eq_right (by decide : 64 ≠ 32)]
     rw [dite_eq_left rfl, matchStepTail._sparseCasesOn_8.else_eq _ _ _ hNB])
  · rintro w j args (rfl | rfl) <;> rfl
  · rintro w j t' ts'' args (rfl | rfl) hNot <;>
    (cases t' with
     | bits _ => exact absurd rfl (hNot _)
     | _ => rfl)
  · rintro w w' j ts'' args (rfl | rfl) hne <;>
    (unfold tryNormSmallFillSingle.match_8
     dsimp only [copyStride._sparseCasesOn_1, argToSym._sparseCasesOn_1,
       copyStride._sparseCasesOn_2, matchStepTail._sparseCasesOn_8]
     try rw [dite_eq_right (by decide : 64 ≠ 32)]
     rw [dite_eq_left rfl, dite_eq_right hne])
  · rintro w j t'' ts'' args (rfl | rfl) <;> rfl
  · rintro w n args (rfl | rfl) <;>
    (unfold tryNormSmallFillSingle.match_8
     dsimp only [copyStride._sparseCasesOn_1, argToSym._sparseCasesOn_1,
       copyStride._sparseCasesOn_2, matchStepTail._sparseCasesOn_8]
     try rw [dite_eq_right (by decide : 64 ≠ 32)]
     rw [dite_eq_left rfl]
     rw [dite_eq_left rfl]
     rw [dite_eq_right (Nat.succ_ne_zero _)])

private theorem tryNormSmallFillSingle_match8_pos32 {rs : List Ty}
    (f32 : Arg K i32 → Option (TFlat rs)) (f64 : Arg K i64 → Option (TFlat rs))
    (initArg : Arg K i32) :
    @tryNormSmallFillSingle.match_8 rs (fun _ _ => Option (TFlat rs))
      [i32] (.jump (rs := rs) (ts := [i32]) 0 (initArg, ())) f32 f64 (fun _ _ => none) =
      f32 initArg := by
  unfold tryNormSmallFillSingle.match_8
  dsimp only [copyStride._sparseCasesOn_1, argToSym._sparseCasesOn_1,
    copyStride._sparseCasesOn_2, matchStepTail._sparseCasesOn_8]
  rw [dite_eq_left rfl]
  rw [dite_eq_left rfl]
  rw [dite_eq_left rfl]

private theorem tryNormSmallFillSingle_match8_pos64 {rs : List Ty}
    (f32 : Arg K i32 → Option (TFlat rs)) (f64 : Arg K i64 → Option (TFlat rs))
    (initArg : Arg K i64) :
    @tryNormSmallFillSingle.match_8 rs (fun _ _ => Option (TFlat rs))
      [i64] (.jump (rs := rs) (ts := [i64]) 0 (initArg, ())) f32 f64 (fun _ _ => none) =
      f64 initArg := by
  unfold tryNormSmallFillSingle.match_8
  dsimp only [copyStride._sparseCasesOn_1, argToSym._sparseCasesOn_1,
    copyStride._sparseCasesOn_2, matchStepTail._sparseCasesOn_8]
  rw [dite_eq_right (by decide : 64 ≠ 32), dite_eq_left rfl]
  rw [dite_eq_left rfl]
  rw [dite_eq_left rfl]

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
  by_cases h32 :
      ∃ initArg : Arg K i32, ts0 = [i32] ∧ k = .jump (ts := [i32]) 0 (initArg, ())
  · rcases h32 with ⟨initArg, rfl, rfl⟩
    rw [tryNormSmallFillSingle_match8_pos32] at ht
    obtain ⟨isLt, bnd, st, hm, ht⟩ := fill32_match_some ht
    obtain ⟨hJmp0, hOffNone, bv, key, off, trip, hRI, hRB, hRBase, hOffNe, hTrip,
      h1, h2, hRes⟩ := tryNormSmallFillOne_eq_some ht
    exact ⟨hJmp0, Or.inl ⟨isLt, initArg, bnd, st, bv, key, off, trip,
      rfl, rfl, hm, hOffNone, hRI, hRB, hRBase, hOffNe, hTrip, h1, h2, hRes⟩⟩
  · by_cases h64 :
        ∃ initArg : Arg K i64, ts0 = [i64] ∧ k = .jump (ts := [i64]) 0 (initArg, ())
    · rcases h64 with ⟨initArg, rfl, rfl⟩
      rw [tryNormSmallFillSingle_match8_pos64] at ht
      obtain ⟨spec, hm, ht⟩ := tryNormSmallFillSingle_match6_some _ ht
      obtain ⟨hJmp0, hOffNone, bv, key, off, trip, hRI, hRB, hRBase, hOffNe, hTrip,
        h1, h2, hRes⟩ := tryNormSmallFillOne_eq_some
          (st := { base := spec.base, off? := spec.off?, shift := spec.shift,
                   fill64 := spec.fill64 }) ht
      exact ⟨hJmp0, Or.inr ⟨initArg, spec, bv, key, off, trip,
        rfl, rfl, hm, hOffNone, hRI, hRB, hRBase, hOffNe, hTrip, h1, h2, hRes⟩⟩
    · rw [tryNormSmallFillSingle_match8_neg _ _ h32 h64] at ht; cases ht

public theorem wfCheck_tryNormSmallFillSingle {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv}
    {ts0 : List Ty} {body k res : TFlat rs}
    (hBenv : BaseOffEnvWf GOuter benv)
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (ht : tryNormSmallFillSingle cenv benv ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true] at hwf
  obtain ⟨hJmp0, hCase⟩ := tryNormSmallFillSingle_eq_some ht
  rcases hCase with ⟨isLt, initArg, bnd, st, bv, key, off, trip, rfl, _, hm, _, _, _, hBase,
      _, _, _, _, rfl⟩ |
    ⟨initArg, spec, bv, key, off, trip, rfl, _, hm, _, _, _, hBase, _, _, _, _, rfl⟩
  · have hB1 : body.wfCheck ([] ++ i32 :: GOuter) ([i32] :: DOuter) = true := by
      simpa [pushTypes_cons_eq, pushTypes_nil_eq] using hwf.1
    have hStWf := (ZeroPeel.matchMultiFillBody_wf body ⟨rfl, fun _ h => by cases h⟩ hB1 hm).2
      st (List.Mem.head _)
    have hKey := baseKeyOk_checkArg (resolveBaseOff_wf hBenv hStWf.1 hBase)
    exact wfCheck_mkNormSmallFill 0#32 trip off hKey hStWf.1
      (wfCheck_stripJnzFalse body _ _ hwf.1) hJmp0
  · have hSpecWf := ZeroPeel.matchFillBody_wf_empty body hwf.1 hm
    have hKey := baseKeyOk_checkArg (resolveBaseOff_wf hBenv hSpecWf.2.1 hBase)
    exact wfCheck_mkNormSmallFill 0#64 trip off hKey hSpecWf.2.1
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
    | succ s1 =>
      cases s1 with
      | zero => exact ZeroPeel.callsOk_mkConstStoreRun _ _ _ _ (fun p2 _ => hEnd (2 + p2)) _ _ _
      | succ s2 =>
        cases s2 with
        | zero => exact ZeroPeel.callsOk_mkConstStoreRun _ _ _ _ (fun p2 _ => hEnd (2 + p2)) _ _ _
        | succ s3 =>
          exact ZeroPeel.callsOk_mkConstStoreRun _ _ _ _ (fun p2 _ => hEnd (2 + p2)) _ _ _
  cases trip / (8 >>> st.shift) with
  | zero => exact hRem 0 0
  | succ r =>
    simp only [PassFlatKit.callsOkTF_let, PassFlatKit.callsOkTF_store]
    exact ZeroPeel.callsOk_mkConstStoreRun i64 st.fill64 8 _ (fun p1 off1 => hRem p1 off1) _ 1 8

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

private theorem unrollCountedSingle_match7_neg {rs : List Ty}
    (f32 : Arg K i32 → Option (TFlat rs)) (f64 : Arg K i64 → Option (TFlat rs))
    {ts0 : List Ty} {k : TFlat rs}
    (h32 : ¬ ∃ initArg : Arg K i32, ts0 = [i32] ∧ k = .jump (ts := [i32]) 0 (initArg, ()))
    (h64 : ¬ ∃ initArg : Arg K i64, ts0 = [i64] ∧ k = .jump (ts := [i64]) 0 (initArg, ())) :
    ZeroPeel.unrollCountedSingle.match_7 (fun _ _ => Option (TFlat rs)) ts0 k f32 f64
      (fun _ _ => none) = none := by
  refine jump0_cases_neg ts0 k h32 h64
    (P := fun a b => ZeroPeel.unrollCountedSingle.match_7 (fun _ _ => Option (TFlat rs)) a b f32
      f64 (fun _ _ => none) = none) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · intro t ts' hNot
    cases t with
    | bits _ => exact absurd rfl (hNot _)
    | _ => rfl
  · intro w ts' h32' h64'
    unfold ZeroPeel.unrollCountedSingle.match_7
    dsimp only [ZeroPeel.zpLoops._sparseCasesOn_1, ZeroPeel.argToSym64._sparseCasesOn_1]
    rw [dite_eq_right h32', dite_eq_right h64']
  · rintro w t1 ts' (rfl | rfl) <;> rfl
  · rintro w hw hNJ
    have hNB : Nat.hasNotBit 256 k.ctorIdx := by
      cases k with
      | @jump ts' j args => exact absurd rfl (hNJ ts' j args)
      | _ => dsimp only [TFlat.ctorIdx, Nat.hasNotBit]; exact Nat.ne_of_beq_eq_false rfl
    rcases hw with rfl | rfl <;>
    (unfold ZeroPeel.unrollCountedSingle.match_7
     dsimp only [ZeroPeel.zpLoops._sparseCasesOn_1, ZeroPeel.argToSym64._sparseCasesOn_1,
       ZeroPeel.zpLoops._sparseCasesOn_2]
     try rw [dite_eq_right (by decide : 64 ≠ 32)]
     rw [dite_eq_left rfl, ZeroPeel.isCopyLikeSingle._sparseCasesOn_1.else_eq _ _ _ hNB])
  · rintro w j args (rfl | rfl) <;> rfl
  · rintro w j t' ts'' args (rfl | rfl) hNot <;>
    (cases t' with
     | bits _ => exact absurd rfl (hNot _)
     | _ => rfl)
  · rintro w w' j ts'' args (rfl | rfl) hne <;>
    (unfold ZeroPeel.unrollCountedSingle.match_7
     dsimp only [ZeroPeel.zpLoops._sparseCasesOn_1, ZeroPeel.argToSym64._sparseCasesOn_1,
       ZeroPeel.zpLoops._sparseCasesOn_2, ZeroPeel.isCopyLikeSingle._sparseCasesOn_1]
     try rw [dite_eq_right (by decide : 64 ≠ 32)]
     rw [dite_eq_left rfl]
     rw [dite_eq_right hne])
  · rintro w j t'' ts'' args (rfl | rfl) <;> rfl
  · rintro w n args (rfl | rfl) <;>
    (unfold ZeroPeel.unrollCountedSingle.match_7
     dsimp only [ZeroPeel.zpLoops._sparseCasesOn_1, ZeroPeel.argToSym64._sparseCasesOn_1,
       ZeroPeel.zpLoops._sparseCasesOn_2, ZeroPeel.isCopyLikeSingle._sparseCasesOn_1]
     try rw [dite_eq_right (by decide : 64 ≠ 32)]
     rw [dite_eq_left rfl]
     rw [dite_eq_left rfl]
     rw [dite_eq_right (Nat.succ_ne_zero _)])

private theorem unrollCountedSingle_match7_pos32 {rs : List Ty}
    (f32 : Arg K i32 → Option (TFlat rs)) (f64 : Arg K i64 → Option (TFlat rs))
    (initArg : Arg K i32) :
    @ZeroPeel.unrollCountedSingle.match_7 rs (fun _ _ => Option (TFlat rs))
      [i32] (.jump (rs := rs) (ts := [i32]) 0 (initArg, ())) f32 f64 (fun _ _ => none) =
      f32 initArg := by
  unfold ZeroPeel.unrollCountedSingle.match_7
  dsimp only [ZeroPeel.zpLoops._sparseCasesOn_1, ZeroPeel.argToSym64._sparseCasesOn_1,
    ZeroPeel.zpLoops._sparseCasesOn_2, ZeroPeel.isCopyLikeSingle._sparseCasesOn_1]
  rw [dite_eq_left rfl]
  rw [dite_eq_left rfl]
  rw [dite_eq_left rfl]

private theorem unrollCountedSingle_match7_pos64 {rs : List Ty}
    (f32 : Arg K i32 → Option (TFlat rs)) (f64 : Arg K i64 → Option (TFlat rs))
    (initArg : Arg K i64) :
    @ZeroPeel.unrollCountedSingle.match_7 rs (fun _ _ => Option (TFlat rs))
      [i64] (.jump (rs := rs) (ts := [i64]) 0 (initArg, ())) f32 f64 (fun _ _ => none) =
      f64 initArg := by
  unfold ZeroPeel.unrollCountedSingle.match_7
  dsimp only [ZeroPeel.zpLoops._sparseCasesOn_1, ZeroPeel.argToSym64._sparseCasesOn_1,
    ZeroPeel.zpLoops._sparseCasesOn_2, ZeroPeel.isCopyLikeSingle._sparseCasesOn_1]
  rw [dite_eq_right (by decide : 64 ≠ 32), dite_eq_left rfl]
  rw [dite_eq_left rfl]
  rw [dite_eq_left rfl]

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
  by_cases h32 :
      ∃ initArg : Arg K i32, ts0 = [i32] ∧ k = .jump (ts := [i32]) 0 (initArg, ())
  · rcases h32 with ⟨initArg, rfl, rfl⟩
    rw [unrollCountedSingle_match7_pos32] at ht
    obtain ⟨isLt, bnd, st, hm, ht⟩ := fill32_match_some ht
    exact Or.inl ⟨isLt, initArg, bnd, st, rfl, rfl, hm, ht⟩
  · by_cases h64 :
        ∃ initArg : Arg K i64, ts0 = [i64] ∧ k = .jump (ts := [i64]) 0 (initArg, ())
    · rcases h64 with ⟨initArg, rfl, rfl⟩
      rw [unrollCountedSingle_match7_pos64] at ht
      obtain ⟨spec, hm, ht⟩ := trySmallConstFillSingle_match3_some _ ht
      exact Or.inr ⟨initArg, spec, rfl, rfl, hm, ht⟩
    · rw [unrollCountedSingle_match7_neg _ _ h32 h64] at ht; cases ht

public theorem wfCheck_trySmallConstFillSingle {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {unrollN : Nat} {cenv : ZeroPeel.ConstEnv}
    {ts0 : List Ty} {body k res : TFlat rs}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (ht : ZeroPeel.trySmallConstFillSingle unrollN cenv ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true] at hwf
  rcases trySmallConstFillSingle_eq_some ht with
    ⟨isLt, initArg, bnd, st, rfl, _, hm, ht1⟩ | ⟨initArg, spec, rfl, _, hm, ht1⟩
  · have hB1 : body.wfCheck ([] ++ i32 :: GOuter) ([i32] :: DOuter) = true := by
      simpa [pushTypes_cons_eq, pushTypes_nil_eq] using hwf.1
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

end CopyWiden
end LeanQbe.T
