/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.Spec
public import LeanQbe.T.Examples.Codecs.JsonSpec
public import LeanQbe.T.Examples.Codecs.JsonProgram
public import LeanQbe.T.Examples.Codecs.JsonProofs1
import LeanQbe.T.Examples.Codecs.JsonProofs2
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.WP
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.C0Grind

/-!
# Verified RFC 8259 Strict UTF-8 JSON Scanner Separation-Logic Proofs (`Codecs.JsonProofs`)

Iterative state-machine WP proofs (`json_scan_core`, `json_validate_bytes`, `json_scan_stats`),
together with `jsonTable`, `jsonEnv`, and `jsonModule_ok : ModuleOk jsonEnv jsonModule`
(`<= std3`, `0` sorry).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Codecs

open Std Std.ExtHashMap LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes

public section

private abbrev JsonCoreNext3 (workCap srcLen srcPtr workPtr : BitVec 64)
    (src wb : List UInt8) (R' : Mem 64 → Prop) (st : JsonScanSt) :
    Tup Val [i64, i64, i64] → Mem 64 → Prop :=
  fun (pos', mode', sp', ()) m' =>
    JsonCoreNext workCap srcLen srcPtr workPtr src wb R' st.pos
      (jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
      (pos', mode', sp', BitVec.ofNat 64 st.valCount, BitVec.ofNat 64 st.maxDepth,
       BitVec.ofNat 64 st.rootKind, ()) m'

private theorem jsonCore_mode1_pop_inv {maxCap : Nat} {bs : List UInt8} {st : JsonScanSt}
    {frm : UInt8} {rest : List UInt8}
    (hinv : JsonCoreInv maxCap bs st) (hst : st.stk = frm :: rest)
    (hpB : jsonSkipWsAt bs st.pos < bs.length) :
    JsonCoreInv maxCap bs
      { st with pos := jsonSkipWsAt bs st.pos + 1, mode := jsonModeAfter, stk := rest } := by
  have ⟨hd, _, _, hcap, hstk, hvc, hmd, hrk, hfs⟩ := hinv
  have hgeP := jsonSkipWsAt_ge bs st.pos
  exact jsonCoreInv_step hd hpB (Or.inr (Or.inl rfl))
    (by rw [hst] at hcap; simp at hcap; omega) (by rw [hst] at hstk; simp at hstk; omega)
    (Nat.le_trans hvc (Nat.le_trans hgeP (Nat.le_succ _)))
    (Nat.le_trans hmd (Nat.le_trans hgeP (Nat.le_succ _)))
    hrk (fun f hf => hfs f (by rw [hst]; simp [hf]))

private theorem jsonCore_mode1_comma_inv {maxCap : Nat} {bs : List UInt8} {st : JsonScanSt}
    {mode' : Nat} (hinv : JsonCoreInv maxCap bs st)
    (hm' : mode' = jsonModeVal ∨ mode' = jsonModeAfter ∨ mode' = jsonModeObjKey)
    (hpB : jsonSkipWsAt bs st.pos < bs.length) :
    JsonCoreInv maxCap bs { st with pos := jsonSkipWsAt bs st.pos + 1, mode := mode' } := by
  have ⟨hd, _, _, hcap, hstk, hvc, hmd, hrk, hfs⟩ := hinv
  have hgeP := jsonSkipWsAt_ge bs st.pos
  have hstepPos := Nat.le_trans hgeP (Nat.le_succ _)
  exact jsonCoreInv_step hd hpB hm' hcap
    (Nat.le_trans hstk hstepPos) (Nat.le_trans hvc hstepPos) (Nat.le_trans hmd hstepPos) hrk hfs

private theorem jsonCore_mode2_step_inv {maxCap : Nat} {bs : List UInt8} {st : JsonScanSt}
    {p3 : Nat} (hinv : JsonCoreInv maxCap bs st)
    (hp3B : p3 < bs.length) (hgt : st.pos < p3 + 1) :
    JsonCoreInv maxCap bs { st with pos := p3 + 1, mode := jsonModeVal } := by
  have ⟨hd, _, _, hcap, hstk, hvc, hmd, hrk, hfs⟩ := hinv
  have hle := Nat.le_of_lt hgt
  exact jsonCoreInv_step hd hp3B (Or.inl rfl) hcap
    (Nat.le_trans hstk hle) (Nat.le_trans hvc hle) (Nat.le_trans hmd hle) hrk hfs

private theorem jsonStep_mode0_eof {maxCap : Nat} {bs : List UInt8} {st : JsonScanSt}
    (hm0 : st.mode = jsonModeVal) (hnotLt : ¬ jsonSkipWsAt bs st.pos < bs.length) :
    jsonStep maxCap bs st = none := by
  unfold jsonStep; dsimp only; simp only [hm0, BEq.refl, ↓reduceIte, hnotLt, ↓reduceDIte]

private theorem jsonStep_mode0_open_eof {maxCap : Nat} {bs : List UInt8} {st : JsonScanSt}
    {cOpen : UInt8} (hm0 : st.mode = jsonModeVal)
    (hpB : jsonSkipWsAt bs st.pos < bs.length)
    (hbOpen : bs[jsonSkipWsAt bs st.pos]'hpB = cOpen)
    (hopen : cOpen = 0x7b ∨ (cOpen ≠ 0x7b ∧ cOpen = 0x5b))
    (hn2 : ¬ jsonSkipWsAt bs (jsonSkipWsAt bs st.pos + 1) < bs.length) :
    jsonStep maxCap bs st = none := by
  unfold jsonStep; dsimp only
  rcases hopen with rfl | ⟨hne, rfl⟩
  · simp only [hm0, BEq.refl, ↓reduceIte, hpB, ↓reduceDIte, hbOpen, hn2]
  · simp only [hm0, BEq.refl, ↓reduceIte, hpB, ↓reduceDIte, beq_false_of_ne hne,
      Bool.false_eq_true, ↓reduceIte, hbOpen, hn2]

private theorem jsonStep_mode1_done {maxCap : Nat} {bs : List UInt8} {st : JsonScanSt}
    (hm1 : st.mode = jsonModeAfter) (hsp0 : st.stk = [])
    (hpEq : jsonSkipWsAt bs st.pos = bs.length) :
    jsonStep maxCap bs st = some { st with pos := jsonSkipWsAt bs st.pos, done := true } := by
  unfold jsonStep; dsimp only
  simp [hm1, jsonMode_vals, hsp0, hpEq]

private theorem jsonStep_mode1_nil_fail {maxCap : Nat} {bs : List UInt8} {st : JsonScanSt}
    (hm1 : st.mode = jsonModeAfter) (hsp0 : st.stk = [])
    (hpNe : jsonSkipWsAt bs st.pos ≠ bs.length) :
    jsonStep maxCap bs st = none := by
  unfold jsonStep; dsimp only
  simp [hm1, jsonMode_vals, hsp0, hpNe]

private theorem jsonStep_mode1_cons_eof {maxCap : Nat} {bs : List UInt8} {st : JsonScanSt}
    {frm : UInt8} {rest : List UInt8}
    (hm1 : st.mode = jsonModeAfter) (hst : st.stk = frm :: rest)
    (hn2 : ¬ jsonSkipWsAt bs st.pos < bs.length) :
    jsonStep maxCap bs st = none := by
  unfold jsonStep; dsimp only
  simp [hm1, jsonMode_vals, hst, hn2]

private theorem jsonStep_mode1_pop {maxCap : Nat} {bs : List UInt8} {st : JsonScanSt}
    {frm cClose : UInt8} {rest : List UInt8}
    (hm1 : st.mode = jsonModeAfter) (hst : st.stk = frm :: rest)
    (hpB : jsonSkipWsAt bs st.pos < bs.length)
    (hf : (frm = jsonFrmArr ∧ cClose = 0x5d) ∨ (frm = jsonFrmObj ∧ cClose = 0x7d))
    (hb : bs[jsonSkipWsAt bs st.pos]'hpB = cClose) :
    jsonStep maxCap bs st =
      some ⟨jsonSkipWsAt bs st.pos + 1, jsonModeAfter, rest,
        st.valCount, st.maxDepth, st.rootKind, st.done⟩ := by
  unfold jsonStep; dsimp only
  simp only [hm1, jsonMode_vals, hst, hpB, ↓reduceDIte]
  rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [jsonMode_vals, hb]
  · simp [jsonMode_vals, hb]

private theorem jsonStep_mode1_comma {maxCap : Nat} {bs : List UInt8} {st : JsonScanSt}
    {frm : UInt8} {rest : List UInt8} {cClose : UInt8} {mode' : Nat}
    (hm1 : st.mode = jsonModeAfter) (hst : st.stk = frm :: rest)
    (hpB : jsonSkipWsAt bs st.pos < bs.length)
    (hf : (frm = jsonFrmArr ∧ cClose = 0x5d ∧ mode' = jsonModeVal) ∨
      (frm = jsonFrmObj ∧ cClose = 0x7d ∧ mode' = jsonModeObjKey))
    (hne : bs[jsonSkipWsAt bs st.pos]'hpB ≠ cClose)
    (hb44 : bs[jsonSkipWsAt bs st.pos]'hpB = 0x2c) :
    jsonStep maxCap bs st =
      some ⟨jsonSkipWsAt bs st.pos + 1, mode', st.stk,
        st.valCount, st.maxDepth, st.rootKind, st.done⟩ := by
  unfold jsonStep; dsimp only
  simp only [hm1, jsonMode_vals, hst, hpB, ↓reduceDIte]
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp [jsonMode_vals, hb44]
  · simp [jsonMode_vals, hb44]

private theorem jsonStep_mode1_bad {maxCap : Nat} {bs : List UInt8} {st : JsonScanSt}
    {frm : UInt8} {rest : List UInt8} {cClose : UInt8}
    (hm1 : st.mode = jsonModeAfter) (hst : st.stk = frm :: rest)
    (hpB : jsonSkipWsAt bs st.pos < bs.length)
    (hf : (frm = jsonFrmArr ∧ cClose = 0x5d) ∨ (frm = jsonFrmObj ∧ cClose = 0x7d))
    (hneC : bs[jsonSkipWsAt bs st.pos]'hpB ≠ cClose)
    (hne44 : bs[jsonSkipWsAt bs st.pos]'hpB ≠ 0x2c) :
    jsonStep maxCap bs st = none := by
  unfold jsonStep; dsimp only
  simp only [hm1, jsonMode_vals, hst, hpB, ↓reduceDIte]
  rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [jsonMode_vals, beq_false_of_ne hneC, beq_false_of_ne hne44]
  · simp [jsonMode_vals, beq_false_of_ne hneC, beq_false_of_ne hne44]

private theorem jsonCore_openEmpty_next {workCap srcLen srcPtr workPtr : BitVec 64}
    {src wb : List UInt8} {R' : Mem 64 → Prop} {st : JsonScanSt} {wbCur : List UInt8}
    {m : Mem 64} {kind : Nat} {cOpen cClose : UInt8}
    (hinv : JsonCoreInv workCap.toNat (src.take srcLen.toNat) st)
    (hstk : JsonStackMem st.stk wbCur) (hwbLen : wbCur.length = wb.length)
    (hrunEq : jsonRun workCap.toNat (src.take srcLen.toNat)
        ((src.take srcLen.toNat).length - st.pos + 2) st =
      jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
    (hm0 : st.mode = jsonModeVal)
    (hpB : jsonSkipWsAt (src.take srcLen.toNat) st.pos < (src.take srcLen.toNat).length)
    (hbOpen : (src.take srcLen.toNat)[jsonSkipWsAt (src.take srcLen.toNat) st.pos]'hpB = cOpen)
    (hp2B : jsonSkipWsAt (src.take srcLen.toNat)
        (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1) < (src.take srcLen.toNat).length)
    (hbClose : (src.take srcLen.toNat)[jsonSkipWsAt (src.take srcLen.toNat)
        (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1)]'hp2B = cClose)
    (hopen : (cOpen = 0x7b ∧ cClose = 0x7d ∧ kind = jsonKindObj) ∨
      (cOpen ≠ 0x7b ∧ cOpen = 0x5b ∧ cClose = 0x5d ∧ kind = jsonKindArr))
    (hmCur : (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ R') m) :
    let p2 := jsonSkipWsAt (src.take srcLen.toNat)
      (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1)
    JsonCoreNext workCap srcLen srcPtr workPtr src wb R' st.pos
      (jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
      (BitVec.ofNat 64 (p2 + 1), BitVec.ofNat 64 1, BitVec.ofNat 64 st.stk.length,
       BitVec.ofNat 64 (st.valCount + 1),
       BitVec.ofNat 64 (if true && (st.stk.length + 1 > st.maxDepth) then
         st.stk.length + 1 else st.maxDepth),
       BitVec.ofNat 64 (if st.rootKind == 0 then kind else st.rootKind), ()) m := by
  have hgeP := jsonSkipWsAt_ge (src.take srcLen.toNat) st.pos
  have hp2ge := jsonSkipWsAt_ge (src.take srcLen.toNat)
    (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1)
  have hstep : jsonStep workCap.toNat (src.take srcLen.toNat) st =
      some (jsonFinishVal st (jsonSkipWsAt (src.take srcLen.toNat)
        (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1) + 1) kind true) := by
    unfold jsonStep; dsimp only
    rcases hopen with ⟨rfl, rfl, rfl⟩ | ⟨hne, rfl, rfl, rfl⟩
    · simp only [hm0, BEq.refl, ↓reduceIte, hpB, ↓reduceDIte, hbOpen]
      simp only [hp2B, ↓reduceDIte, hbClose, BEq.refl, ↓reduceIte]
    · simp only [hm0, BEq.refl, ↓reduceIte, hpB, ↓reduceDIte, beq_false_of_ne hne,
        Bool.false_eq_true, ↓reduceIte, hbOpen]
      simp only [hp2B, ↓reduceDIte, hbClose, BEq.refl, ↓reduceIte]
  have hk : kind ≤ 6 := by
    rcases hopen with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [jsonMode_vals]
  exact jsonCore_finish_step hinv hstk hwbLen hrunEq hstep hk (by omega) hp2B (Or.inr (by omega))
    hmCur

private theorem jsonCore_openCapFail {src wb : List UInt8}
    {srcPtr srcLen workPtr workCap : BitVec 64} {R' : Mem 64 → Prop} {Q : Post [i64]}
    {st : JsonScanSt} {wbCur : List UInt8} {m : Mem 64} {cOpen cClose : UInt8}
    (hrunEq : jsonRun workCap.toNat (src.take srcLen.toNat)
        ((src.take srcLen.toNat).length - st.pos + 2) st =
      jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
    (hwbLen : wbCur.length = wb.length) (hm0 : st.mode = jsonModeVal)
    (hpB : jsonSkipWsAt (src.take srcLen.toNat) st.pos < (src.take srcLen.toNat).length)
    (hbOpen : (src.take srcLen.toNat)[jsonSkipWsAt (src.take srcLen.toNat) st.pos]'hpB = cOpen)
    (hp2B : jsonSkipWsAt (src.take srcLen.toNat)
        (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1) < (src.take srcLen.toNat).length)
    (hneClose : (src.take srcLen.toNat)[jsonSkipWsAt (src.take srcLen.toNat)
        (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1)]'hp2B ≠ cClose)
    (hopen : (cOpen = 0x7b ∧ cClose = 0x7d) ∨ (cOpen ≠ 0x7b ∧ cOpen = 0x5b ∧ cClose = 0x5d))
    (hnp : ¬ st.stk.length < workCap.toNat)
    (hmCur : (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ R') m)
    (hFail : ∀ wb' m', wb'.length = wb.length →
      jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat) = none →
      (bytes srcPtr src ⋆ bytes workPtr wb' ⋆ R') m' → Q (0#64, ()) m') :
    Q (0#64, ()) m := by
  have hnone : jsonStep workCap.toNat (src.take srcLen.toNat) st = none := by
    unfold jsonStep jsonPushFrame; dsimp only
    rcases hopen with ⟨rfl, rfl⟩ | ⟨hne, rfl, rfl⟩
    · simp only [hm0, BEq.refl, ↓reduceIte, hpB, ↓reduceDIte, hbOpen]
      simp only [hp2B, ↓reduceDIte, beq_false_of_ne hneClose, Bool.false_eq_true, ↓reduceIte, hnp]
    · simp only [hm0, BEq.refl, ↓reduceIte, hpB, ↓reduceDIte, beq_false_of_ne hne,
        Bool.false_eq_true, ↓reduceIte, hbOpen]
      simp only [hp2B, ↓reduceDIte, beq_false_of_ne hneClose, Bool.false_eq_true, ↓reduceIte, hnp]
  exact jsonCore_fail hnone hrunEq hwbLen hmCur hFail

private theorem jsonCore_openPush_next {workCap srcLen srcPtr workPtr : BitVec 64}
    {src wb wb' : List UInt8} {R' : Mem 64 → Prop} {st : JsonScanSt} {wbCur : List UInt8}
    {m : Mem 64} {cOpen cClose frm : UInt8} {nextMode kind : Nat}
    (hinv : JsonCoreInv workCap.toNat (src.take srcLen.toNat) st)
    (hstk : JsonStackMem st.stk wbCur) (hwbLen : wbCur.length = wb.length)
    (hrunEq : jsonRun workCap.toNat (src.take srcLen.toNat)
        ((src.take srcLen.toNat).length - st.pos + 2) st =
      jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
    (hm0 : st.mode = jsonModeVal)
    (hpB : jsonSkipWsAt (src.take srcLen.toNat) st.pos < (src.take srcLen.toNat).length)
    (hbOpen : (src.take srcLen.toNat)[jsonSkipWsAt (src.take srcLen.toNat) st.pos]'hpB = cOpen)
    (hp2B : jsonSkipWsAt (src.take srcLen.toNat)
        (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1) < (src.take srcLen.toNat).length)
    (hneClose : (src.take srcLen.toNat)[jsonSkipWsAt (src.take srcLen.toNat)
        (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1)]'hp2B ≠ cClose)
    (hopen : (cOpen = 0x7b ∧ cClose = 0x7d ∧ frm = jsonFrmObj ∧
        nextMode = jsonModeObjKey ∧ kind = jsonKindObj) ∨
      (cOpen ≠ 0x7b ∧ cOpen = 0x5b ∧ cClose = 0x5d ∧ frm = jsonFrmArr ∧
        nextMode = jsonModeVal ∧ kind = jsonKindArr))
    (hltCap : st.stk.length < workCap.toNat) (hltWb : st.stk.length < wbCur.length)
    (hwb' : wb' = wbCur.take st.stk.length ++ [frm] ++ wbCur.drop (st.stk.length + 1))
    (hm' : (bytes srcPtr src ⋆ bytes workPtr wb' ⋆ R') m) :
    let p2 := jsonSkipWsAt (src.take srcLen.toNat)
      (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1)
    JsonCoreNext workCap srcLen srcPtr workPtr src wb R' st.pos
      (jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
      (BitVec.ofNat 64 p2, BitVec.ofNat 64 nextMode,
       BitVec.ofNat 64 (st.stk.length + 1), BitVec.ofNat 64 (st.valCount + 1),
       BitVec.ofNat 64 (if st.stk.length + 1 > st.maxDepth then st.stk.length + 1 else
         st.maxDepth),
       BitVec.ofNat 64 (if st.rootKind == 0 then kind else st.rootKind), ()) m := by
  have hgeP := jsonSkipWsAt_ge (src.take srcLen.toNat) st.pos
  have hp2ge := jsonSkipWsAt_ge (src.take srcLen.toNat)
    (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1)
  have hpushEq : jsonPushFrame workCap.toNat st frm
      (jsonSkipWsAt (src.take srcLen.toNat) (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1))
      nextMode kind =
      some ⟨jsonSkipWsAt (src.take srcLen.toNat) (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1),
        nextMode, frm :: st.stk, st.valCount + 1,
        if st.stk.length + 1 > st.maxDepth then st.stk.length + 1 else st.maxDepth,
        if st.rootKind == 0 then kind else st.rootKind, st.done⟩ := by
    unfold jsonPushFrame jsonRecordVal; simp [hltCap]
  have hstep : jsonStep workCap.toNat (src.take srcLen.toNat) st =
      some ⟨jsonSkipWsAt (src.take srcLen.toNat) (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1),
        nextMode, frm :: st.stk, st.valCount + 1,
        if st.stk.length + 1 > st.maxDepth then st.stk.length + 1 else st.maxDepth,
        if st.rootKind == 0 then kind else st.rootKind, st.done⟩ := by
    unfold jsonStep; dsimp only
    rcases hopen with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨hne, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hm0, BEq.refl, ↓reduceIte, hpB, ↓reduceDIte, hbOpen]
      simp only [hp2B, ↓reduceDIte, beq_false_of_ne hneClose, Bool.false_eq_true, ↓reduceIte]
      exact hpushEq
    · simp only [hm0, BEq.refl, ↓reduceIte, hpB, ↓reduceDIte, beq_false_of_ne hne,
        Bool.false_eq_true, ↓reduceIte, hbOpen]
      simp only [hp2B, ↓reduceDIte, beq_false_of_ne hneClose, Bool.false_eq_true, ↓reduceIte]
      exact hpushEq
  have hfrm : frm = jsonFrmArr ∨ frm = jsonFrmObj := by
    rcases hopen with ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> simp
  have hmode : nextMode = jsonModeVal ∨ nextMode = jsonModeObjKey := by
    rcases hopen with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;> simp
  have hk : kind ≤ 6 := by
    rcases hopen with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> simp [jsonMode_vals]
  exact jsonCore_push_step hinv hstk hwbLen hrunEq hstep hpushEq hfrm hmode hk (by omega)
    (Nat.le_of_lt hp2B) hltWb hwb' hm'

private structure JsonCoreCtx (workCap srcLen srcPtr workPtr outPtr writeStats : BitVec 64)
    (src wb outBs : List UInt8) (R R' : Mem 64 → Prop) (Q : Post [i64]) : Prop where
  hlen : srcLen.toNat ≤ src.length
  hltMax : srcLen.toNat < 2 ^ 64 - 1
  hsFit : src.length ≤ 2 ^ 64
  hcap : workCap.toNat ≤ wb.length
  hwbFit : wb.length ≤ 2 ^ 64
  hbsLen : (src.take srcLen.toNat).length = srcLen.toNat
  hout24 : writeStats ≠ 0#64 →
    24 ≤ outBs.length ∧ outBs.length ≤ 2 ^ 64 ∧ R' = (bytes outPtr outBs ⋆ R)
  hFail : ∀ wb' m', wb'.length = wb.length →
    jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat) = none →
    (bytes srcPtr src ⋆ bytes workPtr wb' ⋆ R') m' → Q (0#64, ()) m'
  hSucc0 : writeStats = 0#64 → ∀ vc md rk wb' m', wb'.length = wb.length →
    jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat) = some (vc, md, rk) →
    (bytes srcPtr src ⋆ bytes workPtr wb' ⋆ R') m' → Q (1#64, ()) m'
  hSucc1 : writeStats ≠ 0#64 → ∀ vc md rk wb' outBs' m',
    wb'.length = wb.length → outBs'.length = outBs.length →
    outBs'.take 24 = bytesOf (t := i64)
      [BitVec.ofNat 64 vc, BitVec.ofNat 64 md, BitVec.ofNat 64 rk] →
    jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat) = some (vc, md, rk) →
    (bytes srcPtr src ⋆ bytes workPtr wb' ⋆ bytes outPtr outBs' ⋆ R) m' → Q (1#64, ()) m'

private theorem jsonCore_unpackSpec {srcPtr srcLen workPtr workCap outPtr writeStats : BitVec 64}
    {src wb : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64} {Q : Post [i64]}
    (hlen : srcLen.toNat ≤ src.length) (hltMax : srcLen.toNat < 2 ^ 64 - 1)
    (hsFit : src.length ≤ 2 ^ 64) (hcap : workCap.toNat ≤ wb.length) (hwbFit : wb.length ≤ 2 ^ 64)
    (hspec :
      (writeStats = 0#64 ∧ (bytes srcPtr src ⋆ bytes workPtr wb ⋆ R) mem ∧
        ∀ rc wb' m', wb'.length = wb.length →
          (rc = if (jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat)).isSome = true then
             1#64
           else 0#64) →
          (bytes srcPtr src ⋆ bytes workPtr wb' ⋆ R) m' → Q (rc, ()) m') ∨
      (writeStats ≠ 0#64 ∧ ∃ outBs, 24 ≤ outBs.length ∧ outBs.length ≤ 2 ^ 64 ∧
        (bytes srcPtr src ⋆ bytes workPtr wb ⋆ bytes outPtr outBs ⋆ R) mem ∧
        ∀ rc wb' outBs' m', wb'.length = wb.length → outBs'.length = outBs.length →
          (match jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat) with
           | some (vc, md, rk) =>
             rc = 1#64 ∧ outBs'.take 24 = bytesOf (t := i64)
               [BitVec.ofNat 64 vc, BitVec.ofNat 64 md, BitVec.ofNat 64 rk]
           | none => rc = 0#64 ∧ outBs' = outBs) →
          (bytes srcPtr src ⋆ bytes workPtr wb' ⋆ bytes outPtr outBs' ⋆ R) m' → Q (rc, ()) m')) :
    ∃ outBs R', (bytes srcPtr src ⋆ bytes workPtr wb ⋆ R') mem ∧
      JsonCoreCtx workCap srcLen srcPtr workPtr outPtr writeStats src wb outBs R R' Q := by
  have hbsLen : (src.take srcLen.toNat).length = srcLen.toNat := List.length_take_of_le hlen
  rcases hspec with ⟨rfl, hm0, hQ0⟩ | ⟨hne, outBs, h24, hof, hm1, hQ1⟩
  · refine ⟨[], R, hm0, hlen, hltMax, hsFit, hcap, hwbFit, hbsLen,
      fun h => absurd rfl h,
      fun wb' m' hwb hn hmem => hQ0 0#64 wb' m' hwb (by simp [hn]) hmem,
      fun _ vc md rk wb' m' hwb hs hmem => hQ0 1#64 wb' m' hwb (by simp [hs]) hmem,
      fun h => absurd rfl h⟩
  · refine ⟨outBs, bytes outPtr outBs ⋆ R, by framecalc using hm1, hlen, hltMax, hsFit, hcap,
      hwbFit, hbsLen, fun _ => ⟨h24, hof, rfl⟩,
      fun wb' m' hwb hn hmem => hQ1 0#64 wb' outBs m' hwb rfl (by simp [hn])
        (by framecalc using hmem),
      fun h => absurd h hne,
      fun _ vc md rk wb' outBs' m' hwb hob htake hs hmem =>
        hQ1 1#64 wb' outBs' m' hwb hob (by simp [hs, htake]) (by framecalc using hmem)⟩

private theorem jsonCore_mode1_done_fin
    {workCap srcLen srcPtr workPtr outPtr writeStats : BitVec 64}
    {src wb outBs wbCur : List UInt8} {R R' : Mem 64 → Prop} {Q : Post [i64]}
    {st : JsonScanSt} {m m' : Mem 64}
    (hctx : JsonCoreCtx workCap srcLen srcPtr workPtr outPtr writeStats src wb outBs R R' Q)
    (hmodes : st.mode = jsonModeVal ∨ st.mode = jsonModeAfter ∨ st.mode = jsonModeObjKey)
    (hmEq1 : BitVec.ofNat 64 st.mode = 1#64)
    (hsp0Bv : BitVec.ofNat 64 st.stk.length = 0#64)
    (hpEqBv : BitVec.ofNat 64 (jsonSkipWsAt (src.take srcLen.toNat) st.pos) = srcLen)
    (hinv : JsonCoreInv workCap.toNat (src.take srcLen.toNat) st)
    (hwbLen : wbCur.length = wb.length)
    (hrunEq : jsonRun workCap.toNat (src.take srcLen.toNat)
        ((src.take srcLen.toNat).length - st.pos + 2) st =
      jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
    (hmCur : (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ R') m)
    (hpost : (writeStats = 0#64 → m' = m) ∧
      (writeStats ≠ 0#64 → ∃ outBs', outBs'.length = outBs.length ∧
        outBs'.take 24 = bytesOf (t := i64)
          [BitVec.ofNat 64 st.valCount, BitVec.ofNat 64 st.maxDepth,
           BitVec.ofNat 64 st.rootKind] ∧
        (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ bytes outPtr outBs' ⋆ R) m')) :
    Q (1#64, ()) m' := by
  have hposLeLen : st.pos ≤ srcLen.toNat := by have := hinv.2.1; rwa [hctx.hbsLen] at this
  have hpLeLen : jsonSkipWsAt (src.take srcLen.toNat) st.pos ≤ srcLen.toNat := by
    have := jsonSkipWsAt_le (src.take srcLen.toNat) st.pos hinv.2.1; rwa [hctx.hbsLen] at this
  have hspLt64 : st.stk.length < 2 ^ 64 - 1 := by
    have := hctx.hltMax; have := hinv.2.2.2.2.1; omega
  have hpLt64 : jsonSkipWsAt (src.take srcLen.toNat) st.pos < 2 ^ 64 - 1 := by
    have := hctx.hltMax; omega
  have hm1 := stMode_eq_1 hmodes hmEq1
  have hsp0 : st.stk = [] := List.eq_nil_of_length_eq_zero (by
    have := congrArg BitVec.toNat hsp0Bv
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this)
  have hpEq : jsonSkipWsAt (src.take srcLen.toNat) st.pos = (src.take srcLen.toNat).length := by
    rw [hctx.hbsLen]; have := congrArg BitVec.toNat hpEqBv
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have hdone := jsonStep_mode1_done (maxCap := workCap.toNat) hm1 hsp0 hpEq
  have hres : jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat) =
      some (st.valCount, st.maxDepth, st.rootKind) := by
    rw [← hrunEq]
    have hres2 := jsonRun_step_done hdone (by rfl)
    exact hres2
  by_cases hw : writeStats = 0#64
  · rw [hpost.1 hw]; exact hctx.hSucc0 hw _ _ _ wbCur m hwbLen hres hmCur
  · obtain ⟨outBs', hob', htk', hm'⟩ := hpost.2 hw
    exact hctx.hSucc1 hw _ _ _ wbCur outBs' m' hwbLen hob' htk' hres hm'

private theorem jsonCore_mode1_nil_fail_ctx
    {workCap srcLen srcPtr workPtr outPtr writeStats : BitVec 64}
    {src wb outBs wbCur : List UInt8} {R R' : Mem 64 → Prop} {Q : Post [i64]}
    {st : JsonScanSt} {m : Mem 64}
    (hctx : JsonCoreCtx workCap srcLen srcPtr workPtr outPtr writeStats src wb outBs R R' Q)
    (hmodes : st.mode = jsonModeVal ∨ st.mode = jsonModeAfter ∨ st.mode = jsonModeObjKey)
    (hmEq1 : BitVec.ofNat 64 st.mode = 1#64)
    (hsp0Bv : BitVec.ofNat 64 st.stk.length = 0#64)
    (hpNeBv : BitVec.ofNat 64 (jsonSkipWsAt (src.take srcLen.toNat) st.pos) ≠ srcLen)
    (hinv : JsonCoreInv workCap.toNat (src.take srcLen.toNat) st)
    (hwbLen : wbCur.length = wb.length)
    (hrunEq : jsonRun workCap.toNat (src.take srcLen.toNat)
        ((src.take srcLen.toNat).length - st.pos + 2) st =
      jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
    (hmCur : (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ R') m) : Q (0#64, ()) m := by
  have hposLeLen : st.pos ≤ srcLen.toNat := by have := hinv.2.1; rwa [hctx.hbsLen] at this
  have hpLeLen : jsonSkipWsAt (src.take srcLen.toNat) st.pos ≤ srcLen.toNat := by
    have := jsonSkipWsAt_le (src.take srcLen.toNat) st.pos hinv.2.1; rwa [hctx.hbsLen] at this
  have hpLt64 : jsonSkipWsAt (src.take srcLen.toNat) st.pos < 2 ^ 64 - 1 := by
    have := hctx.hltMax; omega
  have hspLt64 : st.stk.length < 2 ^ 64 - 1 := by
    have := hctx.hltMax; have := hinv.2.2.2.2.1; omega
  have hm1 := stMode_eq_1 hmodes hmEq1
  have hsp0 : st.stk = [] := List.eq_nil_of_length_eq_zero (by
    have := congrArg BitVec.toNat hsp0Bv
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this)
  have hpNe : jsonSkipWsAt (src.take srcLen.toNat) st.pos ≠ (src.take srcLen.toNat).length := by
    rw [hctx.hbsLen]; intro heq; apply hpNeBv
    exact BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hpLt64 (by decide)), heq])
  exact jsonCore_fail (jsonStep_mode1_nil_fail hm1 hsp0 hpNe) hrunEq hwbLen hmCur hctx.hFail

private theorem jsonCore_mode1_step_fin {workCap srcLen srcPtr workPtr : BitVec 64}
    {src wb : List UInt8} {R' : Mem 64 → Prop} {st : JsonScanSt} {wbCur : List UInt8}
    {m : Mem 64} {frm : UInt8} {rest : List UInt8}
    (hinv : JsonCoreInv workCap.toNat (src.take srcLen.toNat) st)
    (hstkMem : JsonStackMem st.stk wbCur) (hwbLen : wbCur.length = wb.length)
    (hrunEq : jsonRun workCap.toNat (src.take srcLen.toNat)
        ((src.take srcLen.toNat).length - st.pos + 2) st =
      jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
    (hm1 : st.mode = jsonModeAfter) (hst : st.stk = frm :: rest)
    (hpB : jsonSkipWsAt (src.take srcLen.toNat) st.pos < (src.take srcLen.toNat).length)
    (hlt64 : jsonSkipWsAt (src.take srcLen.toNat) st.pos < 2 ^ 64 - 1)
    (hspLt64 : st.stk.length < 2 ^ 64 - 1)
    (hmCur : (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ R') m)
    (cClose : UInt8) (isPop isObj : Bool)
    (hcas :
      (isPop = true →
        ((isObj = false ∧ frm = jsonFrmArr ∧ cClose = 0x5d) ∨
         (isObj = true ∧ frm = jsonFrmObj ∧ cClose = 0x7d)) ∧
        (src.take srcLen.toNat)[jsonSkipWsAt (src.take srcLen.toNat) st.pos]'hpB = cClose) ∧
      (isPop = false →
        ((isObj = false ∧ frm = jsonFrmArr ∧ cClose = 0x5d) ∨
         (isObj = true ∧ frm = jsonFrmObj ∧ cClose = 0x7d)) ∧
        (src.take srcLen.toNat)[jsonSkipWsAt (src.take srcLen.toNat) st.pos]'hpB ≠ cClose ∧
        (src.take srcLen.toNat)[jsonSkipWsAt (src.take srcLen.toNat) st.pos]'hpB = 0x2c)) :
    JsonCoreNext3 workCap srcLen srcPtr workPtr src wb R' st
      (BitVec.ofNat 64 (jsonSkipWsAt (src.take srcLen.toNat) st.pos) + 1#64,
       (if isPop then 1#64 else if isObj then 2#64 else 0#64),
       (if isPop then BitVec.ofNat 64 st.stk.length - 1#64 else BitVec.ofNat 64 st.stk.length), ())
      m := by
  rcases hinv with ⟨hd, hposLe, hmodes, hcapSt, hstkPos, hvcPos, hmdPos, hrk6, hfs⟩
  have hinvFull : JsonCoreInv workCap.toNat (src.take srcLen.toNat) st :=
    ⟨hd, hposLe, hmodes, hcapSt, hstkPos, hvcPos, hmdPos, hrk6, hfs⟩
  have hgeP := jsonSkipWsAt_ge (src.take srcLen.toNat) st.pos
  have hposAdd := bv64_add_ofNat (n := jsonSkipWsAt (src.take srcLen.toNat) st.pos) (k := 1)
    (by omega)
  cases isPop with
  | true =>
    rcases hcas.1 rfl with ⟨⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩, hb⟩
    · have hspSub : BitVec.ofNat 64 st.stk.length - 1#64 = BitVec.ofNat 64 rest.length := by
        rw [hst, List.length_cons]; exact bv64_sub1_ofNat (by omega)
          (by rw [hst] at hspLt64; simp at hspLt64; omega)
      have hstep := jsonStep_mode1_pop (maxCap := workCap.toNat) hm1 hst hpB (Or.inl ⟨rfl, rfl⟩) hb
      have hinv' := jsonCore_mode1_pop_inv hinvFull hst hpB
      have hnext := jsonCore_plain_step hinvFull hwbLen hrunEq hstep hd
        (Nat.lt_succ_of_le hgeP) hinv' (jsonStackMem_pop (hst ▸ hstkMem)) hmCur
      rw [hspSub, hposAdd]; simpa [hst, jsonMode_vals] using hnext
    · have hspSub : BitVec.ofNat 64 st.stk.length - 1#64 = BitVec.ofNat 64 rest.length := by
        rw [hst, List.length_cons]; exact bv64_sub1_ofNat (by omega)
          (by rw [hst] at hspLt64; simp at hspLt64; omega)
      have hstep := jsonStep_mode1_pop (maxCap := workCap.toNat) hm1 hst hpB (Or.inr ⟨rfl, rfl⟩) hb
      have hinv' := jsonCore_mode1_pop_inv hinvFull hst hpB
      have hnext := jsonCore_plain_step hinvFull hwbLen hrunEq hstep hd
        (Nat.lt_succ_of_le hgeP) hinv' (jsonStackMem_pop (hst ▸ hstkMem)) hmCur
      rw [hspSub, hposAdd]; simpa [hst, jsonMode_vals] using hnext
  | false =>
    rcases hcas.2 rfl with ⟨hc, hne, hb44⟩
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hstep := jsonStep_mode1_comma (maxCap := workCap.toNat) hm1 hst hpB
        (Or.inl ⟨rfl, rfl, rfl⟩) hne hb44
      have hinv' := jsonCore_mode1_comma_inv hinvFull (Or.inl rfl) hpB
      have hnext := jsonCore_plain_step hinvFull hwbLen hrunEq hstep hd
        (Nat.lt_succ_of_le hgeP) hinv' hstkMem hmCur
      rw [hposAdd]; simpa [jsonMode_vals] using hnext
    · have hstep := jsonStep_mode1_comma (maxCap := workCap.toNat) hm1 hst hpB
        (Or.inr ⟨rfl, rfl, rfl⟩) hne hb44
      have hinv' := jsonCore_mode1_comma_inv hinvFull (Or.inr (Or.inr rfl)) hpB
      have hnext := jsonCore_plain_step hinvFull hwbLen hrunEq hstep hd
        (Nat.lt_succ_of_le hgeP) hinv' hstkMem hmCur
      rw [hposAdd]; simpa [jsonMode_vals] using hnext

private theorem jsonCore_mode1_frm_cases {frm : UInt8} {rest : List UInt8} {st : JsonScanSt}
    {wbCur : List UInt8} (hst : st.stk = frm :: rest)
    (hfs : ∀ f ∈ st.stk, f = jsonFrmArr ∨ f = jsonFrmObj)
    (hfrmEq : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
      ((wbCur.drop (BitVec.ofNat 64 st.stk.length - 1#64).toNat).take 1))) =
      BitVec.ofNat 64 frm.toNat) :
    (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
        ((wbCur.drop (BitVec.ofNat 64 st.stk.length - 1#64).toNat).take 1))) = 0#64 →
      frm = jsonFrmArr) ∧
    (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
        ((wbCur.drop (BitVec.ofNat 64 st.stk.length - 1#64).toNat).take 1))) ≠ 0#64 →
      frm = jsonFrmObj) := by
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hf0 : BitVec.ofNat 64 frm.toNat = 0#64 := hfrmEq ▸ hc
    have htn := congrArg BitVec.toNat hf0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans frm.toNat_lt (by decide))] at htn
    exact UInt8.toNat_inj.mp htn
  · rcases hfs frm (by simp [hst]) with rfl | rfl
    · refine absurd ?_ hc; rw [hfrmEq]; simp [jsonMode_vals]
    · rfl

private theorem jsonCore_mode2_fin {workCap srcLen srcPtr workPtr : BitVec 64}
    {src wb : List UInt8} {R' : Mem 64 → Prop} {st : JsonScanSt} {wbCur : List UInt8}
    {m : Mem 64} {p2 : Nat}
    (hinv : JsonCoreInv workCap.toNat (src.take srcLen.toNat) st)
    (hstk : JsonStackMem st.stk wbCur) (hwbLen : wbCur.length = wb.length)
    (hrunEq : jsonRun workCap.toNat (src.take srcLen.toNat)
        ((src.take srcLen.toNat).length - st.pos + 2) st =
      jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
    (hm2 : st.mode = jsonModeObjKey)
    (hx : jsonScanStringAt (src.take srcLen.toNat) (jsonSkipWsAt (src.take srcLen.toNat) st.pos) =
      some p2)
    (hp3B : jsonSkipWsAt (src.take srcLen.toNat) p2 < (src.take srcLen.toNat).length)
    (hb58 : (src.take srcLen.toNat)[jsonSkipWsAt (src.take srcLen.toNat) p2]'hp3B = 0x3a)
    (hlt64 : srcLen.toNat < 2 ^ 64 - 1) (hlen : (src.take srcLen.toNat).length = srcLen.toNat)
    (hmCur : (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ R') m) :
    JsonCoreNext3 workCap srcLen srcPtr workPtr src wb R' st
      (BitVec.ofNat 64 (jsonSkipWsAt (src.take srcLen.toNat) p2) + 1#64, 0#64,
       BitVec.ofNat 64 st.stk.length, ()) m := by
  have ⟨hp2gt, hp2le⟩ := jsonScanStringAt_gt hx
  have hp3ge := jsonSkipWsAt_ge (src.take srcLen.toNat) p2
  have hp3lt64 : jsonSkipWsAt (src.take srcLen.toNat) p2 < 2 ^ 64 - 1 := by omega
  let st' : JsonScanSt :=
    ⟨jsonSkipWsAt (src.take srcLen.toNat) p2 + 1, jsonModeVal, st.stk,
     st.valCount, st.maxDepth, st.rootKind, st.done⟩
  have hstep : jsonStep workCap.toNat (src.take srcLen.toNat) st = some st' := by
    unfold jsonStep; rw [hm2]; simp only [jsonMode_vals]
    have h10 : ((2 : Nat) == 0) = false := by decide
    have h11 : ((2 : Nat) == 1) = false := by decide
    dsimp only [st']
    simp only [h10, h11, Bool.false_eq_true, ↓reduceIte, hx, dite_eq_left hp3B, hb58, BEq.refl,
      jsonMode_vals]
  have hgt : st.pos < st'.pos := by
    have := jsonSkipWsAt_ge (src.take srcLen.toNat) st.pos; dsimp [st']; omega
  have hinv' := jsonCore_mode2_step_inv hinv hp3B hgt
  have hnext := jsonCore_plain_step hinv hwbLen hrunEq hstep hinv.1 hgt hinv' hstk hmCur
  rw [bv64_add_ofNat (n := jsonSkipWsAt (src.take srcLen.toNat) p2) (k := 1) (by omega)]
  simpa [st', jsonMode_vals] using hnext

private abbrev JsonMode1Post (srcPtr workPtr outPtr writeStats : BitVec 64)
    (src wbCur outBs : List UInt8) (R : Mem 64 → Prop) (st : JsonScanSt)
    (m m' : Mem 64) : Prop :=
  (writeStats = 0#64 → m' = m) ∧
  (writeStats ≠ 0#64 → ∃ outBs', outBs'.length = outBs.length ∧
    outBs'.take 24 = bytesOf (t := i64)
      [BitVec.ofNat 64 st.valCount, BitVec.ofNat 64 st.maxDepth, BitVec.ofNat 64 st.rootKind] ∧
    (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ bytes outPtr outBs' ⋆ R) m')

private theorem bv64_add1 {n : Nat} (h : n < 2 ^ 64 - 1) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) :=
  bv64_add_ofNat (by omega)

private theorem jsonCore_ld1_le {n : Nat} (p : Nat) (hlt : p < 2 ^ 64 - 1) (hle : p + 1 ≤ n) :
    (BitVec.ofNat 64 p).toNat + 1 ≤ n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hle

private theorem jsonCore_mode1_frm_ctx {wb wbCur : List UInt8}
    {st : JsonScanSt} {frm : UInt8} {rest : List UInt8}
    (hstkEq : st.stk = frm :: rest) (hstkMem : JsonStackMem st.stk wbCur)
    (hfs : ∀ f ∈ st.stk, f = jsonFrmArr ∨ f = jsonFrmObj)
    (hwbFit : wb.length ≤ 2 ^ 64) (hwbLen : wbCur.length = wb.length)
    (hspLt64 : st.stk.length < 2 ^ 64 - 1) :
    (BitVec.ofNat 64 st.stk.length - 1#64).toNat + 1 ≤ wbCur.length ∧
    ((BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
        ((wbCur.drop (BitVec.ofNat 64 st.stk.length - 1#64).toNat).take 1))) = 0#64 →
      frm = jsonFrmArr) ∧
     (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
        ((wbCur.drop (BitVec.ofNat 64 st.stk.length - 1#64).toNat).take 1))) ≠ 0#64 →
      frm = jsonFrmObj)) := by
  have ⟨hwbTop, hwbAt⟩ := jsonStackMem_top (hstkEq ▸ hstkMem)
  have hspSub : BitVec.ofNat 64 st.stk.length - 1#64 = BitVec.ofNat 64 rest.length := by
    rw [hstkEq, List.length_cons]
    exact bv64_sub1_ofNat (by omega) (by rw [hstkEq] at hspLt64; simp at hspLt64; omega)
  have hwb_ld : (BitVec.ofNat 64 st.stk.length - 1#64).toNat + 1 ≤ wbCur.length := by
    rw [hspSub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hfrmEq : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
      ((wbCur.drop (BitVec.ofNat 64 st.stk.length - 1#64).toNat).take 1))) =
      BitVec.ofNat 64 frm.toNat := by
    rw [hspSub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact (u8_load_eq_iff wbCur rest.length hwbTop frm.toNat frm.toNat_lt).mpr
      (by simpa using hwbAt)
  exact ⟨hwb_ld, jsonCore_mode1_frm_cases hstkEq hfs hfrmEq⟩

private theorem jsonCore_openPush_prep {workCap : BitVec 64} {wb wbCur : List UInt8}
    {st : JsonScanSt} (hcap : workCap.toNat ≤ wb.length) (hwbFit : wb.length ≤ 2 ^ 64)
    (hwbLen : wbCur.length = wb.length)
    (hspLt64 : st.stk.length < 2 ^ 64 - 1) (hc : ¬workCap ≤ BitVec.ofNat 64 st.stk.length) :
    st.stk.length < workCap.toNat ∧ st.stk.length < wbCur.length ∧ wbCur.length ≤ 2 ^ 64 ∧
    (BitVec.ofNat 64 st.stk.length).toNat + 1 ≤ wbCur.length := by
  have hltCap := jsonCap_lt_of_not_le (by omega) hc
  have hltWb : st.stk.length < wbCur.length := by omega
  have hwbFit' : wbCur.length ≤ 2 ^ 64 := by omega
  exact ⟨hltCap, hltWb, hwbFit', jsonCore_ld1_le st.stk.length hspLt64 hltWb⟩

private theorem jsonCore_atom_bounds {src : List UInt8} {srcLen p2 : Nat} {st : JsonScanSt}
    (hbsLen : (src.take srcLen).length = srcLen) (hltMax : srcLen < 2 ^ 64 - 1)
    (hx : jsonScanAtomPos (src.take srcLen) (jsonSkipWsAt (src.take srcLen) st.pos) = some p2) :
    st.pos ≤ jsonSkipWsAt (src.take srcLen) st.pos ∧
    jsonSkipWsAt (src.take srcLen) st.pos < p2 ∧ p2 ≤ (src.take srcLen).length ∧
    p2 ≤ srcLen ∧ p2 < 2 ^ 64 - 1 := by
  have hpGe := jsonSkipWsAt_ge (src.take srcLen) st.pos
  have ⟨hp2gt, hp2le⟩ := jsonScanAtomPos_gt hx
  have hp2leLen : p2 ≤ srcLen := by rwa [hbsLen] at hp2le
  exact ⟨hpGe, hp2gt, hp2le, hp2leLen, by omega⟩

private theorem jsonCore_mode2_some_ctx {bs : List UInt8} {len p p2 : Nat}
    (hbsLen : bs.length = len) (hltMax : len < 2 ^ 64 - 1)
    (hx : jsonScanStringAt bs p = some p2) :
    p2 ≤ len ∧ p2 < 2 ^ 64 - 1 ∧ jsonSkipWsAt bs p2 < 2 ^ 64 - 1 ∧
    (jsonOptPosVal (some p2)).toNat = p2 := by
  have ⟨_, hp2le⟩ := jsonScanStringAt_gt hx
  have hp2leLen : p2 ≤ len := by rwa [hbsLen] at hp2le
  have hp2lt64 : p2 < 2 ^ 64 - 1 := by omega
  have hp3le := jsonSkipWsAt_le bs p2 hp2le
  have hp3lt64 : jsonSkipWsAt bs p2 < 2 ^ 64 - 1 := by rw [hbsLen] at hp3le; omega
  exact ⟨hp2leLen, hp2lt64, hp3lt64, optPos_toNat hp2lt64⟩

private theorem jsonCore_mode1_cons_eof_ctx
    {workCap srcLen srcPtr workPtr outPtr writeStats : BitVec 64}
    {src wb outBs wbCur : List UInt8} {R R' : Mem 64 → Prop} {Q : Post [i64]}
    {st : JsonScanSt} {m : Mem 64}
    (hctx : JsonCoreCtx workCap srcLen srcPtr workPtr outPtr writeStats src wb outBs R R' Q)
    (hmodes : st.mode = jsonModeVal ∨ st.mode = jsonModeAfter ∨ st.mode = jsonModeObjKey)
    (hmEq : BitVec.ofNat 64 st.mode = 1#64) (hspNe : BitVec.ofNat 64 st.stk.length ≠ 0#64)
    (hle : srcLen ≤ BitVec.ofNat 64 (jsonSkipWsAt (src.take srcLen.toNat) st.pos))
    (hposLeLen : st.pos ≤ srcLen.toNat) (hwbLen : wbCur.length = wb.length)
    (hrunEq : jsonRun workCap.toNat (src.take srcLen.toNat)
        ((src.take srcLen.toNat).length - st.pos + 2) st =
      jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
    (hmCur : (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ R') m) : Q (0#64, ()) m := by
  have hm1 := stMode_eq_1 hmodes hmEq
  have hne : st.stk ≠ [] := fun he => hspNe (by simp [he])
  obtain ⟨frm, rest, hstkEq⟩ := List.exists_cons_of_ne_nil hne
  have hn2 := jsonGeLen_of_le hctx.hlen hctx.hltMax hposLeLen hle
  exact jsonCore_fail (jsonStep_mode1_cons_eof hm1 hstkEq hn2) hrunEq hwbLen hmCur hctx.hFail

private theorem jsonCore_mode2_fail_str {workCap : Nat} {bs : List UInt8} {st : JsonScanSt}
    (hm2 : st.mode = jsonModeObjKey)
    (hx : jsonScanStringAt bs (jsonSkipWsAt bs st.pos) = none) :
    jsonStep workCap bs st = none := by
  unfold jsonStep; rw [hm2]; simp only [jsonMode_vals]
  simp only [show ((2 : Nat) == 0) = false from by decide,
    show ((2 : Nat) == 1) = false from by decide, Bool.false_eq_true, ↓reduceIte, hx]

private theorem jsonCore_mode2_fail_eof {workCap : Nat} {bs : List UInt8} {st : JsonScanSt}
    {p2 : Nat} (hm2 : st.mode = jsonModeObjKey)
    (hx : jsonScanStringAt bs (jsonSkipWsAt bs st.pos) = some p2)
    (hn3 : ¬jsonSkipWsAt bs p2 < bs.length) :
    jsonStep workCap bs st = none := by
  unfold jsonStep; rw [hm2]; simp only [jsonMode_vals]
  simp only [show ((2 : Nat) == 0) = false from by decide,
    show ((2 : Nat) == 1) = false from by decide, Bool.false_eq_true, ↓reduceIte, hx, hn3,
    ↓reduceDIte]

private theorem jsonCore_mode2_fail_colon {workCap : Nat} {bs : List UInt8} {st : JsonScanSt}
    {p2 : Nat} (hm2 : st.mode = jsonModeObjKey)
    (hx : jsonScanStringAt bs (jsonSkipWsAt bs st.pos) = some p2)
    (hp3B : jsonSkipWsAt bs p2 < bs.length)
    (hne : bs[jsonSkipWsAt bs p2]'hp3B ≠ 0x3a) :
    jsonStep workCap bs st = none := by
  unfold jsonStep; rw [hm2]; simp only [jsonMode_vals]
  simp only [show ((2 : Nat) == 0) = false from by decide,
    show ((2 : Nat) == 1) = false from by decide, Bool.false_eq_true, ↓reduceIte, hx,
    dite_eq_left hp3B, beq_false_of_ne hne]

private theorem jsonCore_mode2_eof_fin
    {workCap srcLen srcPtr workPtr outPtr writeStats : BitVec 64}
    {src wb outBs wbCur : List UInt8} {R R' : Mem 64 → Prop} {Q : Post [i64]}
    {st : JsonScanSt} {m : Mem 64} {p2 : Nat}
    (hctx : JsonCoreCtx workCap srcLen srcPtr workPtr outPtr writeStats src wb outBs R R' Q)
    (hm2 : st.mode = jsonModeObjKey)
    (hx : jsonScanStringAt (src.take srcLen.toNat) (jsonSkipWsAt (src.take srcLen.toNat) st.pos) =
      some p2)
    (hp2leLen : p2 ≤ srcLen.toNat)
    (hc : srcLen ≤ BitVec.ofNat 64 (jsonSkipWsAt (src.take srcLen.toNat) p2))
    (hwbLen : wbCur.length = wb.length)
    (hrunEq : jsonRun workCap.toNat (src.take srcLen.toNat)
        ((src.take srcLen.toNat).length - st.pos + 2) st =
      jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
    (hmCur : (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ R') m) : Q (0#64, ()) m :=
  jsonCore_fail (jsonCore_mode2_fail_eof hm2 hx (jsonGeLen_of_le hctx.hlen hctx.hltMax hp2leLen hc))
    hrunEq hwbLen hmCur hctx.hFail

private theorem jsonCore_mode0_hp1 {src : List UInt8} {srcLen : BitVec 64} {st : JsonScanSt}
    (hbsLen : (src.take srcLen.toNat).length = srcLen.toNat) (hltMax : srcLen.toNat < 2 ^ 64 - 1)
    (hpB : jsonSkipWsAt (src.take srcLen.toNat) st.pos < (src.take srcLen.toNat).length)
    (hpLt64 : jsonSkipWsAt (src.take srcLen.toNat) st.pos < 2 ^ 64 - 1) :
    (BitVec.ofNat 64 (jsonSkipWsAt (src.take srcLen.toNat) st.pos) + 1#64 = BitVec.ofNat 64
      (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1)) ∧
    jsonSkipWsAt (src.take srcLen.toNat) (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1) <
      2 ^ 64 - 1 := by
  have hp2le := jsonSkipWsAt_le (src.take srcLen.toNat)
    (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1) hpB
  rw [hbsLen] at hp2le
  exact ⟨bv64_add_ofNat (by omega), by omega⟩

private theorem jsonCore_mode1_cons_hdr {st : JsonScanSt}
    (hmodes : st.mode = jsonModeVal ∨ st.mode = jsonModeAfter ∨ st.mode = jsonModeObjKey)
    (hmEq1 : BitVec.ofNat 64 st.mode = 1#64) (hspNe : BitVec.ofNat 64 st.stk.length ≠ 0#64) :
    ∃ frm rest, st.mode = jsonModeAfter ∧ st.stk = frm :: rest := by
  have hne : st.stk ≠ [] := fun he => hspNe (by simp [he])
  obtain ⟨frm, rest, h⟩ := List.exists_cons_of_ne_nil hne
  exact ⟨frm, rest, stMode_eq_1 hmodes hmEq1, h⟩

private theorem jsonCore_mode1_bad_fin
    {workCap srcLen srcPtr workPtr outPtr writeStats : BitVec 64}
    {src wb outBs wbCur : List UInt8} {R R' : Mem 64 → Prop} {Q : Post [i64]}
    {st : JsonScanSt} {m : Mem 64} {frm : UInt8} {rest : List UInt8}
    (hctx : JsonCoreCtx workCap srcLen srcPtr workPtr outPtr writeStats src wb outBs R R' Q)
    (hm1 : st.mode = jsonModeAfter) (hst : st.stk = frm :: rest)
    (hpB : jsonSkipWsAt (src.take srcLen.toNat) st.pos < (src.take srcLen.toNat).length)
    (cClose : UInt8)
    (hfrm : (frm = jsonFrmArr ∧ cClose = 0x5d) ∨ (frm = jsonFrmObj ∧ cClose = 0x7d))
    (hne1 : (src.take srcLen.toNat)[jsonSkipWsAt (src.take srcLen.toNat) st.pos]'hpB ≠ cClose)
    (hne2 : (src.take srcLen.toNat)[jsonSkipWsAt (src.take srcLen.toNat) st.pos]'hpB ≠ 0x2c)
    (hwbLen : wbCur.length = wb.length)
    (hrunEq : jsonRun workCap.toNat (src.take srcLen.toNat)
        ((src.take srcLen.toNat).length - st.pos + 2) st =
      jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
    (hmCur : (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ R') m) : Q (0#64, ()) m :=
  jsonCore_fail (jsonStep_mode1_bad hm1 hst hpB hfrm hne1 hne2) hrunEq hwbLen hmCur hctx.hFail

private theorem jsonCore_u8_ld_bv {src : List UInt8} {srcLen : BitVec 64} {idx : Nat}
    {hpB : idx < (src.take srcLen.toNat).length} {hpS : idx < src.length}
    (hbEq : (src.take srcLen.toNat)[idx]'hpB = src[idx]'hpS) :
    BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop idx).take 1))) =
      BitVec.ofNat 64 ((src.take srcLen.toNat)[idx]'hpB).toNat := by
  rw [hbEq]
  exact bv64_eq_ofNat (Nat.lt_trans (src[idx]'hpS).toNat_lt (by decide)) (u8_load_toNat src _ hpS)

private theorem jsonCore_mode2_colon_fail
    {workCap srcLen srcPtr workPtr outPtr writeStats : BitVec 64}
    {src wb outBs wbCur : List UInt8} {R R' : Mem 64 → Prop} {Q : Post [i64]}
    {st : JsonScanSt} {m : Mem 64} {p2 : Nat}
    (hctx : JsonCoreCtx workCap srcLen srcPtr workPtr outPtr writeStats src wb outBs R R' Q)
    (hm2 : st.mode = jsonModeObjKey)
    (hx : jsonScanStringAt (src.take srcLen.toNat) (jsonSkipWsAt (src.take srcLen.toNat) st.pos) =
      some p2)
    (hp2leLen : p2 ≤ srcLen.toNat)
    (hnle : ¬ srcLen ≤ BitVec.ofNat 64 (jsonSkipWsAt (src.take srcLen.toNat) p2))
    (hneBv : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
      ((src.drop (jsonSkipWsAt (src.take srcLen.toNat) p2)).take 1))) ≠
      BitVec.ofNat 64 (0x3a : UInt8).toNat)
    (hwbLen : wbCur.length = wb.length)
    (hrunEq : jsonRun workCap.toNat (src.take srcLen.toNat)
        ((src.take srcLen.toNat).length - st.pos + 2) st =
      jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
    (hmCur : (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ R') m) : Q (0#64, ()) m :=
  have hp3 := jsonLtLen_of_not_le hctx.hlen hctx.hltMax hp2leLen hnle
  jsonCore_fail (jsonCore_mode2_fail_colon hm2 hx hp3.2.1
    (jsonU8_ne_of_bv (k := 0x3a) (u8_load_eq_of rfl hctx.hlen hp3.1) hneBv))
    hrunEq hwbLen hmCur hctx.hFail

private theorem jsonCore_mode2_colon_fin
    {workCap srcLen srcPtr workPtr outPtr writeStats : BitVec 64}
    {src wb outBs wbCur : List UInt8} {R R' : Mem 64 → Prop} {Q : Post [i64]}
    {st : JsonScanSt} {m : Mem 64} {p2 : Nat}
    (hctx : JsonCoreCtx workCap srcLen srcPtr workPtr outPtr writeStats src wb outBs R R' Q)
    (hinv : JsonCoreInv workCap.toNat (src.take srcLen.toNat) st)
    (hstkMem : JsonStackMem st.stk wbCur) (hwbLen : wbCur.length = wb.length)
    (hrunEq : jsonRun workCap.toNat (src.take srcLen.toNat)
        ((src.take srcLen.toNat).length - st.pos + 2) st =
      jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
    (hm2 : st.mode = jsonModeObjKey)
    (hx : jsonScanStringAt (src.take srcLen.toNat) (jsonSkipWsAt (src.take srcLen.toNat) st.pos) =
      some p2)
    (hp2leLen : p2 ≤ srcLen.toNat)
    (hnle : ¬ srcLen ≤ BitVec.ofNat 64 (jsonSkipWsAt (src.take srcLen.toNat) p2))
    (heqBv : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
      ((src.drop (jsonSkipWsAt (src.take srcLen.toNat) p2)).take 1))) =
      BitVec.ofNat 64 (0x3a : UInt8).toNat)
    (hmCur : (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ R') m) :
    JsonCoreNext3 workCap srcLen srcPtr workPtr src wb R' st
      (BitVec.ofNat 64 (jsonSkipWsAt (src.take srcLen.toNat) p2) + 1#64, 0#64,
       BitVec.ofNat 64 st.stk.length, ()) m :=
  have hp3 := jsonLtLen_of_not_le hctx.hlen hctx.hltMax hp2leLen hnle
  jsonCore_mode2_fin hinv hstkMem hwbLen hrunEq hm2 hx hp3.2.1
    (jsonU8_eq_of_bv (k := 0x3a) (u8_load_eq_of rfl hctx.hlen hp3.1) heqBv)
    hctx.hltMax hctx.hbsLen hmCur

private theorem jsonCore_openContainer_wp {Γ : Env}
    (hSkipWs : Γ.Has "json_skip_ws" jsonSkipWsSpec)
    (hNextRk : Γ.Has "json_next_rk" jsonNextRkSpec)
    (hMax : Γ.Has "json_max_u64" jsonMaxU64Spec)
    {workCap srcLen srcPtr workPtr outPtr writeStats : BitVec 64}
    {src wb outBs wbCur : List UInt8} {R R' : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {st : JsonScanSt} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64, i64]}
    (isObj : Bool)
    (hctx : JsonCoreCtx workCap srcLen srcPtr workPtr outPtr writeStats src wb outBs R R' Q)
    (hinv : JsonCoreInv workCap.toNat (src.take srcLen.toNat) st)
    (hstkMem : JsonStackMem st.stk wbCur) (hwbLen : wbCur.length = wb.length)
    (hrunEq : jsonRun workCap.toNat (src.take srcLen.toNat)
        ((src.take srcLen.toNat).length - st.pos + 2) st =
      jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
    (hcap : workCap.toNat ≤ wb.length) (hwbFit : wb.length ≤ 2 ^ 64)
    (hm0 : st.mode = jsonModeVal)
    (hpLt : jsonSkipWsAt (src.take srcLen.toNat) st.pos < srcLen.toNat)
    (hpB : jsonSkipWsAt (src.take srcLen.toNat) st.pos < (src.take srcLen.toNat).length)
    (hbOpen : (src.take srcLen.toNat)[jsonSkipWsAt (src.take srcLen.toNat) st.pos]'hpB =
      if isObj then 0x7b else 0x5b)
    (hp1Bv : BitVec.ofNat 64 (jsonSkipWsAt (src.take srcLen.toNat) st.pos) + 1#64 =
      BitVec.ofNat 64 (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1))
    (hp2lt64 : jsonSkipWsAt (src.take srcLen.toNat)
        (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1) < 2 ^ 64 - 1)
    (hspLt64 : st.stk.length < 2 ^ 64 - 1) (hvcLt64 : st.valCount < 2 ^ 64 - 1)
    (hmdLt64 : st.maxDepth < 2 ^ 64 - 1) (hmCur : (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ R') m)
    (hJ : ∀ xs m', JsonCoreNext workCap srcLen srcPtr workPtr src wb R' st.pos
        (jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat)) xs m' → J xs m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64]) (bs := [i64]) "json_skip_ws"
        (Arg.var srcPtr, Arg.var srcLen,
         Arg.var (BitVec.ofNat 64 (jsonSkipWsAt (src.take srcLen.toNat) st.pos) + 1#64), ())
        fun p =>
        .let_ ⟨OpCode.cmp CmpOp.uge i64 .bool (by decide), (Arg.var p.fst, Arg.var srcLen, ())⟩
          fun p_1 =>
          .jnz (Arg.var p_1.fst)
            (.let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p => .ret (Arg.var p.fst, ()))
            (.group (sig := [[i64, i64, i64, i64, i64, i64]]) (fun _Js => Blocks.cons
                (fun p => .jump J (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
                  Arg.var p.snd.snd.snd.fst, Arg.var p.snd.snd.snd.snd.fst,
                  Arg.var p.snd.snd.snd.snd.snd.fst, ()))
                Blocks.nil)
              fun Js =>
              .let_ ⟨OpCode.add i64, (Arg.var srcPtr, Arg.var p.fst, ())⟩ fun p_2 =>
              .load (Ty.bits 8) (Arg.var p_2.fst) fun ld =>
              .let_ ⟨OpCode.zext 8 64, (Arg.var ld, ())⟩ fun p_3 =>
              .let_ ⟨OpCode.sext 32 64, (Arg.imm (if isObj then 125 else 93), ())⟩ fun p_4 =>
              .let_ ⟨OpCode.cmp CmpOp.eq i64 .bool (by decide),
                (Arg.var p_3.fst, Arg.var p_4.fst, ())⟩ fun p_5 =>
              .jnz (Arg.var p_5.fst)
                (.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p_6 =>
                .let_ ⟨OpCode.add i64, (Arg.var (BitVec.ofNat 64 st.valCount), Arg.var p_6.fst, ())⟩
                  fun p_7 =>
                .let_ ⟨OpCode.sext 32 64, (Arg.imm (if isObj then 6 else 5), ())⟩ fun p_8 =>
                .call (as := [i64, i64]) (bs := [i64]) "json_next_rk"
                  (Arg.var (BitVec.ofNat 64 st.rootKind), Arg.var p_8.fst, ()) fun p_9 =>
                .let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p_10 =>
                .let_ ⟨OpCode.add i64,
                  (Arg.var (BitVec.ofNat 64 st.stk.length), Arg.var p_10.fst, ())⟩ fun p_11 =>
                .call (as := [i64, i64]) (bs := [i64]) "json_max_u64"
                  (Arg.var (BitVec.ofNat 64 st.maxDepth), Arg.var p_11.fst, ()) fun p_12 =>
                .let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p_13 =>
                .let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.var p_13.fst, ())⟩ fun p =>
                .let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p_14 =>
                .jump Js.fst (Arg.var p.fst, Arg.var p_14.fst,
                  Arg.var (BitVec.ofNat 64 st.stk.length), Arg.var p_7.fst,
                  Arg.var p_12.fst, Arg.var p_9.fst, ()))
                (.let_ ⟨OpCode.cmp CmpOp.uge i64 .bool (by decide),
                  (Arg.var (BitVec.ofNat 64 st.stk.length), Arg.var workCap, ())⟩ fun p_6 =>
                .jnz (Arg.var p_6.fst)
                  (.let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p => .ret (Arg.var p.fst, ()))
                  (.let_ ⟨OpCode.add i64,
                    (Arg.var workPtr, Arg.var (BitVec.ofNat 64 st.stk.length), ())⟩ fun p_7 =>
                  .let_ ⟨OpCode.trunc 32 8, (Arg.imm (if isObj then 1 else 0), ())⟩ fun p_8 =>
                  .store (Arg.var p_8.fst) (Arg.var p_7.fst)
                    (.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p_9 =>
                    .let_ ⟨OpCode.add i64,
                      (Arg.var (BitVec.ofNat 64 st.stk.length), Arg.var p_9.fst, ())⟩ fun p_10 =>
                    .let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p_11 =>
                    .let_ ⟨OpCode.add i64,
                      (Arg.var (BitVec.ofNat 64 st.valCount), Arg.var p_11.fst, ())⟩ fun p_12 =>
                    .let_ ⟨OpCode.sext 32 64, (Arg.imm (if isObj then 6 else 5), ())⟩ fun p_13 =>
                    .call (as := [i64, i64]) (bs := [i64]) "json_next_rk"
                      (Arg.var (BitVec.ofNat 64 st.rootKind), Arg.var p_13.fst, ()) fun p_14 =>
                    .call (as := [i64, i64]) (bs := [i64]) "json_max_u64"
                      (Arg.var (BitVec.ofNat 64 st.maxDepth), Arg.var p_10.fst, ()) fun p_15 =>
                    .let_ ⟨OpCode.sext 32 64, (Arg.imm (if isObj then 2 else 0), ())⟩ fun p_16 =>
                    .jump Js.fst (Arg.var p.fst, Arg.var p_16.fst, Arg.var p_10.fst,
                      Arg.var p_12.fst, Arg.var p_15.fst, Arg.var p_14.fst, ())))))) m := by
  have hlen := hctx.hlen; have hltMax := hctx.hltMax; have hsFit := hctx.hsFit
  have hrk6 := hinv.2.2.2.2.2.2.2.1
  cases isObj
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbOpen ⊢
    sym =>
      fcall hSkipWs
      · tactic =>
        rw [hp1Bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        sym =>
          fsteps_nogrp
          · tactic =>
            have hn2 := jsonGeLen_of_le hlen hltMax hpLt hc
            exact jsonCore_fail (jsonStep_mode0_open_eof hm0 hpB hbOpen
              (Or.inr ⟨by decide, rfl⟩) hn2) hrunEq hwbLen hmCur hctx.hFail
          · tactic =>
            obtain ⟨hp2Lt, hp2B, hp2S, _⟩ := jsonLtLen_of_not_le hlen hltMax hpLt hc
            have hb2Eq := u8_load_eq_of rfl hlen hp2Lt
            have hp2S_ld := jsonCore_ld1_le _ hp2lt64 hp2S
            sym =>
              fsteps_nogrp; tactic =>
                refine wp_join_group (JsonCoreNext workCap srcLen srcPtr workPtr src wb R' st.pos
                  (jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))) ?_ ?_
                · rintro _ ⟨p', mo', s', v', d', r', ⟨⟩⟩ m' h
                  sym => fsteps; tactic => exact h
                · intro _ hJ
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                      have hb93 := jsonU8_eq_of_bv (k := 0x5d) hb2Eq hc
                      have hnext := jsonCore_openEmpty_next hinv hstkMem hwbLen hrunEq hm0 hpB
                        hbOpen hp2B hb93 (Or.inr ⟨by decide, rfl, rfl, rfl⟩) hmCur
                      sym =>
                        fcall hNextRk; fsteps_nogrp; fcall hMax; fsteps_nogrp; tactic =>
                          rw [bv64_nextRk_eq hrk6 (by decide),
                            bv64_add1 (n := st.stk.length) (by omega),
                            bv64_add1 (n := st.valCount) (by omega),
                            bv64_add1 (n := jsonSkipWsAt (src.take srcLen.toNat)
                              (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1)) (by omega),
                            bv64_max_eq (by omega) (by omega)]
                          simpa [jsonMode_vals] using hnext
                    · tactic =>
                      have hne93 := jsonU8_ne_of_bv (k := 0x5d) hb2Eq (by assumption)
                      exact jsonCore_openCapFail hrunEq hwbLen hm0 hpB hbOpen hp2B hne93
                        (Or.inr ⟨by decide, rfl, rfl⟩) (jsonCap_ge_of_le (by omega) hc)
                        hmCur hctx.hFail
                    · tactic =>
                      have hne93 := jsonU8_ne_of_bv (k := 0x5d) hb2Eq (by assumption)
                      obtain ⟨hltCap, hltWb, hwbFit', hwb_ld⟩ :=
                        jsonCore_openPush_prep hcap hwbFit hwbLen hspLt64 hc
                      sym =>
                        fsteps_nogrp; fcall hNextRk; fsteps_nogrp; fcall hMax; fsteps_nogrp
                        tactic =>
                          rename_i m' wb' hwb' _ hm'
                          rw [show Int.toBytes 1 (0#8).toInt = [0] from by decide] at hwb'
                          have hnext := jsonCore_openPush_next (m := m') hinv hstkMem hwbLen
                            hrunEq hm0 hpB hbOpen hp2B hne93
                            (Or.inr ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩) hltCap hltWb hwb'
                            (by framecalc using hm')
                          rw [bv64_nextRk_eq hrk6 (by decide),
                            bv64_add1 (n := st.stk.length) (by omega),
                            bv64_add1 (n := st.valCount) (by omega),
                            bv64_max_eq (by omega) (by omega)]
                          simpa [jsonMode_vals] using hnext
      all_goals tactic => first | exact hlen | exact hsFit |
        (rw [hp1Bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hpLt)
  · simp only [↓reduceIte] at hbOpen ⊢
    sym =>
      fcall hSkipWs
      · tactic =>
        rw [hp1Bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        sym =>
          fsteps_nogrp
          · tactic =>
            have hn2 := jsonGeLen_of_le hlen hltMax hpLt hc
            exact jsonCore_fail (jsonStep_mode0_open_eof hm0 hpB hbOpen
              (Or.inl rfl) hn2) hrunEq hwbLen hmCur hctx.hFail
          · tactic =>
            obtain ⟨hp2Lt, hp2B, hp2S, _⟩ := jsonLtLen_of_not_le hlen hltMax hpLt hc
            have hb2Eq := u8_load_eq_of rfl hlen hp2Lt
            have hp2S_ld := jsonCore_ld1_le _ hp2lt64 hp2S
            sym =>
              fsteps_nogrp; tactic =>
                refine wp_join_group (JsonCoreNext workCap srcLen srcPtr workPtr src wb R' st.pos
                  (jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))) ?_ ?_
                · rintro _ ⟨p', mo', s', v', d', r', ⟨⟩⟩ m' h
                  sym => fsteps; tactic => exact h
                · intro _ hJ
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                      have hb125 := jsonU8_eq_of_bv (k := 0x7d) hb2Eq hc
                      have hnext := jsonCore_openEmpty_next hinv hstkMem hwbLen hrunEq hm0 hpB
                        hbOpen hp2B hb125 (Or.inl ⟨rfl, rfl, rfl⟩) hmCur
                      sym =>
                        fcall hNextRk; fsteps_nogrp; fcall hMax; fsteps_nogrp; tactic =>
                          rw [bv64_nextRk_eq hrk6 (by decide),
                            bv64_add1 (n := st.stk.length) (by omega),
                            bv64_add1 (n := st.valCount) (by omega),
                            bv64_add1 (n := jsonSkipWsAt (src.take srcLen.toNat)
                              (jsonSkipWsAt (src.take srcLen.toNat) st.pos + 1)) (by omega),
                            bv64_max_eq (by omega) (by omega)]
                          simpa [jsonMode_vals] using hnext
                    · tactic =>
                      have hne125 := jsonU8_ne_of_bv (k := 0x7d) hb2Eq (by assumption)
                      exact jsonCore_openCapFail hrunEq hwbLen hm0 hpB hbOpen hp2B hne125
                        (Or.inl ⟨rfl, rfl⟩) (jsonCap_ge_of_le (by omega) hc) hmCur hctx.hFail
                    · tactic =>
                      have hne125 := jsonU8_ne_of_bv (k := 0x7d) hb2Eq (by assumption)
                      obtain ⟨hltCap, hltWb, hwbFit', hwb_ld⟩ :=
                        jsonCore_openPush_prep hcap hwbFit hwbLen hspLt64 hc
                      sym =>
                        fsteps_nogrp; fcall hNextRk; fsteps_nogrp; fcall hMax; fsteps_nogrp
                        tactic =>
                          rename_i m' wb' hwb' _ hm'
                          rw [show Int.toBytes 1 (1#8).toInt = [1] from by decide] at hwb'
                          have hnext := jsonCore_openPush_next (m := m') hinv hstkMem hwbLen
                            hrunEq hm0 hpB hbOpen hp2B hne125 (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
                            hltCap hltWb hwb' (by framecalc using hm')
                          rw [bv64_nextRk_eq hrk6 (by decide),
                            bv64_add1 (n := st.stk.length) (by omega),
                            bv64_add1 (n := st.valCount) (by omega),
                            bv64_max_eq (by omega) (by omega)]
                          simpa [jsonMode_vals] using hnext
      all_goals tactic => first | exact hlen | exact hsFit |
        (rw [hp1Bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hpLt)

private theorem jsonCore_mode0_atom_wp {Γ : Env}
    (hAtom : Γ.Has "json_scan_atom" jsonScanAtomSpec)
    (hKind : Γ.Has "json_atom_kind" jsonAtomKindSpec)
    (hNextRk : Γ.Has "json_next_rk" jsonNextRkSpec)
    {workCap srcLen srcPtr workPtr outPtr writeStats : BitVec 64}
    {src wb outBs wbCur : List UInt8} {R R' : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {st : JsonScanSt} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64, i64]}
    (hctx : JsonCoreCtx workCap srcLen srcPtr workPtr outPtr writeStats src wb outBs R R' Q)
    (hinv : JsonCoreInv workCap.toNat (src.take srcLen.toNat) st)
    (hstkMem : JsonStackMem st.stk wbCur) (hwbLen : wbCur.length = wb.length)
    (hrunEq : jsonRun workCap.toNat (src.take srcLen.toNat)
        ((src.take srcLen.toNat).length - st.pos + 2) st =
      jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
    (hm0 : st.mode = jsonModeVal)
    (hpLt : jsonSkipWsAt (src.take srcLen.toNat) st.pos < srcLen.toNat)
    (hpB : jsonSkipWsAt (src.take srcLen.toNat) st.pos < (src.take srcLen.toNat).length)
    (hpS : jsonSkipWsAt (src.take srcLen.toNat) st.pos < src.length)
    (hbEq : (src.take srcLen.toNat)[jsonSkipWsAt (src.take srcLen.toNat) st.pos]'hpB =
      src[jsonSkipWsAt (src.take srcLen.toNat) st.pos]'hpS)
    (hne123 : (src.take srcLen.toNat)[jsonSkipWsAt (src.take srcLen.toNat) st.pos]'hpB ≠ 0x7b)
    (hne91 : (src.take srcLen.toNat)[jsonSkipWsAt (src.take srcLen.toNat) st.pos]'hpB ≠ 0x5b)
    (hpLt64 : jsonSkipWsAt (src.take srcLen.toNat) st.pos < 2 ^ 64 - 1)
    (hvcLt64 : st.valCount < 2 ^ 64 - 1)
    (hmCur : (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ R') m)
    (hJ : ∀ xs m', JsonCoreNext workCap srcLen srcPtr workPtr src wb R' st.pos
        (jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat)) xs m' → J xs m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64]) (bs := [i64]) "json_scan_atom"
        (Arg.var srcPtr, Arg.var srcLen,
         Arg.var (BitVec.ofNat 64 (jsonSkipWsAt (src.take srcLen.toNat) st.pos)), ())
        fun p =>
        .let_ ⟨OpCode.cmp CmpOp.eq i64 .bool (by decide),
          (Arg.var p.fst, Arg.imm 18446744073709551615, ())⟩ fun p_1 =>
        .jnz (Arg.var p_1.fst)
          (.let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p => .ret (Arg.var p.fst, ()))
          (.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p_2 =>
          .let_ ⟨OpCode.add i64, (Arg.var (BitVec.ofNat 64 st.valCount), Arg.var p_2.fst, ())⟩
            fun p_3 =>
          .call (as := [i64]) (bs := [i64]) "json_atom_kind"
            (Arg.var (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
              ((src.drop (jsonSkipWsAt (src.take srcLen.toNat) st.pos)).take 1)))), ()) fun p_4 =>
          .call (as := [i64, i64]) (bs := [i64]) "json_next_rk"
            (Arg.var (BitVec.ofNat 64 st.rootKind), Arg.var p_4.fst, ()) fun p_5 =>
          .let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p_6 =>
          .jump J (Arg.var p.fst, Arg.var p_6.fst, Arg.var (BitVec.ofNat 64 st.stk.length),
            Arg.var p_3.fst, Arg.var (BitVec.ofNat 64 st.maxDepth), Arg.var p_5.fst, ()))) m := by
  have hlen := hctx.hlen; have hltMax := hctx.hltMax; have hsFit := hctx.hsFit
  have hrk6 := hinv.2.2.2.2.2.2.2.1
  have hstepEq := jsonStep_atom_eq (maxCap := workCap.toNat) hm0 hpB hne123 hne91
  have hmMod : jsonSkipWsAt (src.take srcLen.toNat) st.pos % 2 ^ 64 =
      jsonSkipWsAt (src.take srcLen.toNat) st.pos := Nat.mod_eq_of_lt (by omega)
  sym =>
    fcall hAtom
    · fsteps_nogrp
      · tactic =>
        rw [hmMod] at hc
        cases hx : jsonScanAtomPos (src.take srcLen.toNat)
            (jsonSkipWsAt (src.take srcLen.toNat) st.pos) with
        | none =>
          rw [hx] at hstepEq
          exact jsonCore_fail hstepEq hrunEq hwbLen hmCur hctx.hFail
        | some p2 =>
          have ⟨_, hp2le⟩ := jsonScanAtomPos_gt hx
          rw [hctx.hbsLen] at hp2le; rw [hx] at hc
          exact absurd hc (optPos_ne_err (by omega))
      · tactic =>
        rw [hmMod] at hc
        cases hx : jsonScanAtomPos (src.take srcLen.toNat)
            (jsonSkipWsAt (src.take srcLen.toNat) st.pos) with
        | none => rw [hx] at hc; exact absurd rfl hc
        | some p2 =>
          obtain ⟨_, _, hp2le, _, hp2lt64⟩ := jsonCore_atom_bounds hctx.hbsLen hltMax hx
          have hstep : jsonStep workCap.toNat (src.take srcLen.toNat) st =
              some (jsonFinishVal st p2
                (jsonAtomKindNat ((src.take srcLen.toNat)[
                  jsonSkipWsAt (src.take srcLen.toNat) st.pos]'hpB)) false) := by
            rw [hstepEq, hx]
          have hnext := jsonCore_finish_step hinv hstkMem hwbLen hrunEq hstep
            (jsonAtomKindNat_le6 _) (by omega) hp2le (Or.inl rfl) hmCur
          have hldBv := jsonCore_u8_ld_bv hbEq
          sym =>
            fcall hKind; fcall hNextRk; fsteps_nogrp; tactic =>
              rw [BitVec.toNat_ofNat, hmMod, hx, hldBv, jsonAtomKind_toNat,
                bv64_nextRk_eq hrk6 (jsonAtomKindNat_le6 _),
                bv64_add1 (n := st.valCount) (by omega)]
              simpa [jsonOptPosVal, optPos_toNat hp2lt64] using hnext
    all_goals tactic => first | exact hlen | exact hltMax | exact hsFit | exact hpLt

private theorem jsonCore_mode2_wp {Γ : Env}
    (hSkipWs : Γ.Has "json_skip_ws" jsonSkipWsSpec)
    (hStr : Γ.Has "json_scan_string" jsonScanStringSpec)
    {workCap srcLen srcPtr workPtr outPtr writeStats : BitVec 64}
    {src wb outBs wbCur : List UInt8} {R R' : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {st : JsonScanSt} {m : Mem 64} {J : Cont [i64, i64, i64]}
    (hctx : JsonCoreCtx workCap srcLen srcPtr workPtr outPtr writeStats src wb outBs R R' Q)
    (hinv : JsonCoreInv workCap.toNat (src.take srcLen.toNat) st)
    (hstkMem : JsonStackMem st.stk wbCur) (hwbLen : wbCur.length = wb.length)
    (hrunEq : jsonRun workCap.toNat (src.take srcLen.toNat)
        ((src.take srcLen.toNat).length - st.pos + 2) st =
      jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
    (hm2 : st.mode = jsonModeObjKey)
    (hpLt64 : jsonSkipWsAt (src.take srcLen.toNat) st.pos < 2 ^ 64 - 1)
    (hmCur : (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ R') m)
    (hJ : ∀ xs m', JsonCoreNext3 workCap srcLen srcPtr workPtr src wb R' st xs m' → J xs m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64]) (bs := [i64]) "json_scan_string"
        (Arg.var srcPtr, Arg.var srcLen,
         Arg.var (BitVec.ofNat 64 (jsonSkipWsAt (src.take srcLen.toNat) st.pos)), ())
        fun p =>
        .let_ ⟨OpCode.cmp CmpOp.eq i64 .bool (by decide),
          (Arg.var p.fst, Arg.imm 18446744073709551615, ())⟩ fun p_1 =>
        .jnz (Arg.var p_1.fst)
          (.let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p => .ret (Arg.var p.fst, ()))
          (.call (as := [i64, i64, i64]) (bs := [i64]) "json_skip_ws"
            (Arg.var srcPtr, Arg.var srcLen, Arg.var p.fst, ()) fun p =>
          .let_ ⟨OpCode.cmp CmpOp.uge i64 .bool (by decide), (Arg.var p.fst, Arg.var srcLen, ())⟩
            fun p_2 =>
          .jnz (Arg.var p_2.fst)
            (.let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p => .ret (Arg.var p.fst, ()))
            (.let_ ⟨OpCode.add i64, (Arg.var srcPtr, Arg.var p.fst, ())⟩ fun p_3 =>
            .load (Ty.bits 8) (Arg.var p_3.fst) fun ld =>
            .let_ ⟨OpCode.zext 8 64, (Arg.var ld, ())⟩ fun p_4 =>
            .let_ ⟨OpCode.sext 32 64, (Arg.imm 58, ())⟩ fun p_5 =>
            .let_ ⟨OpCode.cmp CmpOp.ne i64 .bool (by decide),
              (Arg.var p_4.fst, Arg.var p_5.fst, ())⟩ fun p_6 =>
            .jnz (Arg.var p_6.fst)
              (.let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p => .ret (Arg.var p.fst, ()))
              (.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p_7 =>
              .let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.var p_7.fst, ())⟩ fun p =>
              .let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p_8 =>
              .jump J (Arg.var p.fst, Arg.var p_8.fst,
                Arg.var (BitVec.ofNat 64 st.stk.length), ()))))) m := by
  have hlen := hctx.hlen; have hltMax := hctx.hltMax; have hsFit := hctx.hsFit
  sym =>
    fcall hStr
    · tactic =>
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym =>
        fsteps_nogrp
        · tactic =>
          cases hx : jsonScanStringAt (src.take srcLen.toNat)
              (jsonSkipWsAt (src.take srcLen.toNat) st.pos) with
          | none =>
            exact jsonCore_fail (jsonCore_mode2_fail_str hm2 hx) hrunEq hwbLen hmCur hctx.hFail
          | some p2 =>
            have ⟨_, hp2le⟩ := jsonScanStringAt_gt hx
            rw [hctx.hbsLen] at hp2le; rw [hx] at hc
            exact absurd hc (optPos_ne_err (by omega))
        · tactic =>
          cases hx : jsonScanStringAt (src.take srcLen.toNat)
              (jsonSkipWsAt (src.take srcLen.toNat) st.pos) with
          | none => rw [hx] at hc; exact absurd rfl hc
          | some p2 =>
            obtain ⟨hp2leLen, hp2lt64, hp3lt64, hoptTo⟩ :=
              jsonCore_mode2_some_ctx hctx.hbsLen hltMax hx
            sym =>
              fcall hSkipWs
              · tactic =>
                rw [hoptTo]
                sym =>
                  fsteps_nogrp
                  · tactic =>
                    exact jsonCore_mode2_eof_fin hctx hm2 hx hp2leLen hc hwbLen hrunEq hmCur
                  · tactic =>
                    exact jsonCore_mode2_colon_fail hctx hm2 hx hp2leLen (by assumption) hc
                      hwbLen hrunEq hmCur
                  · tactic =>
                    exact jsonCore_mode2_colon_fin hctx hinv hstkMem hwbLen hrunEq hm2 hx hp2leLen
                      (by assumption) hc hmCur
              all_goals tactic => first | exact hlen | exact hsFit | (rw [hoptTo]; exact hp2leLen)
    all_goals tactic => first | exact hlen | exact hltMax | exact hsFit

theorem jsonScanCore_wp (Γ : Env)
    (hSkipWs : Γ.Has "json_skip_ws" jsonSkipWsSpec)
    (hAtom : Γ.Has "json_scan_atom" jsonScanAtomSpec)
    (hKind : Γ.Has "json_atom_kind" jsonAtomKindSpec)
    (hNextRk : Γ.Has "json_next_rk" jsonNextRkSpec)
    (hMax : Γ.Has "json_max_u64" jsonMaxU64Spec)
    (hStr : Γ.Has "json_scan_string" jsonScanStringSpec) :
    ∀ xs m Q X, jsonScanCoreSpec xs m Q X → Func.wp Γ json_scan_core_body xs m Q X := by
  rintro ⟨srcPtr, srcLen, workPtr, workCap, outPtr, writeStats, ⟨⟩⟩ mem Q X
    ⟨src, wb, R, hlen, hltMax, hsFit, hcap, hwbFit, hspec⟩
  obtain ⟨outBs, R', hm, hctx⟩ := jsonCore_unpackSpec hlen hltMax hsFit hcap hwbFit hspec
  clear hspec
  unfold Func.wp json_scan_core_body
  sym =>
    fsteps_nogrp; tactic =>
      refine wp_loop_inv (ts := [i64, i64, i64, i64, i64, i64])
        (JsonCoreInvMem workCap srcLen srcPtr workPtr src wb R'
          (jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat)))
        (fun (posCur, _, _, _, _, _, _) _ => srcLen.toNat + 1 - posCur.toNat)
        (fun _ _ => by
          sym => fsteps_nogrp; tactic =>
            exact ⟨⟨0, jsonModeVal, [], 0, 0, 0, false⟩, wb, rfl, rfl, rfl, rfl, rfl, rfl,
              ⟨rfl, Nat.zero_le _, Or.inl rfl, Nat.zero_le _, Nat.le_refl _, Nat.le_refl _,
               Nat.le_refl _, by decide, fun _ h => by cases h⟩,
              ⟨Nat.zero_le _, by simp⟩, rfl, rfl, hm⟩)
        (fun _ ⟨posCur, modeCur, spCur, vcCur, mdCur, rkCur, ⟨⟩⟩ m hi hRec => by
          rcases hi with ⟨st, wbCur, rfl, rfl, rfl, rfl, rfl, rfl, hinv, hstkMem, hwbLen,
            hrunEq, hmCur⟩
          have ⟨hd, hposLe, hmodes, hcapSt, hstkPos, hvcPos, hmdPos, hrk6, hfs⟩ := hinv
          have hposLeLen : st.pos ≤ srcLen.toNat := by rwa [hctx.hbsLen] at hposLe
          have hpLeLen : jsonSkipWsAt (src.take srcLen.toNat) st.pos ≤ srcLen.toNat := by
            have hpLe := jsonSkipWsAt_le (src.take srcLen.toNat) st.pos hposLe
            rwa [hctx.hbsLen] at hpLe
          have ⟨hposLt64, hpLt64, hspLt64, hvcLt64, hmdLt64⟩ :
              st.pos < 2 ^ 64 - 1 ∧ jsonSkipWsAt (src.take srcLen.toNat) st.pos < 2 ^ 64 - 1 ∧
              st.stk.length < 2 ^ 64 - 1 ∧ st.valCount < 2 ^ 64 - 1 ∧
              st.maxDepth < 2 ^ 64 - 1 := by omega
          sym =>
            fsteps_nogrp
            · fcall hSkipWs
              · tactic =>
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : st.pos < 2 ^ 64)]
                refine wp_join_group
                  (JsonCoreNext workCap srcLen srcPtr workPtr src wb R' st.pos
                    (jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))) ?_ ?_
                · rintro _ ⟨pos', mode', sp', vc', md', rk', ⟨⟩⟩ m' hnext
                  rcases hnext with ⟨st', wb', rfl, rfl, rfl, rfl, rfl, rfl, hgt', hinv',
                    hstk', hwbLen', hrun', hm'⟩
                  have hposLe' := hinv'.2.1; rw [hctx.hbsLen] at hposLe'
                  sym =>
                    fsteps
                    · tactic => simp only [BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : st'.pos < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : st.pos < 2 ^ 64)]; omega
                    · tactic => exact ⟨st', wb', rfl, rfl, rfl, rfl, rfl, rfl, hinv', hstk',
                        hwbLen', hrun', hm'⟩
                · intro _ hJ
                  clear hRec
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                      have hm0 := stMode_eq_0 hmodes (by assumption)
                      exact jsonCore_fail (jsonStep_mode0_eof hm0 (jsonGeLen_of_le hlen hltMax
                        hposLeLen hc)) hrunEq hwbLen hmCur hctx.hFail
                    · tactic =>
                      clear hStr
                      have hm0 := stMode_eq_0 hmodes (by assumption)
                      obtain ⟨hpLt, hpB, hpS, _⟩ := jsonLtLen_of_not_le hlen hltMax hposLeLen hc
                      have hbEq := u8_load_eq_of rfl hlen hpLt
                      refine wp_join_group
                        (JsonCoreNext workCap srcLen srcPtr workPtr src wb R' st.pos
                          (jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))) ?_ ?_
                      · rintro _ ⟨p', mo', s', v', d', r', ⟨⟩⟩ m' h
                        sym => fsteps; tactic => exact h
                      · intro _ hJ
                        have ⟨hp1Bv, hp2lt64⟩ := jsonCore_mode0_hp1 hctx.hbsLen hltMax hpB hpLt64
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                            have hb123 := jsonU8_eq_of_bv (k := 0x7b) hbEq hc
                            exact jsonCore_openContainer_wp hSkipWs hNextRk hMax true hctx hinv
                              hstkMem hwbLen hrunEq hcap hwbFit hm0 hpLt hpB hb123 hp1Bv hp2lt64
                              hspLt64 hvcLt64 hmdLt64 hmCur hJ
                          · tactic =>
                            have hne123 := jsonU8_ne_of_bv (k := 0x7b) hbEq hc
                            refine wp_join_group
                              (JsonCoreNext workCap srcLen srcPtr workPtr src wb R' st.pos
                                (jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))) ?_ ?_
                            · rintro _ ⟨p', mo', s', v', d', r', ⟨⟩⟩ m' h
                              sym => fsteps; tactic => exact h
                            · intro _ hJ
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                  have hb91 := jsonU8_eq_of_bv (k := 0x5b) hbEq hc
                                  exact jsonCore_openContainer_wp hSkipWs hNextRk hMax false hctx
                                    hinv hstkMem hwbLen hrunEq hcap hwbFit hm0 hpLt hpB hb91 hp1Bv
                                    hp2lt64 hspLt64 hvcLt64 hmdLt64 hmCur hJ
                                · tactic =>
                                  have hne91 := jsonU8_ne_of_bv (k := 0x5b) hbEq hc
                                  exact jsonCore_mode0_atom_wp hAtom hKind hNextRk hctx hinv hstkMem
                                    hwbLen hrunEq hm0 hpLt hpB hpS hbEq hne123 hne91 hpLt64 hvcLt64
                                    hmCur hJ
                    · tactic =>
                      clear hAtom hKind hNextRk hMax
                      refine wp_join_group
                        (JsonCoreNext3 workCap srcLen srcPtr workPtr src wb R' st) ?_ ?_
                      · rintro _ ⟨p', mo', s', ⟨⟩⟩ m' h; sym => fsteps; tactic => exact h
                      · intro _ hJ
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                            have hmEq1 : BitVec.ofNat 64 st.mode = 1#64 := by assumption
                            refine wp_join_group (fun _ => JsonMode1Post srcPtr workPtr outPtr
                              writeStats src wbCur outBs R st m) ?_ ?_
                            · rintro _ ⟨⟩ m' hpost
                              sym =>
                                fsteps_nogrp; tactic =>
                                  exact jsonCore_mode1_done_fin hctx hmodes hmEq1 (by assumption)
                                    (by assumption) hinv hwbLen hrunEq hmCur hpost
                            · intro _ hJ
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                  obtain ⟨h24, hof, rfl⟩ := hctx.hout24 hc
                                  sym =>
                                    fsteps_nogrp
                                    · tactic =>
                                      rename_i _ out1 h1 _ _ _ out2 h2 _ _ _ out3 h3 _ hm3
                                      have ⟨hl3, ht3⟩ := jsonOutBs_three_i64 h24 h1 h2 h3
                                      exact ⟨fun h => absurd h hc,
                                        fun _ => ⟨out3, hl3, ht3, by framecalc using hm3⟩⟩
                                    all_goals tactic => omega
                                · tactic => exact ⟨fun _ => rfl, fun h => absurd hc h⟩
                          · tactic =>
                            exact jsonCore_mode1_nil_fail_ctx hctx hmodes (by assumption)
                              (by assumption) (by assumption) hinv hwbLen hrunEq hmCur
                          · tactic =>
                            exact jsonCore_mode1_cons_eof_ctx hctx hmodes (by assumption)
                              (by assumption) hc hposLeLen hwbLen hrunEq hmCur
                          · tactic =>
                            clear hSkipWs hStr
                            obtain ⟨frm, rest, hm1, hstkEq⟩ := jsonCore_mode1_cons_hdr hmodes
                              (by assumption) (by assumption)
                            obtain ⟨hpLt, hpB, hpS, _⟩ := jsonLtLen_of_not_le hlen hltMax
                              hposLeLen hc
                            have hbEq := u8_load_eq_of rfl hlen hpLt
                            have hpS_ld := jsonCore_ld1_le _ hpLt64 hpS
                            have ⟨hwb_ld, hfc⟩ := jsonCore_mode1_frm_ctx hstkEq hstkMem hfs hwbFit
                              hwbLen hspLt64
                            have hstep1 := jsonCore_mode1_step_fin (rest := rest) hinv hstkMem
                              hwbLen hrunEq hm1 hstkEq hpB hpLt64 hspLt64 hmCur
                            have hbad1 (cClose : UInt8) hfrm hne1 hne2 := jsonCore_mode1_bad_fin
                              hctx hm1 hstkEq hpB cClose hfrm hne1 hne2 hwbLen hrunEq hmCur
                            refine wp_join_group (JsonCoreNext3 workCap srcLen srcPtr workPtr src
                              wb R' st) ?_ ?_
                            · rintro _ ⟨p', mo', s', ⟨⟩⟩ m' h; sym => fsteps; tactic => exact h
                            · intro _ hJ
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                  have hfrm0 := hfc.1 hc
                                  refine wp_join_group (JsonCoreNext3 workCap srcLen srcPtr
                                    workPtr src wb R' st) ?_ ?_
                                  · rintro _ ⟨p', mo', s', ⟨⟩⟩ m' h
                                    sym => fsteps; tactic => exact h
                                  · intro _ hJ
                                    sym =>
                                      fsteps_nogrp
                                      · tactic =>
                                        exact hstep1 0x5d true false ⟨fun _ =>
                                          ⟨Or.inl ⟨rfl, hfrm0, rfl⟩, jsonU8_eq_of_bv (k := 0x5d)
                                            hbEq hc⟩, fun h => by cases h⟩
                                      · tactic =>
                                        exact hstep1 0x5d false false ⟨(fun h => by cases h),
                                          fun _ => ⟨Or.inl ⟨rfl, hfrm0, rfl⟩,
                                            jsonU8_ne_of_bv (k := 0x5d) hbEq (by assumption),
                                            jsonU8_eq_of_bv (k := 0x2c) hbEq hc⟩⟩
                                      · tactic =>
                                        exact hbad1 0x5d (Or.inl ⟨hfrm0, rfl⟩)
                                          (jsonU8_ne_of_bv (k := 0x5d) hbEq (by assumption))
                                          (jsonU8_ne_of_bv (k := 0x2c) hbEq hc)
                                · tactic =>
                                  have hfrm1 := hfc.2 hc
                                  refine wp_join_group (JsonCoreNext3 workCap srcLen srcPtr
                                    workPtr src wb R' st) ?_ ?_
                                  · rintro _ ⟨p', mo', s', ⟨⟩⟩ m' h
                                    sym => fsteps; tactic => exact h
                                  · intro _ hJ
                                    sym =>
                                      fsteps_nogrp
                                      · tactic =>
                                        exact hstep1 0x7d true true ⟨fun _ =>
                                          ⟨Or.inr ⟨rfl, hfrm1, rfl⟩, jsonU8_eq_of_bv (k := 0x7d)
                                            hbEq hc⟩, fun h => by cases h⟩
                                      · tactic =>
                                        exact hstep1 0x7d false true ⟨(fun h => by cases h),
                                          fun _ => ⟨Or.inr ⟨rfl, hfrm1, rfl⟩,
                                            jsonU8_ne_of_bv (k := 0x7d) hbEq (by assumption),
                                            jsonU8_eq_of_bv (k := 0x2c) hbEq hc⟩⟩
                                      · tactic =>
                                        exact hbad1 0x7d (Or.inr ⟨hfrm1, rfl⟩)
                                          (jsonU8_ne_of_bv (k := 0x7d) hbEq (by assumption))
                                          (jsonU8_ne_of_bv (k := 0x2c) hbEq hc)
                          · tactic =>
                            have hm2 := stMode_eq_2 hmodes (by assumption) (by assumption)
                            exact jsonCore_mode2_wp hSkipWs hStr hctx hinv hstkMem hwbLen hrunEq
                              hm2 hpLt64 hmCur hJ
              all_goals tactic => first | exact hlen | exact hsFit |
                (rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : st.pos < 2 ^ 64)];
                 exact hposLeLen))

theorem jsonValidateBytes_wp (Γ : Env) (hCore : Γ.Has "json_scan_core" jsonScanCoreSpec) :
    ∀ xs m Q X, jsonValidateBytesSpec xs m Q X → Func.wp Γ json_validate_bytes_body xs m Q X := by
  rintro ⟨srcPtr, srcLen, workPtr, workCap, ⟨⟩⟩ mem Q X
    ⟨src, wb, R, hlen, hltMax, hsFit, hcap, hwbFit, hm, hQ⟩
  unfold Func.wp json_validate_bytes_body
  sym =>
    fsteps_nogrp; tactic =>
      dsimp only [wp]
      refine ⟨Q, X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
      apply hCore
      exact ⟨src, wb, R, hlen, hltMax, hsFit, hcap, hwbFit,
        Or.inl ⟨by decide, hm, hQ⟩⟩

theorem jsonScanStats_wp (Γ : Env) (hCore : Γ.Has "json_scan_core" jsonScanCoreSpec) :
    ∀ xs m Q X, jsonScanStatsSpec_fn xs m Q X → Func.wp Γ json_scan_stats_body xs m Q X := by
  rintro ⟨srcPtr, srcLen, workPtr, workCap, outPtr, ⟨⟩⟩ mem Q X
    ⟨src, wb, outBs, R, hlen, hltMax, hsFit, hcap, hwbFit, h24, hof, hm, hQ⟩
  unfold Func.wp json_scan_stats_body
  sym =>
    fsteps_nogrp; tactic =>
      dsimp only [wp]
      refine ⟨Q, X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
      apply hCore
      exact ⟨src, wb, R, hlen, hltMax, hsFit, hcap, hwbFit,
        Or.inr ⟨by decide, outBs, h24, hof, hm, hQ⟩⟩

end

@[expose] public section

/-- Function specification table for all 27 functions in `jsonModule` (`≤ std3`). -/
def jsonTable : List SpecEntry :=
  [ SpecEntry.ofFn json_utf8_step jsonUtf8StepSpec true
  , SpecEntry.ofFn json_is_ws jsonIsWsSpec true
  , SpecEntry.ofFn json_is_digit jsonIsDigitSpec true
  , SpecEntry.ofFn json_is_hex jsonIsHexSpec true
  , SpecEntry.ofFn json_is_simple_esc jsonIsSimpleEscSpec true
  , SpecEntry.ofFn json_is_exp_ch jsonIsExpChSpec true
  , SpecEntry.ofFn json_skip_ws jsonSkipWsSpec true
  , SpecEntry.ofFn json_skip_digits jsonSkipDigitsSpec true
  , SpecEntry.ofFn json_scan_frac jsonScanFracSpec true
  , SpecEntry.ofFn json_exp_digit_pos jsonExpDigitPosSpec true
  , SpecEntry.ofFn json_scan_exp jsonScanExpSpec true
  , SpecEntry.ofFn json_scan_num_tail jsonScanNumTailSpec true
  , SpecEntry.ofFn json_num_int_start jsonNumIntStartSpec true
  , SpecEntry.ofFn json_lead_zero_bad jsonLeadZeroBadSpec true
  , SpecEntry.ofFn json_scan_number jsonScanNumberSpec true
  , SpecEntry.ofFn json_scan_escape jsonScanEscapeSpec true
  , SpecEntry.ofFn json_scan_string jsonScanStringSpec true
  , SpecEntry.ofFn json_match_true jsonMatchTrueSpec true
  , SpecEntry.ofFn json_match_false jsonMatchFalseSpec true
  , SpecEntry.ofFn json_match_null jsonMatchNullSpec true
  , SpecEntry.ofFn json_scan_atom jsonScanAtomSpec true
  , SpecEntry.ofFn json_atom_kind jsonAtomKindSpec true
  , SpecEntry.ofFn json_next_rk jsonNextRkSpec true
  , SpecEntry.ofFn json_max_u64 jsonMaxU64Spec true
  , SpecEntry.ofFn json_scan_core jsonScanCoreSpec true
  , SpecEntry.ofFn json_validate_bytes jsonValidateBytesSpec true
  , SpecEntry.ofFn json_scan_stats jsonScanStatsSpec_fn true
  ]

/-- Canonical verification environment for `jsonModule`. -/
def jsonEnv : Env := Env.ofTable jsonTable

end

public section

private theorem jsonUtf8Step_wf : Func.Wf json_utf8_step_body := by t_wf_reify
private theorem jsonIsWs_wf : Func.Wf json_is_ws_body := by t_wf_reify
private theorem jsonIsDigit_wf : Func.Wf json_is_digit_body := by t_wf_reify
private theorem jsonIsHex_wf : Func.Wf json_is_hex_body := by t_wf_reify
private theorem jsonIsSimpleEsc_wf : Func.Wf json_is_simple_esc_body := by t_wf_reify
private theorem jsonIsExpCh_wf : Func.Wf json_is_exp_ch_body := by t_wf_reify
private theorem jsonSkipWs_wf : Func.Wf json_skip_ws_body := by t_wf_reify
private theorem jsonSkipDigits_wf : Func.Wf json_skip_digits_body := by t_wf_reify
private theorem jsonScanFrac_wf : Func.Wf json_scan_frac_body := by t_wf_reify
private theorem jsonExpDigitPos_wf : Func.Wf json_exp_digit_pos_body := by t_wf_reify
private theorem jsonScanExp_wf : Func.Wf json_scan_exp_body := by t_wf_reify
private theorem jsonScanNumTail_wf : Func.Wf json_scan_num_tail_body := by t_wf_reify
private theorem jsonNumIntStart_wf : Func.Wf json_num_int_start_body := by t_wf_reify
private theorem jsonLeadZeroBad_wf : Func.Wf json_lead_zero_bad_body := by t_wf_reify
private theorem jsonScanNumber_wf : Func.Wf json_scan_number_body := by t_wf_reify
private theorem jsonScanEscape_wf : Func.Wf json_scan_escape_body := by t_wf_reify
private theorem jsonScanString_wf : Func.Wf json_scan_string_body := by t_wf_reify
private theorem jsonMatchTrue_wf : Func.Wf json_match_true_body := by t_wf_reify
private theorem jsonMatchFalse_wf : Func.Wf json_match_false_body := by t_wf_reify
private theorem jsonMatchNull_wf : Func.Wf json_match_null_body := by t_wf_reify
private theorem jsonScanAtom_wf : Func.Wf json_scan_atom_body := by t_wf_reify
private theorem jsonAtomKind_wf : Func.Wf json_atom_kind_body := by t_wf_reify
private theorem jsonNextRk_wf : Func.Wf json_next_rk_body := by t_wf_reify
private theorem jsonMaxU64_wf : Func.Wf json_max_u64_body := by t_wf_reify
private theorem jsonScanCore_wf : Func.Wf json_scan_core_body := by t_wf_reify
private theorem jsonValidateBytes_wf : Func.Wf json_validate_bytes_body := by t_wf_reify
private theorem jsonScanStats_wf : Func.Wf json_scan_stats_body := by t_wf_reify

theorem jsonModule_acyclic : jsonModule.checkAcyclic = true := by decide

private theorem jsonTable_names :
    jsonTable.map SpecEntry.name = jsonModule.fns.map Fn.name := by decide

private theorem jsonFns_wf : AllFns Fn.Wf jsonModule.fns :=
  ⟨jsonUtf8Step_wf, jsonIsWs_wf, jsonIsDigit_wf, jsonIsHex_wf, jsonIsSimpleEsc_wf, jsonIsExpCh_wf,
   jsonSkipWs_wf, jsonSkipDigits_wf, jsonScanFrac_wf, jsonExpDigitPos_wf,
   jsonScanExp_wf, jsonScanNumTail_wf, jsonNumIntStart_wf, jsonLeadZeroBad_wf, jsonScanNumber_wf,
   jsonScanEscape_wf, jsonScanString_wf, jsonMatchTrue_wf, jsonMatchFalse_wf, jsonMatchNull_wf,
   jsonScanAtom_wf, jsonAtomKind_wf, jsonNextRk_wf, jsonMaxU64_wf, jsonScanCore_wf,
   jsonValidateBytes_wf, jsonScanStats_wf, trivial⟩

private theorem jsonSat_row {Γ : Env} (hΓ : Γ.Sat jsonTable) (fn : Fn) (S : Spec fn.as fn.rs)
    (hm : SpecEntry.ofFn fn S true ∈ jsonTable) (hx : Spec.XFree S) : Γ.Has fn.name S :=
  hΓ.has (e := SpecEntry.ofFn fn S true) hm hx

private theorem jsonTable_impl (Γ : Env) (hΓ : Γ.Sat jsonTable) :
    TableImpl Γ jsonModule.fns jsonTable :=
  ⟨SpecEntry.Impl.of (jsonUtf8Step_wp Γ),
   SpecEntry.Impl.of (jsonIsWs_wp Γ),
   SpecEntry.Impl.of (jsonIsDigit_wp Γ),
   SpecEntry.Impl.of (jsonIsHex_wp Γ),
   SpecEntry.Impl.of (jsonIsSimpleEsc_wp Γ),
   SpecEntry.Impl.of (jsonIsExpCh_wp Γ),
   SpecEntry.Impl.of (jsonSkipWs_wp Γ
     (jsonSat_row hΓ json_is_ws jsonIsWsSpec (by simp [jsonTable]) (by xfree))),
   SpecEntry.Impl.of (jsonSkipDigits_wp Γ
     (jsonSat_row hΓ json_is_digit jsonIsDigitSpec (by simp [jsonTable]) (by xfree))),
   SpecEntry.Impl.of (jsonScanFrac_wp Γ
     (jsonSat_row hΓ json_is_digit jsonIsDigitSpec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_skip_digits jsonSkipDigitsSpec (by simp [jsonTable]) (by xfree))),
   SpecEntry.Impl.of (jsonExpDigitPos_wp Γ),
   SpecEntry.Impl.of (jsonScanExp_wp Γ
     (jsonSat_row hΓ json_is_exp_ch jsonIsExpChSpec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_exp_digit_pos jsonExpDigitPosSpec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_is_digit jsonIsDigitSpec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_skip_digits jsonSkipDigitsSpec (by simp [jsonTable]) (by xfree))),
   SpecEntry.Impl.of (jsonScanNumTail_wp Γ
     (jsonSat_row hΓ json_scan_frac jsonScanFracSpec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_scan_exp jsonScanExpSpec (by simp [jsonTable]) (by xfree))),
   SpecEntry.Impl.of (jsonNumIntStart_wp Γ),
   SpecEntry.Impl.of (jsonLeadZeroBad_wp Γ
     (jsonSat_row hΓ json_is_digit jsonIsDigitSpec (by simp [jsonTable]) (by xfree))),
   SpecEntry.Impl.of (jsonScanNumber_wp Γ
     (jsonSat_row hΓ json_num_int_start jsonNumIntStartSpec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_lead_zero_bad jsonLeadZeroBadSpec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_scan_num_tail jsonScanNumTailSpec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_skip_digits jsonSkipDigitsSpec (by simp [jsonTable]) (by xfree))),
   SpecEntry.Impl.of (jsonScanEscape_wp Γ
     (jsonSat_row hΓ json_is_simple_esc jsonIsSimpleEscSpec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_is_hex jsonIsHexSpec (by simp [jsonTable]) (by xfree))),
   SpecEntry.Impl.of (jsonScanString_wp Γ
     (jsonSat_row hΓ json_utf8_step jsonUtf8StepSpec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_scan_escape jsonScanEscapeSpec (by simp [jsonTable]) (by xfree))),
   SpecEntry.Impl.of (jsonMatchTrue_wp Γ),
   SpecEntry.Impl.of (jsonMatchFalse_wp Γ),
   SpecEntry.Impl.of (jsonMatchNull_wp Γ),
   SpecEntry.Impl.of (jsonScanAtom_wp Γ
     (jsonSat_row hΓ json_scan_string jsonScanStringSpec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_match_true jsonMatchTrueSpec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_match_false jsonMatchFalseSpec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_match_null jsonMatchNullSpec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_scan_number jsonScanNumberSpec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_is_digit jsonIsDigitSpec (by simp [jsonTable]) (by xfree))),
   SpecEntry.Impl.of (jsonAtomKind_wp Γ),
   SpecEntry.Impl.of (jsonNextRk_wp Γ),
   SpecEntry.Impl.of (jsonMaxU64_wp Γ),
   SpecEntry.Impl.of (jsonScanCore_wp Γ
     (jsonSat_row hΓ json_skip_ws jsonSkipWsSpec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_scan_atom jsonScanAtomSpec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_atom_kind jsonAtomKindSpec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_next_rk jsonNextRkSpec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_max_u64 jsonMaxU64Spec (by simp [jsonTable]) (by xfree))
     (jsonSat_row hΓ json_scan_string jsonScanStringSpec (by simp [jsonTable]) (by xfree))),
   SpecEntry.Impl.of (jsonValidateBytes_wp Γ
     (jsonSat_row hΓ json_scan_core jsonScanCoreSpec (by simp [jsonTable]) (by xfree))),
   SpecEntry.Impl.of (jsonScanStats_wp Γ
     (jsonSat_row hΓ json_scan_core jsonScanCoreSpec (by simp [jsonTable]) (by xfree))),
   trivial⟩

/-- Closed `ModuleOk` for all 27 functions in `jsonModule` under `jsonEnv` (`<= std3`). -/
theorem jsonModule_ok : ModuleOk jsonEnv jsonModule :=
  ModuleOk.ofCanonical jsonModule_acyclic jsonFns_wf jsonTable_names jsonTable_impl

private theorem jsonEnv_sat : jsonEnv.Sat jsonTable :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclic jsonModule_acyclic jsonTable_names)

theorem jsonEnv_has_validate :
    Env.Has jsonEnv "json_validate_bytes" jsonValidateBytesSpec :=
  jsonSat_row jsonEnv_sat json_validate_bytes jsonValidateBytesSpec (by simp [jsonTable]) (by xfree)

theorem jsonEnv_has_scanStats :
    Env.Has jsonEnv "json_scan_stats" jsonScanStatsSpec_fn :=
  jsonSat_row jsonEnv_sat json_scan_stats jsonScanStatsSpec_fn (by simp [jsonTable]) (by xfree)

end

end LeanQbe.T.Examples.Codecs
