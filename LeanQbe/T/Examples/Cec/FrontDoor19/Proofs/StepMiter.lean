/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.StepMiter
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Header
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.StepMiter
public import LeanQbe.T.Examples.Cec.Spec.Driver
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Common
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.InitCtx
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Parse19
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.CheckReset
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.ReuseParse
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.ReuseAnds
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiter
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Logic.FrameCalc

/-!
# FrontDoor19 — End-to-End `cec_build_aiger19_step_miter` & `cec_check_aiger19_pair` WP Proofs

Proves:
* `cec_build_aiger19_step_miter_wp`: AIGER 1.9 front-end parser/miter reducer builds
  `encodeCecProbOf p` on valid zero-constraint `Aiger19` pairs (`parseAiger19`),
  reusing `fd19_init_ctx`, `fd_fill_tables`, `fd_parse_latches`, `fd_parse_outs`,
  `fd19_skip_props`, `fd_emit_ands`, `fd_emit_po_pairs`, and `fd_emit_latch_pairs`.
* `cec_check_aiger19_pair_wp`: full verified driver composing `cec_build_aiger19_step_miter`
  with `cec_check_bytes`.
-/

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Proofs

set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset

local instance : @Std.Associative (Mem 64 → Prop) Std.ExtHashMap.sep :=
  ⟨Std.ExtHashMap.sep_assoc⟩
local instance : @Std.Commutative (Mem 64 → Prop) Std.ExtHashMap.sep :=
  ⟨Std.ExtHashMap.sep_comm⟩

private theorem sep_perm {P Q : Mem 64 → Prop} (hEq : P = Q) {m : Mem 64} (hm : P m) : Q m :=
  hEq ▸ hm

private theorem liftCmp_eq_i64 (a b : BitVec 64) :
    liftCmp (fun {_} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64 a b = (a == b) := rfl

private theorem liftCmp_uge_i64' (a b : BitVec 64) :
    liftCmp (fun {_} => CmpOp.uge.evalBits) CmpOp.uge.evalBool i64 a b = decide (b ≤ a) := rfl

private theorem lift2_sub64 (a b : BitVec 64) :
    lift2 (fun {_} x1 x2 => x1 - x2) (fun x1 x2 => x1 ^^ x2) i64 a b = a - b := rfl

private theorem lift2_and64 (a b : BitVec 64) :
    lift2 (fun {_} x1 x2 => x1 &&& x2) (fun x1 x2 => x1 && x2) i64 a b = a &&& b := rfl

private theorem parseCh_pos_le {bs : List UInt8} {pos : Nat} {c : UInt8} {pos' : Nat}
    (h : parseCh bs pos c = some pos') : pos' ≤ bs.length := by
  dsimp only [parseCh] at h; split at h
  · split at h <;> simp at h; omega
  · simp at h

private theorem parseDecAux_pos_le_go (bs : List UInt8) :
    ∀ k pos v nd x pos', bs.length - pos ≤ k → pos ≤ bs.length →
      parseDecAux bs pos v nd = some (x, pos') → pos' ≤ bs.length := by
  intro k
  induction k with
  | zero =>
    intro pos v nd x pos' hk hLe hEq
    have hNLt : ¬ (pos < bs.length) := by omega
    rw [parseDecAux_step] at hEq; simp only [hNLt, ↓reduceDIte] at hEq
    by_cases hNd : (nd == 0) = true <;> simp [hNd] at hEq; omega
  | succ k ih =>
    intro pos v nd x pos' hk hLe hEq
    rw [parseDecAux_step] at hEq
    by_cases hLt : pos < bs.length
    · simp only [hLt, ↓reduceDIte] at hEq
      by_cases hDig : (decide (48 ≤ bs[pos].toNat) && decide (bs[pos].toNat ≤ 57)) = true
      · simp only [hDig, ↓reduceIte] at hEq
        by_cases hOv : (decide (10 < nd + 1) ||
            decide (4294967295 < v * 10 + (bs[pos].toNat - 48))) = true
        · simp [hOv] at hEq
        · simp only [hOv, Bool.false_eq_true, ↓reduceIte] at hEq
          exact ih (pos + 1) (v * 10 + (bs[pos].toNat - 48)) (nd + 1) x pos' (by omega) hLt hEq
      · simp only [hDig, Bool.false_eq_true, ↓reduceIte] at hEq
        by_cases hNd : (nd == 0) = true <;> simp [hNd] at hEq; omega
    · simp only [hLt, ↓reduceDIte] at hEq
      by_cases hNd : (nd == 0) = true <;> simp [hNd] at hEq; omega

private theorem parseDec_pos_le {bs : List UInt8} {pos : Nat} {x : UInt32} {pos' : Nat}
    (hPos : pos ≤ bs.length) (h : parseDec bs pos = some (x, pos')) : pos' ≤ bs.length :=
  parseDecAux_pos_le_go bs (bs.length - pos) pos 0 0 x pos' (Nat.le_refl _) hPos h

private theorem parseLatchesAux_pos_le (bs : List UInt8) (I M total : Nat) :
    ∀ k idx pos accNxt accRst ln lr pos', total - idx ≤ k → pos ≤ bs.length →
      parseLatchesAux bs I M total idx pos accNxt accRst = some (ln, lr, pos') →
      pos' ≤ bs.length := by
  intro k
  induction k with
  | zero =>
    intro idx pos accNxt accRst ln lr pos' hk hLe hEq
    rw [parseLatchesAux_step] at hEq; have hNLt : ¬ (idx < total) := by omega
    simp only [hNLt, ↓reduceIte] at hEq; simp at hEq; omega
  | succ k ih =>
    intro idx pos accNxt accRst ln lr pos' hk hLe hEq
    rw [parseLatchesAux_step] at hEq
    by_cases hLt : idx < total
    · simp only [hLt, ↓reduceIte] at hEq
      cases hD : parseDec bs pos with
      | none => simp [hD] at hEq
      | some p1 =>
        rcases p1 with ⟨nxt, pos1⟩; simp only [hD] at hEq
        have hP1Le := parseDec_pos_le hLe hD
        by_cases hBad : 2 * M + 1 < nxt.toNat
        · simp [hBad] at hEq
        · simp only [hBad, ↓reduceIte] at hEq
          by_cases hLt1 : pos1 < bs.length
          · simp only [hLt1, ↓reduceDIte] at hEq
            by_cases hNl : (bs[pos1] == 10) = true
            · simp only [hNl, ↓reduceIte] at hEq
              exact ih (idx + 1) (pos1 + 1) (accNxt.push nxt) (accRst.push LatchReset.zero)
                ln lr pos' (by omega) hLt1 hEq
            · simp only [hNl, Bool.false_eq_true, ↓reduceIte] at hEq
              by_cases hSp : (bs[pos1] == 32) = true
              · simp only [hSp, ↓reduceIte] at hEq
                cases hD2 : parseDec bs (pos1 + 1) with
                | none => simp [hD2] at hEq
                | some p2 =>
                  rcases p2 with ⟨rst, pos2⟩; simp only [hD2] at hEq
                  cases hC : parseCh bs pos2 10 with
                  | none => simp [hC] at hEq
                  | some pos3 =>
                    simp only [hC] at hEq; have hP3Le := parseCh_pos_le hC
                    split at hEq
                    · simp at hEq
                    · exact ih (idx + 1) pos3 _ _ ln lr pos' (by omega) hP3Le hEq
              · simp [hSp] at hEq
          · simp [hLt1] at hEq
    · simp only [hLt, ↓reduceIte] at hEq; simp at hEq; omega

private theorem parseAigOutsAux_pos_le (bs : List UInt8) (M : Nat) :
    ∀ cnt pos acc arr pos', pos ≤ bs.length →
      parseAigOutsAux bs M cnt pos acc = some (arr, pos') → pos' ≤ bs.length := by
  intro cnt; induction cnt with
  | zero => intro pos acc arr pos' hLe hEq; rw [parseAigOutsAux.eq_1] at hEq; simp at hEq; omega
  | succ cnt ih =>
    intro pos acc arr pos' hLe hEq; rw [parseAigOutsAux.eq_2] at hEq
    cases hD : parseDec bs pos with
    | none => simp [hD] at hEq
    | some p1 =>
      rcases p1 with ⟨lit, pos1⟩; simp only [hD] at hEq
      by_cases hBad : 2 * M + 1 < lit.toNat
      · simp [hBad] at hEq
      · simp only [hBad, ↓reduceIte] at hEq
        cases hC : parseCh bs pos1 10 with
        | none => simp [hC] at hEq
        | some pos2 =>
          simp only [hC] at hEq
          exact ih pos2 (acc.push lit) arr pos' (parseCh_pos_le hC) hEq

private theorem parseJusticeSizesAux_pos_le (bs : List UInt8) :
    ∀ cnt pos acc arr pos', pos ≤ bs.length →
      parseJusticeSizesAux bs cnt pos acc = some (arr, pos') → pos' ≤ bs.length := by
  intro cnt; induction cnt with
  | zero =>
    intro pos acc arr pos' hLe hEq; rw [parseJusticeSizesAux.eq_1] at hEq; simp at hEq; omega
  | succ cnt ih =>
    intro pos acc arr pos' hLe hEq; rw [parseJusticeSizesAux.eq_2] at hEq
    cases hD : parseDec bs pos with
    | none => simp [hD] at hEq
    | some p1 =>
      rcases p1 with ⟨sz, pos1⟩; simp only [hD] at hEq
      cases hC : parseCh bs pos1 10 with
      | none => simp [hC] at hEq
      | some pos2 =>
        simp only [hC] at hEq; exact ih pos2 (acc.push sz.toNat) arr pos' (parseCh_pos_le hC) hEq

private theorem parseJusticeLitsAux_pos_le (bs : List UInt8) (M : Nat) (sizes : Array Nat) :
    ∀ k idx pos acc arr pos', sizes.size - idx ≤ k → pos ≤ bs.length →
      parseJusticeLitsAux bs M sizes idx pos acc = some (arr, pos') → pos' ≤ bs.length := by
  intro k; induction k with
  | zero =>
    intro idx pos acc arr pos' hk hLe hEq; rw [parseJusticeLitsAux.eq_1] at hEq
    have hNLt : ¬ (idx < sizes.size) := by omega
    simp only [hNLt, ↓reduceDIte] at hEq; simp at hEq; omega
  | succ k ih =>
    intro idx pos acc arr pos' hk hLe hEq; rw [parseJusticeLitsAux.eq_1] at hEq
    by_cases hLt : idx < sizes.size
    · simp only [hLt, ↓reduceDIte] at hEq
      cases hL : parseLitSecAux bs M sizes[idx] pos #[] with
      | none => simp [hL] at hEq
      | some p1 =>
        rcases p1 with ⟨lits, pos1⟩; simp only [hL] at hEq
        have hP1Le := parseAigOutsAux_pos_le bs M sizes[idx] pos #[] lits pos1 hLe hL
        exact ih (idx + 1) pos1 (acc.push lits) arr pos' (by omega) hP1Le hEq
    · simp only [hLt, ↓reduceDIte] at hEq; simp at hEq; omega

private theorem fd19_piVal_length (rm : RMap) (I0 : Nat) :
    (fdPiValList rm I0).length = I0 := by simp [fdPiValList]

private theorem fd19_remap1Latch_length (I0 L0 L1 : Nat) (rm : RMap) (hSz : rm.entries.size = L1) :
    (fdRemap1LatchList I0 L0 rm).length = L1 := by simp [fdRemap1LatchList, hSz]

private theorem fd19_latchPairs_len_eq_countMapped (g0 g1 : AigerSeq) (rm : RMap) (nPiM : Nat) :
    ∀ k ≤ rm.entries.size,
      (List.filterMap (fdLatchPairOf g0 g1 rm nPiM) (List.range k)).length =
        fdCountMapped rm.entries k := by
  intro k; induction k with
  | zero => intro _; simp [fdCountMapped]
  | succ k ih =>
    intro hk
    rw [fd_latchPairs_range_succ, List.length_append, ih (by omega), fdCountMapped_succ (by omega)]
    dsimp only [fdLatchPairOf]; cases rm.entries.getD k RMapEntry.free <;> simp

private theorem fd19_latchPairs_finRange_eq_range (g0 g1 : AigerSeq) (rm : RMap)
    (nPiM : Nat) (_hSz : rm.entries.size = g1.L) :
    List.filterMap (fun (i : Fin g1.L) =>
      match rm.entries.getD i.val RMapEntry.free with
      | RMapEntry.goldBit idx inv =>
        have gLit := remapGoldLit g0.I g0.L nPiM rm.piConsts (g0.latchNext.getD idx 0)
        some (if inv = true then gLit ^^^ 1 else gLit,
          remapImplLit g0.I g0.L g0.A nPiM rm (g1.latchNext.getD i.val 0))
      | RMapEntry.constVal val =>
        some (if val = true then 1 else 0,
          remapImplLit g0.I g0.L g0.A nPiM rm (g1.latchNext.getD i.val 0))
      | RMapEntry.free => none) (List.finRange g1.L) =
      List.filterMap (fdLatchPairOf g0 g1 rm nPiM) (List.range g1.L) := by
  have hMap : List.range g1.L = List.map Fin.val (List.finRange g1.L) := by
    apply List.ext_getElem <;> simp
  rw [hMap, List.filterMap_map]
  rfl

private theorem fd19_buildStepMiterOuts_len (g0 g1 : AigerSeq) (rm : RMap)
    (hSz : rm.entries.size = g1.L) :
    (buildStepMiterOuts g0 g1 rm).length =
      if g0.O + fdNMapped rm = 0 then 1 else g0.O + fdNMapped rm := by
  let poPairs := List.ofFn fun (j : Fin g0.O) =>
    (remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts (g0.outs.getD j.val 0),
     remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm (g1.outs.getD j.val 0))
  let latchPairs := List.filterMap (fun (i : Fin g1.L) =>
    match rm.entries.getD i.val RMapEntry.free with
    | RMapEntry.goldBit idx inv =>
      have gLit := remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts
        (g0.latchNext.getD idx 0)
      have lhs := if inv = true then gLit ^^^ 1 else gLit
      have rhs := remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm
        (g1.latchNext.getD i.val 0)
      some (lhs, rhs)
    | RMapEntry.constVal val =>
      have lhs := if val = true then 1 else 0
      have rhs := remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm
        (g1.latchNext.getD i.val 0)
      some (lhs, rhs)
    | RMapEntry.free => none) (List.finRange g1.L)
  have hPoLen : poPairs.length = g0.O := by simp [poPairs]
  have hLPLen : latchPairs.length = fdNMapped rm := by
    dsimp only [latchPairs]
    rw [fd19_latchPairs_finRange_eq_range g0 g1 rm _ hSz, ← hSz]
    rw [fd19_latchPairs_len_eq_countMapped _ _ _ _ _ (Nat.le_refl _)]
    exact fdCountMapped_full
  have hAllLen : (poPairs ++ latchPairs).length = g0.O + fdNMapped rm := by
    rw [List.length_append, hPoLen, hLPLen]
  have hDef : buildStepMiterOuts g0 g1 rm =
      if (poPairs ++ latchPairs).isEmpty then [(0, 0)] else poPairs ++ latchPairs := rfl
  rw [hDef]
  by_cases hZ : g0.O + fdNMapped rm = 0
  · have hEmpty : (poPairs ++ latchPairs).isEmpty = true := by
      rw [List.isEmpty_iff_length_eq_zero, hAllLen]; exact hZ
    simp [hZ, hEmpty]
  · have hNEmpty : (poPairs ++ latchPairs).isEmpty = false := by
      cases hE : (poPairs ++ latchPairs).isEmpty with
      | false => rfl
      | true =>
        have hLen0 : (poPairs ++ latchPairs).length = 0 := List.isEmpty_iff_length_eq_zero.mp hE
        omega
    simp only [hNEmpty, Bool.false_eq_true, ↓reduceIte, hAllLen]
    split
    · contradiction
    · rfl

private def FdCtxKeep (s' s : FdCtxState) : Prop :=
  s'.aig0_ptr = s.aig0_ptr ∧ s'.aig1_ptr = s.aig1_ptr ∧ s'.rmap_ptr = s.rmap_ptr ∧
  s'.work_ptr = s.work_ptr ∧ s'.work_cap = s.work_cap ∧ s'.cec2_len = s.cec2_len ∧
  s'.n_pi_m = s.n_pi_m ∧ s'.n_gates_m = s.n_gates_m ∧ s'.n_out_m = s.n_out_m

private theorem FdCtxKeep.aig0_ptr {s' s : FdCtxState} (h : FdCtxKeep s' s) :
    s'.aig0_ptr = s.aig0_ptr := h.1
private theorem FdCtxKeep.aig1_ptr {s' s : FdCtxState} (h : FdCtxKeep s' s) :
    s'.aig1_ptr = s.aig1_ptr := h.2.1
private theorem FdCtxKeep.rmap_ptr {s' s : FdCtxState} (h : FdCtxKeep s' s) :
    s'.rmap_ptr = s.rmap_ptr := h.2.2.1
private theorem FdCtxKeep.work_ptr {s' s : FdCtxState} (h : FdCtxKeep s' s) :
    s'.work_ptr = s.work_ptr := h.2.2.2.1
private theorem FdCtxKeep.work_cap {s' s : FdCtxState} (h : FdCtxKeep s' s) :
    s'.work_cap = s.work_cap := h.2.2.2.2.1
private theorem FdCtxKeep.cec2_len {s' s : FdCtxState} (h : FdCtxKeep s' s) :
    s'.cec2_len = s.cec2_len := h.2.2.2.2.2.1
private theorem FdCtxKeep.n_pi_m {s' s : FdCtxState} (h : FdCtxKeep s' s) :
    s'.n_pi_m = s.n_pi_m := h.2.2.2.2.2.2.1
private theorem FdCtxKeep.n_gates_m {s' s : FdCtxState} (h : FdCtxKeep s' s) :
    s'.n_gates_m = s.n_gates_m := h.2.2.2.2.2.2.2.1

private theorem FdCtxKeep.of_pos0 {s' s : FdCtxState} {p : BitVec 64}
    (h : s' = { s with pos0 := p }) : FdCtxKeep s' s ∧ s'.pos1 = s.pos1 := by
  subst h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem FdCtxKeep.of_pos1 {s' s : FdCtxState} {p : BitVec 64}
    (h : s' = { s with pos1 := p }) : FdCtxKeep s' s := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem FdCtxKeep.trans {s2 s1 s0 : FdCtxState}
    (h21 : FdCtxKeep s2 s1) (h10 : FdCtxKeep s1 s0) : FdCtxKeep s2 s0 :=
  ⟨h21.1.trans h10.1, h21.2.1.trans h10.2.1,
   h21.2.2.1.trans h10.2.2.1, h21.2.2.2.1.trans h10.2.2.2.1,
   h21.2.2.2.2.1.trans h10.2.2.2.2.1, h21.2.2.2.2.2.1.trans h10.2.2.2.2.2.1,
   h21.2.2.2.2.2.2.1.trans h10.2.2.2.2.2.2.1, h21.2.2.2.2.2.2.2.1.trans h10.2.2.2.2.2.2.2.1,
   h21.2.2.2.2.2.2.2.2.trans h10.2.2.2.2.2.2.2.2⟩

private theorem fd19InitOk_lens {s : FdCtxState} {ctxPtr : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr19} {rm : RMap}
    (h : Fd19InitOk s ctxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1
      hdr0 hdr1 rm) :
    cec2Bs.length = s.cec2_len.toNat ∧ piVal.length = hdr0.I ∧ r1Latch.length = hdr1.L ∧
    lnxt0.length = hdr0.L ∧ out0.length = hdr0.O ∧ lnxt1.length = hdr1.L ∧
    out1.length = hdr1.O ∧ hdr0.I = hdr1.I ∧ hdr0.O = hdr1.O ∧
    s.n_gates_m.toNat = hdr0.A + hdr1.A ∧ rm.entries.size = hdr1.L ∧
    s.cec2_len.toNat = 20 + 8 * s.n_gates_m.toNat + 8 * s.n_out_m.toNat ∧
    s.work_ptr ≠ 0#64 ∧ s.work_ptr.toNat % 8 = 0 ∧
    aig0Bs.length < 2 ^ 64 ∧ aig1Bs.length < 2 ^ 64 := by
  have t4 := h.2.2.2.2
  have hRmap := t4.1
  have hI01 := t4.2.1
  have hO01 := t4.2.2.1
  have t22 := t4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNGatesM := t22.1
  have hCLDef := t22.2.2.2.2.1
  have t27 := t22.2.2.2.2.2
  have hWf := t27.2.2.2.2.2.2.2
  exact ⟨t27.1, t27.2.1, t27.2.2.1, t27.2.2.2.1, t27.2.2.2.2.1, t27.2.2.2.2.2.1,
    t27.2.2.2.2.2.2.1, hI01, hO01, hNGatesM, (parseRMap_wf hRmap).entries_sz, hCLDef,
    hWf.2.2.2.2.2.2.2.2.1, hWf.2.2.2.2.2.2.2.2.2.1,
    hWf.1 ▸ s.aig0_len.isLt, hWf.2.1 ▸ s.aig1_len.isLt⟩

private theorem fd19InitOk_with_bufs {s : FdCtxState} {ctxPtr : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs cec2Bs' : List UInt8}
    {piVal piVal' r1Latch r1Latch' lnxt0 lnxt0' out0 out0' lnxt1 lnxt1' out1 out1' :
      List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr19} {rm : RMap}
    (h : Fd19InitOk s ctxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1
      hdr0 hdr1 rm)
    (hC : cec2Bs'.length = s.cec2_len.toNat) (hPi : piVal'.length = hdr0.I)
    (hR1 : r1Latch'.length = hdr1.L) (hL0 : lnxt0'.length = hdr0.L) (hO0 : out0'.length = hdr0.O)
    (hL1 : lnxt1'.length = hdr1.L) (hO1 : out1'.length = hdr1.O) :
    Fd19InitOk s ctxPtr aig0Bs aig1Bs rmapBs cec2Bs' piVal' r1Latch' lnxt0' out0' lnxt1' out1'
      hdr0 hdr1 rm := by
  have t5 := h.2.2.2.2.2
  have t10 := t5.2.2.2.2.2
  have t15 := t10.2.2.2.2.2
  have t20 := t15.2.2.2.2.2
  have t25 := t20.2.2.2.2.2
  have hWf := t25.2.2.2.2.2.2.2.2.2
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    t5.1, t5.2.1, t5.2.2.1, t5.2.2.2.1, t5.2.2.2.2.1,
    t10.1, t10.2.1, t10.2.2.1, t10.2.2.2.1, t10.2.2.2.2.1,
    t15.1, t15.2.1, t15.2.2.1, t15.2.2.2.1, t15.2.2.2.2.1,
    t20.1, t20.2.1, t20.2.2.1, t20.2.2.2.1, t20.2.2.2.2.1,
    t25.1, t25.2.1, hC, hPi, hR1, hL0, hO0, hL1, hO1, hWf⟩

private theorem fd19_step_collapse_ret0 {Q : Post [i64]} {m : Mem 64}
    {descPtr : BitVec 64} {d : CecPairDescState}
    {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {s : FdCtxState} {cxPtr : BitVec 64} {hdr0 hdr1 : AigerHdr19} {rm : RMap}
    {R : Mem 64 → Prop}
    (hInit : Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1
      hdr0 hdr1 rm)
    (hWp : s.work_ptr = d.work_ptr) (hWc : s.work_cap = d.work_cap)
    (hA0p : s.aig0_ptr = d.aig0_ptr) (hA1p : s.aig1_ptr = d.aig1_ptr)
    (_hRmp : s.rmap_ptr = d.rmap_ptr)
    (hm : (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
      (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R) ⋆
      fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1) m)
    (hRet0 : ∀ workBs' m', workBs'.length = d.work_cap.toNat →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' →
      Q (0#64, ()) m') :
    Q (0#64, ()) m := by
  have hmCol : (fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m := by
    rw [hA0p, hA1p] at hm
    exact sep_perm (by ac_rfl) hm
  rcases fd19_arena_collapse hInit hWp hWc hmCol with ⟨workBs', hWLen, _, hmOut⟩
  exact hRet0 workBs' m hWLen (sep_perm (by ac_rfl) hmOut)

private theorem fd19_buildStepMiterProb_some {g0 g1 : AigerSeq} {rm : RMap}
    {s : FdCtxState} {cxPtr : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr19}
    (hInit : Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1
      hdr0 hdr1 rm)
    (hG0I : g0.I = hdr0.I) (hG0L : g0.L = hdr0.L) (hG0O : g0.O = hdr0.O) (hG0A : g0.A = hdr0.A)
    (hG1I : g1.I = hdr1.I) (hG1L : g1.L = hdr1.L) (hG1O : g1.O = hdr1.O)
    (hG1A : g1.A = hdr1.A) :
    ∃ p, buildStepMiterProb g0 g1 rm = some p := by
  have t4 := hInit.2.2.2.2
  have hRmap := t4.1
  have hI01 := t4.2.1
  have hO01 := t4.2.2.1
  have t21 := t4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNPiM := t21.1
  have hNGatesM := t21.2.1
  have hNOutM := t21.2.2.1
  have hOutBd := t21.2.2.2.1
  have hNodes := t21.2.2.2.2.1
  have hRmWf := parseRMap_wf hRmap
  have hOutsLen : (buildStepMiterOuts g0 g1 rm).length = s.n_out_m.toNat := by
    rw [fd19_buildStepMiterOuts_len g0 g1 rm (by rw [hG1L]; exact hRmWf.entries_sz), hG0O, hNOutM]
  have hOk : buildStepMiterOk g0 g1 rm = true := by
    unfold buildStepMiterOk
    have hc1 : (g0.I == g1.I) = true := beq_iff_eq.mpr (hG0I.trans (hI01.trans hG1I.symm))
    have hc2 : (g0.O == g1.O) = true := beq_iff_eq.mpr (hG0O.trans (hO01.trans hG1O.symm))
    have hc3 : (rm.entries.size == g1.L) = true :=
      beq_iff_eq.mpr (by rw [hG1L]; exact hRmWf.entries_sz)
    have hc4 : decide (g0.I + g0.L + rm.nFree + 1 + (g0.A + g1.A) < cecMaxNodes) = true := by
      apply decide_eq_true
      change g0.I + g0.L + rm.nFree + 1 + (g0.A + g1.A) < fdCecMaxNodesNat
      rw [hG0I, hG0L, hG0A, hG1A, ← hNPiM, ← hNGatesM]; exact hNodes
    have hc5 : decide ((buildStepMiterOuts g0 g1 rm).length ≤ cecMaxOut) = true := by
      apply decide_eq_true
      rw [hOutsLen]
      exact Nat.le_trans hOutBd (by decide)
    simp [hc1, hc2, hc3, hc4, hc5]
  dsimp only [buildStepMiterProb]
  simp only [hOk, ↓reduceIte]
  exact ⟨_, rfl⟩

private theorem fd19_take_drop_prefix_gate0 {xs ys : List UInt8} {a0 : Nat}
    (h20 : List.take (20 + 8 * a0) xs = List.take (20 + 8 * a0) ys) :
    List.take (8 * a0) (List.drop 20 xs) = List.take (8 * a0) (List.drop 20 ys) := by
  have h := congrArg (List.drop 20) h20; simpa [List.drop_take] using h

private theorem fd19_gates_split {xs ys : List UInt8} {n1 n2 : Nat}
    (h : List.take (n1 + n2) xs = List.take (n1 + n2) ys) :
    List.take n1 xs = List.take n1 ys ∧
    List.take n2 (List.drop n1 xs) = List.take n2 (List.drop n1 ys) := by
  constructor
  · have h1 := congrArg (List.take n1) h
    simpa [List.take_take, Nat.min_eq_left (Nat.le_add_right n1 n2)] using h1
  · have h2 := congrArg (List.drop n1) h; simpa [List.drop_take] using h2

private theorem fd19_po_prefix_matches_encodeProb
    {g0 g1 : AigerSeq} {rm : RMap} {p : CecProb} {s : FdCtxState}
    {cxPtr : BitVec 64} {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr19}
    {ands0 ands1 : Array (UInt32 × UInt32)}
    (hInit : Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1
      hdr0 hdr1 rm)
    (hG0I : g0.I = hdr0.I) (hG0L : g0.L = hdr0.L) (hG0O : g0.O = hdr0.O) (hG0A : g0.A = hdr0.A)
    (hG0Ands : g0.ands = ands0) (hG0Sz : ands0.size = hdr0.A)
    (_hG1I : g1.I = hdr1.I) (hG1L : g1.L = hdr1.L) (hG1O : g1.O = hdr1.O) (_hG1A : g1.A = hdr1.A)
    (hG1Ands : g1.ands = ands1) (hG1Sz : ands1.size = hdr1.A)
    (hProb : buildStepMiterProb g0 g1 rm = some p)
    (hT20 : List.take 20 cec2Bs = u32sLE [fdCec2Magic32.toNat, fdCec2Version32.toNat,
      s.n_pi_m.toNat, s.n_gates_m.toNat, s.n_out_m.toNat])
    (hG0Bytes : List.take (8 * hdr0.A) (List.drop 20 cec2Bs) =
      u32sLE (List.flatMap (fun g => [g.1.toNat, g.2.toNat])
        (List.map (fun (r1, r0) => (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts r1,
          remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts r0)) ands0.toList)))
    (hG1Bytes : List.take (8 * hdr1.A) (List.drop (20 + 8 * hdr0.A) cec2Bs) =
      u32sLE (List.flatMap (fun g => [g.1.toNat, g.2.toNat])
        (List.map (fun (r1, r0) => (remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm r1,
          remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm r0)) ands1.toList)))
    (hPoBytes : List.take (8 * hdr0.O) (List.drop (20 + 8 * s.n_gates_m.toNat) cec2Bs) =
      u32sLE (List.flatMap (fun q => [q.1.toNat, q.2.toNat])
        (List.ofFn fun (j : Fin hdr0.O) =>
          (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts (g0.outs.getD j.val 0),
           remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm (g1.outs.getD j.val 0))))) :
    List.take (20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O) cec2Bs =
      List.take (20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O) (encodeCecProbOf p) := by
  have t4 := hInit.2.2.2.2
  have hRmap := t4.1
  have t21 := t4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNPiM := t21.1
  have hNGatesM := t21.2.1
  have hNOutM := t21.2.2.1
  have hRmWf := parseRMap_wf hRmap
  have hProbExp := hProb
  dsimp only [buildStepMiterProb] at hProbExp
  split at hProbExp <;> simp at hProbExp
  rcases hProbExp with rfl
  let nPiM := g0.I + g0.L + rm.nFree
  let gates0 := Array.map (fun (r : UInt32 × UInt32) =>
    (remapGoldLit g0.I g0.L nPiM rm.piConsts r.1, remapGoldLit g0.I g0.L nPiM rm.piConsts r.2))
    g0.ands
  let gates1 := Array.map (fun (r : UInt32 × UInt32) =>
    (remapImplLit g0.I g0.L g0.A nPiM rm r.1, remapImplLit g0.I g0.L g0.A nPiM rm r.2))
    g1.ands
  let hdrBytes := u32sLE [cec2Magic.toNat, cec2Version.toNat, nPiM,
    (gates0 ++ gates1).size, (buildStepMiterOuts g0 g1 rm).length]
  let g0Bytes := u32sLE (List.flatMap (fun g => [g.1.toNat, g.2.toNat]) gates0.toList)
  let g1Bytes := u32sLE (List.flatMap (fun g => [g.1.toNat, g.2.toNat]) gates1.toList)
  let outsBytes := u32sLE (List.flatMap (fun q => [q.1.toNat, q.2.toNat])
    (buildStepMiterOuts g0 g1 rm))
  have hLFlat : ∀ (xs : List (UInt32 × UInt32)),
      (List.flatMap (fun g => [g.1.toNat, g.2.toNat]) xs).length = 2 * xs.length := by
    intro xs; induction xs with | nil => simp | cons _ _ ih => simp [ih]; omega
  have hFlat8 : ∀ (xs : List Nat), (u32sLE xs).length = 4 * xs.length := by
    intro xs; induction xs with
    | nil => simp [u32sLE]
    | cons a tl ih =>
      have hL : (u32LE a).length = 4 := rfl
      change (u32LE a ++ u32sLE tl).length = 4 * (tl.length + 1)
      rw [List.length_append, hL, ih]; omega
  have hEncDef : encodeCecProbOf
      (CecProb.mk ⟨nPiM, gates0 ++ gates1⟩ (buildStepMiterOuts g0 g1 rm)) =
      hdrBytes ++ g0Bytes ++ g1Bytes ++ outsBytes := by
    have hGateMap0 :
        ((gates0.toList.map fun g => (g.1.toNat, g.2.toNat)).flatMap fun p => [p.1, p.2]) =
        gates0.toList.flatMap fun g => [g.1.toNat, g.2.toNat] := by
      induction gates0.toList with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, ih]
    have hGateMap1 :
        ((gates1.toList.map fun g => (g.1.toNat, g.2.toNat)).flatMap fun p => [p.1, p.2]) =
        gates1.toList.flatMap fun g => [g.1.toNat, g.2.toNat] := by
      induction gates1.toList with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, ih]
    have hOutMap :
        (((buildStepMiterOuts g0 g1 rm).map fun q => (q.1.toNat, q.2.toNat)).flatMap
          fun q => [q.1, q.2]) =
        (buildStepMiterOuts g0 g1 rm).flatMap fun q => [q.1.toNat, q.2.toNat] := by
      induction buildStepMiterOuts g0 g1 rm with
      | nil => simp
      | cons _ _ ih => simp [List.flatMap_cons, ih]
    dsimp only [encodeCecProbOf, encodeCecProb, hdrBytes, g0Bytes, g1Bytes, outsBytes]
    rw [Array.toList_append, List.map_append, List.flatMap_append, hGateMap0, hGateMap1,
      hOutMap, List.length_append, List.length_map, List.length_map, List.length_map,
      Array.length_toList, Array.length_toList, ← Array.size_append]
    simp only [u32sLE, List.flatMap_append, List.append_assoc]
  have hHdrLen : hdrBytes.length = 20 := by
    have h := hFlat8 [cec2Magic.toNat, cec2Version.toNat, nPiM,
      (gates0 ++ gates1).size, (buildStepMiterOuts g0 g1 rm).length]
    simpa [hdrBytes] using h
  have hG0Len : g0Bytes.length = 8 * hdr0.A := by
    dsimp only [g0Bytes, gates0]
    rw [hFlat8, hLFlat, Array.length_toList, Array.size_map, hG0Ands, hG0Sz]; omega
  have hG1Len : g1Bytes.length = 8 * hdr1.A := by
    dsimp only [g1Bytes, gates1]
    rw [hFlat8, hLFlat, Array.length_toList, Array.size_map, hG1Ands, hG1Sz]; omega
  have hTake20Eq : hdrBytes = List.take 20 cec2Bs := by
    rw [hT20]
    dsimp only [hdrBytes]
    have hMg : cec2Magic.toNat = fdCec2Magic32.toNat := by decide
    have hVr : cec2Version.toNat = fdCec2Version32.toNat := by decide
    have hNPi : nPiM = s.n_pi_m.toNat := by dsimp only [nPiM]; omega
    have hG : (gates0 ++ gates1).size = s.n_gates_m.toNat := by
      simp [gates0, gates1, hG0Ands, hG0Sz, hG1Ands, hG1Sz, hNGatesM]
    have hO : (buildStepMiterOuts g0 g1 rm).length = s.n_out_m.toNat := by
      rw [fd19_buildStepMiterOuts_len g0 g1 rm (by rw [hG1L]; exact hRmWf.entries_sz), hG0O, hNOutM]
    rw [hMg, hVr, hNPi, hG, hO]
  have hG0Eq' : g0Bytes = List.take (8 * hdr0.A) (List.drop 20 cec2Bs) := by
    rw [hG0Bytes]
    dsimp only [g0Bytes, gates0, nPiM]
    rw [hG0I, hG0L, hG0Ands, hNPiM, Array.toList_map]
  have hG1Eq' : g1Bytes = List.take (8 * hdr1.A) (List.drop (20 + 8 * hdr0.A) cec2Bs) := by
    rw [hG1Bytes]
    dsimp only [g1Bytes, gates1, nPiM]
    rw [hG0I, hG0L, hG0A, hG1Ands, hNPiM, Array.toList_map]
  have hOutsPrefix : List.take (8 * hdr0.O) outsBytes =
      List.take (8 * hdr0.O) (List.drop (20 + 8 * s.n_gates_m.toNat) cec2Bs) := by
    by_cases hO0 : hdr0.O = 0
    · simp [hO0]
    · rw [hPoBytes]
      let poPairs := List.ofFn fun (j : Fin g0.O) =>
        (remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts (g0.outs.getD j.val 0),
         remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm (g1.outs.getD j.val 0))
      let latchPairs := List.filterMap (fun (i : Fin g1.L) =>
        match rm.entries.getD i.val RMapEntry.free with
        | RMapEntry.goldBit idx inv =>
          have gLit := remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts
            (g0.latchNext.getD idx 0)
          have lhs := if inv = true then gLit ^^^ 1 else gLit
          have rhs := remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm
            (g1.latchNext.getD i.val 0)
          some (lhs, rhs)
        | RMapEntry.constVal val =>
          have lhs := if val = true then 1 else 0
          have rhs := remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm
            (g1.latchNext.getD i.val 0)
          some (lhs, rhs)
        | RMapEntry.free => none) (List.finRange g1.L)
      have hOutsDef : buildStepMiterOuts g0 g1 rm =
          if (poPairs ++ latchPairs).isEmpty then [(0, 0)] else poPairs ++ latchPairs := rfl
      have hPoLen : poPairs.length = hdr0.O := by simp [poPairs, hG0O]
      have hNE : (poPairs ++ latchPairs).isEmpty = false := by
        cases hE : (poPairs ++ latchPairs).isEmpty with
        | false => rfl
        | true =>
          have hLen0 : (poPairs ++ latchPairs).length = 0 := List.isEmpty_iff_length_eq_zero.mp hE
          rw [List.length_append, hPoLen] at hLen0
          omega
      dsimp only [outsBytes]
      rw [hOutsDef]
      simp only [hNE, Bool.false_eq_true, ↓reduceIte]
      rw [List.flatMap_append]
      have hPoBytesLen : (u32sLE (List.flatMap (fun q => [q.1.toNat, q.2.toNat])
          poPairs)).length = 8 * hdr0.O := by
        rw [hFlat8, hLFlat, hPoLen]; omega
      have hPoApp : u32sLE (List.flatMap (fun q => [q.1.toNat, q.2.toNat]) poPairs ++
          List.flatMap (fun q => [q.1.toNat, q.2.toNat]) latchPairs) =
          u32sLE (List.flatMap (fun q => [q.1.toNat, q.2.toNat]) poPairs) ++
          u32sLE (List.flatMap (fun q => [q.1.toNat, q.2.toNat]) latchPairs) := by
        simp [u32sLE, List.flatMap_append]
      rw [hPoApp, List.take_left' hPoBytesLen]
      dsimp only [poPairs]
      have hOfFn : (List.ofFn fun (j : Fin g0.O) =>
          (remapGoldLit g0.I g0.L nPiM rm.piConsts (g0.outs.getD j.val 0),
           remapImplLit g0.I g0.L g0.A nPiM rm (g1.outs.getD j.val 0))) =
          List.ofFn fun (j : Fin hdr0.O) =>
            (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts (g0.outs.getD j.val 0),
             remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm (g1.outs.getD j.val 0)) := by
        dsimp only [nPiM]; rw [hG0I, hG0L, hG0A, hNPiM]
        exact List.ext_getElem (by simp [hG0O]) (fun _ _ _ => by simp)
      rw [hOfFn]
  have hSplitCec : List.take (20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O) cec2Bs =
      List.take 20 cec2Bs ++
      List.take (8 * hdr0.A) (List.drop 20 cec2Bs) ++
      List.take (8 * hdr1.A) (List.drop (20 + 8 * hdr0.A) cec2Bs) ++
      List.take (8 * hdr0.O) (List.drop (20 + 8 * s.n_gates_m.toNat) cec2Bs) := by
    have h1 : 20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O =
        20 + (8 * hdr0.A + (8 * hdr1.A + 8 * hdr0.O)) := by omega
    rw [h1, List.take_add, List.take_add, List.take_add]
    simp [List.drop_drop, Nat.add_assoc, hNGatesM, Nat.mul_add]
  have hSplitEnc : List.take (20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O)
        (hdrBytes ++ g0Bytes ++ g1Bytes ++ outsBytes) =
      hdrBytes ++ g0Bytes ++ g1Bytes ++ List.take (8 * hdr0.O) outsBytes := by
    have h1 : 20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O =
        (hdrBytes ++ g0Bytes ++ g1Bytes).length + 8 * hdr0.O := by
      simp [List.length_append, hHdrLen, hG0Len, hG1Len, hNGatesM]; omega
    rw [h1, List.take_add, List.take_left' rfl, List.drop_left]
  rw [hEncDef, hSplitCec, hSplitEnc, hTake20Eq, hG0Eq', hG1Eq', hOutsPrefix]

private theorem fd19_load_cec2_len_mid {s : FdCtxState} {cxPtr descPtr : BitVec 64}
    {d : CecPairDescState} {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch ln0 out0 ln1 out1 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytesMem s.rmap_ptr rmapBs ⋆
      fdArenaMem s cxPtr cec2Bs piVal r1Latch ln0 out0 ln1 out1 ⋆
      (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
        cecPairDescMem descPtr d ⋆ R)) m) :
    loadVal m i64 (cxPtr + 80#64) = some s.cec2_len := by
  have hmA : (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
      fdArenaMem s cxPtr cec2Bs piVal r1Latch ln0 out0 ln1 out1 ⋆
      (bytesMem s.rmap_ptr rmapBs ⋆ cecPairDescMem descPtr d ⋆ R)) m := by framecalc using hm
  exact load_fd_u64 10 (by decide) 80 rfl (fd19Arena_unpack hmA)

private theorem fd19_arena_collapse_mid {s : FdCtxState} {ctxPtr descPtr : BitVec 64}
    {d : CecPairDescState} {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr19} {rm : RMap} {R : Mem 64 → Prop} {m : Mem 64}
    (hInit : Fd19InitOk s ctxPtr aig0Bs aig1Bs rmapBs cec2Bs
      piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm)
    (hWp : s.work_ptr = d.work_ptr) (hWc : s.work_cap = d.work_cap)
    (hA0 : s.aig0_ptr = d.aig0_ptr) (hA1 : s.aig1_ptr = d.aig1_ptr)
    (hRm : s.rmap_ptr = d.rmap_ptr)
    (hm : (bytesMem s.rmap_ptr rmapBs ⋆ fdArenaMem s ctxPtr cec2Bs piVal r1Latch
      lnxt0 out0 lnxt1 out1 ⋆ (bytesMem s.aig0_ptr aig0Bs ⋆
        bytesMem s.aig1_ptr aig1Bs ⋆ cecPairDescMem descPtr d ⋆ R)) m) :
    ∃ workBs', workBs'.length = d.work_cap.toNat ∧
      workBs'.take cec2Bs.length = cec2Bs ∧
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
        bytesMem d.rmap_ptr rmapBs ⋆ bytesMem d.work_ptr workBs' ⋆ R) m := by
  have hmCol : (fdArenaMem s ctxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m := by
    rw [hRm, hA0, hA1] at hm; framecalc using hm
  rcases fd19_arena_collapse hInit hWp hWc hmCol with ⟨workBs', hWLen, hTake, hmOut⟩
  exact ⟨workBs', hWLen, hTake, by framecalc using hmOut⟩

private def fd19EmitTailExpr (cxPtr : BitVec 64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64]) (bs := []) "fd_emit_po_pairs"
    (Arg.var cxPtr, ()) fun _ =>
    Expr.call (as := [i64]) (bs := []) "fd_emit_latch_pairs"
      (Arg.var cxPtr, ()) fun _ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var cxPtr, Arg.imm 80, ()) } fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld => Expr.ret (Arg.var ld, ())

private def fd19Stage1Expr (cxPtr : BitVec 64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i32]) (bs := [Ty.bool]) "fd_parse_latches"
    (Arg.var cxPtr, Arg.imm 1, ()) fun (p_7 : Tup Val [Ty.bool]) =>
    Expr.jnz (Arg.var p_7.fst)
      (Expr.call (as := [i64, i32]) (bs := [Ty.bool]) "fd_parse_outs"
        (Arg.var cxPtr, Arg.imm 1, ()) fun (p_8 : Tup Val [Ty.bool]) =>
        Expr.jnz (Arg.var p_8.fst)
          (Expr.call (as := [i64, i32]) (bs := [Ty.bool]) "fd19_skip_props"
            (Arg.var cxPtr, Arg.imm 1, ()) fun (p_9 : Tup Val [Ty.bool]) =>
            Expr.jnz (Arg.var p_9.fst)
              (Expr.call (as := [i64, i32]) (bs := [Ty.bool]) "fd_emit_ands"
                (Arg.var cxPtr, Arg.imm 1, ()) fun (p_10 : Tup Val [Ty.bool]) =>
                Expr.jnz (Arg.var p_10.fst)
                  (fd19EmitTailExpr cxPtr)
                  (Expr.ret (Arg.imm 0, ())))
              (Expr.ret (Arg.imm 0, ())))
          (Expr.ret (Arg.imm 0, ())))
      (Expr.ret (Arg.imm 0, ()))

private def fd19Stage0Expr (cxPtr : BitVec 64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i32]) (bs := [Ty.bool]) "fd_parse_latches"
    (Arg.var cxPtr, Arg.imm 0, ()) fun (p_3 : Tup Val [Ty.bool]) =>
    Expr.jnz (Arg.var p_3.fst)
      (Expr.call (as := [i64, i32]) (bs := [Ty.bool]) "fd_parse_outs"
        (Arg.var cxPtr, Arg.imm 0, ()) fun (p_4 : Tup Val [Ty.bool]) =>
        Expr.jnz (Arg.var p_4.fst)
          (Expr.call (as := [i64, i32]) (bs := [Ty.bool]) "fd19_skip_props"
            (Arg.var cxPtr, Arg.imm 0, ()) fun (p_5 : Tup Val [Ty.bool]) =>
            Expr.jnz (Arg.var p_5.fst)
              (Expr.call (as := [i64, i32]) (bs := [Ty.bool]) "fd_emit_ands"
                (Arg.var cxPtr, Arg.imm 0, ()) fun (p_6 : Tup Val [Ty.bool]) =>
                Expr.jnz (Arg.var p_6.fst)
                  (fd19Stage1Expr cxPtr)
                  (Expr.ret (Arg.imm 0, ())))
              (Expr.ret (Arg.imm 0, ())))
          (Expr.ret (Arg.imm 0, ())))
      (Expr.ret (Arg.imm 0, ()))

private theorem fd19_step_tail_wp (Γ : Env)
    (hPo : Γ.Has "fd_emit_po_pairs" fdEmitPoPairsSpec)
    (hLatch : Γ.Has "fd_emit_latch_pairs" fdEmitLatchPairsSpec)
    (descPtr cxPtr : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs cec2Bs cec2Bs1 : List UInt8)
    (ln0' out0' ln1' out1' : List (BitVec 32))
    (s s3 s4 : FdCtxState) (hdr0 hdr1 : AigerHdr19) (rm : RMap)
    (h0 h1 : Aiger19) (ln0 : Array UInt32) (lr0 : Array LatchReset)
    (outs0 : Array UInt32) (ands0 : Array (UInt32 × UInt32))
    (ln1 : Array UInt32) (lr1 : Array LatchReset)
    (arrO1 : Array UInt32) (ands1 : Array (UInt32 × UInt32))
    (R : Mem 64 → Prop) (Q : Post [i64]) (X : XPost) (mA1 : Mem 64)
    (hInit4 : Fd19InitOk s4 cxPtr aig0Bs aig1Bs rmapBs cec2Bs1
      (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
      ln0' out0' ln1' out1' hdr0 hdr1 rm)
    (hk3 : FdCtxKeep s3 s) (hk4 : FdCtxKeep s4 s)
    (hCL : cec2Bs.length = s.cec2_len.toNat) (hCL1 : cec2Bs1.length = cec2Bs.length)
    (hPiL : (fdPiValList rm hdr0.I).length = hdr0.I)
    (hR1L : (fdRemap1LatchList hdr0.I hdr0.L rm).length = hdr1.L)
    (hL0' : ln0'.length = hdr0.L) (hO0' : out0'.length = hdr0.O)
    (hL1' : ln1'.length = hdr1.L) (hO1' : out1'.length = hdr1.O)
    (hNGM : s.n_gates_m.toNat = hdr0.A + hdr1.A) (hRmSz : rm.entries.size = hdr1.L)
    (hWnz : s.work_ptr ≠ 0#64) (hW8 : s.work_ptr.toNat % 8 = 0)
    (hP0 : parseAiger19 aig0Bs = some h0) (hC0 : h0.cons.size = 0)
    (hBase0 : h0.base = AigerSeq.mk hdr0.I hdr0.L hdr0.O hdr0.A ln0 lr0 outs0 ands0)
    (hP1 : parseAiger19 aig1Bs = some h1) (hC1 : h1.cons.size = 0)
    (hBase1 : h1.base = AigerSeq.mk hdr1.I hdr1.L hdr1.O hdr1.A ln1 lr1 arrO1 ands1)
    (hOut0Eq : out0' = List.map UInt32.toBitVec outs0.toList)
    (hOut1Eq : out1' = List.map UInt32.toBitVec arrO1.toList)
    (hLn0Eq : ln0' = List.map UInt32.toBitVec ln0.toList)
    (hLn1Eq : ln1' = List.map UInt32.toBitVec ln1.toList)
    (hPref1 : List.take (20 + 8 * hdr0.A) cec2Bs1 = List.take (20 + 8 * hdr0.A) cec2Bs)
    (hG0Bytes : List.take (8 * hdr0.A) (List.drop 20 cec2Bs) =
      u32sLE (List.flatMap (fun g => [g.1.toNat, g.2.toNat])
        (List.map (fun (r : UInt32 × UInt32) =>
          (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts r.1,
           remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts r.2)) ands0.toList)))
    (hG1Bytes : List.take (8 * hdr1.A) (List.drop (20 + 8 * hdr0.A) cec2Bs1) =
      u32sLE (List.flatMap (fun g => [g.1.toNat, g.2.toNat])
        (List.map (fun (r1, r0) =>
          (remapImplLit hdr0.I hdr0.L hdr0.A s3.n_pi_m.toNat rm r1,
           remapImplLit hdr0.I hdr0.L hdr0.A s3.n_pi_m.toNat rm r0)) ands1.toList)))
    (hRst : Fd19ResetCompatArrays lr0 lr1 rm hdr1.L)
    (hWp : s.work_ptr = d.work_ptr) (hWc : s.work_cap = d.work_cap)
    (hA0p : s.aig0_ptr = d.aig0_ptr) (hA1p : s.aig1_ptr = d.aig1_ptr)
    (hRmp : s.rmap_ptr = d.rmap_ptr)
    (hmPoPre : (fdArenaMem s4 cxPtr cec2Bs1 (fdPiValList rm hdr0.I)
      (fdRemap1LatchList hdr0.I hdr0.L rm) ln0' out0' ln1' out1' ⋆
      (bytesMem s4.aig0_ptr aig0Bs ⋆ bytesMem s4.aig1_ptr aig1Bs ⋆
        cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) mA1)
    (hPost : ∀ (res : BitVec 64) (workBs' : List UInt8) (m' : Mem 64),
      workBs'.length = d.work_cap.toNat →
      (res ≠ 0#64 → ∃ h0' h1' rm' p',
        res.toNat ≤ workBs'.length ∧ d.work_ptr ≠ 0#64 ∧ d.work_ptr.toNat % 8 = 0 ∧
        parseAiger19 aig0Bs = some h0' ∧ parseAiger19 aig1Bs = some h1' ∧
        h0'.cons.size = 0 ∧ h1'.cons.size = 0 ∧
        parseRMap rmapBs h0'.base.I h0'.base.L h1'.base.L = some rm' ∧
        ResetCompat h0'.base h1'.base rm' ∧
        buildStepMiterProb h0'.base h1'.base rm' = some p' ∧
        List.take res.toNat workBs' = encodeCecProbOf p') →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' →
      Q (res, ()) m') :
    wp Γ Q X (fd19EmitTailExpr cxPtr) mA1 := by
  dsimp only [fd19EmitTailExpr]
  rcases fd19InitOk_to_fdInitOk_fake hInit4 with ⟨aig0Fake, aig1Fake, hFdInit4⟩
  have hG0Wf := (parseAiger19_wf hP0).base_wf
  have hG1Wf := (parseAiger19_wf hP1).base_wf
  have hB0I : h0.base.I = hdr0.I := by rw [hBase0]
  have hB0L : h0.base.L = hdr0.L := by rw [hBase0]
  have hB0O : h0.base.O = hdr0.O := by rw [hBase0]
  have hB0A : h0.base.A = hdr0.A := by rw [hBase0]
  have hB1I : h1.base.I = hdr1.I := by rw [hBase1]
  have hB1L : h1.base.L = hdr1.L := by rw [hBase1]
  have hB1O : h1.base.O = hdr1.O := by rw [hBase1]
  have hB1A : h1.base.A = hdr1.A := by rw [hBase1]
  have hG0AndsSz : ands0.size = hdr0.A := by
    have h := hG0Wf.ands_sz; rw [hBase0] at h; exact h
  have hG1AndsSz : ands1.size = hdr1.A := by
    have h := hG1Wf.ands_sz; rw [hBase1] at h; exact h
  have hRstCompat : ResetCompat h0.base h1.base rm := by
    rw [← fd19ResetCompatArrays_iff_resetCompat, hBase0, hBase1]; exact hRst
  rcases fd19_buildStepMiterProb_some (g0 := h0.base) (g1 := h1.base) hInit4
    hB0I hB0L hB0O hB0A hB1I hB1L hB1O hB1A with ⟨p, hProb⟩
  apply wp_call_of_spec; apply hPo
  dsimp only [vals, Arg.val]
  refine ⟨s4, aig0Fake, aig1Fake, rmapBs, cec2Bs1, ln0', out0', ln1', out1',
    hdr0.toAigerHdr, hdr1.toAigerHdr, rm, h0.base, h1.base,
    (bytesMem s4.aig0_ptr aig0Bs ⋆ bytesMem s4.aig1_ptr aig1Bs ⋆
      cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R),
    hFdInit4, by rw [hBase0]; dsimp; exact hOut0Eq,
    by rw [hBase1]; dsimp; exact hOut1Eq, hG0Wf, hG1Wf,
    hB0I, hB0L, hB0O, hB0A, hB1I, hB1L, hB1O, hB1A, hmPoPre, ?_⟩
  intro cec2Bs2 mPo hCL2 hT20 hGatesPres hPoBytes _ hmPo
  have hSplitG := fd19_gates_split (xs := cec2Bs2.drop 20) (ys := cec2Bs1.drop 20)
    (n1 := 8 * hdr0.A) (n2 := 8 * hdr1.A)
    (by rw [hk4.n_gates_m, hNGM, Nat.mul_add] at hGatesPres; exact hGatesPres)
  have hG0Bytes2 : List.take (8 * hdr0.A) (List.drop 20 cec2Bs2) =
      u32sLE (List.flatMap (fun g => [g.1.toNat, g.2.toNat])
        (List.map (fun (r : UInt32 × UInt32) =>
          (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts r.1,
           remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts r.2)) ands0.toList)) := by
    rw [hSplitG.1, fd19_take_drop_prefix_gate0 hPref1, hG0Bytes]
  have hG1Bytes2 : List.take (8 * hdr1.A) (List.drop (20 + 8 * hdr0.A) cec2Bs2) =
      u32sLE (List.flatMap (fun g => [g.1.toNat, g.2.toNat])
        (List.map (fun (r1, r0) =>
          (remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm r1,
           remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm r0)) ands1.toList)) := by
    have hD : List.drop (20 + 8 * hdr0.A) cec2Bs2 =
        List.drop (8 * hdr0.A) (List.drop 20 cec2Bs2) := by
      rw [List.drop_drop, Nat.add_comm 20]
    have hD1 : List.drop (20 + 8 * hdr0.A) cec2Bs1 =
        List.drop (8 * hdr0.A) (List.drop 20 cec2Bs1) := by
      rw [List.drop_drop, Nat.add_comm 20]
    rw [hD, hSplitG.2, ← hD1, ← hk3.n_pi_m]; exact hG1Bytes
  have hInit5 : Fd19InitOk s4 cxPtr aig0Bs aig1Bs rmapBs cec2Bs2 (fdPiValList rm hdr0.I)
      (fdRemap1LatchList hdr0.I hdr0.L rm) ln0' out0' ln1' out1' hdr0 hdr1 rm :=
    fd19InitOk_with_bufs hInit4
      (hCL2.trans (hCL1.trans (by rw [hk4.cec2_len]; exact hCL)))
      hPiL hR1L hL0' hO0' hL1' hO1'
  have hPreEnc : List.take (20 + 8 * s4.n_gates_m.toNat + 8 * hdr0.O) cec2Bs2 =
      List.take (20 + 8 * s4.n_gates_m.toNat + 8 * hdr0.O) (encodeCecProbOf p) :=
    fd19_po_prefix_matches_encodeProb hInit5
      hB0I hB0L hB0O hB0A (by rw [hBase0]) hG0AndsSz
      hB1I hB1L hB1O hB1A (by rw [hBase1]) hG1AndsSz hProb
      hT20 (by rw [hk4.n_pi_m]; exact hG0Bytes2) (by rw [hk4.n_pi_m]; exact hG1Bytes2) hPoBytes
  rcases fd19InitOk_to_fdInitOk_fake hInit5 with ⟨aig0Fake2, aig1Fake2, hFdInit5⟩
  have hs4Rm : s4.rmap_ptr = d.rmap_ptr := hk4.rmap_ptr.trans hRmp
  have hmLatchPre : (bytesMem s4.rmap_ptr rmapBs ⋆ fdArenaMem s4 cxPtr cec2Bs2
      (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm) ln0' out0' ln1' out1' ⋆
      (bytesMem s4.aig0_ptr aig0Bs ⋆ bytesMem s4.aig1_ptr aig1Bs ⋆
        cecPairDescMem descPtr d ⋆ R)) mPo := by
    rw [hs4Rm]; exact sep_perm (by ac_rfl) hmPo
  apply wp_call_of_spec; apply hLatch
  dsimp only [vals, Arg.val]
  refine ⟨s4, aig0Fake2, aig1Fake2, rmapBs, cec2Bs2, ln0', out0', ln1', out1',
    hdr0.toAigerHdr, hdr1.toAigerHdr, rm, p, h0.base, h1.base,
    (bytesMem s4.aig0_ptr aig0Bs ⋆ bytesMem s4.aig1_ptr aig1Bs ⋆
      cecPairDescMem descPtr d ⋆ R),
    hFdInit5, by rw [hBase0]; dsimp; exact hLn0Eq,
    by rw [hBase1]; dsimp; exact hLn1Eq, hG0Wf, hG1Wf,
    hB0I, hB0L, hB0O, hB0A, hB1I, hB1L, hB1O, hB1A,
    hProb, hPreEnc, hmLatchPre, ?_⟩
  intro cec2Bs3 mFin hCEqEnc hmFin
  have t4_22 := hInit4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNG4 := t4_22.1
  have hNO4 := t4_22.2.1
  have hCL4 := t4_22.2.2.2.2.1
  have hCL3 : cec2Bs3.length = s4.cec2_len.toNat := by
    have hE := buildStepMiterProb_encode_eq hProb
      (by rw [hBase0]; exact hG0AndsSz.symm)
      (by rw [hBase1]; exact hG1AndsSz.symm) (hB1L ▸ hRmSz)
    rw [hCEqEnc, hE.1, hCL4, hNG4, hNO4, hB0O, hB0A, hB1A]
  have hInit6 : Fd19InitOk s4 cxPtr aig0Bs aig1Bs rmapBs cec2Bs3
      (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
      ln0' out0' ln1' out1' hdr0 hdr1 rm :=
    fd19InitOk_with_bufs hInit5 hCL3 hPiL hR1L hL0' hO0' hL1' hO1'
  rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [wp_load]; refine ⟨s4.cec2_len, fd19_load_cec2_len_mid hmFin, ?_⟩
  rw [wp_ret]; dsimp only [vals, Arg.val]
  rcases fd19_arena_collapse_mid hInit6 (hk4.work_ptr.trans hWp)
    (hk4.work_cap.trans hWc) (hk4.aig0_ptr.trans hA0p) (hk4.aig1_ptr.trans hA1p)
    hs4Rm hmFin with ⟨workBs', hWLen, hTakeWork, hmOut⟩
  refine hPost s4.cec2_len workBs' mFin hWLen ?_ hmOut
  intro _
  have hLenLe : s4.cec2_len.toNat ≤ workBs'.length := by
    have hTk := congrArg List.length hTakeWork
    rw [List.length_take, hCL3] at hTk
    rw [← hTk]; exact Nat.min_le_right _ _
  have hRmP : parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm := by
    rw [hB0I, hB0L, hB1L]; exact hInit4.2.2.2.2.1
  refine ⟨h0, h1, rm, p, hLenLe, (by rw [← hWp]; exact hWnz),
    (by rw [← hWp]; exact hW8), hP0, hP1, hC0, hC1, hRmP,
    hRstCompat, hProb, ?_⟩
  rw [← hCL3, hTakeWork, hCEqEnc]

private theorem fd19InitOk_step_pos0 {s s' : FdCtxState} {cxPtr p : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs cec2Bs' : List UInt8}
    {piVal r1Latch ln0 out0 ln1 out1 ln0' out0' ln1' out1' : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr19} {rm : RMap}
    (hs' : s' = { s with pos0 := p })
    (hInit : Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch ln0 out0 ln1 out1
      hdr0 hdr1 rm)
    (hCL : cec2Bs'.length = s'.cec2_len.toNat)
    (hPi : piVal.length = hdr0.I) (hR1 : r1Latch.length = hdr1.L)
    (hL0 : ln0'.length = hdr0.L) (hO0 : out0'.length = hdr0.O)
    (hL1 : ln1'.length = hdr1.L) (hO1 : out1'.length = hdr1.O) :
    Fd19InitOk s' cxPtr aig0Bs aig1Bs rmapBs cec2Bs' piVal r1Latch ln0' out0' ln1' out1'
      hdr0 hdr1 rm := by
  subst hs'
  exact fd19InitOk_with_bufs (fd19InitOk_with_pos0 hInit) hCL hPi hR1 hL0 hO0 hL1 hO1

private theorem fd19InitOk_step_pos0_only {s s' : FdCtxState} {cxPtr p : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch ln0 out0 ln1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr19} {rm : RMap}
    (hs' : s' = { s with pos0 := p })
    (hInit : Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch ln0 out0 ln1 out1
      hdr0 hdr1 rm) :
    Fd19InitOk s' cxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch ln0 out0 ln1 out1
      hdr0 hdr1 rm := by
  subst hs'; exact fd19InitOk_with_pos0 hInit

private theorem fd19InitOk_step_pos1 {s s' : FdCtxState} {cxPtr p : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs cec2Bs' : List UInt8}
    {piVal r1Latch ln0 out0 ln1 out1 ln0' out0' ln1' out1' : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr19} {rm : RMap}
    (hs' : s' = { s with pos1 := p })
    (hInit : Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch ln0 out0 ln1 out1
      hdr0 hdr1 rm)
    (hCL : cec2Bs'.length = s'.cec2_len.toNat)
    (hPi : piVal.length = hdr0.I) (hR1 : r1Latch.length = hdr1.L)
    (hL0 : ln0'.length = hdr0.L) (hO0 : out0'.length = hdr0.O)
    (hL1 : ln1'.length = hdr1.L) (hO1 : out1'.length = hdr1.O) :
    Fd19InitOk s' cxPtr aig0Bs aig1Bs rmapBs cec2Bs' piVal r1Latch ln0' out0' ln1' out1'
      hdr0 hdr1 rm := by
  subst hs'
  exact fd19InitOk_with_bufs (fd19InitOk_with_pos1 hInit) hCL hPi hR1 hL0 hO0 hL1 hO1

private theorem fd19InitOk_step_pos1_only {s s' : FdCtxState} {cxPtr p : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch ln0 out0 ln1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr19} {rm : RMap}
    (hs' : s' = { s with pos1 := p })
    (hInit : Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch ln0 out0 ln1 out1
      hdr0 hdr1 rm) :
    Fd19InitOk s' cxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch ln0 out0 ln1 out1
      hdr0 hdr1 rm := by
  subst hs'; exact fd19InitOk_with_pos1 hInit

private theorem fd19_pos_toNat_of_pos0 {s s' : FdCtxState} {pos len : Nat}
    (hs' : s' = { s with pos0 := BitVec.ofNat 64 pos }) (hLe : pos ≤ len) (hLt : len < 2 ^ 64) :
    s'.pos0.toNat = pos := by
  subst hs'; dsimp only
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hLe hLt)]

private theorem fd19_pos_toNat_of_pos1 {s s' : FdCtxState} {pos len : Nat}
    (hs' : s' = { s with pos1 := BitVec.ofNat 64 pos }) (hLe : pos ≤ len) (hLt : len < 2 ^ 64) :
    s'.pos1.toNat = pos := by
  subst hs'; dsimp only
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hLe hLt)]

private theorem fd19_step_stage1_wp (Γ : Env)
    (hLatches : Γ.Has "fd_parse_latches" fd19ParseLatchesSpec)
    (hOuts : Γ.Has "fd_parse_outs" fd19ParseOutsSpec)
    (hSkip : Γ.Has "fd19_skip_props" fd19SkipPropsSpec)
    (hAnds : Γ.Has "fd_emit_ands" fd19EmitAndsSpec)
    (hPo : Γ.Has "fd_emit_po_pairs" fdEmitPoPairsSpec)
    (hLatch : Γ.Has "fd_emit_latch_pairs" fdEmitLatchPairsSpec)
    (descPtr cxPtr : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
    (lnxt0 out0 lnxt1 out1 : List (BitVec 32))
    (s : FdCtxState) (hdr0 hdr1 : AigerHdr19) (rm : RMap)
    (h0 : Aiger19) (ln0 : Array UInt32) (lr0 : Array LatchReset)
    (outs0 : Array UInt32) (ands0 : Array (UInt32 × UInt32))
    (lr1 : Array LatchReset) (ln1 : Array UInt32) (p21 : Nat)
    (R : Mem 64 → Prop) (Q : Post [i64]) (X : XPost) (m : Mem 64)
    (hInit : Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
      (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
      lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm)
    (hP0 : parseAiger19 aig0Bs = some h0) (hC0 : h0.cons.size = 0)
    (hBase0 : h0.base = AigerSeq.mk hdr0.I hdr0.L hdr0.O hdr0.A ln0 lr0 outs0 ands0)
    (hOut0Eq : out0 = List.map UInt32.toBitVec outs0.toList)
    (hLnxt0Eq : lnxt0 = List.map UInt32.toBitVec ln0.toList)
    (hG0Bytes : List.take (8 * hdr0.A) (List.drop 20 cec2Bs) =
      u32sLE (List.flatMap (fun g => [g.1.toNat, g.2.toNat])
        (List.map (fun (r : UInt32 × UInt32) =>
          (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts r.1,
           remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts r.2)) ands0.toList)))
    (hHdr1 : parseAigerHdr19 aig1Bs = some (hdr1, s.pos1.toNat))
    (hLat1Init : parseLatchesAux aig1Bs hdr1.I hdr1.M hdr1.L 0 s.pos1.toNat #[] #[] =
      some (ln1, lr1, p21))
    (hRst : Fd19ResetCompatArrays lr0 lr1 rm hdr1.L)
    (hWp : s.work_ptr = d.work_ptr) (hWc : s.work_cap = d.work_cap)
    (hA0p : s.aig0_ptr = d.aig0_ptr) (hA1p : s.aig1_ptr = d.aig1_ptr)
    (hRmp : s.rmap_ptr = d.rmap_ptr)
    (hm : (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
      (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R) ⋆
      fdArenaMem s cxPtr cec2Bs (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
        lnxt0 out0 lnxt1 out1) m)
    (hPost : ∀ (res : BitVec 64) (workBs' : List UInt8) (m' : Mem 64),
      workBs'.length = d.work_cap.toNat →
      (res ≠ 0#64 → ∃ h0' h1' rm' p',
        res.toNat ≤ workBs'.length ∧ d.work_ptr ≠ 0#64 ∧ d.work_ptr.toNat % 8 = 0 ∧
        parseAiger19 aig0Bs = some h0' ∧ parseAiger19 aig1Bs = some h1' ∧
        h0'.cons.size = 0 ∧ h1'.cons.size = 0 ∧
        parseRMap rmapBs h0'.base.I h0'.base.L h1'.base.L = some rm' ∧
        ResetCompat h0'.base h1'.base rm' ∧
        buildStepMiterProb h0'.base h1'.base rm' = some p' ∧
        List.take res.toNat workBs' = encodeCecProbOf p') →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' →
      Q (res, ()) m') :
    wp Γ Q X (fd19Stage1Expr cxPtr) m := by
  dsimp only [fd19Stage1Expr]
  have hHdr1P := parseAigerHdr19_props hHdr1
  have hP1InitLe : s.pos1.toNat ≤ aig1Bs.length := hHdr1P.2.2.2.2.2.2.2.1
  have hC1Eq : hdr1.C = 0 := hInit.2.2.2.1
  rcases fd19InitOk_lens hInit with ⟨hCL, hPiL, hR1L, hL0L, hO0L, hL1L, hO1L,
    _, _, hNGM, hRmSz, _, hWnz, hW8, _, hLenA1Lt⟩
  have hRet0 : ∀ workBs' m', workBs'.length = d.work_cap.toNat →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun workBs' m' hL hm' => hPost 0#64 workBs' m' hL (fun h => absurd rfl h) hm'
  apply wp_call_of_spec; apply hLatches
  dsimp only [vals, Arg.val]
  refine ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs, fdPiValList rm hdr0.I,
    fdRemap1LatchList hdr0.I hdr0.L rm, lnxt0, out0, lnxt1, out1, hdr0, hdr1, rm,
    (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R), hInit,
    sep_perm (by ac_rfl) hm, ?_⟩
  intro okL1 s1 ln0' ln1' mL1 hLT hLF hL0' hL1' hmL1
  rw [wp_jnz]; constructor
  · intro hOkL1
    dsimp only [Arg.val] at hOkL1
    rcases hLT hOkL1 with ⟨arrL1, lrst1, pos2_1, hParseL1, hs1, hLn1Eq, hLn0Eq⟩
    have hDetL1 : arrL1 = ln1 ∧ lrst1 = lr1 ∧ pos2_1 = p21 := by
      rw [hLat1Init] at hParseL1; simp at hParseL1
      exact ⟨hParseL1.1.symm, hParseL1.2.1.symm, hParseL1.2.2.symm⟩
    rcases hDetL1 with ⟨hLnDet1, hLrDet1, hP21⟩
    rw [hLnDet1, hLrDet1, hP21] at hParseL1
    rw [hP21] at hs1
    rw [hLnDet1] at hLn1Eq
    have hk1 : FdCtxKeep s1 s := FdCtxKeep.of_pos1 hs1
    have hP2Le : p21 ≤ aig1Bs.length :=
      parseLatchesAux_pos_le aig1Bs hdr1.I hdr1.M hdr1.L hdr1.L 0 s.pos1.toNat #[] #[]
        ln1 lr1 p21 (Nat.le_refl _) hP1InitLe hParseL1
    have hs1Pos1 : s1.pos1.toNat = p21 := fd19_pos_toNat_of_pos1 hs1 hP2Le hLenA1Lt
    have hInit1 := fd19InitOk_step_pos1 hs1 hInit (by rw [hk1.cec2_len]; exact hCL)
      hPiL hR1L hL0' hO0L hL1' hO1L
    apply wp_call_of_spec; apply hOuts
    dsimp only [vals, Arg.val]
    refine ⟨s1, aig0Bs, aig1Bs, rmapBs, cec2Bs, fdPiValList rm hdr0.I,
      fdRemap1LatchList hdr0.I hdr0.L rm, ln0', out0, ln1', out1, hdr0, hdr1, rm,
      (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R), hInit1,
      (by rw [hk1.aig0_ptr, hk1.aig1_ptr]; exact hmL1), ?_⟩
    intro okO1 s2 out0' out1' mO1 hOT hOF hO0' hO1' hmO1
    rw [wp_jnz]; constructor
    · intro hOkO1
      dsimp only [Arg.val] at hOkO1
      rcases hOT hOkO1 with ⟨arrO1, pos3_1, hParseO1, hs2, hOut1Eq, hOut0Keep⟩
      rw [hs1Pos1] at hParseO1
      have hk21 : FdCtxKeep s2 s1 := FdCtxKeep.of_pos1 hs2
      have hk2 : FdCtxKeep s2 s := hk21.trans hk1
      have hP3Le : pos3_1 ≤ aig1Bs.length :=
        parseAigOutsAux_pos_le aig1Bs hdr1.M hdr1.O p21 #[] arrO1 pos3_1 hP2Le hParseO1
      have hs2Pos1 : s2.pos1.toNat = pos3_1 := fd19_pos_toNat_of_pos1 hs2 hP3Le hLenA1Lt
      have hInit2 := fd19InitOk_step_pos1 hs2 hInit1 (by rw [hk2.cec2_len]; exact hCL)
        hPiL hR1L hL0' hO0' hL1' hO1'
      apply wp_call_of_spec; apply hSkip
      dsimp only [vals, Arg.val]
      refine ⟨s2, aig0Bs, aig1Bs, rmapBs, cec2Bs, fdPiValList rm hdr0.I,
        fdRemap1LatchList hdr0.I hdr0.L rm, ln0', out0', ln1', out1', hdr0, hdr1, rm,
        (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R), hInit2,
        (by rw [hk21.aig0_ptr, hk21.aig1_ptr]; exact hmO1), ?_⟩
      intro okS1 s3 mS1 hST hSF hmS1
      rw [wp_jnz]; constructor
      · intro hOkS1
        dsimp only [Arg.val] at hOkS1
        rcases hST hOkS1 with ⟨bad1, jSz1, justice1, fair1, p4_1, p6_1, p7_1, p8_1,
          hB1, hJS1, hJL1, hF1, hs3⟩
        rw [hs2Pos1] at hB1
        have hk32 : FdCtxKeep s3 s2 := FdCtxKeep.of_pos1 hs3
        have hk3 : FdCtxKeep s3 s := hk32.trans hk2
        have hP4Le : p4_1 ≤ aig1Bs.length :=
          parseAigOutsAux_pos_le aig1Bs hdr1.M hdr1.B pos3_1 #[] bad1 p4_1 hP3Le hB1
        have hP6Le : p6_1 ≤ aig1Bs.length :=
          parseJusticeSizesAux_pos_le aig1Bs hdr1.J p4_1 #[] jSz1 p6_1 hP4Le hJS1
        have hP7Le : p7_1 ≤ aig1Bs.length :=
          parseJusticeLitsAux_pos_le aig1Bs hdr1.M jSz1 jSz1.size 0 p6_1 #[] justice1 p7_1
            (Nat.le_refl _) hP6Le hJL1
        have hP8Le : p8_1 ≤ aig1Bs.length :=
          parseAigOutsAux_pos_le aig1Bs hdr1.M hdr1.F p7_1 #[] fair1 p8_1 hP7Le hF1
        have hs3Pos1 : s3.pos1.toNat = p8_1 := fd19_pos_toNat_of_pos1 hs3 hP8Le hLenA1Lt
        have hInit3 := fd19InitOk_step_pos1_only hs3 hInit2
        apply wp_call_of_spec; apply hAnds
        dsimp only [vals, Arg.val]
        refine ⟨s3, aig0Bs, aig1Bs, rmapBs, cec2Bs, ln0', out0', ln1', out1', hdr0, hdr1, rm,
          (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R), hInit3,
          (by rw [hk32.aig0_ptr, hk32.aig1_ptr]; exact hmS1), ?_⟩
        intro okA1 s4 cec2Bs1 mA1 hCL1 hAT hAF hmA1
        rw [wp_jnz]; constructor
        · intro hOkA1
          dsimp only [Arg.val] at hOkA1
          rcases hAT hOkA1 with ⟨ands1, pos9_1, hParseA1, hs4, hPref1, hG1Bytes, _⟩
          rw [hs3Pos1] at hParseA1
          have hk43 : FdCtxKeep s4 s3 := FdCtxKeep.of_pos1 hs4
          have hk4 : FdCtxKeep s4 s := hk43.trans hk3
          rcases parseAiger19_of_stages hHdr1 hC1Eq hParseL1 hParseO1 hB1 hJS1 hJL1
            hF1 hParseA1 with ⟨h1, hP1, hC1, hBase1⟩
          have hInit4 := fd19InitOk_step_pos1 hs4 hInit3
            (hCL1.trans (by rw [hk4.cec2_len]; exact hCL)) hPiL hR1L hL0' hO0' hL1' hO1'
          have hmPoPre : (fdArenaMem s4 cxPtr cec2Bs1 (fdPiValList rm hdr0.I)
              (fdRemap1LatchList hdr0.I hdr0.L rm) ln0' out0' ln1' out1' ⋆
              (bytesMem s4.aig0_ptr aig0Bs ⋆ bytesMem s4.aig1_ptr aig1Bs ⋆
                cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) mA1 := by
            rw [hk43.aig0_ptr, hk43.aig1_ptr]; exact sep_perm (by ac_rfl) hmA1
          exact fd19_step_tail_wp Γ hPo hLatch descPtr cxPtr d aig0Bs aig1Bs rmapBs
            cec2Bs cec2Bs1 ln0' out0' ln1' out1' s s3 s4 hdr0 hdr1 rm h0 h1
            ln0 lr0 outs0 ands0 ln1 lr1 arrO1 ands1 R Q X mA1
            hInit4 hk3 hk4 hCL hCL1 hPiL hR1L hL0' hO0' hL1' hO1' hNGM hRmSz hWnz hW8
            hP0 hC0 hBase0 hP1 hC1 hBase1 (hOut0Keep.trans hOut0Eq) hOut1Eq
            (hLn0Eq.trans hLnxt0Eq) hLn1Eq hPref1 hG0Bytes hG1Bytes hRst
            hWp hWc hA0p hA1p hRmp hmPoPre hPost
        · intro hNoA1
          dsimp only [Arg.val] at hNoA1
          have hFA1 : okA1 = false := Bool.eq_false_iff.mpr
            (fun hT => by rw [hT] at hNoA1; exact Bool.noConfusion hNoA1)
          rw [hAF hFA1] at hmA1
          have hInitF := fd19InitOk_with_bufs hInit3
            (hCL1.trans (by rw [hk3.cec2_len]; exact hCL)) hPiL hR1L hL0' hO0' hL1' hO1'
          rw [wp_ret]
          exact fd19_step_collapse_ret0 hInitF (hk3.work_ptr.trans hWp)
            (hk3.work_cap.trans hWc) (hk3.aig0_ptr.trans hA0p)
            (hk3.aig1_ptr.trans hA1p) (hk3.rmap_ptr.trans hRmp)
            (sep_perm (by ac_rfl) hmA1) hRet0
      · intro hNoS1
        dsimp only [Arg.val] at hNoS1
        have hFS1 : okS1 = false := Bool.eq_false_iff.mpr
          (fun hT => by rw [hT] at hNoS1; exact Bool.noConfusion hNoS1)
        rw [hSF hFS1] at hmS1
        rw [wp_ret]
        exact fd19_step_collapse_ret0 hInit2 (hk2.work_ptr.trans hWp)
          (hk2.work_cap.trans hWc) (hk2.aig0_ptr.trans hA0p)
          (hk2.aig1_ptr.trans hA1p) (hk2.rmap_ptr.trans hRmp)
          (sep_perm (by ac_rfl) hmS1) hRet0
    · intro hNoO1
      dsimp only [Arg.val] at hNoO1
      have hFO1 : okO1 = false := Bool.eq_false_iff.mpr
        (fun hT => by rw [hT] at hNoO1; exact Bool.noConfusion hNoO1)
      rw [hOF hFO1] at hmO1
      have hInitF := fd19InitOk_with_bufs hInit1 (by rw [hk1.cec2_len]; exact hCL)
        hPiL hR1L hL0' hO0' hL1' hO1'
      rw [wp_ret]
      exact fd19_step_collapse_ret0 hInitF (hk1.work_ptr.trans hWp) (hk1.work_cap.trans hWc)
        (hk1.aig0_ptr.trans hA0p) (hk1.aig1_ptr.trans hA1p) (hk1.rmap_ptr.trans hRmp)
        (sep_perm (by ac_rfl) hmO1) hRet0
  · intro hNoL1
    dsimp only [Arg.val] at hNoL1
    have hF1 : okL1 = false := Bool.eq_false_iff.mpr
      (fun hT => by rw [hT] at hNoL1; exact Bool.noConfusion hNoL1)
    rw [hLF hF1] at hmL1
    have hInitF := fd19InitOk_with_bufs hInit hCL hPiL hR1L hL0' hO0L hL1' hO1L
    rw [wp_ret]
    exact fd19_step_collapse_ret0 hInitF hWp hWc hA0p hA1p hRmp (sep_perm (by ac_rfl) hmL1) hRet0

private theorem fd19_step_stage0_wp (Γ : Env)
    (hLatches : Γ.Has "fd_parse_latches" fd19ParseLatchesSpec)
    (hOuts : Γ.Has "fd_parse_outs" fd19ParseOutsSpec)
    (hSkip : Γ.Has "fd19_skip_props" fd19SkipPropsSpec)
    (hAnds : Γ.Has "fd_emit_ands" fd19EmitAndsSpec)
    (hPo : Γ.Has "fd_emit_po_pairs" fdEmitPoPairsSpec)
    (hLatch : Γ.Has "fd_emit_latch_pairs" fdEmitLatchPairsSpec)
    (descPtr cxPtr : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
    (lnxt0 out0 lnxt1 out1 : List (BitVec 32))
    (s : FdCtxState) (hdr0 hdr1 : AigerHdr19) (rm : RMap)
    (ln0 : Array UInt32) (lr0 : Array LatchReset) (p20 : Nat)
    (ln1 : Array UInt32) (lr1 : Array LatchReset) (p21 : Nat)
    (R : Mem 64 → Prop) (Q : Post [i64]) (X : XPost) (m : Mem 64)
    (hInit : Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
      (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
      lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm)
    (hHdr0 : parseAigerHdr19 aig0Bs = some (hdr0, s.pos0.toNat))
    (hHdr1 : parseAigerHdr19 aig1Bs = some (hdr1, s.pos1.toNat))
    (hLat0Init : parseLatchesAux aig0Bs hdr0.I hdr0.M hdr0.L 0 s.pos0.toNat #[] #[] =
      some (ln0, lr0, p20))
    (hLat1Init : parseLatchesAux aig1Bs hdr1.I hdr1.M hdr1.L 0 s.pos1.toNat #[] #[] =
      some (ln1, lr1, p21))
    (hRst : Fd19ResetCompatArrays lr0 lr1 rm hdr1.L)
    (hWp : s.work_ptr = d.work_ptr) (hWc : s.work_cap = d.work_cap)
    (hA0p : s.aig0_ptr = d.aig0_ptr) (hA1p : s.aig1_ptr = d.aig1_ptr)
    (hRmp : s.rmap_ptr = d.rmap_ptr)
    (hm : (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
      (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R) ⋆
      fdArenaMem s cxPtr cec2Bs (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
        lnxt0 out0 lnxt1 out1) m)
    (hPost : ∀ (res : BitVec 64) (workBs' : List UInt8) (m' : Mem 64),
      workBs'.length = d.work_cap.toNat →
      (res ≠ 0#64 → ∃ h0' h1' rm' p',
        res.toNat ≤ workBs'.length ∧ d.work_ptr ≠ 0#64 ∧ d.work_ptr.toNat % 8 = 0 ∧
        parseAiger19 aig0Bs = some h0' ∧ parseAiger19 aig1Bs = some h1' ∧
        h0'.cons.size = 0 ∧ h1'.cons.size = 0 ∧
        parseRMap rmapBs h0'.base.I h0'.base.L h1'.base.L = some rm' ∧
        ResetCompat h0'.base h1'.base rm' ∧
        buildStepMiterProb h0'.base h1'.base rm' = some p' ∧
        List.take res.toNat workBs' = encodeCecProbOf p') →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' →
      Q (res, ()) m') :
    wp Γ Q X (fd19Stage0Expr cxPtr) m := by
  dsimp only [fd19Stage0Expr]
  have hHdr0P := parseAigerHdr19_props hHdr0
  have hP0InitLe : s.pos0.toNat ≤ aig0Bs.length := hHdr0P.2.2.2.2.2.2.2.1
  rcases fd19InitOk_lens hInit with ⟨hCL, hPiL, hR1L, hL0L, hO0L, hL1L, hO1L,
    _, _, _, _, _, _, _, hLenA0Lt, _⟩
  have hC0Eq : hdr0.C = 0 := hInit.2.2.1
  have hRet0 : ∀ workBs' m', workBs'.length = d.work_cap.toNat →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun workBs' m' hL hm' => hPost 0#64 workBs' m' hL (fun h => absurd rfl h) hm'
  apply wp_call_of_spec; apply hLatches
  dsimp only [vals, Arg.val]
  refine ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs, fdPiValList rm hdr0.I,
    fdRemap1LatchList hdr0.I hdr0.L rm, lnxt0, out0, lnxt1, out1, hdr0, hdr1, rm,
    (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R), hInit,
    sep_perm (by ac_rfl) hm, ?_⟩
  intro okL0 s1 ln0' ln1' mL0 hLT hLF hL0' hL1' hmL0
  rw [wp_jnz]; constructor
  · intro hOkL0
    dsimp only [Arg.val] at hOkL0
    rcases hLT hOkL0 with ⟨arrL0, lrst0, pos2_0, hParseL0, hs1, hLn0Eq, _⟩
    have hDetL0 : arrL0 = ln0 ∧ lrst0 = lr0 ∧ pos2_0 = p20 := by
      rw [hLat0Init] at hParseL0; simp at hParseL0
      exact ⟨hParseL0.1.symm, hParseL0.2.1.symm, hParseL0.2.2.symm⟩
    rcases hDetL0 with ⟨hLnDet0, hLrDet0, hP20⟩
    rw [hLnDet0, hLrDet0, hP20] at hParseL0
    rw [hP20] at hs1
    rw [hLnDet0] at hLn0Eq
    obtain ⟨hk1, hp1_1⟩ := FdCtxKeep.of_pos0 hs1
    have hP2Le : p20 ≤ aig0Bs.length :=
      parseLatchesAux_pos_le aig0Bs hdr0.I hdr0.M hdr0.L hdr0.L 0 s.pos0.toNat #[] #[]
        ln0 lr0 p20 (Nat.le_refl _) hP0InitLe hParseL0
    have hs1Pos0 : s1.pos0.toNat = p20 := fd19_pos_toNat_of_pos0 hs1 hP2Le hLenA0Lt
    have hInit1 := fd19InitOk_step_pos0 hs1 hInit (by rw [hk1.cec2_len]; exact hCL)
      hPiL hR1L hL0' hO0L hL1' hO1L
    apply wp_call_of_spec; apply hOuts
    dsimp only [vals, Arg.val]
    refine ⟨s1, aig0Bs, aig1Bs, rmapBs, cec2Bs, fdPiValList rm hdr0.I,
      fdRemap1LatchList hdr0.I hdr0.L rm, ln0', out0, ln1', out1, hdr0, hdr1, rm,
      (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R), hInit1,
      (by rw [hk1.aig0_ptr, hk1.aig1_ptr]; exact hmL0), ?_⟩
    intro okO0 s2 out0' out1' mO0 hOT hOF hO0' hO1' hmO0
    rw [wp_jnz]; constructor
    · intro hOkO0
      dsimp only [Arg.val] at hOkO0
      rcases hOT hOkO0 with ⟨arrO0, pos3_0, hParseO0, hs2, hOut0Eq, _⟩
      rw [hs1Pos0] at hParseO0
      obtain ⟨hk21, hp1_2⟩ := FdCtxKeep.of_pos0 hs2
      have hk2 : FdCtxKeep s2 s := hk21.trans hk1
      have hP3Le : pos3_0 ≤ aig0Bs.length :=
        parseAigOutsAux_pos_le aig0Bs hdr0.M hdr0.O p20 #[] arrO0 pos3_0 hP2Le hParseO0
      have hs2Pos0 : s2.pos0.toNat = pos3_0 := fd19_pos_toNat_of_pos0 hs2 hP3Le hLenA0Lt
      have hInit2 := fd19InitOk_step_pos0 hs2 hInit1 (by rw [hk2.cec2_len]; exact hCL)
        hPiL hR1L hL0' hO0' hL1' hO1'
      apply wp_call_of_spec; apply hSkip
      dsimp only [vals, Arg.val]
      refine ⟨s2, aig0Bs, aig1Bs, rmapBs, cec2Bs, fdPiValList rm hdr0.I,
        fdRemap1LatchList hdr0.I hdr0.L rm, ln0', out0', ln1', out1', hdr0, hdr1, rm,
        (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R), hInit2,
        (by rw [hk21.aig0_ptr, hk21.aig1_ptr]; exact hmO0), ?_⟩
      intro okS0 s3 mS0 hST hSF hmS0
      rw [wp_jnz]; constructor
      · intro hOkS0
        dsimp only [Arg.val] at hOkS0
        rcases hST hOkS0 with ⟨bad0, jSz0, justice0, fair0, p4_0, p6_0, p7_0, p8_0,
          hB0, hJS0, hJL0, hF0, hs3⟩
        rw [hs2Pos0] at hB0
        obtain ⟨hk32, hp1_3⟩ := FdCtxKeep.of_pos0 hs3
        have hk3 : FdCtxKeep s3 s := hk32.trans hk2
        have hP4Le : p4_0 ≤ aig0Bs.length :=
          parseAigOutsAux_pos_le aig0Bs hdr0.M hdr0.B pos3_0 #[] bad0 p4_0 hP3Le hB0
        have hP6Le : p6_0 ≤ aig0Bs.length :=
          parseJusticeSizesAux_pos_le aig0Bs hdr0.J p4_0 #[] jSz0 p6_0 hP4Le hJS0
        have hP7Le : p7_0 ≤ aig0Bs.length :=
          parseJusticeLitsAux_pos_le aig0Bs hdr0.M jSz0 jSz0.size 0 p6_0 #[] justice0 p7_0
            (Nat.le_refl _) hP6Le hJL0
        have hP8Le : p8_0 ≤ aig0Bs.length :=
          parseAigOutsAux_pos_le aig0Bs hdr0.M hdr0.F p7_0 #[] fair0 p8_0 hP7Le hF0
        have hs3Pos0 : s3.pos0.toNat = p8_0 := fd19_pos_toNat_of_pos0 hs3 hP8Le hLenA0Lt
        have hInit3 := fd19InitOk_step_pos0_only hs3 hInit2
        apply wp_call_of_spec; apply hAnds
        dsimp only [vals, Arg.val]
        refine ⟨s3, aig0Bs, aig1Bs, rmapBs, cec2Bs, ln0', out0', ln1', out1', hdr0, hdr1, rm,
          (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R), hInit3,
          (by rw [hk32.aig0_ptr, hk32.aig1_ptr]; exact hmS0), ?_⟩
        intro okA0 s4 cec2Bs1 mA0 hCL1 hAT hAF hmA0
        rw [wp_jnz]; constructor
        · intro hOkA0
          dsimp only [Arg.val] at hOkA0
          rcases hAT hOkA0 with ⟨ands0, pos9_0, hParseA0, hs4, _, hG0Bytes, _⟩
          rw [hs3Pos0] at hParseA0
          obtain ⟨hk43, hp1_4⟩ := FdCtxKeep.of_pos0 hs4
          have hk4 : FdCtxKeep s4 s := hk43.trans hk3
          have hs4Pos1 : s4.pos1 = s.pos1 :=
            hp1_4.trans (hp1_3.trans (hp1_2.trans hp1_1))
          rcases parseAiger19_of_stages hHdr0 hC0Eq hParseL0 hParseO0 hB0 hJS0 hJL0
            hF0 hParseA0 with ⟨h0, hP0, hC0, hBase0⟩
          have hInit4 := fd19InitOk_step_pos0 hs4 hInit3
            (hCL1.trans (by rw [hk4.cec2_len]; exact hCL)) hPiL hR1L hL0' hO0' hL1' hO1'
          refine fd19_step_stage1_wp Γ hLatches hOuts hSkip hAnds hPo hLatch
            descPtr cxPtr d aig0Bs aig1Bs rmapBs cec2Bs1 ln0' out0' ln1' out1' s4 hdr0 hdr1 rm
            h0 ln0 lr0 arrO0 ands0 lr1 ln1 p21 R Q X mA0 hInit4 hP0 hC0 hBase0 hOut0Eq hLn0Eq
            (by rw [hk4.n_pi_m, ← hk3.n_pi_m]; exact hG0Bytes)
            (by rw [hs4Pos1]; exact hHdr1)
            (by rw [hs4Pos1]; exact hLat1Init)
            hRst (hk4.work_ptr.trans hWp) (hk4.work_cap.trans hWc)
            (hk4.aig0_ptr.trans hA0p) (hk4.aig1_ptr.trans hA1p) (hk4.rmap_ptr.trans hRmp)
            (by rw [hk43.aig0_ptr, hk43.aig1_ptr]; exact sep_perm (by ac_rfl) hmA0) hPost
        · intro hNoA0
          dsimp only [Arg.val] at hNoA0
          have hFA0 : okA0 = false := Bool.eq_false_iff.mpr
            (fun hT => by rw [hT] at hNoA0; exact Bool.noConfusion hNoA0)
          rw [hAF hFA0] at hmA0
          have hInitF := fd19InitOk_with_bufs hInit3
            (hCL1.trans (by rw [hk3.cec2_len]; exact hCL)) hPiL hR1L hL0' hO0' hL1' hO1'
          rw [wp_ret]
          exact fd19_step_collapse_ret0 hInitF (hk3.work_ptr.trans hWp)
            (hk3.work_cap.trans hWc) (hk3.aig0_ptr.trans hA0p)
            (hk3.aig1_ptr.trans hA1p) (hk3.rmap_ptr.trans hRmp)
            (sep_perm (by ac_rfl) hmA0) hRet0
      · intro hNoS0
        dsimp only [Arg.val] at hNoS0
        have hFS0 : okS0 = false := Bool.eq_false_iff.mpr
          (fun hT => by rw [hT] at hNoS0; exact Bool.noConfusion hNoS0)
        rw [hSF hFS0] at hmS0
        rw [wp_ret]
        exact fd19_step_collapse_ret0 hInit2 (hk2.work_ptr.trans hWp)
          (hk2.work_cap.trans hWc) (hk2.aig0_ptr.trans hA0p)
          (hk2.aig1_ptr.trans hA1p) (hk2.rmap_ptr.trans hRmp)
          (sep_perm (by ac_rfl) hmS0) hRet0
    · intro hNoO0
      dsimp only [Arg.val] at hNoO0
      have hFO0 : okO0 = false := Bool.eq_false_iff.mpr
        (fun hT => by rw [hT] at hNoO0; exact Bool.noConfusion hNoO0)
      rw [hOF hFO0] at hmO0
      have hInitF := fd19InitOk_with_bufs hInit1 (by rw [hk1.cec2_len]; exact hCL)
        hPiL hR1L hL0' hO0' hL1' hO1'
      rw [wp_ret]
      exact fd19_step_collapse_ret0 hInitF (hk1.work_ptr.trans hWp) (hk1.work_cap.trans hWc)
        (hk1.aig0_ptr.trans hA0p) (hk1.aig1_ptr.trans hA1p) (hk1.rmap_ptr.trans hRmp)
        (sep_perm (by ac_rfl) hmO0) hRet0
  · intro hNoL0
    dsimp only [Arg.val] at hNoL0
    have hF0 : okL0 = false := Bool.eq_false_iff.mpr
      (fun hT => by rw [hT] at hNoL0; exact Bool.noConfusion hNoL0)
    rw [hLF hF0] at hmL0
    have hInitF := fd19InitOk_with_bufs hInit hCL hPiL hR1L hL0' hO0L hL1' hO1L
    rw [wp_ret]
    exact fd19_step_collapse_ret0 hInitF hWp hWc hA0p hA1p hRmp (sep_perm (by ac_rfl) hmL0) hRet0

/-- Full WP soundness of `cec_build_aiger19_step_miter` against `cecBuildAiger19StepMiterSpec`. -/
public theorem cec_build_aiger19_step_miter_wp (Γ : Env)
    (hInit : Γ.Has "fd19_init_ctx" fd19InitCtxSpec)
    (hFill : Γ.Has "fd_fill_tables" fdFillTablesSpec)
    (hLatches : Γ.Has "fd_parse_latches" fd19ParseLatchesSpec)
    (hOuts : Γ.Has "fd_parse_outs" fd19ParseOutsSpec)
    (hSkip : Γ.Has "fd19_skip_props" fd19SkipPropsSpec)
    (hAnds : Γ.Has "fd_emit_ands" fd19EmitAndsSpec)
    (hPo : Γ.Has "fd_emit_po_pairs" fdEmitPoPairsSpec)
    (hLatch : Γ.Has "fd_emit_latch_pairs" fdEmitLatchPairsSpec)
    (xs : Tup Val [i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    cecBuildAiger19StepMiterSpec xs m Q X →
      Func.wp Γ cec_build_aiger19_step_miter_body xs m Q X := by
  rcases xs with ⟨descPtr, ⟨⟩⟩
  rintro ⟨d, aig0Bs, aig1Bs, rmapBs, workBs, R, hDescNz, hA0Len, hA1Len, hRmLen, hWLen, hm, hQ⟩
  dsimp only [Func.wp, cec_build_aiger19_step_miter_body]
  apply wp_call_of_spec; apply hInit
  dsimp only [vals, Arg.val]
  refine ⟨d, aig0Bs, aig1Bs, rmapBs, workBs, R,
    hDescNz, hA0Len, hA1Len, hRmLen, hWLen, hm, ?_, ?_⟩
  · intro workBs' m0 hW0 hm0
    apply wp_let_cmp (hm := rfl); · rfl
    rw [liftCmp_eq_i64, wp_jnz]; constructor
    · intro _; rw [wp_ret]
      exact hQ 0#64 workBs' m0 hW0 (fun h => absurd rfl h) hm0
    · intro hNe0
      dsimp only [Arg.val] at hNe0
      simp at hNe0
  · intro cxPtr s cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm
      ln0 lr0 p20 ln1 lr1 p21 m1 hCxNz hInitOk hHdr0 hHdr1 hLat0Init hLat1Init hRst
      hWp hWc hA0p hA1p hRmp hm1
    apply wp_let_cmp (hm := rfl); · rfl
    rw [liftCmp_eq_i64, wp_jnz]; constructor
    · intro hEq0
      dsimp only [Arg.val] at hEq0
      have hCx0 : cxPtr = 0#64 := beq_iff_eq.mp hEq0
      exact absurd hCx0 hCxNz
    · intro _
      rcases fd19InitOk_to_fdInitOk_fake hInitOk with ⟨aig0Fake, aig1Fake, hFdInitOk⟩
      have hmFill : (bytesMem s.rmap_ptr rmapBs ⋆
          fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆
          (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
            cecPairDescMem descPtr d ⋆ R)) m1 := by
        rw [hA0p, hA1p, hRmp]
        exact sep_perm (by ac_rfl) hm1
      apply wp_call_of_spec; apply hFill
      dsimp only [vals, Arg.val]
      refine ⟨s, rmapBs, cec2Bs, piVal, r1Latch, lnxt0, out0, lnxt1, out1,
        hdr0.toAigerHdr, hdr1.toAigerHdr, rm, aig0Fake, aig1Fake,
        (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          cecPairDescMem descPtr d ⋆ R), hFdInitOk, hmFill, ?_⟩
      intro m2 hm2
      rcases fd19InitOk_lens hInitOk with ⟨hCL, _, _, hL0L, hO0L, hL1L, hO1L, _, _, _, hRmSz, _⟩
      have hInitFilled : Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
          (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
          lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm :=
        fd19InitOk_with_bufs hInitOk hCL (fd19_piVal_length rm hdr0.I)
          (fd19_remap1Latch_length hdr0.I hdr0.L hdr1.L rm hRmSz) hL0L hO0L hL1L hO1L
      have hmSt0 : (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R) ⋆
          fdArenaMem s cxPtr cec2Bs (fdPiValList rm hdr0.I)
            (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1) m2 := by
        rw [hRmp] at hm2
        exact sep_perm (by ac_rfl) hm2
      exact fd19_step_stage0_wp Γ hLatches hOuts hSkip hAnds hPo hLatch
        descPtr cxPtr d aig0Bs aig1Bs rmapBs cec2Bs lnxt0 out0 lnxt1 out1
        s hdr0 hdr1 rm ln0 lr0 p20 ln1 lr1 p21 R Q X m2
        hInitFilled hHdr0 hHdr1 hLat0Init hLat1Init hRst hWp hWc hA0p hA1p hRmp hmSt0 hQ

/-- Full WP soundness of `cec_check_aiger19_pair` against `cecCheckAiger19PairSpec`. -/
public theorem cec_check_aiger19_pair_wp (Γ : Env)
    (hBuild : Γ.Has "cec_build_aiger19_step_miter" cecBuildAiger19StepMiterSpec)
    (hCheckBytes : Γ.Has "cec_check_bytes" Driver.cecCheckBytesSpec)
    (xs : Tup Val [i64, i64, i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    cecCheckAiger19PairSpec xs m Q X →
      Func.wp Γ cec_check_aiger19_pair_body xs m Q X := by
  rcases xs with ⟨descPtr, hintsPtr, hintsLen, ⟨⟩⟩
  rintro ⟨d, aig0Bs, aig1Bs, rmapBs, hintsBs, workBs, R,
    hDescNz, hA0Len, hA1Len, hRmLen, hHintsLen, hWCapLen, hm, hQ⟩
  dsimp only [Func.wp, cec_check_aiger19_pair_body]
  apply wp_let_cmp (hm := rfl); · rfl
  rw [liftCmp_eq_i64, wp_jnz]; constructor
  · intro hEq0
    dsimp only [Arg.val] at hEq0
    exact absurd (beq_iff_eq.mp hEq0) hDescNz
  · intro _
    have hmDesc : (cecPairDescMem descPtr d ⋆
        (bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
          bytesMem d.rmap_ptr rmapBs ⋆ bytesMem hintsPtr hintsBs ⋆
          bytesMem d.work_ptr workBs ⋆ R)) m :=
      sep_perm (by ac_rfl) hm
    rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [wp_load]; refine ⟨d.work_ptr, load_desc_u64 6 (by decide) 48 rfl hmDesc, ?_⟩
    rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [wp_load]; refine ⟨d.work_cap, load_desc_u64 7 (by decide) 56 rfl hmDesc, ?_⟩
    have hmBuild : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs ⋆ (bytesMem hintsPtr hintsBs ⋆ R)) m :=
      sep_perm (by ac_rfl) hm
    apply wp_call_of_spec; apply hBuild
    dsimp only [vals, Arg.val]
    refine ⟨d, aig0Bs, aig1Bs, rmapBs, workBs, (bytesMem hintsPtr hintsBs ⋆ R),
      hDescNz, hA0Len, hA1Len, hRmLen, hWCapLen, hmBuild, ?_⟩
    intro res workBs' m1 hWLen1 hBuildT hm1
    apply wp_let_cmp (hm := rfl); · rfl
    rw [liftCmp_eq_i64, wp_jnz]; constructor
    · intro _
      rw [wp_ret]
      exact hQ 0#64 workBs' m1 hWLen1 (Or.inr (Or.inr rfl))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (sep_perm (by ac_rfl) hm1)
    · intro hNe0
      dsimp only [Arg.val] at hNe0
      have hResNz : res ≠ 0#64 := fun h => by
        rw [h] at hNe0; simp at hNe0
      rcases hBuildT hResNz with ⟨h0, h1, rm, p, hResLe, _, _, hP0, hP1, hC0, hC1,
        hRm, hRst, hProb, hTakeEnc⟩
      have hWf0 := (parseAiger19_wf hP0).base_wf
      have hWf1 := (parseAiger19_wf hP1).base_wf
      have hRmWf := parseRMap_wf hRm
      have hPWf := buildStepMiterProb_wf hWf0 hWf1 hRmWf hProb
      have hProbLenEq : res.toNat = (encodeCecProbOf p).length := by
        have := congrArg List.length hTakeEnc
        simpa [List.length_take, Nat.min_eq_left hResLe] using this
      have hResLt : res.toNat + 7 < 2 ^ 64 := by
        have hOk := hProb
        dsimp only [buildStepMiterProb] at hOk
        split at hOk <;> simp at hOk
        rename_i hBOk
        unfold buildStepMiterOk at hBOk
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBOk
        rcases hBOk with ⟨⟨⟨⟨_, _⟩, _⟩, hNodes⟩, hOuts⟩
        rw [fd19_buildStepMiterOuts_len h0.base h1.base rm hRmWf.entries_sz] at hOuts
        have hEncL := buildStepMiterProb_encode_eq hProb hWf0.ands_sz.symm
          hWf1.ands_sz.symm hRmWf.entries_sz
        rw [hProbLenEq, hEncL.1]
        have hMaxN : cecMaxNodes = 67108864 := rfl
        have hMaxO : cecMaxOut = 1048576 := rfl
        rw [hMaxN] at hNodes
        rw [hMaxO] at hOuts
        omega
      rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [wp_let_and_eq, lift2_and64]; dsimp only [Arg.val]
      have hAl : (res + 7#64) &&& 18446744073709551608#64 =
          BitVec.ofNat 64 (align8Nat res.toNat) := by
        simpa [BitVec.ofNat_toNat] using align8_bv64 res.toNat hResLt
      erw [hAl]
      apply wp_let_cmp (hm := rfl); · rfl
      rw [liftCmp_uge_i64', wp_jnz]; constructor
      · intro _
        rw [wp_ret]
        exact hQ 0#64 workBs' m1 hWLen1 (Or.inr (Or.inr rfl))
          (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          (sep_perm (by ac_rfl) hm1)
      · intro hNotUge
        dsimp only [Arg.val] at hNotUge
        have hNotLe : ¬ (d.work_cap ≤ BitVec.ofNat 64 (align8Nat res.toNat)) :=
          of_decide_eq_false hNotUge
        have hAlLtCap : (BitVec.ofNat 64 (align8Nat res.toNat)).toNat < d.work_cap.toNat :=
          Nat.lt_of_not_le (fun h => hNotLe (BitVec.le_def.mpr h))
        have hAlNatLt64 : align8Nat res.toNat < 2 ^ 64 := by
          have h7 : align8Nat res.toNat ≤ res.toNat + 7 := align8Nat_le_add7 res.toNat
          omega
        have hAlNatLtCap : align8Nat res.toNat < d.work_cap.toNat := by
          simpa [Nat.mod_eq_of_lt hAlNatLt64] using hAlLtCap
        have hResLeAl : res.toNat ≤ align8Nat res.toNat := align8Nat_le res.toNat
        have hAlLeLen : align8Nat res.toNat ≤ workBs'.length := by omega
        have hSplit1 := bytesMem_split d.work_ptr workBs' hAlLeLen
        have hSplit2 := bytesMem_split d.work_ptr (List.take (align8Nat res.toNat) workBs')
          (by simp only [List.length_take, Nat.min_eq_left hAlLeLen]; exact hResLeAl)
        let probBs := List.take res.toNat (List.take (align8Nat res.toNat) workBs')
        let padBs := List.drop res.toNat (List.take (align8Nat res.toNat) workBs')
        let scratchBs := List.drop (align8Nat res.toNat) workBs'
        have hProbEq : probBs = List.take res.toNat workBs' := by
          dsimp only [probBs]
          rw [List.take_take, Nat.min_eq_left hResLeAl]
        have hProbLen : probBs.length = res.toNat := by rw [hProbEq]; simp [hResLe]
        have hPadLen : padBs.length = align8Nat res.toNat - res.toNat := by
          dsimp only [padBs]; simp [hAlLeLen]
        have hScrLen : scratchBs.length =
            (d.work_cap - BitVec.ofNat 64 (align8Nat res.toNat)).toNat := by
          dsimp only [scratchBs]
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hAlLtCap))]
          simp [hWLen1, Nat.mod_eq_of_lt hAlNatLt64]
        rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [wp_let_sub_eq, lift2_sub64]; dsimp only [Arg.val, Ty.hasFloat]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmChk : (bytesMem d.work_ptr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem (d.work_ptr + BitVec.ofNat 64 (align8Nat res.toNat)) scratchBs ⋆
            (bytesMem (d.work_ptr + BitVec.ofNat 64 res.toNat) padBs ⋆
              cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
              bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m1 := by
          rw [hSplit1, hSplit2] at hm1
          framecalc using hm1
        apply wp_call_of_spec; apply hCheckBytes
        dsimp only [vals, Arg.val]
        refine ⟨probBs, hintsBs, scratchBs,
          (bytesMem (d.work_ptr + BitVec.ofNat 64 res.toNat) padBs ⋆
            cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
            bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R),
          hProbLen, hHintsLen, hScrLen, hmChk, ?_⟩
        intro resChk scratchBs' m2 hScrLen' hResChk hChkAcc hChkSat hm2
        rw [wp_ret]; dsimp only [Arg.val]
        let workBs'' := (probBs ++ padBs) ++ scratchBs'
        have hWLen2 : workBs''.length = d.work_cap.toNat := by
          dsimp only [workBs'']
          rw [List.length_append, List.length_append, hProbLen, hPadLen, hScrLen',
            BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hAlLtCap)),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlNatLt64]
          omega
        have hmJoin2 : (bytesMem d.work_ptr workBs'' ⋆
            (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
              bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
              bytesMem hintsPtr hintsBs ⋆ R)) m2 := by
          have hPP : (probBs ++ padBs).length = align8Nat res.toNat := by
            rw [List.length_append, hProbLen, hPadLen]; omega
          have hJ := bytesMem_join (a := d.work_ptr)
            (p := d.work_ptr + BitVec.ofNat 64 (align8Nat res.toNat))
            (xs := probBs ++ padBs) (ys := scratchBs') (by rw [hPP])
          have hmMid : ((bytesMem d.work_ptr (probBs ++ padBs) ⋆
              bytesMem (d.work_ptr + BitVec.ofNat 64 (align8Nat res.toNat)) scratchBs') ⋆
              (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
                bytesMem hintsPtr hintsBs ⋆ R)) m2 := by
            -- `hm2` still has `bytesMem hintsPtr hintsBs`: reorder cleanly from `hm2`!
            have hJ1 := bytesMem_join (a := d.work_ptr)
              (p := d.work_ptr + BitVec.ofNat 64 res.toNat) (xs := probBs) (ys := padBs)
              (by rw [hProbLen])
            have hmRe : (bytesMem d.work_ptr probBs ⋆
                bytesMem (d.work_ptr + BitVec.ofNat 64 res.toNat) padBs ⋆
                bytesMem (d.work_ptr + BitVec.ofNat 64 (align8Nat res.toNat)) scratchBs' ⋆
                (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                  bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
                  bytesMem hintsPtr hintsBs ⋆ R)) m2 := by
              framecalc using hm2
            rw [hJ1] at hmRe
            framecalc using hmRe
          rw [hJ] at hmMid; exact hmMid
        refine hQ resChk workBs'' m2 hWLen2 hResChk ?_ ?_ ?_
        · intro hAcc
          rcases hChkAcc hAcc with ⟨p', hPars', hMeq⟩
          rw [hProbEq, hTakeEnc, parseCecProb_encodeCecProbOf hPWf] at hPars'
          simp at hPars'
          rcases hPars' with rfl
          exact ⟨h0, h1, rm, p, hP0, hP1, hC0, hC1, hRm, hRst, hProb, hMeq⟩
        · intro hSat
          rcases hChkSat hSat with ⟨p', hPars', hMne⟩
          rw [hProbEq, hTakeEnc, parseCecProb_encodeCecProbOf hPWf] at hPars'
          simp at hPars'
          rcases hPars' with rfl
          exact ⟨h0, h1, rm, p, hP0, hP1, hC0, hC1, hRm, hRst, hProb, hMne⟩
        · exact sep_perm (by ac_rfl) hmJoin2

end LeanQbe.T.Examples.Cec.FrontDoor19.Proofs
