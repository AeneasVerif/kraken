/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Framing
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.SortSym
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtBase
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `PROB.DT` Flat-Word Walker Lemmas & Scanning WP Proofs (`Validate.ExtDtWalk`)

Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` `maxHeartbeats` bumps)
structural `PROB.DT` flat-word walker lemmas (`DtCtorAt`, `DtCtorsAt`, `DtDeclsAt`) and
FrameCalc WP soundness for the 3 scanning functions in `Cpc.CheckCore.Src.ValidateExt`:
- `cpc_dt_decl_count`
- `cpc_dt_find_decl_idx`
- `cpc_dt_sym_uses`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. Pure `PROB.DT` Flat-Word Walker & Bitmask Helpers -/

public theorem rawDtWords_size (in0 : List UInt8) (dtWordOff nDt : Nat) :
    (rawDtWords in0 dtWordOff nDt).size = nDt := by simp only [rawDtWords, Array.size_ofFn]
public theorem rawDtWords_get (in0 : List UInt8) (dtWordOff nDt i : Nat) (hi : i < nDt) :
    ((rawDtWords in0 dtWordOff nDt)[i]'(by rw [rawDtWords_size]; exact hi)).toNat =
      u32AtBytes in0 (dtWordOff + i) := by
  simp only [rawDtWords, Array.getElem_ofFn]; exact Nat.mod_eq_of_lt (u32AtBytes_lt in0 _)
private theorem array_size_toArray {α : Type} (l : List α) : l.toArray.size = l.length := rfl
private theorem array_push_append {α : Type} (l : List α) (x : α) (suf : Array α) :
    l.toArray ++ (#[x] ++ suf) = (l ++ [x]).toArray ++ suf :=
  Array.toList_inj.mp (by simp only [Array.toList_append, List.append_assoc])

private theorem decodeDtCtorsAux_acc (ws : Array UInt32) (k : Nat) :
    ∀ (pos : Nat) (acc : List DtCtorWire),
      decodeDtCtorsAux ws k pos acc =
        (decodeDtCtorsAux ws k pos []).map fun p => (acc.reverse.toArray ++ p.1, p.2) := by
  induction k with
  | zero =>
    intro pos acc
    simp only [decodeDtCtorsAux, List.reverse_nil, Option.map_some, Array.append_empty]
  | succ k ih =>
    intro pos acc
    dsimp only [decodeDtCtorsAux, bind, Bind.bind, Option.bind]
    by_cases h1 : pos + 1 < ws.size
    · simp only [h1, ↓reduceDIte]
      cases hslice : decodeSymSlice? ws (pos + 2) ws[pos + 1].toNat with
      | none => simp only [Option.map_none]
      | some sp =>
        rcases sp with ⟨sels, pos'⟩; dsimp only
        rw [ih pos' (⟨ws[pos], sels⟩ :: acc), ih pos' [⟨ws[pos], sels⟩]]
        cases decodeDtCtorsAux ws k pos' [] with
        | none => rfl
        | some res =>
          rcases res with ⟨cs, posEnd⟩
          simp only [Option.map_some, List.reverse_cons, List.reverse_nil, List.nil_append,
            Prod.mk.injEq, Option.some.injEq, and_true]
          exact Array.toList_inj.mp (by simp only [Array.toList_append, List.append_assoc])
    · simp only [h1, ↓reduceDIte, Option.map_none]

private theorem decodeDtTableAux_acc (ws : Array UInt32) (fuel : Nat) :
    ∀ (pos : Nat) (acc : List DtDeclWire),
      decodeDtTableAux ws fuel pos acc =
        (decodeDtTableAux ws fuel pos []).map fun dts => acc.reverse.toArray ++ dts := by
  induction fuel with
  | zero =>
    intro pos acc; dsimp only [decodeDtTableAux, bind, Bind.bind, Option.bind]
    by_cases heq : (pos == ws.size)
    · simp only [heq, ↓reduceIte, List.reverse_nil, Option.map_some, Option.some.injEq]
      exact Array.toList_inj.mp (by simp only [Array.toList_append, List.append_nil])
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  | succ fuel ih =>
    intro pos acc; dsimp only [decodeDtTableAux, bind, Bind.bind, Option.bind]
    by_cases heq : (pos == ws.size)
    · simp only [heq, ↓reduceIte, List.reverse_nil, Option.map_some, Option.some.injEq]
      exact Array.toList_inj.mp (by simp only [Array.toList_append, List.append_nil])
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : pos + 1 < ws.size
      · simp only [h1, ↓reduceDIte]
        cases hct : decodeDtCtorsAux ws ws[pos + 1].toNat (pos + 2) [] with
        | none => simp only [Option.map_none]
        | some cp =>
          rcases cp with ⟨ctors, pos'⟩; dsimp only
          by_cases hlt : pos < pos'
          · simp only [hlt, ↓reduceIte]
            rw [ih pos' (⟨ws[pos], ctors⟩ :: acc), ih pos' [⟨ws[pos], ctors⟩]]
            cases decodeDtTableAux ws fuel pos' [] with
            | none => rfl
            | some suf =>
              simp only [Option.map_some, List.reverse_cons, List.reverse_nil, List.nil_append,
                Option.some.injEq]
              exact Array.toList_inj.mp (by simp only [Array.toList_append, List.append_assoc])
          · simp only [hlt, ↓reduceIte, Option.map_none]
      · simp only [h1, ↓reduceDIte, Option.map_none]

private theorem decodeDtTableAux_fuel_mono (ws : Array UInt32) {f1 : Nat} :
    ∀ {f2 pos : Nat} {dts : Array DtDeclWire},
      f1 ≤ f2 → decodeDtTableAux ws f1 pos [] = some dts →
      decodeDtTableAux ws f2 pos [] = some dts := by
  induction f1 with
  | zero =>
    intro f2 pos dts _ h
    cases f2 with
    | zero => exact h
    | succ f2' =>
      dsimp only [decodeDtTableAux, bind, Bind.bind, Option.bind] at h ⊢
      by_cases heq : (pos == ws.size)
      · simp only [heq, ↓reduceIte] at h ⊢; exact h
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | succ f1 ih =>
    intro f2 pos dts hle h
    cases f2 with
    | zero => exact absurd hle (Nat.not_le_of_gt (Nat.zero_lt_succ _))
    | succ f2' =>
      dsimp only [decodeDtTableAux, bind, Bind.bind, Option.bind] at h ⊢
      by_cases heq : (pos == ws.size)
      · simp only [heq, ↓reduceIte] at h ⊢; exact h
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h1 : pos + 1 < ws.size
        · simp only [h1, ↓reduceDIte] at h ⊢
          cases hct : decodeDtCtorsAux ws ws[pos + 1].toNat (pos + 2) [] with
          | none => simp only [hct] at h; cases h
          | some cp =>
            rcases cp with ⟨ctors, pos'⟩; simp only [hct] at h ⊢
            by_cases hlt : pos < pos'
            · simp only [hlt, ↓reduceIte] at h ⊢
              rw [decodeDtTableAux_acc ws f1 pos' [⟨ws[pos], ctors⟩]] at h
              rw [decodeDtTableAux_acc ws f2' pos' [⟨ws[pos], ctors⟩]]
              cases hsuf : decodeDtTableAux ws f1 pos' [] with
              | none => simp only [hsuf, Option.map_none] at h; cases h
              | some suf =>
                simp only [hsuf, Option.map_some] at h
                rw [ih (Nat.le_of_succ_le_succ hle) hsuf]; exact h
            · simp only [hlt, ↓reduceIte] at h; cases h
        · simp only [h1, ↓reduceDIte] at h; cases h

@[expose] public def DtCtorAt (ws : Array UInt32) (pos : Nat) (cw : DtCtorWire) (pos' : Nat) :
    Prop :=
  ∃ hfit : pos + 2 + cw.selSyms.size ≤ ws.size,
    ws[pos]'(Nat.le_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) hfit)) = cw.ctorSym ∧
    ws[pos + 1]'(Nat.le_trans (Nat.le_add_right _ _) hfit) = UInt32.ofNat cw.selSyms.size ∧
    (∀ j (hj : j < cw.selSyms.size),
      ws[pos + 2 + j]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hfit) = cw.selSyms[j]'hj) ∧
    pos' = pos + 2 + cw.selSyms.size

@[expose] public def DtCtorsAt (ws : Array UInt32) : Nat → List DtCtorWire → Nat → Prop
  | pos, [], pos' => pos' = pos ∧ pos ≤ ws.size
  | pos, cw :: rest, pos' => ∃ mid, DtCtorAt ws pos cw mid ∧ DtCtorsAt ws mid rest pos'

@[expose] public def DtDeclsAt (ws : Array UInt32) : Nat → List DtDeclWire → Nat → Prop
  | pos, [], pos' => pos' = pos ∧ pos ≤ ws.size
  | pos, dw :: rest, pos' =>
    ∃ hfit : pos + 2 ≤ ws.size,
      ws[pos]'(Nat.le_of_succ_le hfit) = dw.sortId ∧
      ws[pos + 1]'hfit = UInt32.ofNat dw.ctors.size ∧
      ∃ mid, DtCtorsAt ws (pos + 2) dw.ctors.toList mid ∧ DtDeclsAt ws mid rest pos'

public theorem dtCtorsAt_pos_le {ws : Array UInt32} {pos pos' : Nat} {cs : List DtCtorWire}
    (h : DtCtorsAt ws pos cs pos') : pos ≤ pos' ∧ pos' ≤ ws.size := by
  induction cs generalizing pos with
  | nil => rcases h with ⟨rfl, hle⟩; exact ⟨Nat.le_refl _, hle⟩
  | cons cw rest ih =>
    rcases h with ⟨mid, ⟨_, _, _, _, hmid⟩, hrest⟩
    have hr := ih hrest
    exact ⟨Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (hmid ▸ hr.1), hr.2⟩

public theorem dtDeclsAt_pos_le {ws : Array UInt32} {pos pos' : Nat} {ds : List DtDeclWire}
    (h : DtDeclsAt ws pos ds pos') : pos ≤ pos' ∧ pos' ≤ ws.size := by
  induction ds generalizing pos with
  | nil => rcases h with ⟨rfl, hle⟩; exact ⟨Nat.le_refl _, hle⟩
  | cons dw rest ih =>
    rcases h with ⟨_, _, _, mid, hct, hrest⟩
    have hr := ih hrest
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (dtCtorsAt_pos_le hct).1 hr.1), hr.2⟩

private theorem dtCtorsAt_of_decodeDtCtorsAux (ws : Array UInt32) (k : Nat) :
    ∀ (pos : Nat) (cs : Array DtCtorWire) (pos' : Nat),
      decodeDtCtorsAux ws k pos [] = some (cs, pos') → pos ≤ ws.size →
      cs.size = k ∧ DtCtorsAt ws pos cs.toList pos' := by
  induction k with
  | zero =>
    intro pos cs pos' h hpos
    simp only [decodeDtCtorsAux, List.reverse_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, hpos⟩
  | succ k ih =>
    intro pos cs pos' h _
    dsimp only [decodeDtCtorsAux, bind, Bind.bind, Option.bind] at h
    by_cases h1 : pos + 1 < ws.size
    · simp only [h1, ↓reduceDIte] at h
      cases hslice : decodeSymSlice? ws (pos + 2) ws[pos + 1].toNat with
      | none => simp only [hslice] at h; cases h
      | some sp =>
        rcases sp with ⟨sels, pos1⟩; simp only [hslice] at h
        dsimp only [decodeSymSlice?] at hslice
        by_cases hfit : pos + 2 + ws[pos + 1].toNat ≤ ws.size
        · simp only [hfit, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hslice
          rcases hslice with ⟨rfl, rfl⟩
          rw [decodeDtCtorsAux_acc ws k (pos + 2 + ws[pos + 1].toNat)
            [⟨ws[pos], ws.extract (pos + 2) (pos + 2 + ws[pos + 1].toNat)⟩]] at h
          cases hrec : decodeDtCtorsAux ws k (pos + 2 + ws[pos + 1].toNat) [] with
          | none => simp only [hrec, Option.map_none] at h; cases h
          | some res =>
            rcases res with ⟨crest, posEnd⟩
            simp only [hrec, Option.map_some, Option.some.injEq, Prod.mk.injEq,
              List.reverse_cons, List.reverse_nil, List.nil_append] at h
            rcases h with ⟨rfl, rfl⟩
            have hih := ih (pos + 2 + ws[pos + 1].toNat) crest posEnd hrec hfit
            have hselsSz : (ws.extract (pos + 2) (pos + 2 + ws[pos + 1].toNat)).size =
                ws[pos + 1].toNat := by
              rw [Array.size_extract, Nat.min_eq_left hfit, Nat.add_sub_cancel_left]
            refine ⟨by simp only [Array.size_append, array_size_toArray, List.length_singleton,
              hih.1, Nat.add_comm 1 k], ?_⟩
            simp only [Array.toList_append, List.singleton_append]
            refine ⟨pos + 2 + ws[pos + 1].toNat, ?_, hih.2⟩
            refine ⟨by dsimp only; rw [hselsSz]; exact hfit, rfl,
              by dsimp only; simp only [hselsSz, UInt32.ofNat_toNat],
              fun j hj => by simp only [Array.getElem_extract],
              by dsimp only; rw [hselsSz]⟩
        · simp only [hfit, ↓reduceIte] at hslice; cases hslice
    · simp only [h1, ↓reduceDIte] at h; cases h

private theorem dtDeclsAt_of_decodeDtTableAux (ws : Array UInt32) (fuel : Nat) :
    ∀ (pos : Nat) (dts : Array DtDeclWire),
      decodeDtTableAux ws fuel pos [] = some dts → pos ≤ ws.size →
      DtDeclsAt ws pos dts.toList ws.size := by
  induction fuel with
  | zero =>
    intro pos dts h hpos; dsimp only [decodeDtTableAux, bind, Bind.bind, Option.bind] at h
    by_cases heq : (pos == ws.size)
    · simp only [heq, ↓reduceIte, List.reverse_nil, Option.some.injEq] at h
      subst h; exact ⟨(beq_iff_eq.mp heq).symm, hpos⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | succ fuel ih =>
    intro pos dts h hpos; dsimp only [decodeDtTableAux, bind, Bind.bind, Option.bind] at h
    by_cases heq : (pos == ws.size)
    · simp only [heq, ↓reduceIte, List.reverse_nil, Option.some.injEq] at h
      subst h; exact ⟨(beq_iff_eq.mp heq).symm, hpos⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h1 : pos + 1 < ws.size
      · simp only [h1, ↓reduceDIte] at h
        cases hct : decodeDtCtorsAux ws ws[pos + 1].toNat (pos + 2) [] with
        | none => simp only [hct] at h; cases h
        | some cp =>
          rcases cp with ⟨ctors, pos'⟩; simp only [hct] at h
          by_cases hlt : pos < pos'
          · simp only [hlt, ↓reduceIte] at h
            have hctAt := dtCtorsAt_of_decodeDtCtorsAux ws ws[pos + 1].toNat (pos + 2)
              ctors pos' hct (Nat.succ_le_of_lt h1)
            rw [decodeDtTableAux_acc ws fuel pos' [⟨ws[pos], ctors⟩]] at h
            cases hrec : decodeDtTableAux ws fuel pos' [] with
            | none => simp only [hrec, Option.map_none] at h; cases h
            | some drest =>
              simp only [hrec, Option.map_some, Option.some.injEq,
                List.reverse_cons, List.reverse_nil, List.nil_append] at h
              subst h
              have hih := ih pos' drest hrec (dtCtorsAt_pos_le hctAt.2).2
              simp only [Array.toList_append, List.singleton_append]
              exact ⟨Nat.succ_le_of_lt h1, rfl,
                by dsimp only; simp only [hctAt.1, UInt32.ofNat_toNat], pos', hctAt.2, hih⟩
          · simp only [hlt, ↓reduceIte] at h; cases h
      · simp only [h1, ↓reduceDIte] at h; cases h

public theorem dtDeclsAt_of_decodeDtTable (ws : Array UInt32) (dts : Array DtDeclWire)
    (h : decodeDtTable? ws = some dts) : DtDeclsAt ws 0 dts.toList ws.size :=
  dtDeclsAt_of_decodeDtTableAux ws ws.size 0 dts h (Nat.zero_le _)

public theorem rawDtFindDeclIdx_eq_go (in0 : List UInt8) (dtWordOff nDt wantDtId : Nat)
    (dts : Array DtDeclWire) (hdec : decodeDtTable? (rawDtWords in0 dtWordOff nDt) = some dts) :
    rawDtFindDeclIdx in0 dtWordOff nDt wantDtId =
      rawDtFindDeclIdx.go in0 wantDtId (probHdrAt in0).toWire 0 dts.toList := by
  unfold rawDtFindDeclIdx; rw [hdec]

public theorem rawDtFindDeclIdx_go_cons (in0 : List UInt8) (wantDtId : Nat)
    (ph : ProbHeader) (i : Nat) (dw : DtDeclWire) (rest : List DtDeclWire) :
    rawDtFindDeclIdx.go in0 wantDtId ph i (dw :: rest) =
      if dw.sortId.toNat < ph.nSorts.toNat then
        let sp := rawSortPack in0 in0 ph.nSorts.toNat dw.sortId.toNat
        if (sp >>> 32) = 9#64 ∧ (BitVec.setWidth 32 sp).toNat = wantDtId then
          BitVec.ofNat 64 i
        else rawDtFindDeclIdx.go in0 wantDtId ph (i + 1) rest
      else rawDtFindDeclIdx.go in0 wantDtId ph (i + 1) rest := rfl

public theorem rawDtSortPack_in0 (in0 cert : List UInt8) {nSorts sid : Nat}
    (hlt : sid < nSorts) : rawSortPack in0 cert nSorts sid = rawSortPack in0 in0 nSorts sid := by
  unfold rawSortPack rawSortRec; simp only [hlt, ↓reduceIte]

public theorem rawDtSymUses_eq_count (in0 : List UInt8) (dtWordOff nDt wantSym : Nat)
    (dts : Array DtDeclWire) (hdec : decodeDtTable? (rawDtWords in0 dtWordOff nDt) = some dts) :
    rawDtSymUses in0 dtWordOff nDt wantSym =
      (dts.toList.flatMap fun dw =>
        dw.ctors.toList.flatMap fun cw =>
          cw.ctorSym.toNat :: cw.selSyms.toList.map UInt32.toNat).count wantSym := by
  unfold rawDtSymUses; rw [hdec]

private theorem bv64_shr_and1_eq1 (v : BitVec 64) {k : Nat} (_hk : k < 64) :
    ((v >>> k) &&& 1#64) = 1#64 ↔ v.getLsbD k = true := by
  constructor
  · intro h; have h0 := congrArg (fun x => x.getLsbD 0) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.add_zero,
      BitVec.getLsbD_one, show decide (0 < 64) = true from rfl, decide_true, Bool.and_true] at h0
    exact h0
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro b _hb64
    by_cases hb : b = 0
    · subst hb
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.add_zero, h,
        BitVec.getLsbD_one, show decide (0 < 64) = true from rfl, decide_true, Bool.and_self]
    · simp only [BitVec.getLsbD_and, BitVec.getLsbD_one, decide_eq_false hb, Bool.and_false]

public theorem bv64_bit_or_shl (m : BitVec 64) {i j : Nat} (hj : j < 64) :
    (((m ||| (1#64 <<< i)) >>> j) &&& 1#64) = 1#64 ↔
      ((m >>> j) &&& 1#64) = 1#64 ∨ i = j := by
  rw [bv64_shr_and1_eq1 _ hj, bv64_shr_and1_eq1 m hj, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases hij : i = j
  · subst hij
    simp only [hj, Nat.sub_self, decide_eq_false (Nat.lt_irrefl i), Bool.not_false,
      BitVec.getLsbD_one, show decide (0 < 64) = true from rfl, decide_true, Bool.and_self,
      Bool.or_true, or_true]
  · simp only [Bool.or_eq_true, hij, or_false]
    refine ⟨fun hor => hor.elim id fun hsh => False.elim ?_, Or.inl⟩
    by_cases hlt : j < i
    · simp only [hj, decide_eq_true hlt, Bool.not_true, Bool.and_false, Bool.false_and] at hsh
      cases hsh
    · have hnz : 0 < j - i := Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hij)
      have h1 : (1#64 : BitVec 64).getLsbD (j - i) = false := by
        rw [BitVec.getLsbD_one, show decide (j - i = 0) = false from
          decide_eq_false (Nat.ne_of_gt hnz), Bool.and_false]
      simp only [hj, h1, Bool.and_false] at hsh; cases hsh

public theorem bv64_bit_allOnes {i : Nat} (hi : i < 64) :
    ((0xFFFFFFFFFFFFFFFF#64 >>> i) &&& 1#64) = 1#64 := by
  have hall : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  rw [hall, bv64_shr_and1_eq1 _ hi, BitVec.getLsbD_allOnes, decide_eq_true_eq]; exact hi

public theorem bv64_bit_mask_lt {n i : Nat} (hn : n < 64) (hi : i < n) :
    ((((1#64 <<< n) - 1#64) >>> i) &&& 1#64) = 1#64 := by
  have h1 : (1#64 <<< n : BitVec 64).toNat = 2 ^ n := by
    rw [BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.one_shiftLeft, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hn)]
  have hsub : ((1#64 <<< n : BitVec 64) - 1#64).toNat = 2 ^ n - 1 := by
    have hge : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1]; exact hge)), h1]; rfl
  have hget : ((1#64 <<< n : BitVec 64) - 1#64).getLsbD i = true := by
    rw [BitVec.getLsbD, hsub]
    have hpow : 2 ^ n - 1 = (2 ^ i - 1) + (2 ^ (n - i) - 1) * 2 ^ i := by
      have hsplit : 2 ^ n = 2 ^ (n - i) * 2 ^ i := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hi)]
      have h1i : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (Nat.succ_pos 1)
      have h1ni : 1 ≤ 2 ^ (n - i) := Nat.one_le_pow (n - i) 2 (Nat.succ_pos 1)
      have hmul : (2 ^ (n - i) - 1) * 2 ^ i + 2 ^ i = 2 ^ n := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h1ni), hsplit]
      rw [Nat.add_comm, ← Nat.add_sub_assoc h1i, hmul]
    have hposI : 0 < 2 ^ i := Nat.one_le_pow i 2 (Nat.succ_pos 1)
    have hdiv : (2 ^ n - 1) / 2 ^ i = 2 ^ (n - i) - 1 := by
      rw [hpow, Nat.add_mul_div_right _ _ hposI,
        Nat.div_eq_of_lt (Nat.sub_lt hposI (Nat.succ_pos 0)), Nat.zero_add]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    have hmod : (2 ^ (n - i) - 1) % 2 = 1 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Nat.sub_pos_of_lt hi)
      rw [hk, Nat.pow_succ, Nat.mul_comm]
      have hposk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (Nat.succ_pos 1)
      have hsub2 : 2 * 2 ^ k - 1 = 2 * (2 ^ k - 1) + 1 := by
        conv => lhs; rw [← Nat.sub_add_cancel hposk, Nat.mul_add, Nat.mul_one]
        rfl
      rw [hsub2, Nat.mul_add_mod]
    have hand : 1 &&& (2 ^ (n - i) - 1) = (2 ^ (n - i) - 1) % 2 := by
      rw [Nat.and_comm]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
    rw [hand, hmod]; rfl
  exact (bv64_shr_and1_eq1 _ (Nat.lt_trans hi hn)).mpr hget

public theorem bv32_idx_shl4_eq (idx : BitVec 32) :
    BitVec.setWidth 64 idx <<< (4 : Nat) = BitVec.ofNat 64 (16 * idx.toNat) := by
  rw [← show BitVec.setWidth 64 idx <<< 4#64 = BitVec.setWidth 64 idx <<< (4 : Nat) from
    BitVec.shiftLeft_eq']
  exact bv32_sw64_shl4_eq idx

public theorem bv64_add_const_toNat {x : BitVec 64} {c : Nat} (hc : x.toNat + c < 2 ^ 64) :
    (x + BitVec.ofNat 64 c).toNat = x.toNat + c := by
  rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hc),
    Nat.mod_eq_of_lt hc]
public theorem bv64_add1_val_toNat {x : BitVec 64} (hc : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : Val i64)).toNat = x.toNat + 1 := bv64_add_const_toNat (c := 1) hc
public theorem bv64_add2_val_toNat {x : BitVec 64} (hc : x.toNat + 2 < 2 ^ 64) :
    (x + (2 : Val i64)).toNat = x.toNat + 2 := bv64_add_const_toNat (c := 2) hc
public theorem bv64_ult_sw32_true {a : BitVec 64} {b : BitVec 32}
    (h : a.ult (BitVec.setWidth 64 b) = true) : a.toNat < b.toNat := by
  rw [BitVec.ult, decide_eq_true_eq, bv32_setWidth64_toNat] at h; exact h
public theorem bv64_ult_sw32_false {a : BitVec 64} {b : BitVec 32}
    (h : a.ult (BitVec.setWidth 64 b) = false) : b.toNat ≤ a.toNat := by
  rw [BitVec.ult, decide_eq_false_iff_not, bv32_setWidth64_toNat] at h; exact Nat.le_of_not_lt h
public theorem bv64_ult_sw32_rhs_false {a : BitVec 64} {b : BitVec 32}
    (h : (BitVec.setWidth 64 b).ult a = false) : a.toNat ≤ b.toNat := by
  rw [BitVec.ult, decide_eq_false_iff_not, bv32_setWidth64_toNat] at h; exact Nat.le_of_not_lt h
public theorem bv32_ult_true {a b : BitVec 32} (h : a.ult b = true) : a.toNat < b.toNat := by
  rw [BitVec.ult, decide_eq_true_eq] at h; exact h
public theorem bv32_ult_false {a b : BitVec 32} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  rw [BitVec.ult, decide_eq_false_iff_not] at h; exact Nat.le_of_not_lt h
public theorem bv32_ule_false {a b : BitVec 32} (h : a.ule b = false) : b.toNat < a.toNat := by
  rw [BitVec.ule, decide_eq_false_iff_not] at h; exact Nat.lt_of_not_le h

public theorem dtCtorsAt_len_le {ws : Array UInt32} {p p' : Nat} {cs : List DtCtorWire}
    (h : DtCtorsAt ws p cs p') : p + 2 * cs.length ≤ p' := by
  induction cs generalizing p with
  | nil => rcases h with ⟨rfl, _⟩; exact Nat.le_refl _
  | cons cw cr ih =>
    rcases h with ⟨m2, ⟨_, _, _, _, hm2⟩, hr⟩
    rw [List.length_cons, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, Nat.add_right_comm]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) (hm2 ▸ ih hr)

public theorem rawDtSymUses_le_nDt {in0 : List UInt8} {dtWordOff nDt nDecls wantSym : Nat}
    (hdtFr : RawDtFramed in0 dtWordOff nDt nDecls) :
    rawDtSymUses in0 dtWordOff nDt wantSym ≤ nDt := by
  rcases hdtFr with ⟨dts, hdec, _, _, _⟩
  rw [rawDtSymUses_eq_count in0 dtWordOff nDt wantSym dts hdec]
  have hcl : ∀ cs pc pm, DtCtorsAt (rawDtWords in0 dtWordOff nDt) pc cs pm →
      (cs.flatMap fun cw => cw.ctorSym.toNat :: cw.selSyms.toList.map UInt32.toNat).length ≤
        pm - pc := by
    intro cs; induction cs with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons cw cr ihc =>
      intro pc pm h; rcases h with ⟨m2, ⟨_, _, _, _, hm2⟩, hcr⟩
      have hsum := Nat.add_le_of_le_sub (dtCtorsAt_pos_le hcr).1 (ihc m2 pm hcr)
      rw [List.flatMap_cons, List.length_append, List.length_cons, List.length_map,
        Array.length_toList]
      apply Nat.le_sub_of_add_le
      rw [Nat.add_right_comm, Nat.add_comm (_ + pc), Nat.add_comm _ pc, Nat.add_comm _ 1,
        ← Nat.add_assoc pc 1]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.le_succ 1) pc) _) _) (hm2 ▸ hsum)
  have hlenLs : ∀ ds p p', DtDeclsAt (rawDtWords in0 dtWordOff nDt) p ds p' →
      (ds.flatMap fun dw => dw.ctors.toList.flatMap fun cw =>
        cw.ctorSym.toNat :: cw.selSyms.toList.map UInt32.toNat).length ≤ p' - p := by
    intro ds; induction ds with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons dw dr ihd =>
      intro p p' h; rcases h with ⟨_, _, _, mid, hct, hrest⟩
      have h1 := Nat.add_le_of_le_sub (dtCtorsAt_pos_le hct).1 (hcl _ _ _ hct)
      have h2 := Nat.add_le_of_le_sub (dtDeclsAt_pos_le hrest).1 (ihd _ _ hrest)
      rw [List.flatMap_cons, List.length_append]
      apply Nat.le_sub_of_add_le
      rw [Nat.add_right_comm, Nat.add_comm (_ + p)]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans
        (Nat.add_le_add_left (Nat.le_add_right p 2) _) h1) _) h2
  have hbd := hlenLs dts.toList 0 (rawDtWords in0 dtWordOff nDt).size
    (dtDeclsAt_of_decodeDtTable _ _ hdec)
  rw [rawDtWords_size, Nat.sub_zero] at hbd
  exact Nat.le_trans (List.count_le_length) hbd

/-! ## 2. `cpc_dt_decl_count`, `cpc_dt_find_decl_idx`, `cpc_dt_sym_uses` WP Proofs -/

private theorem mul4_div4 {n : Nat} (h : n % 4 = 0) : 4 * (n / 4) = n := by
  have hdm := Nat.div_add_mod n 4; rw [h, Nat.add_zero] at hdm; exact hdm
private theorem mul4_add_total_le {off n len : Nat} (hmod : off % 4 = 0)
    (hle : off + 4 * n ≤ len) : 4 * (off / 4 + n) ≤ len := by
  rw [Nat.mul_add, mul4_div4 hmod]; exact hle
private theorem dt_word_fit {dtWordOff k nDt len : Nat}
    (hdtLen : 4 * (dtWordOff + nDt) ≤ len) (hk : k < nDt) : 4 * (dtWordOff + k) + 4 ≤ len := by
  rw [Nat.mul_add, Nat.add_assoc, ← Nat.mul_add_one]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hk) _) (by rwa [← Nat.mul_add])
private theorem nat_lt_sub_succ {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by
  rw [Nat.sub_add_eq]; exact Nat.sub_lt (Nat.sub_pos_of_lt h) (Nat.succ_pos 0)
private theorem nat_sub_eq_sub_succ {a b : Nat} (h : a < b) : b - a = b - (a + 1) + 1 := by
  rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]
private theorem nat_sub_lt_of_lt {a b n : Nat} (hab : a < b) (hbn : b ≤ n) : n - b < n - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hab hbn) hab
private theorem nat_add_succ_eq {a b n : Nat} (h : a + (b + 1) = n) : a + 1 + b = n := by
  rw [Nat.add_right_comm, Nat.add_assoc]; exact h
private theorem nat_add_eq_zero_right {a b : Nat} (h : a + b = a) : b = 0 :=
  Nat.add_left_cancel (h.trans (Nat.add_zero a).symm)
private theorem dt_decls_nil_contra {ws : Array UInt32} {pos nDt : Nat} (hlt : pos < nDt)
    (h : DtDeclsAt ws pos [] nDt) : False := Nat.ne_of_gt hlt h.1
private theorem dt_decls_cons_contra {ws : Array UInt32} {nDt : Nat} {dw : DtDeclWire}
    {rest : List DtDeclWire} (hws : ws.size = nDt) (h : DtDeclsAt ws nDt (dw :: rest) nDt) :
    False := Nat.not_le_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos 1)) (hws ▸ h.1)
private theorem dt_ctors_size_le {ws : Array UInt32} {p mid nDt : Nat} {dw : DtDeclWire}
    (hws : ws.size = nDt) (hct : DtCtorsAt ws p dw.ctors.toList mid) : dw.ctors.size ≤ nDt := by
  have h1 := dtCtorsAt_len_le hct; rw [Array.length_toList] at h1
  have h2 := (dtCtorsAt_pos_le hct).2; rw [hws] at h2
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1))
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans h1 h2))

private theorem bv64_add1_of_le_u32 {x : BitVec 64} {n : BitVec 32} (h : x.toNat ≤ n.toNat) :
    (x + (1 : Val i64)).toNat = x.toNat + 1 :=
  bv64_add1_val_toNat (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_le_of_lt h n.isLt)) (by decide))
private theorem bv64_add2_of_le_u32 {x : BitVec 64} {n : BitVec 32} (h : x.toNat ≤ n.toNat) :
    (x + (2 : Val i64)).toNat = x.toNat + 2 :=
  bv64_add2_val_toNat
    (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt h n.isLt) 2) (by decide))
private theorem bv64_add2_sw32_of_le_u32 {p : BitVec 64} {n k : BitVec 32}
    (hp : p.toNat ≤ n.toNat) :
    (p + (2 : Val i64) + BitVec.setWidth 64 k).toNat = p.toNat + 2 + k.toNat := by
  have hlt : p.toNat + 2 + k.toNat < 2 ^ 64 := Nat.lt_trans
    (Nat.add_lt_add (Nat.add_lt_add_right (Nat.lt_of_le_of_lt hp n.isLt) 2) k.isLt) (by decide)
  rw [bv64_add_toNat (by rw [bv64_add2_of_le_u32 hp, bv32_setWidth64_toNat]; exact hlt),
    bv64_add2_of_le_u32 hp, bv32_setWidth64_toNat]
private theorem bv32_succ_toNat {c lim : BitVec 32} (h : c.toNat < lim.toNat) :
    (c + 1#32).toNat = c.toNat + 1 := cpc_bv32_succ_toNat (Nat.lt_of_le_of_lt h lim.isLt)
private theorem bv64_succ_toNat_u32 (n : BitVec 32) {x : BitVec 64} (h : x.toNat ≤ n.toNat) :
    (x + 1#64).toNat = x.toNat + 1 :=
  cpc_bv64_succ_toNat (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_le_of_lt h n.isLt)) (by decide))
private theorem bv32_u32AtBytes_eq_word {in0 : List UInt8} {dtWordOff : Nat} {nDt : BitVec 32}
    {i : Nat} {w : UInt32} (hi : i < nDt.toNat)
    (hw : (rawDtWords in0 dtWordOff nDt.toNat)[i]'(by rw [rawDtWords_size]; exact hi) = w) :
    (BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + i))).toNat = w.toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _),
    ← rawDtWords_get in0 dtWordOff nDt.toNat i hi, hw]
private theorem bv32_u32AtBytes_eq_ofNat {in0 : List UInt8} {dtWordOff : Nat} {nDt : BitVec 32}
    {i m : Nat} (hi : i < nDt.toNat) (hm : m ≤ nDt.toNat)
    (hw : (rawDtWords in0 dtWordOff nDt.toNat)[i]'(by rw [rawDtWords_size]; exact hi) =
      UInt32.ofNat m) :
    (BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + i))).toNat = m := by
  rw [bv32_u32AtBytes_eq_word hi hw, UInt32.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hm nDt.isLt)]
private theorem count_cons_eq_ite_add (a b : Nat) (l : List Nat) :
    (a :: l).count b = (if a = b then 1 else 0) + l.count b := by
  rw [List.count_cons]
  by_cases h : a = b
  · subst h; simp only [beq_self_eq_true, ↓reduceIte, Nat.add_comm 1]
  · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte,
      ite_eq_right_iff.mpr (fun he => absurd he h), Nat.add_zero, Nat.zero_add]
private theorem symUses_hit_le {h1 hCur bound : Nat} {P : Prop} [Decidable P]
    (hh1 : h1 = hCur + (if P then 1 else 0)) (hle : hCur ≤ bound) : h1 ≤ bound + 1 := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte] at hh1; exact hh1 ▸ Nat.add_le_add_right hle 1
  · simp only [hP, ↓reduceIte, Nat.add_zero] at hh1
    exact hh1 ▸ Nat.le_trans hle (Nat.le_succ bound)
private theorem wp_loop2_same {Γ : Env} {rs : List Ty} {t1 t2 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t1, t2]] → Blocks Val Cont rs [[t1, t2]]}
    {entry : Tup Cont [[t1, t2]] → Expr Val Cont rs}
    (Inv : Val t1 → Val t2 → Prop) (μ : Val t1 → Val t2 → Nat)
    (hentry : ∀ J : Cont [t1, t2], (∀ x1 x2, Inv x1 x2 → J (x1, x2, ()) m) →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont [t1, t2]) (x1 : Val t1) (x2 : Val t2), Inv x1 x2 →
      (∀ y1 y2, μ y1 y2 < μ x1 x2 → Inv y1 y2 → J (y1, y2, ()) m) →
      wp Γ Q X ((bodies (J, ())).get Member.here (x1, x2, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1, t2]]) bodies entry) m :=
  wp_loop_vars2 μ (fun x1 x2 ml => ml = m ∧ Inv x1 x2)
    (fun J x1 x2 _ ih h => h.1 ▸ hbody J x1 x2 h.2 fun y1 y2 hlt hi' => ih y1 y2 m hlt ⟨rfl, hi'⟩)
    (fun J hJ => hentry J fun x1 x2 hi => hJ x1 x2 m ⟨rfl, hi⟩)
private theorem wp_loop3_same {Γ : Env} {rs : List Ty} {t1 t2 t3 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t1, t2, t3]] → Blocks Val Cont rs [[t1, t2, t3]]}
    {entry : Tup Cont [[t1, t2, t3]] → Expr Val Cont rs}
    (Inv : Val t1 → Val t2 → Val t3 → Prop) (μ : Val t1 → Val t2 → Val t3 → Nat)
    (hentry : ∀ J : Cont [t1, t2, t3], (∀ x1 x2 x3, Inv x1 x2 x3 → J (x1, x2, x3, ()) m) →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont [t1, t2, t3]) (x1 : Val t1) (x2 : Val t2) (x3 : Val t3), Inv x1 x2 x3 →
      (∀ y1 y2 y3, μ y1 y2 y3 < μ x1 x2 x3 → Inv y1 y2 y3 → J (y1, y2, y3, ()) m) →
      wp Γ Q X ((bodies (J, ())).get Member.here (x1, x2, x3, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1, t2, t3]]) bodies entry) m :=
  wp_loop_vars3 μ (fun x1 x2 x3 ml => ml = m ∧ Inv x1 x2 x3)
    (fun J x1 x2 x3 _ ih h =>
      h.1 ▸ hbody J x1 x2 x3 h.2 fun y1 y2 y3 hlt hi' => ih y1 y2 y3 m hlt ⟨rfl, hi'⟩)
    (fun J hJ => hentry J fun x1 x2 x3 hi => hJ x1 x2 x3 m ⟨rfl, hi⟩)
private theorem wp_join1_same {Γ : Env} {rs : List Ty} {t1 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t1]] → Blocks Val Cont rs [[t1]]}
    {entry : Tup Cont [[t1]] → Expr Val Cont rs} (P : Val t1 → Prop)
    (hbody : ∀ (J : Cont [t1]) (x : Val t1), P x →
      wp Γ Q X ((bodies (J, ())).get Member.here (x, ())) m)
    (hentry : ∀ (J : Cont [t1]), (∀ x, P x → J (x, ()) m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1]]) bodies entry) m :=
  wp_join_same (fun xs => P xs.1) (fun J xs hp => hbody J xs.1 hp)
    (fun J hJ => hentry J fun x hp => hJ (x, ()) hp)
private theorem wp_call_rd32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v0 v1 : Val i64} {k : Tup Val [i32] → Expr Val Cont rs} {hint : InlineHint}
    {in0Ptr : BitVec 64} {in0 : List UInt8} {wordOff : Nat} {R : Mem 64 → Prop}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hbase : v0 = in0Ptr + BitVec.ofNat 64 (4 * wordOff))
    (hfit : in0Ptr.toNat + in0.length < 2 ^ 64)
    (hlen : 4 * (wordOff + v1.toNat) + 4 ≤ in0.length) (hm : (bytes in0Ptr in0 ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32AtBytes in0 (wordOff + v1.toNat)), ())) m) :
    wp Γ Q X (@Expr.call Val Cont rs "cpc_rd_u32" [i64, i64] [i32] (.var v0, .var v1, ()) k hint)
      m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
  exact ⟨in0Ptr, in0, wordOff, R, hbase, hfit, hlen, hm, hk⟩
private theorem wp_call_sortPack_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {in0Ptr : Val i64} {nSorts sid : Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs} {hint : InlineHint} {in0 : List UInt8}
    {R : Mem 64 → Prop} {s : Nat} (hSortPack : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hpf : RawProbFramed in0) (hfit : in0Ptr.toNat + in0.length < 2 ^ 64)
    (hnS : nSorts.toNat = (probHdrAt in0).toWire.nSorts.toNat) (hsid : sid.toNat = s)
    (hlt : s < (probHdrAt in0).toWire.nSorts.toNat) (hm : (bytes in0Ptr in0 ⋆ R) m)
    (hk : wp Γ Q X (k (rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat s, ())) m) :
    wp Γ Q X (@Expr.call Val Cont rs "cpc_sort_pack" [i64, i64, i32, i32] [i64]
      (.var in0Ptr, .var in0Ptr, .var nSorts, .var sid, ()) k hint) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPack
  refine ⟨false, in0, [], R, ⟨hpf, hfit, rfl, rfl⟩, hnS, hsid.symm ▸ hlt,
    by simp only [cpcBufs]; exact hm, ?_⟩
  dsimp only; rw [hnS, hsid, rawDtSortPack_in0 in0 [] hlt]; exact hk
private theorem wp_ld_ph_n_sorts {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ph.toBytes ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 8) (hk : wp Γ Q X (k ph.n_sorts) m) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 8 hm ha ph.toBytes_length (by decide) ph.slice_n_sorts hk

public theorem cpc_dt_decl_count_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcDtDeclCountSpec xs m Q X →
      Func.wp Γ cpc_dt_decl_count_body xs m Q X := by
  rintro ⟨dtBase, nDt, ⟨⟩⟩ m Q X ⟨in0Ptr, in0, dtWordOff, R, hsp⟩
  have hdtBase := hsp.1; have hfit := hsp.2.1; have hlen := hsp.2.2.1
  have hm := hsp.2.2.2.1; have hQ := hsp.2.2.2.2; clear hsp
  have herrBad : Q (0xFFFFFFFFFFFFFFFF#64, ()) m :=
    hQ 0xFFFFFFFFFFFFFFFF#64 (fun h => absurd rfl h)
  let ws := rawDtWords in0 dtWordOff nDt.toNat
  have hwsSz : ws.size = nDt.toNat := rawDtWords_size in0 dtWordOff nDt.toNat
  dsimp only [Func.wp, cpc_dt_decl_count_body]
  refine wp_loop2_same (t1 := i64) (t2 := i64)
    (fun pos nDecls =>
      pos.toNat ≤ nDt.toNat ∧ nDecls.toNat ≤ 64 ∧
      ∃ pre : List DtDeclWire,
        pre.length = nDecls.toNat ∧ (∀ dw ∈ pre, 0 < dw.ctors.size) ∧
        ∀ suf, decodeDtTableAux ws (nDt.toNat - pos.toNat) pos.toNat [] = some suf →
          decodeDtTable? ws = some (pre.toArray ++ suf))
    (fun pos _ => nDt.toNat - pos.toNat)
    (fun J hJ => by
      fsteps_straight
      refine hJ 0#64 0#64 ⟨Nat.zero_le _, by decide, [], rfl, (fun _ h => by cases h),
        fun suf hsuf => ?_⟩
      unfold decodeDtTable?; rw [hwsSz]; rwa [Array.empty_append])
    (fun J pos nDecls hinv ih => ?_)
  have hposLe := hinv.1; have hndLe := hinv.2.1; rcases hinv.2.2 with ⟨pre, hp12⟩
  have hpreLen := hp12.1; have hprePos := hp12.2.1; have hcont := hp12.2.2
  fguard_split hltB hgeB
  · have hposLt : pos.toNat < nDt.toNat := by rwa [bv32_setWidth64_toNat] at hltB
    have hposAdd2 : (pos + (2 : Val i64)).toNat = pos.toNat + 2 := bv64_add2_of_le_u32 hposLe
    fguard_ok herrBad => hfit2B
    have hpos2Le : pos.toNat + 2 ≤ nDt.toNat := by
      rw [bv32_setWidth64_toNat] at hfit2B; exact hposAdd2 ▸ hfit2B
    have hp1Lt : pos.toNat + 1 < nDt.toNat := Nat.lt_of_succ_le hpos2Le
    fguard_ok herrBad => hndLt64
    fsteps_straight
    have hposAdd1 : (pos + (1 : Val i64)).toNat = pos.toNat + 1 := bv64_add1_of_le_u32 hposLe
    refine wp_call_rd32 hRd32 hdtBase hfit (by rw [hposAdd1]; exact dt_word_fit hlen hp1Lt) hm ?_
    fguard_ok herrBad => hncNe
    have hncPos : 0 < u32AtBytes in0 (dtWordOff + (pos.toNat + 1)) := by
      change BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pos + (1 : Val i64)).toNat)) ≠ 0#32
        at hncNe
      rw [hposAdd1] at hncNe
      exact Nat.pos_of_ne_zero fun hz => hncNe (by rw [hz])
    let nCtorsW : BitVec 32 :=
      BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pos + (1 : Val i64)).toNat))
    have hncNat : nCtorsW.toNat = u32AtBytes in0 (dtWordOff + (pos.toNat + 1)) := by
      dsimp only [nCtorsW]
      rw [hposAdd1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    have hws1 : (ws[pos.toNat + 1]'(hwsSz.symm ▸ hp1Lt)).toNat = nCtorsW.toNat := by
      rw [hncNat]; exact rawDtWords_get in0 dtWordOff nDt.toNat (pos.toNat + 1) hp1Lt
    fsteps_straight
    refine wp_loop2_same (t1 := i64) (t2 := i32)
      (fun pCur c =>
        pos.toNat + 2 ≤ pCur.toNat ∧ pCur.toNat ≤ nDt.toNat ∧ c.toNat ≤ nCtorsW.toNat ∧
        ∃ cpre : List DtCtorWire,
          cpre.length = c.toNat ∧
          ∀ csuf posEnd,
            decodeDtCtorsAux ws (nCtorsW.toNat - c.toNat) pCur.toNat [] = some (csuf, posEnd) →
            decodeDtCtorsAux ws nCtorsW.toNat (pos.toNat + 2) [] =
              some (cpre.toArray ++ csuf, posEnd))
      (fun _ c => nCtorsW.toNat - c.toNat)
      (fun JI hJI => by
        fsteps_straight
        refine hJI (pos + (2 : Val i64)) 0#32
          ⟨by rw [hposAdd2]; exact Nat.le_refl _, by rw [hposAdd2]; exact hpos2Le,
          Nat.zero_le _, [], rfl, fun csuf posEnd h => by
            rw [hposAdd2] at h; rwa [Array.empty_append]⟩)
      (fun JI pCur c hinvI ihI => ?_)
    have hpGe := hinvI.1; have hpLe := hinvI.2.1; have hcLe := hinvI.2.2.1
    rcases hinvI.2.2.2 with ⟨cpre, hcp⟩; have hcpreLen := hcp.1; have hccont := hcp.2
    fguard_split hcLt hcGe
    · have hcLt : c.toNat < nCtorsW.toNat := hcLt
      have hpAdd2 : (pCur + (2 : Val i64)).toNat = pCur.toNat + 2 := bv64_add2_of_le_u32 hpLe
      fguard_ok herrBad => hp2B
      have hp2Le : pCur.toNat + 2 ≤ nDt.toNat := by
        rw [bv32_setWidth64_toNat] at hp2B; exact hpAdd2 ▸ hp2B
      have hp1LtI : pCur.toNat + 1 < nDt.toNat := Nat.lt_of_succ_le hp2Le
      fsteps_straight
      have hpAdd1 : (pCur + (1 : Val i64)).toNat = pCur.toNat + 1 := bv64_add1_of_le_u32 hpLe
      refine wp_call_rd32 hRd32 hdtBase hfit
        (by rw [hpAdd1]; exact dt_word_fit hlen hp1LtI) hm ?_
      fsteps_straight
      let nSelsW : BitVec 32 :=
        BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pCur + (1 : Val i64)).toNat))
      have hnsNat : nSelsW.toNat = u32AtBytes in0 (dtWordOff + (pCur.toNat + 1)) := by
        dsimp only [nSelsW]
        rw [hpAdd1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
      have hpNext : (pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW).toNat =
          pCur.toNat + 2 + nSelsW.toNat := bv64_add2_sw32_of_le_u32 hpLe
      fguard_ok herrBad => hpsB
      have hpsLe : pCur.toNat + 2 + nSelsW.toNat ≤ nDt.toNat := by
        rw [bv32_setWidth64_toNat] at hpsB; exact hpNext ▸ hpsB
      have hcSucc : (c + 1#32).toNat = c.toNat + 1 := bv32_succ_toNat hcLt
      fsteps_straight
      refine ihI (pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW) (c + 1#32)
        (by rw [hcSucc]; exact nat_lt_sub_succ hcLt)
        ⟨by rw [hpNext]; exact Nat.le_trans hpGe (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_add_right _ _)),
         by rw [hpNext]; exact hpsLe, by rw [hcSucc]; exact hcLt, ?_⟩
      let cw : DtCtorWire :=
        ⟨ws[pCur.toNat]'(hwsSz.symm ▸ Nat.lt_of_succ_le (Nat.le_of_lt hp1LtI)),
          ws.extract (pCur.toNat + 2) (pCur.toNat + 2 + nSelsW.toNat)⟩
      refine ⟨cpre ++ [cw],
        by simp only [List.length_append, List.length_singleton, hcpreLen, hcSucc],
        fun csuf posEnd hcsuf => ?_⟩
      have hremEq : nCtorsW.toNat - c.toNat = (nCtorsW.toNat - (c + 1#32).toNat) + 1 := by
        rw [hcSucc]; exact nat_sub_eq_sub_succ hcLt
      have hws1c : (ws[pCur.toNat + 1]'(hwsSz.symm ▸ hp1LtI)).toNat = nSelsW.toNat := by
        rw [hnsNat]; exact rawDtWords_get in0 dtWordOff nDt.toNat (pCur.toNat + 1) hp1LtI
      have hstep : decodeDtCtorsAux ws (nCtorsW.toNat - c.toNat) pCur.toNat [] =
          some (#[cw] ++ csuf, posEnd) := by
        rw [hremEq]
        dsimp only [decodeDtCtorsAux, bind, Bind.bind, Option.bind]
        have h1c : pCur.toNat + 1 < ws.size := hwsSz.symm ▸ hp1LtI
        simp only [h1c, ↓reduceDIte, hws1c]
        have hslice : decodeSymSlice? ws (pCur.toNat + 2) nSelsW.toNat =
            some (ws.extract (pCur.toNat + 2) (pCur.toNat + 2 + nSelsW.toNat),
              pCur.toNat + 2 + nSelsW.toNat) := by
          unfold decodeSymSlice?
          simp only [show pCur.toNat + 2 + nSelsW.toNat ≤ ws.size from hwsSz.symm ▸ hpsLe,
            ↓reduceIte]
        rw [hslice]; dsimp only
        rw [decodeDtCtorsAux_acc ws _ _ [cw], hpNext] at *
        rw [hcsuf]; rfl
      have hres := hccont (#[cw] ++ csuf) posEnd hstep; rwa [← array_push_append]
    · have hcEq : c.toNat = nCtorsW.toNat := Nat.le_antisymm hcLe hcGe
      have hctorsDec : decodeDtCtorsAux ws nCtorsW.toNat (pos.toNat + 2) [] =
          some (cpre.toArray, pCur.toNat) := by
        have h0 := hccont #[] pCur.toNat (by rw [hcEq, Nat.sub_self]; rfl)
        rwa [Array.append_empty] at h0
      have hndSucc : (nDecls + 1#64).toNat = nDecls.toNat + 1 :=
        cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt hndLt64 (by decide : 64 < 2 ^ 64))
      have hltp : pos.toNat < pCur.toNat :=
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 1)) hpGe
      fsteps_straight
      refine ih pCur (nDecls + 1#64) (nat_sub_lt_of_lt hltp hpLe)
        ⟨hpLe, by rw [hndSucc]; exact hndLt64, ?_⟩
      let dw : DtDeclWire := ⟨ws[pos.toNat]'(hwsSz.symm ▸ hposLt), cpre.toArray⟩
      refine ⟨pre ++ [dw],
        by simp only [List.length_append, List.length_singleton, hpreLen, hndSucc],
        ?_, fun suf hsuf => ?_⟩
      · intro d hd; simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact hprePos d hd
        · simp only [dw, array_size_toArray, hcpreLen, hcEq, hncNat]; exact hncPos
      · have hfuel : nDt.toNat - pos.toNat = (nDt.toNat - pos.toNat - 1) + 1 :=
          (Nat.sub_add_cancel (Nat.sub_pos_of_lt hposLt)).symm
        have hmono : nDt.toNat - pCur.toNat ≤ nDt.toNat - pos.toNat - 1 :=
          Nat.sub_add_eq nDt.toNat pos.toNat 1 ▸
            Nat.sub_le_sub_left (Nat.le_trans (Nat.le_succ _) hpGe) nDt.toNat
        have hsuf' := decodeDtTableAux_fuel_mono ws hmono hsuf
        have hstep : decodeDtTableAux ws (nDt.toNat - pos.toNat) pos.toNat [] =
            some (#[dw] ++ suf) := by
          rw [hfuel]; dsimp only [decodeDtTableAux, bind, Bind.bind, Option.bind]
          have hne : (pos.toNat == ws.size) = false :=
            beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (hwsSz.symm ▸ hposLt))
          have h1d : pos.toNat + 1 < ws.size := hwsSz.symm ▸ hp1Lt
          simp only [hne, Bool.false_eq_true, ↓reduceIte, h1d, ↓reduceDIte, hws1, hctorsDec, hltp]
          rw [decodeDtTableAux_acc ws _ _ [dw], hsuf']; rfl
        have hres := hcont (#[dw] ++ suf) hstep; rwa [← array_push_append]
  · have hposGe : nDt.toNat ≤ pos.toNat := by rwa [bv32_setWidth64_toNat] at hgeB
    have hposEq : pos.toNat = nDt.toNat := Nat.le_antisymm hposLe hposGe
    fsteps_straight; apply hQ nDecls; intro _
    have hdec : decodeDtTable? ws = some pre.toArray := by
      have h0 := hcont #[] (by
        rw [hposEq, Nat.sub_self]; dsimp only [decodeDtTableAux, bind, Bind.bind, Option.bind]
        simp only [hwsSz, beq_self_eq_true, ↓reduceIte, List.reverse_nil])
      rwa [Array.append_empty] at h0
    exact ⟨pre.toArray, hdec, by simp only [array_size_toArray, hpreLen], hndLe, hprePos⟩

public theorem cpc_dt_find_decl_idx_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hSortPack : Γ.Has "cpc_sort_pack" cpcSortPackSpec) :
    ∀ xs m Q X, cpcDtFindDeclIdxSpec xs m Q X →
      Func.wp Γ cpc_dt_find_decl_idx_body xs m Q X := by
  rintro ⟨in0Ptr, dtBase, nDt, wantDtId, ⟨⟩⟩ m Q X ⟨mode, in0, nDecls, R, hsp⟩
  have hpfm := hsp.1; have hfit := hsp.2.1; have hdtBase := hsp.2.2.1
  have hnDtEq := hsp.2.2.2.1; have hdtFr := hsp.2.2.2.2.1
  have hm := hsp.2.2.2.2.2.1; have hQ := hsp.2.2.2.2.2.2; clear hsp
  rcases hdtFr with ⟨dts, hdt⟩
  have hdec := hdt.1; have hdtsSz := hdt.2.1; have hndLe64 := hdt.2.2.1
  have hdtBnd := probLayout_dt_bounds hpfm.1
  let ph := probHdrAt in0; let dtWordOff := ph.toWire.layout.dtOff / 4
  let ws := rawDtWords in0 dtWordOff nDt.toNat
  have hwsSz : ws.size = nDt.toNat := rawDtWords_size in0 dtWordOff nDt.toNat
  have hdtBase4 : dtBase = in0Ptr + BitVec.ofNat 64 (4 * dtWordOff) :=
    hdtBase.trans (congrArg (in0Ptr + BitVec.ofNat 64 ·) (mul4_div4 hdtBnd.2.1).symm)
  have hdtLen : 4 * (dtWordOff + nDt.toNat) ≤ in0.length :=
    hnDtEq ▸ mul4_add_total_le hdtBnd.2.1 (Nat.le_trans hdtBnd.2.2.2.1 hdtBnd.2.2.2.2.2)
  have hdtAt0 := dtDeclsAt_of_decodeDtTable ws dts hdec
  have hmPh := bytes_focus_probHdr hpfm.1.1
    (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)) hm
  have hfindEq := rawDtFindDeclIdx_eq_go in0 dtWordOff nDt.toNat wantDtId.toNat dts hdec
  have hhm : CtxBox ((bytes in0Ptr in0 ⋆ R) m) := hm
  clear hm; dsimp only [Func.wp, cpc_dt_find_decl_idx_body]
  refine wp_loop2_same (t1 := i64) (t2 := i64)
    (fun pos dIdx =>
      pos.toNat ≤ nDt.toNat ∧ dIdx.toNat ≤ dts.size ∧
      ∃ rem : List DtDeclWire,
        DtDeclsAt ws pos.toNat rem nDt.toNat ∧
        dIdx.toNat + rem.length = dts.size ∧
        rawDtFindDeclIdx.go in0 wantDtId.toNat ph.toWire dIdx.toNat rem =
          rawDtFindDeclIdx in0 dtWordOff nDt.toNat wantDtId.toNat)
    (fun pos _ => nDt.toNat - pos.toNat)
    (fun J hJ => by
      fsteps_straight
      exact hJ 0#64 0#64 ⟨Nat.zero_le _, Nat.zero_le _, dts.toList,
        by rw [← hwsSz]; exact hdtAt0,
        by rw [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, Array.length_toList],
        hfindEq.symm⟩)
    (fun J pos dIdx hinv ih => ?_)
  have hposLe := hinv.1; have hdLe := hinv.2.1; rcases hinv.2.2 with ⟨rem, hrm⟩
  have hremAt := hrm.1; have hdLen := hrm.2.1; have hgoEq := hrm.2.2
  fguard_split hltB hgeB
  · have hposLt : pos.toNat < nDt.toNat := by rwa [bv32_setWidth64_toNat] at hltB
    cases rem with
    | nil => exact (dt_decls_nil_contra hposLt hremAt).elim
    | cons dw rest =>
      rcases hremAt with ⟨h2ws, hr1⟩; rcases hr1.2.2 with ⟨mid, hr2⟩
      have hws0 := hr1.1; have hws1 := hr1.2.1; have hctAt := hr2.1; have hrestAt := hr2.2
      have hp1Lt : pos.toNat + 1 < nDt.toNat := Nat.lt_of_succ_le (hwsSz ▸ h2ws)
      have hposAdd1 : (pos + (1 : Val i64)).toNat = pos.toNat + 1 := bv64_add1_of_le_u32 hposLe
      have hposAdd2 : (pos + (2 : Val i64)).toNat = pos.toNat + 2 := bv64_add2_of_le_u32 hposLe
      fsteps_straight
      refine wp_call_rd32 hRd32 hdtBase4 hfit (dt_word_fit hdtLen hposLt) hhm.elim ?_
      fsteps_straight
      refine wp_call_rd32 hRd32 hdtBase4 hfit
        (by rw [hposAdd1]; exact dt_word_fit hdtLen hp1Lt) hhm.elim ?_
      let sidW : BitVec 32 := BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + pos.toNat))
      let nCtorsW : BitVec 32 :=
        BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pos + (1 : Val i64)).toNat))
      have hsidNat : sidW.toNat = dw.sortId.toNat := bv32_u32AtBytes_eq_word hposLt hws0
      have hncNat : nCtorsW.toNat = dw.ctors.size := by
        dsimp only [nCtorsW]; rw [hposAdd1]
        exact bv32_u32AtBytes_eq_ofNat hp1Lt (dt_ctors_size_le hwsSz hctAt) hws1
      fsteps_straight
      refine wp_join0_same
        (rawDtFindDeclIdx.go in0 wantDtId.toNat ph.toWire (dIdx.toNat + 1) rest =
          rawDtFindDeclIdx in0 dtWordOff nDt.toNat wantDtId.toNat)
        (fun _ hgoRest => ?_) (fun _ hJ1 => ?_)
      · fsteps_straight
        refine wp_loop2_same (t1 := i64) (t2 := i32)
          (fun pCur c =>
            pCur.toNat ≤ mid ∧ c.toNat ≤ dw.ctors.size ∧
            ∃ crem : List DtCtorWire,
              DtCtorsAt ws pCur.toNat crem mid ∧ c.toNat + crem.length = dw.ctors.size)
          (fun _ c => dw.ctors.size - c.toNat)
          (fun JI hJI => by
            fsteps_straight
            exact hJI (pos + (2 : Val i64)) 0#32
              ⟨by rw [hposAdd2]; exact (dtCtorsAt_pos_le hctAt).1, Nat.zero_le _,
                dw.ctors.toList, by rw [hposAdd2]; exact hctAt,
                by rw [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, Array.length_toList]⟩)
          (fun JI pCur c hinvI ihI => ?_)
        have hpLeM := hinvI.1; have hcLe := hinvI.2.1; rcases hinvI.2.2 with ⟨crem, hcr⟩
        have hcremAt := hcr.1; have hclen := hcr.2
        fguard_split hcltB hcgeB
        · have hcLt : c.toNat < dw.ctors.size := by
            change c.toNat < nCtorsW.toNat at hcltB; rwa [hncNat] at hcltB
          cases crem with
          | nil =>
            rw [List.length_nil, Nat.add_zero] at hclen
            exact absurd (hclen ▸ hcLt) (Nat.lt_irrefl _)
          | cons cw crest =>
            rcases hcremAt with ⟨m2, hcr0⟩; rcases hcr0.1 with ⟨hcwFit, hcw⟩
            have hcw1 := hcw.2.1
            have hcrestAt : DtCtorsAt ws (pCur.toNat + 2 + cw.selSyms.size) crest mid :=
              hcw.2.2.2 ▸ hcr0.2
            have hcwFitDt : pCur.toNat + 2 + cw.selSyms.size ≤ nDt.toNat := hwsSz ▸ hcwFit
            have hcw1Lt : pCur.toNat + 1 < nDt.toNat :=
              Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) hcwFitDt)
            have hmidLe : mid ≤ nDt.toNat := (dtDeclsAt_pos_le hrestAt).1
            have hpAdd1 : (pCur + (1 : Val i64)).toNat = pCur.toNat + 1 :=
              bv64_add1_of_le_u32 (Nat.le_trans hpLeM hmidLe)
            fsteps_straight
            refine wp_call_rd32 hRd32 hdtBase4 hfit
              (by rw [hpAdd1]; exact dt_word_fit hdtLen hcw1Lt) hhm.elim ?_
            let nSelsW : BitVec 32 :=
              BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pCur + (1 : Val i64)).toNat))
            have hnsEq : nSelsW.toNat = cw.selSyms.size := by
              dsimp only [nSelsW]; rw [hpAdd1]
              exact bv32_u32AtBytes_eq_ofNat hcw1Lt
                (Nat.le_trans (Nat.le_add_left _ _) hcwFitDt) hcw1
            have hpNext : (pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW).toNat =
                pCur.toNat + 2 + cw.selSyms.size := by
              rw [bv64_add2_sw32_of_le_u32 (Nat.le_trans hpLeM hmidLe), hnsEq]
            have hcSucc : (c + 1#32).toNat = c.toNat + 1 := bv32_succ_toNat (hncNat ▸ hcLt)
            fsteps_straight
            refine ihI (pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW) (c + 1#32)
              (by rw [hcSucc]; exact nat_lt_sub_succ hcLt)
              ⟨by rw [hpNext]; exact (dtCtorsAt_pos_le hcrestAt).1, by rw [hcSucc]; exact hcLt,
                crest, by rw [hpNext]; exact hcrestAt,
                by rw [List.length_cons] at hclen; rw [hcSucc]; exact nat_add_succ_eq hclen⟩
        · have hcGe : dw.ctors.size ≤ c.toNat := by
            change nCtorsW.toNat ≤ c.toNat at hcgeB; rwa [hncNat] at hcgeB
          have hcEq : c.toNat = dw.ctors.size := Nat.le_antisymm hcLe hcGe
          have hcremNil : crem = [] :=
            List.eq_nil_of_length_eq_zero (nat_add_eq_zero_right (hcEq ▸ hclen))
          subst hcremNil
          have hpMid : pCur.toNat = mid := hcremAt.1.symm
          have hposLtMid : pos.toNat < mid :=
            Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 1))
              (dtCtorsAt_pos_le hctAt).1
          have hmidLe : mid ≤ nDt.toNat := (dtDeclsAt_pos_le hrestAt).1
          rw [List.length_cons] at hdLen
          have hdLt : dIdx.toNat < dts.size :=
            Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) (Nat.le_of_eq hdLen)
          have hdSucc : (dIdx + 1#64).toNat = dIdx.toNat + 1 :=
            cpc_bv64_succ_toNat
              (Nat.lt_of_le_of_lt (Nat.le_trans hdLt (hdtsSz ▸ hndLe64)) (by decide : 64 < 2 ^ 64))
          fsteps_straight
          exact ih pCur (dIdx + 1#64) (by rw [hpMid]; exact nat_sub_lt_of_lt hposLtMid hmidLe)
            ⟨by rw [hpMid]; exact hmidLe, by rw [hdSucc]; exact hdLt,
              rest, by rw [hpMid]; exact hrestAt, by rw [hdSucc]; exact nat_add_succ_eq hdLen,
              by rw [hdSucc]; exact hgoRest⟩
      · fsteps_straight; refine wp_ld_ph_n_sorts hmPh rfl ?_
        fguard_split hsidLtB hsidGeB
        · have hsidLt : dw.sortId.toNat < ph.toWire.nSorts.toNat := by
            change sidW.toNat < ph.toWire.nSorts.toNat at hsidLtB; rwa [hsidNat] at hsidLtB
          fsteps_straight; refine wp_ld_ph_n_sorts hmPh rfl ?_; fsteps_straight
          refine wp_call_sortPack_prob hSortPack hpfm.1 hfit rfl hsidNat hsidLt hhm.elim ?_
          fsteps_straight
          let sp := rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat dw.sortId.toNat
          have hgoUnf : rawDtFindDeclIdx.go in0 wantDtId.toNat ph.toWire dIdx.toNat (dw :: rest) =
              if (sp >>> 32) = 9#64 ∧ (BitVec.setWidth 32 sp).toNat = wantDtId.toNat then
                BitVec.ofNat 64 dIdx.toNat
              else rawDtFindDeclIdx.go in0 wantDtId.toNat ph.toWire (dIdx.toNat + 1) rest := by
            rw [rawDtFindDeclIdx_go_cons]; simp only [hsidLt, ↓reduceIte]; rfl
          fguard_split htag hntag
          · fguard_split hidB hnidB
            · have htag' : (sp >>> 32) = 9#64 := htag
              have hid : (BitVec.setWidth 32 sp).toNat = wantDtId.toNat :=
                congrArg BitVec.toNat hidB
              fsteps_straight
              have hdEq : dIdx = rawDtFindDeclIdx in0 dtWordOff nDt.toNat wantDtId.toNat := by
                rw [← hgoEq, hgoUnf]
                simp only [htag', hid, and_self, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq]
              rw [hdEq]; exact hQ
            · have hnid : (BitVec.setWidth 32 sp).toNat ≠ wantDtId.toNat := fun h =>
                hnidB (BitVec.eq_of_toNat_eq h)
              fsteps_straight; apply hJ1
              rw [← hgoEq, hgoUnf]; simp only [hnid, and_false, ↓reduceIte]
          · have hntag' : (sp >>> 32) ≠ 9#64 := hntag
            fsteps_straight; apply hJ1
            rw [← hgoEq, hgoUnf]; simp only [hntag', false_and, ↓reduceIte]
        · have hsidGe : ¬ (dw.sortId.toNat < ph.toWire.nSorts.toNat) := by
            change ph.toWire.nSorts.toNat ≤ sidW.toNat at hsidGeB
            rw [hsidNat] at hsidGeB; exact Nat.not_lt_of_ge hsidGeB
          fsteps_straight; apply hJ1
          rw [← hgoEq, rawDtFindDeclIdx_go_cons]; simp only [hsidGe, ↓reduceIte]
  · have hposGe : nDt.toNat ≤ pos.toNat := by rwa [bv32_setWidth64_toNat] at hgeB
    have hposEq : pos.toNat = nDt.toNat := Nat.le_antisymm hposLe hposGe
    cases rem with
    | nil =>
      fsteps_straight
      have hbad : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) =
          rawDtFindDeclIdx in0 dtWordOff nDt.toNat wantDtId.toNat := by rw [← hgoEq]; rfl
      change Q (0xFFFFFFFFFFFFFFFF#64, ()) m; rw [hbad]; exact hQ
    | cons dw rest => exact (dt_decls_cons_contra hwsSz (hposEq ▸ hremAt)).elim

public theorem cpc_dt_sym_uses_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcDtSymUsesSpec xs m Q X →
      Func.wp Γ cpc_dt_sym_uses_body xs m Q X := by
  rintro ⟨dtBase, nDt, wantSym, ⟨⟩⟩ m Q X ⟨in0Ptr, in0, dtWordOff, nDecls, R, hsp⟩
  have hdtBase := hsp.1; have hfit := hsp.2.1; have hlen := hsp.2.2.1
  have hdtFr := hsp.2.2.2.1; have hm := hsp.2.2.2.2.1; have hQ := hsp.2.2.2.2.2; clear hsp
  rcases hdtFr with ⟨dts, hdt⟩; have hdec := hdt.1
  let ws := rawDtWords in0 dtWordOff nDt.toNat
  have hwsSz : ws.size = nDt.toNat := rawDtWords_size in0 dtWordOff nDt.toNat
  have hdtAt0 := dtDeclsAt_of_decodeDtTable ws dts hdec
  have husesEq := rawDtSymUses_eq_count in0 dtWordOff nDt.toNat wantSym.toNat dts hdec
  let ctorsCnt (cs : List DtCtorWire) : Nat :=
    (cs.flatMap fun cw =>
      cw.ctorSym.toNat :: cw.selSyms.toList.map UInt32.toNat).count wantSym.toNat
  let declsCnt (ds : List DtDeclWire) : Nat :=
    (ds.flatMap fun dw => dw.ctors.toList.flatMap fun cw =>
      cw.ctorSym.toNat :: cw.selSyms.toList.map UInt32.toNat).count wantSym.toNat
  have hhm : CtxBox ((bytes in0Ptr in0 ⋆ R) m) := hm
  clear hm
  dsimp only [Func.wp, cpc_dt_sym_uses_body]
  refine wp_loop2_same (t1 := i64) (t2 := i64)
    (fun pos hits =>
      pos.toNat ≤ nDt.toNat ∧ hits.toNat ≤ pos.toNat ∧
      ∃ rem : List DtDeclWire,
        DtDeclsAt ws pos.toNat rem nDt.toNat ∧
        hits.toNat + declsCnt rem = rawDtSymUses in0 dtWordOff nDt.toNat wantSym.toNat)
    (fun pos _ => nDt.toNat - pos.toNat)
    (fun J hJ => by
      fsteps_straight
      exact hJ 0#64 0#64 ⟨Nat.zero_le _, Nat.zero_le _, dts.toList,
        by rw [← hwsSz]; exact hdtAt0,
        by dsimp only [declsCnt]
           rw [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, husesEq]⟩)
    (fun J pos hits hinv ih => ?_)
  have hposLe := hinv.1; have hhitsLe := hinv.2.1; rcases hinv.2.2 with ⟨rem, hrm⟩
  have hremAt := hrm.1; have hsum := hrm.2
  fguard_split hltB hgeB
  · have hposLt : pos.toNat < nDt.toNat := by rwa [bv32_setWidth64_toNat] at hltB
    cases rem with
    | nil => exact (dt_decls_nil_contra hposLt hremAt).elim
    | cons dw rest =>
      rcases hremAt with ⟨h2ws, hr1⟩; rcases hr1.2.2 with ⟨mid, hr2⟩
      have hws1 := hr1.2.1; have hctAt := hr2.1; have hrestAt := hr2.2
      have hp1Lt : pos.toNat + 1 < nDt.toNat := Nat.lt_of_succ_le (hwsSz ▸ h2ws)
      have hposAdd1 := bv64_add1_of_le_u32 hposLe; have hposAdd2 := bv64_add2_of_le_u32 hposLe
      fsteps_straight
      refine wp_call_rd32 hRd32 hdtBase hfit
        (by rw [hposAdd1]; exact dt_word_fit hlen hp1Lt) hhm.elim ?_
      let nCtorsW : BitVec 32 :=
        BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pos + (1 : Val i64)).toNat))
      have hncNat : nCtorsW.toNat = dw.ctors.size := by
        dsimp only [nCtorsW]; rw [hposAdd1]
        exact bv32_u32AtBytes_eq_ofNat hp1Lt (dt_ctors_size_le hwsSz hctAt) hws1
      have hmidLe : mid ≤ nDt.toNat := (dtDeclsAt_pos_le hrestAt).1
      have hsplitDecl : declsCnt (dw :: rest) = ctorsCnt dw.ctors.toList + declsCnt rest := by
        dsimp only [declsCnt, ctorsCnt]; rw [List.flatMap_cons, List.count_append]
      fsteps_straight
      refine wp_loop3_same (t1 := i64) (t2 := i64) (t3 := i32)
        (fun pCur hCur c =>
          pCur.toNat ≤ mid ∧ hCur.toNat ≤ pCur.toNat ∧ c.toNat ≤ dw.ctors.size ∧
          ∃ crem : List DtCtorWire,
            DtCtorsAt ws pCur.toNat crem mid ∧ c.toNat + crem.length = dw.ctors.size ∧
            hCur.toNat + ctorsCnt crem + declsCnt rest =
              rawDtSymUses in0 dtWordOff nDt.toNat wantSym.toNat)
        (fun _ _ c => dw.ctors.size - c.toNat)
        (fun JI hJI => by
          fsteps_straight
          exact hJI (pos + (2 : Val i64)) hits 0#32
            ⟨by rw [hposAdd2]; exact (dtCtorsAt_pos_le hctAt).1,
              by rw [hposAdd2]; exact Nat.le_trans hhitsLe (Nat.le_add_right _ _),
              Nat.zero_le _, dw.ctors.toList, by rw [hposAdd2]; exact hctAt,
              by rw [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, Array.length_toList],
              by rw [hsplitDecl, ← Nat.add_assoc] at hsum; exact hsum⟩)
        (fun JI pCur hCur c hinvI ihI => ?_)
      have hpLeM := hinvI.1; have hhLe := hinvI.2.1; have hcLe := hinvI.2.2.1
      rcases hinvI.2.2.2 with ⟨crem, hcr⟩
      have hcremAt := hcr.1; have hclen := hcr.2.1; have hsumI := hcr.2.2
      fguard_split hcltB hcgeB
      · have hcLt : c.toNat < dw.ctors.size := by
          change c.toNat < nCtorsW.toNat at hcltB; rwa [hncNat] at hcltB
        cases crem with
        | nil =>
          rw [List.length_nil, Nat.add_zero] at hclen
          exact absurd (hclen ▸ hcLt) (Nat.lt_irrefl _)
        | cons cw crest =>
          rcases hcremAt with ⟨m2, hcr0⟩; rcases hcr0.1 with ⟨hcwFit, hcw⟩
          have hcw0 := hcw.1; have hcw1 := hcw.2.1; have hcwsel := hcw.2.2.1
          have hcrestAt : DtCtorsAt ws (pCur.toNat + 2 + cw.selSyms.size) crest mid :=
            hcw.2.2.2 ▸ hcr0.2
          have hcwFitDt : pCur.toNat + 2 + cw.selSyms.size ≤ nDt.toNat := hwsSz ▸ hcwFit
          have hcw1Lt : pCur.toNat + 1 < nDt.toNat :=
            Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) hcwFitDt)
          have hcw0Lt : pCur.toNat < nDt.toNat := Nat.lt_of_succ_le (Nat.le_of_lt hcw1Lt)
          have hpAdd1 := bv64_add1_of_le_u32 (Nat.le_trans hpLeM hmidLe)
          fsteps_straight
          refine wp_call_rd32 hRd32 hdtBase hfit (dt_word_fit hlen hcw0Lt) hhm.elim ?_
          fsteps_straight
          refine wp_call_rd32 hRd32 hdtBase hfit
            (by rw [hpAdd1]; exact dt_word_fit hlen hcw1Lt) hhm.elim ?_
          let ctorW : BitVec 32 := BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + pCur.toNat))
          let nSelsW : BitVec 32 :=
            BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pCur + (1 : Val i64)).toNat))
          have hctorNat : ctorW.toNat = cw.ctorSym.toNat := bv32_u32AtBytes_eq_word hcw0Lt hcw0
          have hnsEq : nSelsW.toNat = cw.selSyms.size := by
            dsimp only [nSelsW]; rw [hpAdd1]
            exact bv32_u32AtBytes_eq_ofNat hcw1Lt (Nat.le_trans (Nat.le_add_left _ _) hcwFitDt) hcw1
          have hsplitCtor : ctorsCnt (cw :: crest) =
              (if cw.ctorSym.toNat = wantSym.toNat then 1 else 0) +
              (cw.selSyms.toList.map UInt32.toNat).count wantSym.toNat + ctorsCnt crest := by
            dsimp only [ctorsCnt]
            rw [List.flatMap_cons, List.count_append, count_cons_eq_ite_add, Nat.add_assoc]
          fsteps_straight
          refine wp_join1_same (t1 := i64)
            (fun h1 => h1.toNat = hCur.toNat + (if cw.ctorSym.toNat = wantSym.toNat then 1 else 0))
            (fun _ h1 hh1Eq => ?_) (fun J1 hJ1 => ?_)
          · dsimp only [Blocks.get]; fsteps_straight
            refine wp_loop2_same (t1 := i64) (t2 := i32)
              (fun hJ j =>
                j.toNat ≤ cw.selSyms.size ∧ hJ.toNat ≤ pCur.toNat + 2 + j.toNat ∧
                hJ.toNat + ((cw.selSyms.toList.drop j.toNat).map UInt32.toNat).count wantSym.toNat +
                  ctorsCnt crest + declsCnt rest =
                  rawDtSymUses in0 dtWordOff nDt.toNat wantSym.toNat)
              (fun _ j => cw.selSyms.size - j.toNat)
              (fun JS hJS => by
                fsteps_straight
                exact hJS h1 0#32 ⟨Nat.zero_le _,
                  by rw [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
                     exact Nat.le_trans (symUses_hit_le hh1Eq hhLe) (Nat.le_succ _),
                  by simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.drop_zero]
                     rw [hsplitCtor] at hsumI; rw [hh1Eq]
                     simp only [Nat.add_assoc] at hsumI ⊢; exact hsumI⟩)
              (fun JS hJ j hinvS ihS => ?_)
            have hjLe := hinvS.1; have hhJLe := hinvS.2.1; have hsumS := hinvS.2.2
            fguard_split hjltB hjgeB
            · have hjLt : j.toNat < cw.selSyms.size := by
                change j.toNat < nSelsW.toNat at hjltB; rwa [hnsEq] at hjltB
              have hidxLt : pCur.toNat + 2 + j.toNat < nDt.toNat :=
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt _) hcwFitDt
              have hidxAdd := bv64_add2_sw32_of_le_u32 (k := j) (Nat.le_trans hpLeM hmidLe)
              have hdropSplit :
                  ((cw.selSyms.toList.drop j.toNat).map UInt32.toNat).count wantSym.toNat =
                  (if (cw.selSyms[j.toNat]'hjLt).toNat = wantSym.toNat then 1 else 0) +
                  ((cw.selSyms.toList.drop (j.toNat + 1)).map UInt32.toNat).count
                    wantSym.toNat := by
                rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hjLt),
                  List.map_cons, count_cons_eq_ite_add]; rfl
              have hjSucc : (j + 1#32).toNat = j.toNat + 1 := bv32_succ_toNat (hnsEq ▸ hjLt)
              refine wp_join1_same (t1 := i64)
                (fun h2 => h2.toNat = hJ.toNat +
                  (if (cw.selSyms[j.toNat]'hjLt).toNat = wantSym.toNat then 1 else 0))
                (fun _ h2 hh2Eq => by
                  dsimp only [Blocks.get]; fsteps_straight
                  exact ihS h2 (j + 1#32) (by rw [hjSucc]; exact nat_lt_sub_succ hjLt)
                    ⟨by rw [hjSucc]; exact hjLt,
                      by rw [hjSucc, ← Nat.add_assoc]; exact symUses_hit_le hh2Eq hhJLe,
                      by rw [hjSucc]; rw [hdropSplit] at hsumS; rw [hh2Eq]
                         simp only [Nat.add_assoc] at hsumS ⊢; exact hsumS⟩)
                (fun J2 hJ2 => by
                  fsteps_straight
                  refine wp_call_rd32 hRd32 hdtBase hfit
                    (by rw [hidxAdd]; exact dt_word_fit hlen hidxLt) hhm.elim ?_
                  let selW : BitVec 32 := BitVec.ofNat 32 (u32AtBytes in0
                    (dtWordOff + (pCur + (2 : Val i64) + BitVec.setWidth 64 j).toNat))
                  have hselNat : selW.toNat = (cw.selSyms[j.toNat]'hjLt).toNat := by
                    dsimp only [selW]
                    rw [hidxAdd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _),
                      ← rawDtWords_get in0 dtWordOff nDt.toNat (pCur.toNat + 2 + j.toNat) hidxLt,
                      hcwsel j.toNat hjLt]
                  fguard_split heqB hneB
                  · have heq : (cw.selSyms[j.toNat]'hjLt).toNat = wantSym.toNat := by
                      rw [← hselNat]; exact congrArg BitVec.toNat heqB
                    have hadd := bv64_succ_toNat_u32 nDt (Nat.le_trans hhJLe (Nat.le_of_lt hidxLt))
                    fsteps_straight; exact hJ2 (hJ + 1#64) (by simp only [heq, ↓reduceIte, hadd])
                  · have hne : (cw.selSyms[j.toNat]'hjLt).toNat ≠ wantSym.toNat := by
                      rw [← hselNat]; exact fun h => hneB (BitVec.eq_of_toNat_eq h)
                    fsteps_straight; exact hJ2 hJ (by simp only [hne, ↓reduceIte, Nat.add_zero]))
            · have hjGe : cw.selSyms.size ≤ j.toNat := by
                change nSelsW.toNat ≤ j.toNat at hjgeB; rwa [hnsEq] at hjgeB
              have hjEq : j.toNat = cw.selSyms.size := Nat.le_antisymm hjLe hjGe
              have hdropNil : cw.selSyms.toList.drop j.toNat = [] := by
                rw [List.drop_eq_nil_iff, Array.length_toList, hjEq]; exact Nat.le_refl _
              rw [hdropNil] at hsumS
              simp only [List.map_nil, List.count_nil, Nat.add_zero] at hsumS
              have hpNext : (pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW).toNat =
                  pCur.toNat + 2 + cw.selSyms.size := by
                rw [bv64_add2_sw32_of_le_u32 (Nat.le_trans hpLeM hmidLe), hnsEq]
              have hcSucc : (c + 1#32).toNat = c.toNat + 1 := bv32_succ_toNat (hncNat ▸ hcLt)
              fsteps_straight
              refine ihI (pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW) hJ (c + 1#32)
                (by rw [hcSucc]; exact nat_lt_sub_succ hcLt)
                ⟨by rw [hpNext]; exact (dtCtorsAt_pos_le hcrestAt).1,
                  by rw [hpNext, ← hjEq]; exact hhJLe, by rw [hcSucc]; exact hcLt,
                  crest, by rw [hpNext]; exact hcrestAt,
                  by rw [List.length_cons] at hclen; rw [hcSucc]; exact nat_add_succ_eq hclen,
                  hsumS⟩
          · fguard_split heqB hneB
            · have heq : cw.ctorSym.toNat = wantSym.toNat := by
                rw [← hctorNat]; exact congrArg BitVec.toNat heqB
              have hadd := bv64_succ_toNat_u32 nDt (Nat.le_trans hhLe (Nat.le_trans hpLeM hmidLe))
              fsteps_straight; exact hJ1 (hCur + 1#64) (by simp only [heq, ↓reduceIte, hadd])
            · have hne : cw.ctorSym.toNat ≠ wantSym.toNat := by
                rw [← hctorNat]; exact fun h => hneB (BitVec.eq_of_toNat_eq h)
              fsteps_straight; exact hJ1 hCur (by simp only [hne, ↓reduceIte, Nat.add_zero])
      · have hcGe : dw.ctors.size ≤ c.toNat := by
          change nCtorsW.toNat ≤ c.toNat at hcgeB; rwa [hncNat] at hcgeB
        have hcEq : c.toNat = dw.ctors.size := Nat.le_antisymm hcLe hcGe
        have hcremNil : crem = [] :=
          List.eq_nil_of_length_eq_zero (nat_add_eq_zero_right (hcEq ▸ hclen))
        subst hcremNil
        have hpMid : pCur.toNat = mid := hcremAt.1.symm
        have hposLtMid : pos.toNat < mid :=
          Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 1)) (dtCtorsAt_pos_le hctAt).1
        simp only [ctorsCnt, List.flatMap_nil, List.count_nil, Nat.add_zero] at hsumI
        fsteps_straight
        exact ih pCur hCur (by rw [hpMid]; exact nat_sub_lt_of_lt hposLtMid hmidLe)
          ⟨by rw [hpMid]; exact hmidLe, hhLe, rest, by rw [hpMid]; exact hrestAt, hsumI⟩
  · have hposGe : nDt.toNat ≤ pos.toNat := by rwa [bv32_setWidth64_toNat] at hgeB
    have hposEq : pos.toNat = nDt.toNat := Nat.le_antisymm hposLe hposGe
    cases rem with
    | nil =>
      simp only [declsCnt, List.flatMap_nil, List.count_nil, Nat.add_zero] at hsum
      fsteps_straight
      have heq : hits = BitVec.ofNat 64 (rawDtSymUses in0 dtWordOff nDt.toNat wantSym.toNat) := by
        rw [← hsum, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [heq]; exact hQ
    | cons dw rest => exact (dt_decls_cons_contra hwsSz (hposEq ▸ hremAt)).elim

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
