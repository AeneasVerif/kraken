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
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
import Init.Omega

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
    (rawDtWords in0 dtWordOff nDt).size = nDt := by
  simp only [rawDtWords, Array.size_ofFn]

public theorem rawDtWords_get (in0 : List UInt8) (dtWordOff nDt i : Nat) (hi : i < nDt) :
    ((rawDtWords in0 dtWordOff nDt)[i]'(by rw [rawDtWords_size]; exact hi)).toNat =
      u32AtBytes in0 (dtWordOff + i) := by
  simp only [rawDtWords, Array.getElem_ofFn]
  exact Nat.mod_eq_of_lt (u32AtBytes_lt in0 (dtWordOff + i))

private theorem array_size_toArray {α : Type} (l : List α) : l.toArray.size = l.length := rfl

private theorem array_push_append {α : Type} (l : List α) (x : α) (suf : Array α) :
    l.toArray ++ (#[x] ++ suf) = (l ++ [x]).toArray ++ suf :=
  Array.toList_inj.mp (by simp only [Array.toList_append, List.append_assoc])

private theorem decodeDtCtorsAux_acc (ws : Array UInt32) :
    ∀ (k pos : Nat) (acc : List DtCtorWire),
      decodeDtCtorsAux ws k pos acc =
        (decodeDtCtorsAux ws k pos []).map fun p => (acc.reverse.toArray ++ p.1, p.2)
  | 0, pos, acc => by
    simp only [decodeDtCtorsAux, List.reverse_nil, Option.map_some, Array.append_empty]
  | k + 1, pos, acc => by
    dsimp only [decodeDtCtorsAux, bind, Bind.bind, Option.bind]
    by_cases h1 : pos + 1 < ws.size
    · simp only [h1, ↓reduceDIte]
      cases hslice : decodeSymSlice? ws (pos + 2) ws[pos + 1].toNat with
      | none => simp only [Option.map_none]
      | some sp =>
        rcases sp with ⟨sels, pos'⟩
        dsimp only
        rw [decodeDtCtorsAux_acc ws k pos' (⟨ws[pos], sels⟩ :: acc),
          decodeDtCtorsAux_acc ws k pos' [⟨ws[pos], sels⟩]]
        cases decodeDtCtorsAux ws k pos' [] with
        | none => rfl
        | some res =>
          rcases res with ⟨cs, posEnd⟩
          simp only [Option.map_some, List.reverse_cons, List.reverse_nil, List.nil_append,
            Prod.mk.injEq, Option.some.injEq, and_true]
          exact Array.toList_inj.mp (by simp only [Array.toList_append, List.append_assoc])
    · simp only [h1, ↓reduceDIte, Option.map_none]

private theorem decodeDtTableAux_acc (ws : Array UInt32) :
    ∀ (fuel pos : Nat) (acc : List DtDeclWire),
      decodeDtTableAux ws fuel pos acc =
        (decodeDtTableAux ws fuel pos []).map fun dts => acc.reverse.toArray ++ dts
  | 0, pos, acc => by
    dsimp only [decodeDtTableAux, bind, Bind.bind, Option.bind]
    by_cases heq : (pos == ws.size)
    · simp only [heq, ↓reduceIte, List.reverse_nil, Option.map_some, Option.some.injEq]
      exact Array.toList_inj.mp (by simp only [Array.toList_append, List.append_nil])
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  | fuel + 1, pos, acc => by
    dsimp only [decodeDtTableAux, bind, Bind.bind, Option.bind]
    by_cases heq : (pos == ws.size)
    · simp only [heq, ↓reduceIte, List.reverse_nil, Option.map_some, Option.some.injEq]
      exact Array.toList_inj.mp (by simp only [Array.toList_append, List.append_nil])
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : pos + 1 < ws.size
      · simp only [h1, ↓reduceDIte]
        cases hct : decodeDtCtorsAux ws ws[pos + 1].toNat (pos + 2) [] with
        | none => simp only [Option.map_none]
        | some cp =>
          rcases cp with ⟨ctors, pos'⟩
          dsimp only
          by_cases hlt : pos < pos'
          · simp only [hlt, ↓reduceIte]
            rw [decodeDtTableAux_acc ws fuel pos' (⟨ws[pos], ctors⟩ :: acc),
              decodeDtTableAux_acc ws fuel pos' [⟨ws[pos], ctors⟩]]
            cases decodeDtTableAux ws fuel pos' [] with
            | none => rfl
            | some suf =>
              simp only [Option.map_some, List.reverse_cons, List.reverse_nil, List.nil_append,
                Option.some.injEq]
              exact Array.toList_inj.mp (by simp only [Array.toList_append, List.append_assoc])
          · simp only [hlt, ↓reduceIte, Option.map_none]
      · simp only [h1, ↓reduceDIte, Option.map_none]

private theorem decodeDtTableAux_fuel_mono (ws : Array UInt32) :
    ∀ {f1 f2 pos : Nat} {dts : Array DtDeclWire},
      f1 ≤ f2 → decodeDtTableAux ws f1 pos [] = some dts →
      decodeDtTableAux ws f2 pos [] = some dts
  | 0, f2, pos, dts, _, h => by
    cases f2 with
    | zero => exact h
    | succ f2' =>
      dsimp only [decodeDtTableAux, bind, Bind.bind, Option.bind] at h ⊢
      by_cases heq : (pos == ws.size)
      · simp only [heq, ↓reduceIte] at h ⊢; exact h
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        cases h
  | f1 + 1, f2, pos, dts, hle, h => by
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
            rcases cp with ⟨ctors, pos'⟩
            simp only [hct] at h ⊢
            by_cases hlt : pos < pos'
            · simp only [hlt, ↓reduceIte] at h ⊢
              rw [decodeDtTableAux_acc ws f1 pos' [⟨ws[pos], ctors⟩]] at h
              rw [decodeDtTableAux_acc ws f2' pos' [⟨ws[pos], ctors⟩]]
              cases hsuf : decodeDtTableAux ws f1 pos' [] with
              | none => simp only [hsuf, Option.map_none] at h; cases h
              | some suf =>
                simp only [hsuf, Option.map_some] at h
                rw [decodeDtTableAux_fuel_mono ws (Nat.le_of_succ_le_succ hle) hsuf]
                exact h
            · simp only [hlt, ↓reduceIte] at h; cases h
        · simp only [h1, ↓reduceDIte] at h; cases h

@[expose] public def DtCtorAt (ws : Array UInt32) (pos : Nat) (cw : DtCtorWire) (pos' : Nat) :
    Prop :=
  ∃ hfit : pos + 2 + cw.selSyms.size ≤ ws.size,
    ws[pos]'(by omega) = cw.ctorSym ∧
    ws[pos + 1]'(by omega) = UInt32.ofNat cw.selSyms.size ∧
    (∀ j (hj : j < cw.selSyms.size), ws[pos + 2 + j]'(by omega) = cw.selSyms[j]'hj) ∧
    pos' = pos + 2 + cw.selSyms.size

@[expose] public def DtCtorsAt (ws : Array UInt32) : Nat → List DtCtorWire → Nat → Prop
  | pos, [], pos' => pos' = pos ∧ pos ≤ ws.size
  | pos, cw :: rest, pos' => ∃ mid, DtCtorAt ws pos cw mid ∧ DtCtorsAt ws mid rest pos'

@[expose] public def DtDeclsAt (ws : Array UInt32) : Nat → List DtDeclWire → Nat → Prop
  | pos, [], pos' => pos' = pos ∧ pos ≤ ws.size
  | pos, dw :: rest, pos' =>
    ∃ hfit : pos + 2 ≤ ws.size,
      ws[pos]'(by omega) = dw.sortId ∧
      ws[pos + 1]'(by omega) = UInt32.ofNat dw.ctors.size ∧
      ∃ mid, DtCtorsAt ws (pos + 2) dw.ctors.toList mid ∧ DtDeclsAt ws mid rest pos'

public theorem dtCtorsAt_pos_le {ws : Array UInt32} {pos pos' : Nat} {cs : List DtCtorWire}
    (h : DtCtorsAt ws pos cs pos') : pos ≤ pos' ∧ pos' ≤ ws.size := by
  induction cs generalizing pos with
  | nil => rcases h with ⟨rfl, hle⟩; exact ⟨Nat.le_refl _, hle⟩
  | cons cw rest ih =>
    rcases h with ⟨mid, ⟨_, _, _, _, hmid⟩, hrest⟩
    have hr := ih hrest; omega

public theorem dtDeclsAt_pos_le {ws : Array UInt32} {pos pos' : Nat} {ds : List DtDeclWire}
    (h : DtDeclsAt ws pos ds pos') : pos ≤ pos' ∧ pos' ≤ ws.size := by
  induction ds generalizing pos with
  | nil => rcases h with ⟨rfl, hle⟩; exact ⟨Nat.le_refl _, hle⟩
  | cons dw rest ih =>
    rcases h with ⟨_, _, _, mid, hct, hrest⟩
    have hmid := (dtCtorsAt_pos_le hct).1
    have hr := ih hrest
    omega

private theorem dtCtorsAt_of_decodeDtCtorsAux (ws : Array UInt32) :
    ∀ (k pos : Nat) (cs : Array DtCtorWire) (pos' : Nat),
      decodeDtCtorsAux ws k pos [] = some (cs, pos') →
      pos ≤ ws.size →
      cs.size = k ∧ DtCtorsAt ws pos cs.toList pos'
  | 0, pos, cs, pos', h, hpos => by
    simp only [decodeDtCtorsAux, List.reverse_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, hpos⟩
  | k + 1, pos, cs, pos', h, _ => by
    dsimp only [decodeDtCtorsAux, bind, Bind.bind, Option.bind] at h
    by_cases h1 : pos + 1 < ws.size
    · simp only [h1, ↓reduceDIte] at h
      cases hslice : decodeSymSlice? ws (pos + 2) ws[pos + 1].toNat with
      | none => simp only [hslice] at h; cases h
      | some sp =>
        rcases sp with ⟨sels, pos1⟩
        simp only [hslice] at h
        unfold decodeSymSlice? at hslice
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
            have hih := dtCtorsAt_of_decodeDtCtorsAux ws k (pos + 2 + ws[pos + 1].toNat)
              crest posEnd hrec hfit
            have hselsSz : (ws.extract (pos + 2) (pos + 2 + ws[pos + 1].toNat)).size =
                ws[pos + 1].toNat := by
              rw [Array.size_extract, Nat.min_eq_left hfit, Nat.add_sub_cancel_left]
            refine ⟨by
              simp only [Array.size_append, array_size_toArray, List.length_singleton, hih.1,
                Nat.add_comm 1 k], ?_⟩
            simp only [Array.toList_append, List.singleton_append]
            refine ⟨pos + 2 + ws[pos + 1].toNat, ?_, hih.2⟩
            refine ⟨by dsimp only; rw [hselsSz]; exact hfit, rfl, ?_, ?_,
              by dsimp only; rw [hselsSz]⟩
            · dsimp only; simp only [hselsSz, UInt32.ofNat_toNat]
            · intro j hj
              simp only [Array.getElem_extract]
        · simp only [hfit, ↓reduceIte] at hslice; cases hslice
    · simp only [h1, ↓reduceDIte] at h; cases h

private theorem dtDeclsAt_of_decodeDtTableAux (ws : Array UInt32) :
    ∀ (fuel pos : Nat) (dts : Array DtDeclWire),
      decodeDtTableAux ws fuel pos [] = some dts →
      pos ≤ ws.size →
      DtDeclsAt ws pos dts.toList ws.size
  | 0, pos, dts, h, hpos => by
    dsimp only [decodeDtTableAux, bind, Bind.bind, Option.bind] at h
    by_cases heq : (pos == ws.size)
    · simp only [heq, ↓reduceIte, List.reverse_nil, Option.some.injEq] at h
      have hpe : pos = ws.size := beq_iff_eq.mp heq
      subst h; exact ⟨hpe.symm, hpos⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | fuel + 1, pos, dts, h, hpos => by
    dsimp only [decodeDtTableAux, bind, Bind.bind, Option.bind] at h
    by_cases heq : (pos == ws.size)
    · simp only [heq, ↓reduceIte, List.reverse_nil, Option.some.injEq] at h
      have hpe : pos = ws.size := beq_iff_eq.mp heq
      subst h; exact ⟨hpe.symm, hpos⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h1 : pos + 1 < ws.size
      · simp only [h1, ↓reduceDIte] at h
        cases hct : decodeDtCtorsAux ws ws[pos + 1].toNat (pos + 2) [] with
        | none => simp only [hct] at h; cases h
        | some cp =>
          rcases cp with ⟨ctors, pos'⟩
          simp only [hct] at h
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
              have hpos'Le : pos' ≤ ws.size := (dtCtorsAt_pos_le hctAt.2).2
              have hih := dtDeclsAt_of_decodeDtTableAux ws fuel pos' drest hrec hpos'Le
              simp only [Array.toList_append, List.singleton_append]
              refine ⟨Nat.succ_le_of_lt h1, rfl, ?_, pos', hctAt.2, hih⟩
              dsimp only; simp only [hctAt.1, UInt32.ofNat_toNat]
          · simp only [hlt, ↓reduceIte] at h; cases h
      · simp only [h1, ↓reduceDIte] at h; cases h

public theorem dtDeclsAt_of_decodeDtTable (ws : Array UInt32) (dts : Array DtDeclWire)
    (h : decodeDtTable? ws = some dts) :
    DtDeclsAt ws 0 dts.toList ws.size :=
  dtDeclsAt_of_decodeDtTableAux ws ws.size 0 dts h (Nat.zero_le _)

public theorem rawDtFindDeclIdx_eq_go (in0 : List UInt8) (dtWordOff nDt wantDtId : Nat)
    (dts : Array DtDeclWire) (hdec : decodeDtTable? (rawDtWords in0 dtWordOff nDt) = some dts) :
    rawDtFindDeclIdx in0 dtWordOff nDt wantDtId =
      rawDtFindDeclIdx.go in0 wantDtId (probHdrAt in0).toWire 0 dts.toList := by
  unfold rawDtFindDeclIdx
  rw [hdec]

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
    (hlt : sid < nSorts) :
    rawSortPack in0 cert nSorts sid = rawSortPack in0 in0 nSorts sid := by
  unfold rawSortPack rawSortRec; simp only [hlt, ↓reduceIte]

public theorem rawDtSymUses_eq_count (in0 : List UInt8) (dtWordOff nDt wantSym : Nat)
    (dts : Array DtDeclWire) (hdec : decodeDtTable? (rawDtWords in0 dtWordOff nDt) = some dts) :
    rawDtSymUses in0 dtWordOff nDt wantSym =
      (dts.toList.flatMap fun dw =>
        dw.ctors.toList.flatMap fun cw =>
          cw.ctorSym.toNat :: cw.selSyms.toList.map UInt32.toNat).count wantSym := by
  unfold rawDtSymUses
  rw [hdec]

private theorem bv64_shr_and1_eq1 (v : BitVec 64) {k : Nat} (_hk : k < 64) :
    ((v >>> k) &&& 1#64) = 1#64 ↔ v.getLsbD k = true := by
  constructor
  · intro h
    have h0 := congrArg (fun x => x.getLsbD 0) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.add_zero,
      BitVec.getLsbD_one, show decide (0 < 64) = true from rfl, decide_true, Bool.and_true] at h0
    exact h0
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro b _hb64
    by_cases hb : b = 0
    · subst hb
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.add_zero, h,
        BitVec.getLsbD_one, show decide (0 < 64) = true from rfl, decide_true, Bool.and_self]
    · simp only [BitVec.getLsbD_and, BitVec.getLsbD_one, decide_eq_false hb, Bool.and_false]

public theorem bv64_bit_or_shl (m : BitVec 64) {i j : Nat} (hj : j < 64) :
    (((m ||| (1#64 <<< i)) >>> j) &&& 1#64) = 1#64 ↔
      ((m >>> j) &&& 1#64) = 1#64 ∨ i = j := by
  rw [bv64_shr_and1_eq1 _ hj, bv64_shr_and1_eq1 m hj, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  by_cases hij : i = j
  · subst hij
    simp only [hj, Nat.sub_self, decide_eq_false (Nat.lt_irrefl i), Bool.not_false,
      BitVec.getLsbD_one, show decide (0 < 64) = true from rfl, decide_true, Bool.and_self,
      Bool.or_true, or_true]
  · simp only [Bool.or_eq_true, hij, or_false]
    constructor
    · intro hor
      rcases hor with hm | hsh
      · exact hm
      · exfalso
        by_cases hlt : j < i
        · simp only [hj, decide_eq_true hlt, Bool.not_true, Bool.and_false, Bool.false_and] at hsh
          cases hsh
        · have hnz : 0 < j - i := Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hij)
          have h1 : (1#64 : BitVec 64).getLsbD (j - i) = false := by
            rw [BitVec.getLsbD_one, show decide (j - i = 0) = false from
              decide_eq_false (Nat.ne_of_gt hnz), Bool.and_false]
          simp only [hj, h1, Bool.and_false] at hsh
          cases hsh
    · exact Or.inl

public theorem bv64_bit_allOnes {i : Nat} (hi : i < 64) :
    ((0xFFFFFFFFFFFFFFFF#64 >>> i) &&& 1#64) = 1#64 := by
  have hall : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  rw [hall, bv64_shr_and1_eq1 _ hi, BitVec.getLsbD_allOnes, decide_eq_true_eq]
  exact hi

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
      have h1i : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
      have h1ni : 1 ≤ 2 ^ (n - i) := Nat.one_le_pow (n - i) 2 (by decide)
      have hmul : (2 ^ (n - i) - 1) * 2 ^ i + 2 ^ i = 2 ^ (n - i) * 2 ^ i := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h1ni)]
      omega
    have hposI : 0 < 2 ^ i := Nat.one_le_pow i 2 (by decide)
    have hdiv : (2 ^ n - 1) / 2 ^ i = 2 ^ (n - i) - 1 := by
      rw [hpow, Nat.add_mul_div_right _ _ hposI, Nat.div_eq_of_lt (by omega)]; omega
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    have hni : 1 ≤ n - i := Nat.sub_pos_of_lt hi
    have heven : 2 ∣ 2 ^ (n - i) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hni
      rw [hk, Nat.pow_succ]; exact ⟨2 ^ k, by omega⟩
    have hpos : 1 ≤ 2 ^ (n - i) := Nat.one_le_pow (n - i) 2 (by decide)
    have hmod : (2 ^ (n - i) - 1) % 2 = 1 := by rcases heven with ⟨q, hq⟩; omega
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
  rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hc]

public theorem bv64_add1_val_toNat {x : BitVec 64} (hc : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : Val i64)).toNat = x.toNat + 1 :=
  bv64_add_const_toNat (c := 1) hc

public theorem bv64_add2_val_toNat {x : BitVec 64} (hc : x.toNat + 2 < 2 ^ 64) :
    (x + (2 : Val i64)).toNat = x.toNat + 2 :=
  bv64_add_const_toNat (c := 2) hc

public theorem bv64_ult_sw32_true {a : BitVec 64} {b : BitVec 32}
    (h : a.ult (BitVec.setWidth 64 b) = true) : a.toNat < b.toNat := by
  rw [BitVec.ult, decide_eq_true_eq, bv32_setWidth64_toNat] at h
  exact h

public theorem bv64_ult_sw32_false {a : BitVec 64} {b : BitVec 32}
    (h : a.ult (BitVec.setWidth 64 b) = false) : b.toNat ≤ a.toNat := by
  rw [BitVec.ult, decide_eq_false_iff_not, bv32_setWidth64_toNat] at h
  exact Nat.le_of_not_lt h

public theorem bv64_ult_sw32_rhs_false {a : BitVec 64} {b : BitVec 32}
    (h : (BitVec.setWidth 64 b).ult a = false) : a.toNat ≤ b.toNat := by
  rw [BitVec.ult, decide_eq_false_iff_not, bv32_setWidth64_toNat] at h
  exact Nat.le_of_not_lt h

public theorem bv32_ult_true {a b : BitVec 32} (h : a.ult b = true) : a.toNat < b.toNat := by
  rw [BitVec.ult, decide_eq_true_eq] at h; exact h

public theorem bv32_ult_false {a b : BitVec 32} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  rw [BitVec.ult, decide_eq_false_iff_not] at h; exact Nat.le_of_not_lt h

public theorem bv32_ule_false {a b : BitVec 32} (h : a.ule b = false) : b.toNat < a.toNat := by
  rw [BitVec.ule, decide_eq_false_iff_not] at h; exact Nat.lt_of_not_le h

public theorem dtCtorsAt_len_le {ws : Array UInt32} {p p' : Nat} {cs : List DtCtorWire}
    (h : DtCtorsAt ws p cs p') : p + 2 * cs.length ≤ p' := by
  induction cs generalizing p with
  | nil =>
    rcases h with ⟨rfl, _⟩
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.le_refl]
  | cons cw cr ih =>
    rcases h with ⟨m2, ⟨_, _, _, _, hm2⟩, hr⟩
    have := ih hr
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

public theorem rawDtSymUses_le_nDt {in0 : List UInt8} {dtWordOff nDt nDecls wantSym : Nat}
    (hdtFr : RawDtFramed in0 dtWordOff nDt nDecls) :
    rawDtSymUses in0 dtWordOff nDt wantSym ≤ nDt := by
  rcases hdtFr with ⟨dts, hdec, _, _, _⟩
  rw [rawDtSymUses_eq_count in0 dtWordOff nDt wantSym dts hdec]
  have hcl : ∀ cs pc pm, DtCtorsAt (rawDtWords in0 dtWordOff nDt) pc cs pm →
      (cs.flatMap fun cw => cw.ctorSym.toNat :: cw.selSyms.toList.map UInt32.toNat).length ≤
        pm - pc := by
    intro cs; induction cs with
    | nil =>
      intro pc pm _
      simp only [List.flatMap_nil, List.length_nil, Nat.zero_le]
    | cons cw cr ihc =>
      intro pc pm ⟨m2, ⟨_, _, _, _, hm2⟩, hcr⟩
      have h1 := ihc m2 pm hcr; have h3 := dtCtorsAt_pos_le hcr
      rw [List.flatMap_cons, List.length_append, List.length_cons, List.length_map,
        Array.length_toList]
      omega
  have hlenLs : ∀ ds p p', DtDeclsAt (rawDtWords in0 dtWordOff nDt) p ds p' →
      (ds.flatMap fun dw => dw.ctors.toList.flatMap fun cw =>
        cw.ctorSym.toNat :: cw.selSyms.toList.map UInt32.toNat).length ≤ p' - p := by
    intro ds; induction ds with
    | nil =>
      intro p p' _
      simp only [List.flatMap_nil, List.length_nil, Nat.zero_le]
    | cons dw dr ihd =>
      intro p p' ⟨_, _, _, mid, hct, hrest⟩
      have hr := ihd mid p' hrest
      have h1 := hcl dw.ctors.toList (p + 2) mid hct
      have h2 := dtCtorsAt_pos_le hct; have h3 := dtDeclsAt_pos_le hrest
      rw [List.flatMap_cons, List.length_append]
      omega
  have hbd := hlenLs dts.toList 0 (rawDtWords in0 dtWordOff nDt).size
    (dtDeclsAt_of_decodeDtTable _ _ hdec)
  have hcntLe := List.count_le_length (a := wantSym)
    (l := dts.toList.flatMap fun dw => dw.ctors.toList.flatMap fun cw =>
      cw.ctorSym.toNat :: cw.selSyms.toList.map UInt32.toNat)
  rw [rawDtWords_size] at hbd; omega

/-! ## 2. `cpc_dt_decl_count`, `cpc_dt_find_decl_idx`, `cpc_dt_sym_uses` WP Proofs -/

private theorem bv64_add1_of_le_u32 {x : BitVec 64} {n : BitVec 32} (h : x.toNat ≤ n.toNat) :
    (x + (1 : Val i64)).toNat = x.toNat + 1 :=
  bv64_add1_val_toNat
    (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_le_of_lt h n.isLt)) (by decide))

private theorem bv64_add2_of_le_u32 {x : BitVec 64} {n : BitVec 32} (h : x.toNat ≤ n.toNat) :
    (x + (2 : Val i64)).toNat = x.toNat + 2 :=
  bv64_add2_val_toNat
    (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt h n.isLt) 2) (by decide))

private theorem bv64_add2_sw32_of_le_u32 {p : BitVec 64} {n k : BitVec 32}
    (hp : p.toNat ≤ n.toNat) :
    (p + (2 : Val i64) + BitVec.setWidth 64 k).toNat = p.toNat + 2 + k.toNat := by
  have hk := k.isLt; have hn := n.isLt
  rw [bv64_add_toNat (by rw [bv64_add2_of_le_u32 hp, bv32_setWidth64_toNat]; omega),
    bv64_add2_of_le_u32 hp, bv32_setWidth64_toNat]

private theorem bv32_succ_toNat {c lim : BitVec 32} (h : c.toNat < lim.toNat) :
    (c + 1#32).toNat = c.toNat + 1 := by
  have hlim := lim.isLt
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega)]

private theorem bv64_succ_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem bv64_succ_toNat_u32 (n : BitVec 32) {x : BitVec 64} (h : x.toNat ≤ n.toNat) :
    (x + 1#64).toNat = x.toNat + 1 :=
  bv64_succ_toNat (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_le_of_lt h n.isLt)) (by decide))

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

private theorem bv64_ule_64_false {x : BitVec 64} (h : (64#64 : BitVec 64).ule x = false) :
    x.toNat < 64 := by
  rw [BitVec.ule, decide_eq_false_iff_not] at h
  exact Nat.lt_of_not_le h

private theorem bv64_ushr32_eq9_of_cmp {sp : BitVec 64}
    (h : decide (sp >>> (32 : BitVec 64) = 9#64) = true) : (sp >>> 32) = 9#64 := by
  rw [BitVec.ushiftRight_eq', show (32 : BitVec 64).toNat = 32 from rfl] at h
  exact of_decide_eq_true h

private theorem bv64_ushr32_ne9_of_cmp {sp : BitVec 64}
    (h : decide (sp >>> (32 : BitVec 64) = 9#64) = false) : (sp >>> 32) ≠ 9#64 := by
  rw [BitVec.ushiftRight_eq', show (32 : BitVec 64).toNat = 32 from rfl] at h
  exact of_decide_eq_false h

private theorem count_cons_eq_ite_add (a b : Nat) (l : List Nat) :
    (a :: l).count b = (if a = b then 1 else 0) + l.count b := by
  rw [List.count_cons]
  by_cases h : a = b
  · subst h; simp only [beq_self_eq_true, ↓reduceIte, Nat.add_comm 1]
  · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte,
      ite_eq_right_iff.mpr (fun he => absurd he h), Nat.add_zero, Nat.zero_add]

private theorem symUses_hit_le {h1 hCur bound : Nat} {P : Prop} [Decidable P]
    (hh1 : h1 = hCur + (if P then 1 else 0)) (hle : hCur ≤ bound) :
    h1 ≤ bound + 1 := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte] at hh1; omega
  · simp only [hP, ↓reduceIte, Nat.add_zero] at hh1; omega

public theorem cpc_dt_decl_count_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcDtDeclCountSpec xs m Q X →
      Func.wp Γ cpc_dt_decl_count_body xs m Q X := by
  rintro ⟨dtBase, nDt, ⟨⟩⟩ m Q X ⟨in0Ptr, in0, dtWordOff, R, hdtBase, hfit, hlen, hm, hQ⟩
  have herrBad : Q (0xFFFFFFFFFFFFFFFF#64, ()) m :=
    hQ 0xFFFFFFFFFFFFFFFF#64 (fun h => absurd rfl h)
  let ws := rawDtWords in0 dtWordOff nDt.toNat
  have hwsSz : ws.size = nDt.toNat := rawDtWords_size in0 dtWordOff nDt.toNat
  have hnDtLt : nDt.toNat < 2 ^ 32 := nDt.isLt
  unfold Func.wp cpc_dt_decl_count_body
  refine wp_loop_inv (ts := [i64, i64])
    (fun (pos, nDecls, ()) mL =>
      mL = m ∧ pos.toNat ≤ nDt.toNat ∧ nDecls.toNat ≤ 64 ∧
      ∃ pre : List DtDeclWire,
        pre.length = nDecls.toNat ∧
        (∀ dw ∈ pre, 0 < dw.ctors.size) ∧
        ∀ suf, decodeDtTableAux ws (nDt.toNat - pos.toNat) pos.toNat [] = some suf →
          decodeDtTable? ws = some (pre.toArray ++ suf))
    (fun (pos, _, ()) _ => nDt.toNat - pos.toNat)
    (fun J hJ => by
      c0_hfast_nogrp_nobound
      refine hJ (0#64, 0#64, ()) m ⟨rfl, Nat.zero_le _, by decide, [], rfl,
        (fun _ h => by cases h), fun suf hsuf => ?_⟩
      unfold decodeDtTable?; rw [hwsSz]; rwa [Array.empty_append])
    (fun J (pos, nDecls, ()) mL ⟨hmEq, hposLe, hndLe, pre, hpreLen, hprePos, hcont⟩ ih => ?_)
  subst hmEq; c0_hstraight
  refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
  · have hposLt : pos.toNat < nDt.toNat :=
      bv64_ult_sw32_true (by dsimp [Arg.val] at hltB; exact hltB)
    have hposAdd2 : (pos + (2 : Val i64)).toNat = pos.toNat + 2 := bv64_add2_of_le_u32 hposLe
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herrBad) (fun hfit2B => ?_)
    have hpos2Le : pos.toNat + 2 ≤ nDt.toNat := by
      have h1 := bv64_ult_sw32_rhs_false (by dsimp [Arg.val] at hfit2B; exact hfit2B)
      change (pos + (2 : Val i64)).toNat ≤ nDt.toNat at h1
      rw [hposAdd2] at h1; exact h1
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herrBad) (fun hndLtB => ?_)
    have hndLt64 : nDecls.toNat < 64 :=
      bv64_ule_64_false (by dsimp [Arg.val] at hndLtB; exact hndLtB)
    (try c0_hstraight)
    have hposAdd1 : (pos + (1 : Val i64)).toNat = pos.toNat + 1 := bv64_add1_of_le_u32 hposLe
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
    refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase, hfit, by rw [hposAdd1]; omega, hm, ?_⟩
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herrBad) (fun hncNzB => ?_)
    have hncPos : 0 < u32AtBytes in0 (dtWordOff + (pos.toNat + 1)) := by
      have hne : BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pos + (1 : Val i64)).toNat)) ≠
        0#32 :=
        of_decide_eq_false (by dsimp [Arg.val] at hncNzB; exact hncNzB)
      rw [hposAdd1] at hne
      by_cases hz : u32AtBytes in0 (dtWordOff + (pos.toNat + 1)) = 0
      · exfalso; apply hne; rw [hz]
      · exact Nat.pos_of_ne_zero hz
    let nCtorsW : BitVec 32 :=
      BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pos + (1 : Val i64)).toNat))
    have hncNat : nCtorsW.toNat = u32AtBytes in0 (dtWordOff + (pos.toNat + 1)) := by
      dsimp only [nCtorsW]
      rw [hposAdd1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    have hws1 : (ws[pos.toNat + 1]'(by omega)).toNat = nCtorsW.toNat := by
      rw [hncNat]; exact rawDtWords_get in0 dtWordOff nDt.toNat (pos.toNat + 1) (by omega)
    -- Inner constructor loop
    c0_hstraight
    refine wp_loop_inv (ts := [i64, i32])
      (fun (pCur, c, ()) mI =>
        mI = mL ∧ pos.toNat + 2 ≤ pCur.toNat ∧ pCur.toNat ≤ nDt.toNat ∧
        c.toNat ≤ nCtorsW.toNat ∧
        ∃ cpre : List DtCtorWire,
          cpre.length = c.toNat ∧
          ∀ csuf posEnd,
            decodeDtCtorsAux ws (nCtorsW.toNat - c.toNat) pCur.toNat [] = some (csuf, posEnd) →
            decodeDtCtorsAux ws nCtorsW.toNat (pos.toNat + 2) [] =
              some (cpre.toArray ++ csuf, posEnd))
      (fun (_, c, ()) _ => nCtorsW.toNat - c.toNat)
      (fun JI hJI => by
        c0_hfast_nogrp_nobound
        refine hJI (pos + (2 : Val i64), 0#32, ()) mL
          ⟨rfl, by rw [hposAdd2]; exact Nat.le_refl _, by rw [hposAdd2]; exact hpos2Le,
          Nat.zero_le _, [], rfl, fun csuf posEnd h => by
            rw [hposAdd2] at h; rwa [Array.empty_append]⟩)
      (fun JI (pCur, c, ()) mI ⟨hmI, hpGe, hpLe, hcLe, cpre, hcpreLen, hccont⟩ ihI => ?_)
    subst hmI; c0_hstraight
    refine wp_jnz_split' (fun hcltB => ?_) (fun hcgeB => ?_)
    · have hcLt : c.toNat < nCtorsW.toNat :=
        bv32_ult_true (by dsimp [Arg.val] at hcltB; exact hcltB)
      have hpAdd2 : (pCur + (2 : Val i64)).toNat = pCur.toNat + 2 := bv64_add2_of_le_u32 hpLe
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herrBad) (fun hp2B => ?_)
      have hp2Le : pCur.toNat + 2 ≤ nDt.toNat := by
        have h1 := bv64_ult_sw32_rhs_false (by dsimp [Arg.val] at hp2B; exact hp2B)
        change (pCur + (2 : Val i64)).toNat ≤ nDt.toNat at h1
        rw [hpAdd2] at h1; exact h1
      (try c0_hstraight)
      have hpAdd1 : (pCur + (1 : Val i64)).toNat = pCur.toNat + 1 := bv64_add1_of_le_u32 hpLe
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
      refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase, hfit, by rw [hpAdd1]; omega, hm, ?_⟩
      c0_hstraight
      let nSelsW : BitVec 32 :=
        BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pCur + (1 : Val i64)).toNat))
      have hnsNat : nSelsW.toNat = u32AtBytes in0 (dtWordOff + (pCur.toNat + 1)) := by
        dsimp only [nSelsW]
        rw [hpAdd1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
      have hpNext : (pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW).toNat =
          pCur.toNat + 2 + nSelsW.toNat := bv64_add2_sw32_of_le_u32 hpLe
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herrBad) (fun hpsB => ?_)
      have hpsLe : pCur.toNat + 2 + nSelsW.toNat ≤ nDt.toNat := by
        have h1 := bv64_ult_sw32_rhs_false (by dsimp [Arg.val] at hpsB; exact hpsB)
        change (pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW).toNat ≤ nDt.toNat at h1
        rw [hpNext] at h1; exact h1
      have hcSucc : (c + 1#32).toNat = c.toNat + 1 := bv32_succ_toNat hcLt
      c0_hfast_nogrp_nobound
      refine ihI (pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW, c + 1#32, ()) mI
        (by dsimp only; rw [hcSucc]; omega)
        ⟨rfl, by rw [hpNext]; omega, by rw [hpNext]; exact hpsLe, by rw [hcSucc]; exact hcLt, ?_⟩
      let cw : DtCtorWire :=
        ⟨ws[pCur.toNat]'(by omega), ws.extract (pCur.toNat + 2) (pCur.toNat + 2 + nSelsW.toNat)⟩
      refine ⟨cpre ++ [cw],
        by simp only [List.length_append, List.length_singleton, hcpreLen, hcSucc],
        fun csuf posEnd hcsuf => ?_⟩
      have hremEq : nCtorsW.toNat - c.toNat = (nCtorsW.toNat - (c + 1#32).toNat) + 1 := by
        rw [hcSucc]; omega
      have hws1c : (ws[pCur.toNat + 1]'(by omega)).toNat = nSelsW.toNat := by
        rw [hnsNat]; exact rawDtWords_get in0 dtWordOff nDt.toNat (pCur.toNat + 1) (by omega)
      have hstep : decodeDtCtorsAux ws (nCtorsW.toNat - c.toNat) pCur.toNat [] =
          some (#[cw] ++ csuf, posEnd) := by
        rw [hremEq]
        dsimp only [decodeDtCtorsAux, bind, Bind.bind, Option.bind]
        have h1c : pCur.toNat + 1 < ws.size := by omega
        simp only [h1c, ↓reduceDIte, hws1c]
        have hslice : decodeSymSlice? ws (pCur.toNat + 2) nSelsW.toNat =
            some (ws.extract (pCur.toNat + 2) (pCur.toNat + 2 + nSelsW.toNat),
              pCur.toNat + 2 + nSelsW.toNat) := by
          unfold decodeSymSlice?
          simp only [show pCur.toNat + 2 + nSelsW.toNat ≤ ws.size by omega, ↓reduceIte]
        rw [hslice]
        dsimp only
        rw [decodeDtCtorsAux_acc ws _ _ [cw], hpNext] at *
        rw [hcsuf]; rfl
      have hres := hccont (#[cw] ++ csuf) posEnd hstep
      rwa [← array_push_append]
    · -- Inner constructor loop ends (`c = nCtorsW`)
      have hcGe : nCtorsW.toNat ≤ c.toNat :=
        bv32_ult_false (by dsimp [Arg.val] at hcgeB; exact hcgeB)
      have hcEq : c.toNat = nCtorsW.toNat := Nat.le_antisymm hcLe hcGe
      have hctorsDec : decodeDtCtorsAux ws nCtorsW.toNat (pos.toNat + 2) [] =
          some (cpre.toArray, pCur.toNat) := by
        have h0 := hccont #[] pCur.toNat (by rw [hcEq, Nat.sub_self]; rfl)
        rwa [Array.append_empty] at h0
      have hndSucc : (nDecls + 1#64).toNat = nDecls.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      c0_hfast_nogrp_nobound
      refine ih (pCur, nDecls + 1#64, ()) mI (by dsimp only; omega)
        ⟨rfl, hpLe, by rw [hndSucc]; exact hndLt64, ?_⟩
      let dw : DtDeclWire := ⟨ws[pos.toNat]'(by omega), cpre.toArray⟩
      refine ⟨pre ++ [dw],
        by simp only [List.length_append, List.length_singleton, hpreLen, hndSucc],
        ?_, fun suf hsuf => ?_⟩
      · intro d hd
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact hprePos d hd
        · simp only [dw, array_size_toArray, hcpreLen, hcEq, hncNat]; exact hncPos
      · have hfuel : nDt.toNat - pos.toNat = (nDt.toNat - pos.toNat - 1) + 1 := by omega
        have hsuf' : decodeDtTableAux ws (nDt.toNat - pos.toNat - 1) pCur.toNat [] = some suf :=
          decodeDtTableAux_fuel_mono ws (by omega) hsuf
        have hstep : decodeDtTableAux ws (nDt.toNat - pos.toNat) pos.toNat [] =
            some (#[dw] ++ suf) := by
          rw [hfuel]
          dsimp only [decodeDtTableAux, bind, Bind.bind, Option.bind]
          have hne : (pos.toNat == ws.size) = false := beq_eq_false_iff_ne.mpr (by omega)
          have h1d : pos.toNat + 1 < ws.size := by omega
          simp only [hne, Bool.false_eq_true, ↓reduceIte, h1d, ↓reduceDIte, hws1, hctorsDec]
          have hltp : pos.toNat < pCur.toNat := by omega
          simp only [hltp, ↓reduceIte]
          rw [decodeDtTableAux_acc ws _ _ [dw], hsuf']; rfl
        have hres := hcont (#[dw] ++ suf) hstep
        rwa [← array_push_append]
  · -- Outer loop ends (`pos = nDt`)
    have hposGe : nDt.toNat ≤ pos.toNat :=
      bv64_ult_sw32_false (by dsimp [Arg.val] at hgeB; exact hgeB)
    have hposEq : pos.toNat = nDt.toNat := Nat.le_antisymm hposLe hposGe
    c0_hfast_nogrp_nobound
    apply hQ nDecls
    intro _
    have hdec : decodeDtTable? ws = some pre.toArray := by
      have h0 := hcont #[] (by
        rw [hposEq, Nat.sub_self]; dsimp only [decodeDtTableAux, bind, Bind.bind, Option.bind]
        simp only [hwsSz, beq_self_eq_true, ↓reduceIte, List.reverse_nil])
      rwa [Array.append_empty] at h0
    exact ⟨pre.toArray, hdec, by simp only [array_size_toArray, hpreLen], hndLe,
      fun d hd => hprePos d hd⟩

public theorem cpc_dt_find_decl_idx_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hSortPack : Γ.Has "cpc_sort_pack" cpcSortPackSpec) :
    ∀ xs m Q X, cpcDtFindDeclIdxSpec xs m Q X →
      Func.wp Γ cpc_dt_find_decl_idx_body xs m Q X := by
  rintro ⟨in0Ptr, dtBase, nDt, wantDtId, ⟨⟩⟩ m Q X
    ⟨mode, in0, nDecls, R, hpfm, hfit, hdtBase, hnDtEq, hdtFr, hm, hQ⟩
  rcases hdtFr with ⟨dts, hdec, hdtsSz, hndLe64, _⟩
  have hpb := probLayout_bounds hpfm.1; dsimp only at hpb
  have hdtBnd := probLayout_dt_bounds hpfm.1; dsimp only at hdtBnd
  let ph := probHdrAt in0
  let dtWordOff := ph.toWire.layout.dtOff / 4
  let ws := rawDtWords in0 dtWordOff nDt.toNat
  have hwsSz : ws.size = nDt.toNat := rawDtWords_size in0 dtWordOff nDt.toNat
  have hdtBase4 : dtBase = in0Ptr + BitVec.ofNat 64 (4 * dtWordOff) := by
    rw [hdtBase]; dsimp only [ph, dtWordOff]; congr 1; congr 1; omega
  have hdtLen : 4 * (dtWordOff + nDt.toNat) ≤ in0.length := by
    dsimp only [ph, dtWordOff]; omega
  have hdtAt0 := dtDeclsAt_of_decodeDtTable ws dts hdec
  have hmPh := bytes_focus_probHdr hpfm.1.1 (by omega) hm
  have hfindEq := rawDtFindDeclIdx_eq_go in0 dtWordOff nDt.toNat wantDtId.toNat dts hdec
  have hhm : CtxBox ((bytes in0Ptr in0 ⋆ R) m) := hm
  clear hm
  unfold Func.wp cpc_dt_find_decl_idx_body
  refine wp_loop_inv (ts := [i64, i64])
    (fun (pos, dIdx, ()) mL =>
      mL = m ∧ pos.toNat ≤ nDt.toNat ∧ dIdx.toNat ≤ dts.size ∧
      ∃ rem : List DtDeclWire,
        DtDeclsAt ws pos.toNat rem nDt.toNat ∧
        dIdx.toNat + rem.length = dts.size ∧
        rawDtFindDeclIdx.go in0 wantDtId.toNat ph.toWire dIdx.toNat rem =
          rawDtFindDeclIdx in0 dtWordOff nDt.toNat wantDtId.toNat)
    (fun (pos, _, ()) _ => nDt.toNat - pos.toNat)
    (fun J hJ => by
      c0_hfast_nogrp_nobound
      exact hJ (0#64, 0#64, ()) m ⟨rfl, Nat.zero_le _, Nat.zero_le _, dts.toList,
        by rw [← hwsSz]; exact hdtAt0,
        by rw [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, Array.length_toList],
        hfindEq.symm⟩)
    (fun J (pos, dIdx, ()) mL ⟨hmEq, hposLe, hdLe, rem, hremAt, hdLen, hgoEq⟩ ih => ?_)
  subst hmEq; c0_hstraight
  refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
  · have hposLt : pos.toNat < nDt.toNat :=
      bv64_ult_sw32_true (by dsimp [Arg.val] at hltB; exact hltB)
    cases rem with
    | nil =>
      have := hremAt.1; omega
    | cons dw rest =>
      rcases hremAt with ⟨h2ws, hws0, hws1, mid, hctAt, hrestAt⟩
      have hposAdd1 : (pos + (1 : Val i64)).toNat = pos.toNat + 1 := bv64_add1_of_le_u32 hposLe
      have hposAdd2 : (pos + (2 : Val i64)).toNat = pos.toNat + 2 := bv64_add2_of_le_u32 hposLe
      (try c0_hstraight)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
      refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit, by omega, hhm.elim, ?_⟩
      (try c0_hstraight)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
      refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit, by rw [hposAdd1]; omega, hhm.elim, ?_⟩
      let sidW : BitVec 32 := BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + pos.toNat))
      let nCtorsW : BitVec 32 :=
        BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pos + (1 : Val i64)).toNat))
      have hsidNat : sidW.toNat = dw.sortId.toNat :=
        bv32_u32AtBytes_eq_word hposLt hws0
      have hncNat : nCtorsW.toNat = dw.ctors.size := by
        have h1 := dtCtorsAt_len_le hctAt
        have h2 := dtCtorsAt_pos_le hctAt
        rw [Array.length_toList] at h1
        dsimp only [nCtorsW]
        rw [hposAdd1]
        exact bv32_u32AtBytes_eq_ofNat (by omega) (by omega) hws1
      -- Join after `if (sid < ph->n_sorts) { ... }`
      c0_hstraight
      refine wp_join0_same
        (rawDtFindDeclIdx.go in0 wantDtId.toNat ph.toWire (dIdx.toNat + 1) rest =
          rawDtFindDeclIdx in0 dtWordOff nDt.toNat wantDtId.toNat)
        (fun _ hgoRest => ?_) (fun _ hJ1 => ?_)
      · -- Skip `n_ctors` constructors
        c0_hstraight
        refine wp_loop_inv (ts := [i64, i32])
          (fun (pCur, c, ()) mI =>
            mI = mL ∧ pCur.toNat ≤ mid ∧ c.toNat ≤ dw.ctors.size ∧
            ∃ crem : List DtCtorWire,
              DtCtorsAt ws pCur.toNat crem mid ∧ c.toNat + crem.length = dw.ctors.size)
          (fun (_, c, ()) _ => dw.ctors.size - c.toNat)
          (fun JI hJI => by
            c0_hfast_nogrp_nobound
            exact hJI (pos + (2 : Val i64), 0#32, ()) mL
              ⟨rfl, by rw [hposAdd2]; exact (dtCtorsAt_pos_le hctAt).1, Nat.zero_le _,
                dw.ctors.toList, by rw [hposAdd2]; exact hctAt,
                by rw [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, Array.length_toList]⟩)
          (fun JI (pCur, c, ()) mI ⟨hmI, hpLeM, hcLe, crem, hcremAt, hclen⟩ ihI => ?_)
        subst hmI; c0_hstraight
        refine wp_jnz_split' (fun hcltB => ?_) (fun hcgeB => ?_)
        · have hcLt : c.toNat < dw.ctors.size := by
            have h1 := bv32_ult_true (by dsimp [Arg.val] at hcltB; exact hcltB)
            change c.toNat < nCtorsW.toNat at h1; omega
          cases crem with
          | nil => simp only [List.length_nil, Nat.add_zero] at hclen; omega
          | cons cw crest =>
            rcases hcremAt with ⟨m2, hcwAt, hcrestAt⟩
            rcases hcwAt with ⟨hcwFit, _, hcw1, _, rfl⟩
            have hmidLe : mid ≤ nDt.toNat := (dtDeclsAt_pos_le hrestAt).1
            have hpAdd1 : (pCur + (1 : Val i64)).toNat = pCur.toNat + 1 :=
              bv64_add1_of_le_u32 (Nat.le_trans hpLeM hmidLe)
            have hpAdd2 : (pCur + (2 : Val i64)).toNat = pCur.toNat + 2 :=
              bv64_add2_of_le_u32 (Nat.le_trans hpLeM hmidLe)
            (try c0_hstraight)
            apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
            refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit, by rw [hpAdd1]; omega, hhm.elim, ?_⟩
            let nSelsW : BitVec 32 :=
              BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pCur + (1 : Val i64)).toNat))
            have hnsEq : nSelsW.toNat = cw.selSyms.size := by
              dsimp only [nSelsW]; rw [hpAdd1]
              exact bv32_u32AtBytes_eq_ofNat (by omega) (by omega) hcw1
            have hpNext : (pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW).toNat =
                pCur.toNat + 2 + cw.selSyms.size := by
              rw [bv64_add2_sw32_of_le_u32 (Nat.le_trans hpLeM hmidLe), hnsEq]
            have hcSucc : (c + 1#32).toNat = c.toNat + 1 :=
              bv32_succ_toNat (by rwa [hncNat])
            c0_hfast_nogrp_nobound
            refine ihI (pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW, c + 1#32, ()) mI
              (by dsimp only; rw [hcSucc]; omega)
              ⟨rfl, by rw [hpNext]; exact (dtCtorsAt_pos_le hcrestAt).1, by rw [hcSucc]; exact hcLt,
                crest, by rw [hpNext]; exact hcrestAt,
                by simp only [List.length_cons] at hclen; rw [hcSucc]; omega⟩
        · have hcGe : dw.ctors.size ≤ c.toNat := by
            have h1 := bv32_ult_false (by dsimp [Arg.val] at hcgeB; exact hcgeB)
            change nCtorsW.toNat ≤ c.toNat at h1; omega
          have hcEq : c.toNat = dw.ctors.size := Nat.le_antisymm hcLe hcGe
          have hcremNil : crem = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hcremNil
          have hpMid : pCur.toNat = mid := hcremAt.1.symm
          have hposLtMid : pos.toNat < mid := by
            have := (dtCtorsAt_pos_le hctAt).1; omega
          have hdSucc : (dIdx + 1#64).toNat = dIdx.toNat + 1 :=
            bv64_succ_toNat (by
              have := dtDeclsAt_pos_le hrestAt
              simp only [List.length_cons] at hdLen; omega)
          c0_hfast_nogrp_nobound
          refine ih (pCur, dIdx + 1#64, ()) mI (by dsimp only; omega)
            ⟨rfl, by have := (dtDeclsAt_pos_le hrestAt).1; omega,
              by simp only [List.length_cons] at hdLen; rw [hdSucc]; omega,
              rest, by rw [hpMid]; exact hrestAt,
              by simp only [List.length_cons] at hdLen; rw [hdSucc]; omega,
              by rw [hdSucc]; exact hgoRest⟩
      · -- Entry of `if (sid < ph->n_sorts)`
        (try c0_hstraight)
        refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
          (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
        c0_hstraight
        refine wp_jnz_split' (fun hsidLtB => ?_) (fun hsidGeB => ?_)
        · have hsidLt : dw.sortId.toNat < ph.toWire.nSorts.toNat := by
            have h1 := bv32_ult_true (by dsimp [Arg.val] at hsidLtB; exact hsidLtB)
            rwa [hsidNat] at h1
          (try c0_hstraight)
          refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
            (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
          (try c0_hstraight)
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPack
          refine ⟨false, in0, [], R,
            ⟨hpfm.1, hfit, by simp only [Bool.false_eq_true, ↓reduceIte]; trivial⟩,
            rfl,
            by simp only [rawSortBound, Bool.false_eq_true,
              ↓reduceIte]; change sidW.toNat < _; rw [hsidNat]; exact hsidLt,
            by simp only [cpcBufs]; exact hhm.elim, ?_⟩
          c0_hstraight
          have hspEq : rawSortPack in0 [] ph.toWire.nSorts.toNat sidW.toNat =
              rawSortPack in0 in0 ph.toWire.nSorts.toNat dw.sortId.toNat := by
            rw [hsidNat]; exact rawDtSortPack_in0 in0 [] hsidLt
          let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat dw.sortId.toNat
          have hgoUnf : rawDtFindDeclIdx.go in0 wantDtId.toNat ph.toWire dIdx.toNat (dw :: rest) =
              if (sp >>> 32) = 9#64 ∧ (BitVec.setWidth 32 sp).toNat = wantDtId.toNat then
                BitVec.ofNat 64 dIdx.toNat
              else rawDtFindDeclIdx.go in0 wantDtId.toNat ph.toWire (dIdx.toNat + 1) rest := by
            rw [rawDtFindDeclIdx_go_cons]; simp only [hsidLt, ↓reduceIte]; rfl
          rw [show rawSortPack in0 [] ph.n_sorts.toNat sidW.toNat = sp from hspEq]
          refine wp_jnz_split' (fun htagB => ?_) (fun hntagB => ?_)
          · have htag : (sp >>> 32) = 9#64 := bv64_ushr32_eq9_of_cmp
              (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at htagB; exact htagB)
            c0_hstraight
            refine wp_jnz_split' (fun hidB => ?_) (fun hnidB => ?_)
            · have hid : (BitVec.setWidth 32 sp).toNat = wantDtId.toNat := by
                have heq : BitVec.setWidth 32 sp = wantDtId :=
                  of_decide_eq_true (by dsimp [Arg.val, liftCmp,
                    CmpOp.evalBits] at hidB; exact hidB)
                exact congrArg BitVec.toNat heq
              c0_hfast_nogrp_nobound
              have hdEq : dIdx = rawDtFindDeclIdx in0 dtWordOff nDt.toNat wantDtId.toNat := by
                rw [← hgoEq, hgoUnf]
                simp only [htag, hid, and_self, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq]
              rw [hdEq]; exact hQ
            · have hnid : (BitVec.setWidth 32 sp).toNat ≠ wantDtId.toNat := by
                have hne : BitVec.setWidth 32 sp ≠ wantDtId :=
                  of_decide_eq_false (by dsimp [Arg.val, liftCmp,
                    CmpOp.evalBits] at hnidB; exact hnidB)
                intro h; apply hne; exact BitVec.eq_of_toNat_eq h
              c0_hfast_nogrp_nobound
              apply hJ1
              rw [← hgoEq, hgoUnf]; simp only [hnid, and_false, ↓reduceIte]
          · have hntag : (sp >>> 32) ≠ 9#64 :=
              bv64_ushr32_ne9_of_cmp
                (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hntagB; exact hntagB)
            c0_hfast_nogrp_nobound
            apply hJ1
            rw [← hgoEq, hgoUnf]; simp only [hntag, false_and, ↓reduceIte]
        · have hsidGe : ¬ (dw.sortId.toNat < ph.toWire.nSorts.toNat) := by
            have h1 := bv32_ult_false (by dsimp [Arg.val] at hsidGeB; exact hsidGeB)
            rw [hsidNat] at h1; exact Nat.not_lt_of_ge h1
          c0_hfast_nogrp_nobound
          apply hJ1
          rw [← hgoEq, rawDtFindDeclIdx_go_cons]; simp only [hsidGe, ↓reduceIte]
  · -- Loop ends (`pos = nDt`): `rem = []`
    have hposGe : nDt.toNat ≤ pos.toNat :=
      bv64_ult_sw32_false (by dsimp [Arg.val] at hgeB; exact hgeB)
    have hposEq : pos.toNat = nDt.toNat := Nat.le_antisymm hposLe hposGe
    cases rem with
    | nil =>
      c0_hfast_nogrp_nobound
      have hbad : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) =
          rawDtFindDeclIdx in0 dtWordOff nDt.toNat wantDtId.toNat := by
        rw [← hgoEq]; rfl
      change Q (0xFFFFFFFFFFFFFFFF#64, ()) mL
      rw [hbad]; exact hQ
    | cons dw rest =>
      have := hremAt.1; omega

public theorem cpc_dt_sym_uses_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcDtSymUsesSpec xs m Q X →
      Func.wp Γ cpc_dt_sym_uses_body xs m Q X := by
  rintro ⟨dtBase, nDt, wantSym, ⟨⟩⟩ m Q X
    ⟨in0Ptr, in0, dtWordOff, nDecls, R, hdtBase, hfit, hlen, hdtFr, hm, hQ⟩
  rcases hdtFr with ⟨dts, hdec, _, _, _⟩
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
  unfold Func.wp cpc_dt_sym_uses_body
  refine wp_loop_inv (ts := [i64, i64])
    (fun (pos, hits, ()) mL =>
      mL = m ∧ pos.toNat ≤ nDt.toNat ∧ hits.toNat ≤ pos.toNat ∧
      ∃ rem : List DtDeclWire,
        DtDeclsAt ws pos.toNat rem nDt.toNat ∧
        hits.toNat + declsCnt rem = rawDtSymUses in0 dtWordOff nDt.toNat wantSym.toNat)
    (fun (pos, _, ()) _ => nDt.toNat - pos.toNat)
    (fun J hJ => by
      c0_hfast_nogrp_nobound
      exact hJ (0#64, 0#64, ()) m ⟨rfl, Nat.zero_le _, Nat.zero_le _, dts.toList,
        by rw [← hwsSz]; exact hdtAt0,
        by dsimp only [declsCnt]
           rw [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, husesEq]⟩)
    (fun J (pos, hits, ()) mL ⟨hmEq, hposLe, hhitsLe, rem, hremAt, hsum⟩ ih => ?_)
  subst hmEq; c0_hstraight
  refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
  · have hposLt : pos.toNat < nDt.toNat :=
      bv64_ult_sw32_true (by dsimp [Arg.val] at hltB; exact hltB)
    cases rem with
    | nil => have := hremAt.1; omega
    | cons dw rest =>
      rcases hremAt with ⟨h2ws, _, hws1, mid, hctAt, hrestAt⟩
      have hposAdd1 : (pos + (1 : Val i64)).toNat = pos.toNat + 1 := bv64_add1_of_le_u32 hposLe
      have hposAdd2 : (pos + (2 : Val i64)).toNat = pos.toNat + 2 := bv64_add2_of_le_u32 hposLe
      (try c0_hstraight)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
      refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase, hfit, by rw [hposAdd1]; omega, hhm.elim, ?_⟩
      let nCtorsW : BitVec 32 :=
        BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pos + (1 : Val i64)).toNat))
      have hncNat : nCtorsW.toNat = dw.ctors.size := by
        have h1 := dtCtorsAt_len_le hctAt
        have h2 := dtCtorsAt_pos_le hctAt
        rw [Array.length_toList] at h1
        dsimp only [nCtorsW]; rw [hposAdd1]
        exact bv32_u32AtBytes_eq_ofNat (by omega) (by omega) hws1
      have hmidLe : mid ≤ nDt.toNat := (dtDeclsAt_pos_le hrestAt).1
      have hsplitDecl : declsCnt (dw :: rest) = ctorsCnt dw.ctors.toList + declsCnt rest := by
        dsimp only [declsCnt, ctorsCnt]; rw [List.flatMap_cons, List.count_append]
      c0_hstraight
      refine wp_loop_inv (ts := [i64, i64, i32])
        (fun (pCur, hCur, c, ()) mI =>
          mI = mL ∧ pCur.toNat ≤ mid ∧ hCur.toNat ≤ pCur.toNat ∧ c.toNat ≤ dw.ctors.size ∧
          ∃ crem : List DtCtorWire,
            DtCtorsAt ws pCur.toNat crem mid ∧ c.toNat + crem.length = dw.ctors.size ∧
            hCur.toNat + ctorsCnt crem + declsCnt rest =
              rawDtSymUses in0 dtWordOff nDt.toNat wantSym.toNat)
        (fun (_, _, c, ()) _ => dw.ctors.size - c.toNat)
        (fun JI hJI => by
          c0_hfast_nogrp_nobound
          exact hJI (pos + (2 : Val i64), hits, 0#32, ()) mL
            ⟨rfl, by rw [hposAdd2]; exact (dtCtorsAt_pos_le hctAt).1, by rw [hposAdd2]; omega,
              Nat.zero_le _, dw.ctors.toList, by rw [hposAdd2]; exact hctAt,
              by rw [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, Array.length_toList],
              by rw [hsplitDecl, ← Nat.add_assoc] at hsum; exact hsum⟩)
        (fun JI (pCur, hCur, c, ()) mI ⟨hmI, hpLeM, hhLe, hcLe, crem, hcremAt, hclen,
          hsumI⟩ ihI => ?_)
      subst hmI; c0_hstraight
      refine wp_jnz_split' (fun hcltB => ?_) (fun hcgeB => ?_)
      · have hcLt : c.toNat < dw.ctors.size := by
          have h1 := bv32_ult_true (by dsimp [Arg.val] at hcltB; exact hcltB)
          change c.toNat < nCtorsW.toNat at h1; omega
        cases crem with
        | nil => simp only [List.length_nil, Nat.add_zero] at hclen; omega
        | cons cw crest =>
          rcases hcremAt with ⟨m2, hcwAt, hcrestAt⟩
          rcases hcwAt with ⟨hcwFit, hcw0, hcw1, hcwsel, rfl⟩
          have hpAdd1 : (pCur + (1 : Val i64)).toNat = pCur.toNat + 1 :=
            bv64_add1_of_le_u32 (Nat.le_trans hpLeM hmidLe)
          have hpAdd2 : (pCur + (2 : Val i64)).toNat = pCur.toNat + 2 :=
            bv64_add2_of_le_u32 (Nat.le_trans hpLeM hmidLe)
          (try c0_hstraight)
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
          refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase, hfit, by omega, hhm.elim, ?_⟩
          (try c0_hstraight)
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
          refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase, hfit, by rw [hpAdd1]; omega, hhm.elim, ?_⟩
          let ctorW : BitVec 32 := BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + pCur.toNat))
          let nSelsW : BitVec 32 :=
            BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pCur + (1 : Val i64)).toNat))
          have hctorNat : ctorW.toNat = cw.ctorSym.toNat :=
            bv32_u32AtBytes_eq_word (by omega) hcw0
          have hnsEq : nSelsW.toNat = cw.selSyms.size := by
            dsimp only [nSelsW]; rw [hpAdd1]
            exact bv32_u32AtBytes_eq_ofNat (by omega) (by omega) hcw1
          have hsplitCtor : ctorsCnt (cw :: crest) =
              (if cw.ctorSym.toNat = wantSym.toNat then 1 else 0) +
              (cw.selSyms.toList.map UInt32.toNat).count wantSym.toNat +
              ctorsCnt crest := by
            dsimp only [ctorsCnt]
            rw [List.flatMap_cons, List.count_append, count_cons_eq_ite_add, Nat.add_assoc]
          -- Join after `if (ctor_sym == want_sym) hits = hits + 1;`
          c0_hstraight
          refine wp_join_state (ts := [i64])
            (fun h1 : BitVec 64 => (h1, ()))
            (fun h1 m' => m' = mI ∧
              h1.toNat = hCur.toNat + (if cw.ctorSym.toNat = wantSym.toNat then 1 else 0))
            (fun _ h1 m' ⟨hmEq1, hh1Eq⟩ => ?_)
            (fun J1 hJ1 => ?_)
          · subst hmEq1; dsimp only [Blocks.get]; c0_hstraight
            -- Inner selector loop `j < n_sels`
            refine wp_loop_inv (ts := [i64, i32])
              (fun (hJ, j, ()) mS =>
                mS = m' ∧ j.toNat ≤ cw.selSyms.size ∧
                hJ.toNat ≤ pCur.toNat + 2 + j.toNat ∧
                hJ.toNat + ((cw.selSyms.toList.drop j.toNat).map UInt32.toNat).count wantSym.toNat +
                  ctorsCnt crest + declsCnt rest =
                  rawDtSymUses in0 dtWordOff nDt.toNat wantSym.toNat)
              (fun (_, j, ()) _ => cw.selSyms.size - j.toNat)
              (fun JS hJS => by
                c0_hfast_nogrp_nobound
                exact hJS (h1, 0#32, ()) m' ⟨rfl, Nat.zero_le _,
                  by rw [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
                     exact Nat.le_trans (symUses_hit_le hh1Eq hhLe) (by omega),
                  by simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.drop_zero]
                     rw [hsplitCtor] at hsumI
                     rw [hh1Eq]
                     simp only [Nat.add_assoc] at hsumI ⊢
                     exact hsumI⟩)
              (fun JS (hJ, j, ()) mS ⟨hmS, hjLe, hhJLe, hsumS⟩ ihS => ?_)
            subst hmS; c0_hstraight
            refine wp_jnz_split' (fun hjltB => ?_) (fun hjgeB => ?_)
            · have hjLt : j.toNat < cw.selSyms.size := by
                have h1 := bv32_ult_true (by dsimp [Arg.val] at hjltB; exact hjltB)
                change j.toNat < nSelsW.toNat at h1; omega
              have hidxAdd : (pCur + (2 : Val i64) + BitVec.setWidth 64 j).toNat =
                  pCur.toNat + 2 + j.toNat :=
                bv64_add2_sw32_of_le_u32 (Nat.le_trans hpLeM hmidLe)
              have hdropSplit :
                  ((cw.selSyms.toList.drop j.toNat).map UInt32.toNat).count wantSym.toNat =
                  (if (cw.selSyms[j.toNat]'hjLt).toNat = wantSym.toNat then 1 else 0) +
                  ((cw.selSyms.toList.drop (j.toNat + 1)).map UInt32.toNat).count wantSym.toNat :=
                    by
                have hltL : j.toNat < cw.selSyms.toList.length := by
                  rw [Array.length_toList]; exact hjLt
                rw [List.drop_eq_getElem_cons hltL, List.map_cons, count_cons_eq_ite_add]; rfl
              have hjSucc : (j + 1#32).toNat = j.toNat + 1 :=
                bv32_succ_toNat (by rwa [hnsEq])
              refine wp_join_state (ts := [i64])
                (fun h2 : BitVec 64 => (h2, ()))
                (fun h2 m'' => m'' = mS ∧
                  h2.toNat = hJ.toNat +
                    (if (cw.selSyms[j.toNat]'hjLt).toNat = wantSym.toNat then 1 else 0))
                (fun _ h2 m'' ⟨hmEq2, hh2Eq⟩ => by
                  subst hmEq2; dsimp only [Blocks.get]; c0_hfast_nogrp_nobound
                  exact ihS (h2, j + 1#32, ()) m'' (by dsimp only; rw [hjSucc]; omega)
                    ⟨rfl, by rw [hjSucc]; exact hjLt,
                      by rw [hjSucc, ← Nat.add_assoc]; exact symUses_hit_le hh2Eq hhJLe,
                      by rw [hjSucc]
                         rw [hdropSplit] at hsumS
                         rw [hh2Eq]
                         simp only [Nat.add_assoc] at hsumS ⊢
                         exact hsumS⟩)
                (fun J2 hJ2 => by
                  (try c0_hstraight)
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
                  refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase, hfit, by rw [hidxAdd]; omega,
                    hhm.elim, ?_⟩
                  let selW : BitVec 32 :=
                    BitVec.ofNat 32 (u32AtBytes in0
                      (dtWordOff + (pCur + (2 : Val i64) + BitVec.setWidth 64 j).toNat))
                  have hselNat : selW.toNat = (cw.selSyms[j.toNat]'hjLt).toNat := by
                    dsimp only [selW]
                    rw [hidxAdd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _),
                      ← rawDtWords_get in0 dtWordOff nDt.toNat (pCur.toNat + 2 +
                        j.toNat) (by omega),
                      hcwsel j.toNat hjLt]
                  c0_hstraight
                  refine wp_jnz_split' (fun heqB => ?_) (fun hneB => ?_)
                  · have heq : (cw.selSyms[j.toNat]'hjLt).toNat = wantSym.toNat := by
                      rw [← hselNat]
                      exact congrArg BitVec.toNat (of_decide_eq_true (by
                        dsimp [Arg.val, liftCmp, CmpOp.evalBits] at heqB; exact heqB))
                    have hadd : (hJ + 1#64).toNat = hJ.toNat + 1 :=
                      bv64_succ_toNat_u32 nDt (by omega)
                    c0_hfast_nogrp_nobound
                    exact hJ2 (hJ + 1#64) mS ⟨rfl, by simp only [heq, ↓reduceIte, hadd]⟩
                  · have hne : (cw.selSyms[j.toNat]'hjLt).toNat ≠ wantSym.toNat := by
                      rw [← hselNat]
                      intro h
                      exact (of_decide_eq_false (by
                        dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hneB; exact hneB))
                        (BitVec.eq_of_toNat_eq h)
                    c0_hfast_nogrp_nobound
                    exact hJ2 hJ mS ⟨rfl, by simp only [hne, ↓reduceIte, Nat.add_zero]⟩)
            · have hjGe : cw.selSyms.size ≤ j.toNat := by
                have h1 := bv32_ult_false (by dsimp [Arg.val] at hjgeB; exact hjgeB)
                change nSelsW.toNat ≤ j.toNat at h1; omega
              have hjEq : j.toNat = cw.selSyms.size := Nat.le_antisymm hjLe hjGe
              have hdropNil : cw.selSyms.toList.drop j.toNat = [] := by
                rw [List.drop_eq_nil_iff, Array.length_toList, hjEq]; exact Nat.le_refl _
              rw [hdropNil] at hsumS
              simp only [List.map_nil, List.count_nil, Nat.add_zero] at hsumS
              have hpNext : (pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW).toNat =
                  pCur.toNat + 2 + cw.selSyms.size := by
                rw [bv64_add2_sw32_of_le_u32 (Nat.le_trans hpLeM hmidLe), hnsEq]
              have hcSucc : (c + 1#32).toNat = c.toNat + 1 :=
                bv32_succ_toNat (by rwa [hncNat])
              c0_hfast_nogrp_nobound
              refine ihI (pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW, hJ, c + 1#32, ()) mS
                (by dsimp only; rw [hcSucc]; omega)
                ⟨rfl, by rw [hpNext]; exact (dtCtorsAt_pos_le hcrestAt).1,
                  by rw [hpNext, ← hjEq]; exact hhJLe, by rw [hcSucc]; exact hcLt,
                  crest, by rw [hpNext]; exact hcrestAt,
                  by simp only [List.length_cons] at hclen; rw [hcSucc]; omega, hsumS⟩
          · -- Entry of `if (ctor_sym == want_sym)`
            refine wp_jnz_split' (fun heqB => ?_) (fun hneB => ?_)
            · have heq : cw.ctorSym.toNat = wantSym.toNat := by
                rw [← hctorNat]
                exact congrArg BitVec.toNat (of_decide_eq_true (by
                  dsimp [Arg.val, liftCmp, CmpOp.evalBits] at heqB; exact heqB))
              have hadd : (hCur + 1#64).toNat = hCur.toNat + 1 :=
                bv64_succ_toNat_u32 nDt (by omega)
              c0_hfast_nogrp_nobound
              exact hJ1 (hCur + 1#64) mI ⟨rfl, by simp only [heq, ↓reduceIte, hadd]⟩
            · have hne : cw.ctorSym.toNat ≠ wantSym.toNat := by
                rw [← hctorNat]
                intro h
                exact (of_decide_eq_false (by
                  dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hneB; exact hneB))
                  (BitVec.eq_of_toNat_eq h)
              c0_hfast_nogrp_nobound
              exact hJ1 hCur mI ⟨rfl, by simp only [hne, ↓reduceIte, Nat.add_zero]⟩
      · -- Inner ctor loop ends
        have hcGe : dw.ctors.size ≤ c.toNat := by
          have h1 := bv32_ult_false (by dsimp [Arg.val] at hcgeB; exact hcgeB)
          change nCtorsW.toNat ≤ c.toNat at h1; omega
        have hcEq : c.toNat = dw.ctors.size := Nat.le_antisymm hcLe hcGe
        have hcremNil : crem = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hcremNil
        have hpMid : pCur.toNat = mid := hcremAt.1.symm
        have hposLtMid : pos.toNat < mid := by have := (dtCtorsAt_pos_le hctAt).1; omega
        simp only [ctorsCnt, List.flatMap_nil, List.count_nil, Nat.add_zero] at hsumI
        c0_hfast_nogrp_nobound
        exact ih (pCur, hCur, ()) mI (by dsimp only; omega)
          ⟨rfl, by omega, hhLe, rest, by rw [hpMid]; exact hrestAt, hsumI⟩
  · -- Outer loop ends (`pos = nDt`)
    have hposGe : nDt.toNat ≤ pos.toNat :=
      bv64_ult_sw32_false (by dsimp [Arg.val] at hgeB; exact hgeB)
    have hposEq : pos.toNat = nDt.toNat := Nat.le_antisymm hposLe hposGe
    cases rem with
    | nil =>
      simp only [declsCnt, List.flatMap_nil, List.count_nil, Nat.add_zero] at hsum
      c0_hfast_nogrp_nobound
      have heq : hits = BitVec.ofNat 64 (rawDtSymUses in0 dtWordOff nDt.toNat wantSym.toNat) := by
        rw [← hsum, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [heq]; exact hQ
    | cons dw rest => have := hremAt.1; omega

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
