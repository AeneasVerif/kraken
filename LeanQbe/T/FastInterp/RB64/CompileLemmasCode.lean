/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Compile
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.RB64.SemLemmas
import LeanQbe.T.FastInterp.CompileSoundCommon

/-!
# RB64 Bytecode Layout, Exact Emission Length, and `CodeAt` (`CompileLemmasCode`)

Proves the foundational layout and length invariants for `QbeToRB64.emit` / `QbeToRB64.size`:
* `emitOp_length`, `emitLoad_length`, `emitStore_length`, `emitRet_length`,
  `emitJumpMoves_length`, `emitArgsTo_length`.
* `emit_length` and `emitBlocks_length`, plus strict positivity `size_pos`.
* `RB64CodeAt` decomposition lemmas (`codeAt_let`, `codeAt_load`, `codeAt_store`, `codeAt_call`,
  `codeAt_jnz_*`, `codeAt_group`, `codeSliceAt_blocks_lookup`).
* `reqSlotsTFlat` / `reqSlotsTBlocks` depth monotonicity and group-block bounds.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## 1. `RB64CodeAt` and `CodeSliceAt` Helpers -/

/-- Compiled `TFlat rs` term `tf` sits at `pc` under context `ctx` in `R.code`. -/
@[expose] def RB64CodeAt (R : RB64.Prog) (pc : Nat) (ctx : Ctx) {rs : List Ty}
    (tf : TFlat rs) : Prop :=
  RB64.CodeSliceAt R.code pc (QbeToRB64.emit pc ctx tf)

theorem rb64CodeSliceAt_append_left {code : Array RB64.Instr} {pc : Nat}
    {xs ys : List RB64.Instr} (h : RB64.CodeSliceAt code pc (xs ++ ys)) :
    RB64.CodeSliceAt code pc xs :=
  (RB64.codeSliceAt_append.mp h).1

theorem rb64CodeSliceAt_append_right {code : Array RB64.Instr} {pc : Nat}
    {xs ys : List RB64.Instr} (h : RB64.CodeSliceAt code pc (xs ++ ys)) :
    RB64.CodeSliceAt code (pc + xs.length) ys :=
  (RB64.codeSliceAt_append.mp h).2

theorem rb64CodeSliceAt_singleton_get {code : Array RB64.Instr} {pc : Nat} {x : RB64.Instr}
    (h : RB64.CodeSliceAt code pc [x]) : code[pc]? = some x :=
  RB64.codeSliceAt_head h

/-! ## 2. Operation and Helper Length Lemmas -/

theorem rb64_materializeArg_length (depth scratch : Nat) {t : Ty} (a : Arg K t) :
    (QbeToRB64.materializeArg depth scratch a).1.length = argImmCost a := by
  cases a <;> rfl

theorem rb64_emitArgsTo_length (depth dstBase : Nat) :
    {ts : List Ty} → (args : Tup (Arg K) ts) →
    (QbeToRB64.emitArgsTo depth dstBase args).length = ts.length
  | [], () => rfl
  | _ :: _, (_, as) => by
    dsimp only [QbeToRB64.emitArgsTo, List.length_cons]
    rw [rb64_emitArgsTo_length depth (dstBase + 1) as]

private theorem emitSextFixed_length (tmp src : Slot) (w : Nat) :
    (QbeToRB64.emitSextFixed tmp src w).1.length =
      if w == 64 then 0 else if w == 32 || w == 16 || w == 8 then 1 else 2 := by
  dsimp only [QbeToRB64.emitSextFixed]
  by_cases h64 : (w == 64) = true
  · simp [h64]
  · simp only [h64, Bool.false_eq_true, ↓reduceIte]
    by_cases h32 : (w == 32) = true
    · simp [h32]
    · simp only [h32, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      by_cases h16 : (w == 16) = true
      · simp [h16]
      · simp only [h16, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        by_cases h8 : (w == 8) = true <;> simp [h8]

private theorem emitMaskTo_length (d : Slot) (n : Nat) :
    (QbeToRB64.emitMaskTo d n).length = if n == 64 then 0 else 1 := by
  dsimp only [QbeToRB64.emitMaskTo]
  by_cases h64 : (n == 64) = true
  · simp [h64]
  · simp only [h64, Bool.false_eq_true, ↓reduceIte]
    by_cases h32 : (n == 32) = true <;> simp [h32]

private theorem emitUnary_length (depth : Nat) {t : Ty} (a : Arg K t)
    (mk : Slot → Slot → RB64.Instr) :
    (QbeToRB64.emitUnary depth a mk).length = argImmCost a + 1 := by
  dsimp only [QbeToRB64.emitUnary]
  rw [List.length_append, rb64_materializeArg_length]
  rfl

private theorem emitBinComm_length (depth : Nat) {t : Ty} (a b : Arg K t)
    (mkRR : Slot → Slot → Slot → RB64.Instr) (mkRI : Slot → Slot → UInt64 → RB64.Instr) :
    (QbeToRB64.emitBinComm depth a b mkRR mkRI).length =
      match a, b with
      | .imm _, .imm _ => 2
      | _, _ => 1 := by
  cases a <;> cases b <;> rfl

private theorem emitSubW_length (depth : Nat) {t : Ty} (a b : Arg K t) (is32 : Bool) :
    (QbeToRB64.emitSubW depth a b is32).length = (QbeToRB64.emitSubW 0 a b is32).length := by
  cases a <;> cases b <;> dsimp only [QbeToRB64.emitSubW]
  · rfl
  · rfl
  · split <;> rfl
  · rfl

private theorem emitShiftFixed_length (depth n : Nat) (a b : Arg K (.bits n))
    (mkRR : Slot → Slot → Slot → RB64.Instr) (mkRI : Slot → Slot → UInt8 → RB64.Instr) :
    (QbeToRB64.emitShiftFixed depth n a b mkRR mkRI).length =
      match a, b with
      | .imm _, _ => 2
      | .var _, _ => 1 := by
  cases a <;> cases b <;> rfl

private theorem emitBinNoImm_length (depth : Nat) {t1 t2 : Ty} (a : Arg K t1) (b : Arg K t2)
    (mkRR : Slot → Slot → Slot → RB64.Instr) :
    (QbeToRB64.emitBinNoImm depth a b mkRR).length = argImmCost a + argImmCost b + 1 := by
  dsimp only [QbeToRB64.emitBinNoImm]
  simp only [List.length_append, List.length_singleton, rb64_materializeArg_length]

private theorem emitBin2_length (depth : Nat) {t : Ty} (a b : Arg K t)
    (mk : Slot → Slot → Slot → Slot → RB64.Instr) :
    (QbeToRB64.emitBin2 depth a b mk).length = argImmCost a + argImmCost b + 1 := by
  dsimp only [QbeToRB64.emitBin2]
  simp only [List.length_append, List.length_singleton, rb64_materializeArg_length]

private theorem emitTern_length (depth : Nat) {t0 t1 t2 : Ty} (a0 : Arg K t0) (a1 : Arg K t1)
    (a2 : Arg K t2) (mk : Slot → Slot → Slot → Slot → RB64.Instr) :
    (QbeToRB64.emitTern depth a0 a1 a2 mk).length =
      argImmCost a0 + argImmCost a1 + argImmCost a2 + 1 := by
  dsimp only [QbeToRB64.emitTern]
  simp only [List.length_append, List.length_singleton, rb64_materializeArg_length]

private theorem emitTern2_length (depth : Nat) {t0 t1 t2 : Ty} (a0 : Arg K t0) (a1 : Arg K t1)
    (a2 : Arg K t2) (mk : Slot → Slot → Slot → Slot → Slot → RB64.Instr) :
    (QbeToRB64.emitTern2 depth a0 a1 a2 mk).length =
      argImmCost a0 + argImmCost a1 + argImmCost a2 + 1 := by
  dsimp only [QbeToRB64.emitTern2]
  simp only [List.length_append, List.length_singleton, rb64_materializeArg_length]

private theorem emitCmpRI_length (depth : Nat) (o : CmpOp) (w : Nat) (sa sb : Slot)
    (rawImm : UInt64) :
    (QbeToRB64.emitCmpRI depth o w sa rawImm).length =
      (QbeToRB64.emitCmpRI 0 o w sb rawImm).length := by
  dsimp only [QbeToRB64.emitCmpRI]
  split
  · cases o <;> dsimp only <;> first | rfl | (split <;> first | rfl | (split <;> rfl))
  · split
    · cases o <;> rfl
    · cases QbeToRB64.widthOfNat? w with
      | some _ => cases o <;> dsimp only <;> first | rfl | (split <;> rfl)
      | none =>
        cases o <;>
          simp only [List.length_append, List.length_cons, List.length_nil, emitSextFixed_length]
        all_goals try (split <;> simp only [List.length_append, List.length_cons, List.length_nil,
          emitSextFixed_length])

private theorem emitCmpRR_length (depth : Nat) (o : CmpOp) (w : Nat)
    (sa sb sa0 sb0 : Slot) :
    (QbeToRB64.emitCmpRR depth o w sa sb).length =
      (QbeToRB64.emitCmpRR 0 o w sa0 sb0).length := by
  dsimp only [QbeToRB64.emitCmpRR]
  split
  · cases o <;> rfl
  · split
    · cases o <;> rfl
    · cases o <;>
        simp only [List.length_append, List.length_cons, List.length_nil, emitSextFixed_length]

private theorem emitCmp_length (depth : Nat) (o : CmpOp) (w : Nat) {t : Ty}
    (a b : Arg K t) :
    (QbeToRB64.emitCmp depth o w a b).length =
      (QbeToRB64.emitCmp 0 o w a b).length := by
  cases a <;> cases b <;> dsimp only [QbeToRB64.emitCmp]
  · exact emitCmpRR_length depth o w _ _ _ _
  · exact emitCmpRI_length depth o w _ _ _
  · exact emitCmpRI_length depth o.swap w _ _ _
  · rfl

private theorem emitSignedDiv_length (depth n : Nat) (a b : Arg K (.bits n))
    (mk : Slot → Slot → Slot → RB64.Width → RB64.Instr) :
    (QbeToRB64.emitSignedDiv depth n a b mk).length =
      (QbeToRB64.emitSignedDiv 0 n a b mk).length := by
  dsimp only [QbeToRB64.emitSignedDiv]
  cases QbeToRB64.widthOfNat? n with
  | some w => exact (emitBinNoImm_length depth a b _).trans (emitBinNoImm_length 0 a b _).symm
  | none =>
    simp only [List.length_append, List.length_cons, List.length_nil, rb64_materializeArg_length]

theorem rb64_emitOp_length (depth : Nat) {ts : List Ty} (op : Op K ts) :
    (QbeToRB64.emitOp depth op).length = QbeToRB64.sizeOp op := by
  rcases op with ⟨c, args⟩
  cases c with
  | copy _ | declassify _ => rcases args with ⟨_, ⟨⟩⟩; rfl
  | add t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases t with
    | bool => exact (emitBinComm_length depth a b _ _).trans (emitBinComm_length 0 a b _ _).symm
    | bits n =>
      change List.length (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _) =
        List.length (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
      split; · rfl
      split; · exact (emitBinComm_length depth a b _ _).trans (emitBinComm_length 0 a b _ _).symm
      split; · exact (emitBinComm_length depth a b _ _).trans (emitBinComm_length 0 a b _ _).symm
      simp only [List.length_append, List.length_singleton, emitBinComm_length]
    | float _ | pair _ _ => rfl
  | sub t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases t with
    | bool => exact (emitBinComm_length depth a b _ _).trans (emitBinComm_length 0 a b _ _).symm
    | bits n =>
      change List.length (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _) =
        List.length (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
      split; · rfl
      split; · exact emitSubW_length depth a b false
      split; · exact emitSubW_length depth a b true
      simp only [List.length_append, List.length_singleton, emitSubW_length]
    | float _ | pair _ _ => rfl
  | mul t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases t with
    | bool => exact (emitBinComm_length depth a b _ _).trans (emitBinComm_length 0 a b _ _).symm
    | bits n =>
      change List.length (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _) =
        List.length (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
      split; · rfl
      split; · exact (emitBinNoImm_length depth a b _).trans (emitBinNoImm_length 0 a b _).symm
      split; · exact (emitBinNoImm_length depth a b _).trans (emitBinNoImm_length 0 a b _).symm
      simp only [List.length_append, List.length_singleton, emitBinNoImm_length]
    | float _ | pair _ _ => rfl
  | neg t =>
    rcases args with ⟨a, ⟨⟩⟩
    cases t with
    | bool => rfl
    | bits n =>
      change List.length (if n == 0 then _ else _ ++ _) =
        List.length (if n == 0 then _ else _ ++ _)
      split; · rfl
      simp only [List.length_append, emitUnary_length, emitMaskTo_length]
    | float _ | pair _ _ => rfl
  | and t | or t | xor t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases t with
    | bool | bits _ =>
      exact (emitBinComm_length depth a b _ _).trans (emitBinComm_length 0 a b _ _).symm
    | float _ | pair _ _ => rfl
  | not t =>
    rcases args with ⟨a, ⟨⟩⟩
    cases t with
    | bool => cases a <;> rfl
    | bits n =>
      change List.length (if n == 0 then _ else if n == 64 then _ else _) =
        List.length (if n == 0 then _ else if n == 64 then _ else _)
      split; · rfl
      split <;> exact (emitUnary_length depth a _).trans (emitUnary_length 0 a _).symm
    | float _ | pair _ _ => rfl
  | shl t | lshr t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases t with
    | bool => rfl
    | bits n =>
      change List.length (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _) =
        List.length (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
      split; · rfl
      split
      · exact (emitShiftFixed_length depth n a b _ _).trans (emitShiftFixed_length 0 n a b _ _).symm
      split
      · exact (emitShiftFixed_length depth n a b _ _).trans (emitShiftFixed_length 0 n a b _ _).symm
      cases b <;>
        simp only [List.length_append, List.length_cons, List.length_nil,
          rb64_materializeArg_length]
    | float _ | pair _ _ => rfl
  | ashr t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases t with
    | bool => rfl
    | bits n =>
      change List.length (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _) =
        List.length (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
      split; · rfl
      split
      · exact (emitShiftFixed_length depth n a b _ _).trans (emitShiftFixed_length 0 n a b _ _).symm
      split
      · cases a <;> cases b <;> rfl
      cases b <;>
        simp only [List.length_append, List.length_cons, List.length_nil,
          rb64_materializeArg_length]
    | float _ | pair _ _ => rfl
  | rotl t | rotr t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases t with
    | bool => rfl
    | bits n =>
      change List.length (if n == 0 then _ else if n == 64 then _ else _) =
        List.length (if n == 0 then _ else if n == 64 then _ else _)
      split; · rfl
      split
      · cases a <;> cases b <;> dsimp only
        · exact (emitBinNoImm_length depth _ _ _).trans (emitBinNoImm_length 0 _ _ _).symm
        · split <;> rfl
        · exact (emitBinNoImm_length depth _ _ _).trans (emitBinNoImm_length 0 _ _ _).symm
        · rfl
      · cases b with
        | imm _ =>
          dsimp only
          split
          · rfl
          · simp only [List.length_append, List.length_cons, List.length_nil,
              rb64_materializeArg_length]
        | var _ =>
          simp only [List.length_append, List.length_cons, List.length_nil,
            rb64_materializeArg_length]
    | float _ | pair _ _ => rfl
  | bswap t =>
    rcases args with ⟨a, ⟨⟩⟩
    cases t with
    | bits n =>
      change List.length
          (if 8 * (n / 8) == 0 then _ else if 8 * (n / 8) == 64 then _ else _) =
        List.length
          (if 8 * (n / 8) == 0 then _ else if 8 * (n / 8) == 64 then _ else _)
      split; · rfl
      split <;> exact (emitUnary_length depth a _).trans (emitUnary_length 0 a _).symm
    | bool => cases a <;> rfl
    | float _ | pair _ _ => rfl
  | clz n | ctz n =>
    rcases args with ⟨a, ⟨⟩⟩
    change List.length (if n == 0 then _ else if n == 64 then _ else _) =
      List.length (if n == 0 then _ else if n == 64 then _ else _)
    split; · rfl
    split <;> exact (emitUnary_length depth a _).trans (emitUnary_length 0 a _).symm
  | popcnt n =>
    rcases args with ⟨a, ⟨⟩⟩
    change List.length (if n == 0 then _ else _) = List.length (if n == 0 then _ else _)
    split; · rfl
    exact (emitUnary_length depth a _).trans (emitUnary_length 0 a _).symm
  | cmp o t _ hc =>
    cases hc
    rcases args with ⟨a, b, ⟨⟩⟩
    cases t with
    | bool => exact emitCmp_length depth o 1 a b
    | bits n => exact emitCmp_length depth o n a b
    | float _ | pair _ _ => rfl
  | select t =>
    rcases args with ⟨c, a, b, ⟨⟩⟩
    cases t <;> cases c <;> cases a <;> cases b <;> rfl
  | zext m n =>
    rcases args with ⟨a, ⟨⟩⟩
    change List.length (if m ≤ n then _ else if n == 0 then _ else if n == 32 then _ else _) =
      List.length (if m ≤ n then _ else if n == 0 then _ else if n == 32 then _ else _)
    split; · cases a <;> rfl
    split; · rfl
    split <;> exact (emitUnary_length depth a _).trans (emitUnary_length 0 a _).symm
  | sext m n =>
    rcases args with ⟨a, ⟨⟩⟩
    change List.length (if !(m ≤ n) then (if n == 0 then _ else if n == 32 then _ else _)
        else if m == 0 then _ else if m == n then _ else _) =
      List.length (if !(m ≤ n) then (if n == 0 then _ else if n == 32 then _ else _)
        else if m == 0 then _ else if m == n then _ else _)
    split
    · split; · rfl
      split <;> exact (emitUnary_length depth a _).trans (emitUnary_length 0 a _).symm
    split; · rfl
    split; · cases a <;> rfl
    simp only [List.length_append, rb64_materializeArg_length, emitSextFixed_length,
      emitMaskTo_length]
  | trunc m n =>
    rcases args with ⟨a, ⟨⟩⟩
    change List.length (if !(n ≤ m) then _ else if n == 0 then _ else if n == m || n == 64 then _
        else if n == 32 then _ else _) =
      List.length (if !(n ≤ m) then _ else if n == 0 then _ else if n == m || n == 64 then _
        else if n == 32 then _ else _)
    split; · cases a <;> rfl
    split; · rfl
    split; · cases a <;> rfl
    split <;> exact (emitUnary_length depth a _).trans (emitUnary_length 0 a _).symm
  | ofBool n =>
    rcases args with ⟨_, ⟨⟩⟩
    change List.length (if n == 0 then _ else _) = List.length (if n == 0 then _ else _)
    split <;> rfl
  | addc n =>
    rcases args with ⟨a, b, c, ⟨⟩⟩
    change List.length (if n == 64 then _ else if n == 0 then _ else _) =
      List.length (if n == 64 then _ else if n == 0 then _ else _)
    split; · exact (emitTern2_length depth a b c _).trans (emitTern2_length 0 a b c _).symm
    split <;>
      simp only [List.length_append, List.length_cons, List.length_nil,
        rb64_materializeArg_length]
  | subb n =>
    rcases args with ⟨a, b, c, ⟨⟩⟩
    change List.length (if n == 64 then _ else if n == 0 then _ else _) =
      List.length (if n == 64 then _ else if n == 0 then _ else _)
    split; · exact (emitTern2_length depth a b c _).trans (emitTern2_length 0 a b c _).symm
    split
    · simp only [List.length_append, List.length_cons, List.length_nil,
        rb64_materializeArg_length]
    · simp only [List.length_append, List.length_singleton, emitTern2_length]
  | umulw n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    change List.length (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else
        if n < 32 then _ else _) =
      List.length (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else
        if n < 32 then _ else _)
    split; · rfl
    split; · exact (emitBin2_length depth a b _).trans (emitBin2_length 0 a b _).symm
    split
    · simp only [List.length_append, List.length_cons, List.length_nil,
        rb64_materializeArg_length]
    · split <;>
        simp only [List.length_append, List.length_cons, List.length_nil,
          rb64_materializeArg_length]
  | smulw n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    change List.length (if n == 0 then _ else _) = List.length (if n == 0 then _ else _)
    split; · rfl
    simp only [List.length_append, List.length_cons, List.length_nil,
      rb64_materializeArg_length, emitSextFixed_length]
    split <;> rfl
  | udiv n | urem n | udiv0 n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    change List.length (if n == 0 then _ else _) = List.length (if n == 0 then _ else _)
    split; · rfl
    exact (emitBinNoImm_length depth a b _).trans (emitBinNoImm_length 0 a b _).symm
  | sdiv n | srem n | sdiv0 n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    change List.length (if n == 0 then _ else _) = List.length (if n == 0 then _ else _)
    split; · rfl
    exact emitSignedDiv_length depth n a b _
  | bitcast _ _ _ => rcases args with ⟨_, ⟨⟩⟩; rfl
  | blend t _ h => cases h; cases t <;> rfl
  | mkpair t u | unpair t u => cases t <;> cases u <;> rfl
  | ternlog t _ | shufd t _ | shufb t | alignr t _ | blendw t _
  | fadd t | fsub t | fmul t | fdiv t | ffma t | fsqrt t | fneg t | fabs t
  | fcmp _ t _ _ => cases t <;> rfl
  | pcmpMask _ t | perm128 t _ => rcases args with ⟨_, _, ⟨⟩⟩; cases t <;> rfl
  | insertLane u t _ | permd u t => rcases args with ⟨_, _, ⟨⟩⟩; cases u <;> cases t <;> rfl
  | _ => rfl

theorem rb64_emitLoad_length (depth : Nat) (t : Ty) (a : Arg K i64) :
    (QbeToRB64.emitLoad depth t a).length = QbeToRB64.sizeLoad t a := by
  dsimp only [QbeToRB64.emitLoad, QbeToRB64.sizeLoad]
  rw [List.length_append, List.length_append,
    rb64_materializeArg_length, rb64_materializeArg_length]
  cases t with
  | bool | float _ | pair _ _ => rfl
  | bits n =>
    dsimp only
    match (n + 7) / 8 with
    | 1 | 2 | 4 | 8 => simp only [List.length_cons]; split <;> rfl
    | 0 | 3 | 5 | 6 | 7 | _ + 9 => rfl

theorem rb64_sizeLoad_pos (t : Ty) (a : Arg K i64) : 0 < QbeToRB64.sizeLoad t a := by
  dsimp only [QbeToRB64.sizeLoad, QbeToRB64.emitLoad]
  rw [List.length_append]
  cases t with
  | bool | float _ | pair _ _ => simp
  | bits n =>
    dsimp only
    match (n + 7) / 8 with
    | 1 | 2 | 4 | 8 => simp; omega
    | 0 | 3 | 5 | 6 | 7 | _ + 9 => simp

theorem rb64_emitStore_length (depth : Nat) {t : Ty} (v : Arg K t) (a : Arg K i64) :
    (QbeToRB64.emitStore depth v a).length = QbeToRB64.sizeStore v a := by
  dsimp only [QbeToRB64.emitStore, QbeToRB64.sizeStore]
  simp only [List.length_append, List.length_singleton, rb64_materializeArg_length]

theorem rb64_sizeStore_pos {t : Ty} (v : Arg K t) (a : Arg K i64) :
    0 < QbeToRB64.sizeStore v a := by
  dsimp only [QbeToRB64.sizeStore, QbeToRB64.emitStore]
  simp; omega

theorem rb64_emitRet_length (depth : Nat) :
    {rs : List Ty} → (vs : Tup (Arg K) rs) → (QbeToRB64.emitRet depth vs).length = sizeRet vs
  | [], () => rfl
  | [_], (.var _, ()) => rfl
  | [_], (.imm _, ()) => by
    dsimp only [QbeToRB64.emitRet, sizeRet]
    simp only [List.length_append, List.length_singleton, rb64_emitArgsTo_length]
  | _ :: _ :: _, vs => by
    dsimp only [QbeToRB64.emitRet, sizeRet]
    simp only [List.length_append, List.length_singleton, rb64_emitArgsTo_length]

theorem rb64_emitJumpMoves_length (depth dstBase tgtPc : Nat) {ts : List Ty}
    (args : Tup (Arg K) ts) :
    (QbeToRB64.emitJumpMoves depth dstBase tgtPc args).length =
      sizeJumpMoves depth dstBase args := by
  dsimp only [QbeToRB64.emitJumpMoves, sizeJumpMoves]
  by_cases h : noOverwrite [] (collectJumpMoves depth dstBase args) = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_mapIdx,
      List.length_singleton]
    omega

/-! ## 3. Group Label Collection and `emit_length` / `size_pos` -/

theorem rb64_collectGroupLbls_append {rs : List Ty} (dctx' : DepthCtx) (savedDepth : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (pc : Nat) → (acc : List LblInfo) →
    QbeToRB64.collectGroupLbls dctx' savedDepth bodies pc acc =
      QbeToRB64.collectGroupLbls dctx' savedDepth bodies pc [] ++ acc
  | _, .nil, _, _ => rfl
  | _, .cons (ts := ts) b bs, pc, acc => by
    dsimp only [QbeToRB64.collectGroupLbls]
    rw [rb64_collectGroupLbls_append dctx' savedDepth bs
        (pc + QbeToRB64.size (dctx'.pushDepth ts.length) b) (⟨pc, savedDepth, ts.length⟩ :: acc),
      rb64_collectGroupLbls_append dctx' savedDepth bs
        (pc + QbeToRB64.size (dctx'.pushDepth ts.length) b) [⟨pc, savedDepth, ts.length⟩]]
    simp [List.append_assoc]

theorem rb64_collectGroupLbls_map_savedDepth {rs : List Ty} (dctx' : DepthCtx) (savedDepth : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (pc : Nat) → (acc : List LblInfo) →
    (QbeToRB64.collectGroupLbls dctx' savedDepth bodies pc acc).map (·.savedDepth) =
      pushGroupDepths savedDepth sig (acc.map (·.savedDepth))
  | _, .nil, _, _ => rfl
  | _, .cons _ bs, pc, acc => by
    dsimp only [QbeToRB64.collectGroupLbls, pushGroupDepths]
    exact rb64_collectGroupLbls_map_savedDepth dctx' savedDepth bs _ _

theorem rb64_collectGroupLbls_length {rs : List Ty} (dctx' : DepthCtx) (savedDepth : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (pc : Nat) → (acc : List LblInfo) →
    (QbeToRB64.collectGroupLbls dctx' savedDepth bodies pc acc).length = sig.length + acc.length
  | _, .nil, _, acc => (Nat.zero_add acc.length).symm
  | _, .cons _ bs, pc, acc => by
    dsimp only [QbeToRB64.collectGroupLbls]
    rw [rb64_collectGroupLbls_length dctx' savedDepth bs _ _]
    simp; omega

mutual
theorem rb64_emit_length (base : Nat) (ctx : Ctx) {rs : List Ty} :
    (tf : TFlat rs) →
    (QbeToRB64.emit base ctx tf).length = QbeToRB64.size ctx.toDepth tf
  | .let_ op k => by
    dsimp only [QbeToRB64.emit, QbeToRB64.size]
    rw [List.length_append, rb64_emitOp_length,
      rb64_emit_length _ (ctx.pushDepth _) k]
    rfl
  | .roAddr _ _ | .fnAddr _ _ | .callInd _ _ _ _ | .stackalloc _ _ _ _ _ => rfl
  | .load t a k => by
    dsimp only [QbeToRB64.emit, QbeToRB64.size]
    rw [List.length_append, rb64_emitLoad_length,
      rb64_emit_length _ (ctx.pushDepth 1) k]
    rfl
  | .store v a k => by
    dsimp only [QbeToRB64.emit, QbeToRB64.size]
    rw [List.length_append, rb64_emitStore_length, rb64_emit_length _ ctx k]
  | .call _ bs args k _ => by
    dsimp only [QbeToRB64.emit, QbeToRB64.size]
    simp only [List.length_append, List.length_singleton, rb64_emitArgsTo_length]
    rw [rb64_emit_length _ (ctx.pushDepth bs.length) k]
    rfl
  | .callTable _ bs idx args k => by
    dsimp only [QbeToRB64.emit, QbeToRB64.size]
    simp only [List.length_append, List.length_singleton, rb64_emitArgsTo_length,
      rb64_materializeArg_length]
    rw [rb64_emit_length _ (ctx.pushDepth bs.length) k]
    rfl
  | .jnz (.imm true) t _ => rb64_emit_length base ctx t
  | .jnz (.imm false) _ e => rb64_emit_length base ctx e
  | .jnz (.var _) t e => by
    dsimp only [QbeToRB64.emit, QbeToRB64.size]
    simp only [List.length_append, List.length_singleton]
    rw [rb64_emit_length _ ctx e, rb64_emit_length _ ctx t]
  | .jump j args => by
    dsimp only [QbeToRB64.emit, QbeToRB64.size, Ctx.toDepth]
    rw [listNatGet?_map_savedDepth]
    cases listLblGet? ctx.lbls j with
    | none => rfl
    | some info => exact rb64_emitJumpMoves_length _ _ _ args
  | .ret vs => rb64_emitRet_length ctx.depth vs
  | .exit _ _ => rfl
  | .hlt => rfl
  | .group (sig := sig) bodies k => by
    dsimp only [QbeToRB64.emit, QbeToRB64.size, Ctx.toDepth]
    let dctx' : DepthCtx :=
      { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
    let lbls' :=
      QbeToRB64.collectGroupLbls dctx' ctx.depth bodies (base + QbeToRB64.size dctx' k) ctx.lbls
    let ctx' : Ctx := { ctx with lbls := lbls' }
    have hto : ctx'.toDepth = dctx' := by
      dsimp only [Ctx.toDepth, ctx', lbls']
      rw [rb64_collectGroupLbls_map_savedDepth]
    rw [List.length_append, rb64_emit_length _ ctx' k,
      rb64_emitBlocks_length _ ctx' bodies, hto]

theorem rb64_emitBlocks_length (base : Nat) (ctx : Ctx) {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (QbeToRB64.emitBlocks base ctx bodies).length =
      QbeToRB64.sizeBlocks ctx.toDepth bodies
  | _, .nil => rfl
  | _, .cons (ts := ts) b bs => by
    dsimp only [QbeToRB64.emitBlocks, QbeToRB64.sizeBlocks]
    rw [List.length_append, rb64_emit_length _ (ctx.pushDepth ts.length) b,
      rb64_emitBlocks_length _ ctx bs]
    rfl
end

theorem rb64_size_pos (dctx : DepthCtx) {rs : List Ty} :
    (tf : TFlat rs) → 0 < QbeToRB64.size dctx tf
  | .let_ (ts := ts) _ k => by
    dsimp only [QbeToRB64.size]; have := rb64_size_pos (dctx.pushDepth ts.length) k; omega
  | .load t a _ => by
    dsimp only [QbeToRB64.size]; have := rb64_sizeLoad_pos t a; omega
  | .store v a _ => by
    dsimp only [QbeToRB64.size]; have := rb64_sizeStore_pos v a; omega
  | .call _ _ _ _ _ => by dsimp only [QbeToRB64.size]; omega
  | .callTable _ _ _ _ _ => by dsimp only [QbeToRB64.size]; omega
  | .roAddr _ _ | .fnAddr _ _ | .callInd _ _ _ _ | .stackalloc _ _ _ _ _ => Nat.zero_lt_one
  | .jnz (.imm true) t _ => rb64_size_pos dctx t
  | .jnz (.imm false) _ e => rb64_size_pos dctx e
  | .jnz (.var _) _ _ => by dsimp only [QbeToRB64.size]; omega
  | .jump j args => by
    dsimp only [QbeToRB64.size]
    cases listNatGet? dctx.lbls j with
    | none => exact Nat.zero_lt_one
    | some sd => exact sizeJumpMoves_pos dctx.depth sd args
  | .ret vs => sizeRet_pos vs
  | .exit _ _ => Nat.zero_lt_one
  | .hlt => Nat.zero_lt_one
  | .group (sig := sig) _ k => by
    dsimp only [QbeToRB64.size]
    have := rb64_size_pos
      { depth := dctx.depth, lbls := pushGroupDepths dctx.depth sig dctx.lbls } k
    omega

/-! ## 4. Sub-Term `RB64CodeAt` and Group Label Layout Lemmas -/

theorem rb64CodeAt_let {R : RB64.Prog} {pc : Nat} {ctx : Ctx} {rs ts : List Ty}
    {op : Op K ts} {k : TFlat rs} (h : RB64CodeAt R pc ctx (.let_ op k)) :
    RB64.CodeSliceAt R.code pc (QbeToRB64.emitOp ctx.depth op) ∧
      RB64CodeAt R (pc + (QbeToRB64.emitOp ctx.depth op).length)
        (ctx.pushDepth ts.length) k := by
  dsimp only [RB64CodeAt, QbeToRB64.emit] at h ⊢
  exact RB64.codeSliceAt_append.mp h

theorem rb64CodeAt_load {R : RB64.Prog} {pc : Nat} {ctx : Ctx} {rs : List Ty}
    {t : Ty} {a : Arg K i64} {k : TFlat rs} (h : RB64CodeAt R pc ctx (.load t a k)) :
    RB64.CodeSliceAt R.code pc (QbeToRB64.emitLoad ctx.depth t a) ∧
      RB64CodeAt R (pc + (QbeToRB64.emitLoad ctx.depth t a).length)
        (ctx.pushDepth 1) k := by
  dsimp only [RB64CodeAt, QbeToRB64.emit] at h ⊢
  exact RB64.codeSliceAt_append.mp h

theorem rb64CodeAt_store {R : RB64.Prog} {pc : Nat} {ctx : Ctx} {rs : List Ty}
    {t : Ty} {v : Arg K t} {a : Arg K i64} {k : TFlat rs}
    (h : RB64CodeAt R pc ctx (.store v a k)) :
    RB64.CodeSliceAt R.code pc (QbeToRB64.emitStore ctx.depth v a) ∧
      RB64CodeAt R (pc + (QbeToRB64.emitStore ctx.depth v a).length) ctx k := by
  dsimp only [RB64CodeAt, QbeToRB64.emit] at h ⊢
  exact RB64.codeSliceAt_append.mp h

theorem rb64CodeAt_call {R : RB64.Prog} {pc : Nat} {ctx : Ctx} {rs : List Ty}
    {f : Sym} {as bs : List Ty} {args : Tup (Arg K) as} {k : TFlat rs}
    (h : RB64CodeAt R pc ctx (.call f bs args k)) :
    let pre := QbeToRB64.emitArgsTo ctx.depth ctx.depth args
    let callIns : RB64.Instr := match lookupFnIdx ctx.fnTable f as bs with
      | some idx => .bcall (UInt32.ofNat idx) (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
      | none => .trap
    RB64.CodeSliceAt R.code pc pre ∧
      R.code[pc + pre.length]? = some callIns ∧
      RB64CodeAt R (pc + pre.length + 1) (ctx.pushDepth bs.length) k := by
  dsimp only [RB64CodeAt, QbeToRB64.emit] at h ⊢
  have h12 := rb64CodeSliceAt_append_left h
  have h3 := rb64CodeSliceAt_append_right h
  have h1 := rb64CodeSliceAt_append_left h12
  have h2 := rb64CodeSliceAt_append_right h12
  simp only [List.length_append, List.length_singleton] at h3
  exact ⟨h1, rb64CodeSliceAt_singleton_get h2, h3⟩

theorem rb64CodeAt_callTable {R : RB64.Prog} {pc : Nat} {ctx : Ctx} {rs : List Ty}
    {tbl : CallTable} {as bs : List Ty} {idx : Arg K i32} {args : Tup (Arg K) as} {k : TFlat rs}
    (h : RB64CodeAt R pc ctx (.callTable tbl bs idx args k)) :
    let preArgs := QbeToRB64.emitArgsTo ctx.depth ctx.depth args
    let (preIdx, idxSlot, _) := QbeToRB64.materializeArg ctx.depth (ctx.depth + as.length) idx
    let callIns : RB64.Instr := match lookupCallTableIdx ctx.ctTable tbl as bs with
      | some tblIdx =>
        .bcallt (UInt32.ofNat tblIdx) idxSlot
          (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
          (UInt16.ofNat as.length) (UInt16.ofNat bs.length)
      | none => .trap
    RB64.CodeSliceAt R.code pc preArgs ∧
      RB64.CodeSliceAt R.code (pc + preArgs.length) preIdx ∧
      R.code[pc + preArgs.length + preIdx.length]? = some callIns ∧
      RB64CodeAt R (pc + preArgs.length + preIdx.length + 1) (ctx.pushDepth bs.length) k := by
  dsimp only [RB64CodeAt, QbeToRB64.emit] at h ⊢
  have h123 := rb64CodeSliceAt_append_left h
  have h4 := rb64CodeSliceAt_append_right h
  have h12 := rb64CodeSliceAt_append_left h123
  have h3 := rb64CodeSliceAt_append_right h123
  have h1 := rb64CodeSliceAt_append_left h12
  have h2 := rb64CodeSliceAt_append_right h12
  simp only [List.length_append, List.length_singleton] at h3 h4
  rw [← Nat.add_assoc] at h3
  rw [← Nat.add_assoc, ← Nat.add_assoc] at h4
  exact ⟨h1, h2, rb64CodeSliceAt_singleton_get h3, h4⟩

theorem rb64CodeAt_jnz_imm_true {R : RB64.Prog} {pc : Nat} {ctx : Ctx} {rs : List Ty}
    {t e : TFlat rs} (h : RB64CodeAt R pc ctx (.jnz (.imm true) t e)) :
    RB64CodeAt R pc ctx t := h

theorem rb64CodeAt_jnz_imm_false {R : RB64.Prog} {pc : Nat} {ctx : Ctx} {rs : List Ty}
    {t e : TFlat rs} (h : RB64CodeAt R pc ctx (.jnz (.imm false) t e)) :
    RB64CodeAt R pc ctx e := h

theorem rb64CodeAt_jnz_var {R : RB64.Prog} {pc : Nat} {ctx : Ctx} {rs : List Ty}
    {i : Nat} {t e : TFlat rs} (h : RB64CodeAt R pc ctx (.jnz (.var i) t e)) :
    let szE := QbeToRB64.size ctx.toDepth e
    R.code[pc]? = some (.bnez (slotOf ctx.depth i) (UInt32.ofNat (pc + 1 + szE))) ∧
      RB64CodeAt R (pc + 1) ctx e ∧
      RB64CodeAt R (pc + 1 + szE) ctx t := by
  dsimp only [RB64CodeAt, QbeToRB64.emit] at h ⊢
  have h12 := rb64CodeSliceAt_append_left h
  have h3 := rb64CodeSliceAt_append_right h
  have h1 := rb64CodeSliceAt_append_left h12
  have h2 := rb64CodeSliceAt_append_right h12
  simp only [List.length_append, List.length_singleton, rb64_emit_length] at h3
  rw [← Nat.add_assoc] at h3
  simp only [List.length_singleton] at h2
  exact ⟨rb64CodeSliceAt_singleton_get h1, h2, h3⟩

/-- Construct the inner `Ctx` created by `QbeToRB64.emit` for `group bodies k` at `pc`. -/
@[expose] def rb64GroupInnerCtx (pc : Nat) (ctx : Ctx) {rs : List Ty} {sig : List (List Ty)}
    (bodies : TBlocks rs sig) (k : TFlat rs) : Ctx :=
  let dctx' : DepthCtx :=
    { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
  let kSize := QbeToRB64.size dctx' k
  { ctx with lbls := QbeToRB64.collectGroupLbls dctx' ctx.depth bodies (pc + kSize) ctx.lbls }

theorem rb64GroupInnerCtx_toDepth (pc : Nat) (ctx : Ctx) {rs : List Ty} {sig : List (List Ty)}
    (bodies : TBlocks rs sig) (k : TFlat rs) :
    (rb64GroupInnerCtx pc ctx bodies k).toDepth =
      { depth := ctx.depth
        lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) } := by
  dsimp only [rb64GroupInnerCtx, Ctx.toDepth]
  rw [rb64_collectGroupLbls_map_savedDepth]

theorem rb64CodeAt_group {R : RB64.Prog} {pc : Nat} {ctx : Ctx} {rs : List Ty}
    {sig : List (List Ty)} {bodies : TBlocks rs sig} {k : TFlat rs}
    (h : RB64CodeAt R pc ctx (.group bodies k)) :
    let ctx' := rb64GroupInnerCtx pc ctx bodies k
    let kSize := QbeToRB64.size ctx'.toDepth k
    RB64CodeAt R pc ctx' k ∧
      RB64.CodeSliceAt R.code (pc + kSize)
        (QbeToRB64.emitBlocks (pc + kSize) ctx' bodies) := by
  dsimp only [RB64CodeAt, QbeToRB64.emit] at h
  let dctx' : DepthCtx :=
    { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
  have hk : RB64CodeAt R pc (rb64GroupInnerCtx pc ctx bodies k) k :=
    rb64CodeSliceAt_append_left h
  have hb := rb64CodeSliceAt_append_right h
  change RB64.CodeSliceAt R.code
    (pc + (QbeToRB64.emit pc (rb64GroupInnerCtx pc ctx bodies k) k).length)
    (QbeToRB64.emitBlocks (pc + QbeToRB64.size dctx' k)
      (rb64GroupInnerCtx pc ctx bodies k) bodies) at hb
  have hto : (rb64GroupInnerCtx pc ctx bodies k).toDepth = dctx' :=
    rb64GroupInnerCtx_toDepth pc ctx bodies k
  rw [← hto, rb64_emit_length] at hb
  exact ⟨hk, hb⟩

theorem rb64CodeSliceAt_blocks_lookup {R : RB64.Prog} {rs : List Ty} (ctx' : Ctx)
    (savedDepth : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (curPc : Nat) →
    RB64.CodeSliceAt R.code curPc (QbeToRB64.emitBlocks curPc ctx' bodies) →
    ∀ idx, idx < sig.length →
      match listGet? (pushTBlocks bodies []) idx,
            listLblGet?
              (QbeToRB64.collectGroupLbls ctx'.toDepth savedDepth bodies curPc []) idx with
      | some ⟨ts, b⟩, some info =>
        info.savedDepth = savedDepth ∧
        info.arity = ts.length ∧
        curPc ≤ info.pc ∧
        info.pc + QbeToRB64.size (ctx'.toDepth.pushDepth ts.length) b ≤
          curPc + QbeToRB64.sizeBlocks ctx'.toDepth bodies ∧
        RB64CodeAt R info.pc (ctx'.pushDepth ts.length) b
      | _, _ => False
  | _, .nil, _, _, _, hlt => by simp at hlt
  | _, .cons (ts := ts) (sig := sig') b bs, curPc, hcode, idx, hlt => by
    dsimp only [QbeToRB64.emitBlocks] at hcode
    have hb := rb64CodeSliceAt_append_left hcode
    have hbs := rb64CodeSliceAt_append_right hcode
    rw [rb64_emit_length, ctx_pushDepth_toDepth] at hbs
    have ih := rb64CodeSliceAt_blocks_lookup ctx' savedDepth bs
      (curPc + QbeToRB64.size (ctx'.toDepth.pushDepth ts.length) b) hbs
    have hp : pushTBlocks (.cons (ts := ts) b bs) [] = pushTBlocks bs [] ++ [⟨ts, b⟩] := by
      change pushTBlocks bs [⟨ts, b⟩] = pushTBlocks bs [] ++ [⟨ts, b⟩]
      exact pushTBlocks_append bs [⟨ts, b⟩]
    have hc : QbeToRB64.collectGroupLbls ctx'.toDepth savedDepth (.cons (ts := ts) b bs) curPc [] =
        QbeToRB64.collectGroupLbls ctx'.toDepth savedDepth bs
          (curPc + QbeToRB64.size (ctx'.toDepth.pushDepth ts.length) b) [] ++
          [⟨curPc, savedDepth, ts.length⟩] := by
      change QbeToRB64.collectGroupLbls ctx'.toDepth savedDepth bs
        (curPc + QbeToRB64.size (ctx'.toDepth.pushDepth ts.length) b)
        [⟨curPc, savedDepth, ts.length⟩] = _
      exact rb64_collectGroupLbls_append _ savedDepth bs _ [⟨curPc, savedDepth, ts.length⟩]
    have hsb : QbeToRB64.sizeBlocks ctx'.toDepth (.cons (ts := ts) b bs) =
        QbeToRB64.size (ctx'.toDepth.pushDepth ts.length) b +
          QbeToRB64.sizeBlocks ctx'.toDepth bs := rfl
    rw [hp, hc, hsb, listGet?_eq_getElem?, listLblGet?_eq_getElem?]
    have hlen1 : (pushTBlocks bs []).length = sig'.length := pushTBlocks_length bs
    have hlen2 : (QbeToRB64.collectGroupLbls ctx'.toDepth savedDepth bs
        (curPc + QbeToRB64.size (ctx'.toDepth.pushDepth ts.length) b) []).length = sig'.length := by
      simpa using rb64_collectGroupLbls_length ctx'.toDepth savedDepth bs
        (curPc + QbeToRB64.size (ctx'.toDepth.pushDepth ts.length) b) []
    by_cases hidx : idx < sig'.length
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
        ← listGet?_eq_getElem?, ← listLblGet?_eq_getElem?]
      have hih := ih idx hidx
      cases h1 : listGet? (pushTBlocks bs []) idx <;>
        cases h2 : listLblGet? (QbeToRB64.collectGroupLbls ctx'.toDepth savedDepth bs
          (curPc + QbeToRB64.size (ctx'.toDepth.pushDepth ts.length) b) []) idx <;>
        rw [h1, h2] at hih
      · exact hih
      · exact hih
      · exact hih
      · rcases hih with ⟨hsd, har, hpc1, hpc2, hca⟩
        exact ⟨hsd, har, by omega, by omega, hca⟩
    · have heq : idx = sig'.length := by
        simp only [List.length_cons] at hlt
        omega
      subst heq
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        hlen1, hlen2]
      simp only [Nat.sub_self, List.getElem?_cons_zero]
      have hsz : QbeToRB64.size (ctx'.toDepth.pushDepth ts.length) b =
          (QbeToRB64.emit curPc (ctx'.pushDepth ts.length) b).length := by
        rw [rb64_emit_length, ctx_pushDepth_toDepth]
      exact ⟨trivial, trivial, Nat.le_refl _, by omega, hb⟩

/-! ## 5. `reqSlotsTFlat` / `reqSlotsTBlocks` Monotonicity & Block Bounds -/

/-- Structural normal form of `QbeToRB64.opReqSlots` matching directly on `OpCode` (avoids the
`Ty.bits 64` first-argument split in `opReqSlots.match_1`). -/
@[expose] def opReqSlotsNorm (depth : Nat) : {as ts : List Ty} → OpCode as ts → Nat
  | _, _, .prefetch _ => depth
  | _, _, .select _ => depth + 3
  | _, _, .addc n => if n == 64 then depth + 3 else depth + 5
  | _, _, .subb _ => depth + 3
  | _, _, .umulw n => if n == 0 || n == 64 then depth + 2 else depth + 5
  | _, _, .smulw n => if n == 0 then depth + 2 else depth + 7
  | _, _, .shl (.bits n) | _, _, .lshr (.bits n) | _, _, .ashr (.bits n) =>
    if n == 0 || n == 32 || n == 64 then depth + 1 else depth + 3
  | _, _, .rotl (.bits n) | _, _, .rotr (.bits n) =>
    if n == 0 then depth + 1 else if n == 64 then depth + 2 else depth + 6
  | _, _, .sdiv n | _, _, .srem n | _, _, .sdiv0 n =>
    if n == 0 || (QbeToRB64.widthOfNat? n).isSome then depth + 2 else depth + 5
  | _, _, .mul _ | _, _, .udiv _ | _, _, .urem _
  | _, _, .udiv0 _ | _, _, .cmp _ _ _ _ => depth + 2
  | _, _, _ => depth + 1

private theorem bind_bits_dite {n : Nat} (hn : n ≠ 64)
    {t : (tail ts : List Ty) → n = 64 → OpCode (.bits n :: tail) ts →
      Tup (Arg K) (.bits n :: tail) → Nat}
    {e : (tail ts : List Ty) → ¬n = 64 → OpCode (.bits n :: tail) ts →
      Tup (Arg K) (.bits n :: tail) → Nat}
    {rhs : (tail ts : List Ty) → OpCode (.bits n :: tail) ts → Nat}
    (k : let F : {tail ts : List Ty} → OpCode (.bits n :: tail) ts →
        Tup (Arg K) (.bits n :: tail) → Nat := fun {tail ts} c args => e tail ts hn c args;
      ∀ {tail ts : List Ty} (c : OpCode (.bits n :: tail) ts)
        (args : Tup (Arg K) (.bits n :: tail)), rhs tail ts c = F c args) :
    ∀ ⦃tail ts : List Ty⦄ (c : OpCode (.bits n :: tail) ts)
      (args : Tup (Arg K) (.bits n :: tail)),
      dite (n = 64) (fun h => t tail ts h c args) (fun h => e tail ts h c args) =
        rhs tail ts c := by
  intro tail ts c args
  rw [dite_eq_right_of_eq_false (eq_false hn)]
  exact (k c args).symm

private theorem opReqSlots_eq_of_bits_cons_ne64 (depth n : Nat) (hn : n ≠ 64) :
    ∀ ⦃tail ts : List Ty⦄ (c : OpCode (.bits n :: tail) ts)
      (args : Tup (Arg K) (.bits n :: tail)),
    QbeToRB64.opReqSlots depth ⟨c, args⟩ = opReqSlotsNorm depth c := by
  intro tail ts c args
  delta QbeToRB64.opReqSlots
  unfold QbeToRB64.opReqSlots.match_1
  delta Op.casesOn QbeToRB64.emitOp._sparseCasesOn_6 QbeToRB64.opReqSlots._sparseCasesOn_1
  revert tail ts c args
  apply bind_bits_dite hn
  intro F tail ts c args
  cases c with
  | prefetch _ => exact absurd rfl hn
  | cmp _ _ _ hc | fcmp _ _ _ hc => cases hc; rfl
  | blend t _ _ => cases t <;> rfl
  | mkpair _ u | insertLane _ u _ | permd _ u => cases u <;> rfl
  | _ => rfl

private theorem opReqSlots_eq_of_bits_cons (depth : Nat) {n : Nat} {tail ts : List Ty}
    (c : OpCode (.bits n :: tail) ts) (args : Tup (Arg K) (.bits n :: tail)) :
    QbeToRB64.opReqSlots depth ⟨c, args⟩ = opReqSlotsNorm depth c := by
  by_cases hn : n = 64
  · subst hn
    cases c with
    | cmp _ _ _ hc | fcmp _ _ _ hc => cases hc; rfl
    | blend t _ _ => cases t <;> rfl
    | mkpair _ u | insertLane _ u _ | permd _ u => cases u <;> rfl
    | _ => rfl
  · exact opReqSlots_eq_of_bits_cons_ne64 depth n hn c args

theorem opReqSlots_eq_norm (depth : Nat) {ts : List Ty} (op : Op K ts) :
    QbeToRB64.opReqSlots depth op = opReqSlotsNorm depth op.code := by
  rcases op with ⟨c, args⟩
  cases c with
  | clz _ | ctz _ | popcnt _ | zext _ _ | sext _ _ | trunc _ _
  | addc _ | subb _ | umulw _ | smulw _ | udiv _ | sdiv _ | urem _ | srem _
  | udiv0 _ | sdiv0 _ | urem0 _ | srem0 _ | prefetch _
  | fshl _ | fshr _ | cls _ | rbit _ | uitofp _ _ | sitofp _ _ =>
    exact opReqSlots_eq_of_bits_cons depth _ args
  | copy t | declassify t | add t | sub t | mul t | neg t | and t | or t | xor t | not t
  | shl t | lshr t | ashr t | rotl t | rotr t | bswap t | bitcast t _ _
  | ternlog t _ | shufd t _ | shufb t | alignr t _ | blendw t _
  | fadd t | fsub t | fmul t | fdiv t | ffma t | fsqrt t | fneg t | fabs t =>
    cases t with
    | bits _ => exact opReqSlots_eq_of_bits_cons depth _ args
    | _ => rfl
  | cmp _ t _ hc | fcmp _ t _ hc =>
    cases hc
    cases t with
    | bits _ => exact opReqSlots_eq_of_bits_cons depth _ args
    | _ => rfl
  | mkpair t _ | pcmpMask _ t | perm128 t _ | vmovemask t
  | insertLane t _ _ | permd t _ | splat t _ | extractLane t _ _ | vfcvt t _ =>
    cases t with
    | bits _ => exact opReqSlots_eq_of_bits_cons depth _ args
    | _ => rfl
  | blend t _ hc =>
    cases hc; cases t <;> rfl
  | _ => rfl

private theorem le_ite_add (d a b : Nat) (cond : Bool) :
    d ≤ (if cond = true then d + a else d + b) := by
  cases cond <;> exact Nat.le_add_right d _

private theorem le_ite2_add (d a b e : Nat) (c1 c2 : Bool) :
    d ≤ (if c1 = true then d + a else if c2 = true then d + b else d + e) := by
  cases c1 <;> cases c2 <;> exact Nat.le_add_right d _

theorem opReqSlots_ge_depth (depth : Nat) {ts : List Ty} (op : Op K ts) :
    depth ≤ QbeToRB64.opReqSlots depth op := by
  rw [opReqSlots_eq_norm]
  rcases op with ⟨c, _⟩
  cases c with
  | prefetch _ => exact Nat.le_refl depth
  | addc _ | umulw _ | smulw _ | sdiv _ | srem _ | sdiv0 _ =>
    exact le_ite_add depth _ _ _
  | shl t | lshr t | ashr t =>
    cases t <;> first | exact le_ite_add depth _ _ _ | exact Nat.le_add_right depth _
  | rotl t | rotr t =>
    cases t <;> first | exact le_ite2_add depth _ _ _ _ _ | exact Nat.le_add_right depth _
  | _ => exact Nat.le_add_right depth _

theorem reqSlotsTFlat_ge_depth (dctx : DepthCtx) {rs : List Ty} :
    (tf : TFlat rs) → dctx.depth ≤ QbeToRB64.reqSlotsTFlat dctx tf
  | .let_ op _ =>
    Nat.le_trans (opReqSlots_ge_depth dctx.depth op) (Nat.le_max_left _ _)
  | .load _ _ _ => by dsimp only [QbeToRB64.reqSlotsTFlat]; omega
  | .store _ _ _ => by dsimp only [QbeToRB64.reqSlotsTFlat]; omega
  | .call _ _ _ _ _ => by dsimp only [QbeToRB64.reqSlotsTFlat]; omega
  | .callTable _ _ _ _ _ => by dsimp only [QbeToRB64.reqSlotsTFlat]; omega
  | .roAddr _ _ | .fnAddr _ _ | .callInd _ _ _ _ | .stackalloc _ _ _ _ _ => Nat.le_refl _
  | .jnz (.imm true) t _ => reqSlotsTFlat_ge_depth dctx t
  | .jnz (.imm false) _ e => reqSlotsTFlat_ge_depth dctx e
  | .jnz (.var _) _ _ => by dsimp only [QbeToRB64.reqSlotsTFlat]; omega
  | .jump j _ => by
    dsimp only [QbeToRB64.reqSlotsTFlat]
    cases listNatGet? dctx.lbls j <;> dsimp only <;> omega
  | .ret _ => by dsimp only [QbeToRB64.reqSlotsTFlat]; omega
  | .exit _ _ => Nat.le_refl _
  | .hlt => Nat.le_refl _
  | .group (sig := sig) _ k => by
    dsimp only [QbeToRB64.reqSlotsTFlat]
    exact Nat.le_trans (reqSlotsTFlat_ge_depth
      { depth := dctx.depth, lbls := pushGroupDepths dctx.depth sig dctx.lbls } k)
      (Nat.le_max_left _ _)

theorem pushTBlocks_mem_reqSlots (dctx : DepthCtx) {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (acc : List ((_ : List Ty) × TFlat rs)) →
    (bound : Nat) →
    QbeToRB64.reqSlotsTBlocks dctx bodies ≤ bound →
    (∀ e ∈ acc, QbeToRB64.reqSlotsTFlat (dctx.pushDepth e.1.length) e.2 ≤ bound) →
    ∀ e ∈ pushTBlocks bodies acc,
      QbeToRB64.reqSlotsTFlat (dctx.pushDepth e.1.length) e.2 ≤ bound
  | _, .nil, _, _, _, hacc, e, he => hacc e he
  | _, .cons (ts := ts) b bs, acc, bound, hbd, hacc, e, he => by
    dsimp only [QbeToRB64.reqSlotsTBlocks] at hbd
    apply pushTBlocks_mem_reqSlots dctx bs (⟨ts, b⟩ :: acc) bound
      (Nat.le_trans (Nat.le_max_right _ _) hbd) _ e he
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_left _ _) hbd
    · exact hacc x hx

end LeanQbe.T.FastInterp.RB64
