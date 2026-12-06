/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.IselPairLemmas

/-!
# Arm64 Pairing Pure-Code Proofs, Target Assembly & `lowerFn_pair_correct` (`IselPairLemmas3`)

1. Proves `PureB` / `NonPair` for all `armFrame`, `armGpr`, and `GprTargetExt` methods.
2. Lifts `armFrameSpec`, `armGprSpec`, and `armGprSpecExt` to `pairTarget : Target`.
3. Proves `lowerFn_pair_correct` and `compileFn_pair_correct`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open Std
open LeanQbe.T

/-! ## 1. `PureIns`, `PureB`, and `NonPair` Combinators -/

/-- Pure instruction list with length at most `bound`. -/
@[expose] def PureIns (bound : Nat) (is : List Instr) : Prop :=
  is.length ≤ bound ∧ ∀ i ∈ is, isPureInstr i = true

/-- Pure directive list of length `< 2 ^ 64` (ready for `lift_local_fallsTo`). -/
@[expose] def PureB (c : List Directive) : Prop :=
  c.length < 2 ^ 64 ∧ ∀ d ∈ c, isPureDir d = true

/-- Non-empty directive list containing no `pairCand?` instruction (`nonpair_infix_map`). -/
@[expose] def NonPair (c : List Directive) : Prop :=
  c ≠ [] ∧ ∀ d ∈ c, pairCand? d = none

theorem PureIns.mono {m n : Nat} {is : List Instr} (hmn : m ≤ n) (h : PureIns m is) :
    PureIns n is :=
  ⟨Nat.le_trans h.1 hmn, h.2⟩

theorem PureIns.bound {m : Nat} (n : Nat) {is : List Instr} (h : PureIns m is) (hmn : m ≤ n) :
    PureIns n is :=
  ⟨Nat.le_trans h.1 hmn, h.2⟩

theorem PureIns.nil {n : Nat} : PureIns n [] :=
  ⟨Nat.zero_le _, fun _ h => by simp at h⟩

theorem PureIns.single {i : Instr} (hi : isPureInstr i = true) : PureIns 1 [i] :=
  ⟨by simp, fun x hx => by simp_all⟩

theorem PureIns.two {a b : Instr} (ha : isPureInstr a = true) (hb : isPureInstr b = true) :
    PureIns 2 [a, b] :=
  ⟨by simp, fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · simp_all⟩

theorem PureIns.cons {n : Nat} {i : Instr} {is : List Instr}
    (hi : isPureInstr i = true) (his : PureIns n is) :
    PureIns (n + 1) (i :: is) := by
  dsimp only [PureIns] at his ⊢
  refine ⟨by simp; omega, fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | hmem
  · exact hi
  · exact his.2 x hmem

theorem PureIns.append {m n : Nat} {a b : List Instr}
    (ha : PureIns m a) (hb : PureIns n b) : PureIns (m + n) (a ++ b) := by
  dsimp only [PureIns] at ha hb ⊢
  refine ⟨by simp; omega, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with h | h
  · exact ha.2 x h
  · exact hb.2 x h

theorem PureIns.emitClean {n : Nat} {is : List Instr} (h : PureIns n is) (hn : n < 2 ^ 64) :
    PureB (emitClean is) := by
  dsimp only [PureIns] at h
  refine ⟨?_, fun d hd => ?_⟩
  · rw [LeanQbe.T.emitClean, List.length_map]; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    exact h.2 i hi

theorem PureB.of_emitCleanPair {α : Type} {f : Option (List Instr × α)} {n : Nat}
    {c : List Directive} {cl : α} (hres : emitCleanPair f = some (c, cl))
    (hf : ∀ ci cl', f = some (ci, cl') → PureIns n ci) (hn : n < 2 ^ 64) : PureB c := by
  dsimp only [emitCleanPair] at hres
  rcases Option.map_eq_some_iff.mp hres with ⟨⟨ci, cl'⟩, hsome, hpair⟩
  cases hpair
  exact (hf ci cl' hsome).emitClean hn

/-! ## 2. Atomic Pure-Instruction and Address Lemmas -/

theorem armImm12?_pure {n : Nat} {c : BitVec n} {ei : ExtOrImmReg}
    (h : armImm12? c = some ei) : isPureExtOrImm ei = true := by
  dsimp only [armImm12?] at h
  by_cases h1 : Nat.blt c.toNat 4096 = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (Nat.blt c.toNat 16777216 && (c.toNat % 4096 == 0)) = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem armAddSubImmI?_pure {n : Nat} {isSub : Bool} {w : RegWidth} {d rx : XReg}
    {c : BitVec n} {ins : Instr} (h : armAddSubImmI? isSub w d rx c = some ins) :
    isPureInstr ins = true := by
  dsimp only [armAddSubImmI?] at h
  cases h1 : armImm12? c with
  | some ei =>
    simp only [h1, Option.some.injEq] at h; subst h
    have := armImm12?_pure h1; cases isSub <;> exact this
  | none =>
    simp only [h1] at h
    cases h2 : armImm12? (-c) with
    | none => simp [h2] at h
    | some ei =>
      simp only [h2, Option.some.injEq] at h; subst h
      have := armImm12?_pure h2; cases isSub <;> exact this

theorem armAddSubImmFlagsI?_pure {n : Nat} {isSub : Bool} {w : RegWidth} {d rx : XReg}
    {c : BitVec n} {ins : Instr} (h : armAddSubImmFlagsI? isSub w d rx c = some ins) :
    isPureInstr ins = true := by
  dsimp only [armAddSubImmFlagsI?] at h
  cases h1 : armImm12? c with
  | some ei =>
    simp only [h1, Option.some.injEq] at h; subst h
    have := armImm12?_pure h1; cases isSub <;> exact this
  | none =>
    simp only [h1] at h
    cases h2 : armImm12? (-c) with
    | none => simp [h2] at h
    | some ei =>
      simp only [h2, Option.some.injEq] at h; subst h
      have := armImm12?_pure h2; cases isSub <;> exact this

theorem armCmpImmIns?_pure {m : Nat} {w : RegWidth} {rx : XReg} {imm : BitVec m}
    {is : List Instr} (h : armCmpImmIns? w rx imm = some is) : PureIns 1 is := by
  dsimp only [armCmpImmIns?] at h
  cases h1 : armImm12? imm with
  | some ei =>
    simp only [h1, Option.some.injEq] at h; subst h; exact PureIns.single (armImm12?_pure h1)
  | none =>
    simp only [h1] at h
    by_cases h0 : (imm == 0#m) = true
    · simp only [h0, ↓reduceIte] at h; cases h
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      cases h2 : armImm12? (-imm) with
      | none => simp [h2] at h
      | some ei =>
        simp only [h2, Option.some.injEq] at h; subst h
        exact PureIns.single (armImm12?_pure h2)

theorem armMovImmI_pure (d : XReg) (c : BitVec 64) : PureIns 2 (armMovImmI d c) := by
  dsimp only [armMovImmI]
  split
  · exact (PureIns.single rfl).mono (by omega)
  · split
    · exact (PureIns.single rfl).mono (by omega)
    · split
      · exact (PureIns.single rfl).mono (by omega)
      · split
        · exact (PureIns.single rfl).mono (by omega)
        · split
          · exact (PureIns.single rfl).mono (by omega)
          · split
            · exact PureIns.two rfl rfl
            · split
              · exact PureIns.two rfl rfl
              · exact (PureIns.single rfl).mono (by omega)

theorem armMovImmScr_pure (scr : List (Reg × BitVec 64)) (tmp : XReg) (c64 : BitVec 64) :
    PureIns 2 (armMovImmScr scr tmp c64).1 := by
  dsimp only [armMovImmScr]
  split
  · exact PureIns.nil
  · exact armMovImmI_pure tmp c64

theorem armArgInScr_pure {scr : List (Reg × BitVec 64)} {tmp : XReg} {n : Nat}
    {pa : PArg Reg Empty ArmCond (.bits n)} {is : List Instr} {x : XReg}
    {scr' : List (Reg × BitVec 64)} (h : armArgInScr scr tmp pa = some (is, x, scr')) :
    PureIns 2 is := by
  cases pa with
  | vec v => exact v.elim
  | gpr r => cases r with | SP => cases h | reg _ => cases h; exact PureIns.nil
  | imm c => cases h; exact armMovImmScr_pure scr tmp (c.setWidth 64)

theorem armArgInIns_pure {n : Nat} {tmp : XReg}
    {pa : PArg Reg Empty ArmCond (.bits n)} {is : List Instr} {x : XReg}
    (h : armArgInIns tmp pa = some (is, x)) : PureIns 2 is := by
  dsimp only [armArgInIns] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, r', scr'⟩, h1, h2⟩
  cases h2; exact armArgInScr_pure h1

theorem armBoolArgInIns_pure {tmp : XReg} {pa : PArg Reg Empty ArmCond .bool}
    {is : List Instr} {x : XReg} (h : armBoolArgInIns tmp pa = some (is, x)) : PureIns 2 is := by
  cases pa with
  | vec v => exact v.elim
  | gpr r => cases r with | SP => cases h | reg _ => cases h; exact PureIns.nil
  | imm b => cases h; exact armMovImmI_pure tmp (BitVec.ofNat 64 b.toNat)
  | flag c => cases h; exact (PureIns.single rfl).mono (by omega)

private theorem armSetupIdxDispAddrScr_pure (scr : List (Reg × BitVec 64))
    (sa : Option (ScrAddr Reg)) (zextIdx : Bool) (scale : Nat) (rb ri : XReg)
    (sc : AddrScale) (disp : Int64) :
    let r := armSetupIdxDispAddrScr scr sa zextIdx scale rb ri sc disp
    PureIns 1 r.1 ∧ isPureAddrExpr r.2.1 = true := by
  dsimp only [armSetupIdxDispAddrScr]
  split
  · exact ⟨PureIns.nil, rfl⟩
  · split
    · exact ⟨PureIns.nil, rfl⟩
    · split
      · split
        · exact ⟨PureIns.nil, rfl⟩
        · refine ⟨PureIns.single ?_, rfl⟩
          cases zextIdx <;> rfl
      · split
        · split
          · exact ⟨PureIns.nil, rfl⟩
          · exact ⟨PureIns.single (armAddSubImmI?_pure ‹_›), rfl⟩
        · exact ⟨PureIns.nil, rfl⟩

theorem armSetupAddrScr2_pure (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg))
    (scale : Nat) (a : AddrArg Reg) :
    let r := armSetupAddrScr2 scr sa scale a
    PureIns 3 r.1 ∧ isPureAddrExpr r.2.1 = true := by
  cases a with
  | imm addr => exact ⟨(armMovImmScr_pure scr .X16 addr).mono (by omega), rfl⟩
  | baseDisp r disp =>
    cases r with
    | reg rb =>
      dsimp only [armSetupAddrScr2]
      split
      · exact ⟨PureIns.nil, rfl⟩
      · split
        · exact ⟨PureIns.nil, rfl⟩
        · exact ⟨(armMovImmScr_pure scr .X16 disp.toBitVec).mono (by omega), rfl⟩
    | SP =>
      dsimp only [armSetupAddrScr2]
      refine ⟨?_, rfl⟩
      split
      · exact (PureIns.single rfl).mono (by omega)
      · split
        · exact (PureIns.single rfl).mono (by omega)
        · exact ((armMovImmI_pure .X16 disp.toBitVec).append (PureIns.single rfl)).mono (by omega)
  | baseIdxDisp r1 r2 sc disp =>
    cases r1 with
    | SP => exact ⟨PureIns.nil, rfl⟩
    | reg rb =>
      cases r2 with
      | SP => exact ⟨PureIns.nil, rfl⟩
      | reg ri =>
        have h := armSetupIdxDispAddrScr_pure scr sa false scale rb ri sc disp
        exact ⟨h.1.mono (by omega), h.2⟩

theorem armSetupAddrZextScr2_pure {scr : List (Reg × BitVec 64)}
    {sa : Option (ScrAddr Reg)} {scale : Nat} {base idx : Reg} {sc : AddrScale} {disp : Int64}
    {setup : List Instr} {addr : AddrExpr} {scr' : List (Reg × BitVec 64)}
    {sa' : Option (ScrAddr Reg)}
    (h : armSetupAddrZextScr2 scr sa scale base idx sc disp = some (setup, addr, scr', sa')) :
    PureIns 1 setup ∧ isPureAddrExpr addr = true := by
  cases base with
  | SP => cases idx <;> cases h
  | reg rb =>
    cases idx with
    | SP => cases h
    | reg ri =>
      dsimp only [armSetupAddrZextScr2] at h
      by_cases hv : armAddrIdxValid scale sc disp = true
      · simp only [hv, ↓reduceIte, Option.some.injEq] at h
        have hr := armSetupIdxDispAddrScr_pure scr sa true scale rb ri sc disp
        have h1 : (armSetupIdxDispAddrScr scr sa true scale rb ri sc disp).1 = setup :=
          congrArg Prod.fst h
        have h2 : (armSetupIdxDispAddrScr scr sa true scale rb ri sc disp).2.1 = addr :=
          congrArg (fun x => x.2.1) h
        rw [← h1, ← h2]; exact hr
      · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem armLoadDirI_pure {t : Ty} {d : XReg} {addr : AddrExpr} {ins : Instr}
    (ha : isPureAddrExpr addr = true) (h : armLoadDirI t d addr = some ins) :
    isPureInstr ins = true := by
  cases t with
  | bool => cases h; exact ha
  | bits w =>
    dsimp only [armLoadDirI] at h
    split at h <;> cases h <;> simp [isPureInstr, isPureOp, isPureAddrOrLit, ha]
  | _ => cases h

theorem armStoreDirI_pure {t : Ty} {s : XRegOrXzr} {addr : AddrExpr} {ins : Instr}
    (ha : isPureAddrExpr addr = true) (h : armStoreDirI t s addr = some ins) :
    isPureInstr ins = true := by
  cases t with
  | bool => cases h; exact ha
  | bits w =>
    dsimp only [armStoreDirI] at h
    split at h <;> cases h <;> simp [isPureInstr, isPureOp, ha]
  | _ => cases h

private theorem armLoadSextDirI_pure {m : Nat} {d : XReg} {addr : AddrExpr} {ins : Instr}
    (ha : isPureAddrExpr addr = true) (h : armLoadSextDirI m d addr = some ins) :
    isPureInstr ins = true := by
  dsimp only [armLoadSextDirI] at h
  split at h <;> cases h <;> simp [isPureInstr, isPureOp, isPureAddrOrLit, ha]

private theorem armStoreValInScr_pure {scr : List (Reg × BitVec 64)} {t : Ty}
    {pa : PArg Reg Empty ArmCond t} {is : List Instr} {rx : XRegOrXzr}
    {scr' : List (Reg × BitVec 64)} (h : armStoreValInScr scr t pa = some (is, rx, scr')) :
    PureIns 2 is := by
  cases t with
  | bool =>
    cases pa with
    | vec v => exact v.elim
    | gpr r =>
      cases r with
      | reg _ => cases h; exact PureIns.nil
      | SP => cases h; exact (PureIns.single rfl).mono (by omega)
    | imm b =>
      cases b with
      | false => cases h; exact PureIns.nil
      | true => cases h; exact armMovImmScr_pure scr .X17 1#64
    | flag c => cases h; exact (PureIns.single rfl).mono (by omega)
  | bits n =>
    cases pa with
    | vec v => exact v.elim
    | gpr r =>
      cases r with
      | reg _ => cases h; exact PureIns.nil
      | SP => cases h; exact (PureIns.single rfl).mono (by omega)
    | imm c =>
      dsimp only [armStoreValInScr] at h
      by_cases hz : (c == 0#n) = true
      · simp only [hz, ↓reduceIte, Option.some.injEq] at h; cases h; exact PureIns.nil
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        cases h; exact armMovImmScr_pure scr .X17 (c.setWidth 64)
  | _ => cases h

/-! ## 3. `FrameIsa` `PureB` & `NonPair` -/

private theorem armStSpXRegIns_pure (r : XReg) (o : Nat) : PureIns 2 (armStSpXRegIns r o) := by
  dsimp only [armStSpXRegIns]
  split
  · exact (PureIns.single rfl).mono (by omega)
  · exact PureIns.two rfl rfl

private theorem armLdSpXRegIns_pure (r : XReg) (o : Nat) : PureIns 2 (armLdSpXRegIns r o) := by
  dsimp only [armLdSpXRegIns]
  split
  · exact (PureIns.single rfl).mono (by omega)
  · exact PureIns.two rfl rfl

theorem armPrologue_pureB (ns : Nat) : PureB (armFrame.prologue ns).1 := by
  refine PureIns.emitClean (n := 4) ?_ (by decide)
  dsimp only [armFrame, armPrologue, armPrologueIns, armSubSpIns]
  refine PureIns.append ?_ (armStSpXRegIns_pure .X30 (8 * ns))
  split
  · exact (PureIns.single rfl).mono (by omega)
  · exact PureIns.two rfl rfl

theorem armEpilogue_pureB (ns : Nat) : PureB (armFrame.epilogue ns).1 := by
  refine PureIns.emitClean (n := 4) ?_ (by decide)
  dsimp only [armFrame, armEpilogue, armEpilogueIns, armAddSpIns]
  split
  · exact PureIns.mono (n := 4) (by omega)
      ((armLdSpXRegIns_pure .X30 (8 * ns)).append (PureIns.single rfl))
  · exact (armLdSpXRegIns_pure .X30 (8 * ns)).append (PureIns.two rfl rfl)

private theorem armSlotStIns_pure (i : Nat) (r : Reg) : PureIns 3 (armSlotStIns i r) := by
  cases r with
  | reg x => exact (armStSpXRegIns_pure x (8 * i)).mono (by omega)
  | SP => exact (PureIns.single rfl).append (armStSpXRegIns_pure .X17 (8 * i))

private theorem armSlotLdIns_pure (r : Reg) (i : Nat) : PureIns 3 (armSlotLdIns r i) := by
  cases r with
  | reg x => exact (armLdSpXRegIns_pure x (8 * i)).mono (by omega)
  | SP => exact (armLdSpXRegIns_pure .X17 (8 * i)).append (PureIns.single rfl)

theorem armSlotSt_pureB (i : Nat) (r : Reg) : PureB (armFrame.slotSt i r) :=
  (armSlotStIns_pure i r).emitClean (by decide)

theorem armSlotLd_pureB (rd : Reg) (i : Nat) : PureB (armFrame.slotLd rd i) :=
  (armSlotLdIns_pure rd i).emitClean (by decide)

theorem armCanonAbi_pureB (t : Ty) (r : Reg) : PureB (armFrame.canonAbi t r).1 := by
  have hx : ∀ x, PureIns 1 (armCanonAbiXRegIns t x) := fun x => by
    cases t with
    | bool => exact PureIns.single rfl
    | bits n =>
      dsimp only [armCanonAbiXRegIns]
      split
      · exact PureIns.single rfl
      · split
        · exact PureIns.single rfl
        · split <;> first | exact PureIns.single rfl | exact PureIns.nil
    | _ => exact PureIns.nil
  refine PureIns.emitClean (n := 3) ?_ (by decide)
  cases r with
  | reg x => exact (hx x).mono (by omega)
  | SP =>
    dsimp only [armCanonAbiIns]
    cases t with
    | bool => exact (PureIns.single rfl).append ((hx .X16).append (PureIns.single rfl))
    | bits n =>
      by_cases hn : (n == 8 || n == 16 || n == 32) = true
      · simp only [hn, ↓reduceIte]
        exact (PureIns.single rfl).append ((hx .X16).append (PureIns.single rfl))
      · simp only [hn, Bool.false_eq_true, ↓reduceIte]; exact PureIns.nil
    | _ => exact PureIns.nil

private theorem armSaveRegsIns_pure :
    ∀ (rs : List Reg) (i : Nat), PureIns (3 * rs.length) (armSaveRegsIns i rs)
  | [], _ => PureIns.nil
  | [r], i => (armSlotStIns_pure i r).mono (by simp)
  | .reg r1 :: .reg r2 :: rs, i => by
    have hp : PureIns 4 (armStpSpXRegIns r1 r2 (8 * i)) := by
      dsimp only [armStpSpXRegIns]
      split
      · exact (PureIns.single rfl).mono (by omega)
      · exact (armStSpXRegIns_pure r1 (8 * i)).append (armStSpXRegIns_pure r2 (8 * i + 8))
    exact (hp.append (armSaveRegsIns_pure rs (i + 2))).mono (by simp; omega)
  | .SP :: .reg r2 :: rs, i =>
    ((armSlotStIns_pure i .SP).append (armSaveRegsIns_pure (.reg r2 :: rs) (i + 1))).mono
      (by simp; omega)
  | .SP :: .SP :: rs, i =>
    ((armSlotStIns_pure i .SP).append (armSaveRegsIns_pure (.SP :: rs) (i + 1))).mono
      (by simp; omega)
  | .reg r1 :: .SP :: rs, i =>
    ((armSlotStIns_pure i (.reg r1)).append (armSaveRegsIns_pure (.SP :: rs) (i + 1))).mono
      (by simp; omega)
termination_by rs _ => rs.length

private theorem armRestoreRegsIns_pure :
    ∀ (rs : List Reg) (i : Nat), PureIns (3 * rs.length) (armRestoreRegsIns i rs)
  | [], _ => PureIns.nil
  | [r], i => (armSlotLdIns_pure r i).mono (by simp)
  | .reg r1 :: .reg r2 :: rs, i => by
    have hp : PureIns 4 (armLdpSpXRegIns r1 r2 (8 * i)) := by
      dsimp only [armLdpSpXRegIns]
      split
      · exact (PureIns.single rfl).mono (by omega)
      · exact (armLdSpXRegIns_pure r1 (8 * i)).append (armLdSpXRegIns_pure r2 (8 * i + 8))
    exact (hp.append (armRestoreRegsIns_pure rs (i + 2))).mono (by simp; omega)
  | .SP :: .reg r2 :: rs, i =>
    ((armSlotLdIns_pure .SP i).append (armRestoreRegsIns_pure (.reg r2 :: rs) (i + 1))).mono
      (by simp; omega)
  | .SP :: .SP :: rs, i =>
    ((armSlotLdIns_pure .SP i).append (armRestoreRegsIns_pure (.SP :: rs) (i + 1))).mono
      (by simp; omega)
  | .reg r1 :: .SP :: rs, i =>
    ((armSlotLdIns_pure (.reg r1) i).append (armRestoreRegsIns_pure (.SP :: rs) (i + 1))).mono
      (by simp; omega)
termination_by rs _ => rs.length

theorem armSaveRegs_pureB {i : Nat} {rs : List Reg} (h : 8 * i + 8 * rs.length ≤ 2 ^ 64) :
    PureB (armSaveRegs i rs) :=
  (armSaveRegsIns_pure rs i).emitClean (by omega)

private theorem nodup_subset_length_le {α : Type} [DecidableEq α] (xs ys : List α)
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    have hmem := hsub x List.mem_cons_self
    have hlen : (ys.erase x).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hmem]
      have := List.length_pos_iff.mpr (List.ne_nil_of_mem hmem); omega
    have hrest := ih (ys.erase x) hnd.2 fun z hz =>
      (List.mem_erase_of_ne (fun e => hnd.1 (by subst e; exact hz))).mpr
        (hsub z (List.mem_cons_of_mem _ hz))
    simp; omega

theorem armRestoreRegs_pureB {i : Nat} {rs : List Reg}
    (hnd : rs.Nodup) (hsub : ∀ r ∈ rs, r ∈ armFrame.calleeSaved) :
    PureB (armRestoreRegs i rs) := by
  have hle := nodup_subset_length_le rs armFrame.calleeSaved hnd hsub
  have hlen : armFrame.calleeSaved.length = 11 := rfl
  exact (armRestoreRegsIns_pure rs i).emitClean (by omega)

theorem armEnterFn_pureB {nslots : Nat} {saved : List Reg}
    (hnd : saved.Nodup) (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) :
    PureB (armEnterFn nslots saved).1 := by
  have hle := nodup_subset_length_le saved armFrame.calleeSaved hnd hsub
  have hlen : armFrame.calleeSaved.length = 11 := rfl
  refine PureIns.emitClean (n := 4 + 3 * saved.length) ?_ (by omega)
  dsimp only [armEnterFnIns]
  refine PureIns.append ?_ (armSaveRegsIns_pure saved nslots)
  dsimp only [armPrologueIns, armSubSpIns]
  refine PureIns.append ?_ (armStSpXRegIns_pure .X30 (8 * (nslots + saved.length)))
  split
  · exact (PureIns.single rfl).mono (by omega)
  · exact PureIns.two rfl rfl

theorem armLeaveFn_pureB {nslots : Nat} {saved : List Reg}
    (hnd : saved.Nodup) (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) :
    PureB (armLeaveFn nslots saved).1 := by
  have hle := nodup_subset_length_le saved armFrame.calleeSaved hnd hsub
  have hlen : armFrame.calleeSaved.length = 11 := rfl
  refine PureIns.emitClean (n := 3 * saved.length + 4) ?_ (by omega)
  dsimp only [armLeaveFnIns]
  refine PureIns.append (armRestoreRegsIns_pure saved nslots) ?_
  dsimp only [armEpilogueIns, armAddSpIns]
  split
  · exact PureIns.mono (n := 4) (by omega)
      ((armLdSpXRegIns_pure .X30 (8 * (nslots + saved.length))).append (PureIns.single rfl))
  · exact (armLdSpXRegIns_pure .X30 (8 * (nslots + saved.length))).append (PureIns.two rfl rfl)

theorem armCall_nonpair (sym : Sym) : NonPair (armFrame.call sym) :=
  ⟨by simp [emitClean], fun _ h => by simp [emitClean] at h; subst h; rfl⟩

theorem armExitJmp_nonpair (sym : Sym) : NonPair (armFrame.exitJmp sym) :=
  ⟨by simp [emitClean], fun _ h => by simp [emitClean] at h; subst h; rfl⟩

theorem armRet_nonpair : NonPair armFrame.ret :=
  ⟨by simp [emitClean], fun _ h => by simp [emitClean] at h; subst h; rfl⟩

/-! ## 4. `GprIsa` & `GprTargetExt` `PureB` and `NonPair` -/

theorem armClearFlags_pureB : PureB armClearFlags :=
  (PureIns.single rfl).emitClean (by decide)

theorem armMov_pureB (rd rs : Reg) : PureB (armMov rd rs) := by
  refine PureIns.emitClean (n := 1) ?_ (by decide)
  cases rd <;> cases rs <;> exact PureIns.single rfl

theorem armMovi_pureB (rd : Reg) (c : BitVec 64) : PureB (armMovi rd c) := by
  refine PureIns.emitClean (n := 3) ?_ (by decide)
  cases rd with
  | reg d => exact (armMovImmI_pure d c).mono (by omega)
  | SP => exact (armMovImmI_pure .X16 c).append (PureIns.single rfl)

theorem armSetcc_pureB (rd : Reg) (c : ArmCond) : PureB (armSetcc rd c) := by
  refine PureIns.emitClean (n := 2) ?_ (by decide)
  cases rd with
  | reg d => exact (PureIns.single rfl).mono (by omega)
  | SP => exact PureIns.two rfl rfl

private theorem armLoadSextTailIns_pure {k m : Nat} {rd : Reg} {setup : List Instr}
    {addr : AddrExpr} {ci : List Instr} {cl : FlagMask} (ha : isPureAddrExpr addr = true)
    (hs : PureIns k setup)
    (h : armLoadSextTailIns m rd setup addr = some (ci, cl)) : PureIns (k + 2) ci := by
  cases rd with
  | reg d =>
    dsimp only [armLoadSextTailIns] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨dir, hd, hsome⟩
    cases hsome; exact (hs.append (PureIns.single (armLoadSextDirI_pure ha hd))).mono (by omega)
  | SP =>
    dsimp only [armLoadSextTailIns] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨dir, hd, hsome⟩
    cases hsome
    exact hs.append (PureIns.two (armLoadSextDirI_pure ha hd) rfl)

private theorem armLoadTailIns_pure {k : Nat} {t : Ty} {rd : Reg} {setup : List Instr}
    {addr : AddrExpr} {ci : List Instr} {cl : FlagMask} (ha : isPureAddrExpr addr = true)
    (hs : PureIns k setup) (h : armLoadTailIns t rd setup addr = some (ci, cl)) :
    PureIns (k + 2) ci := by
  cases rd with
  | reg d =>
    dsimp only [armLoadTailIns] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨dir, hd, hsome⟩
    cases hsome; exact (hs.append (PureIns.single (armLoadDirI_pure ha hd))).mono (by omega)
  | SP =>
    dsimp only [armLoadTailIns] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨dir, hd, hsome⟩
    cases hsome
    exact hs.append (PureIns.two (armLoadDirI_pure ha hd) rfl)

private theorem armLoadSextAddrScrIns_pure {scr : List (Reg × BitVec 64)}
    {sa : Option (ScrAddr Reg)} {m n : Nat} {rd : Reg} {a : AddrArg Reg}
    {ci : List Instr} {cl : FlagMask}
    {s' : List (Reg × BitVec 64)} {sa' : Option (ScrAddr Reg)}
    (h : armLoadSextAddrScrIns scr sa m n rd a = some (ci, cl, s', sa')) : PureIns 5 ci := by
  dsimp only [armLoadSextAddrScrIns] at h
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨scale, _, h⟩
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ci', cl'⟩, htail, hsome⟩
  cases hsome
  have hsa := armSetupAddrScr2_pure scr sa scale a
  exact armLoadSextTailIns_pure hsa.2 hsa.1 htail

theorem armLoadSextAddrScr_pureB {scr sa m n rd a c cl s' sa'}
    (h : armLoadSextAddrScr scr sa m n rd a = some (c, cl, s', sa')) : PureB c := by
  dsimp only [armLoadSextAddrScr] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl', s'', sa''⟩, h1, h2⟩
  cases h2; exact (armLoadSextAddrScrIns_pure h1).emitClean (by decide)

theorem armLoadSext_pureB {m n rd a c cl}
    (h : armLoadSext m n rd a = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h (fun _ _ hm => by
    dsimp only [armLoadSextIns] at hm
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨ci, cl', _, _⟩, h1, h2⟩
    cases h2; exact armLoadSextAddrScrIns_pure h1) (by decide)

private theorem armLoadSextZextIdxAddrScrIns_pure {scr : List (Reg × BitVec 64)}
    {sa : Option (ScrAddr Reg)} {m n : Nat} {rd base idx : Reg} {sc : AddrScale} {disp : Int64}
    {ci : List Instr} {cl : FlagMask} {s' : List (Reg × BitVec 64)} {sa' : Option (ScrAddr Reg)}
    (h : armLoadSextZextIdxAddrScrIns scr sa m n rd base idx sc disp = some (ci, cl, s', sa')) :
    PureIns 3 ci := by
  dsimp only [armLoadSextZextIdxAddrScrIns] at h
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨scale, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨setup, addr, scr1, sa1⟩, hset, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ci', cl'⟩, htail, hsome⟩
  cases hsome
  have hsa := armSetupAddrZextScr2_pure hset
  exact armLoadSextTailIns_pure hsa.2 hsa.1 htail

theorem armLoadSextZextIdxAddrScr_pureB {scr sa m n rd base idx sc disp c cl s' sa'}
    (h : armLoadSextZextIdxAddrScr scr sa m n rd base idx sc disp = some (c, cl, s', sa')) :
    PureB c := by
  dsimp only [armLoadSextZextIdxAddrScr] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl', s'', sa''⟩, h1, h2⟩
  cases h2; exact (armLoadSextZextIdxAddrScrIns_pure h1).emitClean (by decide)

theorem armLoadSextZextIdx_pureB {m n rd base idx sc disp c cl}
    (h : armLoadSextZextIdx m n rd base idx sc disp = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h (fun _ _ hm => by
    dsimp only [armLoadSextZextIdxIns] at hm
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨ci, cl', _, _⟩, h1, h2⟩
    cases h2; exact armLoadSextZextIdxAddrScrIns_pure h1) (by decide)

private theorem armLoadAddrScrIns_pure {scr sa t rd a ci cl s' sa'}
    (h : armLoadAddrScrIns scr sa t rd a = some (ci, cl, s', sa')) : PureIns 5 ci := by
  dsimp only [armLoadAddrScrIns] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨scale, _, h⟩
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ci', cl'⟩, htail, hsome⟩
  cases hsome
  have hsa := armSetupAddrScr2_pure scr sa scale a
  exact armLoadTailIns_pure hsa.2 hsa.1 htail

theorem armLoadAddrScr_pureB {scr sa t rd a c cl s' sa'}
    (h : armLoadAddrScr scr sa t rd a = some (c, cl, s', sa')) : PureB c := by
  dsimp only [armLoadAddrScr] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl', s'', sa''⟩, h1, h2⟩
  cases h2; exact (armLoadAddrScrIns_pure h1).emitClean (by decide)

theorem armLoadScr_pureB {scr t rd a c cl s'}
    (h : armLoadScr scr t rd a = some (c, cl, s')) : PureB c := by
  dsimp only [armLoadScr, armLoadScrIns] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl', s''⟩, hm, h2⟩
  rcases Option.map_eq_some_iff.mp hm with ⟨⟨ci', cl'', s''', sa'''⟩, h1, h3⟩
  cases h2; cases h3; exact (armLoadAddrScrIns_pure h1).emitClean (by decide)

theorem armLoad_pureB {t rd a c cl} (h : armLoad t rd a = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h (fun _ _ hm => by
    dsimp only [armLoadIns] at hm
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨ci, cl', _, _⟩, h1, h2⟩
    cases h2; exact armLoadAddrScrIns_pure h1) (by decide)

private theorem armLoadZextIdxAddrScrIns_pure {scr sa t rd base idx sc disp ci cl s' sa'}
    (h : armLoadZextIdxAddrScrIns scr sa t rd base idx sc disp = some (ci, cl, s', sa')) :
    PureIns 3 ci := by
  dsimp only [armLoadZextIdxAddrScrIns] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨scale, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨setup, addr, scr1, sa1⟩, hset, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ci', cl'⟩, htail, hsome⟩
  cases hsome
  have hsa := armSetupAddrZextScr2_pure hset
  exact armLoadTailIns_pure hsa.2 hsa.1 htail

theorem armLoadZextIdxAddrScr_pureB {scr sa t rd base idx sc disp c cl s' sa'}
    (h : armLoadZextIdxAddrScr scr sa t rd base idx sc disp = some (c, cl, s', sa')) : PureB c := by
  dsimp only [armLoadZextIdxAddrScr] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl', s'', sa''⟩, h1, h2⟩
  cases h2; exact (armLoadZextIdxAddrScrIns_pure h1).emitClean (by decide)

theorem armLoadZextIdxScr_pureB {scr t rd base idx sc disp c cl s'}
    (h : armLoadZextIdxScr scr t rd base idx sc disp = some (c, cl, s')) : PureB c := by
  dsimp only [armLoadZextIdxScr, armLoadZextIdxScrIns] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl', s''⟩, hm, h2⟩
  rcases Option.map_eq_some_iff.mp hm with ⟨⟨ci', cl'', s''', sa'''⟩, h1, h3⟩
  cases h2; cases h3; exact (armLoadZextIdxAddrScrIns_pure h1).emitClean (by decide)

theorem armLoadZextIdx_pureB {t rd base idx sc disp c cl}
    (h : armLoadZextIdx t rd base idx sc disp = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h (fun _ _ hm => by
    dsimp only [armLoadZextIdxIns] at hm
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨ci, cl', _, _⟩, h1, h2⟩
    cases h2; exact armLoadZextIdxAddrScrIns_pure h1) (by decide)

private theorem armStoreAddrScrIns_pure {scr sa t pa a ci cl s' sa'}
    (h : armStoreAddrScrIns scr sa t pa a = some (ci, cl, s', sa')) : PureIns 6 ci := by
  dsimp only [armStoreAddrScrIns] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨scale, _, h⟩
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨vs, rx, scr1⟩, hval, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨dir, hd, hsome⟩
  cases hsome
  have hv := armStoreValInScr_pure hval
  have ha := armSetupAddrScr2_pure scr1 sa scale a
  exact ((hv.append ha.1).append (PureIns.single (armStoreDirI_pure ha.2 hd))).mono (by omega)

theorem armStoreAddrScr_pureB {scr sa t pa a c cl s' sa'}
    (h : armStoreAddrScr scr sa t pa a = some (c, cl, s', sa')) : PureB c := by
  dsimp only [armStoreAddrScr] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl', s'', sa''⟩, h1, h2⟩
  cases h2; exact (armStoreAddrScrIns_pure h1).emitClean (by decide)

theorem armStoreScr_pureB {scr t pa a c cl s'}
    (h : armStoreScr scr t pa a = some (c, cl, s')) : PureB c := by
  dsimp only [armStoreScr, armStoreScrIns] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl', s''⟩, hm, h2⟩
  rcases Option.map_eq_some_iff.mp hm with ⟨⟨ci', cl'', s''', sa'''⟩, h1, h3⟩
  cases h2; cases h3; exact (armStoreAddrScrIns_pure h1).emitClean (by decide)

theorem armStore_pureB {t pa a c cl} (h : armStore t pa a = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h (fun _ _ hm => by
    dsimp only [armStoreIns] at hm
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨ci, cl', _, _⟩, h1, h2⟩
    cases h2; exact armStoreAddrScrIns_pure h1) (by decide)

private theorem armStoreZextIdxAddrScrIns_pure {scr sa t pa base idx sc disp ci cl s' sa'}
    (h : armStoreZextIdxAddrScrIns scr sa t pa base idx sc disp = some (ci, cl, s', sa')) :
    PureIns 4 ci := by
  dsimp only [armStoreZextIdxAddrScrIns] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨scale, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨setup, addr, scr1, sa1⟩, hset, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨vs, rx, scr2⟩, hval, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨dir, hd, hsome⟩
  cases hsome
  have ha := armSetupAddrZextScr2_pure hset
  have hv := armStoreValInScr_pure hval
  exact ((hv.append ha.1).append (PureIns.single (armStoreDirI_pure ha.2 hd))).mono (by omega)

theorem armStoreZextIdxAddrScr_pureB {scr sa t pa base idx sc disp c cl s' sa'}
    (h : armStoreZextIdxAddrScr scr sa t pa base idx sc disp = some (c, cl, s', sa')) :
    PureB c := by
  dsimp only [armStoreZextIdxAddrScr] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl', s'', sa''⟩, h1, h2⟩
  cases h2; exact (armStoreZextIdxAddrScrIns_pure h1).emitClean (by decide)

theorem armStoreZextIdxScr_pureB {scr t pa base idx sc disp c cl s'}
    (h : armStoreZextIdxScr scr t pa base idx sc disp = some (c, cl, s')) : PureB c := by
  dsimp only [armStoreZextIdxScr, armStoreZextIdxScrIns] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl', s''⟩, hm, h2⟩
  rcases Option.map_eq_some_iff.mp hm with ⟨⟨ci', cl'', s''', sa'''⟩, h1, h3⟩
  cases h2; cases h3; exact (armStoreZextIdxAddrScrIns_pure h1).emitClean (by decide)

theorem armStoreZextIdx_pureB {t pa base idx sc disp c cl}
    (h : armStoreZextIdx t pa base idx sc disp = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h (fun _ _ hm => by
    dsimp only [armStoreZextIdxIns] at hm
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨ci, cl', _, _⟩, h1, h2⟩
    cases h2; exact armStoreZextIdxAddrScrIns_pure h1) (by decide)

/-! ### Helper Bounds for Arithmetic, Logic, Shift, Compare, Select, and LEA -/

private theorem PureIns.pad {m : Nat} (n : Nat) {is : List Instr}
    (h : PureIns m is) (hmn : m ≤ n := by omega) : PureIns n is :=
  PureIns.mono hmn h

theorem armBinDirI_pure (k : ArmBinK) (w : RegWidth) (d ra rb : XReg) :
    isPureInstr (armBinDirI k w d ra rb) = true := by
  cases k <;> rfl

theorem armLogicImmDirI_pure {k : ArmBinK} {w : RegWidth} {d ra : XReg} {imm : Int64}
    {ins : Instr} (h : armLogicImmDirI k w d ra imm = some ins) : isPureInstr ins = true := by
  cases k with
  | and | or | xor => cases h; rfl
  | add | sub | mul => cases h

private theorem armMulRegImmScrIns_pure (scr : List (Reg × BitVec 64)) {n : Nat}
    (w : RegWidth) (d r : XReg) (imm : BitVec n) :
    PureIns 3 (armMulRegImmScrIns scr w d r imm).1 := by
  dsimp only [armMulRegImmScrIns]
  split
  · exact PureIns.pad 3 (armMovImmI_pure d 0#64)
  · split
    · exact PureIns.pad 3 (PureIns.single rfl)
    · split
      · split
        · exact PureIns.pad 3 (PureIns.single rfl)
        · exact PureIns.pad 3 (PureIns.single rfl)
      · split
        · exact PureIns.pad 3 (PureIns.single rfl)
        · exact PureIns.append (armMovImmScr_pure scr .X17 (imm.setWidth 64))
            (PureIns.single (armBinDirI_pure .mul w d r .X17))

private theorem armBinFallback_pure {scr : List (Reg × BitVec 64)} {k : ArmBinK}
    {w : RegWidth} {n : Nat} {d : XReg} {pa pb : PArg Reg Empty ArmCond (.bits n)}
    {ci : List Instr} {cl : FlagMask} {scr' : List (Reg × BitVec 64)}
    (h : (do let (ca, ra, scr1) ← armArgInScr scr .X16 pa
             let (cb, rb, scr2) ← armArgInScr scr1 .X17 pb
             some (ca ++ cb ++ [armBinDirI k w d ra rb], maskNone, scr2)) =
         some (ci, cl, scr')) : PureIns 5 ci := by
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra, scr1⟩, h1, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb, rb, scr2⟩, h2, hsome⟩
  cases hsome
  exact ((armArgInScr_pure h1).append (armArgInScr_pure h2)).append
    (PureIns.single (armBinDirI_pure k w d ra rb))

private theorem armBinArg1Imm_pure {scr : List (Reg × BitVec 64)} {k : ArmBinK}
    {w : RegWidth} {n : Nat} {d ra : XReg} {tmp : XReg} {p : PArg Reg Empty ArmCond (.bits n)}
    {ci : List Instr} {cl : FlagMask} {scr' : List (Reg × BitVec 64)}
    (h : (do let (cb', rb, scr') ← armArgInScr scr tmp p
             some (cb' ++ [armBinDirI k w d ra rb], maskNone, scr')) = some (ci, cl, scr')) :
    PureIns 5 ci := by
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cb', rb, scr''⟩, h1, h2⟩
  cases h2
  exact PureIns.pad 5 ((armArgInScr_pure h1).append (PureIns.single (armBinDirI_pure k w d ra rb)))

private theorem armBinArg2Imm_pure {scr : List (Reg × BitVec 64)} {k : ArmBinK}
    {w : RegWidth} {n : Nat} {d rb : XReg} {tmp : XReg} {p : PArg Reg Empty ArmCond (.bits n)}
    {ci : List Instr} {cl : FlagMask} {scr' : List (Reg × BitVec 64)}
    (h : (do let (ca', ra, scr') ← armArgInScr scr tmp p
             some (ca' ++ [armBinDirI k w d ra rb], maskNone, scr')) = some (ci, cl, scr')) :
    PureIns 5 ci := by
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca', ra, scr''⟩, h1, h2⟩
  cases h2
  exact PureIns.pad 5 ((armArgInScr_pure h1).append (PureIns.single (armBinDirI_pure k w d ra rb)))

private theorem armBinLogicImmR_pure {scr : List (Reg × BitVec 64)} {k : ArmBinK}
    {w : RegWidth} {n : Nat} {d ra : XReg} {cb : BitVec n}
    {ci : List Instr} {cl : FlagMask} {scr' : List (Reg × BitVec 64)}
    (h : (let c64 := cb.setWidth 64
          if armIsValidLogicalImm w c64 then do
            let dir ← armLogicImmDirI k w d ra (Int64.ofBitVec c64)
            some ([dir], maskNone, scr)
          else if (n == 8 || n == 16) && armIsValidLogicalImm .W32 (cb.signExtend 64) then do
            let dir ← armLogicImmDirI k .W32 d ra (Int64.ofBitVec (cb.signExtend 64))
            some ([dir], maskNone, scr)
          else do
            let (cb', rb, scr') ← armArgInScr scr .X17 (.imm cb)
            some (cb' ++ [armBinDirI k w d ra rb], maskNone, scr')) = some (ci, cl, scr')) :
    PureIns 5 ci := by
  dsimp only at h
  split at h
  · rcases Option.bind_eq_some_iff.mp h with ⟨dir, hd, hs⟩; cases hs
    exact PureIns.pad 5 (PureIns.single (armLogicImmDirI_pure hd))
  · split at h
    · rcases Option.bind_eq_some_iff.mp h with ⟨dir, hd, hs⟩; cases hs
      exact PureIns.pad 5 (PureIns.single (armLogicImmDirI_pure hd))
    · exact armBinArg1Imm_pure h

private theorem armBinLogicImmL_pure {scr : List (Reg × BitVec 64)} {k : ArmBinK}
    {w : RegWidth} {n : Nat} {d rb : XReg} {ca : BitVec n}
    {ci : List Instr} {cl : FlagMask} {scr' : List (Reg × BitVec 64)}
    (h : (let c64 := ca.setWidth 64
          if armIsValidLogicalImm w c64 then do
            let dir ← armLogicImmDirI k w d rb (Int64.ofBitVec c64)
            some ([dir], maskNone, scr)
          else if (n == 8 || n == 16) && armIsValidLogicalImm .W32 (ca.signExtend 64) then do
            let dir ← armLogicImmDirI k .W32 d rb (Int64.ofBitVec (ca.signExtend 64))
            some ([dir], maskNone, scr)
          else do
            let (ca', ra, scr') ← armArgInScr scr .X16 (.imm ca)
            some (ca' ++ [armBinDirI k w d ra rb], maskNone, scr')) = some (ci, cl, scr')) :
    PureIns 5 ci := by
  dsimp only at h
  split at h
  · rcases Option.bind_eq_some_iff.mp h with ⟨dir, hd, hs⟩; cases hs
    exact PureIns.pad 5 (PureIns.single (armLogicImmDirI_pure hd))
  · split at h
    · rcases Option.bind_eq_some_iff.mp h with ⟨dir, hd, hs⟩; cases hs
      exact PureIns.pad 5 (PureIns.single (armLogicImmDirI_pure hd))
    · exact armBinArg2Imm_pure h

private theorem armBinAddSubImmR_pure {scr : List (Reg × BitVec 64)} {isSub : Bool} {k : ArmBinK}
    {w : RegWidth} {n : Nat} {d ra tmp : XReg} {cb : BitVec n}
    {p : PArg Reg Empty ArmCond (.bits n)}
    {ci : List Instr} {cl : FlagMask} {scr' : List (Reg × BitVec 64)}
    (h : (match armAddSubImmI? isSub w d ra cb with
          | some dir => some ([dir], maskNone, scr)
          | none => do
            let (cb', rb, scr') ← armArgInScr scr tmp p
            some (cb' ++ [armBinDirI k w d ra rb], maskNone, scr')) = some (ci, cl, scr')) :
    PureIns 5 ci := by
  cases hm : armAddSubImmI? isSub w d ra cb with
  | some dir =>
    rw [hm] at h; cases h; exact PureIns.pad 5 (PureIns.single (armAddSubImmI?_pure hm))
  | none => rw [hm] at h; exact armBinArg1Imm_pure h

private theorem armBinAddSubImmL_pure {scr : List (Reg × BitVec 64)} {isSub : Bool} {k : ArmBinK}
    {w : RegWidth} {n : Nat} {d rb tmp : XReg} {ca : BitVec n}
    {p : PArg Reg Empty ArmCond (.bits n)}
    {ci : List Instr} {cl : FlagMask} {scr' : List (Reg × BitVec 64)}
    (h : (match armAddSubImmI? isSub w d rb ca with
          | some dir => some ([dir], maskNone, scr)
          | none => do
            let (ca', ra, scr') ← armArgInScr scr tmp p
            some (ca' ++ [armBinDirI k w d ra rb], maskNone, scr')) = some (ci, cl, scr')) :
    PureIns 5 ci := by
  cases hm : armAddSubImmI? isSub w d rb ca with
  | some dir =>
    rw [hm] at h; cases h; exact PureIns.pad 5 (PureIns.single (armAddSubImmI?_pure hm))
  | none => rw [hm] at h; exact armBinArg2Imm_pure h

private theorem armBinSubZeroL_pure {scr : List (Reg × BitVec 64)} {w : RegWidth} {n : Nat}
    {d rb : XReg} {ca : BitVec n}
    {ci : List Instr} {cl : FlagMask} {scr' : List (Reg × BitVec 64)}
    (h : (if ca == 0#n then
            some ([armIselInsI (.SUB_s (zr d w) (xzr w) (sh rb))], maskNone, scr)
          else if ca == ~~~0#n then
            some ([armIselInsI (.ORN_s (zr d w) (xzr w) (sh rb))], maskNone, scr)
          else do
            let (ca', ra, scr') ← armArgInScr scr .X16 (.imm ca)
            some (ca' ++ [armBinDirI .sub w d ra rb], maskNone, scr')) = some (ci, cl, scr')) :
    PureIns 5 ci := by
  split at h
  · cases h; exact PureIns.pad 5 (PureIns.single rfl)
  · split at h
    · cases h; exact PureIns.pad 5 (PureIns.single rfl)
    · exact armBinArg2Imm_pure h

theorem armBinOpScrIns_pure {scr : List (Reg × BitVec 64)} {k : ArmBinK} {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {d : XReg}
    {ci : List Instr} {cl : FlagMask} {scr' : List (Reg × BitVec 64)}
    (h : armBinOpScrIns scr k n pa pb d = some (ci, cl, scr')) : PureIns 5 ci := by
  dsimp only [armBinOpScrIns] at h
  split at h
  · cases h
  · cases k <;> cases pa <;> cases pb <;> try exact ‹Empty›.elim
    all_goals try cases ‹Reg›
    all_goals try cases ‹Reg›
    all_goals try exact armBinFallback_pure h
    all_goals
      first
      | exact armBinLogicImmR_pure h
      | exact armBinLogicImmL_pure h
      | exact armBinAddSubImmR_pure h
      | exact armBinAddSubImmL_pure h
      | exact armBinSubZeroL_pure h
      | (cases h; exact PureIns.pad 5 (armMulRegImmScrIns_pure _ _ _ _ _))

theorem NonPair.of_emitClean {is : List Instr} (hne : is ≠ [])
    (hnp : ∀ i ∈ is, pairCand? (.instr i) = none) : NonPair (emitClean is) := by
  refine ⟨?_, fun d hd => ?_⟩
  · simp [emitClean, hne]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (by simpa [emitClean] using hd)
    exact hnp i hi

theorem NonPair.of_emitCleanPair {α : Type} {f : Option (List Instr × α)}
    {c : List Directive} {cl : α} (h : emitCleanPair f = some (c, cl))
    (hf : ∀ ci cl', f = some (ci, cl') → ci ≠ [] ∧ ∀ i ∈ ci, pairCand? (.instr i) = none) :
    NonPair c := by
  dsimp only [emitCleanPair] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl'⟩, h1, h2⟩
  cases h2
  have ⟨hne, hnp⟩ := hf ci cl' h1
  exact NonPair.of_emitClean hne hnp

private theorem armMovImmI_noPair (d : XReg) (c : BitVec 64) :
    ∀ i ∈ armMovImmI d c, pairCand? (.instr i) = none := by
  dsimp only [armMovImmI]
  repeat (first
    | (split; · intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl)
    | (intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl))

private theorem armArgInIns_noPair {n : Nat} {tmp : XReg}
    {pa : PArg Reg Empty ArmCond (.bits n)} {is : List Instr} {x : XReg}
    (h : armArgInIns tmp pa = some (is, x)) : ∀ i ∈ is, pairCand? (.instr i) = none := by
  dsimp only [armArgInIns, armArgInScr] at h
  cases pa with
  | vec v => exact v.elim
  | gpr r => cases r with | SP => cases h | reg _ => cases h; intro _ hi; simp at hi
  | imm c =>
    dsimp only [armMovImmScr] at h
    cases h
    exact armMovImmI_noPair tmp (c.setWidth 64)

private theorem pairCand_tbnz (w : RegWidth) (neg : Bool) (rx : XReg) (k : Nat) (l : Sym) :
    pairCand? (.instr (armIselInsI (if neg then .TBNZ (zr rx w) k l else .TBZ (zr rx w) k l))) =
      none := by
  cases neg <;> cases w <;> rfl

theorem armTestJcc_nonpair {neg : Bool} {n : Nat} {ra : Reg} {imm : BitVec n}
    {l : Sym} {out : List Directive} {cl : FlagMask}
    (h : armTestJcc neg n ra imm l = some (out, cl)) : NonPair out := by
  dsimp only [armTestJcc] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl'⟩, h1, h2⟩
  cases h2
  dsimp only [armTestJccIns] at h1
  by_cases hn : (![8, 16, 32, 64].contains n) = true
  · simp only [hn, ↓reduceIte] at h1; cases h1
  · simp only [hn, Bool.false_eq_true, ↓reduceIte] at h1
    cases ra with
    | SP => simp only at h1; cases h1
    | reg rx =>
      cases hs : armSingleBit? n imm with
      | some k =>
        simp only [hs, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, _⟩
        exact NonPair.of_emitClean (by simp) fun i hi => by
          simp at hi; subst hi; exact pairCand_tbnz (armWidthOf n) neg rx k l
      | none =>
        simp only [hs] at h1
        first
        | cases h1
        | (split at h1
           · split at h1 <;> cases h1 <;> exact NonPair.of_emitClean (by simp) fun i hi => by
               try (simp at hi; subst hi; rfl)
               rcases (by simpa using hi : i = _ ∨ i = _) with rfl | rfl <;> rfl
           · cases h1; exact NonPair.of_emitClean (by simp) fun i hi => by
               simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
               rcases hi with hmem | rfl | rfl
               · exact armMovImmI_noPair .X17 (imm.setWidth 64) i hmem
               · rfl
               · rfl)

/-! ### Shift, Ccmp, SelectNeg, MulHi, ZeroExt, TestOp, and BinOpFlags -/

theorem armShiftAlu_pureB {w o rd ra sh amt rb c cl}
    (h : armShiftAlu w o rd ra sh amt rb = some (c, cl)) : PureB c := by
  dsimp only [armShiftAlu, armShiftedAlu?] at h
  rcases Option.map_eq_some_iff.mp h with ⟨ci, h1, h2⟩
  cases h2
  dsimp only [armShiftedAluIns] at h1
  by_cases ha : (!amt.blt w) = true
  · simp only [ha, ↓reduceIte] at h1; cases h1
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h1
    cases hw : armShiftWidth? w with
    | none => simp [hw] at h1
    | some rw =>
      cases ho : armShiftAluOfOpCode? o with
      | none => simp [hw, ho] at h1
      | some op =>
        cases hd : armRegX? rb with
        | none => simp [hw, ho, hd] at h1
        | some d =>
          cases ha' : armRegX? rd with
          | none => simp [hw, ho, hd, ha'] at h1
          | some a =>
            cases hb : armRegX? ra with
            | none => simp [hw, ho, hd, ha', hb] at h1
            | some b =>
              simp only [hw, ho, hd, ha', hb, Option.map_some] at h1
              cases h1
              refine (PureIns.single ?_).emitClean (by decide)
              cases op <;> rfl

theorem armCmpFinish_pure {cmpIns : Instr} {c : ArmCond}
    {pd : PDst Reg Empty ArmCond .bool} {ci : List Instr} {cl : FlagMask}
    (hc : isPureInstr cmpIns = true) (h : armCmpFinish cmpIns c pd = some (ci, cl)) :
    PureIns 3 ci := by
  dsimp only [armCmpFinish] at h
  cases pd with
  | vec v => exact v.elim
  | flag f =>
    dsimp only at h
    by_cases hf : (f == c) = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at h
      cases h; exact PureIns.pad 3 (PureIns.single hc)
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | gpr r =>
    cases r with
    | reg d => cases h; exact PureIns.pad 3 (PureIns.two hc rfl)
    | SP => cases h

private theorem armShiftedCmp?_pureB {o w ra rb sh n lhsShift pd c cl}
    (h : armShiftedCmp? o w ra rb sh n lhsShift pd = some (c, cl)) : PureB c := by
  dsimp only [armShiftedCmp?] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl'⟩, h1, h2⟩
  cases h2
  dsimp only [armShiftedCmpIns] at h1
  by_cases hn : (!n.blt w) = true
  · simp only [hn, ↓reduceIte] at h1; cases h1
  · simp only [hn, Bool.false_eq_true, ↓reduceIte] at h1
    cases hw : armShiftWidth? w with
    | none => simp [hw] at h1
    | some rw =>
      cases ha : armRegX? ra with
      | none => simp [hw, ha] at h1
      | some a =>
        cases hb : armRegX? rb with
        | none => simp [hw, ha, hb] at h1
        | some b =>
          simp only [hw, ha, hb] at h1
          cases lhsShift
          · exact (armCmpFinish_pure (by cases sh <;> rfl) h1).emitClean (by decide)
          · exact (armCmpFinish_pure (by cases sh <;> rfl) h1).emitClean (by decide)

theorem armShiftCmp_pureB {o w ra rb sh n lhsShift pd c cl}
    (h : armShiftCmp o w ra rb sh n lhsShift pd = some (c, cl)) : PureB c := by
  dsimp only [armShiftCmp] at h
  exact armShiftedCmp?_pureB h

private theorem armCcmpImm5?_pure {m : Nat} {w : RegWidth} {rx : XReg} {cb : BitVec m}
    {nzcv : Nat} {cond : ArmCond} {ins : Instr}
    (h : armCcmpImm5? w rx cb nzcv cond = some ins) : isPureInstr ins = true := by
  dsimp only [armCcmpImm5?] at h
  by_cases h1 : (cb.toNat.blt 32) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (cb != 0#m && (-cb).toNat.blt 32) = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem armCcmp_pureB {prevCond isOr co n pa pb dstCond c cl}
    (h : armCcmp prevCond isOr co n pa pb = some (dstCond, c, cl)) : PureB c := by
  dsimp only [armCcmp] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨dst', ci, cl'⟩, h1, h2⟩
  cases h2
  dsimp only [armCcmpIns] at h1
  by_cases hn : (n == 32 || n == 64) = true
  · simp only [hn, Bool.not_true] at h1
    cases pa with
    | vec v => exact v.elim
    | imm ca =>
      cases pb with
      | vec v => exact v.elim
      | imm _ => cases h1
      | gpr r =>
        cases r with
        | SP => cases h1
        | reg ry =>
          dsimp only at h1
          cases hci : armCcmpImm5? (armWidthOf n) ry ca
              (if isOr then armNzcvTrue (armCmpCond co.swap) else armNzcvFalse (armCmpCond co.swap))
              (if isOr then armNegCond prevCond else prevCond) with
          | some ins =>
            simp only [hci, Option.map_some] at h1
            rcases h1 with ⟨_, rfl, _⟩
            exact (PureIns.single (armCcmpImm5?_pure hci)).emitClean (by decide)
          | none => simp only [hci, Option.map_none] at h1; cases h1
    | gpr ra =>
      cases ra with
      | SP =>
        cases pb with
        | vec v => exact v.elim
        | gpr r => cases r <;> cases h1
        | imm _ => cases h1
      | reg rx =>
        cases pb with
        | vec v => exact v.elim
        | gpr rb =>
          cases rb with
          | SP => cases h1
          | reg ry =>
            simp only at h1
            rcases h1 with ⟨_, rfl, _⟩
            exact (PureIns.single rfl).emitClean (by decide)
        | imm cb =>
          dsimp only at h1
          cases hci : armCcmpImm5? (armWidthOf n) rx cb
              (if isOr then armNzcvTrue (armCmpCond co) else armNzcvFalse (armCmpCond co))
              (if isOr then armNegCond prevCond else prevCond) with
          | some ins =>
            simp only [hci, Option.map_some] at h1
            rcases h1 with ⟨_, rfl, _⟩
            exact (PureIns.single (armCcmpImm5?_pure hci)).emitClean (by decide)
          | none => simp only [hci, Option.map_none] at h1; cases h1
  · simp only [hn, Bool.not_false, ↓reduceIte] at h1; cases h1

theorem armSelectNeg_pureB {n pc rx negFirst rd c cl}
    (h : armSelectNeg n pc rx negFirst rd = some (c, cl)) : PureB c := by
  dsimp only [armSelectNeg] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl'⟩, h1, h2⟩
  cases h2
  dsimp only [armSelectNegIns] at h1
  split at h1
  · cases h1
  · cases rx with
    | SP => cases h1
    | reg x =>
      cases rd with
      | SP => cases h1
      | reg d =>
        dsimp only at h1
        cases pc with
        | vec v => exact v.elim
        | flag f => cases h1; exact (PureIns.single rfl).emitClean (by decide)
        | gpr r =>
          cases r with
          | SP => cases h1
          | reg _ => cases h1; exact (PureIns.two rfl rfl).emitClean (by decide)
        | imm b =>
          cases b <;> cases negFirst <;> dsimp only at h1 <;> cases h1 <;>
            exact (PureIns.single rfl).emitClean (by decide)

theorem armMulHi_pureB {isSigned n pa pb rd c cl}
    (h : armMulHi isSigned n pa pb rd = some (c, cl)) : PureB c := by
  dsimp only [armMulHi] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl'⟩, h1, h2⟩
  cases h2
  dsimp only [armMulHiIns] at h1
  split at h1
  · cases h1
  · cases rd with
    | SP => cases h1
    | reg d =>
      dsimp only at h1
      cases ha : armArgInIns .X16 pa with
      | none => simp [ha] at h1
      | some pa' =>
        rcases pa' with ⟨ca, ra⟩
        simp only [ha] at h1
        cases hb : armArgInIns .X17 pb with
        | none => simp [hb] at h1
        | some p =>
          rcases p with ⟨cb, rb⟩
          simp only [hb] at h1
          by_cases hn32 : (n == 32) = true
          · simp only [hn32, ↓reduceIte] at h1; cases h1
            refine (PureIns.mono (n := 6) (by omega)
              (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
                (PureIns.two ?_ rfl))).emitClean (by decide)
            cases isSigned <;> rfl
          · simp only [hn32, Bool.false_eq_true, ↓reduceIte] at h1; cases h1
            refine (PureIns.mono (n := 6) (by omega)
              (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
                (PureIns.single ?_))).emitClean (by decide)
            cases isSigned <;> rfl

theorem armExt32I_pure (signed : Bool) (w : Nat) (d s : XReg) :
    isPureInstr (armExt32I signed w d s) = true := by
  dsimp only [armExt32I]
  repeat (first | rfl | (split <;> try (cases signed <;> rfl)))

private theorem armMovImmI_append5 {d : XReg} {c : BitVec 64} {rest : List Instr}
    (hr : PureIns 5 rest) : PureIns 7 (armMovImmI d c ++ rest) :=
  (armMovImmI_pure d c).append hr

theorem armTestDirectIns_pure {w : Nat} {pa pb : PArg Reg Empty ArmCond (.bits w)}
    {ci : List Instr} (h : armTestDirectIns w pa pb = some ci) : PureIns 7 ci := by
  dsimp only [armTestDirectIns] at h
  by_cases hw : (w == 32 || w == 64) = true
  · simp only [hw, ↓reduceIte] at h
    cases pa with
    | vec v => exact v.elim
    | imm ca =>
      cases pb with
      | vec v => exact v.elim
      | gpr r2 =>
        cases r2 with
        | SP => cases h
        | reg ry =>
          dsimp only at h
          repeat (first | split at h | (cases h; first
            | (refine PureIns.bound 7 (PureIns.single rfl) ?_; omega)
            | (refine PureIns.bound 7 ((armMovImmI_pure .X17 _).append (PureIns.single rfl)) ?_
               omega)))
      | imm cb =>
        cases h
        refine PureIns.bound 7
          (((armMovImmI_pure .X16 _).append (armMovImmI_pure .X17 _)).append
            (PureIns.single ?_)) ?_
        · rfl
        · decide
    | gpr ra =>
      cases ra with
      | SP => cases h
      | reg rx =>
        cases pb with
        | vec v => exact v.elim
        | gpr r2 =>
          cases r2 with
          | SP => cases h
          | reg ry => cases h; refine PureIns.bound 7 (PureIns.single rfl) ?_; omega
        | imm cb =>
          dsimp only at h
          repeat (first | split at h | (cases h; first
            | (refine PureIns.bound 7 (PureIns.single rfl) ?_; omega)
            | (refine PureIns.bound 7 ((armMovImmI_pure .X17 _).append (PureIns.single rfl)) ?_
               omega)))
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
    cases pa with
    | vec v => exact v.elim
    | imm ca =>
      cases pb with
      | vec v => exact v.elim
      | gpr r2 =>
        cases r2 with
        | SP => cases h
        | reg ry =>
          dsimp only at h
          repeat (first | split at h | (cases h; first
            | (refine PureIns.bound 7 (PureIns.single ?_) (by decide); rfl)
            | (refine PureIns.bound 7 (PureIns.two (armExt32I_pure false w .X16 ry) ?_)
                (by decide); rfl)
            | (refine armMovImmI_append5 ⟨by simp, fun i hi => ?_⟩
               simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
               rcases hi with rfl | rfl | rfl <;>
                 first | exact armExt32I_pure false w _ _ | rfl)))
      | imm cb =>
        cases h
        refine PureIns.bound 7
          (((armMovImmI_pure .X16 _).append (armMovImmI_pure .X17 _)).append
            (PureIns.single ?_)) ?_
        · rfl
        · decide
    | gpr ra =>
      cases ra with
      | SP => cases h
      | reg rx =>
        cases pb with
        | vec v => exact v.elim
        | gpr r2 =>
          cases r2 with
          | SP => cases h
          | reg ry =>
            cases h
            refine PureIns.bound 7 (⟨by simp, fun i hi => by
              simp at hi; rcases hi with rfl | rfl | rfl <;>
                first | exact armExt32I_pure false w _ _ | rfl⟩ : PureIns 3 _) ?_
            omega
        | imm cb =>
          dsimp only at h
          repeat (first | split at h | (cases h; first
            | (refine PureIns.bound 7 (PureIns.single ?_) (by decide); rfl)
            | (refine PureIns.bound 7 (PureIns.two (armExt32I_pure false w .X16 rx) ?_)
                (by decide); rfl)
            | (refine armMovImmI_append5 ⟨by simp, fun i hi => ?_⟩
               simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
               rcases hi with rfl | rfl | rfl <;>
                 first | exact armExt32I_pure false w _ _ | rfl)))

theorem armTestOp_pureB {w neg pa pb pd c cl}
    (h : armTestOp w neg pa pb pd = some (c, cl)) : PureB c := by
  dsimp only [armTestOp] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl'⟩, ht, h2⟩
  cases h2
  dsimp only [armTestOpIns] at ht
  by_cases hw : (![8, 16, 32, 64].contains w) = true
  · simp only [hw, ↓reduceIte] at ht; cases ht
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at ht
    cases pd with
    | vec v => exact v.elim
    | flag f =>
      dsimp only at ht
      by_cases hf : (f == if neg then .ne else .eq) = true
      · simp only [hf, ↓reduceIte] at ht
        rcases Option.bind_eq_some_iff.mp ht with ⟨tst, htd, hs⟩
        cases hs
        exact (armTestDirectIns_pure htd).emitClean (by decide)
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at ht; cases ht
    | gpr r =>
      cases r with
      | SP =>
        cases pa <;> cases pb <;> try exact ‹Empty›.elim
        all_goals dsimp only at ht
        all_goals try exact absurd ht (by simp)
        all_goals
          first
          | (cases ht
             refine PureIns.emitClean (PureIns.bound 9
               ((armMovImmI_pure .X16 _).append (PureIns.single rfl)) ?_) (by decide)
             omega)
          | (rcases Option.bind_eq_some_iff.mp ht with ⟨tst, htd, hs⟩; cases hs
             refine (PureIns.append (armTestDirectIns_pure htd)
               (PureIns.two ?_ ?_)).emitClean (by decide) <;> rfl)
      | reg d =>
        have hdirect : (do let tst ← armTestDirectIns w pa pb
                           some (tst ++ [armCset64I d (if neg then .ne else .eq)], maskNZCV)) =
            some (ci, cl) → PureB (emitClean ci) := by
          intro hd
          rcases Option.bind_eq_some_iff.mp hd with ⟨tst, htd, hs⟩
          cases hs
          refine PureIns.emitClean (PureIns.bound 9
            ((armTestDirectIns_pure htd).append (PureIns.single ?_)) (by decide)) (by decide)
          rfl
        cases pa with
        | vec v => exact v.elim
        | gpr _ => exact hdirect ht
        | imm ca =>
          cases pb with
          | vec v => exact v.elim
          | gpr _ => exact hdirect ht
          | imm cb =>
            cases ht
            exact (PureIns.bound 9 (armMovImmI_pure d _) (by decide)).emitClean (by decide)

end LeanQbe.T.Arm64