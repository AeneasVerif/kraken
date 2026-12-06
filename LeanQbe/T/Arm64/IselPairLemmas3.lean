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

/-- Non-empty directive list containing no pair-memory instruction and not ending in a
`pairStep3?` middle instruction (`nonpair_infix_map`). -/
@[expose] def NonPair (c : List Directive) : Prop :=
  c ≠ [] ∧ (∀ d ∈ c, isPairMemDir d = false) ∧
    ∀ (hne : c ≠ []), isPairMidDir (c.getLast hne) = false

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

theorem PureIns.of_bound {m n : Nat} {is : List Instr} (h : PureIns m is) (hmn : m ≤ n) :
    PureIns n is :=
  ⟨Nat.le_trans h.1 hmn, h.2⟩

theorem PureIns.emitClean {n : Nat} {is : List Instr} (h : PureIns n is)
    (hn : n < 2 ^ 64 := by decide) :
    PureB (emitClean is) := by
  dsimp only [PureIns] at h
  refine ⟨?_, fun d hd => ?_⟩
  · rw [LeanQbe.T.emitClean, List.length_map]; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    exact h.2 i hi

theorem PureB.of_emitCleanPair {α : Type} {f : Option (List Instr × α)} {n : Nat}
    {c : List Directive} {cl : α} (hres : emitCleanPair f = some (c, cl))
    (hf : ∀ ci cl', f = some (ci, cl') → PureIns n ci)
    (hn : n < 2 ^ 64 := by decide) : PureB c := by
  dsimp only [emitCleanPair] at hres
  rcases Option.map_eq_some_iff.mp hres with ⟨⟨ci, cl'⟩, hsome, hpair⟩
  cases hpair
  exact (hf ci cl' hsome).emitClean hn

theorem PureB.of_map3 {α β : Type} {f : Option (List Instr × α × β)} {n : Nat}
    {c : List Directive} {a : α} {b : β}
    (h : f.map (fun (ci, x, y) => (emitClean ci, x, y)) = some (c, a, b))
    (hf : ∀ ci x y, f = some (ci, x, y) → PureIns n ci) (hn : n < 2 ^ 64 := by decide) :
    PureB c := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, x, y⟩, h1, h2⟩
  simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _⟩
  exact (hf ci x y h1).emitClean hn

theorem PureB.of_map4 {α β γ : Type} {f : Option (List Instr × α × β × γ)} {n : Nat}
    {c : List Directive} {a : α} {b : β} {g : γ}
    (h : f.map (fun (ci, x, y, z) => (emitClean ci, x, y, z)) = some (c, a, b, g))
    (hf : ∀ ci x y z, f = some (ci, x, y, z) → PureIns n ci)
    (hn : n < 2 ^ 64 := by decide) : PureB c := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, x, y, z⟩, h1, h2⟩
  simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _⟩
  exact (hf ci x y z h1).emitClean hn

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
  repeat' (first
    | exact (PureIns.single rfl).mono (by omega)
    | exact PureIns.two rfl rfl
    | split)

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

theorem armArgInScr_pure_fst {scr : List (Reg × BitVec 64)} {tmp : XReg} {n : Nat}
    {pa : PArg Reg Empty ArmCond (.bits n)} {p : List Instr × XReg × List (Reg × BitVec 64)}
    (h : armArgInScr scr tmp pa = some p) : PureIns 2 p.1 := by
  rcases p with ⟨_, _, _⟩; exact armArgInScr_pure h

theorem armArgInIns_pure {n : Nat} {tmp : XReg}
    {pa : PArg Reg Empty ArmCond (.bits n)} {is : List Instr} {x : XReg}
    (h : armArgInIns tmp pa = some (is, x)) : PureIns 2 is := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _, _⟩, h1, h2⟩
  cases h2; exact armArgInScr_pure h1

theorem armArgInIns_pure_fst {n : Nat} {tmp : XReg}
    {pa : PArg Reg Empty ArmCond (.bits n)} {p : List Instr × XReg}
    (h : armArgInIns tmp pa = some p) : PureIns 2 p.1 := by
  rcases p with ⟨_, _⟩; exact armArgInIns_pure h

theorem armBoolArgInIns_pure {tmp : XReg} {pa : PArg Reg Empty ArmCond .bool}
    {is : List Instr} {x : XReg} (h : armBoolArgInIns tmp pa = some (is, x)) : PureIns 2 is := by
  cases pa with
  | vec v => exact v.elim
  | gpr r => cases r with | SP => cases h | reg _ => cases h; exact PureIns.nil
  | imm b => cases h; exact armMovImmI_pure tmp (BitVec.ofNat 64 b.toNat)
  | flag _ => cases h; exact (PureIns.single rfl).mono (by omega)

theorem armBoolArgInIns_pure_fst {tmp : XReg} {pa : PArg Reg Empty ArmCond .bool}
    {p : List Instr × XReg} (h : armBoolArgInIns tmp pa = some p) : PureIns 2 p.1 := by
  rcases p with ⟨_, _⟩; exact armBoolArgInIns_pure h

theorem armCset64I_pure (d : XReg) (c : ArmCond) :
    isPureInstr (armCset64I d c) = true := rfl

theorem armExt32I_pure (signed : Bool) (w : Nat) (d s : XReg) :
    isPureInstr (armExt32I signed w d s) = true := by
  dsimp only [armExt32I]
  repeat (first | rfl | (split <;> try (cases signed <;> rfl)))

theorem armBinDirI_pure (k : ArmBinK) (w : RegWidth) (d ra rb : XReg) :
    isPureInstr (armBinDirI k w d ra rb) = true := by
  cases k <;> rfl

theorem armLogicImmDirI_pure {k : ArmBinK} {w : RegWidth} {d ra : XReg} {imm : Int64}
    {ins : Instr} (h : armLogicImmDirI k w d ra imm = some ins) : isPureInstr ins = true := by
  cases k with
  | and | or | xor => cases h; rfl
  | add | sub | mul => cases h

private theorem armCcmpImm5?_pure {m : Nat} {w : RegWidth} {rx : XReg} {cb : BitVec m}
    {nzcv : Nat} {cond : ArmCond} {ins : Instr}
    (h : armCcmpImm5? w rx cb nzcv cond = some ins) : isPureInstr ins = true := by
  dsimp only [armCcmpImm5?] at h
  split at h
  · cases h; rfl
  · split at h <;> cases h; rfl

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

theorem armLoadSextDirI_pure {m : Nat} {d : XReg} {addr : AddrExpr} {ins : Instr}
    (ha : isPureAddrExpr addr = true) (h : armLoadSextDirI m d addr = some ins) :
    isPureInstr ins = true := by
  dsimp only [armLoadSextDirI] at h
  split at h <;> cases h <;> simp [isPureInstr, isPureOp, isPureAddrOrLit, ha]

/-! ### `pure_instr` / `pure_ins_raw` / `pure_ins` Automation -/

theorem empty_elim_pure {P : Prop} (e : Empty) : P := e.elim

theorem ex_peel_pure {α : Type _} {P : α → Prop} {Q : Prop}
    (h : ∃ x, P x) (hk : ∀ x, P x → Q) : Q :=
  let ⟨x, hx⟩ := h; hk x hx

theorem and_peel_pure {A B Q : Prop} (h : A ∧ B) (hk : A → B → Q) : Q :=
  hk h.1 h.2

syntax "pure_instr" : tactic
macro_rules
  | `(tactic| pure_instr) => `(tactic| (
      first
      | rfl
      | assumption
      | exact armCset64I_pure _ _
      | exact armExt32I_pure _ _ _ _
      | exact armBinDirI_pure _ _ _ _ _
      | (apply armAddSubImmI?_pure; assumption)
      | (apply armAddSubImmFlagsI?_pure; assumption)
      | (apply armLogicImmDirI_pure; assumption)
      | (apply armLoadDirI_pure <;> assumption)
      | (apply armStoreDirI_pure <;> assumption)
      | (apply armLoadSextDirI_pure <;> assumption)
      | (apply armCcmpImm5?_pure; assumption)
      | (generalize armWidthOf _ = rw; cases rw <;> rfl)
      | (split <;> pure_instr)))

syntax "pure_ins_raw" : tactic
macro_rules
  | `(tactic| pure_ins_raw) => `(tactic| (
      first
      | exact PureIns.nil (n := 0)
      | exact armMovImmI_pure _ _
      | exact armMovImmScr_pure _ _ _
      | (apply armArgInIns_pure; assumption)
      | (apply armArgInIns_pure_fst; assumption)
      | (apply armArgInScr_pure; assumption)
      | (apply armArgInScr_pure_fst; assumption)
      | (apply armBoolArgInIns_pure; assumption)
      | (apply armBoolArgInIns_pure_fst; assumption)
      | (apply armCmpImmIns?_pure; assumption)
      | assumption
      | (apply PureIns.single; pure_instr)
      | (apply PureIns.cons; pure_instr; pure_ins_raw)
      | (apply PureIns.append <;> pure_ins_raw)))

syntax "pure_ins" (colGt ident)? : tactic
macro_rules
  | `(tactic| pure_ins) => `(tactic| (
      try dsimp only [Prod.fst, Prod.snd] at *
      first
      | (apply empty_elim_pure; assumption)
      | contradiction
      | (apply PureIns.of_bound; pure_ins_raw; omega)
      | (split <;> pure_ins)))
  | `(tactic| pure_ins $h:ident) => `(tactic| (
      try dsimp only [Prod.fst, Prod.snd] at *
      repeat' (first
        | (apply empty_elim_pure; assumption)
        | contradiction
        | (apply PureIns.of_bound; pure_ins_raw; omega)
        | (subst $h; pure_ins)
        | (apply ex_peel_pure $h; intro _ $h)
        | (apply and_peel_pure $h; intro h_eq $h; try subst h_eq)
        | (simp only [Bind.bind, Option.bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
             Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at $h:ident)
        | (split at $h:ident)
        | (split <;> pure_ins $h:ident))))

private theorem armStoreValInScr_pure {scr : List (Reg × BitVec 64)} {t : Ty}
    {pa : PArg Reg Empty ArmCond t} {is : List Instr} {rx : XRegOrXzr}
    {scr' : List (Reg × BitVec 64)} (h : armStoreValInScr scr t pa = some (is, rx, scr')) :
    PureIns 2 is := by
  cases t <;> try exact absurd h (by simp)
  all_goals cases pa <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Bool›
  all_goals dsimp only [armStoreValInScr] at h <;> pure_ins h

/-! ## 3. `FrameIsa` `PureB` & `NonPair` -/

private theorem armSubSpIns_pure (n : Nat) : PureIns 2 (armSubSpIns n) := by
  dsimp only [armSubSpIns]; pure_ins

private theorem armAddSpIns_pure (n : Nat) : PureIns 2 (armAddSpIns n) := by
  dsimp only [armAddSpIns]; pure_ins

private theorem armStSpXRegIns_pure (r : XReg) (o : Nat) : PureIns 2 (armStSpXRegIns r o) := by
  dsimp only [armStSpXRegIns]; pure_ins

private theorem armLdSpXRegIns_pure (r : XReg) (o : Nat) : PureIns 2 (armLdSpXRegIns r o) := by
  dsimp only [armLdSpXRegIns]; pure_ins

macro_rules
  | `(tactic| pure_ins_raw) => `(tactic| (
      first
      | exact armSubSpIns_pure _
      | exact armAddSpIns_pure _
      | exact armStSpXRegIns_pure _ _
      | exact armLdSpXRegIns_pure _ _))

theorem armPrologue_pureB (ns : Nat) : PureB (armFrame.prologue ns).1 := by
  refine PureIns.emitClean (n := 4) ?_
  dsimp only [armFrame, armPrologue, armPrologueIns]; pure_ins

theorem armEpilogue_pureB (ns : Nat) : PureB (armFrame.epilogue ns).1 := by
  refine PureIns.emitClean (n := 4) ?_
  dsimp only [armFrame, armEpilogue, armEpilogueIns]; pure_ins

private theorem armSlotStIns_pure (i : Nat) (r : Reg) : PureIns 3 (armSlotStIns i r) := by
  cases r <;> dsimp only [armSlotStIns] <;> pure_ins

private theorem armSlotLdIns_pure (r : Reg) (i : Nat) : PureIns 3 (armSlotLdIns r i) := by
  cases r <;> dsimp only [armSlotLdIns] <;> pure_ins

theorem armSlotSt_pureB (i : Nat) (r : Reg) : PureB (armFrame.slotSt i r) :=
  (armSlotStIns_pure i r).emitClean

theorem armSlotLd_pureB (rd : Reg) (i : Nat) : PureB (armFrame.slotLd rd i) :=
  (armSlotLdIns_pure rd i).emitClean

theorem armCanonAbi_pureB (t : Ty) (r : Reg) : PureB (armFrame.canonAbi t r).1 := by
  have hx : ∀ x, PureIns 1 (armCanonAbiXRegIns t x) := fun x => by
    cases t <;> (try dsimp only [armCanonAbiXRegIns]) <;> pure_ins
  have h3 : PureIns 3 (armCanonAbiIns t r) := by
    cases r with
    | reg x => exact (hx x).mono (by omega)
    | SP =>
      have hx16 := hx .X16
      cases t <;> (try dsimp only [armCanonAbiIns]) <;> pure_ins
  exact h3.emitClean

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
  refine PureIns.emitClean (n := 3 * (saved.length + 1) + 2) ?_ (by omega)
  dsimp only [armEnterFnIns]
  have hfb : ∀ ns, PureIns (3 * (saved.length + 1) + 2)
      (armSubSpIns (armFrameSize (nslots + saved.length)) ++
        armSaveRegsIns ns (saved ++ [.reg .X30])) := fun ns =>
    ((armSubSpIns_pure _).append (armSaveRegsIns_pure (saved ++ [.reg .X30]) ns)).mono
      (by simp; omega)
  split
  · split
    · exact (PureIns.single rfl).mono (by omega)
    · rename_i r1 r2 rest hregs
      have hrl : rest.length + 2 = saved.length + 1 := by
        have := congrArg List.length hregs; simp at this; omega
      exact (PureIns.cons rfl (armSaveRegsIns_pure rest 2)).mono (by omega)
    · exact hfb nslots
  · split
    · split
      · rename_i r1 rest hregs
        have hrl : rest.length + 1 = saved.length + 1 := by
          have := congrArg List.length hregs; simp at this; omega
        exact (PureIns.cons rfl (armSaveRegsIns_pure rest 2)).mono (by omega)
      · exact hfb nslots
    · exact hfb nslots

theorem armLeaveFn_pureB {nslots : Nat} {saved : List Reg}
    (hnd : saved.Nodup) (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) :
    PureB (armLeaveFn nslots saved).1 := by
  have hle := nodup_subset_length_le saved armFrame.calleeSaved hnd hsub
  have hlen : armFrame.calleeSaved.length = 11 := rfl
  refine PureIns.emitClean (n := 3 * (saved.length + 1) + 2) ?_ (by omega)
  dsimp only [armLeaveFnIns]
  have hfb : ∀ ns, PureIns (3 * (saved.length + 1) + 2)
      (armRestoreRegsIns ns (saved ++ [.reg .X30]) ++
        armAddSpIns (armFrameSize (nslots + saved.length))) := fun ns =>
    ((armRestoreRegsIns_pure (saved ++ [.reg .X30]) ns).append (armAddSpIns_pure _)).mono
      (by simp)
  split
  · split
    · exact (PureIns.single rfl).mono (by omega)
    · rename_i r1 r2 rest hregs
      have hrl : rest.length + 2 = saved.length + 1 := by
        have := congrArg List.length hregs; simp at this; omega
      exact ((armRestoreRegsIns_pure rest 2).append (PureIns.single rfl)).mono (by omega)
    · exact hfb nslots
  · split
    · split
      · rename_i r1 rest hregs
        have hrl : rest.length + 1 = saved.length + 1 := by
          have := congrArg List.length hregs; simp at this; omega
        exact ((armRestoreRegsIns_pure rest 2).append (PureIns.single rfl)).mono (by omega)
      · exact hfb nslots
    · exact hfb nslots

theorem armCall_nonpair (sym : Sym) : NonPair (armFrame.call sym) :=
  ⟨by simp [emitClean], fun _ h => by simp [emitClean] at h; subst h; rfl, fun _ => rfl⟩

theorem armExitJmp_nonpair (sym : Sym) : NonPair (armFrame.exitJmp sym) :=
  ⟨by simp [emitClean], fun _ h => by simp [emitClean] at h; subst h; rfl, fun _ => rfl⟩

theorem armRet_nonpair : NonPair armFrame.ret :=
  ⟨by simp [emitClean], fun _ h => by simp [emitClean] at h; subst h; rfl, fun _ => rfl⟩

/-! ## 4. `GprIsa` & `GprTargetExt` `PureB` and `NonPair` -/

theorem armClearFlags_pureB : PureB armClearFlags :=
  (PureIns.single rfl).emitClean

theorem armMov_pureB (rd rs : Reg) : PureB (armMov rd rs) := by
  refine PureIns.emitClean (n := 1) ?_
  cases rd <;> cases rs <;> dsimp only [armMovIns] <;> pure_ins

theorem armMovi_pureB (rd : Reg) (c : BitVec 64) : PureB (armMovi rd c) := by
  refine PureIns.emitClean (n := 3) ?_; cases rd <;> dsimp only [armMoviIns] <;> pure_ins

theorem armSetcc_pureB (rd : Reg) (c : ArmCond) : PureB (armSetcc rd c) := by
  refine PureIns.emitClean (n := 2) ?_; cases rd <;> dsimp only [armSetccIns] <;> pure_ins

private theorem armLoadSextTailIns_pure {k m : Nat} {rd : Reg} {setup : List Instr}
    {addr : AddrExpr} {ci : List Instr} {cl : FlagMask} (ha : isPureAddrExpr addr = true)
    (hs : PureIns k setup)
    (h : armLoadSextTailIns m rd setup addr = some (ci, cl)) : PureIns (k + 2) ci := by
  cases rd <;> dsimp only [armLoadSextTailIns] at h <;> pure_ins h

private theorem armLoadTailIns_pure {k : Nat} {t : Ty} {rd : Reg} {setup : List Instr}
    {addr : AddrExpr} {ci : List Instr} {cl : FlagMask} (ha : isPureAddrExpr addr = true)
    (hs : PureIns k setup) (h : armLoadTailIns t rd setup addr = some (ci, cl)) :
    PureIns (k + 2) ci := by
  cases rd <;> dsimp only [armLoadTailIns] at h <;> pure_ins h

private theorem armLoadSextAddrScrIns_pure {scr : List (Reg × BitVec 64)}
    {sa : Option (ScrAddr Reg)} {m n : Nat} {rd : Reg} {a : AddrArg Reg}
    {ci : List Instr} {cl : FlagMask}
    {s' : List (Reg × BitVec 64)} {sa' : Option (ScrAddr Reg)}
    (h : armLoadSextAddrScrIns scr sa m n rd a = some (ci, cl, s', sa')) : PureIns 5 ci := by
  dsimp only [armLoadSextAddrScrIns] at h
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨scale, _, h⟩
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, htail, hsome⟩
  cases hsome
  have hsa := armSetupAddrScr2_pure scr sa scale a
  exact armLoadSextTailIns_pure hsa.2 hsa.1 htail

theorem armLoadSextAddrScr_pureB {scr sa m n rd a c cl s' sa'}
    (h : armLoadSextAddrScr scr sa m n rd a = some (c, cl, s', sa')) : PureB c :=
  PureB.of_map4 h fun _ _ _ _ => armLoadSextAddrScrIns_pure

theorem armLoadSext_pureB {m n rd a c cl}
    (h : armLoadSext m n rd a = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armLoadSextAddrScrIns_pure h1

private theorem armLoadSextZextIdxAddrScrIns_pure {scr : List (Reg × BitVec 64)}
    {sa : Option (ScrAddr Reg)} {m n : Nat} {rd base idx : Reg} {sc : AddrScale} {disp : Int64}
    {ci : List Instr} {cl : FlagMask} {s' : List (Reg × BitVec 64)} {sa' : Option (ScrAddr Reg)}
    (h : armLoadSextZextIdxAddrScrIns scr sa m n rd base idx sc disp = some (ci, cl, s', sa')) :
    PureIns 3 ci := by
  dsimp only [armLoadSextZextIdxAddrScrIns] at h
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _, _, _⟩, hset, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, htail, hsome⟩
  cases hsome
  have hsa := armSetupAddrZextScr2_pure hset
  exact armLoadSextTailIns_pure hsa.2 hsa.1 htail

theorem armLoadSextZextIdxAddrScr_pureB {scr sa m n rd base idx sc disp c cl s' sa'}
    (h : armLoadSextZextIdxAddrScr scr sa m n rd base idx sc disp = some (c, cl, s', sa')) :
    PureB c :=
  PureB.of_map4 h fun _ _ _ _ => armLoadSextZextIdxAddrScrIns_pure

theorem armLoadSextZextIdx_pureB {m n rd base idx sc disp c cl}
    (h : armLoadSextZextIdx m n rd base idx sc disp = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armLoadSextZextIdxAddrScrIns_pure h1

private theorem armLoadAddrScrIns_pure {scr sa t rd a ci cl s' sa'}
    (h : armLoadAddrScrIns scr sa t rd a = some (ci, cl, s', sa')) : PureIns 5 ci := by
  dsimp only [armLoadAddrScrIns] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨scale, _, h⟩
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, htail, hsome⟩
  cases hsome
  have hsa := armSetupAddrScr2_pure scr sa scale a
  exact armLoadTailIns_pure hsa.2 hsa.1 htail

theorem armLoadAddrScr_pureB {scr sa t rd a c cl s' sa'}
    (h : armLoadAddrScr scr sa t rd a = some (c, cl, s', sa')) : PureB c :=
  PureB.of_map4 h fun _ _ _ _ => armLoadAddrScrIns_pure

theorem armLoadScr_pureB {scr t rd a c cl s'}
    (h : armLoadScr scr t rd a = some (c, cl, s')) : PureB c :=
  PureB.of_map3 h fun _ _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armLoadAddrScrIns_pure h1

theorem armLoad_pureB {t rd a c cl} (h : armLoad t rd a = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armLoadAddrScrIns_pure h1

private theorem armLoadZextIdxAddrScrIns_pure {scr sa t rd base idx sc disp ci cl s' sa'}
    (h : armLoadZextIdxAddrScrIns scr sa t rd base idx sc disp = some (ci, cl, s', sa')) :
    PureIns 3 ci := by
  dsimp only [armLoadZextIdxAddrScrIns] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _, _, _⟩, hset, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, htail, hsome⟩
  cases hsome
  have hsa := armSetupAddrZextScr2_pure hset
  exact armLoadTailIns_pure hsa.2 hsa.1 htail

theorem armLoadZextIdxAddrScr_pureB {scr sa t rd base idx sc disp c cl s' sa'}
    (h : armLoadZextIdxAddrScr scr sa t rd base idx sc disp = some (c, cl, s', sa')) :
    PureB c :=
  PureB.of_map4 h fun _ _ _ _ => armLoadZextIdxAddrScrIns_pure

theorem armLoadZextIdxScr_pureB {scr t rd base idx sc disp c cl s'}
    (h : armLoadZextIdxScr scr t rd base idx sc disp = some (c, cl, s')) : PureB c :=
  PureB.of_map3 h fun _ _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armLoadZextIdxAddrScrIns_pure h1

theorem armLoadZextIdx_pureB {t rd base idx sc disp c cl}
    (h : armLoadZextIdx t rd base idx sc disp = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armLoadZextIdxAddrScrIns_pure h1

private theorem armStoreAddrScrIns_pure {scr sa t pa a ci cl s' sa'}
    (h : armStoreAddrScrIns scr sa t pa a = some (ci, cl, s', sa')) : PureIns 6 ci := by
  dsimp only [armStoreAddrScrIns] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨scale, _, h⟩
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _, scr1⟩, hval, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, hd, hsome⟩
  have hv := armStoreValInScr_pure hval
  have ⟨ha1, ha2⟩ := armSetupAddrScr2_pure scr1 sa scale a
  pure_ins hsome

theorem armStoreAddrScr_pureB {scr sa t pa a c cl s' sa'}
    (h : armStoreAddrScr scr sa t pa a = some (c, cl, s', sa')) : PureB c :=
  PureB.of_map4 h fun _ _ _ _ => armStoreAddrScrIns_pure

theorem armStoreScr_pureB {scr t pa a c cl s'}
    (h : armStoreScr scr t pa a = some (c, cl, s')) : PureB c :=
  PureB.of_map3 h fun _ _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armStoreAddrScrIns_pure h1

theorem armStore_pureB {t pa a c cl} (h : armStore t pa a = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armStoreAddrScrIns_pure h1

private theorem armStoreZextIdxAddrScrIns_pure {scr sa t pa base idx sc disp ci cl s' sa'}
    (h : armStoreZextIdxAddrScrIns scr sa t pa base idx sc disp = some (ci, cl, s', sa')) :
    PureIns 4 ci := by
  dsimp only [armStoreZextIdxAddrScrIns] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _, _, _⟩, hset, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _, _⟩, hval, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, hd, hsome⟩
  have ⟨ha1, ha2⟩ := armSetupAddrZextScr2_pure hset
  have hv := armStoreValInScr_pure hval
  pure_ins hsome

theorem armStoreZextIdxAddrScr_pureB {scr sa t pa base idx sc disp c cl s' sa'}
    (h : armStoreZextIdxAddrScr scr sa t pa base idx sc disp = some (c, cl, s', sa')) :
    PureB c :=
  PureB.of_map4 h fun _ _ _ _ => armStoreZextIdxAddrScrIns_pure

theorem armStoreZextIdxScr_pureB {scr t pa base idx sc disp c cl s'}
    (h : armStoreZextIdxScr scr t pa base idx sc disp = some (c, cl, s')) : PureB c :=
  PureB.of_map3 h fun _ _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armStoreZextIdxAddrScrIns_pure h1

theorem armStoreZextIdx_pureB {t pa base idx sc disp c cl}
    (h : armStoreZextIdx t pa base idx sc disp = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armStoreZextIdxAddrScrIns_pure h1

/-! ### Helper Bounds for Arithmetic, Logic, Shift, Compare, Select, and LEA -/

private theorem PureIns.pad {m : Nat} (n : Nat) {is : List Instr}
    (h : PureIns m is) (hmn : m ≤ n := by omega) : PureIns n is :=
  PureIns.mono hmn h

private theorem armMulRegImmScrIns_pure (scr : List (Reg × BitVec 64)) {n : Nat}
    (w : RegWidth) (d r : XReg) (imm : BitVec n) :
    PureIns 3 (armMulRegImmScrIns scr w d r imm).1 := by
  dsimp only [armMulRegImmScrIns]; pure_ins

macro_rules
  | `(tactic| pure_ins_raw) => `(tactic| exact armMulRegImmScrIns_pure _ _ _ _ _)

theorem armBinOpScrIns_pure {scr : List (Reg × BitVec 64)} {k : ArmBinK} {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {d : XReg}
    {ci : List Instr} {cl : FlagMask} {scr' : List (Reg × BitVec 64)}
    (h : armBinOpScrIns scr k n pa pb d = some (ci, cl, scr')) : PureIns 5 ci := by
  dsimp only [armBinOpScrIns] at h
  split at h; · cases h
  cases k <;> cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Reg›
  all_goals pure_ins h

theorem NonPair.of_emitClean {is : List Instr} (hne : is ≠ [])
    (hnp : ∀ i ∈ is, isPairMemDir (.instr i) = false)
    (hlast : isPairMidDir (.instr (is.getLast hne)) = false) : NonPair (emitClean is) := by
  refine ⟨by simp [emitClean, hne], fun d hd => ?_, fun hne' => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (by simpa [emitClean] using hd)
    exact hnp i hi
  · simpa [emitClean, List.getLast_map] using hlast

theorem NonPair.of_emitCleanPair {α : Type} {f : Option (List Instr × α)}
    {c : List Directive} {cl : α} (h : emitCleanPair f = some (c, cl))
    (hf : ∀ ci cl', f = some (ci, cl') →
      ∃ hne : ci ≠ [], (∀ i ∈ ci, isPairMemDir (.instr i) = false) ∧
        isPairMidDir (.instr (ci.getLast hne)) = false) :
    NonPair c := by
  dsimp only [emitCleanPair] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl'⟩, h1, h2⟩
  cases h2
  obtain ⟨hne, hnp, hlast⟩ := hf ci cl' h1
  exact NonPair.of_emitClean hne hnp hlast

private theorem armMovImmI_noPair (d : XReg) (c : BitVec 64) :
    ∀ i ∈ armMovImmI d c, isPairMemDir (.instr i) = false := by
  dsimp only [armMovImmI]
  repeat (first
    | (split; · intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl)
    | (intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl))

private theorem armArgInIns_noPair {n : Nat} {tmp : XReg}
    {pa : PArg Reg Empty ArmCond (.bits n)} {is : List Instr} {x : XReg}
    (h : armArgInIns tmp pa = some (is, x)) : ∀ i ∈ is, isPairMemDir (.instr i) = false := by
  dsimp only [armArgInIns, armArgInScr] at h
  cases pa with
  | vec v => exact v.elim
  | gpr r => cases r with | SP => cases h | reg _ => cases h; intro _ hi; simp at hi
  | imm c =>
    dsimp only [armMovImmScr] at h
    cases h
    exact armMovImmI_noPair tmp (c.setWidth 64)

private theorem pairMem_tbnz (w : RegWidth) (neg : Bool) (rx : XReg) (k : Nat) (l : Sym) :
    isPairMemDir (.instr (armIselInsI (if neg then .TBNZ (zr rx w) k l else .TBZ (zr rx w) k l))) =
      false ∧
    isPairMidDir (.instr (armIselInsI (if neg then .TBNZ (zr rx w) k l else .TBZ (zr rx w) k l))) =
      false := by
  cases neg <;> cases w <;> exact ⟨rfl, rfl⟩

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
        exact NonPair.of_emitClean (by simp)
          (fun i hi => by simp at hi; subst hi; exact (pairMem_tbnz (armWidthOf n) neg rx k l).1)
          (pairMem_tbnz (armWidthOf n) neg rx k l).2
      | none =>
        simp only [hs] at h1
        first
        | cases h1
        | (split at h1
           · split at h1 <;> cases h1 <;>
               exact NonPair.of_emitClean (by simp)
                 (fun i hi => by
                   try (simp at hi; subst hi; rfl)
                   rcases (by simpa using hi : i = _ ∨ i = _) with rfl | rfl <;> rfl)
                 (by simp; rfl)
           · cases h1
             refine NonPair.of_emitClean (by simp) (fun i hi => ?_) ?_
             · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
               rcases hi with hmem | rfl | rfl
               · exact armMovImmI_noPair .X17 (imm.setWidth 64) i hmem
               · rfl
               · rfl
             · simp [List.getLast_append_of_ne_nil]; rfl)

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
  dsimp only [armCmpFinish] at h; cases pd <;> try cases ‹Reg›
  all_goals pure_ins h

private theorem armShiftedCmp?_pureB {o w ra rb sh n lhsShift pd c cl}
    (h : armShiftedCmp? o w ra rb sh n lhsShift pd = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ h1 => by
    dsimp only [armShiftedCmpIns] at h1
    split at h1; · cases h1
    cases hw : armShiftWidth? w <;> rw [hw] at h1; · cases h1
    cases ha : armRegX? ra <;> rw [ha] at h1; · cases h1
    cases hb : armRegX? rb <;> rw [hb] at h1; · cases h1
    cases lhsShift <;> exact armCmpFinish_pure (by cases sh <;> rfl) h1

theorem armShiftCmp_pureB {o w ra rb sh n lhsShift pd c cl}
    (h : armShiftCmp o w ra rb sh n lhsShift pd = some (c, cl)) : PureB c :=
  armShiftedCmp?_pureB h

theorem armCcmp_pureB {prevCond isOr co n pa pb dstCond c cl}
    (h : armCcmp prevCond isOr co n pa pb = some (dstCond, c, cl)) : PureB c := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨_, ci, _⟩, h1, h2⟩
  cases h2; refine PureIns.emitClean (n := 1) ?_
  dsimp only [armCcmpIns] at h1; split at h1; · cases h1
  cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Reg›
  all_goals pure_ins h1

theorem armSelectNeg_pureB {n pc rx negFirst rd c cl}
    (h : armSelectNeg n pc rx negFirst rd = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h (n := 2) fun _ _ h1 => by
    dsimp only [armSelectNegIns] at h1; split at h1; · cases h1
    cases rx <;> cases rd <;> cases pc <;> try (apply empty_elim_pure; assumption)
    all_goals try cases ‹Reg›
    all_goals try cases ‹Bool› <;> cases negFirst
    all_goals pure_ins h1

theorem armMulHi_pureB {isSigned n pa pb rd c cl}
    (h : armMulHi isSigned n pa pb rd = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h (n := 6) fun _ _ h1 => by
    dsimp only [armMulHiIns] at h1; split at h1; · cases h1
    cases rd <;> cases isSigned <;> pure_ins h1

theorem armTestDirectIns_pure {w : Nat} {pa pb : PArg Reg Empty ArmCond (.bits w)}
    {ci : List Instr} (h : armTestDirectIns w pa pb = some ci) : PureIns 7 ci := by
  dsimp only [armTestDirectIns] at h
  split at h <;> cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Reg›
  all_goals pure_ins h

macro_rules
  | `(tactic| pure_ins_raw) => `(tactic| (apply armTestDirectIns_pure; assumption))

theorem armTestOp_pureB {w neg pa pb pd c cl}
    (h : armTestOp w neg pa pb pd = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h (n := 9) fun _ _ ht => by
    dsimp only [armTestOpIns] at ht; split at ht; · cases ht
    cases pd <;> try cases ‹Reg›
    all_goals try (apply empty_elim_pure; assumption)
    all_goals cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
    all_goals pure_ins ht

end LeanQbe.T.Arm64