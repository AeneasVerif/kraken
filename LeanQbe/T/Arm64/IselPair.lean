/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.AArch64.Syntax
public import LeanQbe.T.Arm64.IselPairSpec

/-!
# AArch64 Post-ISel Adjacent `STR`/`LDR` → `STP`/`LDP` Pairing Specs (`IselPair`)

Re-exports `LeanQbe.T.Arm64.IselPairSpec` (`pairDirs`, `PairChunk`, `pairChunks`) and provides
structural inversion specs (`SelfOrrSpec`, `PairStep3IdxSpec`, `DupUbfmAddSpec`), pairing
classification predicates (`isPairMemDir`, `isPairMidDir`), and chunk/block characterization
theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64

private theorem opt_none_ne_some {α : Type} {P : Prop} {x : α} (h : (none : Option α) = some x) :
    P := nomatch h

private theorem bool_false_ne_true {P : Prop} (h : false = true) : P := nomatch h

private theorem ite_some_eq {α : Type} {P : Prop} [Decidable P] {x y : α}
    (h : (if P then some x else none) = some y) : P ∧ x = y :=
  if hp : P then ⟨hp, Option.some.inj (by rwa [ite_eq_left hp] at h)⟩
  else opt_none_ne_some (by rwa [ite_eq_right hp] at h)

private theorem ite_opt_eq_some {α : Type} {P : Prop} [Decidable P] {o : Option α} {y : α}
    (h : (if P then o else none) = some y) : P ∧ o = some y :=
  if hp : P then ⟨hp, by rwa [ite_eq_left hp] at h⟩
  else opt_none_ne_some (by rwa [ite_eq_right hp] at h)

private theorem ite_elim_eq {α : Type} {P : Prop} [Decidable P] {a b y : α}
    (h : (if P then a else b) = y) : (P ∧ a = y) ∨ (¬P ∧ b = y) :=
  if hp : P then .inl ⟨hp, by rwa [ite_eq_left hp] at h⟩
  else .inr ⟨hp, by rwa [ite_eq_right hp] at h⟩

private theorem flatMap_single (f : PairChunk → List Directive) (hf : ∀ d, f (.single d) = [d])
    (ds : List Directive) : (ds.map PairChunk.single).flatMap f = ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    change f (.single d) ++ (rest.map PairChunk.single).flatMap f = d :: rest; rw [hf d, ih]; rfl

private theorem pairChunksAux_orig (fuel : Nat) (ds : List Directive) :
    (pairChunksAux fuel ds).flatMap PairChunk.orig = ds := by
  induction fuel generalizing ds with
  | zero => exact flatMap_single PairChunk.orig (fun _ => rfl) ds
  | succ f ih => match ds with
    | [] | [_] => rfl
    | [d1, d2] =>
      dsimp only [pairChunksAux]; split <;> simp only [List.flatMap_cons, List.flatMap_nil] <;> rfl
    | d1 :: d2 :: d3 :: rest =>
      dsimp only [pairChunksAux]
      repeat' (first | split | (rw [List.flatMap_cons]; dsimp only [PairChunk.orig]))
      all_goals simp only [List.cons_append, List.nil_append, ih, List.take_append_drop]

private theorem pairChunksAux_paired (fuel : Nat) (ds : List Directive) :
    (pairChunksAux fuel ds).flatMap PairChunk.out = pairDirsAux fuel ds := by
  induction fuel generalizing ds with
  | zero => exact flatMap_single PairChunk.out (fun _ => rfl) ds
  | succ f ih => match ds with
    | [] | [_] => rfl
    | [d1, d2] =>
      dsimp only [pairChunksAux, pairDirsAux]; split <;> rename_i hs <;>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] <;>
        dsimp only [PairChunk.out] <;> rw [hs] <;> rfl
    | d1 :: d2 :: d3 :: rest =>
      dsimp only [pairChunksAux, pairDirsAux]
      repeat' (first | split | (rw [List.flatMap_cons]; dsimp only [PairChunk.out]))
      all_goals simp_all only [List.cons_append, List.nil_append, reduceCtorEq,
        Option.some.injEq, Prod.mk.injEq]

public theorem pairChunks_orig (ds : List Directive) :
    (pairChunks ds).flatMap PairChunk.orig = ds := by
  cases ds with | nil => rfl | cons _ _ => exact pairChunksAux_orig _ _

public theorem pairChunks_paired (ds : List Directive) :
    (pairChunks ds).flatMap PairChunk.out = pairDirs ds := by
  cases ds with | nil => rfl | cons _ _ => exact pairChunksAux_paired _ _

private theorem mkUnindexedImm_of_unindexedImm {a : AddrExpr} {b : RegOrSp .W64} {o : Int64}
    (h : unindexedImm? a = some (b, o)) : a = mkUnindexedImm b o := by
  rcases a with ⟨base, off⟩; cases off with
  | reg _ => exact opt_none_ne_some h
  | imm ia =>
    rcases ia with ⟨imm, idx⟩; cases imm <;> cases idx <;>
      first
        | exact opt_none_ne_some h
        | (rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩; rfl)

public theorem mkIndexedAddr_of_indexedAddr {a : AddrExpr} {rb ri : XReg} {zext : Bool}
    {amt : MemExtendAmount} (h : indexedAddr? a = some (rb, ri, zext, amt)) :
    a = mkIndexedAddr rb ri zext amt := by
  rcases a with ⟨⟨b⟩, off⟩; cases b with
  | SP => exact opt_none_ne_some h
  | reg _ =>
    cases off with
    | imm _ => exact opt_none_ne_some h
    | reg mr =>
      rcases mr with ⟨⟨w, ⟨xr⟩⟩, ⟨ty, a'⟩⟩
      cases w <;> cases xr <;> cases ty <;>
        first | exact opt_none_ne_some h | (cases Option.some.inj h; rfl)

private theorem unindexed_map_some {α : Type} {f : RegOrSp .W64 → Int64 → α} {a : AddrExpr} {x : α}
    (h : (match unindexedImm? a with | some (b, o) => some (f b o) | none => none) = some x) :
    ∃ b o, a = mkUnindexedImm b o ∧ f b o = x := by
  cases hi : unindexedImm? a with
  | none => rw [hi] at h; exact opt_none_ne_some h
  | some p =>
    rcases p with ⟨b, o⟩; rw [hi] at h
    exact ⟨b, o, mkUnindexedImm_of_unindexedImm hi, Option.some.inj h⟩

public theorem pairCand_toDir {d : Directive} {c : PairCand} (h : pairCand? d = some c) :
    d = c.toDir := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩; induction op with
    | STR s a => obtain ⟨b, o, rfl, rfl⟩ := unindexed_map_some h; rfl
    | LDR r src =>
      cases src with
      | lit _ => exact opt_none_ne_some h
      | addr a => obtain ⟨b, o, rfl, rfl⟩ := unindexed_map_some h; rfl
    | _ => exact opt_none_ne_some h
  | _ => exact opt_none_ne_some h

private theorem pairCand_props {d : Directive} {c : PairCand} (h : pairCand? d = some c) :
    (∃ i, d = .instr i) ∧ isPairMidDir d = true ∧ isPairMemDir d = true := by
  rw [pairCand_toDir h]; cases c <;> exact ⟨⟨_, rfl⟩, rfl, rfl⟩

public theorem pairCand_isPairMemDir {d : Directive} {c : PairCand} (h : pairCand? d = some c) :
    isPairMemDir d = true := (pairCand_props h).2.2

private theorem pairStoreAux_isInstr {w : RegWidth} {s1 s2 : RegOrZr w}
    {b1 b2 : RegOrSp .W64} {o1 o2 : Int64} {dp : Directive}
    (h : pairStoreAux? w s1 b1 o1 s2 b2 o2 = some dp) : ∃ ip, dp = .instr ip := by
  delta pairStoreAux? at h; obtain ⟨_, hm⟩ := ite_opt_eq_some h
  cases ho : pairOffsets? w o1 o2 with
  | none => rw [ho] at hm; exact opt_none_ne_some hm
  | some p => rcases p with ⟨_, _⟩; rw [ho] at hm; exact ⟨_, (Option.some.inj hm).symm⟩

private theorem pairLoadAux_isInstr {w : RegWidth} {r1 r2 : RegOrZr w}
    {b1 b2 : RegOrSp .W64} {o1 o2 : Int64} {dp : Directive}
    (h : pairLoadAux? w r1 b1 o1 r2 b2 o2 = some dp) : ∃ ip, dp = .instr ip := by
  delta pairLoadAux? at h; obtain ⟨_, hm⟩ := ite_opt_eq_some h
  cases ho : pairOffsets? w o1 o2 with
  | none => rw [ho] at hm; exact opt_none_ne_some hm
  | some p => rcases p with ⟨_, _⟩; rw [ho] at hm; exact ⟨_, (Option.some.inj hm).symm⟩

private theorem mkSelfMov32_isPairMemDir (d : XReg) : isPairMemDir (mkSelfMov32 d) = true := by
  change (isSelfMov32 (mkSelfMov32 d) || isSelfUbfm64 (mkSelfMov32 d)) = true
  rw [show isSelfMov32 (mkSelfMov32 d) = true from decide_eq_true ⟨rfl, rfl⟩]; rfl

private theorem mkSelfUbfm64_isPairMemDir (d : XReg) {imms : Nat} (hle : imms ≤ 63) :
    isPairMemDir (mkSelfUbfm64 d imms) = true := by
  change (isSelfMov32 (mkSelfUbfm64 d imms) || isSelfUbfm64 (mkSelfUbfm64 d imms)) = true
  rw [show isSelfUbfm64 (mkSelfUbfm64 d imms) = true from decide_eq_true ⟨rfl, hle⟩, Bool.or_true]

public theorem isSelfMov32Reg_props {d : XReg} {dir : Directive} (h : isSelfMov32Reg d dir = true) :
    dir = mkSelfMov32 d ∧ (∃ i, dir = .instr i) ∧ isPairMemDir dir = true := by
  cases dir with
  | instr ins =>
    rcases ins with ⟨_, op⟩; induction op with
    | @ORR_s w dst rn sr =>
      cases w with | W64 => exact bool_false_ne_true h | W32 =>
      rcases dst with ⟨rd⟩; rcases rn with ⟨rn0⟩; rcases sr with ⟨⟨rs⟩, amt, shft⟩
      cases rd <;> cases rn0 <;> cases rs <;> cases shft <;>
        first | exact bool_false_ne_true h |
          (rcases of_decide_eq_true h with ⟨rfl, rfl, rfl⟩
           exact ⟨rfl, ⟨_, rfl⟩, mkSelfMov32_isPairMemDir _⟩)
    | _ => first | exact bool_false_ne_true h | (cases ‹RegWidth› <;> exact bool_false_ne_true h)
  | _ => exact bool_false_ne_true h

public theorem selfUbfm64Imms_props {d : XReg} {dir : Directive} {imms : Nat}
    (h : selfUbfm64Imms? d dir = some imms) :
    dir = mkSelfUbfm64 d imms ∧ imms ≤ 63 ∧ (∃ i, dir = .instr i) ∧
    isPairMemDir dir = true := by
  cases dir with
  | instr ins =>
    rcases ins with ⟨_, op⟩; induction op with
    | @UBFM w dst rn immr imms0 =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; rcases rn with ⟨rn0⟩; cases rd <;> cases rn0 <;> cases immr <;>
        first | exact opt_none_ne_some h |
          (rcases ite_some_eq h with ⟨⟨rfl, rfl, hle⟩, rfl⟩
           exact ⟨rfl, hle, ⟨_, rfl⟩, mkSelfUbfm64_isPairMemDir _ hle⟩)
    | _ => first | exact opt_none_ne_some h | (cases ‹RegWidth› <;> exact opt_none_ne_some h)
  | _ => exact opt_none_ne_some h

/-- Structural characterization of `selfOrrStep? d1 d2 = some dp`. -/
public inductive SelfOrrSpec : Directive → Directive → Directive → Prop where
  | and_mov32 (d : XReg) (rn : RegOrZr .W64) (imm : Int64)
      (h0 : 0 ≤ imm.toInt) (hlt : imm.toInt < 2 ^ 32) :
      SelfOrrSpec (.instr ⟨.W64, .AND_i (.low (.reg d) .W64) rn (.int64 imm)⟩)
        (mkSelfMov32 d) (.instr ⟨.W64, .AND_i (.low (.reg d) .W64) rn (.int64 imm)⟩)
  | ubfm_extract_mov32 (d : XReg) (rn : RegOrZr .W64) (immr imms : Nat)
      (hle : immr ≤ imms) (h63 : imms ≤ 63) (h32 : imms < immr + 32) :
      SelfOrrSpec (.instr ⟨.W64, .UBFM (.low (.reg d) .W64) rn immr imms⟩)
        (mkSelfMov32 d) (.instr ⟨.W64, .UBFM (.low (.reg d) .W64) rn immr imms⟩)
  | ubfm_lsl_mov32 (d : XReg) (rn : RegOrZr .W64) (immr imms : Nat)
      (h33 : 33 ≤ immr) (h63 : immr ≤ 63) (h1 : imms + 1 = immr) :
      SelfOrrSpec (.instr ⟨.W64, .UBFM (.low (.reg d) .W64) rn immr imms⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .UBFM (.low (.reg d) .W32) (regOrZr32 rn) (immr - 32) (imms - 32)⟩)
  | ubfm_lsr_mov32 (d : XReg) (rn : RegOrZr .W64) (immr : Nat)
      (h1 : 1 ≤ immr) (h31 : immr ≤ 31) :
      SelfOrrSpec (.instr ⟨.W64, .UBFM (.low (.reg d) .W64) rn immr 63⟩) (mkSelfMov32 d)
        (.instr ⟨.W64, .UBFM (.low (.reg d) .W64) rn immr (immr + 31)⟩)
  | add_imm_mov32 (d rn : XReg) (imv : Int64) (sh : ImmShift) :
      SelfOrrSpec (.instr ⟨.W64, .ADD_e (.low (.reg d) .W64) (.low (.reg rn) .W64)
        (.imm { imm := .int64 imv, shift := sh })⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .ADD_e (.low (.reg d) .W32) (.low (.reg rn) .W32)
          (.imm { imm := .int64 imv, shift := sh })⟩)
  | add_uxtw_mov32 (d rn : XReg) (rm : RegOrZr .W32) (amt : ExtendAmount) :
      SelfOrrSpec (.instr ⟨.W64, .ADD_e (.low (.reg d) .W64) (.low (.reg rn) .W64)
        (.ext { reg := ⟨.W32, rm⟩, ext := { type := .UXTW, amount := amt } })⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .ADD_s (.low (.reg d) .W32) (.low (.reg rn) .W32)
          { reg := rm, amount := extAmtToInt64 amt, shift := .LSL }⟩)
  | sub_imm_mov32 (d rn : XReg) (imv : Int64) (sh : ImmShift) :
      SelfOrrSpec (.instr ⟨.W64, .SUB_e (.low (.reg d) .W64) (.low (.reg rn) .W64)
        (.imm { imm := .int64 imv, shift := sh })⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .SUB_e (.low (.reg d) .W32) (.low (.reg rn) .W32)
          (.imm { imm := .int64 imv, shift := sh })⟩)
  | add_s_mov32 (d : XReg) (rn rm : RegOrZr .W64) (amt : Int64)
      (h0 : 0 ≤ amt.toInt) (h32 : amt.toInt < 32) :
      SelfOrrSpec (.instr ⟨.W64, .ADD_s (.low (.reg d) .W64) rn
        { reg := rm, amount := amt, shift := .LSL }⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .ADD_s (.low (.reg d) .W32) (regOrZr32 rn)
          { reg := regOrZr32 rm, amount := amt, shift := .LSL }⟩)
  | sub_s_mov32 (d : XReg) (rn rm : RegOrZr .W64) (amt : Int64)
      (h0 : 0 ≤ amt.toInt) (h32 : amt.toInt < 32) :
      SelfOrrSpec (.instr ⟨.W64, .SUB_s (.low (.reg d) .W64) rn
        { reg := rm, amount := amt, shift := .LSL }⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .SUB_s (.low (.reg d) .W32) (regOrZr32 rn)
          { reg := regOrZr32 rm, amount := amt, shift := .LSL }⟩)
  | and_s_mov32 (d : XReg) (rn rm : RegOrZr .W64) (amt : Int64)
      (h0 : 0 ≤ amt.toInt) (h32 : amt.toInt < 32) :
      SelfOrrSpec (.instr ⟨.W64, .AND_s (.low (.reg d) .W64) rn
        { reg := rm, amount := amt, shift := .LSL }⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .AND_s (.low (.reg d) .W32) (regOrZr32 rn)
          { reg := regOrZr32 rm, amount := amt, shift := .LSL }⟩)
  | eor_s_mov32 (d : XReg) (rn rm : RegOrZr .W64) (amt : Int64)
      (h0 : 0 ≤ amt.toInt) (h32 : amt.toInt < 32) :
      SelfOrrSpec (.instr ⟨.W64, .EOR_s (.low (.reg d) .W64) rn
        { reg := rm, amount := amt, shift := .LSL }⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .EOR_s (.low (.reg d) .W32) (regOrZr32 rn)
          { reg := regOrZr32 rm, amount := amt, shift := .LSL }⟩)
  | orr_i1_mov32 (d : XReg) (rn : RegOrZr .W64) (imm : Int64) (h1 : imm.toInt = 1) :
      SelfOrrSpec (.instr ⟨.W64, .ORR_i (.low (.reg d) .W64) rn (.int64 imm)⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .ORR_i (.low (.reg d) .W32) (regOrZr32 rn) (.int64 1)⟩)
  | csinc_mov32 (d : XReg) (rn rm : RegOrZr .W64) (cc : CondCode) :
      SelfOrrSpec (.instr ⟨.W64, .CSINC (.low (.reg d) .W64) rn rm cc⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .CSINC (.low (.reg d) .W32) (regOrZr32 rn) (regOrZr32 rm) cc⟩)
  | cset_ubfm (d : XReg) (cc : CondCode) (imms : Nat) (h63 : imms ≤ 63) :
      SelfOrrSpec (.instr ⟨.W64, .CSINC (.low (.reg d) .W64) (.low .XZR .W64) (.low .XZR .W64) cc⟩)
        (mkSelfUbfm64 d imms)
        (.instr ⟨.W64, .CSINC (.low (.reg d) .W64) (.low .XZR .W64) (.low .XZR .W64) cc⟩)
  | csel_mov32 (d : XReg) (rn rm : RegOrZr .W64) (cc : CondCode) :
      SelfOrrSpec (.instr ⟨.W64, .CSEL (.low (.reg d) .W64) rn rm cc⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .CSEL (.low (.reg d) .W32) (regOrZr32 rn) (regOrZr32 rm) cc⟩)
  | csinv_mov32 (d : XReg) (rn rm : RegOrZr .W64) (cc : CondCode) :
      SelfOrrSpec (.instr ⟨.W64, .CSINV (.low (.reg d) .W64) rn rm cc⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .CSINV (.low (.reg d) .W32) (regOrZr32 rn) (regOrZr32 rm) cc⟩)
  | csneg_mov32 (d : XReg) (rn rm : RegOrZr .W64) (cc : CondCode) :
      SelfOrrSpec (.instr ⟨.W64, .CSNEG (.low (.reg d) .W64) rn rm cc⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .CSNEG (.low (.reg d) .W32) (regOrZr32 rn) (regOrZr32 rm) cc⟩)
  | orr_mov32 (d : XReg) (rn rm : RegOrZr .W64) (amt : Int64)
      (h0 : 0 ≤ amt.toInt) (h32 : amt.toInt < 32) :
      SelfOrrSpec (.instr ⟨.W64, .ORR_s (.low (.reg d) .W64) rn
        { reg := rm, amount := amt, shift := .LSL }⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .ORR_s (.low (.reg d) .W32) (regOrZr32 rn)
          { reg := regOrZr32 rm, amount := amt, shift := .LSL }⟩)
  | orr_ubfm (d : XReg) (rn : RegOrZr .W64) (imms : Nat) (h63 : imms ≤ 63) :
      SelfOrrSpec (.instr ⟨.W64, .ORR_s (.low (.reg d) .W64) (.low .XZR .W64)
        { reg := rn, amount := 0, shift := .LSL }⟩) (mkSelfUbfm64 d imms)
        (.instr ⟨.W64, .UBFM (.low (.reg d) .W64) rn 0 imms⟩)
  | movz_mov32 (d : XReg) (imm : Int64) (h0 : 0 ≤ imm.toInt) (h65k : imm.toInt < 65536) :
      SelfOrrSpec (.instr ⟨.W64, .MOVZ (.low (.reg d) .W64) (.int64 imm) .LSL0⟩)
        (mkSelfMov32 d) (.instr ⟨.W64, .MOVZ (.low (.reg d) .W64) (.int64 imm) .LSL0⟩)
  | movz_ubfm (d : XReg) (imm : Int64) (imms : Nat) (h0 : 0 ≤ imm.toInt) (h65k : imm.toInt < 65536)
      (h63 : imms ≤ 63) (hlt : imm.toInt < 2 ^ (imms + 1)) :
      SelfOrrSpec (.instr ⟨.W64, .MOVZ (.low (.reg d) .W64) (.int64 imm) .LSL0⟩)
        (mkSelfUbfm64 d imms) (.instr ⟨.W64, .MOVZ (.low (.reg d) .W64) (.int64 imm) .LSL0⟩)
  | ldrb_ubfm (d : XReg) (a : AddrExpr) (imms : Nat)
      (ha : isPureUnindexedAddr a = true) (h63 : imms ≤ 63) (h7 : 7 ≤ imms) :
      SelfOrrSpec (.instr ⟨.W32, .LDRB (.low (.reg d) .W32) a⟩)
        (mkSelfUbfm64 d imms) (.instr ⟨.W32, .LDRB (.low (.reg d) .W32) a⟩)
  | ldrh_ubfm (d : XReg) (a : AddrExpr) (imms : Nat)
      (ha : isPureUnindexedAddr a = true) (h63 : imms ≤ 63) (h15 : 15 ≤ imms) :
      SelfOrrSpec (.instr ⟨.W32, .LDRH (.low (.reg d) .W32) a⟩)
        (mkSelfUbfm64 d imms) (.instr ⟨.W32, .LDRH (.low (.reg d) .W32) a⟩)

public theorem selfOrrStep_spec {d1 d2 dp : Directive} (h : selfOrrStep? d1 d2 = some dp) :
    SelfOrrSpec d1 d2 dp := by
  cases d1 with
  | instr ins =>
    rcases ins with ⟨_, op⟩; induction op with
    | LDRB dst a =>
      rcases dst with ⟨rd⟩; cases rd with | XZR => exact opt_none_ne_some h | reg d =>
      obtain ⟨ha, h'⟩ := ite_opt_eq_some h
      cases hu : selfUbfm64Imms? d d2 with
      | none => rw [hu] at h'; exact opt_none_ne_some h'
      | some imms =>
        rw [hu] at h'; obtain ⟨h7, rfl⟩ := ite_some_eq h'
        obtain ⟨rfl, h63, _, _⟩ := selfUbfm64Imms_props hu; exact .ldrb_ubfm d a imms ha h63 h7
    | LDRH dst a =>
      rcases dst with ⟨rd⟩; cases rd with | XZR => exact opt_none_ne_some h | reg d =>
      obtain ⟨ha, h'⟩ := ite_opt_eq_some h
      cases hu : selfUbfm64Imms? d d2 with
      | none => rw [hu] at h'; exact opt_none_ne_some h'
      | some imms =>
        rw [hu] at h'; obtain ⟨h15, rfl⟩ := ite_some_eq h'
        obtain ⟨rfl, h63, _, _⟩ := selfUbfm64Imms_props hu; exact .ldrh_ubfm d a imms ha h63 h15
    | @AND_i w dst rn ce =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; cases rd <;> cases ce <;>
        first
          | exact opt_none_ne_some h
          | (rename_i d imm; rcases ite_some_eq h with ⟨⟨h0, hlt, hm⟩, rfl⟩
             rw [(isSelfMov32Reg_props hm).1]; exact .and_mov32 d rn imm h0 hlt)
    | @UBFM w dst rn immr imms =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; cases rd with | XZR => exact opt_none_ne_some h | reg d =>
      rcases ite_elim_eq h with ⟨⟨hle, h63, h32, hm⟩, h⟩ | ⟨_, h⟩
      · cases Option.some.inj h; rw [(isSelfMov32Reg_props hm).1]
        exact .ubfm_extract_mov32 d rn immr imms hle h63 h32
      · rcases ite_elim_eq h with ⟨⟨h33, h63, h1, hm⟩, h⟩ | ⟨_, h⟩
        · cases Option.some.inj h; rw [(isSelfMov32Reg_props hm).1]
          exact .ubfm_lsl_mov32 d rn immr imms h33 h63 h1
        · rcases ite_some_eq h with ⟨⟨h1, h31, rfl, hm⟩, rfl⟩
          rw [(isSelfMov32Reg_props hm).1]; exact .ubfm_lsr_mov32 d rn immr h1 h31
    | @ADD_e w dst src rhs =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; rcases src with ⟨rn⟩
      cases rd with | SP => exact opt_none_ne_some h | reg d =>
      cases rn with | SP => exact opt_none_ne_some h | reg rn =>
      cases rhs with
      | imm im =>
        rcases im with ⟨ce, sh⟩
        cases ce <;> first | exact opt_none_ne_some h |
          (obtain ⟨hm, rfl⟩ := ite_some_eq h; rw [(isSelfMov32Reg_props hm).1]
           exact .add_imm_mov32 d rn _ sh)
      | ext ex =>
        rcases ex with ⟨⟨ew, rm⟩, ⟨et, amt⟩⟩
        cases ew <;> cases et <;> first | exact opt_none_ne_some h |
          (obtain ⟨hm, rfl⟩ := ite_some_eq h; rw [(isSelfMov32Reg_props hm).1]
           exact .add_uxtw_mov32 d rn rm amt)
    | @SUB_e w dst src rhs =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; rcases src with ⟨rn⟩
      cases rd with | SP => exact opt_none_ne_some h | reg d =>
      cases rn with | SP => exact opt_none_ne_some h | reg rn =>
      cases rhs with
      | ext _ => exact opt_none_ne_some h
      | imm im =>
        rcases im with ⟨ce, sh⟩
        cases ce <;> first | exact opt_none_ne_some h |
          (obtain ⟨hm, rfl⟩ := ite_some_eq h; rw [(isSelfMov32Reg_props hm).1]
           exact .sub_imm_mov32 d rn _ sh)
    | @ADD_s w dst rn sr =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; rcases sr with ⟨rm, amt, sh⟩
      cases rd <;> cases sh <;> first | exact opt_none_ne_some h |
        (rcases ite_some_eq h with ⟨⟨h0, h32, hm⟩, rfl⟩; rw [(isSelfMov32Reg_props hm).1]
         exact .add_s_mov32 _ rn rm amt h0 h32)
    | @SUB_s w dst rn sr =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; rcases sr with ⟨rm, amt, sh⟩
      cases rd <;> cases sh <;> first | exact opt_none_ne_some h |
        (rcases ite_some_eq h with ⟨⟨h0, h32, hm⟩, rfl⟩; rw [(isSelfMov32Reg_props hm).1]
         exact .sub_s_mov32 _ rn rm amt h0 h32)
    | @AND_s w dst rn sr =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; rcases sr with ⟨rm, amt, sh⟩
      cases rd <;> cases sh <;> first | exact opt_none_ne_some h |
        (rcases ite_some_eq h with ⟨⟨h0, h32, hm⟩, rfl⟩; rw [(isSelfMov32Reg_props hm).1]
         exact .and_s_mov32 _ rn rm amt h0 h32)
    | @EOR_s w dst rn sr =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; rcases sr with ⟨rm, amt, sh⟩
      cases rd <;> cases sh <;> first | exact opt_none_ne_some h |
        (rcases ite_some_eq h with ⟨⟨h0, h32, hm⟩, rfl⟩; rw [(isSelfMov32Reg_props hm).1]
         exact .eor_s_mov32 _ rn rm amt h0 h32)
    | @ORR_i w dst rn ce =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; cases rd <;> cases ce <;> first | exact opt_none_ne_some h |
        (rcases ite_some_eq h with ⟨⟨h1, hm⟩, rfl⟩; rw [(isSelfMov32Reg_props hm).1]
         exact .orr_i1_mov32 _ rn _ h1)
    | @CSINC w dst rn rm cc =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; cases rd with | XZR => exact opt_none_ne_some h | reg d =>
      rcases ite_elim_eq h with ⟨hm, h⟩ | ⟨_, h⟩
      · cases Option.some.inj h; rw [(isSelfMov32Reg_props hm).1]; exact .csinc_mov32 d rn rm cc
      · rcases ite_some_eq h with ⟨⟨rfl, rfl, hus⟩, rfl⟩
        obtain ⟨imms, hu⟩ := Option.isSome_iff_exists.mp hus
        obtain ⟨rfl, h63, _, _⟩ := selfUbfm64Imms_props hu; exact .cset_ubfm d cc imms h63
    | @CSEL w dst rn rm cc =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; cases rd with | XZR => exact opt_none_ne_some h | reg d =>
      obtain ⟨hm, rfl⟩ := ite_some_eq h; rw [(isSelfMov32Reg_props hm).1]
      exact .csel_mov32 d rn rm cc
    | @CSINV w dst rn rm cc =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; cases rd with | XZR => exact opt_none_ne_some h | reg d =>
      obtain ⟨hm, rfl⟩ := ite_some_eq h; rw [(isSelfMov32Reg_props hm).1]
      exact .csinv_mov32 d rn rm cc
    | @CSNEG w dst rn rm cc =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; cases rd with | XZR => exact opt_none_ne_some h | reg d =>
      obtain ⟨hm, rfl⟩ := ite_some_eq h; rw [(isSelfMov32Reg_props hm).1]
      exact .csneg_mov32 d rn rm cc
    | @ORR_s w dst rn sr =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; rcases sr with ⟨srR, amt, sh⟩
      cases rd <;> cases sh <;>
        first
          | exact opt_none_ne_some h
          | (rename_i d
             rcases ite_elim_eq h with ⟨⟨h0, h32, hm⟩, h⟩ | ⟨_, h⟩
             · cases Option.some.inj h; rw [(isSelfMov32Reg_props hm).1]
               exact .orr_mov32 d rn srR amt h0 h32
             · obtain ⟨⟨rfl, rfl⟩, h'⟩ := ite_opt_eq_some h
               cases hu : selfUbfm64Imms? d d2 with
               | none => rw [hu] at h'; exact opt_none_ne_some h'
               | some imms =>
                 rw [hu] at h'; cases Option.some.inj h'
                 obtain ⟨rfl, h63, _, _⟩ := selfUbfm64Imms_props hu; exact .orr_ubfm d srR imms h63)
    | @MOVZ w dst ce sh =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; cases rd <;> cases ce <;> cases sh <;>
        first
          | exact opt_none_ne_some h
          | (rename_i d imm; obtain ⟨⟨h0, h65k⟩, h'⟩ := ite_opt_eq_some h
             rcases ite_elim_eq h' with ⟨hm, h'⟩ | ⟨_, h'⟩
             · cases Option.some.inj h'; rw [(isSelfMov32Reg_props hm).1]
               exact .movz_mov32 d imm h0 h65k
             · cases hu : selfUbfm64Imms? d d2 with
               | none => rw [hu] at h'; exact opt_none_ne_some h'
               | some imms =>
                 rw [hu] at h'; obtain ⟨hlt, rfl⟩ := ite_some_eq h'
                 obtain ⟨rfl, h63, _, _⟩ := selfUbfm64Imms_props hu
                 exact .movz_ubfm d imm imms h0 h65k h63 hlt)
    | _ => first | exact opt_none_ne_some h | (cases ‹RegWidth› <;> exact opt_none_ne_some h)
  | _ => exact opt_none_ne_some h

public theorem selfOrrStep_props {d1 d2 dp : Directive} (h : selfOrrStep? d1 d2 = some dp) :
    (∃ ip, dp = .instr ip) ∧ (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧
    isPairMidDir d1 = true ∧ isPairMemDir d2 = true := by
  cases selfOrrStep_spec h with
  | and_mov32 d | ubfm_extract_mov32 d | ubfm_lsl_mov32 d | ubfm_lsr_mov32 d
  | add_imm_mov32 d | add_uxtw_mov32 d | sub_imm_mov32 d
  | add_s_mov32 d | sub_s_mov32 d | and_s_mov32 d | eor_s_mov32 d | orr_i1_mov32 d
  | csinc_mov32 d | csel_mov32 d | csinv_mov32 d | csneg_mov32 d | orr_mov32 d | movz_mov32 d =>
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, mkSelfMov32_isPairMemDir d⟩
  | cset_ubfm d _ _ h63 | orr_ubfm d _ _ h63 | movz_ubfm d _ _ _ _ h63
  | ldrb_ubfm d _ _ _ h63 | ldrh_ubfm d _ _ _ h63 =>
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, mkSelfUbfm64_isPairMemDir d h63⟩

public theorem pairStep_isInstr {d1 d2 dp : Directive} (h : pairStep? d1 d2 = some dp) :
    (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ ip, dp = .instr ip) := by
  have fb : selfOrrStep? d1 d2 = some dp →
      (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ ip, dp = .instr ip) := fun hs =>
    let ⟨hip, hi1, hi2, _, _⟩ := selfOrrStep_props hs; ⟨hi1, hi2, hip⟩
  delta pairStep? at h
  cases hc1 : pairCand? d1 with | none => rw [hc1] at h; exact fb h | some c1 =>
  rw [hc1] at h
  cases hc2 : pairCand? d2 with
  | none => rw [hc2] at h; cases c1 with | store w1 | load w1 => cases w1 <;> exact fb h
  | some c2 =>
    rw [hc2] at h
    cases c1 <;> cases c2 <;> rename_i w1 _ _ _ w2 _ _ _ <;> cases w1 <;> cases w2 <;>
      first
        | exact ⟨(pairCand_props hc1).1, (pairCand_props hc2).1, pairStoreAux_isInstr h⟩
        | exact ⟨(pairCand_props hc1).1, (pairCand_props hc2).1, pairLoadAux_isInstr h⟩
        | exact fb h

public theorem pairStep_isPairMemDir {d1 d2 dp : Directive} (h : pairStep? d1 d2 = some dp) :
    (isPairMemDir d1 = true ∨ isPairMidDir d1 = true) ∧ isPairMemDir d2 = true := by
  have fb : selfOrrStep? d1 d2 = some dp →
      (isPairMemDir d1 = true ∨ isPairMidDir d1 = true) ∧ isPairMemDir d2 = true := fun hs =>
    let ⟨_, _, _, hmid1, hm2⟩ := selfOrrStep_props hs; ⟨.inr hmid1, hm2⟩
  delta pairStep? at h
  cases hc1 : pairCand? d1 with | none => rw [hc1] at h; exact fb h | some c1 =>
  rw [hc1] at h
  cases hc2 : pairCand? d2 with
  | none => rw [hc2] at h; cases c1 with | store w1 | load w1 => cases w1 <;> exact fb h
  | some c2 => exact ⟨.inl (pairCand_isPairMemDir hc1), pairCand_isPairMemDir hc2⟩

private theorem pairAux_map_isInstr {x : Option Directive} {d2 dp1 dp2 : Directive}
    (h : x.map (d2, ·) = some (dp1, dp2)) (hi : ∀ dp, x = some dp → ∃ ip, dp = .instr ip) :
    dp1 = d2 ∧ ∃ ip2, dp2 = .instr ip2 := by
  rcases Option.map_eq_some_iff.mp h with ⟨q, hq, heq⟩
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨rfl, hi q hq⟩

private theorem mkAddIdxX16_props (rb ri : XReg) (zext : Bool) (amt : MemExtendAmount) :
    (∃ i, mkAddIdxX16 rb ri zext amt = .instr i) ∧
    isPairMidDir (mkAddIdxX16 rb ri zext amt) = true := by cases zext <;> exact ⟨⟨_, rfl⟩, rfl⟩

private theorem movImmDst_props {d : Directive} {r : XReg} (h : movImmDst? d = some r) :
    (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩; induction op with
    | @MOVZ w dst ce _ | @MOVN w dst ce _ =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩
      cases rd <;> cases ce <;> first | exact opt_none_ne_some h | exact ⟨⟨_, rfl⟩, rfl⟩
    | @ORR_i w dst rn ce =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; rcases rn with ⟨rn0⟩; cases rd <;> cases rn0 <;> cases ce <;>
        first | exact opt_none_ne_some h | exact ⟨⟨_, rfl⟩, rfl⟩
    | _ => first | exact opt_none_ne_some h | (cases ‹RegWidth› <;> exact opt_none_ne_some h)
  | _ => exact opt_none_ne_some h

private abbrev Step3Props (d1 d2 d3 dp1 dp2 : Directive) : Prop :=
  (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ i3, d3 = .instr i3) ∧
  (∃ ip1, dp1 = .instr ip1) ∧ (∃ ip2, dp2 = .instr ip2) ∧
  isPairMemDir d1 = true ∧ isPairMidDir d2 = true ∧ isPairMemDir d3 = true

private theorem pairStep3IdxAux_props {isStore : Bool} {w : RegWidth} {t1 : RegOrZr w}
    {a1 : AddrExpr} {d2 d3 dp1 dp2 : Directive}
    (h : pairStep3IdxAux? isStore w t1 a1 d2 d3 = some (dp1, dp2)) :
    (∃ i2, d2 = .instr i2) ∧ (∃ i3, d3 = .instr i3) ∧
    (∃ ip1, dp1 = .instr ip1) ∧ (∃ ip2, dp2 = .instr ip2) ∧
    isPairMidDir d2 = true ∧ isPairMemDir d3 = true := by
  delta pairStep3IdxAux? at h
  cases hi : indexedAddr? a1 with | none => rw [hi] at h; exact opt_none_ne_some h | some p =>
  rcases p with ⟨rb, ri, zext, amt⟩; rw [hi] at h
  cases hc3 : pairCand? d3 with | none => rw [hc3] at h; exact opt_none_ne_some h | some c3 =>
  rw [hc3] at h; obtain ⟨hcond, h'⟩ := ite_opt_eq_some h
  have hmid := hcond.1 ▸ mkAddIdxX16_props rb ri zext amt; have hc3p := pairCand_props hc3
  have hdp : dp1 = d2 ∧ ∃ ip2, dp2 = .instr ip2 := by
    cases isStore <;> cases w <;> cases c3 <;> rename_i w3 _ _ _ <;> cases w3 <;>
      first
        | exact opt_none_ne_some h'
        | exact pairAux_map_isInstr (ite_opt_eq_some h').2 (fun _ => pairStoreAux_isInstr)
        | exact pairAux_map_isInstr (ite_opt_eq_some h').2 (fun _ => pairLoadAux_isInstr)
  rcases hdp with ⟨rfl, hip2⟩; exact ⟨hmid.1, hc3p.1, hmid.1, hip2, hmid.2, hc3p.2.2⟩

/-- Structural characterization of `pairStep3Idx? d1 d2 d3 = some (dp1, dp2)`. -/
public inductive PairStep3IdxSpec (d2 d3 dp1 dp2 : Directive) : Directive → Prop where
  | str (w : RegWidth) (t1 : RegOrZr w) (a1 : AddrExpr)
      (h : pairStep3IdxAux? true w t1 a1 d2 d3 = some (dp1, dp2)) :
      PairStep3IdxSpec d2 d3 dp1 dp2 (.instr ⟨w, .STR t1 a1⟩)
  | ldr (w : RegWidth) (t1 : RegOrZr w) (a1 : AddrExpr)
      (h : pairStep3IdxAux? false w t1 a1 d2 d3 = some (dp1, dp2)) :
      PairStep3IdxSpec d2 d3 dp1 dp2 (.instr ⟨w, .LDR t1 (.addr a1)⟩)

public theorem pairStep3Idx_spec {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3Idx? d1 d2 d3 = some (dp1, dp2)) : PairStep3IdxSpec d2 d3 dp1 dp2 d1 := by
  cases d1 with
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op with
    | STR t1 a1 => exact .str _ t1 a1 h
    | LDR t1 src =>
      cases src with | lit _ => exact opt_none_ne_some h | addr a1 => exact .ldr _ t1 a1 h
    | _ => exact opt_none_ne_some h
  | _ => exact opt_none_ne_some h

private theorem pairStep3Idx_props {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3Idx? d1 d2 d3 = some (dp1, dp2)) : Step3Props d1 d2 d3 dp1 dp2 := by
  cases pairStep3Idx_spec h with
  | str _ _ _ ha | ldr _ _ _ ha =>
    obtain ⟨h2, h3, hp1, hp2, hm2, hm3⟩ := pairStep3IdxAux_props ha
    exact ⟨⟨_, rfl⟩, h2, h3, hp1, hp2, rfl, hm2, hm3⟩

private theorem pairStep3Mov_props {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3Mov? d1 d2 d3 = some (dp1, dp2)) : Step3Props d1 d2 d3 dp1 dp2 := by
  delta pairStep3Mov? at h
  cases hc1 : pairCand? d1 with | none => rw [hc1] at h; exact opt_none_ne_some h | some c1 =>
  rw [hc1] at h; cases hm : movImmDst? d2 with
  | none =>
    rw [hm] at h
    cases c1 with
    | store w1 => cases w1 <;> exact opt_none_ne_some h
    | load => exact opt_none_ne_some h
  | some _ =>
    rw [hm] at h; cases hc3 : pairCand? d3 with
    | none =>
      rw [hc3] at h
      cases c1 with
      | store w1 => cases w1 <;> exact opt_none_ne_some h
      | load => exact opt_none_ne_some h
    | some c3 =>
      rw [hc3] at h; have p1 := pairCand_props hc1; have p3 := pairCand_props hc3
      obtain ⟨hi2, hmid⟩ := movImmDst_props hm
      have hdp : dp1 = d2 ∧ ∃ ip2, dp2 = .instr ip2 := by
        cases c1 <;> cases c3 <;> rename_i w1 _ _ _ w3 _ _ _ <;> cases w1 <;> cases w3 <;>
          first
            | exact opt_none_ne_some h
            | exact pairAux_map_isInstr (ite_opt_eq_some h).2 (fun _ => pairStoreAux_isInstr)
      rcases hdp with ⟨rfl, hip2⟩; exact ⟨p1.1, hi2, p3.1, hi2, hip2, p1.2.2, hmid, p3.2.2⟩

private theorem pairStep3Mem_props {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3Mem? d1 d2 d3 = some (dp1, dp2)) : Step3Props d1 d2 d3 dp1 dp2 := by
  delta pairStep3Mem? at h
  cases hc1 : pairCand? d1 with | none => rw [hc1] at h; exact opt_none_ne_some h | some c1 =>
  rw [hc1] at h; cases hc2 : pairCand? d2 with
  | none =>
    rw [hc2] at h; cases c1 with | store w1 | load w1 => cases w1 <;> exact opt_none_ne_some h
  | some c2 =>
    rw [hc2] at h; cases hc3 : pairCand? d3 with
    | none =>
      rw [hc3] at h
      cases c1 <;> cases c2 <;> rename_i w1 _ _ _ _ _ _ _ <;> cases w1 <;> exact opt_none_ne_some h
    | some c3 =>
      rw [hc3] at h
      have p1 := pairCand_props hc1; have p2 := pairCand_props hc2; have p3 := pairCand_props hc3
      have hdp : dp1 = d2 ∧ ∃ ip2, dp2 = .instr ip2 := by
        cases c1 <;> cases c2 <;> cases c3 <;> rename_i w1 _ _ _ _ _ _ _ w3 _ _ _ <;>
          cases w1 <;> cases w3 <;>
          first
            | exact opt_none_ne_some h
            | exact pairAux_map_isInstr (ite_opt_eq_some h).2 (fun _ => pairStoreAux_isInstr)
            | exact pairAux_map_isInstr (ite_opt_eq_some h).2 (fun _ => pairLoadAux_isInstr)
      rcases hdp with ⟨rfl, hip2⟩; exact ⟨p1.1, p2.1, p3.1, p2.1, hip2, p1.2.2, p2.2.1, p3.2.2⟩

public theorem addImm64_eq {d : Directive} {rd rn : XReg} {imm : Int64}
    (h : addImm64? d = some (rd, rn, imm)) : d = mkAddImm64 rd rn imm := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op with
    | @ADD_e w dst src rhs =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
        rcases dst with ⟨rd0⟩; rcases src with ⟨rn0⟩
        cases rd0 <;> cases rn0 <;> cases rhs <;> try exact opt_none_ne_some h
        rename_i im; rcases im with ⟨ce, sh⟩
        cases ce <;> cases sh <;> first | exact opt_none_ne_some h | (cases Option.some.inj h; rfl)
    | _ => first | exact opt_none_ne_some h | (cases ‹RegWidth› <;> exact opt_none_ne_some h)
  | _ => exact opt_none_ne_some h

private theorem pairStep3Add_props {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3Add? d1 d2 d3 = some (dp1, dp2)) :
    (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ i3, d3 = .instr i3) ∧
    (∃ ip1, dp1 = .instr ip1) ∧ (∃ ip2, dp2 = .instr ip2) ∧
    isPairMidDir d1 = true ∧ isPairMemDir d2 = true ∧ isPairMidDir d2 = true ∧
    isPairMemDir d3 = true := by
  delta pairStep3Add? at h
  cases ha : addImm64? d1 with | none => rw [ha] at h; exact opt_none_ne_some h | some p =>
  rcases p with ⟨rd, rb, imm⟩; rw [ha] at h
  cases hc2 : pairCand? d2 with | none => rw [hc2] at h; exact opt_none_ne_some h | some c2 =>
  obtain ⟨hi2, hmid2, hmem2⟩ := pairCand_props hc2; rw [hc2] at h
  cases hc3 : pairCand? d3 with | none => rw [hc3] at h; exact opt_none_ne_some h | some c3 =>
  obtain ⟨hi3, _, hmem3⟩ := pairCand_props hc3; rw [hc3] at h
  obtain ⟨_, h⟩ := ite_opt_eq_some h
  have finish : ∀ {x : Option Directive}, x.map (d1, ·) = some (dp1, dp2) →
      (∀ dp, x = some dp → ∃ ip, dp = .instr ip) →
      (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ i3, d3 = .instr i3) ∧
      (∃ ip1, dp1 = .instr ip1) ∧ (∃ ip2, dp2 = .instr ip2) ∧
      isPairMidDir d1 = true ∧ isPairMemDir d2 = true ∧ isPairMidDir d2 = true ∧
      isPairMemDir d3 = true := fun hmap hi => by
    obtain ⟨q, hq, heq⟩ := Option.map_eq_some_iff.mp hmap
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rw [addImm64_eq ha]
    exact ⟨⟨_, rfl⟩, hi2, hi3, ⟨_, rfl⟩, hi q hq, rfl, hmem2, hmid2, hmem3⟩
  cases c2 <;> cases c3 <;> try exact opt_none_ne_some h
  · rcases ite_elim_eq h with ⟨_, h⟩ | ⟨_, h⟩
    · exact finish h (fun _ hq => (pairStep_isInstr hq).2.2)
    · exact finish (ite_opt_eq_some h).2 (fun _ hq => (pairStep_isInstr hq).2.2)
  · rcases ite_elim_eq h with ⟨_, h⟩ | ⟨_, h⟩
    · exact finish h (fun _ hq => (pairStep_isInstr hq).2.2)
    · exact finish (ite_opt_eq_some h).2 (fun _ hq => (pairStep_isInstr hq).2.2)

private theorem step3_lift {d1 d2 d3 dp1 dp2 : Directive} (p : Step3Props d1 d2 d3 dp1 dp2) :
    (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ i3, d3 = .instr i3) ∧
    (∃ ip1, dp1 = .instr ip1) ∧ (∃ ip2, dp2 = .instr ip2) ∧
    (isPairMemDir d1 = true ∨ isPairMidDir d1 = true ∧ isPairMemDir d2 = true) ∧
    isPairMidDir d2 = true ∧ isPairMemDir d3 = true :=
  let ⟨a, b, c, d, e, f, g, i⟩ := p; ⟨a, b, c, d, e, .inl f, g, i⟩

public theorem pairStep3_props {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3? d1 d2 d3 = some (dp1, dp2)) :
    (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ i3, d3 = .instr i3) ∧
    (∃ ip1, dp1 = .instr ip1) ∧ (∃ ip2, dp2 = .instr ip2) ∧
    (isPairMemDir d1 = true ∨ isPairMidDir d1 = true ∧ isPairMemDir d2 = true) ∧
    isPairMidDir d2 = true ∧ isPairMemDir d3 = true := by
  delta pairStep3? at h
  cases h1 : pairStep3Idx? d1 d2 d3 with
  | some _ => rw [h1] at h; cases Option.some.inj h; exact step3_lift (pairStep3Idx_props h1)
  | none =>
    rw [h1] at h
    cases h2 : pairStep3Mov? d1 d2 d3 with
    | some _ => rw [h2] at h; cases Option.some.inj h; exact step3_lift (pairStep3Mov_props h2)
    | none =>
      rw [h2] at h
      cases h3 : pairStep3Mem? d1 d2 d3 with
      | some _ => rw [h3] at h; cases Option.some.inj h; exact step3_lift (pairStep3Mem_props h3)
      | none =>
        rw [h3] at h; obtain ⟨a, b, c, d, e, f, g, i, j⟩ := pairStep3Add_props h
        exact ⟨a, b, c, d, e, .inr ⟨f, g⟩, i, j⟩

public theorem pairStep3_isInstr {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3? d1 d2 d3 = some (dp1, dp2)) :
    (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ i3, d3 = .instr i3) ∧
    (∃ ip1, dp1 = .instr ip1) ∧ (∃ ip2, dp2 = .instr ip2) := by
  obtain ⟨h1, h2, h3, hp1, hp2, _⟩ := pairStep3_props h; exact ⟨h1, h2, h3, hp1, hp2⟩

public theorem pairStep_not_label {d1 d2 dp : Directive}
    (h : pairStep? d1 d2 = some dp) (l : String) :
    d1 ≠ .label l ∧ d2 ≠ .label l ∧ dp ≠ .label l := by
  rcases pairStep_isInstr h with ⟨⟨_, hd1⟩, ⟨_, hd2⟩, ⟨_, hdp⟩⟩; rw [hd1, hd2, hdp]
  exact ⟨(fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e)⟩

public theorem pairStep3_not_label {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3? d1 d2 d3 = some (dp1, dp2)) (l : String) :
    d1 ≠ .label l ∧ d2 ≠ .label l ∧ d3 ≠ .label l ∧ dp1 ≠ .label l ∧ dp2 ≠ .label l := by
  rcases pairStep3_isInstr h with ⟨⟨_, hd1⟩, ⟨_, hd2⟩, ⟨_, hd3⟩, ⟨_, hp1⟩, ⟨_, hp2⟩⟩
  rw [hd1, hd2, hd3, hp1, hp2]
  exact ⟨(fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e),
    (fun e => nomatch e), (fun e => nomatch e)⟩

private theorem getLast_of_reverse_cons {α : Type} {l rev : List α} {x : α}
    (hr : l.reverse = x :: rev) (hne : l ≠ []) : l.getLast hne = x := by
  have h1 : l = rev.reverse ++ [x] := by simpa [List.reverse_cons] using congrArg List.reverse hr
  subst h1; simp

private theorem aluRW_props {d : Directive} {p : List XRegOrSp × Option XReg}
    (h : aluRW? d = some p) : (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op with
    | ADD_e dst _ rhs =>
      cases rhs with
      | ext _ => exact ⟨⟨_, rfl⟩, rfl⟩
      | imm im =>
        rcases im with ⟨imm, sh⟩
        cases imm with
        | lo12 _ => rcases dst with ⟨rx, _⟩; cases rx <;> exact opt_none_ne_some h
        | _ => exact ⟨⟨_, rfl⟩, rfl⟩
    | LDR _ src =>
      cases src with
      | addr _ => exact opt_none_ne_some h
      | lit l => cases l with | addr _ => exact opt_none_ne_some h | pool _ => exact ⟨⟨_, rfl⟩, rfl⟩
    | _ => first | exact opt_none_ne_some h | exact ⟨⟨_, rfl⟩, rfl⟩
  | _ => exact opt_none_ne_some h

private theorem pairMemPair_props {d : Directive} {p : PairMemPair}
    (h : pairMemPair? d = some p) : (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op <;> first | exact opt_none_ne_some h | exact ⟨⟨_, rfl⟩, rfl⟩
  | _ => exact opt_none_ne_some h

private theorem otherLoadRW_props {d : Directive} {p : List XRegOrSp × Option XReg}
    (h : otherLoadRW? d = some p) : (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op with
    | LDR _ src | LDRSW _ src =>
      cases src with | lit _ => exact opt_none_ne_some h | addr _ => exact ⟨⟨_, rfl⟩, rfl⟩
    | _ => first | exact opt_none_ne_some h | exact ⟨⟨_, rfl⟩, rfl⟩
  | _ => exact opt_none_ne_some h

private theorem pureMid_of_cases {d : Directive}
    (h : aluRW? d = none → pairCand? d = none → pairMemPair? d = none →
      otherLoadRW? d = none → False) :
    (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  cases ha : aluRW? d with | some _ => exact aluRW_props ha | none =>
  cases hc : pairCand? d with | some _ => have p := pairCand_props hc; exact ⟨p.1, p.2.1⟩ | none =>
  cases hp : pairMemPair? d with | some _ => exact pairMemPair_props hp | none =>
  cases ho : otherLoadRW? d with | some _ => exact otherLoadRW_props ho | none =>
  exact False.elim (h ha hc hp ho)

private theorem dirCommutesWithCand_props {c : PairCand} {d : Directive}
    (h : dirCommutesWithCand c d = true) : (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
  pureMid_of_cases fun ha hc hp ho => by
    delta dirCommutesWithCand at h; rw [ha, hc, hp, ho] at h; cases c <;> exact bool_false_ne_true h

private theorem dirNoReadReg_props {d : Directive} {x : XReg}
    (h : dirNoReadReg d x = true) : (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
  pureMid_of_cases fun ha hc hp ho => by
    delta dirNoReadReg at h; rw [ha, hc, hp, ho] at h; exact bool_false_ne_true h

private theorem dirNoWriteReg_props {d : Directive} {x : XReg}
    (h : dirNoWriteReg d x = true) : (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
  pureMid_of_cases fun ha hc hp ho => by
    delta dirNoWriteReg at h; rw [ha, hc, hp, ho] at h; exact bool_false_ne_true h

private theorem dirKillsReg_props {d : Directive} {x : XReg}
    (h : dirKillsReg d x = true) : (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
  pureMid_of_cases fun ha hc _ ho => by
    delta dirKillsReg at h; rw [ha, hc, ho] at h; exact bool_false_ne_true h

private theorem addIdxExpr_props {d : Directive} {p : XReg × XReg × XReg × Bool × MemExtendAmount}
    (h : addIdxExpr? d = some p) : (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op with
    | ADD_e dst rn rhs =>
      cases rhs with
      | ext _ => exact ⟨⟨_, rfl⟩, rfl⟩
      | imm _ =>
        cases ‹RegWidth› with
        | W32 => exact opt_none_ne_some h
        | W64 =>
          rcases dst with ⟨dx, _⟩; rcases rn with ⟨rx, _⟩
          cases dx <;> cases rx <;> exact opt_none_ne_some h
    | _ =>
      first | exact opt_none_ne_some h | exact ⟨⟨_, rfl⟩, rfl⟩ |
        (cases ‹RegWidth› <;> first | exact opt_none_ne_some h | exact ⟨⟨_, rfl⟩, rfl⟩)
  | _ => exact opt_none_ne_some h

private theorem validAnchorElem_props {xb : XReg} {anchor : Int64} {d : Directive}
    (h : validAnchorElem xb anchor d = true) : (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
  pureMid_of_cases fun ha hc _ _ => by
    delta validAnchorElem at h; rw [hc, ha] at h; exact bool_false_ne_true h

private theorem shiftAnchorDir_isInstr (ra xb : XReg) (anchor : Int64) {d : Directive}
    (hi : ∃ i, d = .instr i) : ∃ i, shiftAnchorDir ra xb anchor d = .instr i := by
  delta shiftAnchorDir
  cases pairCand? d with
  | none => exact hi
  | some c =>
    cases c with
    | store w src b o | load w src b o =>
      by_cases hb : (b == .low (.reg xb) .W64) = true
      · change ∃ i, (if (b == .low (.reg xb) .W64) = true then _ else d) = .instr i
        rw [ite_eq_left hb]; exact ⟨_, rfl⟩
      · change ∃ i, (if (b == .low (.reg xb) .W64) = true then _ else d) = .instr i
        rw [ite_eq_right hb]; exact hi

private theorem isPureMidElem_props {d : Directive} (h : isPureMidElem d = true) :
    (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
  pureMid_of_cases fun ha hc hp ho => by
    delta isPureMidElem at h; rw [ha, hc, hp, ho] at h; exact bool_false_ne_true h

private theorem pairGapSplit_props {orig : List Directive} {sink : Bool} {dp : Directive}
    {mid : List Directive} (h : pairGapSplit? orig = some (sink, dp, mid)) :
    (∃ i, dp = .instr i) ∧ (∀ d ∈ mid, (∃ i, d = .instr i) ∧ isPairMidDir d = true) := by
  rcases orig with _ | ⟨d1, tail⟩; · exact opt_none_ne_some h
  dsimp only [pairGapSplit?] at h; obtain ⟨_, h⟩ := ite_opt_eq_some h
  cases hrev : tail.reverse with
  | nil => rw [hrev] at h; exact opt_none_ne_some h
  | cons d2 midRev =>
    rw [hrev] at h; dsimp only at h
    cases hc1 : pairCand? d1 with | none => rw [hc1] at h; exact opt_none_ne_some h | some c1 =>
    rw [hc1] at h
    cases hc2 : pairCand? d2 with | none => rw [hc2] at h; exact opt_none_ne_some h | some c2 =>
    rw [hc2] at h
    cases hs : pairStep? d1 d2 with | none => rw [hs] at h; exact opt_none_ne_some h | some _ =>
    rw [hs] at h
    rcases ite_elim_eq h with ⟨h1, h⟩ | ⟨_, h⟩
    · rcases Prod.mk.inj (Option.some.inj h) with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨(pairStep_isInstr hs).2.2,
        fun d hd => dirCommutesWithCand_props (List.all_eq_true.mp h1 d hd)⟩
    · obtain ⟨h2, heq⟩ := ite_some_eq h
      rcases Prod.mk.inj heq with ⟨_, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
      exact ⟨(pairStep_isInstr hs).2.2,
        fun d hd => dirCommutesWithCand_props (List.all_eq_true.mp h2 d hd)⟩

private theorem pairLocalAux_isInstr (fuel : Nat) (ds : List Directive)
    (hi : ∀ d ∈ ds, ∃ i, d = .instr i) : ∀ d ∈ pairLocalAux fuel ds, ∃ i, d = .instr i := by
  induction fuel generalizing ds with
  | zero => exact hi
  | succ fuel ih => match ds with
    | [] => intro _ h; exact False.elim (List.not_mem_nil h)
    | [d0] =>
      intro x hx; rcases List.mem_cons.mp hx with rfl | h0
      · exact hi _ List.mem_cons_self
      · exact False.elim (List.not_mem_nil h0)
    | d1 :: d2 :: rest =>
      have htail : ∀ d ∈ d1 :: pairLocalAux fuel (d2 :: rest), ∃ i, d = .instr i := fun d hd =>
        (List.mem_cons.mp hd).elim (· ▸ hi _ List.mem_cons_self)
          (ih (d2 :: rest) (fun x hx => hi x (List.mem_cons_of_mem _ hx)) d)
      dsimp only [pairLocalAux]; cases hs : pairStep? d1 d2 with
      | some dp =>
        dsimp only; intro d hd; rcases List.mem_cons.mp hd with rfl | hr
        · exact (pairStep_isInstr hs).2.2
        · exact ih rest (fun x hx => hi x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) d hr
      | none =>
        dsimp only; cases findGapLen? (d1 :: d2 :: rest) with | none => exact htail | some len =>
        dsimp only; by_cases hlen : 3 ≤ len ∧ len ≤ (d1 :: d2 :: rest).length
        · rw [ite_eq_left hlen]
          cases hg : pairGapSplit? ((d1 :: d2 :: rest).take len) with
          | none => exact htail
          | some p =>
            rcases p with ⟨sink, dp, mid⟩; have hgp := pairGapSplit_props hg
            have hdrop : ∀ x ∈ (d1 :: d2 :: rest).drop len, ∃ i, x = .instr i :=
              fun x hx => hi x (List.mem_of_mem_drop hx)
            cases sink <;> dsimp only <;> intro d hd
            · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with (hm1 | rfl) | hr
              · exact ih mid (fun x hx => (hgp.2 x hx).1) d hm1
              · exact hgp.1
              · exact ih _ hdrop d hr
            · rcases List.mem_cons.mp hd with rfl | hr
              · exact hgp.1
              · exact ih _ (fun x hx => (List.mem_append.mp hx).elim
                  (fun h1 => (hgp.2 x h1).1) (hdrop x)) d hr
        · rw [ite_eq_right hlen]; exact htail

private theorem pairLocal_isInstr (ds : List Directive) (hi : ∀ d ∈ ds, ∃ i, d = .instr i) :
    ∀ d ∈ pairLocal ds, ∃ i, d = .instr i := pairLocalAux_isInstr ds.length ds hi

private theorem pairLocal2_isInstr (ds : List Directive) (hi : ∀ d ∈ ds, ∃ i, d = .instr i) :
    ∀ d ∈ pairLocal2 ds, ∃ i, d = .instr i :=
  pairLocal_isInstr (pairLocal ds) (pairLocal_isInstr ds hi)

private abbrev BlockProps (orig out : List Directive) : Prop :=
  2 ≤ orig.length ∧ 1 ≤ out.length ∧
  (∀ d ∈ orig, (∃ i, d = .instr i) ∧ isPairMidDir d = true) ∧
  (∀ d ∈ out, ∃ i, d = .instr i) ∧
  (∀ (hne : orig ≠ []), isPairMemDir (orig.getLast hne) = true)

private theorem pairWindow_props {orig out : List Directive} (h : pairWindow? orig = some out) :
    BlockProps orig out := by
  rcases orig with _ | ⟨d0, tail⟩; · exact opt_none_ne_some h
  dsimp only [pairWindow?] at h; obtain ⟨hlen, h⟩ := ite_opt_eq_some h
  cases hrev : (d0 :: tail).reverse with
  | nil =>
    have : ([] : List Directive).length = 0 := rfl
    rw [← hrev, List.length_reverse] at this; exact nomatch this
  | cons dLast initRev =>
    rw [hrev] at h; dsimp only at h; obtain ⟨hcond, h⟩ := ite_opt_eq_some h
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hcond
    rcases hcond with ⟨⟨_, ⟨cL, hcL⟩⟩, hall⟩; have hpL := pairCand_props hcL
    have horig : ∀ d ∈ d0 :: tail, (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
      fun d hd => isPureMidElem_props (List.all_eq_true.mp hall d hd)
    obtain ⟨hsz, rfl⟩ := ite_some_eq h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsz
    refine ⟨by omega, hsz.1, horig, pairLocal2_isInstr _ (fun d hd => (horig d hd).1),
      fun hne => by rw [getLast_of_reverse_cons hrev hne]; exact hpL.2.2⟩

private theorem pairDupAddIdx_props {orig out : List Directive}
    (h : pairDupAddIdx? orig = some out) : BlockProps orig out := by
  rcases orig with _ | ⟨dAdd1, rest⟩; · exact opt_none_ne_some h
  dsimp only [pairDupAddIdx?] at h; obtain ⟨hlen, h⟩ := ite_opt_eq_some h
  rcases hrev : rest.reverse with _ | ⟨dMem2, _ | ⟨dAdd2, _ | ⟨dMem1, preRev⟩⟩⟩ <;>
    try (rw [hrev] at h; exact opt_none_ne_some h)
  have hrest : rest = preRev.reverse ++ [dMem1, dAdd2, dMem2] := by
    simpa [List.reverse_cons, List.append_assoc] using congrArg List.reverse hrev
  rw [hrev] at h; dsimp only at h
  cases ha1 : addIdxExpr? dAdd1 with | none => rw [ha1] at h; exact opt_none_ne_some h | some p1 =>
  rcases p1 with ⟨rd1, rb1, ri1, z1, a1⟩; rw [ha1] at h
  cases ha2 : addIdxExpr? dAdd2 with | none => rw [ha2] at h; exact opt_none_ne_some h | some p2 =>
  rcases p2 with ⟨rd2, rb2, ri2, z2, a2⟩; rw [ha2] at h
  cases hc1 : pairCand? dMem1 with | none => rw [hc1] at h; exact opt_none_ne_some h | some c1 =>
  rw [hc1] at h
  cases hc2 : pairCand? dMem2 with
  | none => rw [hc2] at h; cases c1 <;> exact opt_none_ne_some h
  | some c2 =>
  rw [hc2] at h; obtain ⟨hcond, h⟩ := ite_opt_eq_some h
  have hpre : ∀ d ∈ preRev.reverse, (∃ i, d = .instr i) ∧ isPairMidDir d = true := fun d hd => by
    simp only [Bool.and_eq_true] at hcond
    have hm := List.all_eq_true.mp hcond.1.1.1.2 d hd
    simp only [Bool.and_eq_true] at hm; exact dirNoWriteReg_props hm.1.1
  have hpa1 := addIdxExpr_props ha1; have hpa2 := addIdxExpr_props ha2
  have hpc1 := pairCand_props hc1; have hpc2 := pairCand_props hc2
  have horig : ∀ d ∈ dAdd1 :: rest, (∃ i, d = .instr i) ∧ isPairMidDir d = true := fun d hd => by
    rw [hrest] at hd; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | hp | rfl | rfl | rfl <;>
      first | exact hpa1 | exact hpre d hp | exact ⟨hpc1.1, hpc1.2.1⟩ |
        exact hpa2 | exact ⟨hpc2.1, hpc2.2.1⟩
  have hlast : ∀ (hne : dAdd1 :: rest ≠ []),
      isPairMemDir ((dAdd1 :: rest).getLast hne) = true := fun hne => by
    have hr : (dAdd1 :: rest).reverse = dMem2 :: (dAdd2 :: dMem1 :: preRev ++ [dAdd1]) := by
      simp [List.reverse_cons, hrev]
    rw [getLast_of_reverse_cons hr hne]; exact hpc2.2.2
  have finish1 : ∀ {dp}, (∃ i, dp = .instr i) → out = dAdd1 :: (preRev.reverse ++ [dp]) →
      BlockProps (dAdd1 :: rest) out := fun {dp} hdp ho => by
    subst ho; refine ⟨by omega, by simp, horig, fun d hd => ?_, hlast⟩
    rcases List.mem_cons.mp hd with rfl | h1; · exact hpa1.1
    rcases List.mem_append.mp h1 with hp | h2; · exact (hpre d hp).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; subst h2; exact hdp
  have finish2 : ∀ {x y}, (∃ i, x = .instr i) → (∃ i, y = .instr i) →
      out = dAdd1 :: (preRev.reverse ++ [x, y]) → BlockProps (dAdd1 :: rest) out :=
    fun {x y} hx hy ho => by
      subst ho; refine ⟨by omega, by simp, horig, fun d hd => ?_, hlast⟩
      rcases List.mem_cons.mp hd with rfl | h1; · exact hpa1.1
      rcases List.mem_append.mp h1 with hp | h2; · exact (hpre d hp).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> assumption
  obtain ⟨_, h⟩ := ite_opt_eq_some h
  cases hps : pairStep? dMem1 (rebaseCandDir (.low (.reg rd1) .W64) c2) with
  | none => rw [hps] at h; exact opt_none_ne_some h
  | some dp =>
    rw [hps] at h; have hdp := (pairStep_isInstr hps).2.2
    have hmov : ∃ i, mkMov64 rd2 rd1 = .instr i := ⟨_, rfl⟩
    cases c1 with
    | store =>
      cases c2 with
      | load => exact opt_none_ne_some h
      | store =>
        rcases ite_elim_eq h with ⟨_, h⟩ | ⟨_, h⟩
        · exact finish2 hdp hmov (Option.some.inj h).symm
        · exact finish2 hmov hdp (ite_some_eq h).2.symm
    | load =>
      cases c2 with
      | store => exact opt_none_ne_some h
      | load =>
        rcases ite_elim_eq h with ⟨_, h⟩ | ⟨_, h⟩
        · exact finish1 hdp (Option.some.inj h).symm
        · rcases ite_elim_eq h with ⟨_, h⟩ | ⟨_, h⟩
          · exact finish2 hdp hmov (Option.some.inj h).symm
          · exact finish2 hmov hdp (ite_some_eq h).2.symm

public theorem splitClusterMid_append (xb : XReg) (anchor : Int64) (ds : List Directive) :
    (splitClusterMid xb anchor ds).1 ++ (splitClusterMid xb anchor ds).2 = ds ∧
    (∀ d ∈ (splitClusterMid xb anchor ds).1, validAnchorElem xb anchor d = true) := by
  dsimp only [splitClusterMid]
  have h1 : ∀ l acc, (∀ d ∈ acc, validAnchorElem xb anchor d = true) →
      let p := splitClusterMid.takeValid xb anchor l acc
      p.1 ++ p.2 = acc.reverse ++ l ∧ ∀ d ∈ p.1, validAnchorElem xb anchor d = true := fun l => by
    induction l with
    | nil =>
      intro acc ha; dsimp only [splitClusterMid.takeValid]
      exact ⟨rfl, fun d hd => ha d (List.mem_reverse.mp hd)⟩
    | cons d rest ih =>
      intro acc ha; dsimp only [splitClusterMid.takeValid]
      by_cases hvd : validAnchorElem xb anchor d = true
      · rw [ite_eq_left hvd]; simpa [List.reverse_cons, List.append_assoc] using ih (d :: acc)
          fun x hx => (List.mem_cons.mp hx).elim (· ▸ hvd) (ha x)
      · rw [ite_eq_right hvd]; exact ⟨rfl, fun x hx => ha x (List.mem_reverse.mp hx)⟩
  have htv := h1 ds [] (fun _ h => False.elim (List.not_mem_nil h))
  dsimp only at htv; simp only [List.reverse_nil, List.nil_append] at htv
  generalize splitClusterMid.takeValid xb anchor ds [] = tv at htv ⊢; rcases tv with ⟨cand, rest⟩
  have h2 : ∀ rev midAcc, (∀ d ∈ rev, validAnchorElem xb anchor d = true) →
      let q := splitClusterMid.trimRev rev midAcc
      q.1 ++ q.2 = rev.reverse ++ midAcc ∧ ∀ d ∈ q.1, validAnchorElem xb anchor d = true := by
    intro rev; induction rev with
    | nil =>
      intro midAcc _; dsimp only [splitClusterMid.trimRev]
      exact ⟨by rw [List.reverse_nil], fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons d revRest ih =>
      intro midAcc hrv; dsimp only [splitClusterMid.trimRev]
      by_cases hpc : (pairCand? d).isSome = true
      · rw [ite_eq_left hpc]
        exact ⟨by simp [List.reverse_cons], fun x hx => hrv x (List.mem_reverse.mp hx)⟩
      · rw [ite_eq_right hpc]; simpa [List.reverse_cons, List.append_assoc] using
          ih (d :: midAcc) (fun x hx => hrv x (List.mem_cons_of_mem _ hx))
  have htr := h2 cand.reverse [] (fun d hd => htv.2 d (List.mem_reverse.mp hd))
  dsimp only at htr; simp only [List.reverse_reverse, List.append_nil] at htr
  generalize splitClusterMid.trimRev cand.reverse [] = tr at htr ⊢; rcases tr with ⟨cl, trail⟩
  dsimp only at htv htr ⊢
  exact ⟨by rw [← List.append_assoc, htr.1, htv.1], htr.2⟩

private theorem validAnchorSelfElem_props {xb : XReg} {anchor : Int64} {d : Directive}
    (h : validAnchorSelfElem xb anchor d = true) :
    (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
  pureMid_of_cases fun ha hc _ _ => by
    delta validAnchorSelfElem at h; rw [hc, ha] at h; exact bool_false_ne_true h

private theorem shift_pairLocal2_isInstr (ra xb : XReg) (anchor : Int64) (ds : List Directive)
    (hi : ∀ d ∈ ds, (∃ i, d = .instr i) ∧ isPairMidDir d = true) :
    ∀ d ∈ pairLocal2 (ds.map (shiftAnchorDir ra xb anchor)), ∃ i, d = .instr i :=
  pairLocal2_isInstr _ fun _ hx =>
    let ⟨y, hy, heq⟩ := List.mem_map.mp hx; heq ▸ shiftAnchorDir_isInstr ra xb anchor (hi y hy).1

private theorem pairAnchorSelf_props {orig out : List Directive}
    (h : pairAnchorSelf? orig = some out) : BlockProps orig out := by
  rcases orig with _ | ⟨d0, tail⟩; · exact opt_none_ne_some h
  dsimp only [pairAnchorSelf?] at h; obtain ⟨hlen, h⟩ := ite_opt_eq_some h
  cases hrev : (d0 :: tail).reverse with
  | nil =>
    have : ([] : List Directive).length = 0 := rfl
    rw [← hrev, List.length_reverse] at this; exact nomatch this
  | cons dLast initRev =>
    have horig_eq : d0 :: tail = initRev.reverse ++ [dLast] := by
      simpa [List.reverse_cons] using congrArg List.reverse hrev
    rw [hrev] at h; dsimp only at h
    cases hc0 : oobCandBaseOff? d0 with
    | none => rw [hc0] at h; exact opt_none_ne_some h
    | some p0 =>
      rcases p0 with ⟨xb0, _⟩; rw [hc0] at h
      cases hcL : pairCand? dLast with
      | none => rw [hcL] at h; exact opt_none_ne_some h
      | some cL =>
        rw [hcL] at h
        cases cL with
        | store => exact opt_none_ne_some h
        | load wLast dst b oLast =>
          rcases dst with ⟨rL⟩; rcases b with ⟨xb1⟩
          cases rL <;> cases xb1 <;> try exact opt_none_ne_some h
          rename_i ra xb; obtain ⟨_, h⟩ := ite_opt_eq_some h
          cases ha : clusterAnchorOff? xb (d0 :: tail) with
          | none => rw [ha] at h; exact opt_none_ne_some h
          | some anchor =>
            rw [ha] at h; obtain ⟨hok, h⟩ := ite_opt_eq_some h
            simp only [Bool.and_eq_true] at hok; obtain ⟨_, rfl⟩ := ite_some_eq h
            have hpL := pairCand_props hcL
            have hinit : ∀ d ∈ initRev.reverse, (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
              fun d hd => by
                have h2 := hok.2; dsimp only [pairAnchorSelfInitOk] at h2
                rcases ite_elim_eq h2 with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact validAnchorSelfElem_props (List.all_eq_true.mp h2 d hd)
                · have hm := List.all_eq_true.mp h2 d hd; simp only [Bool.and_eq_true] at hm
                  exact validAnchorElem_props hm.1
            have horig : ∀ d ∈ d0 :: tail, (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
              fun d hd => by
                rw [horig_eq] at hd
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
                exact hd.elim (hinit d) (· ▸ ⟨hpL.1, hpL.2.1⟩)
            refine ⟨by omega, by simp, horig, fun d hd =>
              (List.mem_cons.mp hd).elim (· ▸ ⟨_, rfl⟩)
                (shift_pairLocal2_isInstr ra xb _ _ horig d),
              fun hne => by rw [getLast_of_reverse_cons hrev hne]; exact hpL.2.2⟩

private theorem pairAnchorKilledAux_props {pref : List Directive} {killDir : Directive}
    {tail out : List Directive} (h : pairAnchorKilledAux? pref killDir tail = some out)
    (htail : ∀ d ∈ tail, ∃ i, d = .instr i) :
    (∀ d ∈ pref, (∃ i, d = .instr i) ∧ isPairMidDir d = true) ∧
    (∃ i, killDir = .instr i) ∧ isPairMidDir killDir = true ∧
    1 ≤ out.length ∧ (∀ d ∈ out, ∃ i, d = .instr i) := by
  rcases pref with _ | ⟨d0, rest⟩; · exact opt_none_ne_some h
  dsimp only [pairAnchorKilledAux?] at h
  cases hoob : oobCandBaseOff? d0 with
  | none => rw [hoob] at h; exact opt_none_ne_some h
  | some p0 =>
    rcases p0 with ⟨xb, o0⟩; rw [hoob] at h; dsimp only at h
    split at h
    · exact opt_none_ne_some h
    · rename_i anchor _
      have hsp := splitClusterMid_append xb anchor (d0 :: rest)
      generalize splitClusterMid xb anchor (d0 :: rest) = cm at h hsp
      rcases cm with ⟨cl, mid⟩; dsimp only at h; obtain ⟨_, h⟩ := ite_opt_eq_some h
      split at h
      · exact opt_none_ne_some h
      · rename_i ra hf
        have hpred := List.find?_some hf; simp only [Bool.and_eq_true] at hpred
        have hkill := dirKillsReg_props hpred.1.1.2
        have hmid : ∀ d ∈ mid, (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
          fun d hd => dirNoReadReg_props (List.all_eq_true.mp hpred.2 d hd)
        have hcl : ∀ d ∈ cl, (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
          fun d hd => validAnchorElem_props (hsp.2 d hd)
        have hpref : ∀ d ∈ d0 :: rest, (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
          fun d hd => by rw [← hsp.1] at hd; exact (List.mem_append.mp hd).elim (hcl d) (hmid d)
        obtain ⟨_, rfl⟩ := ite_some_eq h
        refine ⟨hpref, hkill.1, hkill.2, by simp, fun d hd => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hr; · exact ⟨_, rfl⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with ((hp | hm) | rfl) | ht <;> first
          | exact shift_pairLocal2_isInstr ra xb anchor cl hcl d hp
          | exact (hmid d hm).1 | exact hkill.1 | exact htail d ht

private theorem pairAnchorKilled_props {orig out : List Directive}
    (h : pairAnchorKilled? orig = some out) : BlockProps orig out := by
  dsimp only [pairAnchorKilled?] at h; obtain ⟨hlen, h⟩ := ite_opt_eq_some h
  cases hrev : orig.reverse with
  | nil => rw [hrev] at h; exact opt_none_ne_some h
  | cons dLast pref1Rev =>
    have horig1 : orig = pref1Rev.reverse ++ [dLast] := by
      simpa [List.reverse_cons] using congrArg List.reverse hrev
    rw [hrev] at h; dsimp only at h; obtain ⟨hpc, h⟩ := ite_opt_eq_some h
    obtain ⟨cL, hcL⟩ := Option.isSome_iff_exists.mp hpc; have hpL := pairCand_props hcL
    have tail1 : ∀ {pr}, pairAnchorKilledAux? pr dLast [] = some out →
        (∀ x ∈ pr, (∃ i, x = .instr i) ∧ isPairMidDir x = true) ∧
          1 ≤ out.length ∧ ∀ d ∈ out, ∃ i, d = .instr i := fun ha =>
      let ⟨hpr, _, _, hlo, hout⟩ :=
        pairAnchorKilledAux_props ha (fun _ hx => False.elim (List.not_mem_nil hx))
      ⟨hpr, hlo, hout⟩
    cases pref1Rev with
    | nil =>
      dsimp only at h; obtain ⟨hpr, hlo, hout⟩ := tail1 h
      refine ⟨by omega, hlo, fun d hd => ?_, hout,
        fun hne => by rw [getLast_of_reverse_cons hrev hne]; exact hpL.2.2⟩
      rw [horig1] at hd
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
      exact hd.elim (hpr d) (· ▸ ⟨hpL.1, hpL.2.1⟩)
    | cons dKill pref2Rev =>
      dsimp only at h
      cases hprev : pairAnchorKilledAux? pref2Rev.reverse dKill [dLast] with
      | some _ =>
        rw [hprev] at h; dsimp only at h; cases Option.some.inj h
        obtain ⟨hpr, hki, hkm, hlo, hout⟩ := pairAnchorKilledAux_props hprev fun d hd => by
          rcases List.mem_cons.mp hd with rfl | h0; · exact hpL.1
          · exact False.elim (List.not_mem_nil h0)
        have horig2 : orig = pref2Rev.reverse ++ [dKill, dLast] := by
          simpa [List.reverse_cons, List.append_assoc] using horig1
        refine ⟨by omega, hlo, fun d hd => ?_, hout,
          fun hne => by rw [getLast_of_reverse_cons hrev hne]; exact hpL.2.2⟩
        rw [horig2] at hd
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h2 | rfl | rfl <;>
          first | exact hpr d h2 | exact ⟨hki, hkm⟩ | exact ⟨hpL.1, hpL.2.1⟩
      | none =>
        rw [hprev] at h; dsimp only at h; obtain ⟨hpr, hlo, hout⟩ := tail1 h
        refine ⟨by omega, hlo, fun d hd => ?_, hout,
          fun hne => by rw [getLast_of_reverse_cons hrev hne]; exact hpL.2.2⟩
        rw [horig1] at hd
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
        exact hd.elim (hpr d) (· ▸ ⟨hpL.1, hpL.2.1⟩)

private theorem pairAnchorRev_props {orig out : List Directive}
    (h : pairAnchorRev? orig = some out) : BlockProps orig out := by
  rcases orig with _ | ⟨d0, tail⟩; · exact opt_none_ne_some h
  dsimp only [pairAnchorRev?] at h; obtain ⟨hlen, h⟩ := ite_opt_eq_some h
  cases hrev : (d0 :: tail).reverse with
  | nil =>
    have : ([] : List Directive).length = 0 := rfl
    rw [← hrev, List.length_reverse] at this; exact nomatch this
  | cons dLast _ =>
    rw [hrev] at h; dsimp only at h
    cases hbi : oobCandBaseOff? d0 with
    | none => rw [hbi] at h; exact opt_none_ne_some h
    | some p0 =>
      rcases p0 with ⟨xb, _⟩; rw [hbi] at h
      cases hcL : pairCand? dLast with | none => rw [hcL] at h; exact opt_none_ne_some h | some _ =>
      rw [hcL] at h; dsimp only at h
      cases ha : clusterAnchorOff? xb (d0 :: tail) with
      | none => rw [ha] at h; exact opt_none_ne_some h
      | some anchor =>
        rw [ha] at h; dsimp only at h
        obtain ⟨hall, h⟩ := ite_opt_eq_some h; obtain ⟨_, rfl⟩ := ite_some_eq h
        have hpL := pairCand_props hcL
        have horig : ∀ d ∈ d0 :: tail, (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
          fun d hd => validAnchorSelfElem_props (List.all_eq_true.mp hall d hd)
        refine ⟨by omega, by simp, horig, fun d hd => ?_,
          fun hne => by rw [getLast_of_reverse_cons hrev hne]; exact hpL.2.2⟩
        rcases List.mem_cons.mp hd with rfl | hr; · exact ⟨_, rfl⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        exact hr.elim (shift_pairLocal2_isInstr xb xb _ _ horig d) (· ▸ ⟨_, rfl⟩)

private theorem ubfmReg_eq {d : Directive} {w : RegWidth} {rd rn : XReg} {immr imms : Nat}
    (h : ubfmReg? d = some (w, rd, rn, immr, imms)) :
    d = .instr ⟨w, .UBFM (.low (.reg rd) w) (.low (.reg rn) w) immr imms⟩ := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩; induction op with
    | @UBFM w0 dst src immr0 imms0 =>
      rcases dst with ⟨rd0⟩; rcases src with ⟨rn0⟩
      cases rd0 <;> cases rn0 <;> first | exact opt_none_ne_some h | (cases Option.some.inj h; rfl)
    | _ => exact opt_none_ne_some h
  | _ => exact opt_none_ne_some h

private theorem addImmShiftReg_eq {d : Directive} {w : RegWidth} {rd rn : XReg}
    {imv : Int64} {sh : ImmShift}
    (h : addImmShiftReg? d = some (w, rd, rn, imv, sh)) :
    d = .instr ⟨w, .ADD_e (.low (.reg rd) w) (.low (.reg rn) w)
      (.imm { imm := .int64 imv, shift := sh })⟩ := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩; induction op with
    | @ADD_e w0 dst src rhs =>
      rcases dst with ⟨rd0⟩; rcases src with ⟨rn0⟩
      cases rd0 <;> cases rn0 <;> cases rhs <;> try exact opt_none_ne_some h
      rename_i im; rcases im with ⟨ce, sh0⟩
      cases ce <;> first | exact opt_none_ne_some h | (cases Option.some.inj h; rfl)
    | _ => exact opt_none_ne_some h
  | _ => exact opt_none_ne_some h

/-- Structural characterization of `pairDupUbfmAdd? orig = some out`. -/
public inductive DupUbfmAddSpec : List Directive → List Directive → Prop where
  | mk (w : RegWidth) (rd1 rn1 rd2 : XReg) (immr imms : Nat) (imv : Int64) (sh : ImmShift)
      (dMid d5 : Directive) (hne : rd1 ≠ rn1)
      (hmid1 : dirNoWriteReg dMid rd1 = true) (hmid2 : dirNoWriteReg dMid rn1 = true)
      (hd5 : isPurePairMem d5 = true) :
      DupUbfmAddSpec
        [.instr ⟨w, .UBFM (.low (.reg rd1) w) (.low (.reg rn1) w) immr imms⟩, dMid,
         .instr ⟨w, .UBFM (.low (.reg rd2) w) (.low (.reg rn1) w) immr imms⟩,
         .instr ⟨w, .ADD_e (.low (.reg rd2) w) (.low (.reg rd2) w)
           (.imm { imm := .int64 imv, shift := sh })⟩, d5]
        [.instr ⟨w, .UBFM (.low (.reg rd1) w) (.low (.reg rn1) w) immr imms⟩, dMid,
         .instr ⟨w, .ADD_e (.low (.reg rd2) w) (.low (.reg rd1) w)
           (.imm { imm := .int64 imv, shift := sh })⟩, d5]

public theorem pairDupUbfmAdd_spec {orig out : List Directive}
    (h : pairDupUbfmAdd? orig = some out) : DupUbfmAddSpec orig out := by
  rcases orig with _ | ⟨d1, _ | ⟨dMid, _ | ⟨d3, _ | ⟨d4, _ | ⟨d5, _ | _⟩⟩⟩⟩⟩ <;>
    try exact opt_none_ne_some h
  dsimp only [pairDupUbfmAdd?] at h
  cases hu1 : ubfmReg? d1 with | none => rw [hu1] at h; exact opt_none_ne_some h | some p1 =>
  rcases p1 with ⟨w1, rd1, rn1, immr1, imms1⟩; rw [hu1] at h
  cases hu3 : ubfmReg? d3 with | none => rw [hu3] at h; exact opt_none_ne_some h | some p3 =>
  rcases p3 with ⟨w3, rd2, rn3, immr3, imms3⟩; rw [hu3] at h
  cases ha4 : addImmShiftReg? d4 with | none => rw [ha4] at h; exact opt_none_ne_some h | some p4 =>
  rcases p4 with ⟨w4, rd4, rn4, imv, sh⟩; rw [ha4] at h
  obtain ⟨⟨hw3, hw4, hrn3, hne, himr, hims, hrd4, hrn4, hmid1, hmid2, hd5⟩, rfl⟩ := ite_some_eq h
  subst hw3 hw4 hrn3 himr hims; cases hrd4; cases hrn4
  rw [ubfmReg_eq hu1, ubfmReg_eq hu3, addImmShiftReg_eq ha4]
  exact .mk w1 rd1 rn1 rd2 immr1 imms1 imv sh dMid d5 hne hmid1 hmid2 hd5

private theorem isPurePairMem_props {d : Directive} (h : isPurePairMem d = true) :
    (∃ i, d = .instr i) ∧ isPairMidDir d = true ∧ isPairMemDir d = true := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩; induction op with
    | STR _ _ => exact ⟨⟨_, rfl⟩, rfl, rfl⟩
    | LDR _ src =>
      cases src with | lit _ => exact bool_false_ne_true h | addr _ => exact ⟨⟨_, rfl⟩, rfl, rfl⟩
    | _ => exact bool_false_ne_true h
  | _ => exact bool_false_ne_true h

private theorem pairDupUbfmAdd_props {orig out : List Directive}
    (h : pairDupUbfmAdd? orig = some out) : BlockProps orig out := by
  cases pairDupUbfmAdd_spec h with | mk _ _ _ _ _ _ _ _ dMid d5 _ hmid1 _ hp =>
  have hmid := dirNoWriteReg_props hmid1; have hd5 := isPurePairMem_props hp
  refine ⟨by simp, by simp, fun d hd => ?_, fun d hd => ?_, fun _ => hd5.2.2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨⟨_, rfl⟩, rfl⟩ | exact hmid | exact ⟨hd5.1, hd5.2.1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      first | exact ⟨_, rfl⟩ | exact hmid.1 | exact hd5.1

private theorem xreg_eq_of_beq {a b : XReg} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact nomatch h

private theorem xreg_ne_of_bne {a b : XReg} (h : (a != b) = true) : a ≠ b := by
  intro heq; subst heq; cases a <;> exact nomatch h

private theorem memExt_eq_of_beq {a b : MemExtendAmount} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact nomatch h

private theorem regOrSp_eq_of_beq {a b : RegOrSp .W64} (h : (a == b) = true) : a = b := by
  rcases a with ⟨a0⟩; rcases b with ⟨b0⟩
  cases a0 <;> cases b0
  · rename_i r1 r2; cases r1 <;> cases r2 <;> first | rfl | exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · rfl

/-- Structural characterization of `pairDupAddIdxClob? orig = some out`. -/
public inductive DupAddIdxClobSpec : List Directive → List Directive → Prop where
  | mk (dAdd1 dMem1 dAdd2 dMem2 dp : Directive) (rd1 rd2 rb ri : XReg) (z : Bool)
      (a : MemExtendAmount) (w1 : RegWidth) (t1 : RegOrZr w1) (o1 : Int64)
      (ha1 : addIdxExpr? dAdd1 = some (rd1, rb, ri, z, a))
      (ha2 : addIdxExpr? dAdd2 = some (rd2, rb, ri, z, a))
      (hc1 : pairCand? dMem1 = some (.load w1 t1 (.low (.reg rd1) .W64) o1))
      (hc2 : (pairCand? dMem2).isSome = true)
      (h1b : rd1 ≠ rb) (h1i : rd1 ≠ ri) (h21 : rd2 ≠ rd1)
      (hconf : regOrZrConflictsBase t1 (.low (.reg rd1) .W64) = true)
      (hps : pairStep? (PairCand.load w1 t1 (.low (.reg rd2) .W64) o1).toDir dMem2 = some dp) :
      DupAddIdxClobSpec [dAdd1, dMem1, dAdd2, dMem2] [dAdd2, dp]

public theorem pairDupAddIdxClob_spec {orig out : List Directive}
    (h : pairDupAddIdxClob? orig = some out) : DupAddIdxClobSpec orig out := by
  rcases orig with _ | ⟨dAdd1, _ | ⟨dMem1, _ | ⟨dAdd2, _ | ⟨dMem2, _ | _⟩⟩⟩⟩ <;>
    try exact opt_none_ne_some h
  dsimp only [pairDupAddIdxClob?] at h
  cases ha1 : addIdxExpr? dAdd1 with | none => rw [ha1] at h; exact opt_none_ne_some h | some p1 =>
  rcases p1 with ⟨rd1, rb1, ri1, z1, a1⟩; rw [ha1] at h
  cases ha2 : addIdxExpr? dAdd2 with | none => rw [ha2] at h; exact opt_none_ne_some h | some p2 =>
  rcases p2 with ⟨rd2, rb2, ri2, z2, a2⟩; rw [ha2] at h
  cases hc1 : pairCand? dMem1 with | none => rw [hc1] at h; exact opt_none_ne_some h | some c1 =>
  rw [hc1] at h
  cases hc2 : pairCand? dMem2 with
  | none => rw [hc2] at h; cases c1 <;> exact opt_none_ne_some h
  | some c2 =>
  rw [hc2] at h; cases c1 <;> cases c2 <;> try exact opt_none_ne_some h
  obtain ⟨hcond, hmap⟩ := ite_opt_eq_some h
  simp only [Bool.and_eq_true] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1b, h1i⟩, h21⟩, hrb⟩, hri⟩, hz⟩, ha⟩, hcb1⟩, _⟩, hconf⟩
  have hrbE := xreg_eq_of_beq hrb; subst hrbE
  have hriE := xreg_eq_of_beq hri; subst hriE
  have hzE : z1 = z2 := eq_of_beq hz; subst hzE
  have haE := memExt_eq_of_beq ha; subst haE
  have hcb1E := regOrSp_eq_of_beq hcb1; subst hcb1E
  obtain ⟨dp, hps, rfl⟩ := Option.map_eq_some_iff.mp hmap
  exact .mk dAdd1 dMem1 dAdd2 dMem2 dp rd1 rd2 rb1 ri1 z1 a1 _ _ _ ha1 ha2 hc1
    (by simp [hc2]) (xreg_ne_of_bne h1b) (xreg_ne_of_bne h1i) (xreg_ne_of_bne h21) hconf hps

/-- Structural characterization of `pairDupAddIdxSame? orig = some out`. -/
public inductive DupAddIdxSameSpec : List Directive → List Directive → Prop where
  | drop (dAdd1 dAdd2 dLast : Directive) (mid : List Directive) (rd rb ri : XReg) (z : Bool)
      (a : MemExtendAmount) (hlen : 4 ≤ (dAdd1 :: (mid ++ [dAdd2, dLast])).length)
      (ha1 : addIdxExpr? dAdd1 = some (rd, rb, ri, z, a))
      (ha2 : addIdxExpr? dAdd2 = some (rd, rb, ri, z, a))
      (h1b : rd ≠ rb) (h1i : rd ≠ ri) (hl : isPurePairMem dLast = true)
      (hmid : ∀ d ∈ mid, dirNoWriteReg d rd = true ∧ dirNoWriteReg d rb = true ∧
        dirNoWriteReg d ri = true) :
      DupAddIdxSameSpec (dAdd1 :: (mid ++ [dAdd2, dLast])) (dAdd1 :: (mid ++ [dLast]))
  | pair (dAdd1 dMem1 dAdd2 dLast dp : Directive) (pre : List Directive) (rd rb ri : XReg)
      (z : Bool) (a : MemExtendAmount)
      (ha1 : addIdxExpr? dAdd1 = some (rd, rb, ri, z, a))
      (ha2 : addIdxExpr? dAdd2 = some (rd, rb, ri, z, a))
      (h1b : rd ≠ rb) (h1i : rd ≠ ri) (hl : isPurePairMem dLast = true)
      (hmid : ∀ d ∈ pre ++ [dMem1], dirNoWriteReg d rd = true ∧ dirNoWriteReg d rb = true ∧
        dirNoWriteReg d ri = true)
      (hps : pairStep? dMem1 dLast = some dp) :
      DupAddIdxSameSpec (dAdd1 :: ((pre ++ [dMem1]) ++ [dAdd2, dLast])) (dAdd1 :: (pre ++ [dp]))

public theorem pairDupAddIdxSame_spec {orig out : List Directive}
    (h : pairDupAddIdxSame? orig = some out) : DupAddIdxSameSpec orig out := by
  rcases orig with _ | ⟨dAdd1, rest⟩; · exact opt_none_ne_some h
  dsimp only [pairDupAddIdxSame?] at h; obtain ⟨hlen, h⟩ := ite_opt_eq_some h
  rcases hrev : rest.reverse with _ | ⟨dLast, _ | ⟨dAdd2, midRev⟩⟩ <;>
    try (rw [hrev] at h; exact opt_none_ne_some h)
  have hrest : rest = midRev.reverse ++ [dAdd2, dLast] := by
    simpa [List.reverse_cons, List.append_assoc] using congrArg List.reverse hrev
  rw [hrev] at h; dsimp only at h
  cases ha1 : addIdxExpr? dAdd1 with | none => rw [ha1] at h; exact opt_none_ne_some h | some p1 =>
  rcases p1 with ⟨rd1, rb1, ri1, z1, a1⟩; rw [ha1] at h
  cases ha2 : addIdxExpr? dAdd2 with | none => rw [ha2] at h; exact opt_none_ne_some h | some p2 =>
  rcases p2 with ⟨rd2, rb2, ri2, z2, a2⟩; rw [ha2] at h
  obtain ⟨hcond, h'⟩ := ite_opt_eq_some h
  simp only [Bool.and_eq_true] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨h1b, h1i⟩, hrd⟩, hrb⟩, hri⟩, hz⟩, ha⟩, hl⟩, hall⟩
  have hrdE := xreg_eq_of_beq hrd; subst hrdE
  have hrbE := xreg_eq_of_beq hrb; subst hrbE
  have hriE := xreg_eq_of_beq hri; subst hriE
  have hzE : z1 = z2 := eq_of_beq hz; subst hzE
  have haE := memExt_eq_of_beq ha; subst haE
  have h1b' := xreg_ne_of_bne h1b; have h1i' := xreg_ne_of_bne h1i
  have hmid : ∀ d ∈ midRev.reverse, dirNoWriteReg d rd1 = true ∧ dirNoWriteReg d rb1 = true ∧
      dirNoWriteReg d ri1 = true := fun d hd => by
    have hm := List.all_eq_true.mp hall d hd; simp only [Bool.and_eq_true] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2⟩
  subst hrest
  cases midRev with
  | nil =>
    dsimp only at h'; cases Option.some.inj h'
    exact .drop dAdd1 dAdd2 dLast _ rd1 rb1 ri1 z1 a1 hlen.1 ha1 ha2 h1b' h1i' hl hmid
  | cons dMem1 preRev =>
    dsimp only at h'
    cases hps : pairStep? dMem1 dLast with
    | none =>
      rw [hps] at h'; cases Option.some.inj h'
      exact .drop dAdd1 dAdd2 dLast _ rd1 rb1 ri1 z1 a1 hlen.1 ha1 ha2 h1b' h1i' hl hmid
    | some dp =>
      rw [hps] at h'; cases Option.some.inj h'
      rw [List.reverse_cons] at hmid ⊢
      exact .pair dAdd1 dMem1 dAdd2 dLast dp preRev.reverse rd1 rb1 ri1 z1 a1 ha1 ha2 h1b' h1i' hl
        hmid hps

private theorem pairDupAddIdxClob_props {orig out : List Directive}
    (h : pairDupAddIdxClob? orig = some out) : BlockProps orig out := by
  cases pairDupAddIdxClob_spec h with
  | mk dAdd1 dMem1 dAdd2 dMem2 dp _ _ _ _ _ _ _ _ _ ha1 ha2 hc1 hc2 _ _ _ _ hps =>
  obtain ⟨c2, hc2'⟩ := Option.isSome_iff_exists.mp hc2
  have hpa1 := addIdxExpr_props ha1; have hpa2 := addIdxExpr_props ha2
  have hpc1 := pairCand_props hc1; have hpc2 := pairCand_props hc2'
  have hdp := (pairStep_isInstr hps).2.2
  refine ⟨by simp, by simp, fun d hd => ?_, fun d hd => ?_, fun _ => hpc2.2.2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      first | exact hpa1 | exact ⟨hpc1.1, hpc1.2.1⟩ | exact hpa2 | exact ⟨hpc2.1, hpc2.2.1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> first | exact hpa2.1 | exact hdp

private theorem pairDupAddIdxSame_props {orig out : List Directive}
    (h : pairDupAddIdxSame? orig = some out) : BlockProps orig out := by
  cases pairDupAddIdxSame_spec h with
  | drop dAdd1 dAdd2 dLast mid _ _ _ _ _ hlen ha1 ha2 _ _ hl hmid =>
    have hpa1 := addIdxExpr_props ha1; have hpa2 := addIdxExpr_props ha2
    have hpl := isPurePairMem_props hl
    refine ⟨by omega, by simp, fun d hd => ?_, fun d hd => ?_, fun hne => ?_⟩
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | hm | rfl | rfl
      · exact hpa1
      · exact dirNoWriteReg_props (hmid d hm).1
      · exact hpa2
      · exact ⟨hpl.1, hpl.2.1⟩
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | hm | rfl
      · exact hpa1.1
      · exact (dirNoWriteReg_props (hmid d hm).1).1
      · exact hpl.1
    · have hr : (dAdd1 :: (mid ++ [dAdd2, dLast])).reverse =
          dLast :: (dAdd2 :: mid.reverse ++ [dAdd1]) := by simp [List.reverse_cons]
      rw [getLast_of_reverse_cons hr hne]; exact hpl.2.2
  | pair dAdd1 dMem1 dAdd2 dLast dp pre _ _ _ _ _ ha1 ha2 _ _ hl hmid hps =>
    have hpa1 := addIdxExpr_props ha1; have hpa2 := addIdxExpr_props ha2
    have hpl := isPurePairMem_props hl; have hdp := (pairStep_isInstr hps).2.2
    refine ⟨by simp, by simp, fun d hd => ?_, fun d hd => ?_, fun hne => ?_⟩
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | (hp | rfl) | rfl | rfl
      · exact hpa1
      · exact dirNoWriteReg_props (hmid d (by simp [hp])).1
      · exact dirNoWriteReg_props (hmid d (by simp)).1
      · exact hpa2
      · exact ⟨hpl.1, hpl.2.1⟩
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | hp | rfl
      · exact hpa1.1
      · exact (dirNoWriteReg_props (hmid d (by simp [hp])).1).1
      · exact hdp
    · have hr : (dAdd1 :: ((pre ++ [dMem1]) ++ [dAdd2, dLast])).reverse =
          dLast :: (dAdd2 :: dMem1 :: pre.reverse ++ [dAdd1]) := by simp [List.reverse_cons]
      rw [getLast_of_reverse_cons hr hne]; exact hpl.2.2

public theorem pairBlock_props {orig out : List Directive} (h : pairBlock? orig = some out) :
    2 ≤ orig.length ∧ 1 ≤ out.length ∧
    (∀ d ∈ orig, (∃ i, d = .instr i) ∧ isPairMidDir d = true) ∧
    (∀ d ∈ out, ∃ i, d = .instr i) ∧
    (∀ (hne : orig ≠ []), isPairMemDir (orig.getLast hne) = true) := by
  delta pairBlock? pairAnchorCluster? at h
  cases h1 : pairAnchorSelf? orig with
  | some _ => rw [h1] at h; cases Option.some.inj h; exact pairAnchorSelf_props h1
  | none => rw [h1] at h; cases h2 : pairAnchorKilled? orig with
    | some _ => rw [h2] at h; cases Option.some.inj h; exact pairAnchorKilled_props h2
    | none => rw [h2] at h; cases h3 : pairAnchorRev? orig with
      | some _ => rw [h3] at h; cases Option.some.inj h; exact pairAnchorRev_props h3
      | none => rw [h3] at h; cases h4 : pairDupAddIdx? orig with
        | some _ => rw [h4] at h; cases Option.some.inj h; exact pairDupAddIdx_props h4
        | none => rw [h4] at h; cases h5 : pairDupAddIdxClob? orig with
          | some _ => rw [h5] at h; cases Option.some.inj h; exact pairDupAddIdxClob_props h5
          | none => rw [h5] at h; cases h6 : pairDupAddIdxSame? orig with
            | some _ => rw [h6] at h; cases Option.some.inj h; exact pairDupAddIdxSame_props h6
            | none => rw [h6] at h; cases h7 : pairDupUbfmAdd? orig with
              | some _ => rw [h7] at h; cases Option.some.inj h; exact pairDupUbfmAdd_props h7
              | none => rw [h7] at h; exact pairWindow_props h

end LeanQbe.T.Arm64
