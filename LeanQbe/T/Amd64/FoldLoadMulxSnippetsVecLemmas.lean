/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.FoldLoadMulx
public import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Logic.PeelTactics

/-!
# SysV x86-64 `foldLoadMulxDirs` Snippet Classification (`Amd64/FoldLoadMulxSnippetsVecLemmas`)

Classifies every `x64Frame`, `x64Vec`, and `x64Gpr` emitter snippet as either `NoFoldI`
(contains no 32/64-bit `mov mem, r` or `mulx r, lo, hi` fold candidate) or `PureI`
(straightline pure directives with length `< 2 ^ 64`), discharging the emitter-side proof
obligations for `LeanQbe.T.Amd64.FoldLoadMulxLemmas`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open Std LeanQbe.T Kraken.X64

@[expose] public def x64DirPure : Directive → Bool
  | .instr (.regular _ _ op) => x64OpStraightPure op
  | .instr (.avx _ _ op) => x64AvxOpPure op
  | _ => false

@[expose] public def isFoldCand : Directive → Bool
  | .instr (.regular .W64 .W32 (.mov (.reg (.low _ _)) (.regOrMem (.mem _)))) => true
  | .instr (.regular .W64 .W64 (.mov (.reg (.low _ _)) (.regOrMem (.mem _)))) => true
  | .instr (.regular .W64 .W32 (.mulx (.low _ _) (.low _ _) (.reg (.low _ _)))) => true
  | .instr (.regular .W64 .W64 (.mulx (.low _ _) (.low _ _) (.reg (.low _ _)))) => true
  | _ => false

/-! ## 6. Snippet Classification (`NoFoldI` / `PureI` / `FoldOkI`) for `x64Target` -/

@[expose] public def isFoldCandI (i : Instr) : Bool := isFoldCand (.instr i)
@[expose] public def x64InstrPure (i : Instr) : Bool := x64DirPure (.instr i)

@[expose] public def NoFoldI (is : List Instr) : Prop := ∀ i ∈ is, isFoldCandI i = false
@[expose] public def PureI (is : List Instr) : Prop :=
  is.length < 2 ^ 64 ∧ ∀ i ∈ is, x64InstrPure i = true
@[expose] public def FoldOkI (is : List Instr) : Prop := NoFoldI is ∨ PureI is

public theorem noFoldI_nil : NoFoldI [] := fun _ h => (List.not_mem_nil h).elim
public theorem noFoldI_cons {i : Instr} {is : List Instr}
    (h1 : isFoldCandI i = false) (h2 : NoFoldI is) : NoFoldI (i :: is) := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact h1
  · exact h2 x hx'
public theorem noFoldI_append {a b : List Instr} (ha : NoFoldI a) (hb : NoFoldI b) :
    NoFoldI (a ++ b) := fun x hx => by
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h
private theorem noFoldI_map {α : Type} {f : α → Instr} {xs : List α}
    (h : ∀ x, isFoldCandI (f x) = false) : NoFoldI (xs.map f) := fun i hi => by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi; exact h x

public theorem noFold_emitClean {is : List Instr} (h : NoFoldI is) :
    ∀ d ∈ (emitClean is : List Directive), isFoldCand d = false := fun d hd => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd; exact h i hi

public theorem pure_emitClean {is : List Instr} (h : PureI is) :
    (emitClean is : List Directive).length < 2 ^ 64 ∧
      ∀ d ∈ (emitClean is : List Directive), x64DirPure d = true := by
  refine ⟨by simpa [emitClean] using h.1, fun d hd => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd; exact h.2 i hi

public theorem noFoldI_nil_iff : NoFoldI [] ↔ True := ⟨fun _ => trivial, fun _ => noFoldI_nil⟩
public theorem noFoldI_cons_iff {i : Instr} {is : List Instr} :
    NoFoldI (i :: is) ↔ isFoldCandI i = false ∧ NoFoldI is :=
  ⟨fun h => ⟨h i List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem _ hx)⟩,
   fun ⟨h1, h2⟩ => noFoldI_cons h1 h2⟩
public theorem noFoldI_append_iff {a b : List Instr} :
    NoFoldI (a ++ b) ↔ NoFoldI a ∧ NoFoldI b :=
  ⟨fun h => ⟨fun x hx => h x (List.mem_append_left _ hx),
             fun x hx => h x (List.mem_append_right _ hx)⟩,
   fun ⟨h1, h2⟩ => noFoldI_append h1 h2⟩

private theorem isFoldCandI_avx (aw : Width) (w : AvxWidth) (op : AvxOperation w) :
    isFoldCandI (.avx aw w op) = false := rfl
private theorem isFoldCandI_x64AvxI (w : SlotWidth) (op : AvxOperation (x64AwOf w)) :
    isFoldCandI (x64AvxI w op) = false := rfl
public theorem isFoldCandI_movI (rd rs : Reg64) : isFoldCandI (movI rd rs) = false := rfl
public theorem isFoldCandI_movlI (rd rs : Reg64) : isFoldCandI (movlI rd rs) = false := rfl
public theorem isFoldCandI_movWI (w : Width) (rd rs : Reg64) :
    isFoldCandI (movWI w rd rs) = false := by cases w <;> rfl
private theorem isFoldCandI_movzxWI (w : Width) (rd rs : Reg64) :
    isFoldCandI (movzxWI w rd rs) = false := by cases w <;> rfl
public theorem isFoldCandI_moviI (rd : Reg64) (c : BitVec 64) :
    isFoldCandI (moviI rd c) = false := by
  unfold moviI; split <;> rfl
private theorem isFoldCandI_x64MoviI (rd : Reg64) (c : BitVec 64) :
    isFoldCandI (x64MoviI rd c) = false := rfl
public theorem isFoldCandI_aluBinI (w : Width) (k : AluBinKind) (rd : Reg64) (src : Operand w) :
    isFoldCandI (aluBinI w k rd src) = false := by
  cases k <;> cases w <;> try rfl
  cases src <;> try rfl
  rename_i rm; cases rm <;> rfl
public theorem isFoldCandI_rmwMemI (w : Width) (k : RmwKind) (a : AddrExpr) (src : Operand w) :
    isFoldCandI (rmwMemI w k a src) = false := by cases k <;> cases w <;> rfl
private theorem isFoldCandI_x64VmemI (isL : Bool) (w : SlotWidth) (v : RegMm) (a : AddrExpr) :
    isFoldCandI (x64VmemI isL w v a) = false := by cases w <;> cases isL <;> rfl
private theorem isFoldCandI_regW_mov (w : Width) (rd rs : Reg64) :
    isFoldCandI (x64InsI w (.mov (.reg (regW w rd)) (.reg (regW w rs)))) = false := by
  cases w <;> rfl
private theorem isFoldCandI_regW_imm (w : Width) (rd : Reg64) (e : ConstExpr) :
    isFoldCandI (x64InsI w (.mov (.reg (regW w rd)) (.imm e))) = false := by
  cases w <;> rfl
public theorem isFoldCandI_mem_mov (w : Width) (a : AddrExpr) (src : Operand w) :
    isFoldCandI (x64InsI w (.mov (.mem a) src)) = false := by
  cases w <;> rfl

private theorem x64InstrPure_movI (rd rs : Reg64) : x64InstrPure (movI rd rs) = true := rfl
public theorem x64InstrPure_movWI (w : Width) (rd rs : Reg64) :
    x64InstrPure (movWI w rd rs) = true := by cases w <;> rfl
public theorem x64InstrPure_moviI (rd : Reg64) (c : BitVec 64) :
    x64InstrPure (moviI rd c) = true := by unfold moviI; split <;> rfl
private theorem x64InstrPure_x64MoviI (rd : Reg64) (c : BitVec 64) :
    x64InstrPure (x64MoviI rd c) = true := rfl
public theorem x64InstrPure_mulx (w : Width) (rhi rlo src : Reg64) :
    x64InstrPure (x64InsI w (.mulx (regW w rhi) (regW w rlo) (.reg (regW w src)))) = true := by
  cases w <;> rfl

/-! ### 6a. `x64Frame` `NoFoldI` / `PureI` -/

public theorem x64PrologueIns_nofold (ns : Nat) : NoFoldI (x64PrologueIns ns) := by
  dsimp only [x64PrologueIns]; split
  · exact noFoldI_cons rfl noFoldI_nil
  · exact noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)

public theorem x64EpilogueIns_nofold (ns : Nat) : NoFoldI (x64EpilogueIns ns) := by
  dsimp only [x64EpilogueIns]; split
  · exact noFoldI_cons rfl noFoldI_nil
  · exact noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)

public theorem x64PushPrologueIns_nofold (ns : Nat) (saved : List Reg64) :
    NoFoldI (x64PushPrologueIns ns saved) := by
  dsimp only [x64PushPrologueIns, x64SubSpRemIns]
  refine noFoldI_append (noFoldI_map fun _ => rfl) ?_
  split
  · exact noFoldI_nil
  · split
    · exact noFoldI_cons rfl noFoldI_nil
    · exact noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)

public theorem x64PopEpilogueIns_nofold (ns : Nat) (saved : List Reg64) :
    NoFoldI (x64PopEpilogueIns ns saved) := by
  dsimp only [x64PopEpilogueIns, x64AddSpRemIns]
  refine noFoldI_append ?_ (noFoldI_map fun _ => rfl)
  split
  · exact noFoldI_nil
  · split
    · exact noFoldI_cons rfl noFoldI_nil
    · exact noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)

public theorem x64SlotStIns_nofold (i : Nat) (r : Reg64) : NoFoldI (x64SlotStIns i r) := by
  dsimp only [x64SlotStIns]; split
  · exact noFoldI_cons rfl noFoldI_nil
  · exact noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)

public theorem x64SlotLdIns_pure (rd : Reg64) (i : Nat) : PureI (x64SlotLdIns rd i) := by
  dsimp only [x64SlotLdIns]; split
  · refine ⟨by simp, fun x hx => ?_⟩
    simp only [List.mem_singleton] at hx; subst hx; rfl
  · refine ⟨by simp, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl

public theorem x64SpOffIns_nofold (rd : Reg64) (off : Nat) : NoFoldI (x64SpOffIns rd off) := by
  dsimp only [x64SpOffIns]; split
  · exact noFoldI_cons rfl noFoldI_nil
  · exact noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)

public theorem x64CanonAbiIns_nofold (t : Ty) (r : Reg64) : NoFoldI (x64CanonAbiIns t r) := by
  cases t with
  | bool => exact noFoldI_cons rfl noFoldI_nil
  | bits n =>
    unfold x64CanonAbiIns
    split <;> first | exact noFoldI_cons rfl noFoldI_nil | exact noFoldI_nil
  | float _ | pair _ _ => exact noFoldI_nil

/-! ### 6b. `x64Vec` `NoFoldI` -/

public theorem x64VmovIns_nofold (w : SlotWidth) (vd vs : RegMm) :
    NoFoldI (x64VmovIns w vd vs) := by
  cases w <;> exact noFoldI_cons rfl noFoldI_nil

private theorem x64Movi64Ins_nofold (vd : RegMm) (lo : BitVec 64) :
    NoFoldI (x64Movi64Ins vd lo) :=
  noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)

private theorem x64Movi128Ins_nofold (vd tmp : RegMm) (c : BitVec 512) :
    NoFoldI (x64Movi128Ins vd tmp c) := by
  dsimp only [x64Movi128Ins]
  exact noFoldI_cons rfl (noFoldI_cons rfl (noFoldI_cons rfl
    (noFoldI_cons rfl (noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)))))

private theorem x64Movi128VexIns_nofold (vd tmp : RegMm) (lo hi : BitVec 64) :
    NoFoldI (x64Movi128VexIns vd tmp lo hi) :=
  noFoldI_append (noFoldI_append (x64Movi64Ins_nofold _ _) (x64Movi64Ins_nofold _ _))
    (noFoldI_cons rfl noFoldI_nil)

private theorem x64VmoviWithIns_nofold {tmp : RegMm} {w : SlotWidth} {vd : RegMm} {c : BitVec 512}
    {is : List Instr} (h : x64VmoviWithIns tmp w vd c = some is) : NoFoldI is := by
  cases w with
  | w64 => dsimp only [x64VmoviWithIns] at h; cases h; exact x64Movi64Ins_nofold _ _
  | w128 => dsimp only [x64VmoviWithIns] at h; cases h; exact x64Movi128Ins_nofold _ _ _
  | w256 =>
    dsimp only [x64VmoviWithIns] at h
    repeat' (first
      | split at h
      | cases h
      | exact noFoldI_cons rfl noFoldI_nil
      | exact noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)
      | exact noFoldI_append (x64Movi64Ins_nofold _ _) (noFoldI_cons rfl noFoldI_nil))
  | w512 =>
    dsimp only [x64VmoviWithIns] at h
    repeat' (first
      | split at h
      | cases h
      | exact noFoldI_cons rfl noFoldI_nil
      | exact noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)
      | exact noFoldI_append (x64Movi64Ins_nofold _ _) (noFoldI_cons rfl noFoldI_nil))

public theorem x64VmoviIns_nofold {w : SlotWidth} {vd : RegMm} {c : BitVec 512} {is : List Instr}
    (h : x64VmoviIns w vd c = some is) : NoFoldI is :=
  x64VmoviWithIns_nofold h

private theorem x64SlotAddrIns_nofold (i : Nat) : NoFoldI (x64SlotAddrIns i).1 := by
  dsimp only [x64SlotAddrIns]; split
  · exact noFoldI_nil
  · exact noFoldI_cons rfl noFoldI_nil

public theorem x64VslotStIns_nofold (w : SlotWidth) (i : Nat) (vs : RegMm) :
    NoFoldI (x64VslotStIns w i vs) :=
  noFoldI_append (x64SlotAddrIns_nofold i) (noFoldI_cons (isFoldCandI_x64VmemI _ _ _ _) noFoldI_nil)

public theorem x64VslotLdIns_nofold (w : SlotWidth) (vd : RegMm) (i : Nat) :
    NoFoldI (x64VslotLdIns w vd i) :=
  noFoldI_append (x64SlotAddrIns_nofold i) (noFoldI_cons (isFoldCandI_x64VmemI _ _ _ _) noFoldI_nil)

private theorem x64AddrPrepIns_nofold (a : AddrArg Reg64) : NoFoldI (x64AddrPrepIns a).1 := by
  cases a with
  | imm _ => exact noFoldI_cons rfl noFoldI_nil
  | baseDisp _ _ =>
    dsimp only [x64AddrPrepIns]; split
    · exact noFoldI_nil
    · exact noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)
  | baseIdxDisp _ _ _ _ =>
    dsimp only [x64AddrPrepIns]; split
    · exact noFoldI_nil
    · exact noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)

public theorem x64VloadIns_nofold {t : Ty} {vd : RegMm} {a : AddrArg Reg64}
    {is : List Instr} {cl : FlagMask} (h : x64VloadIns t vd a = some (is, cl)) : NoFoldI is := by
  dsimp only [x64VloadIns] at h; peel_det h; cases h
  exact noFoldI_append (x64AddrPrepIns_nofold a)
    (noFoldI_cons (isFoldCandI_x64VmemI _ _ _ _) noFoldI_nil)

public theorem x64VstoreIns_nofold {t : Ty} {vs : RegMm} {a : AddrArg Reg64}
    {is : List Instr} {cl : FlagMask} (h : x64VstoreIns t vs a = some (is, cl)) : NoFoldI is := by
  dsimp only [x64VstoreIns] at h; peel_det h; cases h
  exact noFoldI_append (x64AddrPrepIns_nofold a)
    (noFoldI_cons (isFoldCandI_x64VmemI _ _ _ _) noFoldI_nil)

private theorem x64StageF64Ins_nofold {tmp : RegMm} {pa : PArg Reg64 RegMm CondCode f64}
    {is : List Instr} {r : RegMm} (h : x64StageF64Ins tmp pa = some (is, r)) : NoFoldI is := by
  cases pa <;> simp only [x64StageF64Ins] at h <;> cases h
  · exact noFoldI_nil
  · exact x64Movi64Ins_nofold _ _

private theorem x64LoadF64ToGprIns_nofold {rd : Reg64} {pa : PArg Reg64 RegMm CondCode f64}
    {is : List Instr} (h : x64LoadF64ToGprIns rd pa = some is) : NoFoldI is := by
  cases pa <;> simp only [x64LoadF64ToGprIns] at h <;> cases h
  · exact noFoldI_cons rfl noFoldI_nil
  · exact noFoldI_cons rfl noFoldI_nil

private theorem x64StageV4F64Ins_nofold {tmp : RegMm}
    {pa : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)}
    {is : List Instr} {r : RegMm} (h : x64StageV4F64Ins tmp pa = some (is, r)) : NoFoldI is := by
  cases pa <;> dsimp only [x64StageV4F64Ins] at h <;> peel_det h <;> cases h
  · exact noFoldI_nil
  · exact x64VmoviWithIns_nofold ‹_›

private theorem x64StageV8F64Ins_nofold {tmp : RegMm}
    {pa : PArg Reg64 RegMm CondCode (Ty.vec 3 f64)}
    {is : List Instr} {r : RegMm} (h : x64StageV8F64Ins tmp pa = some (is, r)) : NoFoldI is := by
  cases pa <;> dsimp only [x64StageV8F64Ins] at h <;> peel_det h <;> cases h
  · exact noFoldI_nil
  · exact x64VmoviWithIns_nofold ‹_›

public theorem x64EmitFmaMemIns_nofold {t : Ty} {vd : RegMm}
    {pa : PArg Reg64 RegMm CondCode t} {addrB : AddrArg Reg64}
    {pc : PArg Reg64 RegMm CondCode t} {is : List Instr} {cl : FlagMask}
    (h : x64EmitFmaMemIns t vd pa addrB pc = some (is, cl)) : NoFoldI is := by
  dsimp only [x64EmitFmaMemIns] at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h; exact noFoldI_append (x64AddrPrepIns_nofold _) (noFoldI_cons rfl noFoldI_nil)
      · cases h; split
        · exact noFoldI_append (noFoldI_append (noFoldI_append
            (noFoldI_cons rfl noFoldI_nil) (noFoldI_cons rfl noFoldI_nil))
            (x64AddrPrepIns_nofold _)) (noFoldI_cons rfl noFoldI_nil)
        · exact noFoldI_append (noFoldI_append (noFoldI_append
            noFoldI_nil (noFoldI_cons rfl noFoldI_nil))
            (x64AddrPrepIns_nofold _)) (noFoldI_cons rfl noFoldI_nil)
    · split at h
      · cases h; exact noFoldI_append (x64AddrPrepIns_nofold _) (noFoldI_cons rfl noFoldI_nil)
      · cases h; split
        · exact noFoldI_append (noFoldI_append (noFoldI_append
            (noFoldI_cons rfl noFoldI_nil) (noFoldI_cons rfl noFoldI_nil))
            (x64AddrPrepIns_nofold _)) (noFoldI_cons rfl noFoldI_nil)
        · exact noFoldI_append (noFoldI_append (noFoldI_append
            noFoldI_nil (noFoldI_cons rfl noFoldI_nil))
            (x64AddrPrepIns_nofold _)) (noFoldI_cons rfl noFoldI_nil)
    · cases h

public theorem x64EmitVfcvtMemIns_nofold {s d : Ty} {vd : RegMm} {addr : AddrArg Reg64}
    {is : List Instr} {cl : FlagMask} (h : x64EmitVfcvtMemIns s d vd addr = some (is, cl)) :
    NoFoldI is := by
  dsimp only [x64EmitVfcvtMemIns] at h; peel_det h; cases h
  exact noFoldI_append (x64AddrPrepIns_nofold _) (noFoldI_cons rfl noFoldI_nil)

public theorem x64EmitF64CmpJccIns_nofold {o : FCmpOp} {f : Fmt}
    {pa pb : PArg Reg64 RegMm CondCode (.float f)} {inv : Bool} {l : Sym}
    {is : List Instr} {cl : FlagMask} (h : x64EmitF64CmpJccIns o f pa pb inv l = some (is, cl)) :
    is ≠ [] ∧ NoFoldI is := by
  cases f with
  | s | h | q => dsimp only [x64EmitF64CmpJccIns] at h; cases h
  | d =>
    dsimp only [x64EmitF64CmpJccIns] at h
    cases pa <;> cases pb <;> peel_det h <;> cases h <;>
      exact ⟨by simp, by
        simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx,
          and_true, true_and]
        exact ⟨⟨x64StageF64Ins_nofold (by assumption), x64StageF64Ins_nofold (by assumption)⟩,
          rfl, rfl⟩⟩

private theorem noFoldI_of_emit {is : List Instr} :
    NoFoldI is → NoFoldI is := id

private theorem x64EmitUnaryIns_nofold {w : SlotWidth} {t : Ty} {vd : RegMm}
    {pa : PArg Reg64 RegMm CondCode t} {emit : RegMm → RegMm → Instr}
    (he : ∀ d s, isFoldCandI (emit d s) = false) {is : List Instr}
    (h : x64EmitUnaryIns w t vd pa emit = some is) : NoFoldI is := by
  cases pa <;> dsimp only [x64EmitUnaryIns] at h <;> peel_det h <;> cases h
  · exact noFoldI_cons (he _ _) noFoldI_nil
  · exact noFoldI_append (x64VmoviIns_nofold (by assumption)) (noFoldI_cons (he _ _) noFoldI_nil)

private theorem x64EmitVpadddIns_nofold {w : SlotWidth} {t : Ty} {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode t} {is : List Instr}
    (h : x64EmitVpadddIns w t vd pa pb = some is) : NoFoldI is := by
  cases pa <;> cases pb <;> dsimp only [x64EmitVpadddIns] at h <;> peel_det h <;> cases h <;>
    (simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_x64AvxI,
      and_true];
     repeat' (first | exact trivial | refine ⟨?_, ?_⟩ | exact x64VmoviIns_nofold (by assumption)))

private theorem x64EmitBinInPlaceIns_nofold {w : SlotWidth} {t : Ty} {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode t} {emit : RegMm → RegMm → Instr}
    (he : ∀ d s, isFoldCandI (emit d s) = false) {is : List Instr}
    (h : x64EmitBinInPlaceIns w t vd pa pb emit = some is) : NoFoldI is := by
  cases pa <;> cases pb <;> dsimp only [x64EmitBinInPlaceIns] at h <;> peel_det h <;> cases h <;>
    repeat' (first | split |
      (simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, he, x64VmovIns_nofold,
        and_true, true_and];
       repeat' (first
         | exact trivial
         | refine ⟨?_, ?_⟩
         | exact x64VmoviIns_nofold (by assumption))))

private theorem x64EmitTernlog1VecIns_nofold {w : SlotWidth} {vd rx : RegMm}
    {f0 f1 : BitVec 512} {is : List Instr}
    (h : x64EmitTernlog1VecIns w vd rx f0 f1 = some is) : NoFoldI is := by
  dsimp only [x64EmitTernlog1VecIns] at h; peel_det h <;> cases h <;>
    repeat' (first | split |
      (simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_x64AvxI,
        x64VmovIns_nofold, and_true, true_and];
       repeat' (first
         | exact trivial
         | refine ⟨?_, ?_⟩
         | exact x64VmoviIns_nofold (by assumption))))

private theorem x64EmitTernlogIns_nofold {w : SlotWidth} {t : Ty} {vd : RegMm} {imm : BitVec 8}
    {pa pb pc : PArg Reg64 RegMm CondCode t} {is : List Instr}
    (h : x64EmitTernlogIns w t vd imm pa pb pc = some is) : NoFoldI is := by
  cases pa <;> cases pb <;> cases pc <;> dsimp only [x64EmitTernlogIns] at h
  all_goals first
    | (cases h; done)
    | exact x64EmitTernlog1VecIns_nofold h
    | exact x64VmoviIns_nofold h
    | (try peel_det h
       all_goals
         cases h
         repeat split
         all_goals
           try simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx,
             x64VmovIns_nofold, and_true]
           repeat' (first | exact trivial | exact rfl | refine ⟨?_, ?_⟩ |
             exact x64VmoviIns_nofold (by assumption) |
             exact x64VmoviWithIns_nofold (by assumption)))

private theorem x64LoadI32ToGprIns_nofold {rd : Reg64} {pa : PArg Reg64 RegMm CondCode i32}
    {is : List Instr} (h : x64LoadI32ToGprIns rd pa = some is) : NoFoldI is := by
  cases pa <;> dsimp only [x64LoadI32ToGprIns] at h <;> cases h <;>
    exact noFoldI_cons rfl noFoldI_nil

private theorem x64LoadSubVec64Ins_nofold {t : Ty} {ht : t.size = 64} {vd : RegMm}
    {pa : PArg Reg64 RegMm CondCode t} {is : List Instr}
    (h : x64LoadSubVec64Ins ht vd pa = some is) : NoFoldI is := by
  cases pa <;> dsimp only [x64LoadSubVec64Ins] at h <;> cases h
  · exact noFoldI_cons rfl noFoldI_nil
  · exact x64Movi64Ins_nofold _ _

private theorem x64EmitMkpairFallbackIns_nofold {a b : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [a,
      b]} {dsts : Tup (PDst Reg64 RegMm CondCode) [.pair a b]}
    {is : List Instr} {cl : FlagMask} (h : x64EmitMkpairFallbackIns pas dsts = some (is, cl)) :
    NoFoldI is := by
  dsimp only [x64EmitMkpairFallbackIns] at h
  split at h
  · peel_det h; cases h
    simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx, and_true]
    exact ⟨⟨x64LoadI32ToGprIns_nofold (by assumption),
      x64LoadI32ToGprIns_nofold (by assumption)⟩, rfl, rfl⟩
  · peel_det h <;> cases h <;>
      repeat' (first | split |
        (simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff,
          isFoldCandI_avx, and_true];
         repeat' (first | exact trivial | exact rfl | refine ⟨?_, ?_⟩ |
           exact x64LoadSubVec64Ins_nofold (by assumption) |
           exact x64VmoviIns_nofold (by assumption) |
           exact x64VmovIns_nofold _ _ _)))
  · cases h

private theorem x64EmitMkpairIns_nofold {a b : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [a,
      b]} {dsts : Tup (PDst Reg64 RegMm CondCode) [.pair a b]}
    {is : List Instr} {cl : FlagMask} (h : x64EmitMkpairIns pas dsts = some (is, cl)) :
    NoFoldI is := by
  dsimp only [x64EmitMkpairIns] at h
  split at h
  · peel_det h; cases h
    simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx, and_true]
    exact ⟨x64StageF64Ins_nofold (by assumption), x64StageF64Ins_nofold (by assumption)⟩
  · dsimp only [bind, Option.bind] at h
    split at h <;> try (cases h; done)
    rename_i a' h1; split at h1 <;> cases h1
    all_goals
      split at h <;> try (cases h; done)
      all_goals
        cases h; split <;>
          simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx,
            x64Movi128VexIns_nofold, and_true]
  · rename_i a' b' _ _ _ _ pa pb vd _ _
    cases pa with
    | gpr _ => cases h
    | vec _ =>
      cases pb with
      | gpr _ => cases h
      | vec _ => cases h; exact noFoldI_cons rfl noFoldI_nil
      | imm c2 =>
        dsimp only [bind, Option.bind, Option.map] at h
        cases h2 : x64VmoviWithIns .mm14 .w256 .mm15 ((toBits (Ty.vec 2 f64) c2).setWidth 512) with
        | none => rw [h2] at h; cases h
        | some l2 =>
          rw [h2] at h; cases h
          exact noFoldI_append (x64VmoviWithIns_nofold h2) (noFoldI_cons rfl noFoldI_nil)
    | imm c1 =>
      cases pb with
      | gpr _ =>
        dsimp only [bind, Option.bind, Option.map] at h
        cases h1 : x64VmoviWithIns .mm14 .w256 .mm14 ((toBits (Ty.vec 2 f64) c1).setWidth 512) <;>
          rw [h1] at h <;> cases h
      | vec _ =>
        dsimp only [bind, Option.bind, Option.map] at h
        cases h1 : x64VmoviWithIns .mm14 .w256 .mm14 ((toBits (Ty.vec 2 f64) c1).setWidth 512) with
        | none => rw [h1] at h; cases h
        | some l1 =>
          rw [h1] at h; cases h
          simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx,
            and_true]
          exact x64VmoviWithIns_nofold h1
      | imm c2 =>
        dsimp only [bind, Option.bind, Option.map] at h
        cases h1 : x64VmoviWithIns .mm14 .w256 .mm14 ((toBits (Ty.vec 2 f64) c1).setWidth 512) with
        | none => rw [h1] at h; cases h
        | some l1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : x64VmoviWithIns .mm14 .w256 .mm15 ((toBits
            (Ty.vec 2 f64) c2).setWidth 512) with
          | none => rw [h2] at h; cases h
          | some l2 =>
            rw [h2] at h; cases h
            simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx,
              and_true]
            exact ⟨x64VmoviWithIns_nofold h1, x64VmoviWithIns_nofold h2⟩
  · exact x64EmitMkpairFallbackIns_nofold h

private theorem x64EmitUnpairFallbackIns_nofold {a b : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [.pair a b]} {dsts : Tup (PDst Reg64 RegMm CondCode) [a,
      b]}
    {is : List Instr} {cl : FlagMask} (h : x64EmitUnpairFallbackIns pas dsts = some (is, cl)) :
    NoFoldI is := by
  dsimp only [x64EmitUnpairFallbackIns] at h
  split at h
  · split at h
    · cases h
    · dsimp only [Option.map] at h
      split at h <;> try (cases h; done)
      rename_i lp hlp
      have hlp_nf : NoFoldI lp := by
        split at hlp <;> cases hlp
        · exact noFoldI_cons rfl noFoldI_nil
        · exact noFoldI_cons rfl noFoldI_nil
      cases h
      simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, and_true]
      exact ⟨hlp_nf, rfl, rfl, rfl⟩
  · split at h
    · cases h
    · split at h
      · split at h <;> try (cases h; done)
        all_goals
          cases h
          simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx,
            x64Movi64Ins_nofold, and_true]
      · cases h
  · cases h

private theorem x64EmitUnpairIns_nofold {a b : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [.pair a b]} {dsts : Tup (PDst Reg64 RegMm CondCode) [a,
      b]}
    {is : List Instr} {cl : FlagMask} (h : x64EmitUnpairIns pas dsts = some (is, cl)) :
    NoFoldI is := by
  dsimp only [x64EmitUnpairIns] at h
  split at h
  · split at h
    · cases h
    · split at h <;> try (cases h; done)
      all_goals
        cases h
        simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx,
          x64Movi64Ins_nofold, and_true]
  · split at h
    · cases h
    · split at h <;> try (cases h; done)
      all_goals
        cases h
        simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx,
          x64Movi128VexIns_nofold, and_true]
  · split at h
    · cases h
    · split at h <;> try (cases h; done)
      · cases h; simp only [noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx, and_true]
      · peel_det h; cases h
        simp only [noFoldI_append_iff]
        exact ⟨x64VmoviWithIns_nofold (by assumption), x64VmoviWithIns_nofold (by assumption)⟩
  · exact x64EmitUnpairFallbackIns_nofold h

private theorem x64WideTernlogBinIns_nofold {t : Ty} {imm : BitVec 8}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {is : List Instr} {cl : FlagMask} (h : x64WideTernlogBinIns imm pas dsts = some (is, cl)) :
    NoFoldI is := by
  dsimp only [x64WideTernlogBinIns] at h
  rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  cases pd <;> try (cases h; done)
  peel_det h; cases h
  exact x64EmitBinInPlaceIns_nofold (fun _ _ => isFoldCandI_x64AvxI _ _) (by assumption)

private theorem x64UniformShiftI32Ins_nofold {t : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {emit : SlotWidth → Nat → RegMm → RegMm → Instr}
    (he : ∀ w cnt d s, isFoldCandI (emit w cnt d s) = false) {is : List Instr} {cl : FlagMask}
    (h : x64UniformShiftI32Ins pas dsts emit = some (is, cl)) : NoFoldI is := by
  dsimp only [x64UniformShiftI32Ins] at h
  rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  cases pb <;> cases pd <;> try (cases h; done)
  peel_det h; cases h
  exact x64EmitUnaryIns_nofold (he _ _) (by assumption)

private theorem x64EmitF64BinIns_nofold {vd : RegMm} {pa pb : PArg Reg64 RegMm CondCode f64}
    {emit : RegMm → RegMm → RegMm → Instr} (he : ∀ d s1 s2, isFoldCandI (emit d s1 s2) = false)
    {is : List Instr} {cl : FlagMask} (h : x64EmitF64BinIns vd pa pb emit = some (is, cl)) :
    NoFoldI is := by
  dsimp only [x64EmitF64BinIns] at h; peel_det h; cases h
  simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, he, and_true]
  exact ⟨x64StageF64Ins_nofold (by assumption), x64StageF64Ins_nofold (by assumption)⟩

private theorem x64EmitF64FmaIns_nofold {vd : RegMm} {pa pb pc : PArg Reg64 RegMm CondCode f64}
    {is : List Instr} {cl : FlagMask} (h : x64EmitF64FmaIns vd pa pb pc = some (is, cl)) :
    NoFoldI is := by
  dsimp only [x64EmitF64FmaIns] at h; cases pc <;> peel_det h <;> cases h <;>
    repeat' (first | split |
      (simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx,
        x64Movi64Ins_nofold, and_true];
       repeat' (first | exact trivial | exact rfl | refine ⟨?_, ?_⟩ |
         exact x64StageF64Ins_nofold (by assumption))))

private theorem x64EmitF64BitUnaryIns_nofold {vd : RegMm} {pa : PArg Reg64 RegMm CondCode f64}
    {isAbs : Bool} {is : List Instr} {cl : FlagMask}
    (h : x64EmitF64BitUnaryIns vd pa isAbs = some (is, cl)) : NoFoldI is := by
  dsimp only [x64EmitF64BitUnaryIns] at h; peel_det h <;> cases h <;>
    (simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx, and_true];
     repeat' (first | exact trivial | exact rfl | refine ⟨?_, ?_⟩ |
       exact x64StageF64Ins_nofold (by assumption)))

private theorem x64EmitV4F64BinIns_nofold {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)}
    {emit : RegMm → RegMm → RegMm → Instr} (he : ∀ d s1 s2, isFoldCandI (emit d s1 s2) = false)
    {is : List Instr} {cl : FlagMask} (h : x64EmitV4F64BinIns vd pa pb emit = some (is, cl)) :
    NoFoldI is := by
  dsimp only [x64EmitV4F64BinIns] at h; peel_det h; cases h
  simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, he, and_true]
  exact ⟨x64StageV4F64Ins_nofold (by assumption), x64StageV4F64Ins_nofold (by assumption)⟩

private theorem x64EmitV4F64FmaIns_nofold {vd : RegMm}
    {pa pb pc : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)}
    {is : List Instr} {cl : FlagMask} (h : x64EmitV4F64FmaIns vd pa pb pc = some (is, cl)) :
    NoFoldI is := by
  dsimp only [x64EmitV4F64FmaIns] at h; cases pc <;> peel_det h <;> cases h <;>
    repeat' (first | split |
      (simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff,
        isFoldCandI_avx, and_true];
       repeat' (first | exact trivial | exact rfl | refine ⟨?_, ?_⟩ |
         exact x64StageV4F64Ins_nofold (by assumption) |
         exact x64VmoviWithIns_nofold (by assumption))))

private theorem x64EmitV4F64BitUnaryIns_nofold {vd : RegMm}
    {pa : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)} {isAbs : Bool}
    {is : List Instr} {cl : FlagMask}
    (h : x64EmitV4F64BitUnaryIns vd pa isAbs = some (is, cl)) : NoFoldI is := by
  dsimp only [x64EmitV4F64BitUnaryIns] at h; peel_det h <;> cases h <;>
    (simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff,
      isFoldCandI_avx, and_true];
     repeat' (first | exact trivial | exact rfl | refine ⟨?_, ?_⟩ |
       exact x64StageV4F64Ins_nofold (by assumption) |
       exact x64VmoviWithIns_nofold (by assumption)))

private theorem x64EmitV8F64BinIns_nofold {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode (Ty.vec 3 f64)}
    {emit : RegMm → RegMm → RegMm → Instr} (he : ∀ d s1 s2, isFoldCandI (emit d s1 s2) = false)
    {is : List Instr} {cl : FlagMask} (h : x64EmitV8F64BinIns vd pa pb emit = some (is, cl)) :
    NoFoldI is := by
  dsimp only [x64EmitV8F64BinIns] at h; peel_det h; cases h
  simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, he, and_true]
  exact ⟨x64StageV8F64Ins_nofold (by assumption), x64StageV8F64Ins_nofold (by assumption)⟩

private theorem x64EmitV8F64FmaIns_nofold {vd : RegMm}
    {pa pb pc : PArg Reg64 RegMm CondCode (Ty.vec 3 f64)}
    {is : List Instr} {cl : FlagMask} (h : x64EmitV8F64FmaIns vd pa pb pc = some (is, cl)) :
    NoFoldI is := by
  dsimp only [x64EmitV8F64FmaIns] at h; cases pc <;> peel_det h <;> cases h <;>
    repeat' (first | split |
      (simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff,
        isFoldCandI_avx, and_true];
       repeat' (first | exact trivial | exact rfl | refine ⟨?_, ?_⟩ |
         exact x64StageV8F64Ins_nofold (by assumption) |
         exact x64VmoviWithIns_nofold (by assumption))))

private theorem x64EmitV8F64BitUnaryIns_nofold {vd : RegMm}
    {pa : PArg Reg64 RegMm CondCode (Ty.vec 3 f64)} {isAbs : Bool}
    {is : List Instr} {cl : FlagMask}
    (h : x64EmitV8F64BitUnaryIns vd pa isAbs = some (is, cl)) : NoFoldI is := by
  dsimp only [x64EmitV8F64BitUnaryIns] at h; peel_det h <;> cases h <;>
    (simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff,
      isFoldCandI_avx, and_true];
     repeat' (first | exact trivial | exact rfl | refine ⟨?_, ?_⟩ |
       exact x64StageV8F64Ins_nofold (by assumption) |
       exact x64VmoviWithIns_nofold (by assumption)))

private theorem x64EmitF64VecBitBinIns_nofold {t : Ty} {isAnd : Bool}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {is : List Instr} {cl : FlagMask}
    (h : x64EmitF64VecBitBinIns isAnd pas dsts = some (is, cl)) : NoFoldI is := by
  dsimp only [x64EmitF64VecBitBinIns] at h
  split at h
  · exact x64EmitF64BinIns_nofold (fun _ _ _ => by cases isAnd <;> rfl) h
  · dsimp only [bind, Option.bind] at h
    split at h <;> try (cases h; done)
    all_goals
      split at h <;> try (cases h; done)
      all_goals
        cases h; split <;> cases isAnd <;>
          simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx,
            x64Movi128VexIns_nofold, and_true, ↓reduceIte, Bool.false_eq_true]
  · exact x64EmitV4F64BinIns_nofold (fun _ _ _ => by cases isAnd <;> rfl) h
  · exact x64EmitV8F64BinIns_nofold (fun _ _ _ => by cases isAnd <;> rfl) h
  · cases h

private theorem x64EmitF64CmpIns_nofold {o : FCmpOp} {pa pb : PArg Reg64 RegMm CondCode f64}
    {pd : PDst Reg64 RegMm CondCode .bool} {is : List Instr} {cl : FlagMask}
    (h : x64EmitF64CmpIns o pa pb pd = some (is, cl)) : NoFoldI is := by
  cases pd with
  | vec _ => dsimp only [x64EmitF64CmpIns] at h; cases h
  | gpr rd =>
    dsimp only [x64EmitF64CmpIns] at h
    split at h
    · cases h; exact noFoldI_cons (isFoldCandI_x64MoviI _ _) noFoldI_nil
    · peel_det h; cases h
      cases o <;>
        (simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx,
          and_true];
         repeat' (first | exact trivial | exact rfl | refine ⟨?_, ?_⟩ |
           exact x64StageF64Ins_nofold (by assumption)))
  | flag cc =>
    cases pa <;> cases pb <;>
      dsimp only [x64EmitF64CmpIns, x64StageF64Ins, bind, Option.bind] at h <;>
      try (cases h; done)
    all_goals
      split at h <;> cases h <;>
        simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx,
          x64Movi64Ins_nofold, and_true]

private theorem x64EmitF64SelectIns_nofold {vd : RegMm} {pc : PArg Reg64 RegMm CondCode .bool}
    {pa pb : PArg Reg64 RegMm CondCode f64} {is : List Instr} {cl : FlagMask}
    (h : x64EmitF64SelectIns vd pc pa pb = some (is, cl)) : NoFoldI is := by
  cases pc with
  | imm b =>
    dsimp only [x64EmitF64SelectIns] at h
    split at h <;> cases h
    · exact noFoldI_cons rfl noFoldI_nil
    · exact x64Movi64Ins_nofold _ _
  | flag cc =>
    dsimp only [x64EmitF64SelectIns] at h; peel_det h; cases h
    simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx, and_true]
    exact ⟨⟨x64LoadF64ToGprIns_nofold (by assumption),
      x64LoadF64ToGprIns_nofold (by assumption)⟩, rfl⟩
  | gpr rc =>
    dsimp only [x64EmitF64SelectIns] at h; peel_det h; cases h
    simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx, and_true]
    exact ⟨⟨x64LoadF64ToGprIns_nofold (by assumption),
      x64LoadF64ToGprIns_nofold (by assumption)⟩, rfl, rfl⟩
  | vec _ => cases h

private theorem x64EmitSitofp64Ins_nofold {n : Nat} {vd : RegMm}
    {pa : PArg Reg64 RegMm CondCode (.bits n)} {is : List Instr} {cl : FlagMask}
    (h : x64EmitSitofp64Ins n vd pa = some (is, cl)) : NoFoldI is := by
  cases pa with
  | gpr _ =>
    dsimp only [x64EmitSitofp64Ins] at h
    split at h <;> cases h <;>
      (simp only [noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx, and_true];
       repeat' (first | exact trivial | exact rfl | refine ⟨?_, ?_⟩))
  | imm _ =>
    dsimp only [x64EmitSitofp64Ins] at h; split at h <;> cases h; exact x64Movi64Ins_nofold _ _
  | vec _ => cases h

private theorem x64EmitUitofp64Ins_nofold {n : Nat} {vd : RegMm}
    {pa : PArg Reg64 RegMm CondCode (.bits n)} {is : List Instr} {cl : FlagMask}
    (h : x64EmitUitofp64Ins n vd pa = some (is, cl)) : NoFoldI is := by
  cases pa with
  | gpr _ =>
    dsimp only [x64EmitUitofp64Ins] at h
    split at h <;> cases h <;>
      (simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx,
        x64Movi64Ins_nofold, and_true];
       repeat' (first | exact trivial | exact rfl | refine ⟨?_, ?_⟩))
  | imm _ =>
    dsimp only [x64EmitUitofp64Ins] at h; split at h <;> cases h; exact x64Movi64Ins_nofold _ _
  | vec _ => cases h

private theorem x64EmitFptosi64Ins_nofold {n : Nat} {rd : Reg64}
    {pa : PArg Reg64 RegMm CondCode f64} {is : List Instr} {cl : FlagMask}
    (h : x64EmitFptosi64Ins n rd pa = some (is, cl)) : NoFoldI is := by
  dsimp only [x64EmitFptosi64Ins] at h
  cases h1 : x64StageF64Ins .mm14 pa with
  | none => rw [h1] at h; cases h
  | some p =>
    rw [h1] at h; dsimp only [bind, Option.bind] at h
    split at h <;> cases h <;>
      exact noFoldI_append (x64StageF64Ins_nofold h1) (noFoldI_cons rfl noFoldI_nil)

private theorem x64EmitFptoui64Ins_nofold {n : Nat} {rd : Reg64}
    {pa : PArg Reg64 RegMm CondCode f64} {is : List Instr} {cl : FlagMask}
    (h : x64EmitFptoui64Ins n rd pa = some (is, cl)) : NoFoldI is := by
  dsimp only [x64EmitFptoui64Ins] at h
  split at h
  · cases h1 : x64StageF64Ins .mm14 pa with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1] at h; dsimp only [bind, Option.bind] at h; cases h
      exact noFoldI_append (x64StageF64Ins_nofold h1) (noFoldI_cons rfl noFoldI_nil)
  · cases h1 : x64StageF64Ins .mm14 pa with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1] at h; dsimp only [bind, Option.bind] at h; cases h
      exact noFoldI_append (x64StageF64Ins_nofold h1) (noFoldI_cons rfl noFoldI_nil)
  · cases h1 : x64StageF64Ins .mm14 pa with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1] at h; dsimp only [bind, Option.bind] at h; cases h
      exact noFoldI_append (x64StageF64Ins_nofold h1) (noFoldI_cons rfl noFoldI_nil)
  · cases pa <;> dsimp only at h <;> cases h <;>
      (simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_avx,
        isFoldCandI_x64MoviI, x64Movi64Ins_nofold, and_true, true_and];
       repeat' (first | exact trivial | exact rfl | refine ⟨?_, ?_⟩))
  · cases h

private theorem x64EmitF64BitcastIns_nofold {t u : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [u]}
    {is : List Instr} {cl : FlagMask}
    (h : x64EmitF64BitcastIns t u pas dsts = some (is, cl)) : NoFoldI is := by
  dsimp only [x64EmitF64BitcastIns] at h
  split at h
  · peel_det h; cases h; exact x64LoadF64ToGprIns_nofold (by assumption)
  · cases h; exact noFoldI_cons rfl noFoldI_nil
  · cases h; exact x64Movi64Ins_nofold _ _
  · cases h

private theorem x64EmitVfcvtIns_nofold {s d : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [s]} {dsts : Tup (PDst Reg64 RegMm CondCode) [d]}
    {is : List Instr} {cl : FlagMask} (h : x64EmitVfcvtIns s d pas dsts = some (is, cl)) :
    NoFoldI is := by
  dsimp only [x64EmitVfcvtIns] at h
  split at h
  · split at h
    · cases h; exact noFoldI_cons rfl noFoldI_nil
    · cases h; exact noFoldI_append (x64Movi128VexIns_nofold _ _ _ _) (noFoldI_cons rfl noFoldI_nil)
    · cases h
  · cases h

private theorem x64BinInPlace128Ins_nofold {t : Ty} {ok : Bool}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {emit : RegMm → RegMm → Instr} (he : ∀ d s, isFoldCandI (emit d s) = false)
    {is : List Instr} {cl : FlagMask}
    (h : x64BinInPlace128Ins ok pas dsts emit = some (is, cl)) : NoFoldI is := by
  dsimp only [x64BinInPlace128Ins] at h
  rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  cases pd <;> try (split at h <;> cases h; done)
  peel_det h; cases h
  exact x64EmitBinInPlaceIns_nofold he (by assumption)

public theorem x64VopIns_nofold {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {is : List Instr} {cl : FlagMask} (h : x64VopIns code pas dsts = some (is, cl)) :
    NoFoldI is := by
  cases code <;> dsimp only [x64VopIns] at h <;> try cases h
  case copy | declassify =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    cases pd <;> cases pa <;> peel_det h <;> cases h
    · exact x64VmovIns_nofold _ _ _
    · exact x64VmoviIns_nofold (by assumption)
  case add =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    cases pd <;> peel_det h <;> cases h
    exact x64EmitVpadddIns_nofold (by assumption)
  case and | xor =>
    split at h
    · exact x64EmitF64VecBitBinIns_nofold h
    · exact x64WideTernlogBinIns_nofold h
  case or =>
    split at h
    · cases h
    · exact x64WideTernlogBinIns_nofold h
  case not =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    cases pd <;> peel_det h <;> cases h
    exact x64EmitUnaryIns_nofold (fun _ _ => isFoldCandI_x64AvxI _ _) (by assumption)
  case ternlog =>
    rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    cases pd <;> peel_det h <;> cases h
    exact x64EmitTernlogIns_nofold (by assumption)
  case rotr | lshr => exact x64UniformShiftI32Ins_nofold (fun _ _ _ _ => isFoldCandI_x64AvxI _ _) h
  case shufd =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    cases pd <;> peel_det h <;> cases h
    exact x64EmitUnaryIns_nofold (fun _ _ => rfl) (by assumption)
  case shufb | alignr | blendw => exact x64BinInPlace128Ins_nofold (fun _ _ => rfl) h
  case fadd | fsub =>
    split at h
    · exact x64EmitF64BinIns_nofold (fun _ _ _ => rfl) h
    · exact x64EmitV4F64BinIns_nofold (fun _ _ _ => rfl) h
    · exact x64EmitV8F64BinIns_nofold (fun _ _ _ => rfl) h
    · exact x64BinInPlace128Ins_nofold (fun _ _ => rfl) h
  case fmul =>
    split at h
    · exact x64EmitF64BinIns_nofold (fun _ _ _ => rfl) h
    · exact x64EmitV4F64BinIns_nofold (fun _ _ _ => rfl) h
    · exact x64EmitV8F64BinIns_nofold (fun _ _ _ => rfl) h
    · cases h
  case fdiv =>
    split at h
    · exact x64EmitF64BinIns_nofold (fun _ _ _ => rfl) h
    · cases h
  case ffma =>
    split at h
    · exact x64EmitF64FmaIns_nofold h
    · exact x64EmitV4F64FmaIns_nofold h
    · exact x64EmitV8F64FmaIns_nofold h
    · cases h
  case fsqrt =>
    split at h
    · peel_det h; cases h
      exact noFoldI_append (x64StageF64Ins_nofold (by assumption)) (noFoldI_cons rfl noFoldI_nil)
    · cases h
  case fneg | fabs =>
    split at h
    · exact x64EmitF64BitUnaryIns_nofold h
    · exact x64EmitV4F64BitUnaryIns_nofold h
    · exact x64EmitV8F64BitUnaryIns_nofold h
    · cases h
  case fcmp =>
    split at h
    · exact x64EmitF64CmpIns_nofold h
    · cases h
  case select =>
    split at h
    · exact x64EmitF64SelectIns_nofold h
    · cases h
  case bitcast => exact x64EmitF64BitcastIns_nofold h
  case sitofp =>
    split at h
    · exact x64EmitSitofp64Ins_nofold h
    · cases h
  case uitofp =>
    split at h
    · exact x64EmitUitofp64Ins_nofold h
    · cases h
  case fptosi =>
    split at h
    · exact x64EmitFptosi64Ins_nofold h
    · cases h
  case fptoui =>
    split at h
    · exact x64EmitFptoui64Ins_nofold h
    · cases h
  case vfcvt => exact x64EmitVfcvtIns_nofold h
  case mkpair => exact x64EmitMkpairIns_nofold h
  case unpair => exact x64EmitUnpairIns_nofold h

end LeanQbe.T.Amd64
