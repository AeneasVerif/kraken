/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.BlockLayout
public import LeanQbe.T.Amd64.Targ
public import LeanQbe.T.BlockLayoutTarget
import LeanQbe.T.CodeLayout
import LeanQbe.T.OpsLemmas

/-!
# SysV x86-64 Block-Placement Layout Soundness (`Amd64/BlockLayoutLemmas`)

Instantiates `BlockLayout.LayoutHostSpec x64Target x64LayoutOps` via PC/label-independence of
relocatable x86-64 directives and dual-start (`0x10000000` / `0x90000000`) `x64BranchHost`
simulation, yielding `x64_lowerFn_layout_correct` with zero per-ISel-snippet `PureB` obligations.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open Std
open Kraken (Labels unresolvedLabel require_access NondetSupportingType AddressBound)
open LeanQbe.T
open LeanQbe.T.BlockLayout

/-! ## 1. `LayoutOpsLaw x64LayoutOps` & Label-Hygiene Exports -/

public theorem x64LayoutOps_law : LayoutOpsLaw x64LayoutOps where
  labelOf_mkLabel _ := rfl
  eq_mkLabel_of_labelOf d l h := by cases d <;> cases h; rfl
  jmpOf_mkJmp _ := rfl
  eq_mkJmp_of_jmpOf d l h := by
    cases d with
    | instr i =>
      cases i with
      | regular a o op =>
        cases a <;> cases o <;> try (cases h; done)
        dsimp only [x64LayoutOps] at h
        cases op <;> try (cases h; done)
        rename_i tgt; cases tgt <;> try (cases h; done)
        rename_i ce; cases ce <;> try (cases h; done)
        rename_i e1 e2
        cases e1 <;> cases e2 <;> try (cases h; done)
        injection h with h; subst h; rfl
      | avx _ _ _ => cases h
    | _ => cases h
  condOf_mkCond _ _ := rfl
  eq_mkCond_of_condOf d cc l h := by
    cases d with
    | instr i =>
      cases i with
      | regular a o op =>
        cases a <;> cases o <;> try (cases h; done)
        dsimp only [x64LayoutOps] at h
        cases op <;> try (cases h; done)
        injection h with h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      | avx _ _ _ => cases h
    | _ => cases h
  labelOf_mkJmp _ := rfl
  labelOf_mkCond _ _ := rfl
  jmpOf_mkLabel _ := rfl
  condOf_mkLabel _ := rfl
  jmpOf_mkCond _ _ := rfl
  condOf_mkJmp _ := rfl
  isNoFall_mkCond _ _ := rfl
  isCall_mkJmp _ := rfl
  isCall_mkCond _ _ := rfl
  isNoFall_mkLabel _ := rfl
  isCall_mkLabel _ := rfl
  isNoFall_of_isCall d h := by
    cases d with
    | instr i =>
      cases i with
      | regular _ _ op => cases op <;> first | rfl | cases h
      | avx _ _ _ => cases h
    | _ => cases h

public theorem x64LayoutDirs_label_mem_of_mem (ds : List Directive) (l : Sym)
    (h : Kraken.Directive.label l ∈ ds) : Kraken.Directive.label l ∈ x64LayoutDirs ds :=
  layoutDirs_label_mem_of_mem x64LayoutOps_law ds l h

public theorem x64LayoutDirs_label_mem_or_syn (ds : List Directive) (fn l : Sym)
    (h0 : ds.head? = some (Kraken.Directive.label fn))
    (h : Kraken.Directive.label l ∈ x64LayoutDirs ds) :
    Kraken.Directive.label l ∈ ds ∨ ∃ a : Nat, l = Rega.lname fn a :=
  layoutDirs_label_mem_or_syn x64LayoutOps_law ds fn l h0 h

public theorem x64LayoutDirs_labelsUnique (ds : List Directive)
    (hu : ∀ (i j : Nat) (l : Sym), ds[i]? = some (Kraken.Directive.label l) →
      ds[j]? = some (Kraken.Directive.label l) → i = j) :
    ∀ (i j : Nat) (l : Sym), (x64LayoutDirs ds)[i]? = some (Kraken.Directive.label l) →
      (x64LayoutDirs ds)[j]? = some (Kraken.Directive.label l) → i = j :=
  layoutDirs_labelsUnique x64LayoutOps_law ds hu

/-! ## 2. Trap Padding Directive (`x64PadDir`) -/

/-- Non-executable 1-byte trap directive separating `origCode` from external labels in `origProg`
and terminating `x64BranchHost`. -/
@[expose] public def x64PadDir : Directive := .byteArray (ByteArray.mk #[0])

private theorem x64PadDir_size (L : Kraken.LayoutSpec _root_.Instr ConstExpr) (i : Nat) :
    L.size x64PadDir i = 1 := by
  simp [x64PadDir, Kraken.LayoutSpec.size, ByteArray.size]

private theorem x64PadDir_interp_all [Labels] (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (P : MachineState → Prop) :
    (x64PadDir.interp s p next jmp).All P → False := by
  simp [x64PadDir, Directive.interp, ByteArray.isEmpty, ByteArray.size, Kraken.Effects.All]

/-! ## 3. PC/Label-Independence and `Effects.All` Zipping for Pure Straightline x86-64 Ops -/

private theorem x64ConstPure_interp_eq {L1 L2 : Labels} {e : ConstExpr}
    (hp : x64ConstPure e = true) (p1 p2 : Std.Rco Int64) :
    @ConstExpr.interp! L1 e p1 = @ConstExpr.interp! L2 e p2 := by
  induction e with
  | int64 _ => rfl
  | add e1 e2 ih1 ih2 =>
    simp only [x64ConstPure, Bool.and_eq_true] at hp
    simp only [ConstExpr.interp!, ih1 hp.1, ih2 hp.2]
  | sub e1 e2 ih1 ih2 =>
    simp only [x64ConstPure, Bool.and_eq_true] at hp
    simp only [ConstExpr.interp!, ih1 hp.1, ih2 hp.2]
  | label _ | before_current_instruction | after_current_instruction =>
    simp [x64ConstPure] at hp

private theorem x64AddrPure_interp_eq {L1 L2 : Labels} [AddressSize] {a : AddrExpr}
    (hp : x64AddrPure a = true) (regs : Reg64s) (p1 p2 : Std.Rco Int64) :
    @AddrExpr.interp L1 _ a regs p1 = @AddrExpr.interp L2 _ a regs p2 := by
  simp only [x64AddrPure, Bool.and_eq_true] at hp
  unfold AddrExpr.interp
  rw [@x64ConstPure_interp_eq L1 L2 a.disp hp.2 p1 p2]
  cases hb : a.base with
  | none => rfl
  | some b =>
    cases b with
    | reg _ => rfl
    | rip =>
      have hne := hp.1
      rw [hb] at hne
      exact absurd hne (by decide)

private theorem x64ShiftPure_interp_eq {L1 L2 : Labels} {sc : ShiftCountExpr}
    (hp : x64ShiftPure sc = true) (s : MachineData) (p1 p2 : Std.Rco Int64) :
    @ShiftCountExpr.interp L1 sc s p1 = @ShiftCountExpr.interp L2 sc s p2 := by
  cases sc with
  | cl => rfl
  | imm8 e =>
    simp only [x64ShiftPure] at hp
    simp only [ShiftCountExpr.interp, @x64ConstPure_interp_eq L1 L2 e hp p1 p2]

private theorem x64ShiftPure_interpMasked_eq {L1 L2 : Labels} {sc : ShiftCountExpr}
    (hp : x64ShiftPure sc = true) (s : MachineData) (p1 p2 : Std.Rco Int64) (w : Width) :
    @ShiftCountExpr.interpMasked L1 sc s p1 w = @ShiftCountExpr.interpMasked L2 sc s p2 w := by
  simp only [ShiftCountExpr.interpMasked, @x64ShiftPure_interp_eq L1 L2 sc hp s p1 p2]

private theorem require_access_zip
    (req : Std.Rco AddressBound → (Unit → Effects) → Effects)
    (hreq : ∀ span k P, (req span k).All P ↔ (k ()).All P)
    (addr : BitVec 64) (bytes : BitVec 64)
    {k1 k2 k3 : Unit → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (require_access req addr bytes k1).All P1)
    (h2 : (require_access req addr bytes k2).All P2)
    (hk : (k1 ()).All P1 → (k2 ()).All P2 → (k3 ()).All P3) :
    (require_access req addr bytes k3).All P3 := by
  unfold require_access at h1 h2 ⊢
  by_cases hcond : (addr.toFin.castSucc : Nat) + bytes.toNat ≤ 2 ^ 64
  · simp only [hcond, ↓reduceDIte, hreq] at h1 h2 ⊢
    exact hk h1 h2
  · simp only [hcond, ↓reduceDIte, hreq] at h1 h2 ⊢
    exact hk h1 h2

private theorem load_zip {s : MachineData} {addr : BitVec 64} {w : Width}
    {r1 r2 r3 : w.type → MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (s.load addr w r1).All P1) (h2 : (s.load addr w r2).All P2)
    (hr : ∀ v s', (r1 v s').All P1 → (r2 v s').All P2 → (r3 v s').All P3) :
    (s.load addr w r3).All P3 := by
  unfold MachineData.load at h1 h2 ⊢
  refine require_access_zip Kraken.Effects.require_read_access (fun _ _ _ =>
    Iff.rfl) addr _ h1 h2 ?_
  cases Mem.loadInt s.dmem addr w.bytes with
  | none => intro hn _; exact False.elim hn
  | some i => exact hr (.ofInt _ i) s

private theorem store_zip {s : MachineData} {addr : BitVec 64} {w : Width} {v : w.type}
    {r1 r2 r3 : MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (s.store addr v r1).All P1) (h2 : (s.store addr v r2).All P2)
    (hr : ∀ s', (r1 s').All P1 → (r2 s').All P2 → (r3 s').All P3) :
    (s.store addr v r3).All P3 := by
  unfold MachineData.store at h1 h2 ⊢
  refine require_access_zip Kraken.Effects.require_write_access (fun _ _ _ =>
    Iff.rfl) addr _ h1 h2 ?_
  cases Mem.loadInt s.dmem addr w.bytes with
  | none => intro hn _; exact False.elim hn
  | some _ => exact hr _

private theorem loadAvx_zip {s : MachineData} {addr : BitVec 64} {w : AvxWidth} {ca : Bool}
    {r1 r2 r3 : w.type → MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (s.loadAvx addr w r1 ca).All P1) (h2 : (s.loadAvx addr w r2 ca).All P2)
    (hr : ∀ v s', (r1 v s').All P1 → (r2 v s').All P2 → (r3 v s').All P3) :
    (s.loadAvx addr w r3 ca).All P3 := by
  unfold MachineData.loadAvx at h1 h2 ⊢
  by_cases hca : (ca && !isAligned w.bytes addr) = true
  · simp [hca, Kraken.Effects.All] at h1
  · simp only [Bool.eq_false_iff.mpr hca, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    refine require_access_zip Kraken.Effects.require_read_access (fun _ _ _ =>
      Iff.rfl) addr _ h1 h2 ?_
    cases Mem.loadInt s.dmem addr w.bytes with
    | none => intro hn _; exact False.elim hn
    | some i => exact hr (.ofInt _ i) s

private theorem storeAvx_zip {s : MachineData} {addr : BitVec 64} {w : AvxWidth} {v : w.type}
    {ca : Bool} {r1 r2 r3 : MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (s.storeAvx addr v r1 ca).All P1) (h2 : (s.storeAvx addr v r2 ca).All P2)
    (hr : ∀ s', (r1 s').All P1 → (r2 s').All P2 → (r3 s').All P3) :
    (s.storeAvx addr v r3 ca).All P3 := by
  unfold MachineData.storeAvx at h1 h2 ⊢
  by_cases hca : (ca && !isAligned w.bytes addr) = true
  · simp [hca, Kraken.Effects.All] at h1
  · simp only [Bool.eq_false_iff.mpr hca, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    refine require_access_zip Kraken.Effects.require_write_access (fun _ _ _ =>
      Iff.rfl) addr _ h1 h2 ?_
    cases Mem.loadInt s.dmem addr w.bytes with
    | none => intro hn _; exact False.elim hn
    | some _ => exact hr _

private theorem rm_zip {w : Width} {L1 L2 L3 : Labels} [AddressSize] {rm : RegOrMem w}
    (hp : x64RmPure rm = true) {s : MachineData} {p1 p2 p3 : Std.Rco Int64}
    {r1 r2 r3 : w.type → MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (@RegOrMem.interp w L1 _ rm s p1 r1).All P1)
    (h2 : (@RegOrMem.interp w L2 _ rm s p2 r2).All P2)
    (hr : ∀ v s', (r1 v s').All P1 → (r2 v s').All P2 → (r3 v s').All P3) :
    (@RegOrMem.interp w L3 _ rm s p3 r3).All P3 := by
  cases rm with
  | reg r => exact hr _ s h1 h2
  | mem a =>
    simp only [x64RmPure] at hp
    simp only [RegOrMem.interp] at h1 h2 ⊢
    rw [@x64AddrPure_interp_eq L1 L3 _ a hp s.regs p1 p3] at h1
    rw [@x64AddrPure_interp_eq L2 L3 _ a hp s.regs p2 p3] at h2
    exact load_zip h1 h2 hr

private theorem opd_zip {w : Width} {L1 L2 L3 : Labels} [AddressSize] {o : Operand w}
    (hp : x64OpdPure o = true) {s : MachineData} {p1 p2 p3 : Std.Rco Int64}
    {r1 r2 r3 : w.type → MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (@Operand.interp w L1 _ o s p1 r1).All P1)
    (h2 : (@Operand.interp w L2 _ o s p2 r2).All P2)
    (hr : ∀ v s', (r1 v s').All P1 → (r2 v s').All P2 → (r3 v s').All P3) :
    (@Operand.interp w L3 _ o s p3 r3).All P3 := by
  cases o with
  | regOrMem rm => exact rm_zip hp h1 h2 hr
  | imm e =>
    simp only [x64OpdPure] at hp
    simp only [Operand.interp] at h1 h2 ⊢
    rw [@x64ConstPure_interp_eq L1 L3 e hp p1 p3] at h1
    rw [@x64ConstPure_interp_eq L2 L3 e hp p2 p3] at h2
    exact hr _ s h1 h2

private theorem set_zip {w : Width} {L1 L2 L3 : Labels} [AddressSize] {dst : Dst w}
    (hp : x64RmPure dst = true) {s : MachineData} {v : w.type} {p1 p2 p3 : Std.Rco Int64}
    {r1 r2 r3 : MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (@MachineData.set w L1 _ s dst v p1 r1).All P1)
    (h2 : (@MachineData.set w L2 _ s dst v p2 r2).All P2)
    (hr : ∀ s', (r1 s').All P1 → (r2 s').All P2 → (r3 s').All P3) :
    (@MachineData.set w L3 _ s dst v p3 r3).All P3 := by
  cases dst with
  | reg r => exact hr _ h1 h2
  | mem a =>
    simp only [x64RmPure] at hp
    simp only [MachineData.set] at h1 h2 ⊢
    rw [@x64AddrPure_interp_eq L1 L3 _ a hp s.regs p1 p3] at h1
    rw [@x64AddrPure_interp_eq L2 L3 _ a hp s.regs p2 p3] at h2
    exact store_zip h1 h2 hr

private theorem avxRm_zip {w : AvxWidth} {L1 L2 L3 : Labels} [AddressSize] {rm : AvxRegOrMem w}
    (hp : x64AvxRmPure rm = true) {s : MachineData} {p1 p2 p3 : Std.Rco Int64} {ca : Bool}
    {r1 r2 r3 : w.type → MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (@AvxRegOrMem.interp w L1 _ rm s p1 r1 ca).All P1)
    (h2 : (@AvxRegOrMem.interp w L2 _ rm s p2 r2 ca).All P2)
    (hr : ∀ v s', (r1 v s').All P1 → (r2 v s').All P2 → (r3 v s').All P3) :
    (@AvxRegOrMem.interp w L3 _ rm s p3 r3 ca).All P3 := by
  cases rm with
  | avx r => exact hr _ s h1 h2
  | mem a =>
    simp only [x64AvxRmPure] at hp
    simp only [AvxRegOrMem.interp] at h1 h2 ⊢
    rw [@x64AddrPure_interp_eq L1 L3 _ a hp s.regs p1 p3] at h1
    rw [@x64AddrPure_interp_eq L2 L3 _ a hp s.regs p2 p3] at h2
    exact loadAvx_zip h1 h2 hr

private theorem setAvx_zip {w : AvxWidth} {L1 L2 L3 : Labels} [AddressSize] {dst : AvxDst w}
    (hp : x64AvxRmPure dst = true) {s : MachineData} {v : w.type} {p1 p2 p3 : Std.Rco Int64}
    {ca : Bool} {r1 r2 r3 : MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (@MachineData.setAvx w L1 _ s dst v p1 r1 ca).All P1)
    (h2 : (@MachineData.setAvx w L2 _ s dst v p2 r2 ca).All P2)
    (hr : ∀ s', (r1 s').All P1 → (r2 s').All P2 → (r3 s').All P3) :
    (@MachineData.setAvx w L3 _ s dst v p3 r3 ca).All P3 := by
  cases dst with
  | avx r => exact hr _ h1 h2
  | mem a =>
    simp only [x64AvxRmPure] at hp
    simp only [MachineData.setAvx] at h1 h2 ⊢
    rw [@x64AddrPure_interp_eq L1 L3 _ a hp s.regs p1 p3] at h1
    rw [@x64AddrPure_interp_eq L2 L3 _ a hp s.regs p2 p3] at h2
    exact storeAvx_zip h1 h2 hr

private theorem setAvxLegacy_zip {w : AvxWidth} {L1 L2 L3 : Labels} [AddressSize] {dst : AvxDst w}
    (hp : x64AvxRmPure dst = true) {s : MachineData} {v : w.type} {p1 p2 p3 : Std.Rco Int64}
    {ca : Bool} {r1 r2 r3 : MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (@MachineData.setAvxLegacy w L1 _ s dst v p1 r1 ca).All P1)
    (h2 : (@MachineData.setAvxLegacy w L2 _ s dst v p2 r2 ca).All P2)
    (hr : ∀ s', (r1 s').All P1 → (r2 s').All P2 → (r3 s').All P3) :
    (@MachineData.setAvxLegacy w L3 _ s dst v p3 r3 ca).All P3 := by
  cases dst with
  | avx r => exact hr _ h1 h2
  | mem a =>
    simp only [x64AvxRmPure] at hp
    simp only [MachineData.setAvxLegacy] at h1 h2 ⊢
    rw [@x64AddrPure_interp_eq L1 L3 _ a hp s.regs p1 p3] at h1
    rw [@x64AddrPure_interp_eq L2 L3 _ a hp s.regs p2 p3] at h2
    exact storeAvx_zip h1 h2 hr

private theorem repeatString_zip [AddressSize]
    {step : MachineData → (MachineData → Effects) → Effects}
    {count : Nat} {s : MachineData}
    {r1 r2 r3 : MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (MachineData.repeatString step count s r1).All P1)
    (h2 : (MachineData.repeatString step count s r2).All P2)
    (hstep : ∀ s r1 r2 r3 P1 P2 P3,
      (step s r1).All P1 → (step s r2).All P2 →
      (∀ s', (r1 s').All P1 → (r2 s').All P2 → (r3 s').All P3) →
      (step s r3).All P3)
    (hr : ∀ s', (r1 s').All P1 → (r2 s').All P2 → (r3 s').All P3) :
    (MachineData.repeatString step count s r3).All P3 := by
  induction count generalizing s with
  | zero => exact hr s h1 h2
  | succ c ih =>
    simp only [MachineData.repeatString] at h1 h2 ⊢
    exact hstep s _ _ _ P1 P2 P3 h1 h2 (fun s' h1' h2' => ih h1' h2')

private theorem undef_zip {α : Type} [NondetSupportingType α]
    {k1 k2 k3 : α → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (Kraken.Effects.undefined k1).All P1) (h2 : (Kraken.Effects.undefined k2).All P2)
    (hk : ∀ v, (k1 v).All P1 → (k2 v).All P2 → (k3 v).All P3) :
    (Kraken.Effects.undefined k3).All P3 :=
  fun v => hk v (h1 v) (h2 v)

private theorem repString_zip [addrSz : AddressSize]
    {step : MachineData → (MachineData → Effects) → Effects}
    {rs : List Reg64} {s : MachineData}
    {r1 r2 r3 : MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (MachineData.repString step rs s r1).All P1)
    (h2 : (MachineData.repString step rs s r2).All P2)
    (hstep : ∀ s r1 r2 r3 P1 P2 P3,
      (step s r1).All P1 → (step s r2).All P2 →
      (∀ s', (r1 s').All P1 → (r2 s').All P2 → (r3 s').All P3) →
      (step s r3).All P3)
    (hr : ∀ s', (r1 s').All P1 → (r2 s').All P2 → (r3 s').All P3) :
    (MachineData.repString step rs s r3).All P3 := by
  unfold MachineData.repString at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  by_cases hc : ((s.regs.get (Reg.low .rcx addrSz.address_size)).toNat == 0 &&
      addrSz.address_size == .W32) = true
  · simp only [hc, ↓reduceIte] at h1 h2 ⊢
    exact undef_zip h1 h2 fun _ ha hb => hr _ ha hb
  · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    exact repeatString_zip h1 h2 hstep hr

private theorem x64OpStraightPure_zip {w : Width} {L1 L2 L3 : Labels} [AddressSize]
    {op : Operation w} (hp : x64OpStraightPure op = true)
    (s : MachineData) (p1 p2 p3 : Std.Rco Int64)
    {n1 n2 n3 : MachineData → Effects}
    {j1 j2 j3 : Int64 → MachineData → Effects}
    {P1 P2 P3 : MachineState → Prop}
    (h1 : (@Operation.interp L1 _ w op p1 s n1 j1).All P1)
    (h2 : (@Operation.interp L2 _ w op p2 s n2 j2).All P2)
    (hn : ∀ s', (n1 s').All P1 → (n2 s').All P2 → (n3 s').All P3) :
    (@Operation.interp L3 _ w op p3 s n3 j3).All P3 := by
  cases op with
  | jcc _ _ | jmp _ | call _ | ret => cases hp
  | mov d src =>
    dsimp only [x64OpStraightPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact opd_zip hp.2 h1 h2 fun v s' h1' h2' => set_zip hp.1 h1' h2' hn
  | movsx d src | movzx d src =>
    dsimp only [x64OpStraightPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp.2 h1 h2 fun v s' h1' h2' => set_zip hp.1 h1' h2' hn
  | cmovcc cc dst src =>
    dsimp only [x64OpStraightPure] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp h1 h2 fun v s' h1' h2' => hn _ h1' h2'
  | setcc cc dst =>
    dsimp only [x64OpStraightPure] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact set_zip hp h1 h2 hn
  | lea dst a =>
    dsimp only [x64OpStraightPure] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    rw [@x64AddrPure_interp_eq L1 L3 _ a hp s.regs p1 p3] at h1
    rw [@x64AddrPure_interp_eq L2 L3 _ a hp s.regs p2 p3] at h2
    exact hn _ h1 h2
  | push src =>
    dsimp only [x64OpStraightPure] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact opd_zip hp h1 h2 fun v s' h1' h2' => store_zip h1' h2' hn
  | pop dst =>
    dsimp only [x64OpStraightPure] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact load_zip h1 h2 fun v s' h1' h2' => set_zip hp h1' h2' hn
  | movs rep =>
    dsimp only [Operation.interp] at h1 h2 ⊢
    cases rep
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      exact load_zip h1 h2 fun v s' h1' h2' => store_zip h1' h2' fun s'' => hn _
    · simp only [↓reduceIte] at h1 h2 ⊢
      exact repString_zip h1 h2 (fun s' _ _ _ _ _ _ ha hb hr =>
        load_zip ha hb fun v s'' ha' hb' => store_zip ha' hb' fun s''' => hr _) hn
  | stos rep =>
    dsimp only [Operation.interp] at h1 h2 ⊢
    cases rep
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      exact store_zip h1 h2 fun s' => hn _
    · simp only [↓reduceIte] at h1 h2 ⊢
      exact repString_zip h1 h2 (fun s' _ _ _ _ _ _ ha hb hr => store_zip ha hb fun s'' => hr _) hn
  | add d src | adc d src | sub d src | sbb d src =>
    dsimp only [x64OpStraightPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact opd_zip hp.2 h1 h2 fun a s1 h1' h2' =>
      rm_zip hp.1 h1' h2' fun b s2 h1'' h2'' => set_zip hp.1 h1'' h2'' hn
  | cmp d src =>
    dsimp only [x64OpStraightPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp.1 h1 h2 fun a s1 h1' h2' =>
      opd_zip hp.2 h1' h2' fun b s2 h1'' h2'' => hn _ h1'' h2''
  | inc d | dec d | neg d =>
    dsimp only [x64OpStraightPure] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp h1 h2 fun a s1 h1' h2' => set_zip hp h1' h2' hn
  | adcx dst src | adox dst src =>
    dsimp only [x64OpStraightPure] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp h1 h2 fun b s1 h1' h2' => hn _ h1' h2'
  | mul src =>
    dsimp only [x64OpStraightPure] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp h1 h2 fun b s1 h1' h2' =>
      undef_zip h1' h2' fun _ h1' h2' =>
      undef_zip h1' h2' fun _ h1' h2' =>
      undef_zip h1' h2' fun _ h1' h2' =>
      undef_zip h1' h2' fun _ h1' h2' => hn _ h1' h2'
  | mulx hi lo src =>
    dsimp only [x64OpStraightPure] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp h1 h2 fun b s1 h1' h2' => hn _ h1' h2'
  | imul1 src =>
    dsimp only [x64OpStraightPure] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp h1 h2 fun b s1 h1' h2' =>
      undef_zip h1' h2' fun _ h1' h2' =>
      undef_zip h1' h2' fun _ h1' h2' =>
      undef_zip h1' h2' fun _ h1' h2' =>
      undef_zip h1' h2' fun _ h1' h2' => hn _ h1' h2'
  | imul dst? s1 s2 =>
    dsimp only [x64OpStraightPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    cases dst? with
    | none =>
      dsimp only at h1 h2 ⊢
      exact rm_zip hp.1.2 h1 h2 fun a s1' h1' h2' =>
        opd_zip hp.2 h1' h2' fun b s2' h1'' h2'' =>
          set_zip hp.1.2 h1'' h2'' fun s3 ha hb =>
            undef_zip ha hb fun _ ha hb =>
            undef_zip ha hb fun _ ha hb =>
            undef_zip ha hb fun _ ha hb =>
            undef_zip ha hb fun _ ha hb => hn _ ha hb
    | some d =>
      dsimp only at h1 h2 ⊢
      exact rm_zip hp.1.2 h1 h2 fun a s1' h1' h2' =>
        opd_zip hp.2 h1' h2' fun b s2' h1'' h2'' =>
          set_zip hp.1.1 h1'' h2'' fun s3 ha hb =>
            undef_zip ha hb fun _ ha hb =>
            undef_zip ha hb fun _ ha hb =>
            undef_zip ha hb fun _ ha hb =>
            undef_zip ha hb fun _ ha hb => hn _ ha hb
  | div src | idiv src =>
    dsimp only [x64OpStraightPure] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp h1 h2 fun b s1 h1' h2' => by
      cases w <;> dsimp only at h1' h2' ⊢ <;>
        split at h1' <;> split at h2' <;> split <;>
          first
          | contradiction
          | exact False.elim h1'
          | exact undef_zip h1' h2' fun _ ha hb => hn _ ha hb
  | test a b =>
    dsimp only [x64OpStraightPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp.1 h1 h2 fun va s1 h1' h2' =>
      opd_zip hp.2 h1' h2' fun vb s2 h1'' h2'' =>
        undef_zip h1'' h2'' fun _ ha hb => hn _ ha hb
  | and d src | or d src | xor d src =>
    dsimp only [x64OpStraightPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp.1 h1 h2 fun va s1 h1' h2' =>
      opd_zip hp.2 h1' h2' fun vb s2 h1'' h2'' =>
        undef_zip h1'' h2'' fun _ ha hb => set_zip hp.1 ha hb hn
  | not d =>
    dsimp only [x64OpStraightPure] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp h1 h2 fun a s1 h1' h2' => set_zip hp h1' h2' hn
  | shl d sc | shr d sc =>
    dsimp only [x64OpStraightPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp.1 h1 h2 fun a s1 h1' h2' => by
      rw [@x64ShiftPure_interpMasked_eq L1 L3 sc hp.2 s1 p1 p3 w] at h1'
      rw [@x64ShiftPure_interpMasked_eq L2 L3 sc hp.2 s1 p2 p3 w] at h2'
      generalize @ShiftCountExpr.interpMasked L3 sc s1 p3 w = cnt at h1' h2' ⊢
      by_cases h0 : (cnt == 0) = true
      · simp only [h0, ↓reduceIte] at h1' h2' ⊢
        exact set_zip hp.1 h1' h2' hn
      · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
        refine undef_zip h1' h2' fun _ h1' h2' => ?_
        by_cases hlt : cnt < w.bits
        · simp only [hlt, ↓reduceIte] at h1' h2' ⊢
          by_cases h1c : (cnt == 1) = true
          · simp only [h1c, ↓reduceIte] at h1' h2' ⊢; exact set_zip hp.1 h1' h2' hn
          · simp only [Bool.eq_false_iff.mpr h1c, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
            exact undef_zip h1' h2' fun _ ha hb => set_zip hp.1 ha hb hn
        · simp only [hlt, ↓reduceIte] at h1' h2' ⊢
          refine undef_zip h1' h2' fun _ h1' h2' => ?_
          by_cases h1c : (cnt == 1) = true
          · simp only [h1c, ↓reduceIte] at h1' h2' ⊢; exact set_zip hp.1 h1' h2' hn
          · simp only [Bool.eq_false_iff.mpr h1c, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
            exact undef_zip h1' h2' fun _ ha hb => set_zip hp.1 ha hb hn
  | sar d sc =>
    dsimp only [x64OpStraightPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp.1 h1 h2 fun a s1 h1' h2' => by
      rw [@x64ShiftPure_interpMasked_eq L1 L3 sc hp.2 s1 p1 p3 w] at h1'
      rw [@x64ShiftPure_interpMasked_eq L2 L3 sc hp.2 s1 p2 p3 w] at h2'
      generalize @ShiftCountExpr.interpMasked L3 sc s1 p3 w = cnt at h1' h2' ⊢
      by_cases h0 : (cnt == 0) = true
      · simp only [h0, ↓reduceIte] at h1' h2' ⊢
        exact set_zip hp.1 h1' h2' hn
      · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
        refine undef_zip h1' h2' fun _ h1' h2' => ?_
        by_cases h1c : (cnt == 1) = true
        · simp only [h1c, ↓reduceIte] at h1' h2' ⊢; exact set_zip hp.1 h1' h2' hn
        · simp only [Bool.eq_false_iff.mpr h1c, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
          exact undef_zip h1' h2' fun _ ha hb => set_zip hp.1 ha hb hn
  | shld d _ sc | shrd d _ sc =>
    dsimp only [x64OpStraightPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp.1 h1 h2 fun a s1 h1' h2' => by
      dsimp only [Reg.interp] at h1' h2' ⊢
      rw [@x64ShiftPure_interpMasked_eq L1 L3 sc hp.2 s1 p1 p3 w] at h1'
      rw [@x64ShiftPure_interpMasked_eq L2 L3 sc hp.2 s1 p2 p3 w] at h2'
      generalize @ShiftCountExpr.interpMasked L3 sc s1 p3 w = cnt at h1' h2' ⊢
      by_cases h0 : (cnt == 0) = true
      · simp only [h0, ↓reduceIte] at h1' h2' ⊢
        exact set_zip hp.1 h1' h2' hn
      · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
        by_cases hgt : cnt > w.bits
        · simp only [hgt, ↓reduceIte] at h1' h2' ⊢
          exact fun st v => set_zip hp.1 (h1' st v) (h2' st v) hn
        · simp only [hgt, ↓reduceIte] at h1' h2' ⊢
          refine undef_zip h1' h2' fun _ h1' h2' => ?_
          by_cases h1c : (cnt == 1) = true
          · simp only [h1c, ↓reduceIte] at h1' h2' ⊢; exact set_zip hp.1 h1' h2' hn
          · simp only [Bool.eq_false_iff.mpr h1c, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
            exact undef_zip h1' h2' fun _ ha hb => set_zip hp.1 ha hb hn
  | rol d sc | ror d sc | rcl d sc | rcr d sc =>
    dsimp only [x64OpStraightPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp.1 h1 h2 fun a s1 h1' h2' => by
      rw [@x64ShiftPure_interpMasked_eq L1 L3 sc hp.2 s1 p1 p3 w] at h1'
      rw [@x64ShiftPure_interpMasked_eq L2 L3 sc hp.2 s1 p2 p3 w] at h2'
      generalize @ShiftCountExpr.interpMasked L3 sc s1 p3 w = cnt at h1' h2' ⊢
      by_cases h0 : (cnt == 0) = true
      · simp only [h0, ↓reduceIte] at h1' h2' ⊢
        exact set_zip hp.1 h1' h2' hn
      · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
        by_cases h1c : (cnt == 1) = true
        · simp only [h1c, ↓reduceIte] at h1' h2' ⊢; exact set_zip hp.1 h1' h2' hn
        · simp only [Bool.eq_false_iff.mpr h1c, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
          exact undef_zip h1' h2' fun _ ha hb => set_zip hp.1 ha hb hn
  | bswap _ =>
    dsimp only [Operation.interp] at h1 h2 ⊢
    cases w <;> dsimp only at h1 h2 ⊢
    · exact fun v => hn _ (h1 v) (h2 v)
    · exact fun v => hn _ (h1 v) (h2 v)
    · exact hn _ h1 h2
    · exact hn _ h1 h2
  | cld | std | nop _ | nopalign _ _ | prefetch _ _ =>
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact hn _ h1 h2
  | lzcnt _ src | tzcnt _ src =>
    dsimp only [x64OpStraightPure] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp h1 h2 fun a s1 h1' h2' =>
      undef_zip h1' h2' fun _ h1' h2' => hn _ h1' h2'
  | bsr _ src =>
    dsimp only [x64OpStraightPure] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp h1 h2 fun a s1 h1' h2' =>
      undef_zip h1' h2' fun _ h1' h2' => hn _ h1' h2'
  | popcnt _ src =>
    dsimp only [x64OpStraightPure] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp h1 h2 fun a s1 h1' h2' => hn _ h1' h2'
  | btc dst src =>
    dsimp only [x64OpStraightPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    refine opd_zip hp.2 h1 h2 fun b s1 h1' h2' => ?_
    cases dst with
    | reg r =>
      exact rm_zip hp.1 h1' h2' fun a s2 h1'' h2'' =>
        undef_zip h1'' h2'' fun _ h1''' h2''' => set_zip hp.1 h1''' h2''' fun s3 h1'''' h2'''' =>
          hn _ h1'''' h2''''
    | mem a =>
      cases src with
      | regOrMem rm =>
        cases rm with
        | reg _ =>
          dsimp only [x64RmPure] at hp
          dsimp only at h1' h2' ⊢
          rw [@x64AddrPure_interp_eq L1 L3 _ a hp.1 s1.regs p1 p3] at h1'
          rw [@x64AddrPure_interp_eq L2 L3 _ a hp.1 s1.regs p2 p3] at h2'
          exact load_zip h1' h2' fun val s2 h1'' h2'' =>
            undef_zip h1'' h2'' fun _ h1''' h2''' =>
              store_zip h1''' h2''' fun s3 h1'''' h2'''' => hn _ h1'''' h2''''
        | mem _ =>
          exact rm_zip hp.1 h1' h2' fun a s2 h1'' h2'' =>
            undef_zip h1'' h2'' fun _ h1''' h2''' =>
              set_zip hp.1 h1''' h2''' fun s3 h1'''' h2'''' => hn _ h1'''' h2''''
      | imm _ =>
        exact rm_zip hp.1 h1' h2' fun a s2 h1'' h2'' =>
          undef_zip h1'' h2'' fun _ h1''' h2''' => set_zip hp.1 h1''' h2''' fun s3 h1'''' h2'''' =>
            hn _ h1'''' h2''''
  | xchg dst _ =>
    dsimp only [x64OpStraightPure] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp h1 h2 fun a s1 h1' h2' =>
      set_zip hp h1' h2' fun s2 h1'' h2'' => hn _ h1'' h2''
  | shlx _ src _ | shrx _ src _ | sarx _ src _ =>
    dsimp only [x64OpStraightPure] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp h1 h2 fun a s1 h1' h2' => hn _ h1' h2'
  | rorx _ src imm =>
    dsimp only [x64OpStraightPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [Operation.interp] at h1 h2 ⊢
    exact rm_zip hp.1 h1 h2 fun a s1 h1' h2' => by
      rw [@x64ConstPure_interp_eq L1 L3 imm hp.2 p1 p3] at h1'
      rw [@x64ConstPure_interp_eq L2 L3 imm hp.2 p2 p3] at h2'
      exact hn _ h1' h2'

private theorem avxRm64_zip {w : AvxWidth} {L1 L2 L3 : Labels} [AddressSize]
    {rm : AvxRegOrMem w} (hp : x64AvxRmPure rm = true) {s : MachineData}
    {p1 p2 p3 : Std.Rco Int64} {r1 r2 r3 : BitVec 64 → MachineData → Effects}
    {P1 P2 P3 : MachineState → Prop}
    (h1 : (@AvxRegOrMem.interp64 w L1 _ rm s p1 r1).All P1)
    (h2 : (@AvxRegOrMem.interp64 w L2 _ rm s p2 r2).All P2)
    (hr : ∀ v s', (r1 v s').All P1 → (r2 v s').All P2 → (r3 v s').All P3) :
    (@AvxRegOrMem.interp64 w L3 _ rm s p3 r3).All P3 := by
  cases rm with
  | avx r => exact hr _ _ h1 h2
  | mem a =>
    dsimp only [AvxRegOrMem.interp64] at h1 h2 ⊢
    rw [@x64AddrPure_interp_eq L1 L3 _ a hp s.regs p1 p3] at h1
    rw [@x64AddrPure_interp_eq L2 L3 _ a hp s.regs p2 p3] at h2
    exact load_zip h1 h2 hr

private theorem x64AvxOpPure_zip {w : AvxWidth} {L1 L2 L3 : Labels} [AddressSize]
    {op : AvxOperation w} (hp : x64AvxOpPure op = true)
    (s : MachineData) (p1 p2 p3 : Std.Rco Int64)
    {n1 n2 n3 : MachineData → Effects}
    {P1 P2 P3 : MachineState → Prop}
    (h1 : (@AvxOperation.interp L1 _ w op p1 s n1).All P1)
    (h2 : (@AvxOperation.interp L2 _ w op p2 s n2).All P2)
    (hn : ∀ s', (n1 s').All P1 → (n2 s').All P2 → (n3 s').All P3) :
    (@AvxOperation.interp L3 _ w op p3 s n3).All P3 := by
  cases op with
  | movups d src | movaps d src | movdqu d src | movdqa d src =>
    dsimp only [x64AvxOpPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    exact avxRm_zip hp.2 h1 h2 fun v s1 h1' h2' => setAvxLegacy_zip hp.1 h1' h2' hn
  | vmovups d src | vmovaps d src | vmovdqu d src | vmovdqa d src
  | vmovdqu32 d src | vmovdqa32 d src | vmovupd d src =>
    dsimp only [x64AvxOpPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    exact avxRm_zip hp.2 h1 h2 fun v s1 h1' h2' => setAvx_zip hp.1 h1' h2' hn
  | subps d src | addps d src | paddd d src | pshufb d src
  | sha256rnds2 d src | sha256msg1 d src | sha256msg2 d src =>
    dsimp only [x64AvxOpPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    exact avxRm_zip hp.2 h1 h2 fun a s1 h1' h2' =>
      avxRm_zip hp.1 h1' h2' fun b s2 h1'' h2'' => setAvxLegacy_zip hp.1 h1'' h2'' hn
  | pshufd d src imm =>
    dsimp only [x64AvxOpPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    exact avxRm_zip hp.1.2 h1 h2 fun a s1 h1' h2' => by
      rw [@x64ConstPure_interp_eq L1 L3 imm hp.2 p1 p3] at h1'
      rw [@x64ConstPure_interp_eq L2 L3 imm hp.2 p2 p3] at h2'
      exact setAvxLegacy_zip hp.1.1 h1' h2' hn
  | palignr d src imm | pblendw d src imm =>
    dsimp only [x64AvxOpPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    exact avxRm_zip hp.1.2 h1 h2 fun a s1 h1' h2' =>
      avxRm_zip hp.1.1 h1' h2' fun b s2 h1'' h2'' => by
        rw [@x64ConstPure_interp_eq L1 L3 imm hp.2 p1 p3] at h1''
        rw [@x64ConstPure_interp_eq L2 L3 imm hp.2 p2 p3] at h2''
        exact setAvxLegacy_zip hp.1.1 h1'' h2'' hn
  | vprord d src imm | vpsrld d src imm =>
    dsimp only [x64AvxOpPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    exact avxRm_zip hp.1.2 h1 h2 fun b s1 h1' h2' => by
      rw [@x64ConstPure_interp_eq L1 L3 imm hp.2 p1 p3] at h1'
      rw [@x64ConstPure_interp_eq L2 L3 imm hp.2 p2 p3] at h2'
      exact setAvx_zip hp.1.1 h1' h2' hn
  | vmovIn _ d src =>
    dsimp only [x64AvxOpPure] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    exact rm_zip hp h1 h2 fun v s1 h1' h2' => hn _ h1' h2'
  | vmovOut _ d src =>
    dsimp only [x64AvxOpPure] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    exact set_zip hp h1 h2 hn
  | vmovq _ _ | vzeroupper =>
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    exact hn _ h1 h2
  | vpaddd d s1 s2 | vpshufb d s1 s2 =>
    dsimp only [x64AvxOpPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    exact avxRm_zip hp.2 h1 h2 fun b s1' h1' h2' =>
      avxRm_zip hp.1.2 h1' h2' fun a s2' h1'' h2'' => setAvx_zip hp.1.1 h1'' h2'' hn
  | vpermi2q d s1 s2 | vpermi2d d s1 s2 =>
    dsimp only [x64AvxOpPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    exact avxRm_zip hp.2 h1 h2 fun b s1' h1' h2' =>
      avxRm_zip hp.1.2 h1' h2' fun a s2' h1'' h2'' =>
        avxRm_zip hp.1.1 h1'' h2'' fun idx s3' h1''' h2''' => setAvx_zip hp.1.1 h1''' h2''' hn
  | vshufps d s1 s2 imm | vinserti64x4 d s1 s2 imm =>
    dsimp only [x64AvxOpPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    exact avxRm_zip hp.1.2 h1 h2 fun b s1' h1' h2' =>
      avxRm_zip hp.1.1.2 h1' h2' fun a s2' h1'' h2'' => by
        rw [@x64ConstPure_interp_eq L1 L3 imm hp.2 p1 p3] at h1''
        rw [@x64ConstPure_interp_eq L2 L3 imm hp.2 p2 p3] at h2''
        exact setAvx_zip hp.1.1.1 h1'' h2'' hn
  | vpternlogd d s2 s3 imm =>
    dsimp only [x64AvxOpPure] at hp; simp only [Bool.and_eq_true] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    exact avxRm_zip hp.1.2 h1 h2 fun c s1' h1' h2' =>
      avxRm_zip hp.1.1.2 h1' h2' fun b s2' h1'' h2'' =>
        avxRm_zip hp.1.1.1 h1'' h2'' fun a s3' h1''' h2''' => by
          rw [@x64ConstPure_interp_eq L1 L3 imm hp.2 p1 p3] at h1'''
          rw [@x64ConstPure_interp_eq L2 L3 imm hp.2 p2 p3] at h2'''
          exact setAvx_zip hp.1.1.1 h1''' h2''' hn
  | vaddsd _ _ src | vsubsd _ _ src | vmulsd _ _ src | vdivsd _ _ src | vsqrtsd _ _ src
  | vfmadd231sd _ _ src | vucomisd _ src | vcvttsd2si _ _ src =>
    dsimp only [x64AvxOpPure] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    exact avxRm64_zip hp h1 h2 fun v s1 h1' h2' => hn _ h1' h2'
  | vcvtsi2sd _ _ _ src =>
    dsimp only [x64AvxOpPure] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    exact rm_zip hp h1 h2 fun v s1 h1' h2' => hn _ h1' h2'
  | vpand _ _ src | vpxor _ _ src | vpcmpeqd _ _ src
  | vaddpd _ _ src | vsubpd _ _ src | vmulpd _ _ src | vfmadd231pd _ _ src
  | vunpcklpd _ _ src | vunpckhpd _ _ src | vpandq _ _ src | vpxorq _ _ src =>
    dsimp only [x64AvxOpPure] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    exact avxRm_zip hp h1 h2 fun v s1 h1' h2' => hn _ h1' h2'
  | vbroadcastsd _ src =>
    dsimp only [x64AvxOpPure] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    exact avxRm64_zip hp h1 h2 fun v s1 h1' h2' => hn _ h1' h2'
  | vcvtps2pd _ src =>
    dsimp only [x64AvxOpPure] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    cases w with
    | W128 => exact avxRm64_zip hp h1 h2 fun v s1 h1' h2' => hn _ h1' h2'
    | W256 | W512 => exact avxRm_zip hp h1 h2 fun v s1 h1' h2' => hn _ h1' h2'
  | vpsrlq _ _ imm | vpsllq _ _ imm =>
    dsimp only [x64AvxOpPure] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    rw [@x64ConstPure_interp_eq L1 L3 imm hp p1 p3] at h1
    rw [@x64ConstPure_interp_eq L2 L3 imm hp p2 p3] at h2
    exact hn _ h1 h2
  | vinsertf128 _ _ src imm | vinsertf64x4 _ _ src imm =>
    dsimp only [x64AvxOpPure] at hp
    simp only [Bool.and_eq_true] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    exact avxRm_zip hp.1 h1 h2 fun v s1 h1' h2' => by
      rw [@x64ConstPure_interp_eq L1 L3 imm hp.2 p1 p3] at h1'
      rw [@x64ConstPure_interp_eq L2 L3 imm hp.2 p2 p3] at h2'
      exact hn _ h1' h2'
  | vextractf128 dst _ imm | vextractf64x4 dst _ imm =>
    dsimp only [x64AvxOpPure] at hp
    simp only [Bool.and_eq_true] at hp
    dsimp only [AvxOperation.interp] at h1 h2 ⊢
    rw [@x64ConstPure_interp_eq L1 L3 imm hp.2 p1 p3] at h1
    rw [@x64ConstPure_interp_eq L2 L3 imm hp.2 p2 p3] at h2
    exact setAvx_zip hp.1 h1 h2 hn

/-! ## 4. Synthetic `x64BranchHost` and Dual-Start Simulation -/

private def branchProg (c : List Directive) (l? : Option Sym) : Program :=
  c ++ match l? with
    | none => [x64PadDir]
    | some l => [x64PadDir, .label l, x64PadDir]

@[instance_reducible] private def branchLayout (start : Int64) :
    Kraken.LayoutSpec _root_.Instr ConstExpr where
  start := start
  instrSize _ := 1
  instrSize_pos _ := Nat.zero_lt_one

private theorem dir_size_one_of_reloc_or_pad (L : Kraken.LayoutSpec _root_.Instr ConstExpr)
    (hsz : ∀ i, L.instrSize i = 1)
    {d : Directive} (hnl : ∀ l, d ≠ .label l)
    (hrel : x64DirRelocatable d = true ∨ d = x64PadDir) (i : Nat) :
    L.size d i = 1 := by
  rcases hrel with hr | rfl
  · cases d with
    | instr _ => exact hsz i
    | label l => exact absurd rfl (hnl l)
    | byteArray _ | word _ _ => cases hr
  · exact x64PadDir_size L i

private theorem sizeBefore_branchProg (c : List Directive) (l? : Option Sym) (start : Int64)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1) :
    let exe := (branchLayout start).apply (branchProg c l?)
    (∀ i ≤ c.length + 1, exe.sizeBefore i = i) ∧
    (∀ i, exe.sizeBefore i ≤ c.length + 2) := by
  have hall1 : ∀ i (hi : i < c.length),
      (branchLayout start).size c[i] i = 1 := fun i hi => by
    have h0 := hsz1 c[i] (List.getElem_mem hi)
    cases hc : c[i] with
    | instr _ => rfl
    | label _ => rw [hc] at h0; simp [Kraken.LayoutSpec.size] at h0
    | byteArray bs => rw [hc] at h0; simpa [Kraken.LayoutSpec.size] using h0
    | word n _ => rw [hc] at h0; simpa [Kraken.LayoutSpec.size] using h0
  have hsb_le : ∀ i ≤ c.length + 1,
      ((branchLayout start).apply (branchProg c l?)).sizeBefore i = i := by
    intro i hi
    induction i with
    | zero => simp [Kraken.Executable.sizeBefore]
    | succ i' ih =>
      have hget : (branchProg c l?)[i']? = some (if h : i' < c.length then c[i'] else x64PadDir) :=
        by
        unfold branchProg
        by_cases hlt : i' < c.length
        · simp only [hlt, ↓reduceDIte]
          rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
        · have heq : i' = c.length := by omega
          subst heq
          simp only [hlt, ↓reduceDIte, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          cases l? <;> rfl
      have hsz_i' : (branchLayout start).size (if h : i' < c.length then c[i'] else x64PadDir) i' =
        1 := by
        split
        · exact hall1 i' ‹_›
        · exact x64PadDir_size _ _
      have hex_get : ((branchLayout start).apply (branchProg c l?)).program[i']? =
          some { directive := (if h : i' < c.length then c[i'] else x64PadDir), size := 1 } := by
        rw [Kraken.LayoutSpec.apply_getElem?, hget]; simp [hsz_i']
      rw [Kraken.Executable.sizeBefore_succ _ hex_get, ih (by omega)]
  refine ⟨hsb_le, fun i => ?_⟩
  have hle_tot :=
    Kraken.Executable.sizeBefore_le_total ((branchLayout start).apply (branchProg c l?)) i
  cases l? with
  | none =>
    have hlen : ((branchLayout start).apply (branchProg c none)).program.length = c.length + 1 := by
      simp [Kraken.LayoutSpec.apply_eq, branchProg]
    rw [hlen, hsb_le _ (Nat.le_refl _)] at hle_tot
    omega
  | some l =>
    have hsb2 : ((branchLayout start).apply (branchProg c (some l))).sizeBefore (c.length + 2) =
        c.length + 1 := by
      have hget : (branchProg c (some l))[c.length + 1]? = some (.label l) := by
        simp [branchProg]
      have hex_get : ((branchLayout start).apply (branchProg c (some l))).program[c.length + 1]? =
          some { directive := .label l, size := 0 } := by
        rw [Kraken.LayoutSpec.apply_getElem?, hget]; rfl
      rw [Kraken.Executable.sizeBefore_succ _ hex_get, hsb_le _ (Nat.le_refl _)]
      rfl
    have hsb3 : ((branchLayout start).apply (branchProg c (some l))).sizeBefore (c.length + 3) =
        c.length + 2 := by
      have hget : (branchProg c (some l))[c.length + 2]? = some x64PadDir := by
        simp [branchProg]
      have hex_get : ((branchLayout start).apply (branchProg c (some l))).program[c.length + 2]? =
          some { directive := x64PadDir, size := 1 } := by
        rw [Kraken.LayoutSpec.apply_getElem?, hget]; simp [x64PadDir_size]
      rw [Kraken.Executable.sizeBefore_succ _ hex_get, hsb2]
      rfl
    have hlen : ((branchLayout start).apply (branchProg c (some l))).program.length =
      c.length + 3 := by
      simp [Kraken.LayoutSpec.apply_eq, branchProg]
    rw [hlen, hsb3] at hle_tot
    exact hle_tot

private theorem int64_ofNat_toNat {m : Nat} (hm : m < 2 ^ 64) :
    (Int64.ofNat m).toBitVec.toNat = m := by
  change (BitVec.ofNat 64 m).toNat = m
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]

private theorem int64_add_ofNat_inj {start : Int64} {a b : Nat}
    (ha : a < 2 ^ 63) (hb : b < 2 ^ 63)
    (heq : start + Int64.ofNat a = start + Int64.ofNat b) : a = b := by
  have h1 : start.toBitVec + (Int64.ofNat a).toBitVec = start.toBitVec + (Int64.ofNat b).toBitVec :=
    by
    have := congrArg Int64.toBitVec heq
    simpa [Int64.toBitVec_add] using this
  have h2 : (Int64.ofNat a).toBitVec = (Int64.ofNat b).toBitVec := by
    have := congrArg (fun x => x - start.toBitVec) h1
    simpa [BitVec.add_comm start.toBitVec, BitVec.add_sub_cancel] using this
  have h3 := congrArg BitVec.toNat h2
  rw [int64_ofNat_toNat (by omega), int64_ofNat_toNat (by omega)] at h3
  exact h3

@[instance_reducible] private def mkBranchHost (c : List Directive) (l? : Option Sym)
  (start : Int64)
    (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1) : Host where
  prog := branchProg c l?
  layout := (branchLayout start).toLayout _
  addr_determines_offset j k heq := by
    have hbd := (sizeBefore_branchProg c l? start hsz1).2
    dsimp only [Kraken.LayoutSpec.apply] at hbd
    exact int64_add_ofNat_inj (by have := hbd j; omega) (by have := hbd k; omega) heq

private theorem branchHost_addrOf_le (c : List Directive) (l? : Option Sym) (start : Int64)
    (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    {i : Nat} (hi : i ≤ c.length + 1) :
    @Host.addrOf (mkBranchHost c l? start hlen hsz1) i = start + Int64.ofNat i := by
  show start + Int64.ofNat (((branchLayout start).apply (branchProg c l?)).sizeBefore i) =
    start + Int64.ofNat i
  rw [(sizeBefore_branchProg c l? start hsz1).1 i hi]

private theorem branchHost_machAddrOf_le (c : List Directive) (l? : Option Sym) (start : Int64)
    (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    {i : Nat} (hi : i ≤ c.length + 1) :
    x64Mach.addrOf (mkBranchHost c l? start hlen hsz1) i = start + Int64.ofNat i :=
  branchHost_addrOf_le c l? start hlen hsz1 hi

private theorem withAddresses_mem_prog [Host] {a : Kraken.Addressable Directive}
    (ha : a ∈ Host.exe.withAddresses) : a.directive ∈ Host.prog := by
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
  have hg := Kraken.Executable.getElem?_withAddresses_eq Host.exe idx
  rw [List.getElem?_eq_getElem hidx] at hg
  cases hpe : Host.exe.program[idx]? with
  | none => rw [hpe] at hg; simp at hg
  | some sd =>
    rw [hpe] at hg; simp only [Option.map_some, Option.some.injEq] at hg
    have hda : (Host.exe.withAddresses[idx]).directive = sd.directive :=
      congrArg (fun y => y.directive) hg
    rw [Host.exe_getElem?] at hpe
    obtain ⟨d, hd, hdeq⟩ := Option.map_eq_some_iff.mp hpe
    have hsd : sd.directive = d := congrArg Kraken.Sized.directive hdeq.symm
    rw [hda, hsd]
    exact List.mem_of_getElem? hd

private theorem branchHost_labelAddr_none (c : List Directive) (start : Int64)
    (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    (hnl : Rega.NoLab x64Target.toIsa c) (s : Sym) :
    x64Mach.labelAddr (mkBranchHost c none start hlen hsz1) s = unresolvedLabel s := by
  letI : Host := mkBranchHost c none start hlen hsz1
  change (Kraken.Executable.labels Host.exe).label! s = unresolvedLabel s
  unfold Labels.label! Kraken.Executable.labels
  suffices hfind : Host.exe.withAddresses.findSome?
      (fun a => if a.directive.isLabel s then some a.addr else none) = none by
    dsimp only; rw [hfind]
  rw [List.findSome?_eq_none_iff]
  intro a ha
  have hdmem : a.directive ∈ branchProg c none := withAddresses_mem_prog ha
  have hnotl : a.directive ≠ .label s := by
    simp only [branchProg, List.mem_append, List.mem_singleton] at hdmem
    rcases hdmem with hc | heq
    · exact fun h => hnl s (by change Kraken.Directive.label s ∈ c; rw [← h]; exact hc)
    · rw [heq]; intro h; cases h
  simp [Kraken.Directive.isLabel_iff, hnotl]

private theorem branchHost_labelAddr_some (c : List Directive) (l : Sym) (start : Int64)
    (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    (hnl : Rega.NoLab x64Target.toIsa c) (s : Sym) :
    x64Mach.labelAddr (mkBranchHost c (some l) start hlen hsz1) s =
      if s = l then start + Int64.ofNat (c.length + 1) else unresolvedLabel s := by
  letI : Host := mkBranchHost c (some l) start hlen hsz1
  by_cases hsl : s = l
  · subst hsl
    simp only [↓reduceIte]
    rw [← branchHost_addrOf_le c (some s) start hlen hsz1 (Nat.le_refl _)]
    have hget : (branchProg c (some s))[c.length + 1]? = some (.label s) := by
      simp [branchProg]
    refine x64Target.frameSpec.spec.labelAddr_eq (h := mkBranchHost c (some s) start hlen hsz1)
      hget fun j hj hjl => ?_
    change (branchProg c (some s))[j]? = some (.label s) at hjl
    have hmem : (Kraken.Directive.label s) ∈ c ∨ Kraken.Directive.label s = x64PadDir := by
      unfold branchProg at hjl
      by_cases hjc : j < c.length
      · rw [List.getElem?_append_left hjc] at hjl
        exact Or.inl (List.mem_of_getElem? hjl)
      · have hjEq : j = c.length := by omega
        subst hjEq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hjl
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hjl
        exact Or.inr hjl.symm
    rcases hmem with hc | hp
    · exact hnl s hc
    · cases hp
  · simp only [hsl, ↓reduceIte]
    change (Kraken.Executable.labels Host.exe).label! s = unresolvedLabel s
    unfold Labels.label! Kraken.Executable.labels
    suffices hfind : Host.exe.withAddresses.findSome?
        (fun a => if a.directive.isLabel s then some a.addr else none) = none by
      dsimp only; rw [hfind]
    rw [List.findSome?_eq_none_iff]
    intro a ha
    have hdmem : a.directive ∈ branchProg c (some l) := withAddresses_mem_prog ha
    have hnotl : a.directive ≠ .label s := by
      simp only [branchProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hdmem
      rcases hdmem with hc | heq | heq | heq
      · exact fun h => hnl s (by change Kraken.Directive.label s ∈ c; rw [← h]; exact hc)
      · rw [heq]; intro h; cases h
      · rw [heq]; exact fun h => hsl (Kraken.Directive.label.inj h).symm
      · rw [heq]; intro h; cases h
    simp [Kraken.Directive.isLabel_iff, hnotl]

private theorem branchHost_step1_pad_false (c : List Directive) (l? : Option Sym) (start : Int64)
    (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    {k : Nat} (hk : (branchProg c l?)[k]? = some x64PadDir)
    (s : MachineData) (P : MachineState → Prop) :
    ¬x64Mach.step (mkBranchHost c l? start hlen hsz1)
      ⟨s, x64Mach.addrOf (mkBranchHost c l? start hlen hsz1) k⟩ P := by
  letI : Host := mkBranchHost c l? start hlen hsz1
  intro hst
  have hpos : 0 < Host.layout.size k := by
    rw [Kraken.LayoutSpec.toLayout_size (branchLayout start) hk, x64PadDir_size]; decide
  have hi := (Host.step1_iff_interp (k := k) (d := x64PadDir) hk hpos).mp hst
  exact x64PadDir_interp_all s _ _ _ P hi

private theorem branchHost_step1_label_end_false (c : List Directive) (l : Sym) (start : Int64)
    (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    (s : MachineData) (P : MachineState → Prop) :
    ¬x64Mach.step (mkBranchHost c (some l) start hlen hsz1)
      ⟨s, x64Mach.addrOf (mkBranchHost c (some l) start hlen hsz1) (c.length + 1)⟩ P := by
  letI : Host := mkBranchHost c (some l) start hlen hsz1
  have hget2 : (branchProg c (some l))[c.length + 2]? = some x64PadDir := by
    simp [branchProg]
  have haeq : x64Mach.addrOf (mkBranchHost c (some l) start hlen hsz1) (c.length + 1) =
      x64Mach.addrOf (mkBranchHost c (some l) start hlen hsz1) (c.length + 2) := by
    have hget1 : (branchProg c (some l))[c.length + 1]? = some (.label l) := by
      simp [branchProg]
    have hsucc := Host.addrOf_succ (k := c.length + 1) hget1
    have hsz0 : Host.layout.size (c.length + 1) = 0 := by
      rw [Kraken.LayoutSpec.toLayout_size (branchLayout start) hget1]; rfl
    rw [hsz0] at hsucc
    simpa using hsucc.symm
  rw [haeq]
  exact branchHost_step1_pad_false c (some l) start hlen hsz1 hget2 s P

private theorem eventually_of_directivesAtAddress_nil (h : Host) {a : Int64}
    (hnil : (@Host.exe h).directivesAtAddress a = []) {s : MachineData} {P : MachineState → Prop}
    (hev : Eventually (x64Mach.step h) P ⟨s, a⟩) : P ⟨s, a⟩ := by
  letI := h
  suffices H : ∀ st, Eventually (x64Mach.step h) P st → st.pc = a → P st from H ⟨s, a⟩ hev rfl
  intro st h1 hpc
  induction h1 with
  | done st hp => exact hp
  | step st mid htr _ ih =>
    have hst : mid st := by
      change (Directives.interp (Host.exe.directivesAtAddress st.pc) st.data st.pc
        (fun pc s => .done ⟨s, pc⟩)).All mid at htr
      rw [hpc, hnil] at htr
      dsimp only [Directives.interp, Kraken.Effects.All] at htr
      cases st; simp only at hpc; subst hpc; exact htr
    exact ih st hst hpc

private theorem dropWhile_eq_nil_of_all {α : Type} (p : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = true) : xs.dropWhile p = [] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.dropWhile_cons, h x List.mem_cons_self, ↓reduceIte]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem branchHost_directivesAtAddress_nil (c : List Directive) (l? : Option Sym)
    (start : Int64) (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    {a : Int64} (hout : ∀ m ≤ c.length + 2, a ≠ start + Int64.ofNat m) :
    (@Host.exe (mkBranchHost c l? start hlen hsz1)).directivesAtAddress a = [] := by
  letI : Host := mkBranchHost c l? start hlen hsz1
  have hnone : ∀ x ∈ Host.exe.withAddresses, x.addr ≠ a := by
    intro x hx
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    have haddr : (Host.exe.withAddresses[idx]).addr = Host.exe.addrOf idx := by
      have hg := Kraken.Executable.getElem?_withAddresses_eq Host.exe idx
      rw [List.getElem?_eq_getElem hidx] at hg
      cases hpe : Host.exe.program[idx]? with
      | none => rw [hpe] at hg; simp at hg
      | some sd =>
        rw [hpe] at hg; simp only [Option.map_some, Option.some.injEq] at hg
        exact congrArg (fun y => y.addr) hg
    rw [haddr]
    have hbd := (sizeBefore_branchProg c l? start hsz1).2 idx
    exact (hout _ hbd).symm
  unfold Kraken.Executable.directivesAtAddress
  have hdw : Host.exe.withAddresses.dropWhile (fun x => !decide (x.addr = a)) = [] :=
    dropWhile_eq_nil_of_all _ _ fun x hx => by simp [hnone x hx]
  simp only [ne_eq]
  rw [show (fun x : Kraken.Addressable Directive => decide (¬x.addr = a)) =
      (fun x : Kraken.Addressable Directive => !decide (x.addr = a)) from by funext x; simp]
  rw [hdw]; rfl

private theorem int64_disjoint_ranges {a : Int64} {n : Nat} (hn : n < 2 ^ 30 + 4) :
    (∀ m ≤ n, a ≠ (0x10000000 : Int64) + Int64.ofNat m) ∨
    (∀ m ≤ n, a ≠ (0x90000000 : Int64) + Int64.ofNat m) := by
  by_cases h1 : ∃ m ≤ n, a = (0x10000000 : Int64) + Int64.ofNat m
  · right
    obtain ⟨m1, hm1, rfl⟩ := h1
    intro m2 hm2 heq
    have hbv := congrArg Int64.toBitVec heq
    simp only [Int64.toBitVec_add] at hbv
    have hnat := congrArg BitVec.toNat hbv
    simp only [BitVec.toNat_add] at hnat
    have h10 : (0x10000000 : Int64).toBitVec.toNat = 0x10000000 := rfl
    have h90 : (0x90000000 : Int64).toBitVec.toNat = 0x90000000 := rfl
    rw [h10, h90, int64_ofNat_toNat (by omega), int64_ofNat_toNat (by omega)] at hnat
    omega
  · left; intro m hm heq; exact h1 ⟨m, hm, heq⟩

/-! ## 5. Helper Steps in `hl.base` (`ReachesByLabelsOrJmp`, `jmp`, `jcc`) -/

private theorem eventually_bind {State : Type} {trans : State → _root_.Post → Prop}
    {P Q : State → Prop} {s : State}
    (h1 : Eventually trans P s) (h2 : ∀ st, P st → Eventually trans Q st) :
    Eventually trans Q s :=
  Eventually.rec h2 (fun initial mid_p htr _ ih => Eventually.step initial mid_p htr ih) h1

private theorem x64_label_addr_succ (h : Host) (j : Nat) (l : Sym)
    (hj : (x64Mach.prog h)[j]? = some (.label l)) :
    x64Mach.addrOf h (j + 1) = x64Mach.addrOf h j := by
  letI := h
  have hs := Host.addrOf_succ (k := j) hj
  have hsz0 : Host.layout.size j = 0 := by
    dsimp only [Kraken.Layout.size]; rw [hj]
  rw [hsz0] at hs
  simpa using hs

private theorem x64_base_get_of_new (hl : LayoutHost x64Target x64LayoutOps) {idx : Nat}
  {d : Directive}
    (hget : (layoutDirs x64LayoutOps hl.origCode)[idx]? = some d) :
    (x64Mach.prog hl.base)[hl.k0 + idx]? = some d := by
  have hlt : idx < (layoutDirs x64LayoutOps hl.origCode).length :=
    (List.getElem?_eq_some_iff.mp hget).1
  have h1 := List.isInfixAt_iff_getElem?.mp hl.hInfix idx hlt
  rw [List.getElem?_eq_getElem hlt] at hget
  rw [h1, hget]

private theorem x64_addrOf_allLabelsBetween (hl : LayoutHost x64Target x64LayoutOps) {a b : Nat}
    (h : AllLabelsBetween x64LayoutOps (layoutDirs x64LayoutOps hl.origCode) a b) :
    x64Mach.addrOf hl.base (hl.k0 + a) = x64Mach.addrOf hl.base (hl.k0 + b) := by
  obtain ⟨hab, hall⟩ := h
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; rfl
  | succ b' ih =>
    by_cases hEq : a = b' + 1
    · subst hEq; rfl
    · have hprev := ih (by omega) (fun j hj1 hj2 => hall j hj1 (by omega))
      obtain ⟨l, hl_get⟩ := hall b' (by omega) (Nat.lt_succ_self b')
      have hbase_get : (x64Mach.prog hl.base)[hl.k0 + b']? = some (.label l) :=
        x64_base_get_of_new hl hl_get
      rw [hprev, show hl.k0 + (b' + 1) = (hl.k0 + b') + 1 from by omega,
          x64_label_addr_succ hl.base (hl.k0 + b') l hbase_get]

private theorem x64_addrOf_sameAddr (hl : LayoutHost x64Target x64LayoutOps) {a b : Nat}
    (h : SameAddrByLabels x64LayoutOps (layoutDirs x64LayoutOps hl.origCode) a b) :
    x64Mach.addrOf hl.base (hl.k0 + a) = x64Mach.addrOf hl.base (hl.k0 + b) := by
  rcases h with h1 | h2
  · exact x64_addrOf_allLabelsBetween hl h1
  · exact (x64_addrOf_allLabelsBetween hl h2).symm

private theorem x64_labelAddr_of_newCode (hl : LayoutHost x64Target x64LayoutOps) {jl : Nat}
  {l : Sym}
    (hjl : (layoutDirs x64LayoutOps hl.origCode)[jl]? = some (.label l)) :
    x64Mach.labelAddr hl.base l = x64Mach.addrOf hl.base (hl.k0 + jl) := by
  have hbase_get : (x64Mach.prog hl.base)[hl.k0 + jl]? = some (.label l) :=
    x64_base_get_of_new hl hjl
  exact x64Target.frameSpec.spec.labelAddr_eq hbase_get fun j hj hjl' =>
    Nat.ne_of_lt hj (hl.hu j (hl.k0 + jl) l hjl' hbase_get)

private theorem int64_add_sub_cancel_self (a b : Int64) : a + (b - a) = b := by
  apply Int64.toBitVec.inj
  simp [Int64.toBitVec_add, Int64.toBitVec_sub, BitVec.add_comm a.toBitVec, BitVec.sub_add_cancel]

private theorem x64_jmp_step_eventually (h : Host) {idx : Nat} {l : Sym}
    (hget : h.prog[idx]? = some (x64MkJmp l))
    {s : MachineData} {post : MachineState → Prop}
    (hcont : Eventually (x64Mach.step h) post ⟨s, x64Mach.labelAddr h l⟩) :
    Eventually (x64Mach.step h) post ⟨s, x64Mach.addrOf h idx⟩ := by
  letI := h
  have hinf : [x64MkJmp l].IsInfixAt Host.prog idx :=
    List.isInfixAt_iff_getElem?.mpr fun i hi => by
      cases i with | zero => simpa using hget | succ _ => simp at hi
  refine eventually_bind (Host.eventually_of_interp (d := x64MkJmp l) (p := []) hinf
      (post := fun st => st = ⟨s, Labels.label! l⟩) ?_)
    (fun st hst => by rw [hst]; exact hcont)
  dsimp only [x64MkJmp, Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!]
  simp only [Kraken.Effects.All, int64_add_sub_cancel_self, Int64.ofBitVec_toBitVec]

private theorem x64_reaches_base (hl : LayoutHost x64Target x64LayoutOps) {j1 j2 : Nat}
    (hr : ReachesByLabelsOrJmp x64LayoutOps (layoutDirs x64LayoutOps hl.origCode) j1 j2)
    {s : MachineData} {post : MachineState → Prop}
    (hcont : Eventually (x64Mach.step hl.base) post ⟨s, x64Mach.addrOf hl.base (hl.k0 + j2)⟩) :
    Eventually (x64Mach.step hl.base) post ⟨s, x64Mach.addrOf hl.base (hl.k0 + j1)⟩ := by
  rcases hr with hsame | ⟨a', l, hsame1, hgetJmp, jl, hgetLbl, hsame2⟩
  · rw [x64_addrOf_sameAddr hl hsame]; exact hcont
  · rw [x64_addrOf_sameAddr hl hsame1]
    have hbase_jmp : hl.base.prog[hl.k0 + a']? = some (x64MkJmp l) := x64_base_get_of_new hl hgetJmp
    refine x64_jmp_step_eventually hl.base hbase_jmp ?_
    rw [x64_labelAddr_of_newCode hl hgetLbl, x64_addrOf_sameAddr hl hsame2]
    exact hcont

private theorem x64_jcc_step_eventually (h : Host) {idx : Nat} {cc : CondCode} {l : Sym}
    (hget : h.prog[idx]? = some (x64MkCond cc l))
    {s : MachineData} {post : MachineState → Prop}
    (ht : cc.interp s.status = true → Eventually (x64Mach.step h) post ⟨s, x64Mach.labelAddr h l⟩)
    (hf : cc.interp s.status = false → Eventually (x64Mach.step h) post ⟨s, x64Mach.addrOf h (idx +
      1)⟩) :
    Eventually (x64Mach.step h) post ⟨s, x64Mach.addrOf h idx⟩ := by
  letI := h
  have hinf : [x64MkCond cc l].IsInfixAt Host.prog idx :=
    List.isInfixAt_iff_getElem?.mpr fun i hi => by
      cases i with | zero => simpa using hget | succ _ => simp at hi
  refine eventually_bind (Host.eventually_of_interp (d := x64MkCond cc l) (p := []) hinf
      (post := fun st => st = ⟨s, if cc.interp s.status then Labels.label! l else Host.addrOf (idx +
        1)⟩) ?_)
    (fun st hst => by
      rw [hst]
      cases hcc : cc.interp s.status
      · simpa using hf hcc
      · simpa [x64Mach, hostLabel] using ht hcc)
  dsimp only [x64MkCond, Directive.interp, Instr.interp, Operation.interp]
  simp only [Kraken.Effects.All]
  cases hcc : cc.interp s.status <;> simp [Kraken.Effects.All]

/-! ## 6. Core Dual-Start Simulation (`x64_sim_branchHost`) -/

private theorem mem_storeInt_diff_byte3 (dmem : Mem 64) (addr : BitVec 64)
    {v1 v2 : BitVec 64} (hne3 : (Int.toBytes 8 v1.toInt)[3]? ≠ (Int.toBytes 8 v2.toInt)[3]?) :
    Mem.storeInt dmem addr 8 v1.toInt ≠ Mem.storeInt dmem addr 8 v2.toInt := by
  intro heq
  have hget := congrArg (fun m : Mem 64 => m[addr + BitVec.ofNat 64 3]?) heq
  simp only [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.union_eq,
    ExtHashMap.getElem?_union] at hget
  have h1 : ((Int.toBytes 8 v1.toInt).At addr)[addr + BitVec.ofNat 64 3]? =
      (Int.toBytes 8 v1.toInt)[3]? := by
    rw [← ExtHashMap.get?_eq_getElem?]
    exact get?_At_idx (Int.toBytes 8 v1.toInt) addr 3 (by decide)
      (by rw [Int.toBytes_length]; decide)
  have h2 : ((Int.toBytes 8 v2.toInt).At addr)[addr + BitVec.ofNat 64 3]? =
      (Int.toBytes 8 v2.toInt)[3]? := by
    rw [← ExtHashMap.get?_eq_getElem?]
    exact get?_At_idx (Int.toBytes 8 v2.toInt) addr 3 (by decide)
      (by rw [Int.toBytes_length]; decide)
  have hlen1 : 3 < (Int.toBytes 8 v1.toInt).length := by rw [Int.toBytes_length]; decide
  have hlen2 : 3 < (Int.toBytes 8 v2.toInt).length := by rw [Int.toBytes_length]; decide
  rw [h1, h2, List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2] at hget
  simp only [Option.some_or] at hget
  rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2] at hne3
  exact hne3 hget

private theorem byte3_ne_of_dual_start {i : Nat} (hi : i < 2 ^ 30 + 2) :
    (Int.toBytes 8 ((0x10000000 : Int64) + Int64.ofNat (i + 1)).toBitVec.toInt)[3]? ≠
    (Int.toBytes 8 ((0x90000000 : Int64) + Int64.ofNat (i + 1)).toBitVec.toInt)[3]? := by
  intro heq
  have hmi : (Int64.ofNat (i + 1)).toBitVec.toNat = i + 1 := int64_ofNat_toNat (by omega)
  have hbv1 : (((0x10000000 : Int64) + Int64.ofNat (i + 1)).toBitVec.toNat) =
    0x10000000 + (i + 1) := by
    rw [Int64.toBitVec_add, BitVec.toNat_add, hmi]
    have h10 : (0x10000000 : Int64).toBitVec.toNat = 0x10000000 := rfl
    rw [h10]; omega
  have hbv2 : (((0x90000000 : Int64) + Int64.ofNat (i + 1)).toBitVec.toNat) =
    0x90000000 + (i + 1) := by
    rw [Int64.toBitVec_add, BitVec.toNat_add, hmi]
    have h90 : (0x90000000 : Int64).toBitVec.toNat = 0x90000000 := rfl
    rw [h90]; omega
  have hi1 : ((0x10000000 : Int64) + Int64.ofNat (i + 1)).toBitVec.toInt =
    (0x10000000 + (i + 1) : Int) := by
    rw [BitVec.toInt, hbv1]; omega
  have hi2 : ((0x90000000 : Int64) + Int64.ofNat (i + 1)).toBitVec.toInt =
    (0x90000000 + (i + 1) : Int) := by
    rw [BitVec.toInt, hbv2]; omega
  rw [hi1, hi2] at heq
  simp only [Int.toBytes, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at heq
  have hnat := congrArg UInt8.toNat heq
  have hbyte : ∀ k : Nat, (UInt8.ofNat (((k : Int) / 256 / 256 / 256) % 256).toNat).toNat =
      (k / 16777216) % 256 := fun k => by
    have h1 : (((k : Int) / 256 / 256 / 256) % 256).toNat = (k / 16777216) % 256 := by omega
    rw [h1]; simp
  change (UInt8.ofNat ((((0x10000000 + (i + 1) : Nat) : Int) / 256 / 256 / 256) %
      256).toNat).toNat =
    (UInt8.ofNat ((((0x90000000 + (i + 1) : Nat) : Int) / 256 / 256 / 256) % 256).toNat).toNat
    at hnat
  rw [hbyte, hbyte] at hnat
  omega

/-- Contradiction when executing `ret` in both dual-start `branchHost`s reaches `mkPost`. -/
private theorem x64_sim_branchHost_ret_false
    {c : List Directive} (l? : Option Sym) (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ start d, d ∈ c → (branchLayout start).size d 0 = 1)
    (Qfall Qjmp : MachineData → Prop) (s' : MachineData) (ra : Int64)
    (hev1 :
      let h1 := mkBranchHost c l? 0x10000000 hlen (hsz1 0x10000000)
      let mkPost (h : Host) : MachineState → Prop := fun st =>
        (st.pc = x64Mach.addrOf h c.length ∧ Qfall st.data) ∨
        (l?.isSome = true ∧ st.pc = x64Mach.addrOf h (c.length + 1) ∧ Qjmp st.data)
      Eventually (x64Mach.step h1) (mkPost h1) ⟨s', ra⟩)
    (hev2 :
      let h2 := mkBranchHost c l? 0x90000000 hlen (hsz1 0x90000000)
      let mkPost (h : Host) : MachineState → Prop := fun st =>
        (st.pc = x64Mach.addrOf h c.length ∧ Qfall st.data) ∨
        (l?.isSome = true ∧ st.pc = x64Mach.addrOf h (c.length + 1) ∧ Qjmp st.data)
      Eventually (x64Mach.step h2) (mkPost h2) ⟨s', ra⟩) : False := by
  let h1 := mkBranchHost c l? 0x10000000 hlen (hsz1 0x10000000)
  let h2 := mkBranchHost c l? 0x90000000 hlen (hsz1 0x90000000)
  rcases int64_disjoint_ranges (a := ra) (n := c.length + 2) (by omega) with hout1 | hout2
  · have hnil := branchHost_directivesAtAddress_nil c l? 0x10000000 hlen (hsz1 0x10000000) hout1
    rcases eventually_of_directivesAtAddress_nil h1 hnil hev1 with ⟨heq, _⟩ | ⟨_, heq, _⟩
    · dsimp only at heq
      rw [branchHost_addrOf_le c l? 0x10000000 hlen _ (by omega)] at heq
      exact hout1 c.length (by omega) heq
    · dsimp only at heq
      rw [branchHost_addrOf_le c l? 0x10000000 hlen _ (by omega)] at heq
      exact hout1 (c.length + 1) (by omega) heq
  · have hnil := branchHost_directivesAtAddress_nil c l? 0x90000000 hlen (hsz1 0x90000000) hout2
    rcases eventually_of_directivesAtAddress_nil h2 hnil hev2 with ⟨heq, _⟩ | ⟨_, heq, _⟩
    · dsimp only at heq
      rw [branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega)] at heq
      exact hout2 c.length (by omega) heq
    · dsimp only at heq
      rw [branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega)] at heq
      exact hout2 (c.length + 1) (by omega) heq

/-- Contradiction when executing `call` in both dual-start `branchHost`s reaches `mkPost`. -/
private theorem x64_sim_branchHost_call_false
    {c : List Directive} (l? : Option Sym) (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ start d, d ∈ c → (branchLayout start).size d 0 = 1)
    (hnl : Rega.NoLab x64Target.toIsa c)
    (Qfall Qjmp : MachineData → Prop)
    (hQjmp_mem : ∀ s1 s2, Qjmp s1 → Qjmp s2 → s1.dmem = s2.dmem)
    (s : MachineData) (i : Nat) (hlt : i < c.length) (calSym : Sym)
    (hev1 :
      let h1 := mkBranchHost c l? 0x10000000 hlen (hsz1 0x10000000)
      let mkPost (h : Host) : MachineState → Prop := fun st =>
        (st.pc = x64Mach.addrOf h c.length ∧ Qfall st.data) ∨
        (l?.isSome = true ∧ st.pc = x64Mach.addrOf h (c.length + 1) ∧ Qjmp st.data)
      let rsp' := s.regs.get64 .rsp - Width.W64.bytesv
      Eventually (x64Mach.step h1) (mkPost h1)
        ⟨{ s with regs := s.regs.set64 .rsp rsp',
                  dmem := Mem.storeInt s.dmem rsp' Width.W64.bytes
                    (@Host.addrOf h1 (i + 1)).toBitVec.toInt },
         x64Mach.labelAddr h1 calSym⟩)
    (hev2 :
      let h2 := mkBranchHost c l? 0x90000000 hlen (hsz1 0x90000000)
      let mkPost (h : Host) : MachineState → Prop := fun st =>
        (st.pc = x64Mach.addrOf h c.length ∧ Qfall st.data) ∨
        (l?.isSome = true ∧ st.pc = x64Mach.addrOf h (c.length + 1) ∧ Qjmp st.data)
      let rsp' := s.regs.get64 .rsp - Width.W64.bytesv
      Eventually (x64Mach.step h2) (mkPost h2)
        ⟨{ s with regs := s.regs.set64 .rsp rsp',
                  dmem := Mem.storeInt s.dmem rsp' Width.W64.bytes
                    (@Host.addrOf h2 (i + 1)).toBitVec.toInt },
         x64Mach.labelAddr h2 calSym⟩) : False := by
  let h1 := mkBranchHost c l? 0x10000000 hlen (hsz1 0x10000000)
  let h2 := mkBranchHost c l? 0x90000000 hlen (hsz1 0x90000000)
  let rsp' := s.regs.get64 .rsp - Width.W64.bytesv
  have hunres_out : ∀ (a : Int64) (d1 d2 : MachineData),
      Eventually (x64Mach.step h1)
        (fun st => (st.pc = x64Mach.addrOf h1 c.length ∧ Qfall st.data) ∨
          (l?.isSome = true ∧ st.pc = x64Mach.addrOf h1 (c.length + 1) ∧ Qjmp st.data))
        ⟨d1, a⟩ →
      Eventually (x64Mach.step h2)
        (fun st => (st.pc = x64Mach.addrOf h2 c.length ∧ Qfall st.data) ∨
          (l?.isSome = true ∧ st.pc = x64Mach.addrOf h2 (c.length + 1) ∧ Qjmp st.data))
        ⟨d2, a⟩ → False := fun a d1 d2 he1 he2 => by
    rcases int64_disjoint_ranges (a := a) (n := c.length + 2) (by omega) with hout1 | hout2
    · have hnil := branchHost_directivesAtAddress_nil c l? 0x10000000 hlen (hsz1 0x10000000) hout1
      rcases eventually_of_directivesAtAddress_nil h1 hnil he1 with ⟨heq, _⟩ | ⟨_, heq, _⟩
      · dsimp only at heq
        rw [branchHost_addrOf_le c l? 0x10000000 hlen _ (by omega)] at heq
        exact hout1 c.length (by omega) heq
      · dsimp only at heq
        rw [branchHost_addrOf_le c l? 0x10000000 hlen _ (by omega)] at heq
        exact hout1 (c.length + 1) (by omega) heq
    · have hnil := branchHost_directivesAtAddress_nil c l? 0x90000000 hlen (hsz1 0x90000000) hout2
      rcases eventually_of_directivesAtAddress_nil h2 hnil he2 with ⟨heq, _⟩ | ⟨_, heq, _⟩
      · dsimp only at heq
        rw [branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega)] at heq
        exact hout2 c.length (by omega) heq
      · dsimp only at heq
        rw [branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega)] at heq
        exact hout2 (c.length + 1) (by omega) heq
  dsimp only at hev1 hev2
  cases hlq : l? with
  | none =>
    have hz1 : x64Mach.labelAddr h1 calSym = unresolvedLabel calSym := by
      simp only [h1, hlq]; exact branchHost_labelAddr_none c 0x10000000 hlen _ hnl calSym
    have hz2 : x64Mach.labelAddr h2 calSym = unresolvedLabel calSym := by
      simp only [h2, hlq]; exact branchHost_labelAddr_none c 0x90000000 hlen _ hnl calSym
    change Eventually (x64Mach.step h1) _ ⟨_, x64Mach.labelAddr h1 calSym⟩ at hev1
    change Eventually (x64Mach.step h2) _ ⟨_, x64Mach.labelAddr h2 calSym⟩ at hev2
    rw [hz1] at hev1; rw [hz2] at hev2; exact hunres_out _ _ _ hev1 hev2
  | some l =>
    have hlab1 : x64Mach.labelAddr h1 calSym =
        if calSym = l then (0x10000000 : Int64) + Int64.ofNat (c.length + 1)
        else unresolvedLabel calSym := by
      simp only [h1, hlq]; exact branchHost_labelAddr_some c l 0x10000000 hlen _ hnl calSym
    have hlab2 : x64Mach.labelAddr h2 calSym =
        if calSym = l then (0x90000000 : Int64) + Int64.ofNat (c.length + 1)
        else unresolvedLabel calSym := by
      simp only [h2, hlq]; exact branchHost_labelAddr_some c l 0x90000000 hlen _ hnl calSym
    change Eventually (x64Mach.step h1) _ ⟨_, x64Mach.labelAddr h1 calSym⟩ at hev1
    change Eventually (x64Mach.step h2) _ ⟨_, x64Mach.labelAddr h2 calSym⟩ at hev2
    rw [hlab1] at hev1; rw [hlab2] at hev2
    by_cases hcl : calSym = l
    · subst hcl
      simp only [↓reduceIte] at hev1 hev2
      rw [← branchHost_machAddrOf_le c l? 0x10000000 hlen (hsz1 0x10000000) (by omega)] at hev1
      rw [← branchHost_machAddrOf_le c l? 0x90000000 hlen (hsz1 0x90000000) (by omega)] at hev2
      have hqj1 : Qjmp { s with
          regs := s.regs.set64 .rsp rsp',
          dmem := Mem.storeInt s.dmem rsp' Width.W64.bytes
            (@Host.addrOf h1 (i + 1)).toBitVec.toInt } := by
        cases hev1 with
        | done _ hp =>
          rcases hp with ⟨heq, _⟩ | ⟨_, _, hqj⟩
          · dsimp only at heq
            rw [branchHost_addrOf_le c l? 0x10000000 hlen _ (by omega),
                branchHost_addrOf_le c l? 0x10000000 hlen _ (by omega)] at heq
            have := int64_add_ofNat_inj (by omega) (by omega) heq; omega
          · exact hqj
        | step _ mid_t htr_t _ =>
          subst hlq
          exact False.elim
            (branchHost_step1_label_end_false c calSym 0x10000000 hlen _ _ mid_t htr_t)
      have hqj2 : Qjmp { s with
          regs := s.regs.set64 .rsp rsp',
          dmem := Mem.storeInt s.dmem rsp' Width.W64.bytes
            (@Host.addrOf h2 (i + 1)).toBitVec.toInt } := by
        cases hev2 with
        | done _ hp =>
          rcases hp with ⟨heq, _⟩ | ⟨_, _, hqj⟩
          · dsimp only at heq
            rw [branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega),
                branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega)] at heq
            have := int64_add_ofNat_inj (by omega) (by omega) heq; omega
          · exact hqj
        | step _ mid_t htr_t _ =>
          subst hlq
          exact False.elim
            (branchHost_step1_label_end_false c calSym 0x90000000 hlen _ _ mid_t htr_t)
      have hmem_eq := hQjmp_mem _ _ hqj1 hqj2
      dsimp only at hmem_eq
      change Mem.storeInt s.dmem rsp' 8 (x64Mach.addrOf h1 (i + 1)).toBitVec.toInt =
        Mem.storeInt s.dmem rsp' 8 (x64Mach.addrOf h2 (i + 1)).toBitVec.toInt at hmem_eq
      rw [branchHost_machAddrOf_le c l? 0x10000000 hlen _ (by omega : i + 1 ≤ c.length + 1),
          branchHost_machAddrOf_le c l? 0x90000000 hlen _ (by omega : i + 1 ≤ c.length + 1)]
        at hmem_eq
      exact mem_storeInt_diff_byte3 s.dmem rsp' (byte3_ne_of_dual_start (by omega)) hmem_eq
    · simp only [hcl, ↓reduceIte] at hev1 hev2; exact hunres_out _ _ _ hev1 hev2

private theorem x64_sim_branchHost_size_one (hl : LayoutHost x64Target x64LayoutOps)
    {k : Nat} {c : List Directive} (hkle : k + c.length ≤ hl.origCode.length + 1)
    (hc : c.IsInfixAt (origProg x64PadDir hl) k)
    (hnl : Rega.NoLab x64Target.toIsa c) :
    ∀ start d, d ∈ c → (branchLayout start).size d 0 = 1 := fun start d hd => by
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hd
  have hget := List.isInfixAt_iff_getElem?.mp hc idx hidx
  rw [origProg_getElem? x64PadDir hl (k + idx)] at hget
  refine dir_size_one_of_reloc_or_pad (branchLayout start) (fun _ => rfl)
    (fun l heq => hnl l (by
      change Kraken.Directive.label l ∈ c; rw [← heq]; exact List.getElem_mem hidx)) ?_ 0
  by_cases hlt : k + idx < hl.origCode.length
  · simp only [hlt, ↓reduceIte] at hget
    exact Or.inl (hl.hrel _ (List.mem_of_getElem? hget))
  · have heq : k + idx = hl.origCode.length := by omega
    simp only [heq, Nat.lt_irrefl, ↓reduceIte] at hget
    exact Or.inr (Option.some.inj hget).symm

private theorem x64_sim_branchHost_reach_lbl (hl : LayoutHost x64Target x64LayoutOps)
    {c : List Directive} (l? : Option Sym)
    (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ start d, d ∈ c → (branchLayout start).size d 0 = 1)
    (Qfall Qjmp : MachineData → Prop) {post : MachineState → Prop}
    (hQjmp : ∀ l s', l? = some l → Qjmp s' →
      Eventually (x64Mach.step hl.base) post ⟨s', x64Mach.labelAddr hl.base l⟩)
    {mid1 : MachineState → Prop}
    (hnext1 : ∀ st, mid1 st → Eventually (x64Mach.step (mkBranchHost c l? 0x10000000 hlen
      (hsz1 0x10000000)))
      (fun st => (st.pc = x64Mach.addrOf (mkBranchHost c l? 0x10000000 hlen (hsz1 0x10000000))
          c.length ∧ Qfall st.data) ∨
        (l?.isSome = true ∧ st.pc = x64Mach.addrOf (mkBranchHost c l? 0x10000000 hlen
          (hsz1 0x10000000)) (c.length + 1) ∧ Qjmp st.data)) st)
    (l : Sym) (s' : MachineData) (hlq : l? = some l)
    (hm1 : mid1 ⟨s', x64Mach.addrOf (mkBranchHost c l? 0x10000000 hlen (hsz1 0x10000000))
      (c.length + 1)⟩) :
    Eventually (x64Mach.step hl.base) post ⟨s', x64Mach.labelAddr hl.base l⟩ := by
  have hev_t := hnext1 _ hm1
  cases hev_t with
  | done _ hp =>
    rcases hp with ⟨heq, _⟩ | ⟨_, _, hqj⟩
    · dsimp only at heq
      rw [branchHost_addrOf_le c l? 0x10000000 hlen _ (by omega),
          branchHost_addrOf_le c l? 0x10000000 hlen _ (by omega)] at heq
      have := int64_add_ofNat_inj (by omega) (by omega) heq; omega
    · exact hQjmp l s' hlq hqj
  | step _ mid_t htr_t _ =>
    subst hlq
    exact False.elim (branchHost_step1_label_end_false c l 0x10000000 hlen _ s' mid_t htr_t)

private theorem x64_sim_branchHost_unres_false
    {c : List Directive} (l? : Option Sym)
    (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ start d, d ∈ c → (branchLayout start).size d 0 = 1)
    (Qfall Qjmp : MachineData → Prop)
    {mid1 mid2 : MachineState → Prop}
    (hnext1 : ∀ st, mid1 st → Eventually (x64Mach.step (mkBranchHost c l? 0x10000000 hlen
      (hsz1 0x10000000)))
      (fun st => (st.pc = x64Mach.addrOf (mkBranchHost c l? 0x10000000 hlen (hsz1 0x10000000))
          c.length ∧ Qfall st.data) ∨
        (l?.isSome = true ∧ st.pc = x64Mach.addrOf (mkBranchHost c l? 0x10000000 hlen
          (hsz1 0x10000000)) (c.length + 1) ∧ Qjmp st.data)) st)
    (hnext2 : ∀ st, mid2 st → Eventually (x64Mach.step (mkBranchHost c l? 0x90000000 hlen
      (hsz1 0x90000000)))
      (fun st => (st.pc = x64Mach.addrOf (mkBranchHost c l? 0x90000000 hlen (hsz1 0x90000000))
          c.length ∧ Qfall st.data) ∨
        (l?.isSome = true ∧ st.pc = x64Mach.addrOf (mkBranchHost c l? 0x90000000 hlen
          (hsz1 0x90000000)) (c.length + 1) ∧ Qjmp st.data)) st)
    (a : Int64) (s' : MachineData) (hm1 : mid1 ⟨s', a⟩) (hm2 : mid2 ⟨s', a⟩) : False := by
  let h1 := mkBranchHost c l? 0x10000000 hlen (hsz1 0x10000000)
  let h2 := mkBranchHost c l? 0x90000000 hlen (hsz1 0x90000000)
  rcases int64_disjoint_ranges (a := a) (n := c.length + 2) (by omega) with hout1 | hout2
  · have hev_z := hnext1 ⟨s', a⟩ hm1
    have hnil := branchHost_directivesAtAddress_nil c l? 0x10000000 hlen (hsz1 0x10000000) hout1
    rcases eventually_of_directivesAtAddress_nil h1 hnil hev_z with ⟨heq, _⟩ | ⟨_, heq, _⟩
    · dsimp only at heq
      rw [branchHost_addrOf_le c l? 0x10000000 hlen _ (by omega)] at heq
      exact hout1 c.length (by omega) heq
    · dsimp only at heq
      rw [branchHost_addrOf_le c l? 0x10000000 hlen _ (by omega)] at heq
      exact hout1 (c.length + 1) (by omega) heq
  · have hev_z := hnext2 ⟨s', a⟩ hm2
    have hnil := branchHost_directivesAtAddress_nil c l? 0x90000000 hlen (hsz1 0x90000000) hout2
    rcases eventually_of_directivesAtAddress_nil h2 hnil hev_z with ⟨heq, _⟩ | ⟨_, heq, _⟩
    · dsimp only at heq
      rw [branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega)] at heq
      exact hout2 c.length (by omega) heq
    · dsimp only at heq
      rw [branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega)] at heq
      exact hout2 (c.length + 1) (by omega) heq

private theorem x64_sim_branchHost_resolve_lbl (hl : LayoutHost x64Target x64LayoutOps)
    {c : List Directive} (l? : Option Sym)
    (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ start d, d ∈ c → (branchLayout start).size d 0 = 1)
    (hnl : Rega.NoLab x64Target.toIsa c)
    {post : MachineState → Prop} {mid1 mid2 : MachineState → Prop}
    (hreach_lbl : ∀ (l : Sym) (s' : MachineData), l? = some l →
      mid1 ⟨s', x64Mach.addrOf (mkBranchHost c l? 0x10000000 hlen (hsz1 0x10000000))
        (c.length + 1)⟩ →
      Eventually (x64Mach.step hl.base) post ⟨s', x64Mach.labelAddr hl.base l⟩)
    (hreach_unres : ∀ (a : Int64) (s' : MachineData), mid1 ⟨s', a⟩ → mid2 ⟨s', a⟩ → False)
    (tgtSym : Sym) (s : MachineData)
    (hi1 : mid1 ⟨s, x64Mach.labelAddr (mkBranchHost c l? 0x10000000 hlen (hsz1 0x10000000))
      tgtSym⟩)
    (hi2 : mid2 ⟨s, x64Mach.labelAddr (mkBranchHost c l? 0x90000000 hlen (hsz1 0x90000000))
      tgtSym⟩) :
    Eventually (x64Mach.step hl.base) post ⟨s, x64Mach.labelAddr hl.base tgtSym⟩ := by
  let h1 := mkBranchHost c l? 0x10000000 hlen (hsz1 0x10000000)
  let h2 := mkBranchHost c l? 0x90000000 hlen (hsz1 0x90000000)
  change mid1 ⟨s, x64Mach.labelAddr h1 tgtSym⟩ at hi1
  change mid2 ⟨s, x64Mach.labelAddr h2 tgtSym⟩ at hi2
  cases hlq : l? with
  | none =>
    have hz1 : x64Mach.labelAddr h1 tgtSym = unresolvedLabel tgtSym := by
      simp only [h1, hlq]; exact branchHost_labelAddr_none c 0x10000000 hlen _ hnl tgtSym
    have hz2 : x64Mach.labelAddr h2 tgtSym = unresolvedLabel tgtSym := by
      simp only [h2, hlq]; exact branchHost_labelAddr_none c 0x90000000 hlen _ hnl tgtSym
    rw [hz1] at hi1; rw [hz2] at hi2
    exact False.elim (hreach_unres _ s hi1 hi2)
  | some l =>
    have hlab1 : x64Mach.labelAddr h1 tgtSym =
        if tgtSym = l then (0x10000000 : Int64) + Int64.ofNat (c.length + 1)
        else unresolvedLabel tgtSym := by
      simp only [h1, hlq]; exact branchHost_labelAddr_some c l 0x10000000 hlen _ hnl tgtSym
    have hlab2 : x64Mach.labelAddr h2 tgtSym =
        if tgtSym = l then (0x90000000 : Int64) + Int64.ofNat (c.length + 1)
        else unresolvedLabel tgtSym := by
      simp only [h2, hlq]; exact branchHost_labelAddr_some c l 0x90000000 hlen _ hnl tgtSym
    rw [hlab1] at hi1; rw [hlab2] at hi2
    by_cases htl : tgtSym = l
    · subst htl
      simp only [↓reduceIte] at hi1
      have hm1 : mid1 ⟨s, x64Mach.addrOf h1 (c.length + 1)⟩ := by
        rw [branchHost_machAddrOf_le c l? 0x10000000 hlen _ (by omega)]; exact hi1
      exact hreach_lbl tgtSym s hlq hm1
    · simp only [htl, ↓reduceIte] at hi1 hi2
      exact False.elim (hreach_unres _ s hi1 hi2)

private theorem x64_sim_branchHost_jmp (hl : LayoutHost x64Target x64LayoutOps)
    {ki : Nat} {tgtSym : Sym} {s : MachineData} {post : MachineState → Prop}
    (hget_orig : hl.origCode[ki]? = some (x64MkJmp tgtSym))
    (hcont_l : Eventually (x64Mach.step hl.base) post ⟨s, x64Mach.labelAddr hl.base tgtSym⟩) :
    Eventually (x64Mach.step hl.base) post
      ⟨s, x64Mach.addrOf hl.base (hl.k0 + hl.mapIdx ki)⟩ := by
  by_cases hmem : Kraken.Directive.label tgtSym ∈ hl.origCode
  · rcases hl.hp3 ki tgtSym hget_orig hmem with ⟨jl, hjl, hsame⟩ | hnew_jmp
    · rw [x64_addrOf_sameAddr hl hsame, ← x64_labelAddr_of_newCode hl hjl]
      exact hcont_l
    · have hbase_jmp : hl.base.prog[hl.k0 + hl.mapIdx ki]? = some (x64MkJmp tgtSym) :=
        x64_base_get_of_new hl hnew_jmp
      exact x64_jmp_step_eventually hl.base hbase_jmp hcont_l
  · obtain ⟨hnew_jmp, _, _⟩ := hl.hp2 ki (x64MkJmp tgtSym) hget_orig rfl
      (fun l' hl' => by
        simp only [x64LayoutOps, x64MkJmp, Option.some.injEq] at hl'; subst hl'
        exact hmem)
      (fun _ _ hc' => by simp [x64LayoutOps, x64MkJmp] at hc')
    have hbase_jmp : hl.base.prog[hl.k0 + hl.mapIdx ki]? = some (x64MkJmp tgtSym) :=
      x64_base_get_of_new hl hnew_jmp
    exact x64_jmp_step_eventually hl.base hbase_jmp hcont_l

private theorem x64_sim_branchHost_jcc (hl : LayoutHost x64Target x64LayoutOps)
    {ki : Nat} {cc : CondCode} {tgtSym : Sym} {s : MachineData} {post : MachineState → Prop}
    (hget_orig : hl.origCode[ki]? = some (x64MkCond cc tgtSym))
    (htrue : cc.interp s.status = true →
      Eventually (x64Mach.step hl.base) post ⟨s, x64Mach.labelAddr hl.base tgtSym⟩)
    (hfalse : cc.interp s.status = false →
      Eventually (x64Mach.step hl.base) post
        ⟨s, x64Mach.addrOf hl.base (hl.k0 + hl.mapIdx (ki + 1))⟩) :
    Eventually (x64Mach.step hl.base) post
      ⟨s, x64Mach.addrOf hl.base (hl.k0 + hl.mapIdx ki)⟩ := by
  by_cases hmem : Kraken.Directive.label tgtSym ∈ hl.origCode
  · rcases hl.hp4 ki cc tgtSym hget_orig hmem with
      ⟨hnew_jcc, hreach⟩ | ⟨l2, jl2, hnew_neg, hjl2, hsame2, hfall1⟩
    · have hbase_jcc : hl.base.prog[hl.k0 + hl.mapIdx ki]? = some (x64MkCond cc tgtSym) :=
        x64_base_get_of_new hl hnew_jcc
      exact x64_jcc_step_eventually hl.base hbase_jcc htrue fun hcc => by
        rw [show hl.k0 + hl.mapIdx ki + 1 = hl.k0 + (hl.mapIdx ki + 1) from by omega]
        exact x64_reaches_base hl hreach (hfalse hcc)
    · have hbase_neg : hl.base.prog[hl.k0 + hl.mapIdx ki]? =
          some (x64MkCond (x64NegCond cc) l2) := x64_base_get_of_new hl hnew_neg
      refine x64_jcc_step_eventually hl.base hbase_neg (fun hneg => ?_) (fun hneg => ?_)
      · rw [x64NegCond_interp, Bool.not_eq_true'] at hneg
        rw [x64_labelAddr_of_newCode hl hjl2, x64_addrOf_sameAddr hl hsame2]
        exact hfalse hneg
      · rw [x64NegCond_interp, Bool.not_eq_false'] at hneg
        rw [show hl.k0 + hl.mapIdx ki + 1 = hl.k0 + (hl.mapIdx ki + 1) from by omega]
        rcases hfall1 with ⟨jl1, hjl1, hsame1⟩ | hnew_jmp1
        · rw [x64_addrOf_sameAddr hl hsame1, ← x64_labelAddr_of_newCode hl hjl1]
          exact htrue hneg
        · have hbase_jmp1 : hl.base.prog[hl.k0 + (hl.mapIdx ki + 1)]? =
              some (x64MkJmp tgtSym) := x64_base_get_of_new hl hnew_jmp1
          exact x64_jmp_step_eventually hl.base hbase_jmp1 (htrue hneg)
  · obtain ⟨hnew_jcc, hnf_or_reach, _⟩ :=
      hl.hp2 ki (x64MkCond cc tgtSym) hget_orig rfl
      (fun _ hj' => by simp [x64LayoutOps, x64MkCond] at hj')
      (fun _ l' hc' => by
        simp only [x64LayoutOps, x64MkCond, Option.some.injEq, Prod.mk.injEq] at hc'
        rw [← hc'.2]; exact hmem)
    have hreach : ReachesByLabelsOrJmp x64LayoutOps (layoutDirs x64LayoutOps hl.origCode)
        (hl.mapIdx ki + 1) (hl.mapIdx (ki + 1)) := by
      rcases hnf_or_reach with hnf | hr
      · simp [x64LayoutOps, x64MkCond] at hnf
      · exact hr
    have hbase_jcc : hl.base.prog[hl.k0 + hl.mapIdx ki]? = some (x64MkCond cc tgtSym) :=
      x64_base_get_of_new hl hnew_jcc
    exact x64_jcc_step_eventually hl.base hbase_jcc htrue fun hcc => by
      rw [show hl.k0 + hl.mapIdx ki + 1 = hl.k0 + (hl.mapIdx ki + 1) from by omega]
      exact x64_reaches_base hl hreach (hfalse hcc)

/-- Core dual-start simulation: given a `NoLab` snippet `c` starting at `k < hl.origCode.length`
with `k + c.length ≤ hl.origCode.length + 1`, if `c` reaches a clean postcondition in BOTH
`branchHost` at `start₁ = 0x10000000` and `branchHost` at `start₂ = 0x90000000`, then executing in
`hl.base` from `layoutAddrOf hl (k + i)` reaches `post`. -/
private theorem x64_sim_branchHost (hl : LayoutHost x64Target x64LayoutOps)
    {k : Nat} {c : List Directive} (l? : Option Sym)
    (_hk : k < hl.origCode.length) (hkle : k + c.length ≤ hl.origCode.length + 1)
    (hc : c.IsInfixAt (origProg x64PadDir hl) k)
    (hnl : Rega.NoLab x64Target.toIsa c)
    (Qfall : MachineData → Prop) (Qjmp : MachineData → Prop)
    (post : MachineState → Prop)
    (hQfall : ∀ s', Qfall s' → k + c.length ≤ hl.origCode.length →
      Eventually (x64Mach.step hl.base) post ⟨s', layoutAddrOf hl (k + c.length)⟩)
    (hQjmp : ∀ l s', l? = some l → Qjmp s' →
      Eventually (x64Mach.step hl.base) post ⟨s', x64Mach.labelAddr hl.base l⟩)
    (hQjmp_mem : ∀ s1 s2, Qjmp s1 → Qjmp s2 → s1.dmem = s2.dmem) :
    let hlen : c.length < 2 ^ 30 + 2 := by have := hl.hlen; omega
    let hsz1 : ∀ start d, d ∈ c → (branchLayout start).size d 0 = 1 :=
      x64_sim_branchHost_size_one hl hkle hc hnl
    let h1 := mkBranchHost c l? 0x10000000 hlen (hsz1 0x10000000)
    let h2 := mkBranchHost c l? 0x90000000 hlen (hsz1 0x90000000)
    let mkPost (h : Host) : MachineState → Prop := fun st =>
      (st.pc = x64Mach.addrOf h c.length ∧ Qfall st.data) ∨
      (l?.isSome = true ∧ st.pc = x64Mach.addrOf h (c.length + 1) ∧ Qjmp st.data)
    ∀ (i : Nat) (s : MachineData), i ≤ c.length →
      Eventually (x64Mach.step h1) (mkPost h1) ⟨s, x64Mach.addrOf h1 i⟩ →
      Eventually (x64Mach.step h2) (mkPost h2) ⟨s, x64Mach.addrOf h2 i⟩ →
      (i = c.length → k + c.length ≤ hl.origCode.length) →
      Eventually (x64Mach.step hl.base) post ⟨s, layoutAddrOf hl (k + i)⟩ := by
  intro hlen hsz1 h1 h2 mkPost i s hi hev1 hev2 hlast_ok
  suffices H : ∀ (st1 : MachineState), Eventually (x64Mach.step h1) (mkPost h1) st1 →
      ∀ (i : Nat), i ≤ c.length → st1.pc = x64Mach.addrOf h1 i →
      Eventually (x64Mach.step h2) (mkPost h2) ⟨st1.data, x64Mach.addrOf h2 i⟩ →
      (i = c.length → k + c.length ≤ hl.origCode.length) →
      Eventually (x64Mach.step hl.base) post ⟨st1.data, layoutAddrOf hl (k + i)⟩ by
    exact H ⟨s, x64Mach.addrOf h1 i⟩ hev1 i hi rfl hev2 hlast_ok
  intro st1 hev1
  induction hev1 with
  | done st1 hp1 =>
    intro i hi hpc1 _ hlast_ok
    rcases hp1 with ⟨heq, hqf⟩ | ⟨_, heq, _⟩
    · rw [hpc1, branchHost_machAddrOf_le c l? 0x10000000 hlen _ (by omega),
          branchHost_machAddrOf_le c l? 0x10000000 hlen _ (by omega)] at heq
      have hiEq : i = c.length := int64_add_ofNat_inj (by omega) (by omega) heq
      subst hiEq
      exact hQfall st1.data hqf (hlast_ok rfl)
    · rw [hpc1, branchHost_machAddrOf_le c l? 0x10000000 hlen _ (by omega),
          branchHost_machAddrOf_le c l? 0x10000000 hlen _ (by omega)] at heq
      have hiEq : i = c.length + 1 := int64_add_ofNat_inj (by omega) (by omega) heq
      omega
  | step st1 mid1 htr1 hnext1 ih =>
    intro i hi hpc1 hev2 hlast_ok
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · have hpad : (branchProg c l?)[c.length]? = some x64PadDir := by
        unfold branchProg
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        cases l? <;> rfl
      rw [show st1 = ⟨st1.data, x64Mach.addrOf h1 c.length⟩ from by cases st1; simp_all] at htr1
      exact False.elim (branchHost_step1_pad_false c l? 0x10000000 hlen _ hpad st1.data mid1 htr1)
    · have hstep2 : ∃ mid2, x64Mach.step h2 ⟨st1.data, x64Mach.addrOf h2 i⟩ mid2 ∧
          (∀ st2, mid2 st2 → Eventually (x64Mach.step h2) (mkPost h2) st2) := by
        cases hev2 with
        | done _ hp2 =>
          exfalso
          rcases hp2 with ⟨heq, _⟩ | ⟨_, heq, _⟩
          · dsimp only at heq
            rw [branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega),
                branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega)] at heq
            have := int64_add_ofNat_inj (by omega) (by omega) heq; omega
          · dsimp only at heq
            rw [branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega),
                branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega)] at heq
            have := int64_add_ofNat_inj (by omega) (by omega) heq; omega
        | step _ mid2 htr2 hnext2 => exact ⟨mid2, htr2, hnext2⟩
      obtain ⟨mid2, htr2, hnext2⟩ := hstep2
      have hget_c : (branchProg c l?)[i]? = some c[i] := by
        simp [branchProg, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
      have hget_orig := List.isInfixAt_iff_getElem?.mp hc i hlt
      rw [origProg_getElem? x64PadDir hl (k + i)] at hget_orig
      by_cases hki : k + i < hl.origCode.length
      · simp only [hki, ↓reduceIte] at hget_orig
        have hrel_ci : x64DirRelocatable c[i] = true :=
          hl.hrel c[i] (List.mem_of_getElem? hget_orig)
        have hpos1 : 0 < h1.layout.size i := by
          rw [Kraken.LayoutSpec.toLayout_size (branchLayout 0x10000000) hget_c]
          cases hc_i : c[i] with
          | instr _ => exact Nat.zero_lt_one
          | label l =>
            exact absurd (by
              change Kraken.Directive.label l ∈ c; rw [← hc_i]; exact List.getElem_mem hlt) (hnl l)
          | byteArray _ | word _ _ => rw [hc_i] at hrel_ci; cases hrel_ci
        have hpos2 : 0 < h2.layout.size i := by
          rw [Kraken.LayoutSpec.toLayout_size (branchLayout 0x90000000) hget_c]
          cases hc_i : c[i] with
          | instr _ => exact Nat.zero_lt_one
          | label l =>
            exact absurd (by
              change Kraken.Directive.label l ∈ c; rw [← hc_i]; exact List.getElem_mem hlt) (hnl l)
          | byteArray _ | word _ _ => rw [hc_i] at hrel_ci; cases hrel_ci
        rw [show st1 = ⟨st1.data, x64Mach.addrOf h1 i⟩ from by cases st1; simp_all] at htr1
        have hi1 := (@Host.step1_iff_interp h1 i c[i] hget_c hpos1 mid1 st1.data).mp htr1
        have hi2 := (@Host.step1_iff_interp h2 i c[i] hget_c hpos2 mid2 st1.data).mp htr2
        have haddr_ki : layoutAddrOf hl (k + i) =
          x64Mach.addrOf hl.base (hl.k0 + hl.mapIdx (k + i)) := by
          simp [layoutAddrOf, Nat.le_of_lt hki]
        have haddr_ki1 : layoutAddrOf hl (k + (i + 1)) =
            x64Mach.addrOf hl.base (hl.k0 + hl.mapIdx (k + i + 1)) := by
          have hle1 : k + (i + 1) ≤ hl.origCode.length := by omega
          simp [layoutAddrOf, hle1]
          rw [show k + (i + 1) = k + i + 1 from by omega]
        have hlast_next : i + 1 = c.length → k + c.length ≤ hl.origCode.length :=
          fun heq => by omega
        have hreach_lbl : ∀ (l : Sym) (s' : MachineData), l? = some l →
            mid1 ⟨s', x64Mach.addrOf h1 (c.length + 1)⟩ →
            Eventually (x64Mach.step hl.base) post ⟨s', x64Mach.labelAddr hl.base l⟩ :=
          x64_sim_branchHost_reach_lbl hl l? hlen hsz1 Qfall Qjmp hQjmp hnext1
        have hreach_unres : ∀ (a : Int64) (s' : MachineData),
            mid1 ⟨s', a⟩ → mid2 ⟨s', a⟩ → False :=
          x64_sim_branchHost_unres_false l? hlen hsz1 Qfall Qjmp hnext1 hnext2
        have hstraight_step :
            x64LayoutOps.labelOf? c[i] = none →
            (∀ l, x64LayoutOps.jmpOf? c[i] = some l → Kraken.Directive.label l ∉ hl.origCode) →
            (∀ cc l, x64LayoutOps.condOf? c[i] = some (cc, l) → Kraken.Directive.label l ∉
              hl.origCode) →
            x64LayoutOps.isNoFall c[i] = false →
            (∀ (P3 : MachineState → Prop),
              (∀ s', mid1 ⟨s', x64Mach.addrOf h1 (i + 1)⟩ → mid2 ⟨s', x64Mach.addrOf h2 (i + 1)⟩ →
                P3 ⟨s', x64Mach.addrOf hl.base (hl.k0 + hl.mapIdx (k + i) + 1)⟩) →
              (@Directive.interp (Kraken.Executable.labels hl.base.exe) c[i] st1.data
                ⟨x64Mach.addrOf hl.base (hl.k0 + hl.mapIdx (k + i)),
                 x64Mach.addrOf hl.base (hl.k0 + hl.mapIdx (k + i) + 1)⟩
                (fun s' => .done ⟨s', x64Mach.addrOf hl.base (hl.k0 + hl.mapIdx (k + i) + 1)⟩)
                (fun a s' => .done ⟨s', a⟩)).All P3) →
            Eventually (x64Mach.step hl.base) post ⟨st1.data, layoutAddrOf hl (k + i)⟩ := by
          intro hnl_d hnj_d hnc_d hnf_d hstep_all
          obtain ⟨hnew_d, hnf_or_reach, _⟩ := hl.hp2 (k + i) c[i] hget_orig hnl_d hnj_d hnc_d
          have hreach : ReachesByLabelsOrJmp x64LayoutOps (layoutDirs x64LayoutOps hl.origCode)
              (hl.mapIdx (k + i) + 1) (hl.mapIdx (k + i + 1)) := by
            rcases hnf_or_reach with hnf | hr
            · rw [hnf_d] at hnf; cases hnf
            · exact hr
          have hbase_d : hl.base.prog[hl.k0 + hl.mapIdx (k + i)]? = some c[i] :=
            x64_base_get_of_new hl hnew_d
          have hinf_d : [c[i]].IsInfixAt hl.base.prog (hl.k0 + hl.mapIdx (k + i)) :=
            List.isInfixAt_iff_getElem?.mpr fun m hm => by
              cases m with | zero => simpa using hbase_d | succ _ => simp at hm
          rw [haddr_ki]
          letI := hl.base
          refine eventually_bind (Host.eventually_of_interp (d := c[i]) (p := []) hinf_d
            (post := fun ms => Eventually (x64Mach.step hl.base) post ms) ?_) (fun _ h => h)
          refine hstep_all _ fun s' hm1 hm2 => ?_
          rw [show hl.k0 + hl.mapIdx (k + i) + 1 = hl.k0 + (hl.mapIdx (k + i) + 1) from by omega]
          refine x64_reaches_base hl hreach ?_
          rw [← haddr_ki1]
          exact ih ⟨s', x64Mach.addrOf h1 (i + 1)⟩ hm1 (i + 1) hlt rfl
            (hnext2 ⟨s', x64Mach.addrOf h2 (i + 1)⟩ hm2) hlast_next
        cases hd_eq : c[i] with
        | label l =>
          exact absurd (by
            change Kraken.Directive.label l ∈ c; rw [← hd_eq]; exact List.getElem_mem hlt) (hnl l)
        | byteArray _ | word _ _ => rw [hd_eq] at hrel_ci; cases hrel_ci
        | instr ins =>
          rw [hd_eq] at hrel_ci hi1 hi2
          cases ins with
          | avx addr_sz op_sz aop =>
            dsimp only [x64DirRelocatable] at hrel_ci
            refine hstraight_step (by rw [hd_eq]; rfl)
              (fun _ h => by rw [hd_eq] at h; cases h)
              (fun _ _ h => by rw [hd_eq] at h; cases h)
              (by rw [hd_eq]; rfl) fun P3 hP3 => ?_
            rw [hd_eq]
            simp only [Directive.interp, Instr.interp, Kraken.Effects.All] at hi1 hi2 ⊢
            letI : AddressSize := .mk addr_sz
            exact x64AvxOpPure_zip hrel_ci st1.data _ _ _ hi1 hi2 fun s' ha hb => hP3 s' ha hb
          | regular addr_sz op_sz rop =>
            by_cases hsp : x64OpStraightPure rop = true
            · have hnot_jmp : x64LayoutOps.jmpOf? (.instr (.regular addr_sz op_sz rop)) = none := by
                cases addr_sz <;> cases op_sz <;>
                  first | rfl | (cases rop <;> first | rfl | cases hsp)
              have hnot_cond : x64LayoutOps.condOf? (.instr (.regular addr_sz op_sz rop)) = none :=
                by
                cases addr_sz <;> cases op_sz <;>
                  first | rfl | (cases rop <;> first | rfl | cases hsp)
              have hnot_nf : x64LayoutOps.isNoFall (.instr (.regular addr_sz op_sz rop)) = false :=
                by
                cases rop with
                | jmp _ | jcc _ _ | call _ | ret => cases hsp
                | _ => rfl
              refine hstraight_step (by rw [hd_eq]; rfl)
                (fun _ h => by rw [hd_eq, hnot_jmp] at h; cases h)
                (fun _ _ h => by rw [hd_eq, hnot_cond] at h; cases h)
                (by rw [hd_eq]; exact hnot_nf) fun P3 hP3 => ?_
              rw [hd_eq]
              simp only [Directive.interp, Instr.interp, Kraken.Effects.All] at hi1 hi2 ⊢
              letI : AddressSize := .mk addr_sz
              exact x64OpStraightPure_zip hsp st1.data _ _ _ hi1 hi2 fun s' ha hb => hP3 s' ha hb
            · have hspf : x64OpStraightPure rop = false := Bool.eq_false_iff.mpr hsp
              cases addr_sz <;> cases op_sz <;> dsimp only [x64DirRelocatable] at hrel_ci <;>
                try (rw [hspf] at hrel_ci; cases hrel_ci; done)
              cases rop with
              | jmp tgt =>
                cases tgt <;> try (dsimp only at hrel_ci; cases hrel_ci; done)
                rename_i ce; cases ce <;> try (dsimp only at hrel_ci; cases hrel_ci; done)
                rename_i e1 e2; cases e1 <;> cases e2 <;>
                  try (dsimp only at hrel_ci; cases hrel_ci; done)
                rename_i tgtSym
                dsimp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
                  ConstExpr.interp!] at hi1 hi2
                simp only [Kraken.Effects.All, int64_add_sub_cancel_self,
                  Int64.ofBitVec_toBitVec] at hi1 hi2
                rw [haddr_ki]
                rw [hd_eq] at hget_orig
                exact x64_sim_branchHost_jmp hl hget_orig
                  (x64_sim_branchHost_resolve_lbl hl l? hlen hsz1 hnl hreach_lbl hreach_unres
                    tgtSym st1.data hi1 hi2)
              | jcc cc tgtSym =>
                dsimp only [Directive.interp, Instr.interp, Operation.interp] at hi1 hi2
                simp only [Kraken.Effects.All] at hi1 hi2
                rw [haddr_ki]
                rw [hd_eq] at hget_orig
                refine x64_sim_branchHost_jcc hl hget_orig (fun hcc => ?_) (fun hcc => ?_)
                · simp only [hcc, ↓reduceIte, Kraken.Effects.All] at hi1 hi2
                  exact x64_sim_branchHost_resolve_lbl hl l? hlen hsz1 hnl hreach_lbl hreach_unres
                    tgtSym st1.data hi1 hi2
                · simp only [hcc, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at hi1 hi2
                  rw [← haddr_ki1]
                  exact ih ⟨st1.data, x64Mach.addrOf h1 (i + 1)⟩ hi1 (i + 1) hlt rfl
                    (hnext2 ⟨st1.data, x64Mach.addrOf h2 (i + 1)⟩ hi2) hlast_next
              | call tgt =>
                exfalso
                cases tgt <;> try (dsimp only at hrel_ci; cases hrel_ci; done)
                rename_i ce; cases ce <;> try (dsimp only at hrel_ci; cases hrel_ci; done)
                rename_i e1 e2; cases e1 <;> cases e2 <;>
                  try (dsimp only at hrel_ci; cases hrel_ci; done)
                rename_i calSym
                dsimp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
                  ConstExpr.interp!, MachineData.store] at hi1 hi2
                simp only [int64_add_sub_cancel_self, Int64.ofBitVec_toBitVec,
                  Kraken.Effects.All, Kraken.Effects.All_require_write_access] at hi1 hi2
                let rsp' := st1.data.regs.get64 .rsp - Width.W64.bytesv
                cases hld : Mem.loadInt st1.data.dmem rsp' Width.W64.bytes with
                | none =>
                  rw [show Mem.loadInt st1.data.dmem (st1.data.regs.get64 .rsp -
                    Width.W64.bytesv) Width.W64.bytes = none from hld] at hi1
                  exact hi1
                | some _ =>
                  rw [show Mem.loadInt st1.data.dmem (st1.data.regs.get64 .rsp -
                    Width.W64.bytesv) Width.W64.bytes = some _ from hld] at hi1 hi2
                  simp only [Kraken.Effects.All] at hi1 hi2
                  exact x64_sim_branchHost_call_false l? hlen hsz1 hnl Qfall Qjmp hQjmp_mem
                    st1.data i hlt calSym (hnext1 _ hi1) (hnext2 _ hi2)
              | ret =>
                exfalso
                dsimp only [Directive.interp, Instr.interp, Operation.interp,
                  MachineData.load] at hi1 hi2
                simp only [Kraken.Effects.All, Kraken.Effects.All_require_read_access] at hi1 hi2
                let rsp0 := st1.data.regs.get64 .rsp
                cases hld : Mem.loadInt st1.data.dmem rsp0 Width.W64.bytes with
                | none =>
                  rw [show Mem.loadInt st1.data.dmem (st1.data.regs.get64
                    .rsp) Width.W64.bytes = none from hld] at hi1
                  exact hi1
                | some raInt =>
                  rw [show Mem.loadInt st1.data.dmem (st1.data.regs.get64 .rsp)
                    Width.W64.bytes = some raInt from hld] at hi1 hi2
                  simp only [Kraken.Effects.All] at hi1 hi2
                  exact x64_sim_branchHost_ret_false l? hlen hsz1 Qfall Qjmp _ _
                    (hnext1 _ hi1) (hnext2 _ hi2)
              | _ => dsimp only at hrel_ci; rw [hspf] at hrel_ci; cases hrel_ci
      · have heq_ki : k + i = hl.origCode.length := by omega
        simp only [heq_ki, Nat.lt_irrefl, ↓reduceIte] at hget_orig
        have hpad_i : (branchProg c l?)[i]? = some x64PadDir :=
          by rw [hget_c, ← Option.some.inj hget_orig]
        rw [show st1 = ⟨st1.data, x64Mach.addrOf h1 i⟩ from by cases st1; simp_all] at htr1
        exact False.elim
          (branchHost_step1_pad_false c l? 0x10000000 hlen _ hpad_i st1.data mid1 htr1)

/-! ## 7. Instantiating `LayoutHostSpec x64Target x64LayoutOps` & Main Theorem -/

private theorem x64_noLab_infix_cases (hl : LayoutHost x64Target x64LayoutOps)
    {k : Nat} {c : List Directive}
    (hnl : Rega.NoLab x64Target.toIsa c) (hc : c.IsInfixAt (origProg x64PadDir hl) k) :
    c = [] ∨ (k < hl.origCode.length ∧ k + c.length ≤ hl.origCode.length + 1) ∨
      c = [x64PadDir] := by
  cases c with
  | nil => exact Or.inl rfl
  | cons d0 rest =>
    have hget0 : (origProg x64PadDir hl)[k]? = some d0 := by
      simpa using List.isInfixAt_iff_getElem?.mp hc 0 (Nat.zero_lt_succ _)
    have hnl_of : ∀ x ∈ d0 :: rest, x64LayoutOps.labelOf? x = none := fun x hx => by
      cases h : x64LayoutOps.labelOf? x with
      | none => rfl
      | some l =>
        have hx_eq : x = Kraken.Directive.label l := x64LayoutOps_law.eq_mkLabel_of_labelOf x l h
        exact False.elim (hnl l (by
          change Kraken.Directive.label l ∈ d0 :: rest; rw [← hx_eq]; exact hx))
    by_cases hk : k < hl.origCode.length
    · right; left; refine ⟨hk, ?_⟩
      by_cases hle : k + (d0 :: rest).length ≤ hl.origCode.length + 1
      · exact hle
      · have hi : hl.origCode.length + 1 - k < (d0 :: rest).length := by omega
        have hget1 : (origProg x64PadDir hl)[hl.origCode.length + 1]? =
            some ((d0 :: rest)[hl.origCode.length + 1 - k]) := by
          have h1 := List.isInfixAt_iff_getElem?.mp hc (hl.origCode.length + 1 - k) hi
          rwa [show k + (hl.origCode.length + 1 - k) = hl.origCode.length + 1 from by omega] at h1
        rw [origProg_getElem? x64PadDir hl (hl.origCode.length + 1)] at hget1
        simp only [show ¬(hl.origCode.length + 1 < hl.origCode.length) by omega,
          show ¬(hl.origCode.length + 1 = hl.origCode.length) by omega,
          Nat.sub_self, Nat.zero_div, Nat.zero_mod, ↓reduceIte] at hget1
        split at hget1
        · simp only [Option.some.injEq] at hget1
          have := hnl_of _ (List.getElem_mem hi)
          rw [← hget1] at this; simp [x64LayoutOps] at this
        · cases hget1
    · right; right
      have hd0_pad : d0 = x64PadDir := by
        rw [origProg_getElem? x64PadDir hl k] at hget0
        simp only [hk, ↓reduceIte] at hget0
        by_cases h2 : k = hl.origCode.length
        · simp only [h2, ↓reduceIte, Option.some.injEq] at hget0; exact hget0.symm
        · simp only [h2, ↓reduceIte] at hget0
          split at hget0
          · split at hget0
            · simp only [Option.some.injEq] at hget0
              have := hnl_of d0 (List.mem_cons_self ..)
              rw [← hget0] at this; simp [x64LayoutOps] at this
            · simp only [Option.some.injEq] at hget0; exact hget0.symm
          · cases hget0
      cases rest with
      | nil => simp [hd0_pad]
      | cons d1 rest' =>
        exfalso
        have hget1 : (origProg x64PadDir hl)[k + 1]? = some d1 := by
          have h1 := List.isInfixAt_iff_getElem?.mp hc 1 (by simp)
          simpa [List.getElem_cons_succ] using h1
        rw [origProg_getElem? x64PadDir hl k] at hget0
        rw [origProg_getElem? x64PadDir hl (k + 1)] at hget1
        simp only [hk, show ¬(k + 1 < hl.origCode.length) by omega,
          show ¬(k + 1 = hl.origCode.length) by omega, ↓reduceIte] at hget0 hget1
        by_cases h2 : k = hl.origCode.length
        · subst h2
          simp only [Nat.sub_self, Nat.zero_div, Nat.zero_mod, ↓reduceIte] at hget1
          split at hget1
          · simp only [Option.some.injEq] at hget1
            have := hnl_of d1 (by simp)
            rw [← hget1] at this; simp [x64LayoutOps] at this
          · cases hget1
        · simp only [h2, ↓reduceIte] at hget0
          split at hget0
          · by_cases hmod : (k - (hl.origCode.length + 1)) % 2 = 0
            · simp only [hmod, ↓reduceIte, Option.some.injEq] at hget0
              have := hnl_of d0 (List.mem_cons_self ..)
              rw [← hget0] at this; simp [x64LayoutOps] at this
            · have hmod1 : (k + 1 - (hl.origCode.length + 1)) % 2 = 0 := by omega
              simp only [hmod1, ↓reduceIte] at hget1
              split at hget1
              · simp only [Option.some.injEq] at hget1
                have := hnl_of d1 (by simp)
                rw [← hget1] at this; simp [x64LayoutOps] at this
              · cases hget1
          · cases hget0

private theorem x64_lift_fallsTo (hl : LayoutHost x64Target x64LayoutOps)
    {k : Nat} {c : List Directive}
    {gClob : List Reg64} {vClob : List RegMm} {fClob : FlagMask}
    {s : MachineData} {Q : MachineData → Prop} {post : MachineState → Prop}
    (hnl : Rega.NoLab x64Target.toIsa c)
    (hspec : ∀ (h : Host) (k' : Nat) (post' : MachineState → Prop),
      x64Mach.FallsTo x64Gpr.condReads h k' c gClob vClob fClob s Q post') :
    (layoutMach x64Target x64LayoutOps x64PadDir).FallsTo x64Gpr.condReads hl k c gClob vClob fClob
      s Q post := by
  intro hc hcont
  rcases x64_noLab_infix_cases hl hnl hc with rfl | ⟨hk, hkle⟩ | rfl
  · let h0 := mkBranchHost [] none 0x10000000 (by decide) (fun _ h => by cases h)
    have hc0 : ([] : List Directive).IsInfixAt h0.prog 0 := ⟨h0.prog, by simp⟩
    have hev0 := hspec h0 0 (fun st => st.pc = x64Mach.addrOf h0 0 ∧ Q st.data ∧
        x64Mach.Frame x64Gpr.condReads s st.data gClob vClob fClob) hc0
      (fun s' hq hfr => Eventually.done _ ⟨rfl, hq, hfr⟩)
    cases hev0 with
    | done _ hp => exact hcont s hp.2.1 hp.2.2
    | step _ mid htr _ =>
      exact False.elim
        (branchHost_step1_pad_false [] none 0x10000000 (by decide) _ (k := 0) rfl s mid htr)
  · have hlen : c.length < 2 ^ 30 + 2 := by have := hl.hlen; omega
    have hsz1 : ∀ start d, d ∈ c → (branchLayout start).size d 0 = 1 := fun start d hd => by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hd
      have hget := List.isInfixAt_iff_getElem?.mp hc idx hidx
      rw [origProg_getElem? x64PadDir hl (k + idx)] at hget
      refine dir_size_one_of_reloc_or_pad (branchLayout start) (fun _ => rfl)
        (fun l heq => hnl l (by
          change Kraken.Directive.label l ∈ c; rw [← heq]; exact List.getElem_mem hidx)) ?_ 0
      by_cases hlt : k + idx < hl.origCode.length
      · simp only [hlt, ↓reduceIte] at hget
        exact Or.inl (hl.hrel _ (List.mem_of_getElem? hget))
      · have heq : k + idx = hl.origCode.length := by omega
        simp only [heq, Nat.lt_irrefl, ↓reduceIte] at hget
        exact Or.inr (Option.some.inj hget).symm
    let h1 := mkBranchHost c none 0x10000000 hlen (hsz1 0x10000000)
    let h2 := mkBranchHost c none 0x90000000 hlen (hsz1 0x90000000)
    have hc1 : c.IsInfixAt h1.prog 0 := ⟨[x64PadDir], rfl⟩
    have hc2 : c.IsInfixAt h2.prog 0 := ⟨[x64PadDir], rfl⟩
    let Qfall : MachineData → Prop := fun s' =>
      Q s' ∧ x64Mach.Frame x64Gpr.condReads s s' gClob vClob fClob
    have hev1 := hspec h1 0
      (fun st => (st.pc = x64Mach.addrOf h1 c.length ∧ Qfall st.data) ∨
        ((none : Option Sym).isSome = true ∧ st.pc = x64Mach.addrOf h1 (c.length + 1) ∧ False))
      hc1 (fun s' hq hfr => Eventually.done _ (Or.inl ⟨by simp, hq, hfr⟩))
    have hev2 := hspec h2 0
      (fun st => (st.pc = x64Mach.addrOf h2 c.length ∧ Qfall st.data) ∨
        ((none : Option Sym).isSome = true ∧ st.pc = x64Mach.addrOf h2 (c.length + 1) ∧ False))
      hc2 (fun s' hq hfr => Eventually.done _ (Or.inl ⟨by simp, hq, hfr⟩))
    simpa [Machine.Run, layoutMach] using
      x64_sim_branchHost hl none hk hkle hc hnl Qfall (fun _ => False) post
        (fun s' hqf _ => hcont s' hqf.1 hqf.2)
        (fun _ _ h => by cases h)
        (fun _ _ h => False.elim h)
        0 s (Nat.zero_le _) hev1 hev2 (fun h0 => by rw [← h0]; omega)
  · exfalso
    let h0 := mkBranchHost [x64PadDir] none 0x10000000 (by decide) (fun d hd => by
      simp at hd; subst hd; exact x64PadDir_size _ 0)
    have hc0 : [x64PadDir].IsInfixAt h0.prog 0 := ⟨[x64PadDir], rfl⟩
    have hev0 := hspec h0 0 (fun st => st.pc = x64Mach.addrOf h0 1) hc0
      (fun _ _ _ => Eventually.done _ rfl)
    cases hev0 with
    | done _ hp =>
      dsimp only at hp
      rw [branchHost_addrOf_le [x64PadDir] none 0x10000000 (by decide) _ (by decide),
          branchHost_addrOf_le [x64PadDir] none 0x10000000 (by decide) _ (by decide)] at hp
      have := int64_add_ofNat_inj (by decide) (by decide) hp; cases this
    | step _ mid htr _ =>
      exact branchHost_step1_pad_false [x64PadDir] none 0x10000000 (by decide) _ (k := 0) rfl s mid
        htr

private theorem x64_lift_branch (hl : LayoutHost x64Target x64LayoutOps)
    {k j : Nat} {l : Sym} {c : List Directive} {fClob : FlagMask} (vb : Bool)
    {s : MachineData} {post : MachineState → Prop}
    (hnl : Rega.NoLab x64Target.toIsa c)
    (hc : c.IsInfixAt (origProg x64PadDir hl) k)
    (hlab : x64Mach.labelAddr hl.base l = layoutAddrOf hl j)
    (hcont : ∀ s', x64Mach.Frame x64Gpr.condReads s s' x64Scratch [] fClob →
      x64Mach.mem s' = x64Mach.mem s →
      (vb = true → (layoutMach x64Target x64LayoutOps x64PadDir).Run hl j s' post) ∧
      (vb = false → (layoutMach x64Target x64LayoutOps x64PadDir).Run hl (k + c.length) s' post))
    (hspec : ∀ (h : Host) (k' j' : Nat) (post' : MachineState → Prop),
      c.IsInfixAt (x64Mach.prog h) k' →
      x64Mach.labelAddr h l = x64Mach.addrOf h j' →
      (∀ s', x64Mach.Frame x64Gpr.condReads s s' x64Scratch [] fClob →
        x64Mach.mem s' = x64Mach.mem s →
        (vb = true → x64Mach.Run h j' s' post') ∧
        (vb = false → x64Mach.Run h (k' + c.length) s' post')) →
      x64Mach.Run h k' s post') :
    (layoutMach x64Target x64LayoutOps x64PadDir).Run hl k s post := by
  rcases x64_noLab_infix_cases hl hnl hc with rfl | ⟨hk, hkle⟩ | rfl
  · let h0 := mkBranchHost [] (some l) 0x10000000 (by decide) (fun _ h => by cases h)
    have hc0 : ([] : List Directive).IsInfixAt h0.prog 0 := ⟨h0.prog, by simp⟩
    have hlab0 : x64Mach.labelAddr h0 l = x64Mach.addrOf h0 1 := by
      rw [branchHost_labelAddr_some [] l 0x10000000 (by decide) _ hnl l,
          branchHost_machAddrOf_le [] (some l) 0x10000000 (by decide) _ (by decide)]
      simp
    have hev0 := hspec h0 0 1
      (fun st => (st.pc = x64Mach.addrOf h0 1 ∧ vb = true ∧
          x64Mach.Frame x64Gpr.condReads s st.data x64Scratch [] fClob ∧ st.data.dmem = s.dmem) ∨
        (st.pc = x64Mach.addrOf h0 0 ∧ vb = false ∧
          x64Mach.Frame x64Gpr.condReads s st.data x64Scratch [] fClob ∧ st.data.dmem = s.dmem))
      hc0 hlab0 (fun s' hfr hm =>
        ⟨fun ht => Eventually.done _ (Or.inl ⟨rfl, ht, hfr, hm⟩),
         fun hf => Eventually.done _ (Or.inr ⟨rfl, hf, hfr, hm⟩)⟩)
    cases hev0 with
    | done _ hp =>
      rcases hp with ⟨heq, _, _, _⟩ | ⟨_, hf, hfr, hm⟩
      · dsimp only at heq
        rw [branchHost_addrOf_le [] (some l) 0x10000000 (by decide) _ (by decide),
            branchHost_addrOf_le [] (some l) 0x10000000 (by decide) _ (by decide)] at heq
        have := int64_add_ofNat_inj (by decide) (by decide) heq; cases this
      · simpa using (hcont s hfr hm).2 hf
    | step _ mid htr _ =>
      exact False.elim
        (branchHost_step1_pad_false [] (some l) 0x10000000 (by decide) _ (k := 0) rfl s mid htr)
  · have hlen : c.length < 2 ^ 30 + 2 := by have := hl.hlen; omega
    have hsz1 : ∀ start d, d ∈ c → (branchLayout start).size d 0 = 1 := fun start d hd => by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hd
      have hget := List.isInfixAt_iff_getElem?.mp hc idx hidx
      rw [origProg_getElem? x64PadDir hl (k + idx)] at hget
      refine dir_size_one_of_reloc_or_pad (branchLayout start) (fun _ => rfl)
        (fun l' heq => hnl l' (by
          change Kraken.Directive.label l' ∈ c; rw [← heq]; exact List.getElem_mem hidx)) ?_ 0
      by_cases hlt : k + idx < hl.origCode.length
      · simp only [hlt, ↓reduceIte] at hget
        exact Or.inl (hl.hrel _ (List.mem_of_getElem? hget))
      · have heq : k + idx = hl.origCode.length := by omega
        simp only [heq, Nat.lt_irrefl, ↓reduceIte] at hget
        exact Or.inr (Option.some.inj hget).symm
    let h1 := mkBranchHost c (some l) 0x10000000 hlen (hsz1 0x10000000)
    let h2 := mkBranchHost c (some l) 0x90000000 hlen (hsz1 0x90000000)
    have hc1 : c.IsInfixAt h1.prog 0 := ⟨[x64PadDir, .label l, x64PadDir], rfl⟩
    have hc2 : c.IsInfixAt h2.prog 0 := ⟨[x64PadDir, .label l, x64PadDir], rfl⟩
    have hlab1 : x64Mach.labelAddr h1 l = x64Mach.addrOf h1 (c.length + 1) := by
      rw [branchHost_labelAddr_some c l 0x10000000 hlen _ hnl l,
          branchHost_machAddrOf_le c (some l) 0x10000000 hlen _ (Nat.le_refl _)]
      simp
    have hlab2 : x64Mach.labelAddr h2 l = x64Mach.addrOf h2 (c.length + 1) := by
      rw [branchHost_labelAddr_some c l 0x90000000 hlen _ hnl l,
          branchHost_machAddrOf_le c (some l) 0x90000000 hlen _ (Nat.le_refl _)]
      simp
    let Qfall : MachineData → Prop := fun s' =>
      vb = false ∧ x64Mach.Frame x64Gpr.condReads s s' x64Scratch [] fClob ∧ s'.dmem = s.dmem
    let Qjmp : MachineData → Prop := fun s' =>
      vb = true ∧ x64Mach.Frame x64Gpr.condReads s s' x64Scratch [] fClob ∧ s'.dmem = s.dmem
    have hev1 := hspec h1 0 (c.length + 1)
      (fun st => (st.pc = x64Mach.addrOf h1 c.length ∧ Qfall st.data) ∨
        ((some l).isSome = true ∧ st.pc = x64Mach.addrOf h1 (c.length + 1) ∧ Qjmp st.data))
      hc1 hlab1 (fun s' hfr hm =>
        ⟨fun ht => Eventually.done _ (Or.inr ⟨rfl, rfl, ht, hfr, hm⟩),
         fun hf => Eventually.done _ (Or.inl ⟨by simp, hf, hfr, hm⟩)⟩)
    have hev2 := hspec h2 0 (c.length + 1)
      (fun st => (st.pc = x64Mach.addrOf h2 c.length ∧ Qfall st.data) ∨
        ((some l).isSome = true ∧ st.pc = x64Mach.addrOf h2 (c.length + 1) ∧ Qjmp st.data))
      hc2 hlab2 (fun s' hfr hm =>
        ⟨fun ht => Eventually.done _ (Or.inr ⟨rfl, rfl, ht, hfr, hm⟩),
         fun hf => Eventually.done _ (Or.inl ⟨by simp, hf, hfr, hm⟩)⟩)
    simpa [Machine.Run, layoutMach] using
      x64_sim_branchHost hl (some l) hk hkle hc hnl Qfall Qjmp post
        (fun s' hqf _ => (hcont s' hqf.2.1 hqf.2.2).2 hqf.1)
        (fun l' s' hlq hqj => by
          cases hlq
          rw [hlab]
          exact (hcont s' hqj.2.1 hqj.2.2).1 hqj.1)
        (fun s1 s2 h1' h2' => h1'.2.2.trans h2'.2.2.symm)
        0 s (Nat.zero_le _) hev1 hev2 (fun h0 => by rw [← h0]; omega)
  · exfalso
    let h0 := mkBranchHost [x64PadDir] (some l) 0x10000000 (by decide) (fun d hd => by
      simp at hd; subst hd; exact x64PadDir_size _ 0)
    have hc0 : [x64PadDir].IsInfixAt h0.prog 0 := ⟨[x64PadDir, .label l, x64PadDir], rfl⟩
    have hlab0 : x64Mach.labelAddr h0 l = x64Mach.addrOf h0 2 := by
      rw [branchHost_labelAddr_some [x64PadDir] l 0x10000000 (by decide) _ hnl l,
          branchHost_machAddrOf_le [x64PadDir] (some l) 0x10000000 (by decide) _ (by decide)]
      simp
    have hev0 := hspec h0 0 2
      (fun st => st.pc = x64Mach.addrOf h0 2 ∨ st.pc = x64Mach.addrOf h0 1) hc0 hlab0
      (fun _ _ _ => ⟨fun _ => Eventually.done _ (Or.inl rfl),
        fun _ => Eventually.done _ (Or.inr rfl)⟩)
    cases hev0 with
    | done _ hp =>
      rcases hp with heq | heq <;> dsimp only at heq
      · rw [branchHost_addrOf_le [x64PadDir] (some l) 0x10000000 (by decide) _ (by decide),
            branchHost_addrOf_le [x64PadDir] (some l) 0x10000000 (by decide) _ (by decide)] at heq
        have := int64_add_ofNat_inj (by decide) (by decide) heq; cases this
      · rw [branchHost_addrOf_le [x64PadDir] (some l) 0x10000000 (by decide) _ (by decide),
            branchHost_addrOf_le [x64PadDir] (some l) 0x10000000 (by decide) _ (by decide)] at heq
        have := int64_add_ofNat_inj (by decide) (by decide) heq; cases this
    | step _ mid htr _ =>
      exact branchHost_step1_pad_false [x64PadDir] (some l) 0x10000000 (by decide) _ (k := 0) rfl s
        mid htr

/-- SysV x86-64 `LayoutHostSpec` parameterized by `Rega.LabelClean x64Target.toIsa`. -/
private def x64LayoutHostSpec (hcl : Rega.LabelClean x64Target.toIsa) :
    LayoutHostSpec x64Target x64LayoutOps where
  opsLaw := x64LayoutOps_law
  labelClean := hcl
  opZ_none := rfl
  mkLabel_eq _ := rfl
  padDir := x64PadDir
  padDir_noLab := rfl
  label_addr_succ := x64_label_addr_succ
  lift_fallsTo := fun {hl} => x64_lift_fallsTo hl
  lift_branch := fun {hl} => x64_lift_branch hl
  call_single sym :=
    ⟨.instr (x64CallI sym), rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩
  ret_single :=
    ⟨.instr x64RetI, rfl, rfl, rfl, rfl, fun h => by cases h⟩
  exitJmp_single sym := ⟨rfl, fun h => by cases h⟩
  callTable_not_reloc := by
    intro r hr tblName
    cases hr
    refine ⟨.instr (x64SymAddrI tblName .r10), ?_, rfl, rfl, fun h => by cases h⟩
    simp [x64Target, x64Isa, x64Frame, x64CallTable, x64CallTableIns, emitClean]
  roAddr_not_reloc := by
    intro fn hfn rd sym _ _
    cases hfn
    refine ⟨.instr (x64SymAddrI sym rd), ?_, rfl, rfl, fun h => by cases h⟩
    simp [x64Target, x64Isa, x64Frame, x64SymAddr, emitClean]
  callInd_not_reloc := by
    intro r fn hr hfn
    cases hr; cases hfn
    refine ⟨.instr (x64CallRegI .rax), ?_, rfl, rfl, fun h => by cases h⟩
    simp [x64Target, x64Isa, x64Frame, x64CallReg, emitClean]
  fnAddr_not_reloc := by
    intro fn hfn rd sym _ _
    cases hfn
    refine ⟨.instr (x64SymAddrI sym rd), ?_, rfl, rfl, fun h => by cases h⟩
    simp [x64Target, x64Isa, x64Frame, x64SymAddr, emitClean]

/-- **Main x86-64 X4 soundness theorem (with call tables):** if `Rega.lowerFn` emits `origCode`
with `tables` and `x64LayoutDirs origCode` is placed at `k₀` in `host`, then `host` satisfies
`x64Target.FnSpec host f.name (Func.spec Γ f.body) n nX`. -/
public theorem x64_lowerFn_layout_tables_correct (hcl : Rega.LabelClean x64Target.toIsa)
    (host : x64Mach.Host) (hints : x64Target.toIsa.Hints) (E : Rega.Ext)
    (tables : List CallTable) (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn x64Target.toIsa hints E f tables = .ok origCode)
    (hc : (x64LayoutDirs origCode).IsInfixAt (x64Mach.prog host) k₀)
    (hu : x64Target.LabelsUnique host) (hfr : Rega.effFrame x64Target.toIsa hints E tables ≤ n)
    (hn : n + x64Frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      x64Target.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame x64Target.toIsa hints E tables + x64Frame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → x64Target.Defined host g ∧ nX ≤ n)
    (htables : x64Target.TablesOk host tables) :
    x64Target.FnSpec host f.name (Func.spec Γ f.body) n nX :=
  layoutDirs_lowerFn_tables_correct (x64LayoutHostSpec hcl) host hints E tables f Γ n nX bound
    hwf hl hc hu hfr hn hcal hex htables

/-- **Master x86-64 X4 generalized soundness theorem:** lifts `Rega.lowerFn_gen_correct`
(`.roAddr`, `.fnAddr`, `.callTable`, `.callInd`, `.stackalloc`) across `x64LayoutDirs`. -/
public theorem x64_lowerFn_layout_gen_correct (hcl : Rega.LabelClean x64Target.toIsa)
    (host : x64Mach.Host) (hints : x64Target.toIsa.Hints) (E : Rega.Ext)
    (tables : List CallTable) (ro : RoState) (f : Fn) (Γ : Env) (Ψ : CodeSpecEnv)
    (n nX indBound : Nat) (bound : Sym → Nat)
    {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn x64Target.toIsa hints E f tables = .ok origCode)
    (hc : (x64LayoutDirs origCode).IsInfixAt (x64Mach.prog host) k₀)
    (hu : x64Target.LabelsUnique host) (hfr : Rega.effFrame x64Target.toIsa hints E tables ≤ n)
    (hn : n + x64Frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      x64Target.FnSpecRo host ro g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame x64Target.toIsa hints E tables + x64Frame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → x64Target.Defined host g ∧ nX ≤ n)
    (htables : x64Target.TablesOk host tables) (hro : x64Target.RoAddrOk host ro)
    (hca : x64Target.CodeAddrOk host ro)
    (hcs : E.hasCallInd = true →
      x64Target.CodeSpecOk host ro Ψ indBound nX ∧
        Rega.effFrame x64Target.toIsa hints E tables + x64Frame.raBytes + indBound ≤ n) :
    x64Target.FnSpecGen host (some ro) (x64Mach.labelAddr host f.name)
      (Func.specRoInd ro Γ Ψ f.body) n nX :=
  layoutDirs_lowerFn_gen_correct (x64LayoutHostSpec hcl) host hints E tables ro f Γ Ψ n nX
    indBound bound hwf hl hc hu hfr hn hcal hex htables hro hca hcs

/-- **Main x86-64 X4 soundness theorem (with call tables & SLRO `.rodata`):** if `Rega.lowerFn`
emits `origCode` with `tables` and `x64LayoutDirs origCode` is placed at `k₀` in `host`, then
`host` satisfies `x64Target.FnSpecRo host ro f.name (Func.specRo ro Γ f.body) n nX`. -/
public theorem x64_lowerFn_layout_tables_ro_correct (hcl : Rega.LabelClean x64Target.toIsa)
    (host : x64Mach.Host) (hints : x64Target.toIsa.Hints) (E : Rega.Ext)
    (tables : List CallTable) (ro : RoState) (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn x64Target.toIsa hints E f tables = .ok origCode)
    (hc : (x64LayoutDirs origCode).IsInfixAt (x64Mach.prog host) k₀)
    (hu : x64Target.LabelsUnique host) (hfr : Rega.effFrame x64Target.toIsa hints E tables ≤ n)
    (hn : n + x64Frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      x64Target.FnSpecRo host ro g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame x64Target.toIsa hints E tables + x64Frame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → x64Target.Defined host g ∧ nX ≤ n)
    (htables : x64Target.TablesOk host tables) (hro : x64Target.RoAddrOk host ro) :
    x64Target.FnSpecRo host ro f.name (Func.specRo ro Γ f.body) n nX :=
  layoutDirs_lowerFn_tables_ro_correct (x64LayoutHostSpec hcl) host hints E tables ro f Γ n nX
    bound hwf hl hc hu hfr hn hcal hex htables hro

/-- **Main x86-64 X4 soundness theorem:** if `Rega.lowerFn` emits `origCode` and
`x64LayoutDirs origCode` is placed at `k₀` in `host`, then `host` satisfies
`x64Target.FnSpec host f.name (Func.spec Γ f.body) n nX`. -/
public theorem x64_lowerFn_layout_correct (hcl : Rega.LabelClean x64Target.toIsa)
    (host : x64Mach.Host) (hints : x64Target.toIsa.Hints) (E : Rega.Ext) (f : Fn)
    (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn x64Target.toIsa hints E f = .ok origCode)
    (hc : (x64LayoutDirs origCode).IsInfixAt (x64Mach.prog host) k₀)
    (hu : x64Target.LabelsUnique host) (hfr : Rega.effFrame x64Target.toIsa hints E ≤ n)
    (hn : n + x64Frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      x64Target.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame x64Target.toIsa hints E + x64Frame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → x64Target.Defined host g ∧ nX ≤ n) :
    x64Target.FnSpec host f.name (Func.spec Γ f.body) n nX :=
  layoutDirs_lowerFn_correct (x64LayoutHostSpec hcl) host hints E f Γ n nX bound
    hwf hl hc hu hfr hn hcal hex

end LeanQbe.T.Amd64
