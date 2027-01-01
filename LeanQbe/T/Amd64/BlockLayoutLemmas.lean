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

/-! # SysV x86-64 Block-Placement Layout Soundness (`Amd64/BlockLayoutLemmas`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open Std LeanQbe.T LeanQbe.T.BlockLayout Kraken.X64
open Kraken (Labels unresolvedLabel require_access NondetSupportingType AddressBound)

public theorem x64LayoutOps_law : LayoutOpsLaw x64LayoutOps where
  labelOf_mkLabel _ := rfl; eq_mkLabel_of_labelOf d _ h := by cases d <;> cases h; rfl
  jmpOf_mkJmp _ := rfl
  eq_mkJmp_of_jmpOf d _ h := by
    cases d with
    | instr i =>
      cases i with
      | regular a o op =>
        cases a <;> cases o <;> try (cases h; done)
        dsimp only [x64LayoutOps] at h; cases op <;> try (cases h; done)
        rename_i tgt; cases tgt <;> try (cases h; done)
        rename_i ce; cases ce <;> try (cases h; done)
        rename_i e1 e2; cases e1 <;> cases e2 <;> try (cases h; done)
        injection h with h; subst h; rfl
      | avx _ _ _ => cases h
    | _ => cases h
  condOf_mkCond _ _ := rfl
  eq_mkCond_of_condOf d _ _ h := by
    cases d with
    | instr i =>
      cases i with
      | regular a o op =>
        cases a <;> cases o <;> try (cases h; done)
        dsimp only [x64LayoutOps] at h; cases op <;> try (cases h; done)
        injection h with h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      | avx _ _ _ => cases h
    | _ => cases h
  labelOf_mkJmp _ := rfl; labelOf_mkCond _ _ := rfl; jmpOf_mkLabel _ := rfl; condOf_mkLabel _ := rfl
  jmpOf_mkCond _ _ := rfl; condOf_mkJmp _ := rfl; isNoFall_mkCond _ _ := rfl
  isCall_mkJmp _ := rfl; isCall_mkCond _ _ := rfl
  isNoFall_mkLabel _ := rfl; isCall_mkLabel _ := rfl
  isNoFall_of_isCall d h := by
    cases d with
    | instr i => cases i with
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

/-! ## 2. PC/Label-Independence & `Effects.All` Zipping for Pure Straightline x86-64 Ops -/

private theorem band_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

private theorem x64ConstPure_interp_eq {L1 L2 : Labels} :
    ∀ {e : ConstExpr}, x64ConstPure e = true → ∀ (p1 p2 : Std.Rco Int64),
      @ConstExpr.interp! L1 e p1 = @ConstExpr.interp! L2 e p2
  | .int64 _, _, _, _ => rfl
  | .add _ _, hp, p1, p2 => by
    obtain ⟨h1, h2⟩ := band_true hp
    dsimp only [ConstExpr.interp!]
    rw [x64ConstPure_interp_eq h1 p1 p2, x64ConstPure_interp_eq h2 p1 p2]
  | .sub _ _, hp, p1, p2 => by
    obtain ⟨h1, h2⟩ := band_true hp
    dsimp only [ConstExpr.interp!]
    rw [x64ConstPure_interp_eq h1 p1 p2, x64ConstPure_interp_eq h2 p1 p2]
  | .label _, hp, _, _ | .after_current_instruction, hp, _, _ => nomatch hp

public theorem x64AddrPure_interp_eq {L1 L2 : Labels} [AddressSize] {a : AddrExpr}
    (hp : x64AddrPure a = true) (regs : Reg64s) (p1 p2 : Std.Rco Int64) :
    @AddrExpr.interp L1 _ a regs p1 = @AddrExpr.interp L2 _ a regs p2 := by
  obtain ⟨hne, hdisp⟩ := band_true hp
  unfold AddrExpr.interp
  rw [@x64ConstPure_interp_eq L1 L2 a.disp hdisp p1 p2]
  cases hb : a.base with
  | none => rfl
  | some b =>
    cases b with
    | reg _ => rfl
    | rip => rw [hb] at hne; exact absurd hne (by decide)

private theorem x64ShiftPure_interpMasked_eq {L1 L2 : Labels} {sc : ShiftCountExpr}
    (hp : x64ShiftPure sc = true) (s : MachineData) (p1 p2 : Std.Rco Int64) (w : Width) :
    @ShiftCountExpr.interpMasked L1 sc s p1 w = @ShiftCountExpr.interpMasked L2 sc s p2 w := by
  cases sc with
  | cl => rfl
  | imm8 e =>
    dsimp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp]
    rw [@x64ConstPure_interp_eq L1 L2 e hp p1 p2]

private theorem require_access_zip
    (req : Std.Rco AddressBound → (Unit → Effects) → Effects)
    (hreq : ∀ span k P, (req span k).All P ↔ (k ()).All P)
    (addr bytes : BitVec 64) {k1 k2 k3 : Unit → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (require_access req addr bytes k1).All P1)
    (h2 : (require_access req addr bytes k2).All P2)
    (hk : (k1 ()).All P1 → (k2 ()).All P2 → (k3 ()).All P3) :
    (require_access req addr bytes k3).All P3 := by
  unfold require_access at h1 h2 ⊢
  by_cases hcond : (addr.toFin.castSucc : Nat) + bytes.toNat ≤ 2 ^ 64 <;>
    (simp only [hcond, ↓reduceDIte, hreq] at h1 h2 ⊢; exact hk h1 h2)

private theorem load_zip {s : MachineData} {addr : BitVec 64} {w : Width}
    {r1 r2 r3 : w.type → MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (s.load addr w r1).All P1) (h2 : (s.load addr w r2).All P2)
    (hr : ∀ v s', (r1 v s').All P1 → (r2 v s').All P2 → (r3 v s').All P3) :
    (s.load addr w r3).All P3 := by
  unfold MachineData.load MachineData.loadBytes Kraken.Effects.loadBytes at h1 h2 ⊢
  refine require_access_zip Kraken.Effects.require_read_access (fun _ _ _ => Iff.rfl) addr _ h1 h2
    ?_
  cases Mem.loadBytes s.dmem addr w.bytes with
  | none => intro hn _; exact False.elim hn
  | some bs => exact hr (.ofBytes _ bs) s

private theorem store_zip {s : MachineData} {addr : BitVec 64} {w : Width} {v : w.type}
    {r1 r2 r3 : MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (s.store addr v r1).All P1) (h2 : (s.store addr v r2).All P2)
    (hr : ∀ s', (r1 s').All P1 → (r2 s').All P2 → (r3 s').All P3) :
    (s.store addr v r3).All P3 := by
  unfold MachineData.store MachineData.storeBytes Kraken.Effects.storeBytes at h1 h2 ⊢
  refine require_access_zip Kraken.Effects.require_write_access (fun _ _ _ => Iff.rfl) addr _ h1 h2
    ?_
  cases Mem.loadBytes s.dmem addr (v.toBytes w.bytes).length with
  | none => intro hn _; exact False.elim hn
  | some _ => exact hr _

private theorem rmw_zip {s : MachineData} {addr : BitVec 64} {w : Width}
    {op : w.type → Option w.type}
    {r1 r2 r3 : w.type → MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (s.rmw addr w op r1).All P1) (h2 : (s.rmw addr w op r2).All P2)
    (hr : ∀ v s', (r1 v s').All P1 → (r2 v s').All P2 → (r3 v s').All P3) :
    (s.rmw addr w op r3).All P3 := by
  unfold MachineData.rmw Kraken.Effects.rmw at h1 h2 ⊢
  refine require_access_zip Kraken.Effects.require_read_access (fun _ _ _ => Iff.rfl) addr _ h1 h2
    (fun ha hb =>
      require_access_zip Kraken.Effects.require_write_access (fun _ _ _ => Iff.rfl) addr _ ha hb ?_)
  intro h1' h2'
  cases hld : Mem.loadInt s.dmem addr w.bytes with
  | none => rw [hld] at h1'; exact False.elim h1'
  | some i =>
    rw [hld] at h1' h2'; dsimp only at h1' h2' ⊢
    cases hop : op (.ofInt w.bits i) with
    | none => rw [hop] at h1' h2'; exact hr (.ofInt w.bits i) s h1' h2'
    | some _ => rw [hop] at h1' h2'; exact hr (.ofInt w.bits i) _ h1' h2'

private theorem loadAvx_zip {s : MachineData} {addr : BitVec 64} {w : AvxWidth} {ca : Bool}
    {r1 r2 r3 : w.type → MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (s.loadAvx addr w r1 ca).All P1) (h2 : (s.loadAvx addr w r2 ca).All P2)
    (hr : ∀ v s', (r1 v s').All P1 → (r2 v s').All P2 → (r3 v s').All P3) :
    (s.loadAvx addr w r3 ca).All P3 := by
  unfold MachineData.loadAvx MachineData.loadBytes Kraken.Effects.loadBytes at h1 h2 ⊢
  by_cases hca : (ca && !isAligned w.bytes addr) = true
  · simp [hca, Kraken.Effects.All] at h1
  · simp only [Bool.eq_false_iff.mpr hca, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    refine require_access_zip Kraken.Effects.require_read_access (fun _ _ _ => Iff.rfl) addr _ h1 h2
      ?_
    cases Mem.loadBytes s.dmem addr w.bytes with
    | none => intro hn _; exact False.elim hn
    | some bs => exact hr (.ofBytes _ bs) s

private theorem storeAvx_zip {s : MachineData} {addr : BitVec 64} {w : AvxWidth} {v : w.type}
    {ca : Bool} {r1 r2 r3 : MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (s.storeAvx addr v r1 ca).All P1) (h2 : (s.storeAvx addr v r2 ca).All P2)
    (hr : ∀ s', (r1 s').All P1 → (r2 s').All P2 → (r3 s').All P3) :
    (s.storeAvx addr v r3 ca).All P3 := by
  unfold MachineData.storeAvx MachineData.storeBytes Kraken.Effects.storeBytes at h1 h2 ⊢
  by_cases hca : (ca && !isAligned w.bytes addr) = true
  · simp [hca, Kraken.Effects.All] at h1
  · simp only [Bool.eq_false_iff.mpr hca, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    refine require_access_zip Kraken.Effects.require_write_access (fun _ _ _ => Iff.rfl) addr _
      h1 h2 ?_
    cases Mem.loadBytes s.dmem addr (v.toBytes w.bytes).length with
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
  | reg _ => exact hr _ s h1 h2
  | mem a =>
    dsimp only [RegOrMem.interp] at h1 h2 ⊢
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
    dsimp only [Operand.interp] at h1 h2 ⊢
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
  | reg _ => exact hr _ h1 h2
  | mem a =>
    dsimp only [MachineData.set] at h1 h2 ⊢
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
  | avx _ => exact hr _ s h1 h2
  | mem a =>
    dsimp only [AvxRegOrMem.interp] at h1 h2 ⊢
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
  | avx _ => exact hr _ h1 h2
  | mem a =>
    dsimp only [MachineData.setAvx] at h1 h2 ⊢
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
  | avx _ => exact hr _ h1 h2
  | mem a =>
    dsimp only [MachineData.setAvxLegacy] at h1 h2 ⊢
    rw [@x64AddrPure_interp_eq L1 L3 _ a hp s.regs p1 p3] at h1
    rw [@x64AddrPure_interp_eq L2 L3 _ a hp s.regs p2 p3] at h2
    exact storeAvx_zip h1 h2 hr

private theorem undef_zip {α : Type} [NondetSupportingType α]
    {k1 k2 k3 : α → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (Kraken.Effects.undefined k1).All P1) (h2 : (Kraken.Effects.undefined k2).All P2)
    (hk : ∀ v, (k1 v).All P1 → (k2 v).All P2 → (k3 v).All P3) :
    (Kraken.Effects.undefined k3).All P3 :=
  fun v => hk v (h1 v) (h2 v)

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
  | succ _ ih => exact hstep s _ _ _ P1 P2 P3 h1 h2 (fun _ h1' h2' => ih h1' h2')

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

private theorem shift1_zip {w : Width} {L1 L2 L3 : Labels} [AddressSize] {d : Dst w}
    (hd : x64RmPure d = true) (cnt : Nat) {f1 : MachineData} {f2 : Bool → MachineData}
    {v : w.type} {p1 p2 p3 : Std.Rco Int64}
    {n1 n2 n3 : MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (if cnt == 1 then @MachineData.set w L1 _ f1 d v p1 n1
           else Kraken.Effects.undefined fun b => @MachineData.set w L1 _ (f2 b) d v p1 n1).All P1)
    (h2 : (if cnt == 1 then @MachineData.set w L2 _ f1 d v p2 n2
           else Kraken.Effects.undefined fun b => @MachineData.set w L2 _ (f2 b) d v p2 n2).All P2)
    (hn : ∀ s', (n1 s').All P1 → (n2 s').All P2 → (n3 s').All P3) :
    (if cnt == 1 then @MachineData.set w L3 _ f1 d v p3 n3
     else Kraken.Effects.undefined fun b => @MachineData.set w L3 _ (f2 b) d v p3 n3).All P3 := by
  by_cases h1c : (cnt == 1) = true
  · simp only [h1c, ↓reduceIte] at h1 h2 ⊢; exact set_zip hd h1 h2 hn
  · simp only [Bool.eq_false_iff.mpr h1c, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    exact undef_zip h1 h2 fun _ ha hb => set_zip hd ha hb hn

private theorem divErr_undef_zip {α : Type} [NondetSupportingType α]
    {c : Bool} {f : α → MachineData}
    {n1 n2 n3 : MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (if c then .divide_error else Kraken.Effects.undefined fun st => n1 (f st)).All P1)
    (h2 : (if c then .divide_error else Kraken.Effects.undefined fun st => n2 (f st)).All P2)
    (hn : ∀ s', (n1 s').All P1 → (n2 s').All P2 → (n3 s').All P3) :
    (if c then .divide_error else Kraken.Effects.undefined fun st => n3 (f st)).All P3 := by
  cases c
  · exact undef_zip h1 h2 fun _ ha hb => hn _ ha hb
  · exact False.elim h1

public theorem x64OpStraightPure_zip {w : Width} {L1 L2 L3 : Labels} [AddressSize]
    {op : Operation w} (hp : x64OpStraightPure op = true)
    (s : MachineData) (p1 p2 p3 : Std.Rco Int64)
    {n1 n2 n3 : MachineData → Effects}
    {j1 j2 j3 : Int64 → MachineData → Effects}
    {P1 P2 P3 : MachineState → Prop}
    (h1 : (@Operation.interp L1 _ w op p1 s n1 j1).All P1)
    (h2 : (@Operation.interp L2 _ w op p2 s n2 j2).All P2)
    (hn : ∀ s', (n1 s').All P1 → (n2 s').All P2 → (n3 s').All P3) :
    (@Operation.interp L3 _ w op p3 s n3 j3).All P3 := by
  cases op <;> try dsimp only [Operation.interp] at h1 h2 ⊢
  case jcc | jmp | call | ret => cases hp
  case mov =>
    obtain ⟨hd, hs⟩ := band_true hp
    exact opd_zip hs h1 h2 fun _ _ h1' h2' => set_zip hd h1' h2' hn
  case movsx | movzx =>
    obtain ⟨hd, hs⟩ := band_true hp
    exact rm_zip hs h1 h2 fun _ _ h1' h2' => set_zip hd h1' h2' hn
  case cmovcc | adcx | adox | mulx | popcnt | shlx | shrx | sarx =>
    exact rm_zip hp h1 h2 fun _ _ h1' h2' => hn _ h1' h2'
  case setcc => exact set_zip hp h1 h2 hn
  case lea a =>
    rw [@x64AddrPure_interp_eq L1 L3 _ a hp s.regs p1 p3] at h1
    rw [@x64AddrPure_interp_eq L2 L3 _ a hp s.regs p2 p3] at h2
    exact hn _ h1 h2
  case push => exact opd_zip hp h1 h2 fun _ _ h1' h2' => store_zip h1' h2' hn
  case pop => exact load_zip h1 h2 fun _ _ h1' h2' => set_zip hp h1' h2' hn
  case movs rep =>
    cases rep
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      exact load_zip h1 h2 fun _ _ h1' h2' => store_zip h1' h2' fun _ => hn _
    · simp only [↓reduceIte] at h1 h2 ⊢
      exact repString_zip h1 h2 (fun _ _ _ _ _ _ _ ha hb hr =>
        load_zip ha hb fun _ _ ha' hb' => store_zip ha' hb' fun _ => hr _) hn
  case stos rep =>
    cases rep
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      exact store_zip h1 h2 fun _ => hn _
    · simp only [↓reduceIte] at h1 h2 ⊢
      exact repString_zip h1 h2 (fun _ _ _ _ _ _ _ ha hb hr => store_zip ha hb fun _ => hr _) hn
  case add | adc | sub | sbb =>
    obtain ⟨hd, hs⟩ := band_true hp
    exact opd_zip hs h1 h2 fun _ _ h1' h2' =>
      rm_zip hd h1' h2' fun _ _ h1'' h2'' => set_zip hd h1'' h2'' hn
  case cmp =>
    obtain ⟨hd, hs⟩ := band_true hp
    exact rm_zip hd h1 h2 fun _ _ h1' h2' =>
      opd_zip hs h1' h2' fun _ _ h1'' h2'' => hn _ h1'' h2''
  case inc | dec | neg | not => exact rm_zip hp h1 h2 fun _ _ h1' h2' => set_zip hp h1' h2' hn
  case xchg dst _ =>
    cases dst with
    | reg _ => exact hn _ h1 h2
    | mem m =>
      dsimp only at h1 h2 ⊢
      rw [@x64AddrPure_interp_eq L1 L3 _ m hp s.regs p1 p3] at h1
      rw [@x64AddrPure_interp_eq L2 L3 _ m hp s.regs p2 p3] at h2
      exact rmw_zip h1 h2 fun _ _ ha hb => hn _ ha hb
  case mul | imul1 =>
    exact rm_zip hp h1 h2 fun _ _ h1' h2' =>
      undef_zip h1' h2' fun _ h1' h2' => undef_zip h1' h2' fun _ h1' h2' =>
      undef_zip h1' h2' fun _ h1' h2' => undef_zip h1' h2' fun _ h1' h2' => hn _ h1' h2'
  case imul dst? _ _ =>
    dsimp only [x64OpStraightPure] at hp; simp only [Bool.and_eq_true] at hp
    cases dst? <;> dsimp only at h1 h2 ⊢
    · exact rm_zip hp.1.2 h1 h2 fun _ _ h1' h2' => opd_zip hp.2 h1' h2' fun _ _ h1'' h2'' =>
        set_zip hp.1.2 h1'' h2'' fun _ ha hb =>
          undef_zip ha hb fun _ ha hb => undef_zip ha hb fun _ ha hb =>
          undef_zip ha hb fun _ ha hb => undef_zip ha hb fun _ ha hb => hn _ ha hb
    · exact rm_zip hp.1.2 h1 h2 fun _ _ h1' h2' => opd_zip hp.2 h1' h2' fun _ _ h1'' h2'' =>
        set_zip hp.1.1 h1'' h2'' fun _ ha hb =>
          undef_zip ha hb fun _ ha hb => undef_zip ha hb fun _ ha hb =>
          undef_zip ha hb fun _ ha hb => undef_zip ha hb fun _ ha hb => hn _ ha hb
  case div | idiv =>
    exact rm_zip hp h1 h2 fun _ _ h1' h2' => by cases w <;> exact divErr_undef_zip h1' h2' hn
  case cwd => exact hn _ h1 h2
  case test =>
    obtain ⟨ha, hb⟩ := band_true hp
    exact rm_zip ha h1 h2 fun _ _ h1' h2' =>
      opd_zip hb h1' h2' fun _ _ h1'' h2'' => undef_zip h1'' h2'' fun _ => hn _
  case and | or | xor =>
    obtain ⟨hd, hs⟩ := band_true hp
    exact rm_zip hd h1 h2 fun _ _ h1' h2' =>
      opd_zip hs h1' h2' fun _ _ h1'' h2'' => undef_zip h1'' h2'' fun _ ha hb => set_zip hd ha hb hn
  case shl d sc | shr d sc =>
    obtain ⟨hd, hsc⟩ := band_true hp
    exact rm_zip hd h1 h2 fun _ s1 h1' h2' => by
      rw [@x64ShiftPure_interpMasked_eq L1 L3 sc hsc s1 p1 p3 w] at h1'
      rw [@x64ShiftPure_interpMasked_eq L2 L3 sc hsc s1 p2 p3 w] at h2'
      generalize @ShiftCountExpr.interpMasked L3 sc s1 p3 w = cnt at h1' h2' ⊢
      by_cases h0 : (cnt == 0) = true
      · simp only [h0, ↓reduceIte] at h1' h2' ⊢; exact set_zip hd h1' h2' hn
      · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
        refine undef_zip h1' h2' fun _ h1' h2' => ?_
        by_cases hlt : cnt < w.bits <;> simp only [hlt, ↓reduceIte] at h1' h2' ⊢
        · exact shift1_zip hd cnt h1' h2' hn
        · exact undef_zip h1' h2' fun _ ha hb => shift1_zip hd cnt ha hb hn
  case sar d sc =>
    obtain ⟨hd, hsc⟩ := band_true hp
    exact rm_zip hd h1 h2 fun _ s1 h1' h2' => by
      rw [@x64ShiftPure_interpMasked_eq L1 L3 sc hsc s1 p1 p3 w] at h1'
      rw [@x64ShiftPure_interpMasked_eq L2 L3 sc hsc s1 p2 p3 w] at h2'
      generalize @ShiftCountExpr.interpMasked L3 sc s1 p3 w = cnt at h1' h2' ⊢
      by_cases h0 : (cnt == 0) = true
      · simp only [h0, ↓reduceIte] at h1' h2' ⊢; exact set_zip hd h1' h2' hn
      · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
        exact undef_zip h1' h2' fun _ ha hb => shift1_zip hd cnt ha hb hn
  case shld d _ sc | shrd d _ sc =>
    obtain ⟨hd, hsc⟩ := band_true hp
    exact rm_zip hd h1 h2 fun _ s1 h1' h2' => by
      dsimp only [Reg.interp] at h1' h2' ⊢
      rw [@x64ShiftPure_interpMasked_eq L1 L3 sc hsc s1 p1 p3 w] at h1'
      rw [@x64ShiftPure_interpMasked_eq L2 L3 sc hsc s1 p2 p3 w] at h2'
      generalize @ShiftCountExpr.interpMasked L3 sc s1 p3 w = cnt at h1' h2' ⊢
      by_cases h0 : (cnt == 0) = true
      · simp only [h0, ↓reduceIte] at h1' h2' ⊢; exact set_zip hd h1' h2' hn
      · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
        by_cases hgt : cnt > w.bits <;> simp only [hgt, ↓reduceIte] at h1' h2' ⊢
        · exact fun st v => set_zip hd (h1' st v) (h2' st v) hn
        · exact undef_zip h1' h2' fun _ ha hb => shift1_zip hd cnt ha hb hn
  case rol d sc | ror d sc | rcl d sc | rcr d sc =>
    obtain ⟨hd, hsc⟩ := band_true hp
    exact rm_zip hd h1 h2 fun _ s1 h1' h2' => by
      rw [@x64ShiftPure_interpMasked_eq L1 L3 sc hsc s1 p1 p3 w] at h1'
      rw [@x64ShiftPure_interpMasked_eq L2 L3 sc hsc s1 p2 p3 w] at h2'
      generalize @ShiftCountExpr.interpMasked L3 sc s1 p3 w = cnt at h1' h2' ⊢
      by_cases h0 : (cnt == 0) = true
      · simp only [h0, ↓reduceIte] at h1' h2' ⊢; exact set_zip hd h1' h2' hn
      · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
        exact shift1_zip hd cnt h1' h2' hn
  case bswap =>
    cases w <;> dsimp only at h1 h2 ⊢
    · exact fun v => hn _ (h1 v) (h2 v)
    · exact fun v => hn _ (h1 v) (h2 v)
    · exact hn _ h1 h2
    · exact hn _ h1 h2
  case cld | std | nop | prefetch => exact hn _ h1 h2
  case movbe | cbw | bsf | bt | bts | btr | andn | bextr | blsi | blsmsk | blsr | bzhi
    | pdep | pext | jrcxz | loop => cases hp
  case lzcnt | tzcnt | bsr =>
    exact rm_zip hp h1 h2 fun _ _ h1' h2' => undef_zip h1' h2' fun _ => hn _
  case btc dst src =>
    obtain ⟨hd, hs⟩ := band_true hp
    dsimp only [MachineData.bitTest] at h1 h2 ⊢
    refine opd_zip hs h1 h2 fun _ s1 h1' h2' => ?_
    cases dst with
    | reg _ =>
      exact undef_zip h1' h2' fun _ ha hb => hn _ ha hb
    | mem a =>
      cases src with
      | regOrMem rm =>
        cases rm with
        | reg _ =>
          dsimp only at h1' h2' ⊢
          rw [@x64AddrPure_interp_eq L1 L3 _ a hd s1.regs p1 p3] at h1'
          rw [@x64AddrPure_interp_eq L2 L3 _ a hd s1.regs p2 p3] at h2'
          exact load_zip h1' h2' fun _ _ h1'' h2'' =>
            store_zip h1'' h2'' fun _ h1''' h2''' => undef_zip h1''' h2''' fun _ => hn _
        | mem _ =>
          dsimp only at h1' h2' ⊢
          rw [@x64AddrPure_interp_eq L1 L3 _ a hd s1.regs p1 p3] at h1'
          rw [@x64AddrPure_interp_eq L2 L3 _ a hd s1.regs p2 p3] at h2'
          exact load_zip h1' h2' fun _ _ h1'' h2'' =>
            store_zip h1'' h2'' fun _ h1''' h2''' => undef_zip h1''' h2''' fun _ => hn _
      | imm _ =>
        dsimp only at h1' h2' ⊢
        rw [@x64AddrPure_interp_eq L1 L3 _ a hd s1.regs p1 p3] at h1'
        rw [@x64AddrPure_interp_eq L2 L3 _ a hd s1.regs p2 p3] at h2'
        exact load_zip h1' h2' fun _ _ h1'' h2'' =>
          store_zip h1'' h2'' fun _ h1''' h2''' => undef_zip h1''' h2''' fun _ => hn _
  case rorx _ _ imm =>
    obtain ⟨hrm, himm⟩ := band_true hp
    exact rm_zip hrm h1 h2 fun _ _ h1' h2' => by
      rw [@x64ConstPure_interp_eq L1 L3 imm himm p1 p3] at h1'
      rw [@x64ConstPure_interp_eq L2 L3 imm himm p2 p3] at h2'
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
  | avx _ => exact hr _ _ h1 h2
  | mem a =>
    dsimp only [AvxRegOrMem.interp64] at h1 h2 ⊢
    rw [@x64AddrPure_interp_eq L1 L3 _ a hp s.regs p1 p3] at h1
    rw [@x64AddrPure_interp_eq L2 L3 _ a hp s.regs p2 p3] at h2
    exact load_zip h1 h2 hr

public theorem x64AvxOpPure_zip {w : AvxWidth} {L1 L2 L3 : Labels} [AddressSize]
    {op : AvxOperation w} (hp : x64AvxOpPure op = true)
    (s : MachineData) (p1 p2 p3 : Std.Rco Int64)
    {n1 n2 n3 : MachineData → Effects}
    {P1 P2 P3 : MachineState → Prop}
    (h1 : (@AvxOperation.interp L1 _ w op p1 s n1).All P1)
    (h2 : (@AvxOperation.interp L2 _ w op p2 s n2).All P2)
    (hn : ∀ s', (n1 s').All P1 → (n2 s').All P2 → (n3 s').All P3) :
    (@AvxOperation.interp L3 _ w op p3 s n3).All P3 := by
  cases op <;> try dsimp only [AvxOperation.interp] at h1 h2 ⊢
  case movups | movaps | movdqu | movdqa =>
    obtain ⟨hd, hs⟩ := band_true hp
    exact avxRm_zip hs h1 h2 fun _ _ h1' h2' => setAvxLegacy_zip hd h1' h2' hn
  case vmovups | vmovaps | vmovdqu | vmovdqa | vmovdqu32 | vmovdqa32 | vmovupd =>
    obtain ⟨hd, hs⟩ := band_true hp
    exact avxRm_zip hs h1 h2 fun _ _ h1' h2' => setAvx_zip hd h1' h2' hn
  case subps | addps | padd | pshufb | sha256rnds2 | sha256msg1 | sha256msg2 =>
    obtain ⟨hd, hs⟩ := band_true hp
    exact avxRm_zip hs h1 h2 fun _ _ h1' h2' =>
      avxRm_zip hd h1' h2' fun _ _ h1'' h2'' => setAvxLegacy_zip hd h1'' h2'' hn
  case pshufd _ _ imm =>
    dsimp only [x64AvxOpPure] at hp; simp only [Bool.and_eq_true] at hp
    exact avxRm_zip hp.1.2 h1 h2 fun _ _ h1' h2' => by
      rw [@x64ConstPure_interp_eq L1 L3 imm hp.2 p1 p3] at h1'
      rw [@x64ConstPure_interp_eq L2 L3 imm hp.2 p2 p3] at h2'
      exact setAvxLegacy_zip hp.1.1 h1' h2' hn
  case palignr _ _ imm | pblendw _ _ imm =>
    dsimp only [x64AvxOpPure] at hp; simp only [Bool.and_eq_true] at hp
    exact avxRm_zip hp.1.2 h1 h2 fun _ _ h1' h2' =>
      avxRm_zip hp.1.1 h1' h2' fun _ _ h1'' h2'' => by
        rw [@x64ConstPure_interp_eq L1 L3 imm hp.2 p1 p3] at h1''
        rw [@x64ConstPure_interp_eq L2 L3 imm hp.2 p2 p3] at h2''
        exact setAvxLegacy_zip hp.1.1 h1'' h2'' hn
  case vpror _ _ _ imm =>
    dsimp only [x64AvxOpPure] at hp; simp only [Bool.and_eq_true] at hp
    exact avxRm_zip hp.1.2 h1 h2 fun _ _ h1' h2' => by
      rw [@x64ConstPure_interp_eq L1 L3 imm hp.2 p1 p3] at h1'
      rw [@x64ConstPure_interp_eq L2 L3 imm hp.2 p2 p3] at h2'
      exact setAvx_zip hp.1.1 h1' h2' hn
  case vpsll _ _ _ sc | vpsrl _ _ _ sc =>
    dsimp only [x64AvxOpPure] at hp; simp only [Bool.and_eq_true] at hp
    cases sc with
    | regOrMem rm =>
      dsimp only [AvxShiftCount.interp] at h1 h2 ⊢
      exact avxRm_zip hp.2 h1 h2 fun _ _ h1' h2' =>
        avxRm_zip hp.1.2 h1' h2' fun _ _ h1'' h2'' => setAvx_zip hp.1.1 h1'' h2'' hn
    | imm8 imm =>
      dsimp only [AvxShiftCount.interp] at h1 h2 ⊢
      rw [@x64ConstPure_interp_eq L1 L3 imm hp.2 p1 p3] at h1
      rw [@x64ConstPure_interp_eq L2 L3 imm hp.2 p2 p3] at h2
      exact avxRm_zip hp.1.2 h1 h2 fun _ _ h1' h2' => setAvx_zip hp.1.1 h1' h2' hn
  case vmovIn | vcvtsi2sd => exact rm_zip hp h1 h2 fun _ _ => hn _
  case vmovOut => exact set_zip hp h1 h2 hn
  case vmovq | vzeroupper => exact hn _ h1 h2
  case vpadd | vpcmpeq | vpshufb | vpand | vpxor =>
    dsimp only [x64AvxOpPure] at hp; simp only [Bool.and_eq_true] at hp
    exact avxRm_zip hp.2 h1 h2 fun _ _ h1' h2' =>
      avxRm_zip hp.1.2 h1' h2' fun _ _ h1'' h2'' => setAvx_zip hp.1.1 h1'' h2'' hn
  case vpermi2 =>
    dsimp only [x64AvxOpPure] at hp; simp only [Bool.and_eq_true] at hp
    exact avxRm_zip hp.2 h1 h2 fun _ _ h1' h2' =>
      avxRm_zip hp.1.2 h1' h2' fun _ _ h1'' h2'' =>
        avxRm_zip hp.1.1 h1'' h2'' fun _ _ h1''' h2''' => setAvx_zip hp.1.1 h1''' h2''' hn
  case vshufps _ _ _ imm | vinserti64x4 _ _ _ imm =>
    dsimp only [x64AvxOpPure] at hp; simp only [Bool.and_eq_true] at hp
    exact avxRm_zip hp.1.2 h1 h2 fun _ _ h1' h2' =>
      avxRm_zip hp.1.1.2 h1' h2' fun _ _ h1'' h2'' => by
        rw [@x64ConstPure_interp_eq L1 L3 imm hp.2 p1 p3] at h1''
        rw [@x64ConstPure_interp_eq L2 L3 imm hp.2 p2 p3] at h2''
        exact setAvx_zip hp.1.1.1 h1'' h2'' hn
  case vpternlog _ _ _ _ imm =>
    dsimp only [x64AvxOpPure] at hp; simp only [Bool.and_eq_true] at hp
    exact avxRm_zip hp.1.2 h1 h2 fun _ _ h1' h2' =>
      avxRm_zip hp.1.1.2 h1' h2' fun _ _ h1'' h2'' =>
        avxRm_zip hp.1.1.1 h1'' h2'' fun _ _ h1''' h2''' => by
          rw [@x64ConstPure_interp_eq L1 L3 imm hp.2 p1 p3] at h1'''
          rw [@x64ConstPure_interp_eq L2 L3 imm hp.2 p2 p3] at h2'''
          exact setAvx_zip hp.1.1.1 h1''' h2''' hn
  case vaddsd | vsubsd | vmulsd | vdivsd | vsqrtsd | vfmadd231sd | vucomisd
    | vcvttsd2si | vbroadcastsd => exact avxRm64_zip hp h1 h2 fun _ _ => hn _
  case vaddpd | vsubpd | vmulpd | vfmadd231pd
    | vunpcklpd | vunpckhpd | vpandq | vpxorq => exact avxRm_zip hp h1 h2 fun _ _ => hn _
  case vcvtps2pd =>
    cases w with
    | W128 => exact avxRm64_zip hp h1 h2 fun _ _ => hn _
    | W256 | W512 => exact avxRm_zip hp h1 h2 fun _ _ => hn _
  case vinsertf128 _ _ _ imm | vinsertf64x4 _ _ _ imm =>
    obtain ⟨hrm, himm⟩ := band_true hp
    exact avxRm_zip hrm h1 h2 fun _ _ h1' h2' => by
      rw [@x64ConstPure_interp_eq L1 L3 imm himm p1 p3] at h1'
      rw [@x64ConstPure_interp_eq L2 L3 imm himm p2 p3] at h2'
      exact hn _ h1' h2'
  case vextractf128 _ _ imm | vextractf64x4 _ _ imm =>
    obtain ⟨hd, himm⟩ := band_true hp
    rw [@x64ConstPure_interp_eq L1 L3 imm himm p1 p3] at h1
    rw [@x64ConstPure_interp_eq L2 L3 imm himm p2 p3] at h2
    exact setAvx_zip hd h1 h2 hn
  case movToAvx | movFromAvx | pcmpeq | pand | pandn | por | pxor | psll | psrl | punpckl
    | punpckh | vperm | vpandn | vpor | vpunpckl | vpunpckh | vperm2i128 | pclmulqdq
    | vpclmulqdq => cases hp

/-! ## 3. Base Step Helpers & Shared `CodeHostSimEnv` Instantiation -/

private theorem x64_label_addr_succ (h : Host) (j : Nat) (l : Sym)
    (hj : (x64Mach.prog h)[j]? = some (.label l)) :
    x64Mach.addrOf h (j + 1) = x64Mach.addrOf h j := by
  letI := h
  have hs := Host.addrOf_succ (k := j) hj
  have hsz0 : Host.layout.size j = 0 := by dsimp only [Kraken.Layout.size]; rw [hj]
  rw [hsz0] at hs
  simpa using hs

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

private theorem x64_jcc_step_eventually (h : Host) {idx : Nat} {cc : CondCode} {l : Sym}
    (hget : h.prog[idx]? = some (x64MkCond cc l))
    {s : MachineData} {post : MachineState → Prop}
    (ht : cc.interp s.status = true → Eventually (x64Mach.step h) post ⟨s, x64Mach.labelAddr h l⟩)
    (hf : cc.interp s.status = false →
      Eventually (x64Mach.step h) post ⟨s, x64Mach.addrOf h (idx + 1)⟩) :
    Eventually (x64Mach.step h) post ⟨s, x64Mach.addrOf h idx⟩ := by
  letI := h
  have hinf : [x64MkCond cc l].IsInfixAt Host.prog idx :=
    List.isInfixAt_iff_getElem?.mpr fun i hi => by
      cases i with | zero => simpa using hget | succ _ => simp at hi
  refine eventually_bind (Host.eventually_of_interp (d := x64MkCond cc l) (p := []) hinf
      (post := fun st =>
        st = ⟨s, if cc.interp s.status then Labels.label! l else Host.addrOf (idx + 1)⟩) ?_)
    (fun st hst => by
      rw [hst]
      cases hcc : cc.interp s.status
      · simpa using hf hcc
      · simpa [x64Mach, hostLabel] using ht hcc)
  dsimp only [x64MkCond, Directive.interp, Instr.interp, Operation.interp]
  cases cc.interp s.status <;> rfl

private theorem mem_storeInt_diff_byte3 (dmem : Mem 64) (addr : BitVec 64)
    {v1 v2 : BitVec 64} (hne3 : (Int.toBytes 8 v1.toInt)[3]? ≠ (Int.toBytes 8 v2.toInt)[3]?) :
    Mem.storeInt dmem addr 8 v1.toInt ≠ Mem.storeInt dmem addr 8 v2.toInt := fun heq => by
  have hget := congrArg (fun m : Mem 64 => m[addr + BitVec.ofNat 64 3]?) heq
  simp only [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.union_eq,
    ExtHashMap.getElem?_union] at hget
  have hAt (v : BitVec 64) : ((Int.toBytes 8 v.toInt).At addr)[addr + BitVec.ofNat 64 3]? =
      some ((Int.toBytes 8 v.toInt)[3]'(by rw [Int.toBytes_length]; decide)) := by
    rw [← ExtHashMap.get?_eq_getElem?, get?_At_idx _ _ 3 (by decide)
      (by rw [Int.toBytes_length]; decide),
      List.getElem?_eq_getElem (by rw [Int.toBytes_length]; decide)]
  rw [hAt v1, hAt v2, Option.some_or, Option.some_or] at hget
  rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; decide),
      List.getElem?_eq_getElem (by rw [Int.toBytes_length]; decide)] at hne3
  exact hne3 hget

private theorem byte3_ne_of_dual_start {i : Nat} (hi : i < 2 ^ 30 + 2) :
    (Int.toBytes 8 ((0x10000000 : Int64) + Int64.ofNat (i + 1)).toBitVec.toInt)[3]? ≠
    (Int.toBytes 8 ((0x90000000 : Int64) + Int64.ofNat (i + 1)).toBitVec.toInt)[3]? := fun heq => by
  have hmi : (Int64.ofNat (i + 1)).toBitVec.toNat = i + 1 := int64_ofNat_toNat (by omega)
  have htoInt (s : Int64) (k : Nat) (hk : s.toBitVec.toNat = k) (hfit : k < 2 ^ 32) :
      (s + Int64.ofNat (i + 1)).toBitVec.toInt = (k + (i + 1) : Int) := by
    have hbv : (s + Int64.ofNat (i + 1)).toBitVec.toNat = k + (i + 1) := by
      rw [Int64.toBitVec_add, BitVec.toNat_add, hk, hmi]; omega
    rw [BitVec.toInt, hbv]; omega
  rw [htoInt 0x10000000 0x10000000 rfl (by decide),
      htoInt 0x90000000 0x90000000 rfl (by decide)] at heq
  simp only [Int.toBytes, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at heq
  have hnat := congrArg UInt8.toNat heq
  have hbyte (k : Nat) : (UInt8.ofNat (((k : Int) / 256 / 256 / 256) % 256).toNat).toNat =
      (k / 16777216) % 256 := by
    rw [show (((k : Int) / 256 / 256 / 256) % 256).toNat = (k / 16777216) % 256 from by omega]
    simp
  change (UInt8.ofNat ((((0x10000000 + (i + 1) : Nat) : Int) / 256 / 256 / 256) %
      256).toNat).toNat =
    (UInt8.ofNat ((((0x90000000 + (i + 1) : Nat) : Int) / 256 / 256 / 256) % 256).toNat).toNat
    at hnat
  rw [hbyte, hbyte] at hnat; omega

@[expose] public def x64InsStraight : Instr → Bool
  | .avx _ _ aop => x64AvxOpPure aop
  | .regular _ _ rop => x64OpStraightPure rop

@[expose] public def x64BrCondEval (s : MachineData) (cc : CondCode) : Bool :=
  cc.interp s.status

@[expose] public def x64CalInv (s1 s2 : MachineData) : Prop :=
  s1.dmem = s2.dmem

public theorem x64SimEnv :
    CodeHostSimEnv x64LayoutOps x64CodeSem x64InsStraight x64BrCondEval x64CalInv where
  reloc_is_instr d hr hnl := by
    cases d with
    | instr ins => exact ⟨ins, rfl⟩
    | label l => exact absurd rfl (hnl l)
    | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => cases hr
  mkState_eq _ _ := rfl
  pad_interp_false e _ _ _ _ _ h := by
    letI : Labels := Kraken.Executable.labels e
    simp [trapPadDir, Directive.interp, ByteArray.isEmpty, ByteArray.size,
      Kraken.Effects.All] at h
  step1_nil_directives e {a} hnil {s P} htr := by
    letI : Labels := Kraken.Executable.labels e
    change (Directives.interp (e.directivesAtAddress a) s a (fun pc s' => .done ⟨s', pc⟩)).All P
      at htr
    rw [hnil] at htr; exact htr
  evalBrCond_neg s cc := x64NegCond_interp cc s.status
  step_dispatch := fun {_ _ _ _} B {_ i} hi_lt {ins} horig hrel {_ _} _ _
      {s _ _} hi1 hi2 hnext hresLbl hretFalse hcallFalse => by
    cases ins with
    | avx _ _ _ =>
      exact sim_dispatch_straight B horig hrel rfl rfl rfl rfl hi1 hi2 hnext
    | regular addr_sz op_sz rop =>
      by_cases hsp : x64OpStraightPure rop = true
      · have hnj : x64LayoutOps.jmpOf? (.instr (.regular addr_sz op_sz rop)) = none := by
          cases addr_sz <;> cases op_sz <;> first | rfl | (cases rop <;> first | rfl | cases hsp)
        have hnc : x64LayoutOps.condOf? (.instr (.regular addr_sz op_sz rop)) = none := by
          cases addr_sz <;> cases op_sz <;> first | rfl | (cases rop <;> first | rfl | cases hsp)
        have hnf : x64LayoutOps.isNoFall (.instr (.regular addr_sz op_sz rop)) = false := by
          cases rop with
          | jmp _ | jcc _ _ | call _ | ret => cases hsp
          | _ => rfl
        exact sim_dispatch_straight B horig hsp rfl hnj hnc hnf hi1 hi2 hnext
      · have hspf : x64OpStraightPure rop = false := Bool.eq_false_iff.mpr hsp
        cases addr_sz <;> cases op_sz <;> dsimp only [x64LayoutOps, x64DirRelocatable] at hrel <;>
          try (rw [hspf] at hrel; cases hrel; done)
        cases rop with
        | jmp tgt =>
          cases tgt <;> try (dsimp only at hrel; cases hrel; done)
          rename_i ce; cases ce <;> try (dsimp only at hrel; cases hrel; done)
          rename_i e1 e2; cases e1 <;> cases e2 <;> try (dsimp only at hrel; cases hrel; done)
          rename_i tgtSym
          dsimp only [x64CodeSem, Directive.interp, Instr.interp, Operation.interp,
            RelRegOrMem.interp, ConstExpr.interp!] at hi1 hi2
          simp only [Kraken.Effects.All, int64_add_sub_cancel_self,
            Int64.ofBitVec_toBitVec] at hi1 hi2
          exact sim_dispatch_jmp x64LayoutOps_law B horig (hresLbl tgtSym hi1 hi2)
        | jcc cc tgtSym =>
          dsimp only [x64CodeSem, Directive.interp, Instr.interp, Operation.interp] at hi1 hi2
          refine sim_dispatch_cond x64LayoutOps_law x64BrCondEval
            (fun s' c' => x64NegCond_interp c' s'.status) B horig (fun hcc => ?_) (fun hcc => ?_)
          · change cc.interp s.status = true at hcc
            simp only [hcc, ↓reduceIte, Kraken.Effects.All] at hi1 hi2
            exact hresLbl tgtSym hi1 hi2
          · change cc.interp s.status = false at hcc
            simp only [hcc, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at hi1 hi2
            exact hnext s hi1 hi2
        | call tgt =>
          exfalso
          cases tgt <;> try (dsimp only at hrel; cases hrel; done)
          rename_i ce; cases ce <;> try (dsimp only at hrel; cases hrel; done)
          rename_i e1 e2; cases e1 <;> cases e2 <;> try (dsimp only at hrel; cases hrel; done)
          rename_i calSym
          dsimp only [x64CodeSem, Directive.interp, Instr.interp, Operation.interp,
            RelRegOrMem.interp, ConstExpr.interp!, MachineData.store, MachineData.storeBytes,
            Kraken.Effects.storeBytes] at hi1 hi2
          simp only [int64_add_sub_cancel_self, Int64.ofBitVec_toBitVec, Int.toBytes_length,
            Kraken.Effects.All, Kraken.Effects.All_require_write_access] at hi1 hi2
          let rsp' := s.regs.get64 .rsp - Width.W64.bytesv
          cases hld : Mem.loadBytes s.dmem rsp' Width.W64.bytes with
          | none =>
            rw [show Mem.loadBytes s.dmem (s.regs.get64 .rsp - Width.W64.bytesv) Width.W64.bytes =
              none from hld] at hi1
            exact hi1
          | some _ =>
            rw [show Mem.loadBytes s.dmem (s.regs.get64 .rsp - Width.W64.bytesv) Width.W64.bytes =
              some _ from hld] at hi1 hi2
            simp only [Kraken.Effects.All, BitVec.toBytes] at hi1 hi2
            have hst : ∀ a v, Mem.storeBytes s.dmem a (Int.toBytes Width.W64.bytes v) =
                Mem.storeInt s.dmem a Width.W64.bytes v := fun _ _ => by unfold Mem.storeInt; rfl
            simp only [hst] at hi1 hi2
            refine hcallFalse calSym
              (fun a => { s with regs := s.regs.set64 .rsp rsp',
                                 dmem := Mem.storeInt s.dmem rsp' Width.W64.bytes
                                   a.toBitVec.toInt })
              (fun hinv => mem_storeInt_diff_byte3 s.dmem rsp' (byte3_ne_of_dual_start hi_lt) hinv)
              hi1 hi2
        | ret =>
          exfalso
          dsimp only [x64CodeSem, Directive.interp, Instr.interp, Operation.interp,
            MachineData.load, MachineData.loadBytes, Kraken.Effects.loadBytes] at hi1 hi2
          simp only [Kraken.Effects.All, Kraken.Effects.All_require_read_access] at hi1 hi2
          cases hld : Mem.loadBytes s.dmem (s.regs.get64 .rsp) Width.W64.bytes with
          | none => rw [hld] at hi1; exact hi1
          | some _ =>
            rw [hld] at hi1 hi2
            simp only [Kraken.Effects.All] at hi1 hi2
            exact hretFalse _ _ hi1 hi2
        | _ => dsimp only at hrel; rw [hspf] at hrel; cases hrel

private theorem x64SimBaseOps (hl : LayoutHost x64Target x64LayoutOps)
    (post : MachineState → Prop) :
    SimBaseOps x64LayoutOps x64CodeSem x64InsStraight x64BrCondEval
      (fun j s => Eventually (x64Mach.step hl.base) post ⟨s, x64Mach.addrOf hl.base (hl.k0 + j)⟩)
      (fun l s => Eventually (x64Mach.step hl.base) post ⟨s, x64Mach.labelAddr hl.base l⟩)
      hl.origCode hl.mapIdx where
  hp2 := hl.hp2
  hp3 := hl.hp3
  hp4 := hl.hp4
  reaches := fun {_ _} hr {_} hcont => reaches_base_of hl (fun _ => rfl) x64_label_addr_succ
    (fun {_ _} hget {_ _} hc => x64_jmp_step_eventually hl.base hget hc) hr hcont
  jmpBase := fun {_ _} hnew {_} hcont =>
    x64_jmp_step_eventually hl.base (base_getElem?_of_newCode hl hnew) hcont
  condBase := fun {j _ _} hnew {_} ht hf =>
    x64_jcc_step_eventually hl.base (base_getElem?_of_newCode hl hnew) ht fun hfb => by
      rw [show hl.k0 + j + 1 = hl.k0 + (j + 1) from by omega]
      exact hf hfb
  lblIff := fun {_ _} hjl {_} => by
    rw [labelAddr_of_newCode hl (fun _ => rfl) hjl]
  straightBase := fun {j ins} hnew hstr {_ _ _ s _ _} hi1 hi2 hnext => by
    have hbase_d : hl.base.prog[hl.k0 + j]? = some (.instr ins) :=
      base_getElem?_of_newCode hl hnew
    have hinf_d : [Kraken.Directive.instr ins].IsInfixAt hl.base.prog (hl.k0 + j) :=
      List.isInfixAt_iff_getElem?.mpr fun m hm => by
        cases m with | zero => simpa using hbase_d | succ _ => simp at hm
    letI := hl.base
    refine eventually_bind (Host.eventually_of_interp (d := .instr ins) (p := []) hinf_d
      (post := fun ms => Eventually (x64Mach.step hl.base) post ms) ?_) (fun _ h => h)
    dsimp only [x64CodeSem, Directive.interp, Instr.interp, Kraken.Effects.All] at hi1 hi2 ⊢
    have hstep_post : ∀ s', (x64Mach.Run hl.base (hl.k0 + (j + 1)) s' post) →
        Eventually (x64Mach.step hl.base) post ⟨s', x64Mach.addrOf hl.base (hl.k0 + j + 1)⟩ :=
      fun _ h => by rwa [show hl.k0 + j + 1 = hl.k0 + (j + 1) from by omega]
    cases ins with
    | avx addr_sz _ _ =>
      letI : AddressSize := .mk addr_sz
      exact x64AvxOpPure_zip hstr s _ _ _ hi1 hi2 fun s' ha hb => hstep_post s' (hnext s' ha hb)
    | regular addr_sz _ _ =>
      letI : AddressSize := .mk addr_sz
      exact x64OpStraightPure_zip hstr s _ _ _ hi1 hi2 fun s' ha hb =>
        hstep_post s' (hnext s' ha hb)

private theorem x64_lift_fallsTo (hl : LayoutHost x64Target x64LayoutOps)
    {k : Nat} {c : List Directive}
    {gClob : List Reg64} {vClob : List RegMm} {fClob : FlagMask}
    {s : MachineData} {Q : MachineData → Prop} {post : MachineState → Prop}
    (hnl : Rega.NoLab x64Target.toIsa c)
    (hspec : ∀ (h : Host) (k' : Nat) (post' : MachineState → Prop),
      x64Mach.FallsTo x64Gpr.condReads h k' c gClob vClob fClob s Q post') :
    (layoutMach x64Target x64LayoutOps trapPadDir).FallsTo x64Gpr.condReads hl k c gClob vClob
      fClob s Q post :=
  fun hc hcont =>
    sim_lift_fallsTo x64SimEnv (x64SimBaseOps hl post) hl.hlen hl.hrel
      (LayoutRun := fun idx s' =>
        Eventually (x64Mach.step hl.base) post ⟨s', layoutAddrOf hl idx⟩)
      (fun hlt _ hr => by rwa [layoutAddrOf_of_le hl (Nat.le_of_lt hlt)])
      (fun hle _ hr => by rwa [← layoutAddrOf_of_le hl hle])
      hnl (noLab_infix_origProg_of x64LayoutOps_law (fun _ => rfl) trapPadDir hl hnl hc)
      (fun hkle => origProg_infix_at trapPadDir hl hkle hc)
      (P := fun s' => Q s' ∧ x64Mach.Frame x64Gpr.condReads s s' gClob vClob fClob)
      (fun s' hp => hcont s' hp.1 hp.2)
      (fun h post' hc0 hci => hspec h 0 post' hc0 fun s' hq hfr => hci s' ⟨hq, hfr⟩)

private theorem x64_lift_branch (vClob : List RegMm) (hl : LayoutHost x64Target x64LayoutOps)
    {k j : Nat} {l : Sym} {c : List Directive} {fClob : FlagMask} (vb : Bool)
    {s : MachineData} {post : MachineState → Prop}
    (hnl : Rega.NoLab x64Target.toIsa c)
    (hc : c.IsInfixAt (origProg trapPadDir hl) k)
    (hlab : x64Mach.labelAddr hl.base l = layoutAddrOf hl j)
    (hcont : ∀ s', x64Mach.Frame x64Gpr.condReads s s' x64Scratch vClob fClob →
      x64Mach.mem s' = x64Mach.mem s →
      (vb = true → (layoutMach x64Target x64LayoutOps trapPadDir).Run hl j s' post) ∧
      (vb = false → (layoutMach x64Target x64LayoutOps trapPadDir).Run hl (k + c.length) s' post))
    (hspec : ∀ (h : Host) (k' j' : Nat) (post' : MachineState → Prop),
      c.IsInfixAt (x64Mach.prog h) k' →
      x64Mach.labelAddr h l = x64Mach.addrOf h j' →
      (∀ s', x64Mach.Frame x64Gpr.condReads s s' x64Scratch vClob fClob →
        x64Mach.mem s' = x64Mach.mem s →
        (vb = true → x64Mach.Run h j' s' post') ∧
        (vb = false → x64Mach.Run h (k' + c.length) s' post')) →
      x64Mach.Run h k' s post') :
    (layoutMach x64Target x64LayoutOps trapPadDir).Run hl k s post :=
  sim_lift_branch x64SimEnv (x64SimBaseOps hl post) hl.hlen hl.hrel
    (LayoutRun := fun idx s' =>
      Eventually (x64Mach.step hl.base) post ⟨s', layoutAddrOf hl idx⟩)
    (fun hlt _ hr => by rwa [layoutAddrOf_of_le hl (Nat.le_of_lt hlt)])
    (fun hle _ hr => by rwa [← layoutAddrOf_of_le hl hle])
    vb hnl (noLab_infix_origProg_of x64LayoutOps_law (fun _ => rfl) trapPadDir hl hnl hc)
    (fun hkle => origProg_infix_at trapPadDir hl hkle hc)
    (Fr := fun s' => x64Mach.Frame x64Gpr.condReads s s' x64Scratch vClob fClob ∧ s'.dmem = s.dmem)
    (fun _ _ h1 h2 => h1.2.trans h2.2.symm)
    (fun s' hfr ht => by rw [hlab]; exact (hcont s' hfr.1 hfr.2).1 ht)
    (fun s' hfr hf => (hcont s' hfr.1 hfr.2).2 hf)
    (fun h j' post' hc0 hlab0 hci => hspec h 0 j' post' hc0 hlab0 fun s' hfr hm => hci s' ⟨hfr, hm⟩)

private def x64LayoutHostSpec (hcl : Rega.LabelClean x64Target.toIsa) :
    LayoutHostSpec x64Target x64LayoutOps where
  opsLaw := x64LayoutOps_law
  labelClean := hcl
  opZ_none := rfl
  mkLabel_eq _ := rfl
  padDir := trapPadDir
  padDir_noLab := rfl
  label_addr_succ := x64_label_addr_succ
  lift_fallsTo := fun {hl} => x64_lift_fallsTo hl
  lift_branch := fun {hl} => x64_lift_branch [] hl
  lift_branch_vec := fun {_} _ {hl} => x64_lift_branch x64VecScratch hl
  call_single sym := ⟨.instr (x64CallI sym), rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩
  ret_single := ⟨.instr x64RetI, rfl, rfl, rfl, rfl, fun h => by cases h⟩
  exitJmp_single _ := ⟨rfl, fun h => by cases h⟩
  callTable_not_reloc := by
    intro r hr tblName; cases hr
    refine ⟨.instr (x64SymAddrI tblName .r10), ?_, rfl, rfl, fun h => by cases h⟩
    simp [x64Target, x64Isa, x64Frame, x64CallTable, x64CallTableIns, emitClean]
  roAddr_not_reloc := by
    intro _ hfn rd sym _ _; cases hfn
    refine ⟨.instr (x64SymAddrI sym rd), ?_, rfl, rfl, fun h => by cases h⟩
    simp [x64Target, x64Isa, x64Frame, x64SymAddr, emitClean]
  callInd_not_reloc := by
    intro _ _ hr hfn; cases hr; cases hfn
    refine ⟨.instr (x64CallRegI .rax), ?_, rfl, rfl, fun h => by cases h⟩
    simp [x64Target, x64Isa, x64Frame, x64CallReg, emitClean]
  fnAddr_not_reloc := by
    intro _ hfn rd sym _ _; cases hfn
    refine ⟨.instr (x64SymAddrI sym rd), ?_, rfl, rfl, fun h => by cases h⟩
    simp [x64Target, x64Isa, x64Frame, x64SymAddr, emitClean]

/-! ## 4. Main x86-64 Block-Placement Soundness Theorems -/

/-- **Main x86-64 X4 soundness theorem (with call tables).** -/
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

/-- **Master x86-64 X4 generalized soundness theorem.** -/
public theorem x64_lowerFn_layout_gen_correct (hcl : Rega.LabelClean x64Target.toIsa)
    (host : x64Mach.Host) (hints : x64Target.toIsa.Hints) (E : Rega.Ext)
    (tables : List CallTable) (ro : RoState) (f : Fn) (Γ : Env) (Ψ : CodeSpecEnv)
    (n nX indBound : Nat) (bound : Sym → Nat) {origCode : List Directive} {k₀ : Nat}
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
    (hcs : E.hasCallInd = true → x64Target.CodeSpecOk host ro Ψ indBound nX ∧
      Rega.effFrame x64Target.toIsa hints E tables + x64Frame.raBytes + indBound ≤ n) :
    x64Target.FnSpecGen host (some ro) (x64Mach.labelAddr host f.name)
      (Func.specRoInd ro Γ Ψ f.body) n nX :=
  layoutDirs_lowerFn_gen_correct (x64LayoutHostSpec hcl) host hints E tables ro f Γ Ψ n nX
    indBound bound hwf hl hc hu hfr hn hcal hex htables hro hca hcs

/-- **Main x86-64 X4 soundness theorem (with call tables & SLRO `.rodata`).** -/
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

/-- **Main x86-64 X4 soundness theorem.** -/
public theorem x64_lowerFn_layout_correct (hcl : Rega.LabelClean x64Target.toIsa)
    (host : x64Mach.Host) (hints : x64Target.toIsa.Hints) (E : Rega.Ext) (f : Fn)
    (Γ : Env) (n nX : Nat) (bound : Sym → Nat) {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn x64Target.toIsa hints E f = .ok origCode)
    (hc : (x64LayoutDirs origCode).IsInfixAt (x64Mach.prog host) k₀)
    (hu : x64Target.LabelsUnique host) (hfr : Rega.effFrame x64Target.toIsa hints E ≤ n)
    (hn : n + x64Frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      x64Target.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame x64Target.toIsa hints E + x64Frame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → x64Target.Defined host g ∧ nX ≤ n) :
    x64Target.FnSpec host f.name (Func.spec Γ f.body) n nX :=
  x64_lowerFn_layout_tables_correct hcl host hints E [] f Γ n nX bound hwf hl hc hu hfr hn
    hcal hex (x64Target.TablesOk_nil host)

end LeanQbe.T.Amd64
