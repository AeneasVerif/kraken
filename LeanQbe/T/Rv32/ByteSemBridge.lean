/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.CompileProof
public import LeanQbe.T.Rv32.Assemble
public import Kraken.RISCV.ByteSem

/-!
# RV32IM End-to-End Byte-Semantics Soundness Bridge (`LeanQbe.T.Rv32.ByteSemBridge`)

Composes the directive-level RV32IM compiler soundness proof (`LeanQbe.T.Rv32.CompileProof`) with
the position-independent RV32IM assembler and host-to-byteSem bridge (`LeanQbe.T.Rv32.Assemble`)
to obtain host-free Harvard byte-fetching soundness (`Kraken.RISCV.byteStep1 .rv32im img baseAddr`):

1. **End-to-End Compiler Pipeline (`compileTFlatModuleToBytes`):**
   Pure, kernel-reducible function running `checkTFlatModule`, `compileTFlatModule`,
   `assembleProg`, and `moduleStackBounds`.
2. **Concrete `hostOfProg` 32-bit Alignment (`rv32HostOk_hostOfProg`):**
   Proves that `hostOfProg p baseAddr hsize hnodup` satisfies `Rv32HostOk` for any assembled
   code-only image at a 4-byte-aligned non-wrapping `baseAddr : BitVec 32`.
3. **Connection Theorem 1 (`compileRv32_byteSem_sound`, `compileRv32_byteSem_sound_of_check`,
   `compileRv32_byteSem_sound_aligned`, `compileRv32_byteSem_sound_phoas`):**
   Lifts any verified `LeanQbe.T.Func.wp` / `Func.wpAligned` specification of a checked acyclic
   module directly to `Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)` starting at
   `baseAddr + entryOff`.
4. **Disjoint-Memory Code-Immutability Framing (`byteEventually_frame_mem`,
   `compileRv32_byteSem_sound_framed`, `compileRv32_byteSem_sound_of_check_framed`):**
   Applies `Kraken.RISCV.byteStep1_frame_mem` across the entire execution trace so any disjoint
   region `codeMem : Mem 32` is preserved unmodified and disjoint (ready for von Neumann / Bao1x
   unified-RAM composition in Connection Theorem 2).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Rv32

open Kraken.RISCV
open Kraken.RISCV.Stack
open Std
open Std.ExtHashMap

/-! ## 1. End-to-End Kernel-Reducible Compilation Pipeline (`compileTFlatModuleToBytes`) -/

/-- Compile a checked acyclic `List TFlatFn` module directly into raw little-endian RV32IM
machine code bytes, its `(label, byteOffset)` entry table, and its `(fnName, stackBoundBytes)`
table. Pure structural recursion (no `HashMap`, no well-founded recursion). -/
@[expose] def compileTFlatModuleToBytes (fns : List TFlatFn) :
    Option (ByteArray × List (String × Nat) × List (String × Nat)) :=
  if checkTFlatModule fns then
    match compileTFlatModule fns with
    | some prog =>
      match assembleProg prog with
      | some (img, entries) => some (img, entries, moduleStackBounds fns)
      | none => none
    | none => none
  else
    none

/-- Unpack `compileTFlatModuleToBytes fns = some (img, entries, stackBounds)` into its
checked, compiled, assembled, and stack-bound components. -/
theorem compileTFlatModuleToBytes_props {fns : List TFlatFn} {img : ByteArray}
    {entries stackBounds : List (String × Nat)}
    (h : compileTFlatModuleToBytes fns = some (img, entries, stackBounds)) :
    checkTFlatModule fns = true ∧
    stackBounds = moduleStackBounds fns ∧
    ∃ prog : Program,
      compileTFlatModule fns = some prog ∧
      assembleProg prog = some (img, entries) := by
  unfold compileTFlatModuleToBytes at h
  cases hchk : checkTFlatModule fns with
  | false => simp [hchk] at h
  | true =>
    simp only [hchk, ↓reduceIte] at h
    cases hcomp : compileTFlatModule fns with
    | none => simp [hcomp] at h
    | some prog =>
      simp only [hcomp] at h
      cases hasm : assembleProg prog with
      | none => simp [hasm] at h
      | some res =>
        rcases res with ⟨img', entries'⟩
        simp only [hasm, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, prog, rfl, hasm⟩

/-! ## 2. Stack-Bound Lookup and `hostOfProg` 32-Bit Alignment Lemmas -/

private theorem lookupOffset_map_fn {fns : List TFlatFn} (val : TFlatFn → Nat)
    (hnd : (fns.map TFlatFn.name).Nodup) :
    ∀ {f : TFlatFn}, f ∈ fns →
      lookupOffset (fns.map fun g => (g.name, val g)) f.name = some (val f) := by
  induction fns with
  | nil => intro _ hf; cases hf
  | cons g rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    intro f hf
    simp only [List.map_cons, lookupOffset]
    rcases List.mem_cons.mp hf with rfl | hrest
    · simp
    · have hne : g.name ≠ f.name := fun heq => hnd.1 f hrest heq.symm
      rw [beq_false_of_ne hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 hrest

/-- Looking up `f.name` in `moduleStackBounds fns` returns `some (fnStackBound fns f)` whenever
`checkTFlatModule fns = true` and `f ∈ fns`. -/
theorem lookupOffset_moduleStackBounds {fns : List TFlatFn} (hchk : checkTFlatModule fns = true)
    {f : TFlatFn} (hf : f ∈ fns) :
    lookupOffset (moduleStackBounds fns) f.name = some (fnStackBound fns f) := by
  simp only [checkTFlatModule, Bool.and_eq_true] at hchk
  exact lookupOffset_map_fn (fnStackBound fns) (listNodup_nodup hchk.1.1) hf

/-- Any `bound` returned by `lookupOffset (moduleStackBounds fns) f.name = some bound` equals
`fnStackBound fns f` when `checkTFlatModule fns = true` and `f ∈ fns`. -/
theorem fnStackBound_eq_of_lookup {fns : List TFlatFn} (hchk : checkTFlatModule fns = true)
    {f : TFlatFn} (hf : f ∈ fns) {bound : Nat}
    (hlook : lookupOffset (moduleStackBounds fns) f.name = some bound) :
    bound = fnStackBound fns f := by
  have h := lookupOffset_moduleStackBounds hchk hf
  rw [h] at hlook
  exact (Option.some.inj hlook).symm

private theorem progByteSize_take_props :
    ∀ {p : Program},
      (∀ d ∈ p, (∃ ins, d = .instr ins) ∨ (∃ lbl, d = .label lbl)) →
      ∀ k, progByteSize (p.take k) ≤ progByteSize p ∧ progByteSize (p.take k) % 4 = 0
  | [], _, k => by simp [progByteSize]
  | d :: ds, hcode, k => by
    have hd := hcode d List.mem_cons_self
    have hds := fun d' hd' => hcode d' (List.mem_cons_of_mem _ hd')
    cases k with
    | zero => exact ⟨Nat.zero_le _, rfl⟩
    | succ k' =>
      obtain ⟨hle, hmod⟩ := progByteSize_take_props hds k'
      simp only [List.take_succ_cons, progByteSize]
      rcases hd with ⟨ins, rfl⟩ | ⟨lbl, rfl⟩
      · exact ⟨by simp [dirByteSize]; omega, by simp [dirByteSize]; omega⟩
      · exact ⟨by simp [dirByteSize]; omega, by simp [dirByteSize]; omega⟩

private theorem base_add_off_toUInt64_eq (baseAddr : BitVec 32) {off : Nat}
    (hlt : baseAddr.toNat + off < 2 ^ 32) :
    (Int64.ofBitVec (baseAddr.zeroExtend 64) + Int64.ofNat off).toUInt64.toNat =
      baseAddr.toNat + off := by
  change (Int64.ofBitVec (baseAddr.zeroExtend 64) + Int64.ofNat off).toBitVec.toNat = _
  rw [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, Int64.toBitVec_ofNat',
    BitVec.toNat_add, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hbase : baseAddr.toNat < 2 ^ 32 := baseAddr.isLt
  rw [Nat.mod_eq_of_lt (by omega : baseAddr.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : baseAddr.toNat + off < 2 ^ 64)]

private theorem base_add_off_eq_ofBitVec32' (baseAddr : BitVec 32) {off : Nat}
    (hlt : baseAddr.toNat + off < 2 ^ 32) :
    Int64.ofBitVec (baseAddr.zeroExtend 64) + Int64.ofNat off =
      Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 off).zeroExtend 64) := by
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have hlhs : (Int64.ofBitVec (baseAddr.zeroExtend 64) + Int64.ofNat off).toBitVec.toNat =
      baseAddr.toNat + off :=
    base_add_off_toUInt64_eq baseAddr hlt
  have hrhs : (Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 off).zeroExtend 64)).toBitVec.toNat =
      (baseAddr + BitVec.ofNat 32 off).toNat := by
    rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (baseAddr + BitVec.ofNat 32 off).isLt (by decide))
  rw [hlhs, hrhs, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 32),
    Nat.mod_eq_of_lt hlt]

/-- Any assembled RV32IM code-only image mapped at a 4-byte-aligned non-wrapping `baseAddr`
satisfies `Rv32HostOk` under `hostOfProg`. -/
theorem rv32HostOk_hostOfProg {p : Program} {img : ByteArray} {tbl : List (String × Nat)}
    {baseAddr : BitVec 32}
    (hasm : assembleProg p = some (img, tbl))
    (halign : baseAddr.toNat % 4 = 0)
    {hsize : baseAddr.toNat + progByteSize p < 2 ^ 32}
    {hnodup : (Kraken.Program.labels p).Nodup} :
    @Rv32HostOk (hostOfProg p baseAddr hsize hnodup) := by
  obtain ⟨_, _, _, _, hcode, _⟩ := assembleProg_props hasm
  intro k _
  rw [hostOfProg_addrOf k]
  obtain ⟨hle, hmod⟩ := progByteSize_take_props hcode k
  rw [base_add_off_toUInt64_eq baseAddr (by omega)]
  exact ⟨by omega, by omega⟩

/-- Host-to-ByteSem bridge for `Rv32HostOk`-dependent proofs (supporting arbitrary internal
RV32 `JAL`/`JALR` function calls via `step1_implies_byteStep1`). -/
theorem host_to_byteSem_of_assemble_rv32
    {p : Program} {img : ByteArray} {tbl : List (String × Nat)}
    {entryLbl : String} {entryOff : Nat}
    {baseAddr ra : BitVec 32} {P : MachineState 32 → Prop}
    {s : MachineData 32}
    (hasm : assembleProg p = some (img, tbl))
    (hentry : lookupOffset tbl entryLbl = some entryOff)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr img.size ra)
    (hbound : p.usedLabels ⊆ Kraken.Program.labels p)
    (hhost : ∀ [h : Kraken.RISCV.Host], h.prog = p → @Rv32HostOk h →
      Eventually (step1 .rv32im (@Host.exe h))
        (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st)
        ⟨s, Kraken.label! entryLbl⟩) :
    Eventually (byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st)
      ⟨s, Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩ := by
  obtain ⟨htbl, hnodup, hszEq, _, hcode, _⟩ := assembleProg_props hasm
  have hsize : baseAddr.toNat + progByteSize p < 2 ^ 32 := by omega
  let h : Kraken.RISCV.Host := hostOfProg p baseAddr hsize hnodup
  rw [htbl] at hentry
  obtain ⟨k, hpk, hoffEq⟩ := exists_getElem?_of_lookupOffset_progLabelOffsets hentry
  have hoffLe : entryOff ≤ progByteSize p := by
    rw [hoffEq]; exact (progByteSize_take_props hcode k).1
  have hpcEq : @Kraken.label! (Kraken.Executable.labels (@Host.exe h)) entryLbl =
      Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64) := by
    have hl := @Host.label!_eq_addrOf h entryLbl k hpk
    rw [hl, hostOfProg_addrOf, ← hoffEq]
    exact base_add_off_eq_ofBitVec32' baseAddr (by omega)
  have hHostOk : @Rv32HostOk h := rv32HostOk_hostOfProg hasm halign
  have hev := @hhost h rfl hHostOk
  rw [hpcEq] at hev
  exact step1_implies_byteStep1 hasm halign hfit hraAlign hraOut hbound hev

/-! ## 3. Connection Theorem 1 (`compileRv32_byteSem_sound` & `_of_check`) -/

/-- **Connection Theorem 1 — Aligned-Store General Form (`compileRv32_byteSem_sound_aligned`):**
For any checked acyclic module `fns` compiled and assembled to `(img, entries, stackBounds)`
whose functions satisfy `Func.wpAligned`, executing any `f ∈ fns` at `baseAddr + entryOff`
under host-free Harvard byte-fetching semantics `Kraken.RISCV.byteStep1 .rv32im img baseAddr`
terminates cleanly at `ra` satisfying `Q`, `MemEmb`, `Rv32RetsIn`, `Rv32Restored`, and
preserved stack reserve + frame `R`. -/
theorem compileRv32_byteSem_sound_aligned
    {Γ : Env} {fns : List TFlatFn} {img : ByteArray}
    {entries stackBounds : List (String × Nat)}
    {f : TFlatFn} {entryOff bound : Nat}
    {baseAddr ra : BitVec 32}
    {args : Tup Val f.as} {m32 : Mem 32} {m64 : Mem 64} {Q : Post f.rs}
    {s : MachineData 32} {R : Mem 32 → Prop}
    (hbuild : compileTFlatModuleToBytes fns = some (img, entries, stackBounds))
    (hf : f ∈ fns)
    (hentry : lookupOffset entries f.name = some entryOff)
    (hboundLook : lookupOffset stackBounds f.name = some bound)
    (hModSpec : ∀ g ∈ fns, ∀ xs m Q' X,
      Γ g.name g.as g.rs xs m Q' X → Func.wpAligned Γ (denoteFunc g.body) xs m Q' X)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr img.size ra)
    (hemb : MemEmb m32 m64)
    (hspec : Γ f.name f.as f.rs args m64 Q (fun _ _ _ _ => False))
    (hargs : Rv32ArgsIn s.regs args)
    (hra : s.regs.get .ra = ra)
    (hsp16 : (s.regs.get .sp).toNat % 16 = 0)
    (hbound_sp : bound ≤ (s.regs.get .sp).toNat)
    (hmem : s.dmem =⋆ Eq m32 ⋆ Reserve bound (s.regs.get .sp) ⋆ R) :
    Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        ∃ rets m32' m64',
          MemEmb m32' m64' ∧ Q rets m64' ∧
          Rv32RetsIn st.data.regs rets ∧
          Rv32Restored s.regs st.data.regs ∧
          (st.data.dmem =⋆ Eq m32' ⋆ Reserve bound (s.regs.get .sp) ⋆ R))
      ⟨s, Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩ := by
  obtain ⟨hchk, rfl, prog, hcomp, hasm⟩ := compileTFlatModuleToBytes_props hbuild
  have hboundEq : bound = fnStackBound fns f := fnStackBound_eq_of_lookup hchk hf hboundLook
  subst hboundEq
  have hused : Program.usedLabels prog ⊆ Kraken.Program.labels prog :=
    compileTFlatModule_usedLabels_subset hchk hcomp
  exact host_to_byteSem_of_assemble_rv32 hasm hentry halign hfit hraAlign hraOut hused
    (fun [h : Kraken.RISCV.Host] hprog hHostOk => by
      have hinfix : prog <:+: Host.prog := hprog ▸ List.infix_refl prog
      have hfnSpec := compileTFlatModule_fnSpec_aligned hchk hcomp hinfix hHostOk hModSpec f hf
      exact hfnSpec args m32 m64 Q s ra R hemb hspec hraAlign hargs hra hsp16 hbound_sp hmem)

/-- **Connection Theorem 1 (`compileRv32_byteSem_sound`):**
For any checked acyclic store-free `fns : List TFlatFn` compiled via `compileTFlatModuleToBytes`
to `(img, entries, stackBounds)`, any verified `LeanQbe.T.Func.wp` contract lifts directly to
host-free Harvard byte-fetching execution `Kraken.RISCV.byteStep1 .rv32im img baseAddr`. -/
theorem compileRv32_byteSem_sound
    {Γ : Env} {fns : List TFlatFn} {img : ByteArray}
    {entries stackBounds : List (String × Nat)}
    {f : TFlatFn} {entryOff bound : Nat}
    {baseAddr ra : BitVec 32}
    {args : Tup Val f.as} {m32 : Mem 32} {m64 : Mem 64} {Q : Post f.rs}
    {s : MachineData 32} {R : Mem 32 → Prop}
    (hbuild : compileTFlatModuleToBytes fns = some (img, entries, stackBounds))
    (hnoStores : fns.all (fun g => noStoresFlat g.body) = true)
    (hf : f ∈ fns)
    (hentry : lookupOffset entries f.name = some entryOff)
    (hboundLook : lookupOffset stackBounds f.name = some bound)
    (hModSpec : ∀ g ∈ fns, ∀ xs m Q' X,
      Γ g.name g.as g.rs xs m Q' X → Func.wp Γ (denoteFunc g.body) xs m Q' X)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr img.size ra)
    (hemb : MemEmb m32 m64)
    (hspec : Γ f.name f.as f.rs args m64 Q (fun _ _ _ _ => False))
    (hargs : Rv32ArgsIn s.regs args)
    (hra : s.regs.get .ra = ra)
    (hsp16 : (s.regs.get .sp).toNat % 16 = 0)
    (hbound_sp : bound ≤ (s.regs.get .sp).toNat)
    (hmem : s.dmem =⋆ Eq m32 ⋆ Reserve bound (s.regs.get .sp) ⋆ R) :
    Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        ∃ rets m32' m64',
          MemEmb m32' m64' ∧ Q rets m64' ∧
          Rv32RetsIn st.data.regs rets ∧
          Rv32Restored s.regs st.data.regs ∧
          (st.data.dmem =⋆ Eq m32' ⋆ Reserve bound (s.regs.get .sp) ⋆ R))
      ⟨s, Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩ := by
  rw [List.all_eq_true] at hnoStores
  exact compileRv32_byteSem_sound_aligned hbuild hf hentry hboundLook
    (fun g hg xs m Q' X hG =>
      func_wpAligned_of_noStores (hnoStores g hg) (hModSpec g hg xs m Q' X hG))
    halign hfit hraAlign hraOut hemb hspec hargs hra hsp16 hbound_sp hmem

/-- **Connection Theorem 1 — Kernel-Fast Validated-Image Form
(`compileRv32_byteSem_sound_of_check`):**
Avoids running `assembleProg` inside the kernel by accepting a pre-assembled `(img, entries)`
validated via `checkRv32Image prog img entries = true` (reducible by `rfl`). -/
theorem compileRv32_byteSem_sound_of_check
    {Γ : Env} {fns : List TFlatFn} {prog : Program} {img : ByteArray}
    {entries : List (String × Nat)}
    {f : TFlatFn} {entryOff bound : Nat}
    {baseAddr ra : BitVec 32}
    {args : Tup Val f.as} {m32 : Mem 32} {m64 : Mem 64} {Q : Post f.rs}
    {s : MachineData 32} {R : Mem 32 → Prop}
    (hchk : checkTFlatModule fns = true)
    (hnoStores : fns.all (fun g => noStoresFlat g.body) = true)
    (hcomp : compileTFlatModule fns = some prog)
    (himg : checkRv32Image prog img entries = true)
    (hf : f ∈ fns)
    (hentry : lookupOffset entries f.name = some entryOff)
    (hboundEq : bound = fnStackBound fns f)
    (hModSpec : ∀ g ∈ fns, ∀ xs m Q' X,
      Γ g.name g.as g.rs xs m Q' X → Func.wp Γ (denoteFunc g.body) xs m Q' X)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr img.size ra)
    (hemb : MemEmb m32 m64)
    (hspec : Γ f.name f.as f.rs args m64 Q (fun _ _ _ _ => False))
    (hargs : Rv32ArgsIn s.regs args)
    (hra : s.regs.get .ra = ra)
    (hsp16 : (s.regs.get .sp).toNat % 16 = 0)
    (hbound_sp : bound ≤ (s.regs.get .sp).toNat)
    (hmem : s.dmem =⋆ Eq m32 ⋆ Reserve bound (s.regs.get .sp) ⋆ R) :
    Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        ∃ rets m32' m64',
          MemEmb m32' m64' ∧ Q rets m64' ∧
          Rv32RetsIn st.data.regs rets ∧
          Rv32Restored s.regs st.data.regs ∧
          (st.data.dmem =⋆ Eq m32' ⋆ Reserve bound (s.regs.get .sp) ⋆ R))
      ⟨s, Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩ := by
  have hasm : assembleProg prog = some (img, entries) := assembleProg_of_checkRv32Image himg
  have hbuild : compileTFlatModuleToBytes fns = some (img, entries, moduleStackBounds fns) := by
    unfold compileTFlatModuleToBytes
    simp [hchk, hcomp, hasm]
  have hboundLook : lookupOffset (moduleStackBounds fns) f.name = some bound := by
    rw [hboundEq]; exact lookupOffset_moduleStackBounds hchk hf
  exact compileRv32_byteSem_sound hbuild hnoStores hf hentry hboundLook hModSpec
    halign hfit hraAlign hraOut hemb hspec hargs hra hsp16 hbound_sp hmem

/-- **Connection Theorem 1 — Call-Free Direct `Assemble.host_to_byteSem_of_check` Form:**
For call-free modules (such as single-function kernels `addMul32` and `sumArray32`), composes
`compileTFlatModule_fnSpec_of_noCalls` directly with `Assemble.host_to_byteSem_of_check`. -/
theorem compileRv32_byteSem_sound_of_check_noCalls
    {Γ : Env} {fns : List TFlatFn} {prog : Program} {img : ByteArray}
    {entries : List (String × Nat)}
    {f : TFlatFn} {entryOff bound : Nat}
    {baseAddr ra : BitVec 32}
    {args : Tup Val f.as} {m32 : Mem 32} {m64 : Mem 64} {Q : Post f.rs}
    {s : MachineData 32} {R : Mem 32 → Prop}
    (hchk : checkTFlatModule fns = true)
    (hnoStores : fns.all (fun g => noStoresFlat g.body) = true)
    (hnoCalls : fns.all (fun g => (flatCallees g.body).isEmpty) = true)
    (hcomp : compileTFlatModule fns = some prog)
    (himg : checkRv32Image prog img entries = true)
    (hf : f ∈ fns)
    (hentry : lookupOffset entries f.name = some entryOff)
    (hboundEq : bound = fnStackBound fns f)
    (hModSpec : ∀ g ∈ fns, ∀ xs m Q' X,
      Γ g.name g.as g.rs xs m Q' X → Func.wp Γ (denoteFunc g.body) xs m Q' X)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr img.size ra)
    (hemb : MemEmb m32 m64)
    (hspec : Γ f.name f.as f.rs args m64 Q (fun _ _ _ _ => False))
    (hargs : Rv32ArgsIn s.regs args)
    (hra : s.regs.get .ra = ra)
    (hsp16 : (s.regs.get .sp).toNat % 16 = 0)
    (hbound_sp : bound ≤ (s.regs.get .sp).toNat)
    (hmem : s.dmem =⋆ Eq m32 ⋆ Reserve bound (s.regs.get .sp) ⋆ R) :
    Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        ∃ rets m32' m64',
          MemEmb m32' m64' ∧ Q rets m64' ∧
          Rv32RetsIn st.data.regs rets ∧
          Rv32Restored s.regs st.data.regs ∧
          (st.data.dmem =⋆ Eq m32' ⋆ Reserve bound (s.regs.get .sp) ⋆ R))
      ⟨s, Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩ := by
  subst hboundEq
  have hused : Program.usedLabels prog ⊆ Kraken.Program.labels prog :=
    compileTFlatModule_usedLabels_subset hchk hcomp
  exact host_to_byteSem_of_check himg hentry halign hfit hraAlign hraOut hused
    (fun [h : Kraken.RISCV.Host] hprog => by
      have hinfix : prog <:+: Host.prog := hprog ▸ List.infix_refl prog
      have hfnSpec :=
        compileTFlatModule_fnSpec_of_noCalls hchk hnoStores hnoCalls hcomp hinfix hModSpec f hf
      exact hfnSpec args m32 m64 Q s ra R hemb hspec hraAlign hargs hra hsp16 hbound_sp hmem)

/-- **Connection Theorem 1 — PHOAS `Fn` Module Form (`compileRv32_byteSem_sound_phoas`):**
Directly bridges a verified PHOAS module `phoasFns : List Fn` (`fn.Wf` + `Func.wp Γ fn.body`)
compiled via `phoasFns.map reifyFn` to `Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)`
using `Func.renorm_spec`. -/
theorem compileRv32_byteSem_sound_phoas
    {Γ : Env} {phoasFns : List Fn} {img : ByteArray}
    {entries stackBounds : List (String × Nat)}
    {fn : Fn} {entryOff bound : Nat}
    {baseAddr ra : BitVec 32}
    {args : Tup Val fn.as} {m32 : Mem 32} {m64 : Mem 64} {Q : Post fn.rs}
    {s : MachineData 32} {R : Mem 32 → Prop}
    (hbuild : compileTFlatModuleToBytes (phoasFns.map reifyFn) = some (img, entries, stackBounds))
    (hnoStores : (phoasFns.map reifyFn).all (fun g => noStoresFlat g.body) = true)
    (hfn : fn ∈ phoasFns)
    (hentry : lookupOffset entries fn.name = some entryOff)
    (hboundLook : lookupOffset stackBounds fn.name = some bound)
    (hwf : ∀ g ∈ phoasFns, g.Wf)
    (hModSpec : ∀ g ∈ phoasFns, ∀ xs m Q' X,
      Γ g.name g.as g.rs xs m Q' X → Func.wp Γ g.body xs m Q' X)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr img.size ra)
    (hemb : MemEmb m32 m64)
    (hspec : Γ fn.name fn.as fn.rs args m64 Q (fun _ _ _ _ => False))
    (hargs : Rv32ArgsIn s.regs args)
    (hra : s.regs.get .ra = ra)
    (hsp16 : (s.regs.get .sp).toNat % 16 = 0)
    (hbound_sp : bound ≤ (s.regs.get .sp).toNat)
    (hmem : s.dmem =⋆ Eq m32 ⋆ Reserve bound (s.regs.get .sp) ⋆ R) :
    Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        ∃ rets m32' m64',
          MemEmb m32' m64' ∧ Q rets m64' ∧
          Rv32RetsIn st.data.regs rets ∧
          Rv32Restored s.regs st.data.regs ∧
          (st.data.dmem =⋆ Eq m32' ⋆ Reserve bound (s.regs.get .sp) ⋆ R))
      ⟨s, Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩ := by
  have hFlatSpec : ∀ g ∈ phoasFns.map reifyFn, ∀ xs m Q' X,
      Γ g.name g.as g.rs xs m Q' X → Func.wp Γ (denoteFunc g.body) xs m Q' X := by
    intro g hg xs m Q' X hG
    rw [List.mem_map] at hg
    obtain ⟨f0, hf0, rfl⟩ := hg
    exact Func.renorm_spec (hwf f0 hf0) (hModSpec f0 hf0 xs m Q' X hG)
  exact compileRv32_byteSem_sound hbuild hnoStores
    (List.mem_map.mpr ⟨fn, hfn, rfl⟩) hentry hboundLook hFlatSpec
    halign hfit hraAlign hraOut hemb hspec hargs hra hsp16 hbound_sp hmem

/-- **Single-Function PHOAS Kernel-Fast Bridge
(`compileRv32_byteSem_sound_single_phoas_of_check`):**
Directly connects a standalone verified PHOAS function `fn : Fn` (`fn.Wf`,
`Func.wp emptyEnv fn.body`, `reifyFunc fn.body = tf`, zero calls, zero stores) compiled as
`[⟨fn.name, fn.as, fn.rs, tf⟩]` and validated by `checkRv32Image` to
`Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)`. -/
theorem compileRv32_byteSem_sound_single_phoas_of_check
    {Γ : Env} {fn : Fn} {tf : TFlat fn.rs} {prog : Program} {img : ByteArray}
    {entries : List (String × Nat)}
    {entryOff bound : Nat}
    {baseAddr ra : BitVec 32}
    {args : Tup Val fn.as} {m32 : Mem 32} {m64 : Mem 64} {Q : Post fn.rs}
    {s : MachineData 32} {R : Mem 32 → Prop}
    (hwf : fn.Wf)
    (hreify : reifyFunc fn.body = tf)
    (hchk : checkTFlatModule [⟨fn.name, fn.as, fn.rs, tf⟩] = true)
    (hnoStores : noStoresFlat tf = true)
    (hcomp : compileTFlatModule [⟨fn.name, fn.as, fn.rs, tf⟩] = some prog)
    (himg : checkRv32Image prog img entries = true)
    (hentry : lookupOffset entries fn.name = some entryOff)
    (hboundEq : bound = fnStackBound [⟨fn.name, fn.as, fn.rs, tf⟩] ⟨fn.name, fn.as, fn.rs, tf⟩)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr img.size ra)
    (hemb : MemEmb m32 m64)
    (hspec : Func.wp Γ fn.body args m64 Q (fun _ _ _ _ => False))
    (hargs : Rv32ArgsIn s.regs args)
    (hra : s.regs.get .ra = ra)
    (hsp16 : (s.regs.get .sp).toNat % 16 = 0)
    (hbound_sp : bound ≤ (s.regs.get .sp).toNat)
    (hmem : s.dmem =⋆ Eq m32 ⋆ Reserve bound (s.regs.get .sp) ⋆ R) :
    Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        ∃ rets m32' m64',
          MemEmb m32' m64' ∧ Q rets m64' ∧
          Rv32RetsIn st.data.regs rets ∧
          Rv32Restored s.regs st.data.regs ∧
          (st.data.dmem =⋆ Eq m32' ⋆ Reserve bound (s.regs.get .sp) ⋆ R))
      ⟨s, Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩ := by
  let f : TFlatFn := ⟨fn.name, fn.as, fn.rs, tf⟩
  have hren : Func.wp Γ (denoteFunc (as := f.as) f.body) args m64 Q (fun _ _ _ _ => False) := by
    have hr := Func.renorm_spec hwf hspec
    simpa [Func.renorm, f, hreify] using hr
  have hcomp' := hcomp
  simp only [compileTFlatModule] at hcomp'
  cases hfComp : compileTFlatFn f with
  | none => simp [f, hfComp] at hcomp'
  | some codeF =>
    simp only [f, hfComp, Option.some.injEq, List.append_nil] at hcomp'
    subst hcomp'
    have hchkF : checkTFlatFn [] f = true := by
      simp only [checkTFlatModule, checkTFlatFnsAcyclic, Bool.and_eq_true] at hchk
      exact hchk.2.1
    have hused : Program.usedLabels (.label f.name :: codeF) ⊆
        Kraken.Program.labels (.label f.name :: codeF) :=
      compileTFlatModule_usedLabels_subset hchk hcomp
    have hboundGe : fnFrameBytes f ≤ bound := by
      rw [hboundEq]; exact fnFrameBytes_le_fnStackBound [f] f
    exact host_to_byteSem_of_check himg hentry halign hfit hraAlign hraOut hused
      (fun [h : Kraken.RISCV.Host] hprog => by
        have hinfix : (.label f.name :: codeF) <:+: Host.prog := hprog ▸ List.infix_refl _
        have hfnSpec := compileTFlatFn_fnSpec (Γ := Γ) (allowed := [])
          hfComp hchkF hnoStores hboundGe (fun _ _ _ hm => nomatch hm) hinfix
        exact hfnSpec args m32 m64 Q s ra R hemb hren hraAlign hargs hra hsp16 hbound_sp hmem)

/-! ## 4. Disjoint-Memory Code-Immutability Framing (`byteEventually_frame_mem`) -/

/-- Multi-step disjoint-memory framing lifting `Kraken.RISCV.byteStep1_frame_mem` over an entire
`Eventually (byteStep1 cfg img baseAddr)` execution trace. Any disjoint memory region `h`
(such as an immutable code segment in unified RAM) is preserved unmodified and disjoint at every
step and at termination. -/
theorem byteEventually_frame_mem {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {st₀ : MachineState cfg.bits} {h : Mem cfg.bits} {P : MachineState cfg.bits → Prop}
    (hdisj : st₀.data.dmem.inter h = ∅)
    (hev : Eventually (byteStep1 cfg img baseAddr) P st₀) :
    Eventually (byteStep1 cfg img baseAddr)
      (fun st' => ∃ d', st'.data.dmem = d'.union h ∧ d'.inter h = ∅ ∧
        P ⟨{ st'.data with dmem := d' }, st'.pc⟩)
      ⟨{ st₀.data with dmem := st₀.data.dmem.union h }, st₀.pc⟩ := by
  induction hev with
  | done st hp =>
    exact .done _ ⟨st.data.dmem, rfl, hdisj, hp⟩
  | step st mid_p hstep _ ih =>
    refine .step _ _ (byteStep1_frame_mem hdisj hstep) ?_
    rintro st' ⟨d', hdmem', hdisj', hmid⟩
    have hrec := ih ⟨{ st'.data with dmem := d' }, st'.pc⟩ hmid hdisj'
    have hst'_eq : (⟨{ ({ st'.data with dmem := d' } : MachineData cfg.bits) with
        dmem := d'.union h }, st'.pc⟩ : MachineState cfg.bits) = st' := by
      rcases st' with ⟨⟨regs', dmem'⟩, pc'⟩
      dsimp only at hdmem' ⊢
      rw [hdmem']
    rwa [hst'_eq] at hrec

/-- **Framed Connection Theorem 1 (`compileRv32_byteSem_sound_framed`):**
Composes `compileRv32_byteSem_sound` with `Kraken.RISCV.byteStep1_frame_mem` (via
`byteEventually_frame_mem`) for code-immutability composition: any disjoint memory region
`codeMem : Mem 32` unioned into initial `dmem` is preserved verbatim and disjoint upon return. -/
theorem compileRv32_byteSem_sound_framed
    {Γ : Env} {fns : List TFlatFn} {img : ByteArray}
    {entries stackBounds : List (String × Nat)}
    {f : TFlatFn} {entryOff bound : Nat}
    {baseAddr ra : BitVec 32}
    {args : Tup Val f.as} {m32 : Mem 32} {m64 : Mem 64} {Q : Post f.rs}
    {s : MachineData 32} {R : Mem 32 → Prop} {codeMem : Mem 32}
    (hbuild : compileTFlatModuleToBytes fns = some (img, entries, stackBounds))
    (hnoStores : fns.all (fun g => noStoresFlat g.body) = true)
    (hf : f ∈ fns)
    (hentry : lookupOffset entries f.name = some entryOff)
    (hboundLook : lookupOffset stackBounds f.name = some bound)
    (hModSpec : ∀ g ∈ fns, ∀ xs m Q' X,
      Γ g.name g.as g.rs xs m Q' X → Func.wp Γ (denoteFunc g.body) xs m Q' X)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr img.size ra)
    (hemb : MemEmb m32 m64)
    (hspec : Γ f.name f.as f.rs args m64 Q (fun _ _ _ _ => False))
    (hargs : Rv32ArgsIn s.regs args)
    (hra : s.regs.get .ra = ra)
    (hsp16 : (s.regs.get .sp).toNat % 16 = 0)
    (hbound_sp : bound ≤ (s.regs.get .sp).toNat)
    (hmem : s.dmem =⋆ Eq m32 ⋆ Reserve bound (s.regs.get .sp) ⋆ R)
    (hdisj : s.dmem.inter codeMem = ∅) :
    Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        ∃ d' rets m32' m64',
          st.data.dmem = d'.union codeMem ∧
          d'.inter codeMem = ∅ ∧
          MemEmb m32' m64' ∧ Q rets m64' ∧
          Rv32RetsIn st.data.regs rets ∧
          Rv32Restored s.regs st.data.regs ∧
          (d' =⋆ Eq m32' ⋆ Reserve bound (s.regs.get .sp) ⋆ R))
      ⟨{ s with dmem := s.dmem.union codeMem },
       Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩ := by
  have hev := compileRv32_byteSem_sound hbuild hnoStores hf hentry hboundLook hModSpec
    halign hfit hraAlign hraOut hemb hspec hargs hra hsp16 hbound_sp hmem
  have hfr := byteEventually_frame_mem hdisj hev
  refine eventually_weaken _ _ _ _ ?_ hfr
  rintro st' ⟨d', hdmem', hdisj', hpc, rets, m32', m64', hemb', hQ', hrets', hrest', hd'⟩
  exact ⟨hpc, d', rets, m32', m64', hdmem', hdisj', hemb', hQ', hrets', hrest', hd'⟩

/-- Kernel-fast validated-image framed variant of Connection Theorem 1 (`checkRv32Image` +
`byteStep1_frame_mem`). -/
theorem compileRv32_byteSem_sound_of_check_framed
    {Γ : Env} {fns : List TFlatFn} {prog : Program} {img : ByteArray}
    {entries : List (String × Nat)}
    {f : TFlatFn} {entryOff bound : Nat}
    {baseAddr ra : BitVec 32}
    {args : Tup Val f.as} {m32 : Mem 32} {m64 : Mem 64} {Q : Post f.rs}
    {s : MachineData 32} {R : Mem 32 → Prop} {codeMem : Mem 32}
    (hchk : checkTFlatModule fns = true)
    (hnoStores : fns.all (fun g => noStoresFlat g.body) = true)
    (hcomp : compileTFlatModule fns = some prog)
    (himg : checkRv32Image prog img entries = true)
    (hf : f ∈ fns)
    (hentry : lookupOffset entries f.name = some entryOff)
    (hboundEq : bound = fnStackBound fns f)
    (hModSpec : ∀ g ∈ fns, ∀ xs m Q' X,
      Γ g.name g.as g.rs xs m Q' X → Func.wp Γ (denoteFunc g.body) xs m Q' X)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr img.size ra)
    (hemb : MemEmb m32 m64)
    (hspec : Γ f.name f.as f.rs args m64 Q (fun _ _ _ _ => False))
    (hargs : Rv32ArgsIn s.regs args)
    (hra : s.regs.get .ra = ra)
    (hsp16 : (s.regs.get .sp).toNat % 16 = 0)
    (hbound_sp : bound ≤ (s.regs.get .sp).toNat)
    (hmem : s.dmem =⋆ Eq m32 ⋆ Reserve bound (s.regs.get .sp) ⋆ R)
    (hdisj : s.dmem.inter codeMem = ∅) :
    Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        ∃ d' rets m32' m64',
          st.data.dmem = d'.union codeMem ∧
          d'.inter codeMem = ∅ ∧
          MemEmb m32' m64' ∧ Q rets m64' ∧
          Rv32RetsIn st.data.regs rets ∧
          Rv32Restored s.regs st.data.regs ∧
          (d' =⋆ Eq m32' ⋆ Reserve bound (s.regs.get .sp) ⋆ R))
      ⟨{ s with dmem := s.dmem.union codeMem },
       Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩ := by
  have hev := compileRv32_byteSem_sound_of_check hchk hnoStores hcomp himg hf hentry hboundEq
    hModSpec halign hfit hraAlign hraOut hemb hspec hargs hra hsp16 hbound_sp hmem
  have hfr := byteEventually_frame_mem hdisj hev
  refine eventually_weaken _ _ _ _ ?_ hfr
  rintro st' ⟨d', hdmem', hdisj', hpc, rets, m32', m64', hemb', hQ', hrets', hrest', hd'⟩
  exact ⟨hpc, d', rets, m32', m64', hdmem', hdisj', hemb', hQ', hrets', hrest', hd'⟩

/-! ## 5. Kernel-Reducible Smoke Checks & Axiom Hygiene Audit (`<= std3`) -/

private def bridgeSmokeAdd : TFlatFn :=
  { name := "smoke_add"
    as := [.bits 32, .bits 32]
    rs := [.bits 32]
    body :=
      .let_ ⟨.add (.bits 32), (.var 1, .var 0, ())⟩
        (.ret (.var 0, ())) }

private def bridgeSmokeLoop : TFlatFn :=
  { name := "smoke_loop"
    as := [.bits 32]
    rs := [.bits 32]
    body :=
      .group (sig := [[.bits 32, .bits 32]])
        (.cons
          (.let_ ⟨.cmp .eq (.bits 32) .bool rfl, (.var 1, .imm 0#32, ())⟩
            (.jnz (.var 0)
              (.ret (.var 1, ()))
              (.call "smoke_add" (as := [.bits 32, .bits 32]) [.bits 32] (.var 1, .imm 1#32, ())
                (.let_ ⟨.sub (.bits 32), (.var 3, .imm 1#32, ())⟩
                  (.jump (ts := [.bits 32, .bits 32]) 0 (.var 0, .var 1, ()))))))
          .nil)
        (.jump (ts := [.bits 32, .bits 32]) 0 (.var 0, .imm 0#32, ())) }

private def bridgeSmokeMod : List TFlatFn := [bridgeSmokeAdd, bridgeSmokeLoop]

example : (bridgeSmokeMod.all fun f => noStoresFlat f.body) = true := rfl

example :
    (match compileTFlatModuleToBytes [bridgeSmokeAdd] with
     | some (img, entries, bounds) =>
       allStoresFullWord img &&
       (lookupOffset entries "smoke_add" == some 0) &&
       (lookupOffset bounds "smoke_add" == some 16)
     | none => false) = true := rfl

private theorem nat_repr_0 : Nat.repr 0 = "0" := by
  rw [Nat.repr_of_lt (by decide), Nat.digitChar_eq_zero.mpr rfl]; rfl

private theorem nat_repr_1 : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by decide), Nat.digitChar_eq_one.mpr rfl]; rfl

example :
    (match compileTFlatModuleToBytes bridgeSmokeMod with
     | some (img, entries, bounds) =>
       allStoresFullWord img &&
       (img.size == 208) &&
       (lookupOffset entries "smoke_add" == some 0) &&
       (lookupOffset entries "smoke_loop" == some 48) &&
       (lookupOffset bounds "smoke_add" == some 16) &&
       (lookupOffset bounds "smoke_loop" == some 64)
     | none => false) = true := by
  dsimp only [compileTFlatModuleToBytes]
  have hchk : checkTFlatModule bridgeSmokeMod = true := rfl
  rw [hchk]
  simp only [↓reduceIte]
  have hprog : ∃ p, compileTFlatModule bridgeSmokeMod = some p ∧
      (match assembleProg p with
       | some (img, entries) =>
         allStoresFullWord img &&
         (img.size == 208) &&
         (lookupOffset entries "smoke_add" == some 0) &&
         (lookupOffset entries "smoke_loop" == some 48) &&
         (lookupOffset (moduleStackBounds bridgeSmokeMod) "smoke_add" == some 16) &&
         (lookupOffset (moduleStackBounds bridgeSmokeMod) "smoke_loop" == some 64)
       | none => false) = true := by
    have hcm : compileTFlatModule bridgeSmokeMod = some _ := rfl
    refine ⟨_, hcm, ?_⟩
    simp only [mkBlockLabel, List.length_singleton, Nat.zero_add, nat_repr_0, nat_repr_1]
    t_kernel_rfl
  obtain ⟨p, hp, hres⟩ := hprog
  rw [hp]
  dsimp only
  cases hasm : assembleProg p with
  | none => rw [hasm] at hres; cases hres
  | some res => rw [hasm] at hres; exact hres

/-- info: 'LeanQbe.T.Rv32.compileRv32_byteSem_sound_aligned' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileRv32_byteSem_sound_aligned

/-- info: 'LeanQbe.T.Rv32.compileRv32_byteSem_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileRv32_byteSem_sound

/-- info: 'LeanQbe.T.Rv32.compileRv32_byteSem_sound_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileRv32_byteSem_sound_of_check

/-- info: 'LeanQbe.T.Rv32.compileRv32_byteSem_sound_phoas' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileRv32_byteSem_sound_phoas

/-- info: 'LeanQbe.T.Rv32.compileRv32_byteSem_sound_single_phoas_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileRv32_byteSem_sound_single_phoas_of_check

/-- info: 'LeanQbe.T.Rv32.compileRv32_byteSem_sound_framed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileRv32_byteSem_sound_framed

/-- info: 'LeanQbe.T.Rv32.byteEventually_frame_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms byteEventually_frame_mem

end LeanQbe.T.Rv32
