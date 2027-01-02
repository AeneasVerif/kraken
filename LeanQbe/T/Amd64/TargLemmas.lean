module

public import LeanQbe.T.Amd64.Targ
public import LeanQbe.T.MainLemmas
import LeanQbe.T.RegaLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Amd64.IselLemmas5
import LeanQbe.T.Amd64.IselZeroLemmas
import LeanQbe.T.Amd64.IselVecLemmas3
import LeanQbe.T.Amd64.FrameLemmas
import LeanQbe.T.Amd64.BlockLayoutLemmas
import LeanQbe.T.Amd64.FoldLoadMulxHostLemmas
import LeanQbe.T.Amd64.FoldLoadMulxLemmas

/-!
# SysV x64 `LabelClean`, `TargetLayout`, `TargetInit`, & Concrete Lifting

* `x64LabelClean : Rega.LabelClean x64Target.toIsa`: discharges compiler-side label uniqueness
  structurally via all verified `NoLab` theorems from `Amd64/{Isel,IselVec,Frame}Lemmas*`.
* `x64Layout : TargetLayout x64Target`: concrete `Host.ofLayout` using 4-byte uniform layout
  starting at `0x1000`.
* `x64Init : TargetInit x64Target 2048 8192`: concrete SysV ABI initial machine state across
  arbitrary legal argument signatures (`bool`, `bits`, and `128`-bit SIMD vectors) with stack
  below `sp0 = 0x0ff8#64`, `ra0 = 0x1234` at `0x0ff8#64`, and payload bytes at `0x1000#64`.
* `x64_of_call`, `x64_of_call_emp`, `x64_of_returns`, `x64_of_returns_emp`: project
  `x64Target.FnSpec` to concrete `Kraken.X64` `step1 Host.exe` postconditions.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false

public section

namespace LeanQbe.T.Amd64

open Std Std.ExtHashMap
open LeanQbe.T Kraken.X64

/-! ## 1. Structural `Rega.LabelClean x64Target.toIsa` -/

/-- No x64 instruction-selection or frame snippet ever emits a `.label` directive, and
`Kraken.Directive.label` is injective. -/
theorem x64LabelClean : Rega.LabelClean x64Target.toIsa where
  label_inj _ _ h := Kraken.Directive.label.inj h
  mov d s l := x64Gpr_mov_noLab d s l
  movi d bv l := x64Gpr_movi_noLab d bv l
  setcc d cc l := x64Gpr_setcc_noLab d cc l
  jmp tgt l := x64Gpr_jmp_noLab tgt l
  jcc cc tgt l := x64Gpr_jcc_noLab cc tgt l
  jnzGpr r tgt l := x64Gpr_jnzGpr_noLab r tgt l
  jnzGprInv _ r inv tgt h l := Option.some.inj h ▸ x64Gpr_jnzGprInv_noLab r inv tgt l
  op _ _ _ _ _ _ h l := x64Gpr_op_noLab h l
  testOp _ _ _ _ _ _ _ h l := x64Gpr_testOp_noLab h l
  testJcc _ _ _ _ _ _ _ h l := x64Gpr_testJcc_noLab h l
  cmpMem _ _ _ _ _ _ _ h l := x64Gpr_cmpMem_noLab h l
  testMem _ _ _ _ _ _ _ h l := x64Gpr_testMem_noLab h l
  loadSext _ _ _ _ _ _ h l := x64Gpr_loadSext_noLab h l
  aluMem _ _ _ _ _ _ _ _ h l := x64Gpr_aluMem_noLab h l
  jnzMem _ _ _ _ _ h l := x64Gpr_jnzMem_noLab h l
  rmwMem _ _ _ _ _ _ h l := x64Gpr_rmwMem_noLab h l
  leaArith _ _ _ _ _ _ _ _ h l := x64Gpr_leaArith_noLab h l
  moviDeadFlags _ d c h l := Option.some.inj h ▸ x64Gpr_moviDeadFlags_noLab d c l
  storeScr _ _ _ _ _ _ _ _ h1 h2 l := x64Gpr_storeScr_noLab ((Option.some.inj h1).symm ▸ h2) l
  loadScr _ _ _ _ _ _ _ _ h1 h2 l := x64Gpr_loadScr_noLab ((Option.some.inj h1).symm ▸ h2) l
  opScr _ _ _ _ _ _ _ _ _ _ _ h1 h2 l := x64Gpr_opScr_noLab ((Option.some.inj h1).symm ▸ h2) l
  opAddrScr _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 l :=
    x64Gpr_opAddrScr_noLab ((Option.some.inj h1).symm ▸ h2) l
  cmpMemAddrScr _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 l :=
    x64Gpr_cmpMemAddrScr_noLab ((Option.some.inj h1).symm ▸ h2) l
  testMemZextIdx _ _ _ _ _ _ _ _ _ _ _ h1 h2 l :=
    x64Gpr_testMemZextIdx_noLab ((Option.some.inj h1).symm ▸ h2) l
  testOpScr _ _ _ _ _ _ _ _ _ _ h1 h2 l :=
    x64Gpr_testOpScr_noLab ((Option.some.inj h1).symm ▸ h2) l
  testMemScr _ _ _ _ _ _ _ _ _ _ h1 h2 l :=
    x64Gpr_testMemScr_noLab ((Option.some.inj h1).symm ▸ h2) l
  load _ _ _ _ _ h l := x64Gpr_load_noLab h l
  store _ _ _ _ _ h l := x64Gpr_store_noLab h l
  clearFlags l := x64Gpr_clearFlags_noLab l
  vmov w d s l := x64Vmov_noLab w d s l
  vmovi _ _ _ _ h l := x64Vmovi_noLab h l
  vslotSt w i s l := x64VslotSt_noLab w i s l
  vslotLd w d i l := x64VslotLd_noLab w d i l
  vop _ _ _ vh _ _ h l := x64Vop_noLab (vh := vh) h l
  vload _ _ _ _ _ h l := x64Vload_noLab h l
  vstore _ _ _ _ _ h l := x64Vstore_noLab h l
  vffmaMem _ _ _ _ _ _ _ _ hfn h l := x64EmitFmaMem_noLab ((Option.some.inj hfn).symm ▸ h) l
  vfcvtMem _ _ _ _ _ _ _ hfn h l := x64EmitVfcvtMem_noLab ((Option.some.inj hfn).symm ▸ h) l
  fcmpJcc _ _ _ _ _ _ _ _ _ hfn h l := x64EmitF64CmpJcc_noLab ((Option.some.inj hfn).symm ▸ h) l
  prologue := x64Prologue_noLab
  epilogue := x64Epilogue_noLab
  enterFn _ nslots saved h l := Option.some.inj h ▸ x64PushPrologue_noLab nslots saved l
  leaveFn _ nslots saved h l := Option.some.inj h ▸ x64PopEpilogue_noLab nslots saved l
  slotSt := x64SlotSt_noLab
  slotLd := x64SlotLd_noLab
  canonAbi := x64CanonAbi_noLab
  call := x64Call_noLab
  callTable _ tblName hr l := Option.some.inj hr ▸ x64CallTable_noLab tblName .rax l
  preCallVzero _ hvz _ := nomatch hvz
  epilogueVzero _ hvz l := Option.some.inj hvz ▸ x64VzeroUpper_noLab l
  roAddr _ rd sym hfn l := Option.some.inj hfn ▸ x64SymAddr_noLab sym rd l
  spOff _ rd off h l := Option.some.inj h ▸ x64SpOff_noLab rd off l
  callInd _ _ hr hfn l := by cases hr; cases hfn; exact x64CallReg_noLab .rax l
  fnAddr _ rd sym hfn l := Option.some.inj hfn ▸ x64SymAddr_noLab sym rd l
  exitJmp := x64ExitJmp_noLab
  ret := x64Ret_noLab
  postPair_label_mem := fun ds fn l h0 h =>
    x64LayoutDirs_label_mem_or_syn ds fn l h0 ((label_mem_foldLoadMulxDirs_iff _ l).mp h)
  postPair_labelsUnique := fun ds hu =>
    foldLoadMulxDirs_labelsUnique _ (x64LayoutDirs_labelsUnique ds hu)

/-- `x64Target`'s post-lowering `foldLoadMulxDirs ∘ x64LayoutDirs` (X4 block placement +
dead-register `mov mem, r; mulx r, lo, hi` load-folding) pass preserves labels and soundness. -/
instance x64PostPairOk : PostPairOk x64Target where
  label_mem _ ds l h :=
    (label_mem_foldLoadMulxDirs_iff (x64LayoutDirs ds) l).mpr
      (x64LayoutDirs_label_mem_of_mem ds l h)
  lowerFn_correct _ := x64_lowerFn_layout_fold_correct x64LabelClean

/-- Tables-aware sibling of `x64PostPairOk.lowerFn_correct` for
`foldLoadMulxDirs ∘ x64LayoutDirs`. -/
theorem x64_postPair_lowerFn_tables_correct
    (host : x64Mach.Host) (hints : x64Target.toIsa.Hints) (E : Rega.Ext)
    (tables : List CallTable) (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn x64Target.toIsa hints E f tables = .ok origCode)
    (hc : (x64Target.toIsa.postPair origCode).IsInfixAt (x64Mach.prog host) k₀)
    (hu : x64Target.LabelsUnique host) (hfr : Rega.effFrame x64Target.toIsa hints E tables ≤ n)
    (hn : n + x64Frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      x64Target.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame x64Target.toIsa hints E tables + x64Frame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → x64Target.Defined host g ∧ nX ≤ n)
    (htables : x64Target.TablesOk host tables) :
    x64Target.FnSpec host f.name (Func.spec Γ f.body) n nX :=
  x64_lowerFn_layout_fold_tables_correct x64LabelClean host hints E tables f Γ n nX bound
    hwf hl hc hu hfr hn hcal hex htables

/-- Generalized SLRO + tables + `.fnAddr`/`.callInd` soundness for `x64Target.toIsa.postPair`. -/
theorem x64_postPair_lowerFn_gen_correct
    (host : x64Mach.Host) (hints : x64Target.toIsa.Hints) (E : Rega.Ext)
    (tables : List CallTable) (ro : RoState) (f : Fn) (Γ : Env) (Ψ : CodeSpecEnv)
    (n nX indBound : Nat) (bound : Sym → Nat)
    {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn x64Target.toIsa hints E f tables = .ok origCode)
    (hc : (x64Target.toIsa.postPair origCode).IsInfixAt (x64Mach.prog host) k₀)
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
  x64_lowerFn_layout_fold_gen_correct x64LabelClean host hints E tables ro f Γ Ψ n nX indBound
    bound hwf hl hc hu hfr hn hcal hex htables hro hca hcs

/-- Tables + SLRO `.rodata` sibling of `x64PostPairOk.lowerFn_correct` for
`foldLoadMulxDirs ∘ x64LayoutDirs`. -/
theorem x64_postPair_lowerFn_tables_ro_correct
    (host : x64Mach.Host) (hints : x64Target.toIsa.Hints) (E : Rega.Ext)
    (tables : List CallTable) (ro : RoState) (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn x64Target.toIsa hints E f tables = .ok origCode)
    (hc : (x64Target.toIsa.postPair origCode).IsInfixAt (x64Mach.prog host) k₀)
    (hu : x64Target.LabelsUnique host) (hfr : Rega.effFrame x64Target.toIsa hints E tables ≤ n)
    (hn : n + x64Frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      x64Target.FnSpecRo host ro g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame x64Target.toIsa hints E tables + x64Frame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → x64Target.Defined host g ∧ nX ≤ n)
    (htables : x64Target.TablesOk host tables) (hro : x64Target.RoAddrOk host ro) :
    x64Target.FnSpecRo host ro f.name (Func.specRo ro Γ f.body) n nX :=
  x64_lowerFn_layout_fold_tables_ro_correct x64LabelClean host hints E tables ro f Γ n nX bound
    hwf hl hc hu hfr hn hcal hex htables hro

/-! ## 2. Concrete Kraken x64 `TargetLayout` -/

/-- Uniform x64 layout: 4 bytes per instruction, 0 bytes per label, base address `0x1000`. -/
@[expose, instance_reducible] def x64UniformLayout : LayoutSpec where
  start := 0x1000
  instrSize _ := 4
  instrSize_pos _ := Nat.zero_lt_succ 3

/-- Size per x64 directive under `x64UniformLayout`. -/
@[expose, reducible] def x64DirSize (d : Directive) : Nat :=
  Kraken.Directive.casesOn d (fun _ => 4) (fun _ => 0) (fun arr => arr.size) (fun bytes _ => bytes)
    (fun _ _ => 0) (fun _ => 4) (fun bytes => bytes)

/-- Kernel-reducible check that laying out `p` under `x64UniformLayout` fits in `2 ^ 64` bytes. -/
@[expose] def x64ProgSmall (p : List Directive) : Bool :=
  decide ((p.map x64DirSize).sum < 2 ^ 64)

private theorem size_map_x64UniformLayout :
    ∀ (xs : List Directive) (k : Nat),
      ((xs.mapIdx fun i d =>
          ({ directive := d, size := x64UniformLayout.size d (k + i) } :
            Kraken.Sized Directive)).map (·.size)) =
        xs.map x64DirSize
  | [], _ => rfl
  | d :: xs, k => by
    rw [List.mapIdx_cons, List.map_cons, List.map_cons]
    have hd : x64UniformLayout.size d (k + 0) = x64DirSize d := by cases d <;> rfl
    have hrest :
        (xs.mapIdx fun i d' =>
          ({ directive := d', size := x64UniformLayout.size d' (k + (i + 1)) } :
            Kraken.Sized Directive)) =
        xs.mapIdx fun i d' =>
          ({ directive := d', size := x64UniformLayout.size d' ((k + 1) + i) } :
            Kraken.Sized Directive) := by
      congr 1; funext i d'; rw [show k + (i + 1) = (k + 1) + i from by omega]
    rw [hd, hrest, size_map_x64UniformLayout xs (k + 1)]

theorem x64UniformLayout_small (p : List Directive) (h : x64ProgSmall p = true) :
    (x64UniformLayout.apply p).sizeBefore p.length < 2 ^ 64 := by
  have hs : (x64UniformLayout.apply p).sizeBefore p.length = (p.map x64DirSize).sum := by
    simp only [Kraken.Executable.sizeBefore, Kraken.LayoutSpec.apply_eq]
    rw [List.take_of_length_le (by simp)]
    simpa using congrArg List.sum (size_map_x64UniformLayout p 0)
  rw [hs]
  exact of_decide_eq_true h

@[expose] def x64LabelOf? (d : Directive) : Option String :=
  Kraken.Directive.casesOn d (fun _ => none) (fun l => some l) (fun _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ => none) (fun _ => none)

theorem x64_definedLabels_eq (prog : List Directive) :
    _root_.Program.definedLabels prog = prog.filterMap x64LabelOf? := by
  induction prog with
  | nil => rfl
  | cons d ds ih =>
    cases d <;> first | exact ih | exact congrArg (_ :: ·) ih

/-- Concrete x64 host layout (`Host.ofLayout` with `x64UniformLayout` and `labelsNodupBy`). -/
@[expose] def x64Layout : TargetLayout x64Target where
  labelsNodup := labelsNodupBy x64LabelOf?
  progSmall := x64ProgSmall
  layoutOf prog h := .ofLayout prog x64UniformLayout (x64UniformLayout_small prog h)
  prog_layoutOf _ _ := rfl
  labelsUnique_layoutOf {prog} h hnd :=
    letI : Host := .ofLayout prog x64UniformLayout (x64UniformLayout_small prog h)
    Host.labelsUnique_of_nodup
      ((x64_definedLabels_eq prog).symm ▸ labelsNodupBy_nodup x64LabelOf? hnd)

private theorem int64_eq_of_toBitVec {a b : Int64} (h : a.toBitVec = b.toBitVec) : a = b := by
  rw [← Int64.ofBitVec_toBitVec a, ← Int64.ofBitVec_toBitVec b, h]

private theorem int64_ofNat_toBitVec (n : Nat) : (Int64.ofNat n).toBitVec = BitVec.ofNat 64 n :=
  rfl

private theorem flatMap_x64TableSlot_length :
    ∀ ts : List Sym, (ts.flatMap x64TableSlot).length = 2 * ts.length
  | [] => rfl
  | _ :: rest => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      flatMap_x64TableSlot_length rest]
    change 2 + 2 * rest.length = 2 * (rest.length + 1)
    omega

private theorem flatMap_x64TableSlot_getElem? :
    ∀ (ts : List Sym) (j : Nat) (hj : j < ts.length),
      (ts.flatMap x64TableSlot)[2 * j]? = some (x64JmpD ts[j]) ∧
      (ts.flatMap x64TableSlot)[2 * j + 1]? = some (x64NopD 3)
  | [], _, hj => by simp at hj
  | f :: rest, 0, _ => by
    simp [x64TableSlot, emitClean, x64JmpD, x64NopD]
  | f :: rest, j + 1, hj => by
    have hj' : j < rest.length := by simp at hj; omega
    have ih := flatMap_x64TableSlot_getElem? rest j hj'
    simpa [List.flatMap_cons, x64TableSlot, emitClean,
      show 2 * (j + 1) = (2 * j) + 2 by omega,
      show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega] using ih

/-- Generic 8-byte-stride trampoline soundness for any Kraken x86-64 `Host` (`<= std3`):
if `h` has unique labels and every `tbl ∈ tables` sits at some directive index `k` with
`.label tbl.name` followed by `tbl.targets.length` pairs `[x64JmpD f_j, x64NopD 3]` whose layout
sizes sum to `8`, then `x64Target.TablesOk h tables` holds. -/
theorem x64_tablesOk_of_slot_step (h : _root_.Host) (tables : List CallTable)
    (hu : @_root_.Host.LabelsUnique h)
    (hslots : ∀ tbl ∈ tables, ∃ k : Nat,
      h.prog[k]? = some (.label tbl.name) ∧
      ∀ (j : Nat) (hj : j < tbl.targets.length),
        let f := tbl.targets[j]
        h.prog[k + 1 + 2 * j]? = some (x64JmpD f) ∧
        h.prog[k + 1 + 2 * j + 1]? = some (x64NopD 3) ∧
        h.layout.size (k + 1 + 2 * j) +
          h.layout.size (k + 1 + 2 * j + 1) = 8) :
    x64Target.TablesOk h tables := by
  letI : _root_.Host := h
  intro tbl htbl i f hi
  dsimp only
  intro s
  obtain ⟨hi_lt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨k, hk, hslot⟩ := hslots tbl htbl
  have hlbl : Kraken.Labels.label! tbl.name = h.addrOf k :=
    _root_.Host.label!_eq_addrOf_of_unique hu hk
  have haddr : ∀ m, m ≤ tbl.targets.length →
      h.addrOf (k + 1 + 2 * m) = h.addrOf k + Int64.ofNat (8 * m) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero]
      have hs := _root_.Host.addrOf_succ hk
      have hsz : h.layout.size k = 0 := by
        rw [← Kraken.Layout.toLayout_toSpec h.layout, Kraken.LayoutSpec.toLayout_size _ hk]
        rfl
      simpa [hsz] using hs
    | succ m' ih =>
      have hm' : m' < tbl.targets.length := by omega
      obtain ⟨hjmp, hnop, hsum⟩ := hslot m' hm'
      have h1 := _root_.Host.addrOf_succ hjmp
      have h2 := _root_.Host.addrOf_succ hnop
      rw [show k + 1 + 2 * (m' + 1) = (k + 1 + 2 * m' + 1) + 1 by omega,
        h2, h1, ih (Nat.le_of_lt hm')]
      apply int64_eq_of_toBitVec
      simp only [Int64.toBitVec_add, int64_ofNat_toBitVec]
      have hadd : BitVec.ofNat 64 (h.layout.size (k + 1 + 2 * m')) +
          BitVec.ofNat 64 (h.layout.size (k + 1 + 2 * m' + 1)) =
          BitVec.ofNat 64 8 := by
        rw [← BitVec.ofNat_add, hsum]
      rw [BitVec.add_assoc, hadd, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1
  have hslot_addr : h.addrOf (k + 1 + 2 * i) =
      Int64.ofBitVec ((hostLabel h tbl.name).toBitVec + BitVec.ofNat 64 (8 * i)) := by
    rw [haddr i (Nat.le_of_lt hi_lt), show hostLabel h tbl.name = h.addrOf k from hlbl]
    apply int64_eq_of_toBitVec
    simp [Int64.toBitVec_add]
  have hjmp := (hslot i hi_lt).1
  have hinf : (x64Frame.exitJmp tbl.targets[i]).IsInfixAt (x64Mach.prog h) (k + 1 + 2 * i) :=
    List.isInfixAt_iff_getElem?.mpr fun idx hidx => by
      cases idx with
      | zero => simpa [x64Frame, emitClean, x64JmpD] using hjmp
      | succ _ => simp [emitClean] at hidx
  have hrun := x64_frameSpec.exitJmp_spec (h := h) (k := k + 1 + 2 * i) (sym := tbl.targets[i])
    (s := s) (post := fun st => x64Target.mach.pc st = x64Target.mach.labelAddr h tbl.targets[i] ∧
      x64Target.mach.Frame x64Target.gpr.condReads s (x64Target.mach.data st)
        x64Target.frame.scratch [] FlagMask.none ∧
      x64Target.mach.mem (x64Target.mach.data st) = x64Target.mach.mem s)
    hinf (fun s' hfr hmem => Eventually.done _ ⟨rfl, hfr, hmem⟩)
  simpa [Machine.Run, x64Target, x64Frame, hslot_addr] using hrun

/-- Under `x64UniformLayout` (`4 + 4 = 8` bytes per `[x64JmpD f, x64NopD 3]` slot), any
label-unique host embedding `x64EmitTable tbl` for every `tbl ∈ tables` satisfies
`x64Target.TablesOk h tables`. -/
theorem x64_tablesOk_of_uniformLayout (h : _root_.Host) (tables : List CallTable)
    (hlay : h.layout.toSpec = x64UniformLayout) (hu : @_root_.Host.LabelsUnique h)
    (hemit : ∀ tbl ∈ tables, ∃ k : Nat, (x64EmitTable tbl).IsInfixAt h.prog k) :
    x64Target.TablesOk h tables := by
  refine x64_tablesOk_of_slot_step h tables hu fun tbl htbl => ?_
  obtain ⟨k, hinf⟩ := hemit tbl htbl
  have hlen : (x64EmitTable tbl).length = 1 + 2 * tbl.targets.length := by
    simp only [x64EmitTable, List.length_cons, flatMap_x64TableSlot_length]; omega
  refine ⟨k, ?_, fun j hj => ?_⟩
  · have h0 := List.isInfixAt_iff_getElem?.mp hinf 0 (by simp [x64EmitTable])
    simpa [x64EmitTable] using h0
  · have ⟨hg1, hg2⟩ := flatMap_x64TableSlot_getElem? tbl.targets j hj
    have hi1 := List.isInfixAt_iff_getElem?.mp hinf (1 + 2 * j) (by rw [hlen]; omega)
    have hi2 := List.isInfixAt_iff_getElem?.mp hinf (1 + 2 * j + 1) (by rw [hlen]; omega)
    have he1 : (x64EmitTable tbl)[1 + 2 * j]'(by rw [hlen]; omega) = x64JmpD tbl.targets[j] := by
      have hg : (x64EmitTable tbl)[1 + 2 * j]? = some (x64JmpD tbl.targets[j]) := by
        simpa [x64EmitTable, show 1 + 2 * j = (2 * j) + 1 by omega] using hg1
      rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at hg
      exact Option.some.inj hg
    have he2 : (x64EmitTable tbl)[1 + 2 * j + 1]'(by rw [hlen]; omega) = x64NopD 3 := by
      have hg : (x64EmitTable tbl)[1 + 2 * j + 1]? = some (x64NopD 3) := by
        simpa [x64EmitTable, show 1 + 2 * j + 1 = (2 * j + 1) + 1 by omega] using hg2
      rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at hg
      exact Option.some.inj hg
    have hg_jmp : h.prog[k + 1 + 2 * j]? = some (x64JmpD tbl.targets[j]) := by
      rwa [← Nat.add_assoc, he1] at hi1
    have hg_nop : h.prog[k + 1 + 2 * j + 1]? = some (x64NopD 3) := by
      rw [show k + 1 + 2 * j + 1 = k + (1 + 2 * j + 1) by omega, hi2, he2]
    refine ⟨hg_jmp, hg_nop, ?_⟩
    have hs1 : h.layout.size (k + 1 + 2 * j) = 4 := by
      rw [← Kraken.Layout.toLayout_toSpec h.layout, Kraken.LayoutSpec.toLayout_size _ hg_jmp, hlay]
      rfl
    have hs2 : h.layout.size (k + 1 + 2 * j + 1) = 4 := by
      rw [← Kraken.Layout.toLayout_toSpec h.layout, Kraken.LayoutSpec.toLayout_size _ hg_nop, hlay]
      rfl
    omega

/-! ## 3. Concrete Initial Machine State (`x64Init : TargetInit x64Target 2048 8192`) -/

/-- `n`-byte zero stack below `rsp = sp0`, return address `ra` at `sp0`, and payload `bs`
at `sp0 + 8`. -/
@[expose] def x64InitMemAt (sp0 : BitVec 64) (n : Nat) (ra : Int64) (bs : List UInt8) : Mem 64 :=
  ((stackZeros n ++ Int.toBytes 8 ra.toBitVec.toInt) ++ bs).At (sp0 - BitVec.ofNat 64 n)

/-- `n`-byte zero stack below `rsp = 0x0ff8`, return address `ra` at `0x0ff8`, and payload `bs`
at `0x1000`. -/
@[expose] def x64InitMem (n : Nat) (ra : Int64) (bs : List UInt8) : Mem 64 :=
  x64InitMemAt 0x0ff8#64 n ra bs

theorem x64InitMem_entry (n : Nat) (ra : Int64) (bs : List UInt8)
    (hn : n ≤ 2048) (hbs : bs.length ≤ 8192) :
    x64InitMem n ra bs =⋆
      Eq (bs.At 0x1000#64) ⋆ x64Target.Entry 0x0ff8#64 ra n ⋆ Std.ExtHashMap.emp := by
  let raBytes : List UInt8 := Int.toBytes 8 ra.toBitVec.toInt
  have hra : raBytes.length = 8 := Int.toBytes_length 8 _
  have hzs : (stackZeros n).length = n := stackZeros_length n
  have hsp : (0x0ff8#64 - BitVec.ofNat 64 n) + BitVec.ofNat 64 n = 0x0ff8#64 :=
    BitVec.sub_add_cancel _ _
  have h1000 : (0x0ff8#64 : BitVec 64) + BitVec.ofNat 64 8 = 0x1000#64 := by decide
  have hlen1 : (stackZeros n).length + (raBytes ++ bs).length ≤ 2 ^ 64 := by
    rw [hzs, List.length_append, hra]
    exact Nat.le_trans (Nat.add_le_add hn (Nat.add_le_add_left hbs 8)) (by decide)
  have hlen2 : raBytes.length + bs.length ≤ 2 ^ 64 := by
    rw [hra]
    exact Nat.le_trans (Nat.add_le_add_left hbs 8) (by decide)
  have h1 : Eq ((stackZeros n ++ (raBytes ++ bs)).At (0x0ff8#64 - BitVec.ofNat 64 n)) =
      (Eq ((stackZeros n).At (0x0ff8#64 - BitVec.ofNat 64 n)) ⋆
        Eq ((raBytes ++ bs).At 0x0ff8#64)) := by
    have e := Mem.At_append_sep (stackZeros n) (raBytes ++ bs) (0x0ff8#64 - BitVec.ofNat 64 n) hlen1
    rwa [hzs, hsp] at e
  have h2 : Eq ((raBytes ++ bs).At 0x0ff8#64) =
      (Eq (raBytes.At 0x0ff8#64) ⋆ Eq (bs.At 0x1000#64)) := by
    have e := Mem.At_append_sep raBytes bs 0x0ff8#64 hlen2
    rwa [hra, h1000] at e
  have hmem : (Eq (bs.At 0x1000#64) ⋆
      (Eq ((stackZeros n).At (0x0ff8#64 - BitVec.ofNat 64 n)) ⋆ Eq (raBytes.At 0x0ff8#64)) ⋆
      Std.ExtHashMap.emp) (x64InitMem n ra bs) := by
    rw [Std.ExtHashMap.sep_emp]
    refine sep_cast (show Eq (x64InitMem n ra bs) (x64InitMem n ra bs) from rfl) ?_
    change Eq ((stackZeros n ++ raBytes ++ bs).At (0x0ff8#64 - BitVec.ofNat 64 n)) = _
    rw [List.append_assoc, h1, h2]
    ac_rfl
  have hsub : ∀ m, (Eq ((stackZeros n).At (0x0ff8#64 - BitVec.ofNat 64 n)) ⋆
      Eq (raBytes.At 0x0ff8#64)) m → x64Target.Entry 0x0ff8#64 ra n m := by
    intro m hm
    dsimp only [Target.Entry, x64Target, x64FrameTarget, x64FramePreds]
    exact sep_mono (fun _ hm' => ⟨stackZeros n, hzs, hm'.symm⟩) hm
  exact sep_mono_mid hsub hmem

/-- Encode typed ABI scalar argument value into a 64-bit register word. -/
def valToGpr : (t : Ty) → Val t → BitVec 64
  | .bool, b => BitVec.ofNat 64 b.toNat
  | .bits _, v => v.setWidth 64
  | _, _ => 0

/-- Populate SysV x64 GPR and vector argument registers with `rsp = sp0`. -/
def setX64AbiRegsAt (sp0 : BitVec 64) :
    {ts : List Ty} → Tup (AbiReg Reg64 RegMm) ts → Tup Val ts → Reg64s × RegZmms
  | [], _, _ => ({ rsp := UInt64.ofBitVec sp0 }, {})
  | t :: _, (loc, locs), (v, vs) =>
    let p := setX64AbiRegsAt sp0 locs vs
    match loc with
    | .gpr r => (p.1.set64 r (valToGpr t v), p.2)
    | .vec vr => (p.1, p.2.set512 vr ((toBits t v).setWidth 512))

/-- Populate SysV x64 GPR and vector argument registers with `rsp = 0x0ff8`. -/
def setX64AbiRegs :
    {ts : List Ty} → Tup (AbiReg Reg64 RegMm) ts → Tup Val ts → Reg64s × RegZmms :=
  setX64AbiRegsAt 0x0ff8#64

private theorem x64AbiVec_size_le_512 {t : Ty} (h : x64Vec.isAbiVec t = true) :
    t.size ≤ 512 := by
  simp only [x64IsAbiVec, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with rfl | ⟨_, h128⟩
  · decide
  · omega

private theorem x64SetWidth_512_cancel {n : Nat} (hn : n ≤ 512) (x : BitVec n) :
    (x.setWidth 512).setWidth n = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [show (i : Nat) < 512 by omega, hi]

private theorem x64AssignSig_cons {t : Ty} {ts : List Ty} {loc : AbiReg Reg64 RegMm t}
    {locs : Tup (AbiReg Reg64 RegMm) ts} {gs : List Reg64} {vs : List RegMm}
    (h : x64Target.toIsa.assignSig (t :: ts) gs vs = some (loc, locs)) :
    match loc with
    | .gpr r => ∃ gs', gs = r :: gs' ∧ x64Target.toIsa.assignSig ts gs' vs = some locs ∧
        (t = .bool ∨ ∃ n, t = .bits n ∧ n ≤ 64)
    | .vec vr => ∃ vs', vs = vr :: vs' ∧
        x64Target.toIsa.assignSig ts gs vs' = some locs ∧ t.size ≤ 512 := by
  cases t with
  | bool =>
    cases gs with
    | nil => dsimp only [Isa.assignSig] at h; cases h
    | cons r0 gs' =>
      dsimp only [Isa.assignSig] at h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨locs', h', hloc⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hloc
      exact ⟨gs', rfl, h', Or.inl rfl⟩
  | bits n =>
    cases gs with
    | nil => dsimp only [Isa.assignSig] at h; cases h
    | cons r0 gs' =>
      dsimp only [Isa.assignSig] at h
      cases hbw : [8, 16, 32, 64].contains n
      · simp only [hbw, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [hbw, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨locs', h', hloc⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hloc
        have hle : n ≤ 64 := by
          simp only [List.contains_eq_mem, List.mem_cons,
            List.not_mem_nil, or_false, decide_eq_true_eq] at hbw
          rcases hbw with rfl | rfl | rfl | rfl <;> decide
        exact ⟨gs', rfl, h', Or.inr ⟨n, rfl, hle⟩⟩
  | float f =>
    cases vs with
    | nil => dsimp only [Isa.assignSig] at h; cases h
    | cons vr0 vs' =>
      dsimp only [Isa.assignSig] at h
      cases hv : x64IsAbiVec (.float f) with
      | false => simp only [hv, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hv, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨locs', h', hloc⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hloc
        exact ⟨vs', rfl, h', x64AbiVec_size_le_512 hv⟩
  | pair a b =>
    cases vs with
    | nil => dsimp only [Isa.assignSig] at h; cases h
    | cons vr0 vs' =>
      dsimp only [Isa.assignSig] at h
      cases hv : x64IsAbiVec (.pair a b) with
      | false => simp only [hv, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hv, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨locs', h', hloc⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hloc
        exact ⟨vs', rfl, h', x64AbiVec_size_le_512 hv⟩

private theorem setX64AbiRegsAt_get_rsp_aux (sp0 : BitVec 64) :
    ∀ {ts : List Ty} {locs : Tup (AbiReg Reg64 RegMm) ts} {args : Tup Val ts}
      {gs : List Reg64} {vs : List RegMm},
      .rsp ∉ gs → x64Target.toIsa.assignSig ts gs vs = some locs →
      (setX64AbiRegsAt sp0 locs args).1.get64 .rsp = sp0
  | [], (), (), _, _, _, _ => by simp [setX64AbiRegsAt, Reg64s.get64]
  | t :: ts, (loc, locs), (v, vs), gs, vs', hrsp, h => by
    have hc := x64AssignSig_cons h
    cases loc with
    | gpr r =>
      obtain ⟨gs', rfl, h', _⟩ := hc
      have hne : r ≠ .rsp := fun e => hrsp (e ▸ List.mem_cons_self)
      dsimp only [setX64AbiRegsAt]
      rw [Reg64s.get64_set64_of_ne _ _ _ _ hne]
      exact setX64AbiRegsAt_get_rsp_aux sp0 (fun hm => hrsp (List.mem_cons_of_mem _ hm)) h'
    | vec vr =>
      obtain ⟨vs'', rfl, h', _⟩ := hc
      dsimp only [setX64AbiRegsAt]
      exact setX64AbiRegsAt_get_rsp_aux sp0 hrsp h'

theorem setX64AbiRegsAt_get_rsp (sp0 : BitVec 64)
    {ts : List Ty} {locs : Tup (AbiReg Reg64 RegMm) ts} {args : Tup Val ts}
    {gs : List Reg64} {vs : List RegMm}
    (hrsp : .rsp ∉ gs) (h : x64Target.toIsa.assignSig ts gs vs = some locs) :
    (setX64AbiRegsAt sp0 locs args).1.get64 .rsp = sp0 :=
  setX64AbiRegsAt_get_rsp_aux sp0 hrsp h

private theorem x64Abi_frame {g g' : Reg64s} {vf vf' : RegZmms} :
    ∀ {ts : List Ty} {locs : Tup (AbiReg Reg64 RegMm) ts} {args : Tup Val ts}
      {gs : List Reg64} {vs : List RegMm},
      (∀ r ∈ gs, g'.get64 r = g.get64 r) → (∀ vr ∈ vs, vf'.get512 vr = vf.get512 vr) →
      x64Target.toIsa.assignSig ts gs vs = some locs →
      TRel (fun t loc val => AbiReg.casesOn loc
        (fun r => AbiGprHolds (g.get64 r) t val)
        (fun vr => VecHolds (vf.get512 vr) t val)) locs args →
      TRel (fun t loc val => AbiReg.casesOn loc
        (fun r => AbiGprHolds (g'.get64 r) t val)
        (fun vr => VecHolds (vf'.get512 vr) t val)) locs args
  | [], (), (), _, _, _, _, _, _ => .nil
  | _ :: _, (loc, _), (_, _), _, _, hg, hv, h, hrel => by
    cases hrel with
    | cons h1 h2 =>
      have hc := x64AssignSig_cons h
      cases loc with
      | gpr r =>
        obtain ⟨_, rfl, h', _⟩ := hc
        exact .cons (by simpa [hg r List.mem_cons_self] using h1)
          (x64Abi_frame (fun x hm => hg x (List.mem_cons_of_mem _ hm)) hv h' h2)
      | vec vr =>
        obtain ⟨_, rfl, h', _⟩ := hc
        exact .cons (by simpa [hv vr List.mem_cons_self] using h1)
          (x64Abi_frame hg (fun x hm => hv x (List.mem_cons_of_mem _ hm)) h' h2)

private theorem setX64AbiRegsAt_holds_aux (sp0 : BitVec 64) :
    ∀ {ts : List Ty} {locs : Tup (AbiReg Reg64 RegMm) ts} {args : Tup Val ts}
      {gs : List Reg64} {vs : List RegMm},
      gs.Nodup → vs.Nodup → x64Target.toIsa.assignSig ts gs vs = some locs →
      TRel (fun t loc val => AbiReg.casesOn loc
        (fun r => AbiGprHolds ((setX64AbiRegsAt sp0 locs args).1.get64 r) t val)
        (fun vr => VecHolds ((setX64AbiRegsAt sp0 locs args).2.get512 vr) t val)) locs args
  | [], (), (), _, _, _, _, _ => .nil
  | t :: ts, (loc, locs), (v, vs), gs, vs', hgs, hvs, h => by
    have hc := x64AssignSig_cons h
    cases loc with
    | gpr r =>
      obtain ⟨gs', rfl, h', hty⟩ := hc
      obtain ⟨hnmem, hgs'⟩ := List.nodup_cons.mp hgs
      have hhead :
          AbiGprHolds
            ((setX64AbiRegsAt sp0 (ts := t :: ts) (AbiReg.gpr r, locs) (v, vs)).1.get64 r)
            t v := by
        rcases hty with rfl | ⟨n, rfl, hn⟩
        · dsimp only [setX64AbiRegsAt, valToGpr, AbiGprHolds]
          simp
        · dsimp only [setX64AbiRegsAt, valToGpr, AbiGprHolds]
          simp [hn]
      refine .cons hhead
        (x64Abi_frame ?_ (fun _ _ => rfl) h' (setX64AbiRegsAt_holds_aux sp0 hgs' hvs h'))
      intro x hx
      dsimp only [setX64AbiRegsAt]
      exact Reg64s.get64_set64_of_ne _ _ _ _ (fun e => hnmem (e ▸ hx))
    | vec vr =>
      obtain ⟨vs'', rfl, h', hsz⟩ := hc
      obtain ⟨hnmem, hvs'⟩ := List.nodup_cons.mp hvs
      have hhead :
          VecHolds
            ((setX64AbiRegsAt sp0 (ts := t :: ts)
              (AbiReg.vec vr, locs) (v, vs)).2.get512 vr)
            t v := by
        dsimp only [setX64AbiRegsAt, VecHolds]
        simp only [RegZmms.get512_set512_same, hsz, true_and]
        exact x64SetWidth_512_cancel hsz (toBits t v)
      refine .cons hhead
        (x64Abi_frame (fun _ _ => rfl) ?_ h' (setX64AbiRegsAt_holds_aux sp0 hgs hvs' h'))
      intro x hx
      dsimp only [setX64AbiRegsAt]
      exact RegZmms.get512_set512_of_ne _ (fun (e : vr = x) => hnmem (e ▸ hx)) _

theorem setX64AbiRegsAt_holds (sp0 : BitVec 64)
    {ts : List Ty} {locs : Tup (AbiReg Reg64 RegMm) ts} {args : Tup Val ts}
    {gs : List Reg64} {vs : List RegMm}
    (hgs : gs.Nodup) (hvs : vs.Nodup) (h : x64Target.toIsa.assignSig ts gs vs = some locs) :
    TRel (fun t loc val => AbiReg.casesOn loc
      (fun r => AbiGprHolds ((setX64AbiRegsAt sp0 locs args).1.get64 r) t val)
      (fun vr => VecHolds ((setX64AbiRegsAt sp0 locs args).2.get512 vr) t val)) locs args :=
  setX64AbiRegsAt_holds_aux sp0 hgs hvs h

/-- Concrete initial `MachineData` with `n`-byte stack below `sp0`, return address `0x1234` at
`sp0`, payload `bs` at `sp0 + 8`, and SysV ABI argument registers populated from `args`. -/
@[expose] def x64InitStateAt (sp0 : BitVec 64) (n : Nat) (bs : List UInt8) {as : List Ty}
    (args : Tup Val as) : MachineData :=
  let rv : Reg64s × RegZmms :=
    Option.casesOn (x64Target.toIsa.assignArgs as)
      ({ rsp := UInt64.ofBitVec sp0 }, {})
      (fun locs => setX64AbiRegsAt sp0 locs args)
  { regs := rv.1, zmms := rv.2, dmem := x64InitMemAt sp0 n 0x1234 bs }

/-- Concrete initial `MachineData` with `n`-byte stack, return address `0x1234` at `0x0ff8#64`,
payload `bs` at `0x1000#64`, and SysV ABI argument registers populated from `args`. -/
@[expose] def x64InitState (n : Nat) (bs : List UInt8) {as : List Ty} (args : Tup Val as) :
    MachineData :=
  x64InitStateAt 0x0ff8#64 n bs args

private theorem trel_x64_imp {P Q : ∀ t, AbiReg Reg64 RegMm t → Val t → Prop}
    (h : ∀ t a v, P t a v → Q t a v)
    {ts : List Ty} {xs : Tup (AbiReg Reg64 RegMm) ts} {ys : Tup Val ts}
    (hrel : TRel P xs ys) : TRel Q xs ys := by
  induction hrel with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (h _ _ _ hx) ih

theorem x64InitStateAt_get_sp (sp0 : BitVec 64) (n : Nat) (bs : List UInt8) {as : List Ty}
    (args : Tup Val as) :
    x64Target.mach.getGpr (x64InitStateAt sp0 n bs args) x64Target.frame.sp = sp0 := by
  dsimp only [x64Target, x64Mach, x64InitStateAt]
  cases h : x64Target.toIsa.assignArgs as with
  | none => simp [Reg64s.get64]
  | some locs => exact setX64AbiRegsAt_get_rsp sp0 (by simp) h

theorem x64InitStateAt_argsIn (sp0 : BitVec 64) (n : Nat) (bs : List UInt8) {as : List Ty}
    (args : Tup Val as) (his : (x64Target.toIsa.assignArgs as).isSome) :
    x64Target.ArgsIn args (x64InitStateAt sp0 n bs args) := by
  obtain ⟨locs, hlocs⟩ := Option.isSome_iff_exists.mp his
  refine ⟨locs, hlocs, ?_⟩
  dsimp only [x64InitStateAt]; rw [hlocs]; dsimp only
  exact trel_x64_imp (fun t loc v h => by cases loc <;> exact h)
    (setX64AbiRegsAt_holds sp0 (by simp) (by simp) hlocs)

theorem x64Init_spEntry : x64Target.frameSpec.spEntry 0x0ff8#64 := by
  dsimp only [x64Target, x64FrameTarget, x64FramePreds]; decide

theorem x64Init_retsIn_singleton (v : BitVec 64) (s : MachineData)
    (h : x64Target.RetsIn (bs := [i64]) (v, ()) s) :
    x64Target.mach.getGpr s .rax = v := by
  obtain ⟨locs, hlocs, hrel⟩ := h
  change some (AbiReg.gpr .rax, ()) = some locs at hlocs
  injection hlocs with hlocs; subst hlocs
  cases hrel with
  | cons h1 _ => exact h1.2.trans (by simp)

theorem x64Init_argsIn_singleton (v : BitVec 64) (s : MachineData)
    (h : x64Target.ArgsIn (as := [i64]) (v, ()) s) :
    x64Target.mach.getGpr s .rdi = v := by
  obtain ⟨locs, hlocs, hrel⟩ := h
  change some (AbiReg.gpr .rdi, ()) = some locs at hlocs
  injection hlocs with hlocs; subst hlocs
  cases hrel with
  | cons h1 _ => exact h1.2.trans (by simp)

/-- Closed concrete execution harness for `x64Target` (`sp0 = 0x0ff8#64`, `ra0 = 0x1234`). -/
@[expose] def x64Init : TargetInit x64Target 2048 8192 where
  sp0 := 0x0ff8#64
  ra0 := 0x1234
  ret0 := .rax
  arg0 := .rdi
  initState := x64InitState
  get_sp := x64InitStateAt_get_sp 0x0ff8#64
  argsIn := x64InitStateAt_argsIn 0x0ff8#64
  raReg _ _ _ := by intro _; trivial
  spEntry := x64Init_spEntry
  mem_entry n bs {_} _ hn hbs := x64InitMem_entry n 0x1234 bs hn hbs
  retsIn_singleton := x64Init_retsIn_singleton
  argsIn_singleton := x64Init_argsIn_singleton

/-! ## 4. Concrete Kraken-x64 Lifting Lemmas (`x64_of_*`) -/

/-- Translates `x64Target.FnSpec` into the concrete Kraken-x64 `step1 Host.exe` statement. -/
theorem x64_of_call [hh : Host] {sym : Sym} {b nX : Nat} {as bs : List Ty}
    {spec : Spec as bs} (hfn : x64Target.FnSpec hh sym spec b nX)
    {args : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost} (hspec : spec args m Q X)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hargs : x64Target.ArgsIn args s)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 b) b ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        (st.pc = ra ∧
          (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
            st.data.regs.get64 r = s.regs.get64 r) ∧
          st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
          ∃ rets m', Q rets m' ∧ x64Target.RetsIn rets st.data ∧
            (st.data.dmem =⋆ Eq m' ⋆
              region (s.regs.get64 .rsp - BitVec.ofNat 64 b) (b + 8) ⋆ R)) ∨
        (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
          X sym' cs xs m' ∧ x64Target.Defined hh sym' ∧ st.pc = Kraken.Labels.label! sym' ∧
          x64Target.ArgsIn xs st.data ∧
          (st.data.regs.get64 .rsp + 8#64).toNat % 16 = 0 ∧
          ∃ (ra' : Int64) (n' : Nat) (F : Mem 64 → Prop), nX ≤ n' ∧
            (st.data.dmem =⋆ Eq m' ⋆
              x64Target.Entry (st.data.regs.get64 .rsp) ra' n' ⋆ F ⋆ R)))
      ⟨s, Kraken.Labels.label! sym⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (hfn args m Q X hspec s ra R hargs trivial hsp hmem)
  rintro st (⟨hpc, rets, m', hQ, hrets, ⟨hcs, hsp'⟩, hm'⟩ |
    ⟨sym', cs, xs, m', hX, hdef, hpc, has, hspE, ra', n', F, hnX, _, _, hm'⟩)
  · exact Or.inl ⟨hpc, fun r hr => hcs r hr, hsp', rets, m', hQ, hrets, hm'⟩
  · exact Or.inr ⟨sym', cs, xs, m', hX, hdef, hpc, has, hspE, ra', n', F, hnX, hm'⟩

/-- Simplified `x64_of_call` erasing exit stack/frame details down to `∃ m', X sym' cs xs m'`. -/
theorem x64_of_call_emp [hh : Host] {sym : Sym} {b nX : Nat} {as bs : List Ty}
    {spec : Spec as bs} (hfn : x64Target.FnSpec hh sym spec b nX)
    {args : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost} (hspec : spec args m Q X)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hargs : x64Target.ArgsIn args s)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 b) b ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        (st.pc = ra ∧
          (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
            st.data.regs.get64 r = s.regs.get64 r) ∧
          st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
          ∃ rets m', Q rets m' ∧ x64Target.RetsIn rets st.data ∧
            (st.data.dmem =⋆ Eq m' ⋆
              region (s.regs.get64 .rsp - BitVec.ofNat 64 b) (b + 8) ⋆ R)) ∨
        (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
          X sym' cs xs m' ∧ x64Target.Defined hh sym' ∧ st.pc = Kraken.Labels.label! sym' ∧
          x64Target.ArgsIn xs st.data ∧
          (st.data.regs.get64 .rsp + 8#64).toNat % 16 = 0))
      ⟨s, Kraken.Labels.label! sym⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (x64_of_call hfn hspec s ra R hargs hsp hmem)
  rintro st (hret | ⟨sym', cs, xs, m', hX, hdef, hpc, has, hspE, _⟩)
  · exact Or.inl hret
  · exact Or.inr ⟨sym', cs, xs, m', hX, hdef, hpc, has, hspE⟩

/-- Non-exiting specialization of `x64_of_call` (`X = fun _ _ _ _ => False`). -/
theorem x64_of_returns [hh : Host] {sym : Sym} {b nX : Nat} {as bs : List Ty}
    {spec : Spec as bs} (hfn : x64Target.FnSpec hh sym spec b nX)
    {args : Tup Val as} {m : Mem 64} {Q : Post bs}
    (hspec : spec args m Q (fun _ _ _ _ => False))
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hargs : x64Target.ArgsIn args s)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 b) b ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        ∃ rets m', Q rets m' ∧ x64Target.RetsIn rets st.data ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 b) (b + 8) ⋆ R))
      ⟨s, Kraken.Labels.label! sym⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (x64_of_call hfn hspec s ra R hargs hsp hmem)
  rintro st (hret | ⟨_, _, _, _, hX, _⟩)
  · exact hret
  · exact hX.elim

/-- Empty-heap specialization of `x64_of_returns`. -/
theorem x64_of_returns_emp [hh : Host] {sym : Sym} {b nX : Nat} {as bs : List Ty}
    {spec : Spec as bs} (hfn : x64Target.FnSpec hh sym spec b nX)
    {args : Tup Val as} {Q' : Tup Val bs → Prop}
    (hspec : spec args ∅ (fun rets m' => Q' rets ∧ Std.ExtHashMap.emp m')
      (fun _ _ _ _ => False))
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hargs : x64Target.ArgsIn args s)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 b) b ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        ∃ rets, x64Target.RetsIn rets st.data ∧ Q' rets ∧
          (st.data.dmem =⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 b) (b + 8) ⋆ R))
      ⟨s, Kraken.Labels.label! sym⟩ := by
  have hmem' : s.dmem =⋆ Eq (∅ : Mem 64) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 b) b ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R := by
    rw [eq_empty_eq_emp, Std.ExtHashMap.emp_sep]; exact hmem
  refine eventually_weaken _ _ _ _ ?_ (x64_of_returns hfn hspec s ra R hargs hsp hmem')
  rintro st ⟨hpc, hcs, hsp', rets, m', ⟨hQ, hm0⟩, hrets, hm'⟩
  rw [← eq_empty_eq_emp] at hm0
  subst hm0
  rw [eq_empty_eq_emp, Std.ExtHashMap.emp_sep] at hm'
  exact ⟨hpc, hcs, hsp', rets, hrets, hQ, hm'⟩

end LeanQbe.T.Amd64
