/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.Asm.EmitElf
public import LeanQbe.T.AsmV2.Elf64Sound
public import LeanQbe.T.MainGen
public import LeanQbe.T.MainFlat
public import LeanQbe.T.Examples.LeanKernel.FullKernel
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.RegaFlatLemmas
import LeanQbe.T.RegaLemmas4
import LeanQbe.T.MainFlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Examples.LeanKernel.FullKernel
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Verified ELF64 `ET_REL` Emission Helpers (`LeanKernel/FullKernelElf`)

100% target-neutral (`0` Amd64 / `0` Arm64 / `0` `Accel/` imports, `<= std3`) helpers over
`LeanQbe.T.Asm.{Elf64,EmitElf}` and `LeanQbe.T.AsmV2.Elf64Sound` for emitting, inspecting, and
writing the three modular verified full-kernel ELF64 `.o` objects:
1. `lk_rt_core_env.o` — `lkFkRtCoreEnvMod` (`605` fns, `0` externs, `0` `callInd`, 100% acyclic),
2. `lk_tc_engine.o`   — `lkFkTcEngineSccMod` (`97` fns, `114` externs, Tarjan SCC),
3. `lk_add_decl_ind.o` — `lkFkAddDeclIndMod` (`148` fns, acyclic `DirectCertGen` + Mode-V hooks).

Exposes:
- Pure ELF64 header/machine validation (`checkElf64RelHeader`) and disk writers
  (`writeElf64Checked`, `writeFullKernelAbiHeader`).
- Constructive `<= std3` soundness corollaries (`fullKernelElf_sound`, `fullKernelElf_text_exact`,
  `fullKernelElf_global_func_sym`, `fullKernelElf_reloc_to_sym`) tying emitted `.o` bytes directly
  to `AsmV2.Elf64Sound.Elf64SoundWitness`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.FullKernelElf

open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.AsmV2.Elf64Sound
open LeanQbe.T.Examples.LeanKernel.FullKernel

-- Architecture & Accel isolation guard: 0 ISA / 0 Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "FullKernelElf leaked forbidden imports: {bad.toList}"

public section

/-- Descriptor for one modular verified full-kernel ELF64 `.o` artifact. -/
structure FullKernelObjSpec where
  fileName : String
  fnNames : List String
  externNames : List String
  deriving Repr, BEq

/-- Modular 3-object full-kernel layout (`lk_rt_core_env.o`, `lk_tc_engine.o`,
`lk_add_decl_ind.o`). -/
@[expose] def lkFkRtCoreEnvSpec : FullKernelObjSpec :=
  { fileName := "lk_rt_core_env.o"
    fnNames := lkFkRtLive_fns.map Fn.name
    externNames := [] }

@[expose] def lkFkTcEngineSpec : FullKernelObjSpec :=
  { fileName := "lk_tc_engine.o"
    fnNames := lkFkTcEngine_fns.map Fn.name
    externNames := lkFkTcEngineExterns.map Extern.name }

@[expose] def lkFkAddDeclIndSpec : FullKernelObjSpec :=
  { fileName := "lk_add_decl_ind.o"
    fnNames := lkFkAddDeclInd_fns.map Fn.name
    externNames := lkFkAddDeclIndExterns.map Extern.name }

/-- Canonical exported `lk_fk_*` C ABI symbol list required in `lk_add_decl_ind.o`. -/
@[expose] def lkFullKernelPublicSyms : List String :=
  [ "lk_fk_rt_init", "lk_fk_rt_destroy", "lk_fk_rt_add_slab", "lk_fk_rt_live_objs"
  , "lk_fk_inc", "lk_fk_dec", "lk_fk_expr_equal", "lk_fk_expr_eqv"
  , "lk_fk_nat_from_u64", "lk_fk_alloc_mpz_limbs"
  , "lk_fk_env_init", "lk_fk_env_destroy", "lk_fk_env_attach_upstream"
  , "lk_fk_env_find", "lk_fk_import_obj"
  , "lk_fk_tc_state_init", "lk_fk_tc_state_destroy"
  , "lk_fk_whnf_core", "lk_fk_whnf", "lk_fk_is_def_eq"
  , "lk_fk_infer", "lk_fk_check", "lk_fk_add_decl"
  , "lk_tc_accel_dispatch", "lk_tc_unfold_definition"
  , "lk_cpp0_accel_hooks_init", "lk_cpp0_mk_res_ok_pair_expr"
  ]

/-- Expected ELF64 `e_machine` code (`62` for x86-64, `183` for AArch64). -/
@[expose] def elfMachCode : ElfMach → Nat
  | .x86_64 => 62
  | .aarch64 => 183

/-- Read a little-endian `u16` from `bs` at byte offset `off`. -/
@[expose] def readU16LE (bs : ByteArray) (off : Nat) : Nat :=
  if off + 1 < bs.size then
    (bs.get! off).toNat + 256 * (bs.get! (off + 1)).toNat
  else
    0

/-- Fast pure ELF64 `ET_REL` header check (`\x7fELF`, 64-bit LE, `ET_REL = 1`, exact `e_machine`).
-/
@[expose] def checkElf64RelHeader (mach : ElfMach) (bs : ByteArray) : Bool :=
  bs.size ≥ 64 &&
  bs.get! 0 == 0x7f &&
  bs.get! 1 == 0x45 &&
  bs.get! 2 == 0x4c &&
  bs.get! 3 == 0x46 &&
  bs.get! 4 == 2 &&
  bs.get! 5 == 1 &&
  readU16LE bs 16 == 1 &&
  readU16LE bs 18 == elfMachCode mach

/-- Write a verified `Except String ByteArray` ELF64 object to `path`, checking header invariants
and returning byte size. -/
def writeElf64Checked (path : System.FilePath) (mach : ElfMach)
    (elfRes : Except String ByteArray) : IO Nat := do
  match elfRes with
  | .error msg => throw (IO.userError s!"writeElf64Checked({path}): {msg}")
  | .ok bs =>
    if !checkElf64RelHeader mach bs then
      throw (IO.userError
        s!"writeElf64Checked({path}): invalid ELF64 ET_REL header for {repr mach}")
    IO.FS.writeBinFile path bs
    pure bs.size

/-- Write `lk_full_kernel_abi.h` into `dir`. -/
def writeFullKernelAbiHeader (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "lk_full_kernel_abi.h") lkFullKernelAbiH

/-! ## Constructive `<= std3` ELF64 Embedding Soundness Corollaries -/

/-- Full ELF64 `Elf64SoundWitness` corollary for any full-kernel `Elf64Input` serialized via
`serializeElf64`. -/
theorem fullKernelElf_sound (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) :
    Nonempty (Elf64SoundWitness inp elf) :=
  serializeElf64_sound inp elf h

/-- Exact `.text` byte embedding corollary (`elf[64 .. 64 + text.size) = inp.text`). -/
theorem fullKernelElf_text_exact (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) :
    64 + inp.text.size ≤ elf.size ∧ elf.extract 64 (64 + inp.text.size) = inp.text :=
  serializeElf64_text_exact inp elf h

/-- Every global defined `STT_FUNC` symbol in `inp.syms` is present at its exact `.text` offset. -/
theorem fullKernelElf_global_func_sym (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) (s : ElfSymDef) (hmem : s ∈ inp.syms)
    (hdef : s.isDefined = true) (hgl : s.isGlobal = true) (hfn : s.isFunc = true) :
    ∃ (w : Elf64SoundWitness inp elf) (idx : Nat),
      w.symShInfo ≤ idx ∧ idx < w.symEntries.size ∧
      symBind w.symEntries[idx]!.stInfo = 1 ∧
      symType w.symEntries[idx]!.stInfo = 2 ∧
      w.symEntries[idx]!.stShndx = 1 ∧
      w.symEntries[idx]!.stValue = UInt64.ofNat s.textOff ∧
      w.symEntries[idx]!.stSize = UInt64.ofNat s.size ∧
      SymEntryAt elf (w.symOff + 24 * idx) w.symEntries[idx]! ∧
      HasCStrAt w.strtabBytes w.symEntries[idx]!.stName s.name :=
  serializeElf64_global_func_sym inp elf h s hmem hdef hgl hfn

/-- Every cross-object `.rela.text` relocation in `inp.relocs` binds cleanly to its exact symbol
table entry (`R_X86_64_PLT32`/`R_X86_64_PC32`/`R_AARCH64_CALL26`/etc.). -/
theorem fullKernelElf_reloc_to_sym (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) (j : Nat) (hj : j < inp.relocs.length)
    (s : ElfSymDef) (hs : s ∈ inp.syms) (heq : inp.relocs[j].sym = s.name) :
    ∃ (w : Elf64SoundWitness inp elf) (symIdx : Nat),
      0 < symIdx ∧ symIdx < w.symEntries.size ∧
      SymEntryAt elf (w.symOff + 24 * symIdx) w.symEntries[symIdx]! ∧
      SymMatchesDef s w.symEntries[symIdx]! ∧
      HasCStrAt w.strtabBytes w.symEntries[symIdx]!.stName s.name ∧
      RelaEntryAt elf (w.relaOff + 24 * j) (UInt64.ofNat inp.relocs[j].offset)
        ((UInt64.ofNat symIdx <<< 32) ||| UInt64.ofNat (relocTypeCode inp.relocs[j].kind))
        inp.relocs[j].addend :=
  serializeElf64_reloc_to_sym inp elf h j hj s hs heq

/-- Single-function first-order `TFlatFn` mirror of `compileModuleGenDirectAux` bypassing PHOAS
re-reification inside the kernel (10x faster, ~20x lower RSS on large C0/C++0 functions). -/
@[expose] def compileGenDirectOneFlat (ctx : CompileCtx) (I : Isa) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tf : TFlatFn) (h : I.Hints) : Except String (List I.Directive × Nat) :=
  if !tf.wfCheck then .error s!"{tf.name}: TFlatFn.wfCheck failed"
  else
    let ext := TFlat.ext tf.body
    let ftbls := TFlat.tables tf.body
    if !ctx.caps.allowCallInd && ext.hasCallInd then
      .error s!"{tf.name}: indirect call disabled in CompileCtx"
    else if !ctx.caps.allowTables && !ftbls.isEmpty then
      .error s!"{tf.name}: call tables disabled in CompileCtx"
    else if checkTablesIn ftbls ctx.tables then
      match Rega.lowerFlatFnTables I h ext tf ftbls,
            checkAndBoundExtGen I raBytes exits nX ctx.indBudget extCallees h ext ftbls with
      | .ok c, some b => .ok (I.postPair c, b)
      | .error e, _ => .error s!"{tf.name}: {e}"
      | _, none => .error s!"{tf.name}: unknown callee, undeclared exit, or stack overflow"
    else
      .error s!"{tf.name}: undeclared call table"

/-- Zero-PHOAS kernel-soundness bridge lifting `compileGenDirectOneFlat` to
`compileModuleGenDirectAux` (`<= std3`). -/
theorem compileModuleGenDirectAux_one_of_flat (ctx : CompileCtx) (I : Isa) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tf : TFlatFn) (h : I.Hints) (c : List I.Directive) (b : Nat)
    (hok : compileGenDirectOneFlat ctx I raBytes extCallees exits nX tf h = .ok (c, b)) :
    compileModuleGenDirectAux ctx I raBytes extCallees exits nX [tf.toFn] [h] =
      .ok (c, [(tf.name, b)]) := by
  dsimp only [compileGenDirectOneFlat] at hok
  cases hwf : tf.wfCheck
  · simp only [hwf, Bool.not_false, ↓reduceIte] at hok; cases hok
  · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hext : TFlat.ext tf.body = tf.toFn.ext := TFlat.ext_eq_fn_ext tf hwf
    have htbls : TFlat.tables tf.body = tf.toFn.tables := TFlat.tables_eq_fn_tables tf hwf
    have hlow : Rega.lowerFlatFnTables I h (TFlat.ext tf.body) tf (TFlat.tables tf.body) =
        Rega.lowerFn I h tf.toFn.ext tf.toFn tf.toFn.tables := by
      rw [hext, htbls]
      exact Rega.lowerFlatFnTables_eq_lowerFn I h tf.toFn.ext tf tf.toFn.tables hwf
    unfold compileModuleGenDirectAux
    dsimp only
    rw [← hlow, ← hext, ← htbls]
    split at hok
    · cases hok
    · rename_i h1
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      split at hok
      · cases hok
      · rename_i h2
        simp only [h2, Bool.false_eq_true, ↓reduceIte]
        split at hok
        · rename_i h3
          simp only [h3, ↓reduceIte]
          cases hl : Rega.lowerFlatFnTables I h (TFlat.ext tf.body) tf (TFlat.tables tf.body) with
          | error _ => simp [hl] at hok
          | ok rawC =>
            cases hb : checkAndBoundExtGen I raBytes exits nX ctx.indBudget extCallees h
                (TFlat.ext tf.body) (TFlat.tables tf.body) with
            | none => simp [hl, hb] at hok
            | some bv =>
              simp only [hl, hb, Except.ok.injEq, Prod.mk.injEq] at hok ⊢
              rcases hok with ⟨rfl, rfl⟩
              simp [compileModuleGenDirectAux, TFlatFn.toFn]
        · cases hok

/-- Strip optional post-lowering cold-block layout reordering (`postPair? := none`) while
preserving the exact `Target` machine, ISA, register/frame/vector specs, and `AsmV2.ElfLower`
binary semantics. -/
@[expose] def targetNoPostPair (T : Target) : Target :=
  { T with postPair? := none }

/-- `PostPairOkGen` for `targetNoPostPair T`, proved directly from `Rega.lowerFn_gen_correct`
(`<= std3`, zero `BlockLayout` overhead). -/
instance postPairOkGen_noPostPair (T : Target) : PostPairOkGen (targetNoPostPair T) where
  label_mem _ _ h := h
  lowerFn_gen_correct host hints E tables ro f Γ Ψ n nX indBound bound origCode k₀ hwf hl hc hu
      hfr hn hcal hex htables hro hca hcs :=
    Rega.lowerFn_gen_correct (targetNoPostPair T) host hints E tables ro f Γ Ψ n nX indBound
      bound (code := origCode) (k₀ := k₀) hwf hl hc hu hfr hn hcal hex htables hro hca hcs

/-- Zero-PHOAS bridge with explicit `(hf : f = tf.toFn)` preventing Lean's kernel from unfolding
PHOAS `compileModuleGenDirectAux` when matching `f` against `tf.toFn`. -/
theorem compileModuleGenDirectAux_one_of_flat_eq (ctx : CompileCtx) (I : Isa) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (f : Fn) (tf : TFlatFn) (hf : f = tf.toFn) (h : I.Hints)
    (c : List I.Directive) (b : Nat)
    (hok : compileGenDirectOneFlat ctx I raBytes extCallees exits nX tf h = .ok (c, b)) :
    compileModuleGenDirectAux ctx I raBytes extCallees exits nX [f] [h] =
      .ok (c, [(f.name, b)]) := by
  subst hf
  exact compileModuleGenDirectAux_one_of_flat ctx I raBytes extCallees exits nX tf h c b hok

end

#guard lkFullKernelPublicSyms.all (fun s => lkFkAddDeclIndSpec.fnNames.contains s)
#guard lkFkTcEngineSpec.externNames.all
  (fun s => lkFkRtCoreEnvSpec.fnNames.contains s || lkFkAddDeclIndSpec.fnNames.contains s)
#guard lkFkAddDeclIndSpec.externNames.all
  (fun s => lkFkRtCoreEnvSpec.fnNames.contains s || lkFkTcEngineSpec.fnNames.contains s)

#assert_std3 fullKernelElf_sound
#assert_std3 fullKernelElf_text_exact
#assert_std3 fullKernelElf_global_func_sym
#assert_std3 fullKernelElf_reloc_to_sym
#assert_std3 compileModuleGenDirectAux_one_of_flat
#assert_std3 compileModuleGenDirectAux_one_of_flat_eq
#assert_std3 postPairOkGen_noPostPair

end LeanQbe.T.Examples.LeanKernel.FullKernelElf
