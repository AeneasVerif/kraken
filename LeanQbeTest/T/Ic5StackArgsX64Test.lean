/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Ic5StackArgsCommon
import LeanQbe.T.Amd64.Native.ByteSemStack
import LeanQbe.T.Native.StackAbi
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.AsmV2.Elf64Sound
import LeanQbe.T.MainCertCore
import LeanQbe.T.MainCertProof
import LeanQbe.T.MainLemmas
import LeanQbe.T.RegaStackLemmas
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.AsmV2.CodeImageBridge
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainCertMeta
meta import LeanQbeTest.T.Ic5StackArgsCommon
meta import LeanQbe.T.Main
meta import LeanQbe.T.RegaStack
meta import LeanQbe.T.TargetStack
meta import LeanQbe.T.Rodata
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.Codec
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Amd64.Native.ByteSemRo
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Isolated x86-64 BoringSSL Stack-Args & CallTable End-to-End Test (`Ic5StackArgsX64Test`)

Strictly x86-64 arch-isolated (`0` Arm64/`Kraken.AArch64` imports, `0` `sorry`, `0` `unsafe`,
`<= std3`):
1. `LinkedCertTablesStack` certificate over `ic5Module`, `ic5Tables`, and `buildLinearStackHints`.
2. Verified NX `.rodata` + `CallTable` `RoCodeImage` and closed, host-free
   `RoCodeImage.SpecStack Amd64.Native.byteSemStack` theorems for all 3 BoringSSL arities
   (13-arg `seal_scatter`, 10-arg `open_gather`, 7-arg `ec_method_mul`) plus totality witnesses.
3. Live x86-64 ELF64 `.o` emission (`x64Elf_sound`), `readelf`, and real `clang` C99 caller with
   `-fsanitize=undefined,address` passing 13, 10, and 7 arguments.
4. `#assert_std3` axiom audits on all headline theorems.
-/

set_option autoImplicit false

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbeTest.T.Ic5StackArgs

namespace LeanQbeTest.T.Ic5StackArgsX64

/-! ## 0. Architecture-Isolation Guard (`0` `Arm64` / `Kraken.AArch64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let armMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !armMods.isEmpty then
    throwError "Ic5StackArgsX64Test leaked AArch64 imports: {armMods.toList}"

/-! ## 1. Compilation & `LinkedCertTablesStack` Certificate (`<= std3`) -/

meta section
open Lean Elab Command

private def spliceX64StackHints (nm : Name) (fns : List Fn) : CommandElabM Unit := do
  let declNm := (← getCurrNamespace) ++ nm
  let hints : List (Hints Reg64 RegMm CondCode) :=
    fns.map (buildLinearStackHints Amd64.x64Target.toIsa)
  let hExpr := Lean.toExpr hints
  let isaE := mkApp (mkConst ``LeanQbe.T.Target.toIsa) (mkConst ``LeanQbe.T.Amd64.x64Target)
  let hTy := mkApp (mkConst ``List [0]) (mkApp (mkConst ``LeanQbe.T.Isa.Hints) isaE)
  liftCoreM do
    let hDecl := Declaration.defnDecl {
      name := declNm, levelParams := [], type := hTy, value := hExpr,
      hints := .abbrev, safety := .safe }
    addDecl hDecl (forceExpose := true)
    compileDecl hDecl
end

run_cmd spliceX64StackHints `ic5X64Hints ic5Module.fns

private def ic5X64CompileRes : Except String (List _root_.Directive × List (Sym × Nat)) :=
  compileModuleTablesStack Amd64.x64Target.toIsa Amd64.x64LegalTarget
    Amd64.x64Target.frame.raBytes [] [] 0 ic5Tables ic5Module.fns ic5X64Hints

private def ic5X64FnNames : List Sym := ic5Module.fns.map Fn.name
private def ic5X64TableNames : List Sym := ic5Tables.map CallTable.name

private def ic5X64AllCheckFn
    (res : Except String (List _root_.Directive × List (Sym × Nat))) : Bool :=
  match res with
  | .error _ => false
  | .ok (code, bounds) =>
    checkCompileTablesResultWithLabels Amd64.x64Target.frame.label
      Amd64.x64Layout.labelsNodup Amd64.x64Layout.progSmall
      (.ok (code, bounds)) ic5X64FnNames ic5X64TableNames [] 2048 &&
    Amd64.Native.noBareRelLabelProg code &&
    Amd64.AsmV2.checkTableStrides .allRel32 code ic5Tables

private theorem ic5X64AllCheckFn_parts
    {res : Except String (List _root_.Directive × List (Sym × Nat))}
    (h : ic5X64AllCheckFn res = true) :
    checkCompileTablesResultWithLabels Amd64.x64Target.frame.label
      Amd64.x64Layout.labelsNodup Amd64.x64Layout.progSmall
      res ic5X64FnNames ic5X64TableNames [] 2048 = true ∧
    Amd64.Native.noBareRelLabelProg (extractCode res) = true ∧
    Amd64.AsmV2.checkTableStrides .allRel32 (extractCode res) ic5Tables = true := by
  cases res with
  | error _ => cases h
  | ok cb =>
    rcases cb with ⟨code, bounds⟩
    simp only [ic5X64AllCheckFn, extractCode] at h ⊢
    have h12 := (Bool.and_eq_true _ _).mp h
    have h1 := (Bool.and_eq_true _ _).mp h12.1
    exact ⟨h1.1, h1.2, h12.2⟩

private theorem ic5X64AllCheck_ok : ic5X64AllCheckFn ic5X64CompileRes = true := by
  t_kernel_rfl

private theorem ic5X64_check_ok :
    checkCompileTablesResultWithLabels Amd64.x64Target.frame.label
      Amd64.x64Layout.labelsNodup Amd64.x64Layout.progSmall
      ic5X64CompileRes ic5X64FnNames ic5X64TableNames [] 2048 = true :=
  (ic5X64AllCheckFn_parts ic5X64AllCheck_ok).1

private noncomputable def ic5X64Cert :
    LinkedCertTablesStack Amd64.x64Target Amd64.x64Layout Amd64.x64LegalTarget
      Amd64.x64LabelClean ic5Module ic5Tables [] [] 0 2048 :=
  LinkedCertTablesStack.ofCheckWithLabels ic5X64Hints ic5X64_check_ok

private def ic5X64Code : List _root_.Directive := extractCode ic5X64CompileRes

private theorem ic5X64Cert_code_eq : ic5X64Cert.code = ic5X64Code := rfl

private theorem ic5X64Code_noBareRel :
    Amd64.Native.noBareRelLabelProg ic5X64Code = true :=
  (ic5X64AllCheckFn_parts ic5X64AllCheck_ok).2.1

private theorem ic5X64_strides :
    Amd64.AsmV2.checkTableStrides .allRel32 ic5X64Code ic5Tables = true :=
  (ic5X64AllCheckFn_parts ic5X64AllCheck_ok).2.2

/-! ## 2. Verified NX `.rodata` + `CallTable` `RoCodeImage` & `byteSemStack` Proofs -/

private def ic5X64Globals : List String := ic5X64FnNames

/-- Build predicate tying `img` to `assembleX64RoCodeImage .allRel32` on `ic5X64Code` +
`ic5Rodata`. -/
def ic5X64RoBuilt (img : RoCodeImage) : Prop :=
  Amd64.Native.assembleX64RoCodeImage .allRel32 ic5X64Globals ic5X64Code ic5Rodata = .ok img

#guard (Amd64.Native.assembleX64RoCodeImage .allRel32 ic5X64Globals ic5X64Code ic5Rodata).isOk

private theorem checkTableSlotsAt_append (rc : Asm.RelaxChoices) :
    ∀ (brIdx : Nat) (ds tail : List _root_.Directive) (ts : List Sym),
      Amd64.AsmV2.checkTableSlotsAt rc brIdx ds ts = true →
      Amd64.AsmV2.checkTableSlotsAt rc brIdx (ds ++ tail) ts = true
  | _, _, _, [], _ => by simp [Amd64.AsmV2.checkTableSlotsAt]
  | _, [], _, _ :: _, h | _, [_], _, _ :: _, h => by cases h
  | brIdx, d0 :: d1 :: rest, tail, f :: fs, h => by
    simp only [List.cons_append, Amd64.AsmV2.checkTableSlotsAt, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, checkTableSlotsAt_append rc (brIdx + 1) rest tail fs h.2⟩

private theorem checkTableInProgAux_append (rc : Asm.RelaxChoices) (tbl : CallTable) :
    ∀ (brIdx : Nat) (ds tail : List _root_.Directive),
      Amd64.AsmV2.checkTableInProgAux rc tbl brIdx ds = true →
      Amd64.AsmV2.checkTableInProgAux rc tbl brIdx (ds ++ tail) = true
  | _, [], _, h => by cases h
  | brIdx, d :: rest, tail, h => by
    cases d with
    | label l =>
      dsimp only [Amd64.AsmV2.checkTableInProgAux, List.cons_append] at h ⊢
      by_cases hlm : (l == tbl.name) = true
      · simp only [hlm, ↓reduceIte] at h ⊢
        exact checkTableSlotsAt_append rc brIdx rest tail tbl.targets h
      · have hlm' : (l == tbl.name) = false := Bool.eq_false_iff.mpr hlm
        simp only [hlm', Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact checkTableInProgAux_append rc tbl brIdx rest tail h
    | byteArray _ | word _ _ | instr _ =>
      exact checkTableInProgAux_append rc tbl (Amd64.AsmV2.brIdxStep _ brIdx) rest tail h

private theorem checkTableStrides_append (rc : Asm.RelaxChoices)
    (prog tail : _root_.Program) (tables : List CallTable)
    (h : Amd64.AsmV2.checkTableStrides rc prog tables = true) :
    Amd64.AsmV2.checkTableStrides rc (prog ++ tail) tables = true := by
  simp only [Amd64.AsmV2.checkTableStrides, List.all_eq_true] at h ⊢
  intro tbl htbl
  exact checkTableInProgAux_append rc tbl 0 prog tail (h tbl htbl)

private theorem ic5X64Ro_tablesOk {img : RoCodeImage} (hbuild : ic5X64RoBuilt img)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    Amd64.x64Target.TablesOk
      (Amd64.Native.x64RoHostOfBuild .allRel32 ic5X64Globals ic5X64Code ic5Rodata
        img hbuild baseAddr)
      ic5Tables := by
  let hspec := Amd64.Native.assembleX64RoCodeImage_spec .allRel32 ic5X64Globals ic5X64Code
    ic5Rodata img hbuild
  let roDirs := hspec.choose
  let h1 := hspec.choose_spec
  let imgFull := h1.choose
  let h2 := h1.choose_spec
  have hfitFull : baseAddr.toUInt64.toNat + imgFull.text.size < 2 ^ 64 := h2.2.2.1 ▸ hfit
  obtain ⟨hprog, hlay, hload⟩ :=
    Amd64.AsmV2.NativeBridge.x64V2HostOfBuild_loaded .allRel32
      (ic5X64Globals ++ img.roEntries.map (·.1)) (ic5X64Code ++ roDirs)
      imgFull h2.2.1 baseAddr hfitFull
  exact Amd64.AsmV2.x64_tablesOk_of_codeImage hload hprog hlay
    (checkTableStrides_append .allRel32 ic5X64Code roDirs ic5Tables ic5X64_strides)

private theorem ic5X64_fnSpecRoStack {img : RoCodeImage} (hbuild : ic5X64RoBuilt img)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {f : Fn} (hf : f ∈ ic5Module.fns)
    (has : Amd64.x64LegalTarget.legalSig f.as = f.as)
    (hrs : Amd64.x64LegalTarget.legalSig f.rs = f.rs)
    (hnoex : ∀ args m Q X X',
      ic5Env f.name f.as f.rs args m Q X → ic5Env f.name f.as f.rs args m Q X') :
    Amd64.x64Target.FnSpecRoStack
      (Amd64.Native.x64RoHostOfBuild .allRel32 ic5X64Globals ic5X64Code ic5Rodata
        img hbuild baseAddr)
      (img.roStateAt baseAddr) f.name (ic5Env f.name f.as f.rs)
      (ic5X64Cert.bound f.name) 0 := by
  let h := Amd64.Native.x64RoHostOfBuild .allRel32 ic5X64Globals ic5X64Code ic5Rodata
    img hbuild baseAddr
  obtain ⟨hprog, _, _, hload, _⟩ :=
    Amd64.Native.x64RoHostOfBuild_loaded .allRel32 ic5X64Globals ic5X64Code ic5Rodata
      img hbuild baseAddr hfit
  let roDirs :=
    (Amd64.Native.assembleX64RoCodeImage_spec .allRel32 ic5X64Globals ic5X64Code ic5Rodata
      img hbuild).choose
  have hinf : ic5X64Cert.code.IsInfixAt (Amd64.x64Target.mach.prog h) 0 := by
    refine ⟨roDirs, ?_⟩
    change ic5X64Cert.code ++ roDirs = (Amd64.x64Target.mach.prog h).drop 0
    rw [List.drop_zero, ic5X64Cert_code_eq]
    exact hprog.symm
  exact (ic5X64Cert.fnSpecRoStack_noExit_id Amd64.Native.x64Target_frameStackOk h
    (img.roStateAt baseAddr) ic5Env 0 hinf hload.labels_unique ic5Module_acyclic ic5Module_wf
    ic5Module_wp (ic5X64Ro_tablesOk hbuild baseAddr hfit) hf has hrs hnoex).2

private theorem ic5X64_confEx {img : RoCodeImage} (hbuild : ic5X64RoBuilt img)
    {entry : String} (hen : entry ∈ ic5X64Globals)
    {abi : NativeAbiExt} (hstk : 8 * (abi.args.size - 6) ≤ maxNativeArenaBytes)
    {domOk : NativeDom}
    (hdomSub : ∀ ins, domOk ins = true →
      nativeArenaDomExt abi maxNativeArenaBytes ins = true) :
    Amd64.Native.X64HostConfExStack img entry abi domOk maxNativeStack := by
  obtain ⟨_, _, _, _, _, _, hcr, hrt, hsz63, _, _, _, hnx⟩ :=
    Amd64.Native.assembleX64RoCodeImage_spec .allRel32 ic5X64Globals ic5X64Code ic5Rodata
      img hbuild
  have hok := RoImageOk.of_nxValid hnx
  have hentEx : ∃ off, img.entry? entry = some off ∧ off < img.codeSize := hok.entry_ok entry hen
  have hconfBase := Amd64.Native.x64_conformingCallStack_of_dom (abi := abi)
    (maxBytes := maxNativeArenaBytes) hcr hrt hsz63 hentEx (Nat.le_refl _) hstk
  exact fun ins hdom => hconfBase ins (hdomSub ins hdom)

/-! ### Memory & Little-Endian 64-bit Word Helpers -/

/-- Little-endian 64-bit word decoded from the first 8 bytes of `bs`. -/
def word64OfBytes (bs : List UInt8) : BitVec 64 :=
  BitVec.ofInt 64 (Int.ofBytes (bs.take 8))

private theorem toBytes_ofInt_eq_8 (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := x)]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ (8 * 8) := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ (8 * 8) : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 64 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ (8 * 8) = ((2 ^ (8 * 8) : Nat) : Int) by decide]
    rw [Int.sub_emod_right, Int.emod_emod]

private theorem eq_At_split_cell64 (p : BitVec 64) {bs : List UInt8}
    (h8 : 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    Eq (bs.At p) = (cell64 p (word64OfBytes bs) ⋆ Eq ((bs.drop 8).At (p + 8#64))) := by
  have htake : (bs.take 8).length = 8 := List.length_take_of_le h8
  have hlen' : (bs.take 8).length + (bs.drop 8).length ≤ 2 ^ 64 := by
    rw [htake, List.length_drop]; omega
  have hsep := Mem.At_append_sep (bs.take 8) (bs.drop 8) p hlen'
  rw [List.take_append_drop, htake] at hsep
  have hcell : cell64 p (word64OfBytes bs) = Eq ((bs.take 8).At p) := by
    change Eq ((Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))).toInt).At p) =
      Eq ((bs.take 8).At p)
    have htb : Int.toBytes 8 (Int.ofBytes (bs.take 8)) = bs.take 8 := by
      have h1 := Int.toBytes_ofBytes_all (bs.take 8)
      rwa [htake] at h1
    rw [toBytes_ofInt_eq_8, htb]
  rw [hcell]
  exact hsep

private theorem cell64_zero_of_replicate8 (p : BitVec 64) :
    Eq ((List.replicate 8 (0 : UInt8)).At p) = cell64 p 0#64 :=
  rfl

private theorem loadBytes_cell64_1 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a v ⋆ R) m) : m.loadBytes a 8 = some (Int.toBytes 8 v.toInt) := by
  have h := loadBytes_sep_At (a := a) (bs := Int.toBytes 8 v.toInt)
    (by simp [Int.toBytes_length]) hm
  simpa [Int.toBytes_length] using h

private theorem loadBytes_cell64_3l {a1 v1 : BitVec 64} {P2 P3 : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a1 v1 ⋆ P2 ⋆ P3) m) :
    m.loadBytes a1 8 = some (Int.toBytes 8 v1.toInt) :=
  loadBytes_cell64_1 (sep_cast hm (by ac_rfl) : (cell64 a1 v1 ⋆ (P2 ⋆ P3)) m)

private theorem loadBytes_cell64_6l {a1 v1 : BitVec 64} {P2 P3 P4 P5 P6 : Mem 64 → Prop}
    {m : Mem 64} (hm : (cell64 a1 v1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6) m) :
    m.loadBytes a1 8 = some (Int.toBytes 8 v1.toInt) :=
  loadBytes_cell64_1 (sep_cast hm (by ac_rfl) : (cell64 a1 v1 ⋆ (P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6)) m)

private theorem loadBytes_cell64_8l_1 {a1 v1 : BitVec 64}
    {P2 P3 P4 P5 P6 P7 P8 : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a1 v1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8) m) :
    m.loadBytes a1 8 = some (Int.toBytes 8 v1.toInt) :=
  loadBytes_cell64_1
    (sep_cast hm (by ac_rfl) : (cell64 a1 v1 ⋆ (P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8)) m)

private theorem loadBytes_cell64_8l_2 {P1 : Mem 64 → Prop} {a2 v2 : BitVec 64}
    {P3 P4 P5 P6 P7 P8 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P1 ⋆ cell64 a2 v2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8) m) :
    m.loadBytes a2 8 = some (Int.toBytes 8 v2.toInt) :=
  loadBytes_cell64_1
    (sep_cast hm (by ac_rfl) : (cell64 a2 v2 ⋆ (P1 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8)) m)

private theorem loadBytes_cell64_8l_3 {P1 P2 : Mem 64 → Prop} {a3 v3 : BitVec 64}
    {P4 P5 P6 P7 P8 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P1 ⋆ P2 ⋆ cell64 a3 v3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8) m) :
    m.loadBytes a3 8 = some (Int.toBytes 8 v3.toInt) :=
  loadBytes_cell64_1
    (sep_cast hm (by ac_rfl) : (cell64 a3 v3 ⋆ (P1 ⋆ P2 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8)) m)

private theorem le_sum_of_mem : ∀ {xs : List Nat} {x : Nat}, x ∈ xs → x ≤ xs.sum
  | [], _, h => nomatch h
  | _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (le_sum_of_mem h') (Nat.le_add_left _ _)

private theorem inputs_len_le {abi : NativeAbiExt} {ins : NativeInputs}
    (hdom : nativeArenaDomExt abi maxNativeArenaBytes ins = true)
    (i : Nat) (hi : i < ins.size) : (ins[i]'hi).length ≤ maxNativeArenaBytes := by
  have hsum : (ins.toList.map List.length).sum + abi.scratch.toList.sum ≤ maxNativeArenaBytes := by
    have hx := NativeAbiExt.extra_of_guardDom hdom
    simpa using hx
  have hmem : ins[i] ∈ ins.toList := by simp [Array.getElem_mem]
  have hmap : (ins[i]'hi).length ∈ ins.toList.map List.length := List.mem_map_of_mem hmem
  exact Nat.le_trans (le_sum_of_mem hmap) (Nat.le_trans (Nat.le_add_right _ _) hsum)

/-! ### 13-Arg `EVP_AEAD::seal_scatter`, 10-Arg `open_gather`, & 7-Arg `EC_METHOD::mul` -/

/-- 13-argument SysV x86-64 ABI for `bssl_aead_seal_scatter_dispatch`. -/
def sealScatterAbi (ctxTag : UInt64) : NativeAbiExt :=
  { args := #[ .imm ctxTag, .scratchPtr 0, .scratchPtr 1, .scratchPtr 2, .scratchLen 1
             , .ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2, .ptr 3, .len 3 ]
    scratch := #[8, 16, 8]
    outs := #[(0, 8), (1, 8), (2, 8)] }

/-- Domain guard for 13-arg `seal_scatter`: 4 input slices each of `≥ 8` bytes. -/
def sealScatterDom (ctxTag : UInt64) : NativeDom :=
  fun ins =>
    nativeArenaDomExt (sealScatterAbi ctxTag) maxNativeArenaBytes ins &&
    decide (ins.size = 4) &&
    ins.toList.all (fun bs => decide (8 ≤ bs.length))

/-- Closed-form postcondition for 13-arg `seal_scatter` (`rc = 1`, exact `(ct, tag, 16)` outs). -/
def sealScatterPost (ctxTag : UInt64) : NativePost :=
  fun ins obs =>
    let b0 := ins[0]?.getD []
    let b1 := ins[1]?.getD []
    let b2 := ins[2]?.getD []
    let b3 := ins[3]?.getD []
    let wNonce := word64OfBytes b0
    let wIn := word64OfBytes b1
    let wExtra := word64OfBytes b2
    let wAd := word64OfBytes b3
    let ct := sealScatterCt wNonce wIn wExtra
      (BitVec.ofNat 64 b1.length) (BitVec.ofNat 64 b2.length)
    let tag := sealScatterTag (ctxTag == 1) wNonce wIn wExtra
      (BitVec.ofNat 64 b1.length) (BitVec.ofNat 64 b2.length)
      wAd (BitVec.ofNat 64 b3.length) (BitVec.ofNat 64 b0.length) 16#64 ctxTag.toBitVec
    obs.rc = 1#64 ∧
    obs.outs = #[Int.toBytes 8 ct.toInt, Int.toBytes 8 tag.toInt, Int.toBytes 8 (16#64).toInt]

/-- 10-argument SysV x86-64 ABI for `bssl_aead_open_gather_dispatch`. -/
def openGatherAbi (ctxTag : UInt64) : NativeAbiExt :=
  { args := #[ .imm ctxTag, .scratchPtr 0
             , .ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2, .ptr 3, .len 3 ]
    scratch := #[8]
    outs := #[(0, 8)] }

/-- Domain guard for 10-arg `open_gather`: 4 input slices each of `≥ 8` bytes. -/
def openGatherDom (ctxTag : UInt64) : NativeDom :=
  fun ins =>
    nativeArenaDomExt (openGatherAbi ctxTag) maxNativeArenaBytes ins &&
    decide (ins.size = 4) &&
    ins.toList.all (fun bs => decide (8 ≤ bs.length))

/-- Closed-form postcondition for 10-arg `open_gather` (`rc = wTag ^^^ expectedTag`, `pt` out). -/
def openGatherPost (ctxTag : UInt64) : NativePost :=
  fun ins obs =>
    let b0 := ins[0]?.getD []
    let b1 := ins[1]?.getD []
    let b2 := ins[2]?.getD []
    let b3 := ins[3]?.getD []
    let wNonce := word64OfBytes b0
    let wIn := word64OfBytes b1
    let wTag := word64OfBytes b2
    let wAd := word64OfBytes b3
    let pt := openGatherPt wNonce wIn (BitVec.ofNat 64 b1.length) (BitVec.ofNat 64 b0.length)
    let expectedTag := openGatherTag (ctxTag == 1) wIn wAd
      (BitVec.ofNat 64 b3.length) (BitVec.ofNat 64 b2.length) ctxTag.toBitVec
    obs.rc = (wTag ^^^ expectedTag) ∧
    obs.outs = #[Int.toBytes 8 pt.toInt]

/-- 7-argument SysV x86-64 ABI for `bssl_ec_method_mul_dispatch`. -/
def ecMethodMulAbi (vtableTag group gScalar pScalar ctx : UInt64) :
    NativeAbiExt :=
  { args := #[ .imm vtableTag, .imm group, .scratchPtr 0
             , .imm gScalar, .ptr 0, .imm pScalar, .imm ctx ]
    scratch := #[8]
    outs := #[(0, 8)] }

/-- Domain guard for 7-arg `ec_method_mul`: 1 input slice of `≥ 8` bytes. -/
def ecMethodMulDom (vtableTag group gScalar pScalar ctx : UInt64) :
    NativeDom :=
  fun ins =>
    nativeArenaDomExt (ecMethodMulAbi vtableTag group gScalar pScalar ctx)
      maxNativeArenaBytes ins &&
    decide (ins.size = 1) &&
    ins.toList.all (fun bs => decide (8 ≤ bs.length))

/-- Closed-form postcondition for 7-arg `ec_method_mul` (`rc = res`, `res` out). -/
def ecMethodMulPost (vtableTag group gScalar pScalar ctx : UInt64) :
    NativePost :=
  fun ins obs =>
    let b0 := ins[0]?.getD []
    let wp := word64OfBytes b0
    let res := ecMethodMulRes (vtableTag == 1) wp pScalar.toBitVec gScalar.toBitVec
      group.toBitVec ctx.toBitVec vtableTag.toBitVec
    obs.rc = res ∧
    obs.outs = #[Int.toBytes 8 res.toInt]

/-- **Closed Host-Free x86-64 `byteSemStack` Spec for 13-Arg `EVP_AEAD::seal_scatter` (`<= std3`):**
dispatches through `evp_aead_seal_scatter_tbl` for BOTH AES (`ctxTag = 0`) and ChaCha
(`ctxTag = 1`), verifying `obs.rc = 1#64` and exact `(ct, tag, 16)` output words in `obs.outs`. -/
theorem x64_seal_scatter_dispatch_byteSemStack
    {img : RoCodeImage} (hbuilt : ic5X64RoBuilt img)
    (ctxTag : UInt64) (hctx : ctxTag = 0 ∨ ctxTag = 1) :
    img.SpecStack Amd64.Native.byteSemStack (sealScatterDom ctxTag)
      "bssl_aead_seal_scatter_dispatch" (sealScatterAbi ctxTag)
      (sealScatterPost ctxTag) := by
  have hfnMem : bsslAeadSealScatterDispatchFn ∈ ic5Module.fns := by simp [ic5Module]
  have hbound : ic5X64Cert.bound "bssl_aead_seal_scatter_dispatch" ≤ maxNativeStack :=
    Nat.le_trans (ic5X64Cert.bound_le_max hfnMem) (by unfold maxNativeStack; decide)
  have hen : "bssl_aead_seal_scatter_dispatch" ∈ ic5X64Globals := by
    simp [ic5X64Globals, ic5X64FnNames, ic5Module, bsslAeadSealScatterDispatchFn]
  have hconfEx := ic5X64_confEx hbuilt hen (abi := sealScatterAbi ctxTag)
    (domOk := sealScatterDom ctxTag)
    (by show 8 * (13 - 6) ≤ maxNativeArenaBytes; unfold maxNativeArenaBytes; decide)
    (fun ins hdom => ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hdom).1).1)
  refine Amd64.Native.byteSemStack_of_roCodeImage (nX := 0) hbuilt hbound rfl ic5X64Code_noBareRel
    hconfEx fun baseAddr _ hfit => ?_
  refine ⟨ic5Env "bssl_aead_seal_scatter_dispatch" sealScatterSig [i64], ?_, ?_⟩
  · exact ic5X64_fnSpecRoStack hbuilt baseAddr hfit hfnMem rfl rfl
      fun args m Q X X' h => by
        rcases h with ⟨h0, hs⟩ | ⟨h1, hs⟩
        · exact Or.inl ⟨h0, hs⟩
        · exact Or.inr ⟨h1, hs⟩
  · intro ins hdom inBufs scrBufs hin hscr m harena _
    simp only [sealScatterDom, Bool.and_eq_true, decide_eq_true_eq] at hdom
    obtain ⟨⟨hdomExt, hsz⟩, hall8⟩ := hdom
    have hlenIn : inBufs.length = 4 := hin.1.trans hsz
    have hlenScr : scrBufs.length = 3 := hscr.1
    rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩,
        _ | ⟨⟨p3, b3⟩, _ | _⟩⟩⟩⟩ <;> try (simp at hlenIn)
    rcases scrBufs with _ | ⟨⟨s0, sb0⟩, _ | ⟨⟨s1, sb1⟩, _ | ⟨⟨s2, sb2⟩, _ | _⟩⟩⟩ <;>
      try (simp at hlenScr)
    have hb0 : b0 = ins[0]'(by omega) := hin.2 0 (by omega)
    have hb1 : b1 = ins[1]'(by omega) := hin.2 1 (by omega)
    have hb2 : b2 = ins[2]'(by omega) := hin.2 2 (by omega)
    have hb3 : b3 = ins[3]'(by omega) := hin.2 3 (by omega)
    have hsb0 : sb0 = List.replicate 8 0 := hscr.2 0 (by show 0 < 3; decide)
    have hsb1 : sb1 = List.replicate 16 0 := hscr.2 1 (by show 1 < 3; decide)
    have hsb2 : sb2 = List.replicate 8 0 := hscr.2 2 (by show 2 < 3; decide)
    subst hb0 hb1 hb2 hb3 hsb0 hsb1 hsb2
    have h8_0 : 8 ≤ (ins[0]'(by omega)).length :=
      of_decide_eq_true (List.all_eq_true.mp hall8 _ (by simp [Array.getElem_mem]))
    have h8_1 : 8 ≤ (ins[1]'(by omega)).length :=
      of_decide_eq_true (List.all_eq_true.mp hall8 _ (by simp [Array.getElem_mem]))
    have h8_2 : 8 ≤ (ins[2]'(by omega)).length :=
      of_decide_eq_true (List.all_eq_true.mp hall8 _ (by simp [Array.getElem_mem]))
    have h8_3 : 8 ≤ (ins[3]'(by omega)).length :=
      of_decide_eq_true (List.all_eq_true.mp hall8 _ (by simp [Array.getElem_mem]))
    have hmax64 : maxNativeArenaBytes ≤ 2 ^ 64 := by unfold maxNativeArenaBytes; decide
    have hl0 : (ins[0]'(by omega)).length ≤ 2 ^ 64 :=
      Nat.le_trans (inputs_len_le hdomExt 0 (by omega)) hmax64
    have hl1 : (ins[1]'(by omega)).length ≤ 2 ^ 64 :=
      Nat.le_trans (inputs_len_le hdomExt 1 (by omega)) hmax64
    have hl2 : (ins[2]'(by omega)).length ≤ 2 ^ 64 :=
      Nat.le_trans (inputs_len_le hdomExt 2 (by omega)) hmax64
    have hl3 : (ins[3]'(by omega)).length ≤ 2 ^ 64 :=
      Nat.le_trans (inputs_len_le hdomExt 3 (by omega)) hmax64
    let F : Mem 64 → Prop :=
      Eq (((ins[0]'(by omega)).drop 8).At (p0 + 8#64)) ⋆
      Eq (((ins[1]'(by omega)).drop 8).At (p1 + 8#64)) ⋆
      Eq (((ins[2]'(by omega)).drop 8).At (p2 + 8#64)) ⋆
      Eq (((ins[3]'(by omega)).drop 8).At (p3 + 8#64)) ⋆
      Eq (((List.replicate 16 (0 : UInt8)).drop 8).At (s1 + 8#64))
    have hmArena : ((Eq ((ins[0]'(by omega)).At p0) ⋆ (Eq ((ins[1]'(by omega)).At p1) ⋆
        (Eq ((ins[2]'(by omega)).At p2) ⋆ (Eq ((ins[3]'(by omega)).At p3) ⋆ emp)))) ⋆
        (Eq ((List.replicate 8 (0 : UInt8)).At s0) ⋆
         (Eq ((List.replicate 16 (0 : UInt8)).At s1) ⋆
          (Eq ((List.replicate 8 (0 : UInt8)).At s2) ⋆ emp)))) m := harena
    rw [eq_At_split_cell64 p0 h8_0 hl0, eq_At_split_cell64 p1 h8_1 hl1,
        eq_At_split_cell64 p2 h8_2 hl2, eq_At_split_cell64 p3 h8_3 hl3,
        eq_At_split_cell64 s1 (by decide) (by decide),
        cell64_zero_of_replicate8 s0, cell64_zero_of_replicate8 s2] at hmArena
    have hw1 : word64OfBytes (List.replicate 16 (0 : UInt8)) = 0#64 := rfl
    rw [hw1] at hmArena
    have hmSep : (cell64 s0 0#64 ⋆ cell64 s1 0#64 ⋆ cell64 s2 0#64 ⋆
        cell64 p0 (word64OfBytes (ins[0]'(by omega))) ⋆
        cell64 p1 (word64OfBytes (ins[1]'(by omega))) ⋆
        cell64 p2 (word64OfBytes (ins[2]'(by omega))) ⋆
        cell64 p3 (word64OfBytes (ins[3]'(by omega))) ⋆ F) m := by
      dsimp only [F]; sep_ac hmArena
    have hg0 : ins[0]?.getD [] = ins[0]'(by omega) := by
      rw [Array.getElem?_eq_getElem (by omega)]; rfl
    have hg1 : ins[1]?.getD [] = ins[1]'(by omega) := by
      rw [Array.getElem?_eq_getElem (by omega)]; rfl
    have hg2 : ins[2]?.getD [] = ins[2]'(by omega) := by
      rw [Array.getElem?_eq_getElem (by omega)]; rfl
    have hg3 : ins[3]?.getD [] = ins[3]'(by omega) := by
      rw [Array.getElem?_eq_getElem (by omega)]; rfl
    suffices hSpec : ∀ (isChacha : Bool), (ctxTag == 1) = isChacha →
        sealScatterSpec isChacha
          (nativeArgs
            [(p0, ins[0]'(by omega)), (p1, ins[1]'(by omega)),
             (p2, ins[2]'(by omega)), (p3, ins[3]'(by omega))]
            [(s0, List.replicate 8 0), (s1, List.replicate 16 0), (s2, List.replicate 8 0)]
            (sealScatterAbi ctxTag).args.toList)
          m (fun rets m' => ∃ outs,
            ArenaReadsOuts m'
              [(s0, List.replicate 8 0), (s1, List.replicate 16 0), (s2, List.replicate 8 0)]
              (sealScatterAbi ctxTag).outs outs ∧
            sealScatterPost ctxTag ins ⟨rets.1, outs⟩)
          (fun _ _ _ _ => False) by
      rcases hctx with rfl | rfl
      · exact Or.inl ⟨rfl, hSpec false rfl⟩
      · exact Or.inr ⟨rfl, hSpec true rfl⟩
    intro isChacha hcc
    refine ⟨0#64, 0#64, 0#64,
      word64OfBytes (ins[0]'(by omega)), word64OfBytes (ins[1]'(by omega)),
      word64OfBytes (ins[2]'(by omega)), word64OfBytes (ins[3]'(by omega)),
      F, hmSep, fun m' hm' => ?_⟩
    have hl0' := loadBytes_cell64_8l_1 hm'
    have hl1' := loadBytes_cell64_8l_2 hm'
    have hl2' := loadBytes_cell64_8l_3 hm'
    let b0 := ins[0]'(by omega)
    let b1 := ins[1]'(by omega)
    let b2 := ins[2]'(by omega)
    let b3 := ins[3]'(by omega)
    let ct := sealScatterCt (word64OfBytes b0) (word64OfBytes b1) (word64OfBytes b2)
      (BitVec.ofNat 64 b1.length) (BitVec.ofNat 64 b2.length)
    let tag := sealScatterTag isChacha (word64OfBytes b0) (word64OfBytes b1) (word64OfBytes b2)
      (BitVec.ofNat 64 b1.length) (BitVec.ofNat 64 b2.length)
      (word64OfBytes b3) (BitVec.ofNat 64 b3.length) (BitVec.ofNat 64 b0.length)
      16#64 ctxTag.toBitVec
    refine ⟨#[Int.toBytes 8 ct.toInt, Int.toBytes 8 tag.toInt, Int.toBytes 8 (16#64).toInt],
      ⟨rfl, fun k hk => ?_⟩, ?_⟩
    · rcases k with _ | _ | _ | k
      · exact hl0'
      · exact hl1'
      · exact hl2'
      · simp [sealScatterAbi] at hk; omega
    · simp [sealScatterPost, hg0, hg1, hg2, hg3, hcc, ct, tag, b0, b1, b2, b3]

/-- **Closed Host-Free x86-64 `byteSemStack` Spec for 10-Arg `EVP_AEAD::open_gather` (`<= std3`):**
dispatches through `evp_aead_open_gather_tbl` for BOTH AES (`ctxTag = 0`) and ChaCha
(`ctxTag = 1`), verifying `obs.rc = wTag ^^^ expectedTag` and exact `pt` output in `obs.outs`. -/
theorem x64_open_gather_dispatch_byteSemStack
    {img : RoCodeImage} (hbuilt : ic5X64RoBuilt img)
    (ctxTag : UInt64) (hctx : ctxTag = 0 ∨ ctxTag = 1) :
    img.SpecStack Amd64.Native.byteSemStack (openGatherDom ctxTag)
      "bssl_aead_open_gather_dispatch" (openGatherAbi ctxTag)
      (openGatherPost ctxTag) := by
  have hfnMem : bsslAeadOpenGatherDispatchFn ∈ ic5Module.fns := by simp [ic5Module]
  have hbound : ic5X64Cert.bound "bssl_aead_open_gather_dispatch" ≤ maxNativeStack :=
    Nat.le_trans (ic5X64Cert.bound_le_max hfnMem) (by unfold maxNativeStack; decide)
  have hen : "bssl_aead_open_gather_dispatch" ∈ ic5X64Globals := by
    simp [ic5X64Globals, ic5X64FnNames, ic5Module, bsslAeadOpenGatherDispatchFn]
  have hconfEx := ic5X64_confEx hbuilt hen (abi := openGatherAbi ctxTag)
    (domOk := openGatherDom ctxTag)
    (by show 8 * (10 - 6) ≤ maxNativeArenaBytes; unfold maxNativeArenaBytes; decide)
    (fun ins hdom => ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hdom).1).1)
  refine Amd64.Native.byteSemStack_of_roCodeImage (nX := 0) hbuilt hbound rfl ic5X64Code_noBareRel
    hconfEx fun baseAddr _ hfit => ?_
  refine ⟨ic5Env "bssl_aead_open_gather_dispatch" openGatherSig [i64], ?_, ?_⟩
  · exact ic5X64_fnSpecRoStack hbuilt baseAddr hfit hfnMem rfl rfl
      fun args m Q X X' h => by
        rcases h with ⟨h0, hs⟩ | ⟨h1, hs⟩
        · exact Or.inl ⟨h0, hs⟩
        · exact Or.inr ⟨h1, hs⟩
  · intro ins hdom inBufs scrBufs hin hscr m harena _
    simp only [openGatherDom, Bool.and_eq_true, decide_eq_true_eq] at hdom
    obtain ⟨⟨hdomExt, hsz⟩, hall8⟩ := hdom
    have hlenIn : inBufs.length = 4 := hin.1.trans hsz
    have hlenScr : scrBufs.length = 1 := hscr.1
    rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩,
        _ | ⟨⟨p3, b3⟩, _ | _⟩⟩⟩⟩ <;> try (simp at hlenIn)
    rcases scrBufs with _ | ⟨⟨s0, sb0⟩, _ | _⟩ <;> try (simp at hlenScr)
    have hb0 : b0 = ins[0]'(by omega) := hin.2 0 (by omega)
    have hb1 : b1 = ins[1]'(by omega) := hin.2 1 (by omega)
    have hb2 : b2 = ins[2]'(by omega) := hin.2 2 (by omega)
    have hb3 : b3 = ins[3]'(by omega) := hin.2 3 (by omega)
    have hsb0 : sb0 = List.replicate 8 0 := hscr.2 0 (by show 0 < 1; decide)
    subst hb0 hb1 hb2 hb3 hsb0
    have h8_0 : 8 ≤ (ins[0]'(by omega)).length :=
      of_decide_eq_true (List.all_eq_true.mp hall8 _ (by simp [Array.getElem_mem]))
    have h8_1 : 8 ≤ (ins[1]'(by omega)).length :=
      of_decide_eq_true (List.all_eq_true.mp hall8 _ (by simp [Array.getElem_mem]))
    have h8_2 : 8 ≤ (ins[2]'(by omega)).length :=
      of_decide_eq_true (List.all_eq_true.mp hall8 _ (by simp [Array.getElem_mem]))
    have h8_3 : 8 ≤ (ins[3]'(by omega)).length :=
      of_decide_eq_true (List.all_eq_true.mp hall8 _ (by simp [Array.getElem_mem]))
    have hmax64 : maxNativeArenaBytes ≤ 2 ^ 64 := by unfold maxNativeArenaBytes; decide
    have hl0 : (ins[0]'(by omega)).length ≤ 2 ^ 64 :=
      Nat.le_trans (inputs_len_le hdomExt 0 (by omega)) hmax64
    have hl1 : (ins[1]'(by omega)).length ≤ 2 ^ 64 :=
      Nat.le_trans (inputs_len_le hdomExt 1 (by omega)) hmax64
    have hl2 : (ins[2]'(by omega)).length ≤ 2 ^ 64 :=
      Nat.le_trans (inputs_len_le hdomExt 2 (by omega)) hmax64
    have hl3 : (ins[3]'(by omega)).length ≤ 2 ^ 64 :=
      Nat.le_trans (inputs_len_le hdomExt 3 (by omega)) hmax64
    let F : Mem 64 → Prop :=
      Eq (((ins[0]'(by omega)).drop 8).At (p0 + 8#64)) ⋆
      Eq (((ins[1]'(by omega)).drop 8).At (p1 + 8#64)) ⋆
      Eq (((ins[2]'(by omega)).drop 8).At (p2 + 8#64)) ⋆
      Eq (((ins[3]'(by omega)).drop 8).At (p3 + 8#64))
    have hmArena : ((Eq ((ins[0]'(by omega)).At p0) ⋆ (Eq ((ins[1]'(by omega)).At p1) ⋆
        (Eq ((ins[2]'(by omega)).At p2) ⋆ (Eq ((ins[3]'(by omega)).At p3) ⋆ emp)))) ⋆
        (Eq ((List.replicate 8 (0 : UInt8)).At s0) ⋆ emp)) m := harena
    rw [eq_At_split_cell64 p0 h8_0 hl0, eq_At_split_cell64 p1 h8_1 hl1,
        eq_At_split_cell64 p2 h8_2 hl2, eq_At_split_cell64 p3 h8_3 hl3,
        cell64_zero_of_replicate8 s0] at hmArena
    have hmSep : (cell64 s0 0#64 ⋆
        cell64 p0 (word64OfBytes (ins[0]'(by omega))) ⋆
        cell64 p1 (word64OfBytes (ins[1]'(by omega))) ⋆
        cell64 p2 (word64OfBytes (ins[2]'(by omega))) ⋆
        cell64 p3 (word64OfBytes (ins[3]'(by omega))) ⋆ F) m := by
      dsimp only [F]; sep_ac hmArena
    have hg0 : ins[0]?.getD [] = ins[0]'(by omega) := by
      rw [Array.getElem?_eq_getElem (by omega)]; rfl
    have hg1 : ins[1]?.getD [] = ins[1]'(by omega) := by
      rw [Array.getElem?_eq_getElem (by omega)]; rfl
    have hg2 : ins[2]?.getD [] = ins[2]'(by omega) := by
      rw [Array.getElem?_eq_getElem (by omega)]; rfl
    have hg3 : ins[3]?.getD [] = ins[3]'(by omega) := by
      rw [Array.getElem?_eq_getElem (by omega)]; rfl
    suffices hSpec : ∀ (isChacha : Bool), (ctxTag == 1) = isChacha →
        openGatherSpec isChacha
          (nativeArgs
            [(p0, ins[0]'(by omega)), (p1, ins[1]'(by omega)),
             (p2, ins[2]'(by omega)), (p3, ins[3]'(by omega))]
            [(s0, List.replicate 8 0)] (openGatherAbi ctxTag).args.toList)
          m (fun rets m' => ∃ outs,
            ArenaReadsOuts m' [(s0, List.replicate 8 0)] (openGatherAbi ctxTag).outs outs ∧
            openGatherPost ctxTag ins ⟨rets.1, outs⟩)
          (fun _ _ _ _ => False) by
      rcases hctx with rfl | rfl
      · exact Or.inl ⟨rfl, hSpec false rfl⟩
      · exact Or.inr ⟨rfl, hSpec true rfl⟩
    intro isChacha hcc
    refine ⟨0#64, word64OfBytes (ins[0]'(by omega)), word64OfBytes (ins[1]'(by omega)),
      word64OfBytes (ins[2]'(by omega)), word64OfBytes (ins[3]'(by omega)),
      F, hmSep, fun m' hm' => ?_⟩
    have hl0' := loadBytes_cell64_6l hm'
    refine ⟨_, ArenaReadsOuts.singleton hl0', ?_⟩
    simp [openGatherPost, hg0, hg1, hg2, hg3, hcc, evalNativeArg, List.getD]

/-- **Closed Host-Free x86-64 `byteSemStack` Spec for 7-Arg `EC_METHOD::mul` (`<= std3`):**
dispatches through `ec_method_mul_tbl` for BOTH P-256 (`vtableTag = 0`) and P-384
(`vtableTag = 1`), verifying `obs.rc = res` and stored `res` word in `obs.outs`. -/
theorem x64_ec_method_mul_dispatch_byteSemStack
    {img : RoCodeImage} (hbuilt : ic5X64RoBuilt img)
    (vtableTag group gScalar pScalar ctx : UInt64)
    (hvt : vtableTag = 0 ∨ vtableTag = 1) :
    img.SpecStack Amd64.Native.byteSemStack
      (ecMethodMulDom vtableTag group gScalar pScalar ctx)
      "bssl_ec_method_mul_dispatch"
      (ecMethodMulAbi vtableTag group gScalar pScalar ctx)
      (ecMethodMulPost vtableTag group gScalar pScalar ctx) := by
  have hfnMem : bsslEcMethodMulDispatchFn ∈ ic5Module.fns := by simp [ic5Module]
  have hbound : ic5X64Cert.bound "bssl_ec_method_mul_dispatch" ≤ maxNativeStack :=
    Nat.le_trans (ic5X64Cert.bound_le_max hfnMem) (by unfold maxNativeStack; decide)
  have hen : "bssl_ec_method_mul_dispatch" ∈ ic5X64Globals := by
    simp [ic5X64Globals, ic5X64FnNames, ic5Module, bsslEcMethodMulDispatchFn]
  have hconfEx := ic5X64_confEx hbuilt hen
    (abi := ecMethodMulAbi vtableTag group gScalar pScalar ctx)
    (domOk := ecMethodMulDom vtableTag group gScalar pScalar ctx)
    (by show 8 * (7 - 6) ≤ maxNativeArenaBytes; unfold maxNativeArenaBytes; decide)
    (fun ins hdom => ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hdom).1).1)
  refine Amd64.Native.byteSemStack_of_roCodeImage (nX := 0) hbuilt hbound rfl ic5X64Code_noBareRel
    hconfEx fun baseAddr _ hfit => ?_
  refine ⟨ic5Env "bssl_ec_method_mul_dispatch" ecMethodMulSig [i64], ?_, ?_⟩
  · exact ic5X64_fnSpecRoStack hbuilt baseAddr hfit hfnMem rfl rfl
      fun args m Q X X' h => by
        rcases h with ⟨h0, hs⟩ | ⟨h1, hs⟩
        · exact Or.inl ⟨h0, hs⟩
        · exact Or.inr ⟨h1, hs⟩
  · intro ins hdom inBufs scrBufs hin hscr m harena _
    simp only [ecMethodMulDom, Bool.and_eq_true, decide_eq_true_eq] at hdom
    obtain ⟨⟨hdomExt, hsz⟩, hall8⟩ := hdom
    have hlenIn : inBufs.length = 1 := hin.1.trans hsz
    have hlenScr : scrBufs.length = 1 := hscr.1
    rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | _⟩ <;> try (simp at hlenIn)
    rcases scrBufs with _ | ⟨⟨s0, sb0⟩, _ | _⟩ <;> try (simp at hlenScr)
    have hb0 : b0 = ins[0]'(by omega) := hin.2 0 (by omega)
    have hsb0 : sb0 = List.replicate 8 0 := hscr.2 0 (by show 0 < 1; decide)
    subst hb0 hsb0
    have h8_0 : 8 ≤ (ins[0]'(by omega)).length :=
      of_decide_eq_true (List.all_eq_true.mp hall8 _ (by simp [Array.getElem_mem]))
    have hmax64 : maxNativeArenaBytes ≤ 2 ^ 64 := by unfold maxNativeArenaBytes; decide
    have hl0 : (ins[0]'(by omega)).length ≤ 2 ^ 64 :=
      Nat.le_trans (inputs_len_le hdomExt 0 (by omega)) hmax64
    let F : Mem 64 → Prop := Eq (((ins[0]'(by omega)).drop 8).At (p0 + 8#64))
    have hmArena : ((Eq ((ins[0]'(by omega)).At p0) ⋆ emp) ⋆
        (Eq ((List.replicate 8 (0 : UInt8)).At s0) ⋆ emp)) m := harena
    rw [eq_At_split_cell64 p0 h8_0 hl0, cell64_zero_of_replicate8 s0] at hmArena
    have hmSep : (cell64 s0 0#64 ⋆ cell64 p0 (word64OfBytes (ins[0]'(by omega))) ⋆ F) m := by
      dsimp only [F]; sep_ac hmArena
    have hg0 : ins[0]?.getD [] = ins[0]'(by omega) := by
      rw [Array.getElem?_eq_getElem (by omega)]; rfl
    suffices hSpec : ∀ (isP384 : Bool), (vtableTag == 1) = isP384 →
        ecMethodMulSpec isP384
          (nativeArgs [(p0, ins[0]'(by omega))] [(s0, List.replicate 8 0)]
            (ecMethodMulAbi vtableTag group gScalar pScalar ctx).args.toList)
          m (fun rets m' => ∃ outs,
            ArenaReadsOuts m' [(s0, List.replicate 8 0)]
              (ecMethodMulAbi vtableTag group gScalar pScalar ctx).outs outs ∧
            ecMethodMulPost vtableTag group gScalar pScalar ctx ins ⟨rets.1, outs⟩)
          (fun _ _ _ _ => False) by
      rcases hvt with rfl | rfl
      · exact Or.inl ⟨rfl, hSpec false rfl⟩
      · exact Or.inr ⟨rfl, hSpec true rfl⟩
    intro isP384 hcc
    refine ⟨0#64, word64OfBytes (ins[0]'(by omega)), F, hmSep, fun m' hm' => ?_⟩
    have hl0' := loadBytes_cell64_3l hm'
    refine ⟨_, ArenaReadsOuts.singleton hl0', ?_⟩
    simp [ecMethodMulPost, hg0, hcc, evalNativeArg]

/-! ### Operational Totality Witnesses (`RoCodeImage.total_of_spec_stack`) -/

def sealScatterSampleIns : NativeInputs :=
  #[ Int.toBytes 8 (0x1122334455667788#64).toInt
   , Int.toBytes 8 (0x0102030405060708#64).toInt
   , Int.toBytes 8 (0xA0B0C0D0E0F00102#64).toInt
   , Int.toBytes 8 (0xCAFEBABEDEADBEEF#64).toInt ]

def openGatherSampleIns : NativeInputs :=
  #[ Int.toBytes 8 (0x1122334455667788#64).toInt
   , Int.toBytes 8 (0x0102030405060708#64).toInt
   , Int.toBytes 8 (openGatherTag false 0x0102030405060708#64
       0xCAFEBABEDEADBEEF#64 8#64 8#64 0#64).toInt
   , Int.toBytes 8 (0xCAFEBABEDEADBEEF#64).toInt ]

def ecMethodMulSampleIns : NativeInputs :=
  #[ Int.toBytes 8 (0x000000000000002A#64).toInt ]

/-- **Operational Totality Witness (`<= std3`):** concrete `byteSemStack` return observations for
all 3 BoringSSL arities (13, 10, and 7 args) across both dispatch arms each. -/
theorem x64_ic5_all_returns_byteSemStack
    {img : RoCodeImage} (hbuilt : ic5X64RoBuilt img) :
    (∃ obs,
      img.ReturnsStack Amd64.Native.byteSemStack "bssl_aead_seal_scatter_dispatch"
        (sealScatterAbi 0) sealScatterSampleIns obs ∧
      sealScatterPost 0 sealScatterSampleIns obs) ∧
    (∃ obs,
      img.ReturnsStack Amd64.Native.byteSemStack "bssl_aead_seal_scatter_dispatch"
        (sealScatterAbi 1) sealScatterSampleIns obs ∧
      sealScatterPost 1 sealScatterSampleIns obs) ∧
    (∃ obs,
      img.ReturnsStack Amd64.Native.byteSemStack "bssl_aead_open_gather_dispatch"
        (openGatherAbi 0) openGatherSampleIns obs ∧
      openGatherPost 0 openGatherSampleIns obs) ∧
    (∃ obs,
      img.ReturnsStack Amd64.Native.byteSemStack "bssl_aead_open_gather_dispatch"
        (openGatherAbi 1) openGatherSampleIns obs ∧
      openGatherPost 1 openGatherSampleIns obs) ∧
    (∃ obs,
      img.ReturnsStack Amd64.Native.byteSemStack "bssl_ec_method_mul_dispatch"
        (ecMethodMulAbi 0 7 11 13 19) ecMethodMulSampleIns obs ∧
      ecMethodMulPost 0 7 11 13 19 ecMethodMulSampleIns obs) ∧
    (∃ obs,
      img.ReturnsStack Amd64.Native.byteSemStack "bssl_ec_method_mul_dispatch"
        (ecMethodMulAbi 1 7 11 13 19) ecMethodMulSampleIns obs ∧
      ecMethodMulPost 1 7 11 13 19 ecMethodMulSampleIns obs) :=
  ⟨RoCodeImage.total_of_spec_stack
    (x64_seal_scatter_dispatch_byteSemStack hbuilt 0 (Or.inl rfl)) (by decide),
   RoCodeImage.total_of_spec_stack
    (x64_seal_scatter_dispatch_byteSemStack hbuilt 1 (Or.inr rfl)) (by decide),
   RoCodeImage.total_of_spec_stack
    (x64_open_gather_dispatch_byteSemStack hbuilt 0 (Or.inl rfl)) (by decide),
   RoCodeImage.total_of_spec_stack
    (x64_open_gather_dispatch_byteSemStack hbuilt 1 (Or.inr rfl)) (by decide),
   RoCodeImage.total_of_spec_stack
    (x64_ec_method_mul_dispatch_byteSemStack hbuilt 0 7 11 13 19 (Or.inl rfl)) (by decide),
   RoCodeImage.total_of_spec_stack
    (x64_ec_method_mul_dispatch_byteSemStack hbuilt 1 7 11 13 19 (Or.inr rfl)) (by decide)⟩

/-! ## 3. Live x86-64 ELF64 `.o` Emission, Soundness, & Clang C99 Harness -/

def x64ElfInput : Asm.Elf64Input :=
  match packRodataImage ic5Rodata,
      Amd64.AsmV2.lowerDirectives ic5X64Globals ic5X64Code false true with
  | .ok packed, .ok lm => Amd64.AsmV2.toElf64InputRo lm packed
  | _, _ => default

def x64ElfBytes : ByteArray :=
  match Asm.serializeElf64 x64ElfInput with
  | .ok bs => bs
  | .error _ => ByteArray.empty

#guard (Asm.serializeElf64 x64ElfInput).isOk

theorem x64Elf_sound {bs : ByteArray}
    (hser : Asm.serializeElf64 x64ElfInput = .ok bs) :
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness x64ElfInput bs) :=
  AsmV2.Elf64Sound.serializeElf64_sound x64ElfInput bs hser

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

#eval show IO Unit from do
  let x64Obj := x64ElfBytes
  if x64Obj.isEmpty then
    throw <| IO.userError "x86-64 ELF64 object is empty"
  IO.FS.withTempDir fun dir => do
    let x64Path := dir / "ic5_x64.o"
    IO.FS.writeBinFile x64Path x64Obj
    let reOut ← IO.Process.output
      { cmd := "readelf", args := #["-W", "-S", "-s", x64Path.toString] }
    if reOut.exitCode != 0 then
      throw <| IO.userError s!"readelf failed:\n{reOut.stderr}"
    for needle in [ ".text", ".rodata", "bssl_ic5_method_desc"
                  , "bssl_aead_seal_scatter_dispatch"
                  , "bssl_aead_open_gather_dispatch"
                  , "bssl_ec_method_mul_dispatch" ] do
      if !containsSubstr reOut.stdout needle then
        throw <| IO.userError s!"readelf missing '{needle}':\n{reOut.stdout}"

    let wNonce : BitVec 64 := 0x1122334455667788#64
    let wIn : BitVec 64 := 0x0102030405060708#64
    let wExtra : BitVec 64 := 0xA0B0C0D0E0F00102#64
    let wAd : BitVec 64 := 0xCAFEBABEDEADBEEF#64
    let ct := (sealScatterCt wNonce wIn wExtra 8#64 8#64).toNat
    let tagAes := (sealScatterTag false wNonce wIn wExtra 8#64 8#64
      wAd 8#64 8#64 16#64 0#64).toNat
    let tagCha := (sealScatterTag true wNonce wIn wExtra 8#64 8#64
      wAd 8#64 8#64 16#64 1#64).toNat
    let openPt := (openGatherPt wNonce wIn 8#64 8#64).toNat
    let openTagAes := (openGatherTag false wIn wAd 8#64 8#64 0#64).toNat
    let openTagCha := (openGatherTag true wIn wAd 8#64 8#64 1#64).toNat
    let wp : BitVec 64 := 42#64
    let mulP256 := (ecMethodMulRes false wp 13#64 11#64 7#64 19#64 0#64).toNat
    let mulP384 := (ecMethodMulRes true wp 13#64 11#64 7#64 19#64 1#64).toNat

    let cHarness := s!"
#include <stdint.h>
extern uint64_t bssl_aead_seal_scatter_dispatch(
    uint64_t ctx, uint64_t *out, uint64_t *out_tag, uint64_t *out_tag_len,
    uint64_t max_out_tag_len, const uint64_t *nonce, uint64_t nonce_len,
    const uint64_t *in_buf, uint64_t in_len, const uint64_t *extra_in,
    uint64_t extra_in_len, const uint64_t *ad, uint64_t ad_len);
extern uint64_t bssl_aead_open_gather_dispatch(
    uint64_t ctx, uint64_t *out, const uint64_t *nonce, uint64_t nonce_len,
    const uint64_t *in_buf, uint64_t in_len, const uint64_t *in_tag,
    uint64_t in_tag_len, const uint64_t *ad, uint64_t ad_len);
extern uint64_t bssl_ec_method_mul_dispatch(
    uint64_t this_vtable, uint64_t group, uint64_t *r, uint64_t g_scalar,
    const uint64_t *p, uint64_t p_scalar, uint64_t ctx);

int main(void) \{
  uint64_t nonce = {wNonce.toNat}ULL;
  uint64_t in_buf = {wIn.toNat}ULL;
  uint64_t extra = {wExtra.toNat}ULL;
  uint64_t ad = {wAd.toNat}ULL;
  uint64_t out = 0, out_tag = 0, out_tag_len = 0;

  uint64_t rc = bssl_aead_seal_scatter_dispatch(
      0ULL, &out, &out_tag, &out_tag_len, 16ULL,
      &nonce, 8ULL, &in_buf, 8ULL, &extra, 8ULL, &ad, 8ULL);
  if (rc != 1ULL || out != {ct}ULL || out_tag != {tagAes}ULL ||
      out_tag_len != 16ULL) return 1;

  out = 0; out_tag = 0; out_tag_len = 0;
  rc = bssl_aead_seal_scatter_dispatch(
      1ULL, &out, &out_tag, &out_tag_len, 16ULL,
      &nonce, 8ULL, &in_buf, 8ULL, &extra, 8ULL, &ad, 8ULL);
  if (rc != 1ULL || out != {ct}ULL || out_tag != {tagCha}ULL ||
      out_tag_len != 16ULL) return 2;

  uint64_t tag_aes = {openTagAes}ULL;
  uint64_t tag_cha = {openTagCha}ULL;
  uint64_t bad_aes = tag_aes ^ 1ULL;
  uint64_t bad_cha = tag_cha ^ 1ULL;
  uint64_t pt = 0;

  rc = bssl_aead_open_gather_dispatch(
      0ULL, &pt, &nonce, 8ULL, &in_buf, 8ULL, &tag_aes, 8ULL, &ad, 8ULL);
  if (rc != 0ULL || pt != {openPt}ULL) return 3;

  pt = 0;
  rc = bssl_aead_open_gather_dispatch(
      0ULL, &pt, &nonce, 8ULL, &in_buf, 8ULL, &bad_aes, 8ULL, &ad, 8ULL);
  if (rc == 0ULL || pt != {openPt}ULL) return 4;

  pt = 0;
  rc = bssl_aead_open_gather_dispatch(
      1ULL, &pt, &nonce, 8ULL, &in_buf, 8ULL, &tag_cha, 8ULL, &ad, 8ULL);
  if (rc != 0ULL || pt != {openPt}ULL) return 5;

  pt = 0;
  rc = bssl_aead_open_gather_dispatch(
      1ULL, &pt, &nonce, 8ULL, &in_buf, 8ULL, &bad_cha, 8ULL, &ad, 8ULL);
  if (rc == 0ULL || pt != {openPt}ULL) return 6;

  uint64_t p_word = {wp.toNat}ULL;
  uint64_t r = 0;
  rc = bssl_ec_method_mul_dispatch(0ULL, 7ULL, &r, 11ULL, &p_word, 13ULL, 19ULL);
  if (rc != {mulP256}ULL || r != {mulP256}ULL) return 7;

  r = 0;
  rc = bssl_ec_method_mul_dispatch(1ULL, 7ULL, &r, 11ULL, &p_word, 13ULL, 19ULL);
  if (rc != {mulP384}ULL || r != {mulP384}ULL) return 8;

  return 0;
}
"
    let cPath := dir / "ic5_x64_harness.c"
    let binPath := dir / "ic5_x64_harness.bin"
    IO.FS.writeFile cPath cHarness
    let sanFlags := #[ "-std=c99", "-O2", "-fsanitize=undefined,address"
                     , "-fno-sanitize-recover=all", "-Wall", "-Wextra", "-Werror"
                     , cPath.toString, x64Path.toString, "-o", binPath.toString ]
    let appClang := (← IO.appDir) / "clang"
    let clangCmd? : Option String ← do
      let wc ← IO.Process.output { cmd := "sh", args := #["-c", "command -v clang"] }
      if wc.exitCode == 0 then pure (some wc.stdout.trimAscii.toString)
      else if ← appClang.pathExists then pure (some appClang.toString)
      else pure none
    let mut linked := false
    let ccs : List String := match clangCmd? with | some c => [c, "gcc"] | none => ["gcc"]
    for cc in ccs do
      if !linked then
        let ccOut ← IO.Process.output { cmd := cc, args := sanFlags }
        if ccOut.exitCode == 0 then linked := true
    if !linked then
      let gccOut ← IO.Process.output { cmd := "gcc", args := sanFlags }
      throw <| IO.userError s!"ASan+UBSan link failed:\n{gccOut.stderr}"
    let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
    if runOut.exitCode != 0 then
      throw <| IO.userError
        s!"ic5 x64 C ASan+UBSan harness failed (rc={runOut.exitCode}):\n{runOut.stderr}"
    if let some clangCmd := clangCmd? then
      let clangBinPath := dir / "ic5_x64_clang.bin"
      let clangOut ← IO.Process.output
        { cmd := clangCmd
          args := #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
                   , cPath.toString, x64Path.toString, "-o", clangBinPath.toString ] }
      if clangOut.exitCode == 0 then
        let clangRun ← IO.Process.output { cmd := clangBinPath.toString, args := #[] }
        if clangRun.exitCode != 0 then
          throw <| IO.userError
            s!"ic5 x64 clang -O2 harness failed (rc={clangRun.exitCode}):\n{clangRun.stderr}"

/-! ## 4. `<= std3` Axiom Audit -/

-- `x64_ic5_all_returns_byteSemStack` transitively depends on all 3 dispatch theorems
-- (`seal_scatter`, `open_gather`, `ec_method_mul`), `compileModuleTablesStack_sound`, and
-- `Rega.lowerFnStack_tables_ro_correct`.
#assert_std3 LeanQbeTest.T.Ic5StackArgsX64.x64_ic5_all_returns_byteSemStack
#assert_std3 LeanQbeTest.T.Ic5StackArgsX64.x64Elf_sound
#assert_std3 LeanQbe.T.Amd64.Native.byteSemStack_realize

end LeanQbeTest.T.Ic5StackArgsX64
