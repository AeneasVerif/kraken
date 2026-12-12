/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Ic5StackArgsCommon
import LeanQbe.T.Arm64.Native.ByteSemStack
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.AsmV2.Elf64Sound
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertProof
import LeanQbe.T.RegaStackLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainCertMeta
meta import LeanQbeTest.T.Ic5StackArgsCommon
meta import LeanQbe.T.Main
meta import LeanQbe.T.Rodata
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Arm64.Native.ByteSemRo
meta import LeanQbe.T.Arm64.Native.ByteSemStack
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Isolated AArch64 BoringSSL Stack-Args + CallTable End-to-End Test (`IC-5`)

Strictly AArch64 arch-isolated (`0` Amd64/Kraken.X64 imports, `0` `sorry`, `0` `unsafe`,
`<= std3`):
1. Compilation & `LinkedCertTablesStack` certificate over `ic5Module` + `ic5Tables` (`13`-arg,
   `10`-arg, and `7`-arg BoringSSL functions + `.callTable` dispatchers).
2. Verified NX `.rodata` + `CallTable` `RoCodeImage` (`assembleArm64RoCodeImage`) and closed,
   host-free `Arm64.Native.byteSemStack` specs + totality witnesses across all 3 arities.
3. Live AArch64 ELF64 `.o` emission (`armElfInput`, `armElf_sound`), `readelf` verification, and
   `ld.lld -m aarch64linux -shared` link check (when installed).
4. `#assert_std3` audits on all headline theorems and upstream soundness theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Ic5StackArgsArm64

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbeTest.T.Ic5StackArgs

/-! ## 0. Architecture-Isolation Guard (`0` `Amd64` / `Kraken.X64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64Mods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64Mods.isEmpty then
    throwError "Ic5StackArgsArm64Test leaked x86-64 imports: {x64Mods.toList}"

/-! ## 1. Compilation & `LinkedCertTablesStack` Certificate (`<= std3`) -/

meta section
open Lean Elab Command

private def spliceArm64StackHints (nm : Name) (fns : List Fn) : CommandElabM Unit := do
  let declNm := (← getCurrNamespace) ++ nm
  let hints : List (Hints Arm64.armIsa.Reg Empty Arm64.ArmCond) :=
    fns.map (buildLinearStackHints Arm64.armTarget.toIsa)
  let hExpr := Lean.toExpr hints
  let isaE := mkApp (mkConst ``LeanQbe.T.Target.toIsa) (mkConst ``LeanQbe.T.Arm64.armTarget)
  let hTy := mkApp (mkConst ``List [0]) (mkApp (mkConst ``LeanQbe.T.Isa.Hints) isaE)
  liftCoreM do
    let hDecl := Declaration.defnDecl {
      name := declNm, levelParams := [], type := hTy, value := hExpr,
      hints := .abbrev, safety := .safe }
    addDecl hDecl (forceExpose := true)
    compileDecl hDecl
end

run_cmd spliceArm64StackHints `ic5ArmHints ic5Module.fns

def ic5ArmCompileRes : Except String (List Arm64.armTarget.Directive × List (Sym × Nat)) :=
  compileModuleTablesStack Arm64.armTarget.toIsa Arm64.armLegalTarget
    Arm64.armTarget.frame.raBytes [] [] 0 ic5Tables ic5Module.fns ic5ArmHints

def ic5ArmFnNames : List Sym := ic5Module.fns.map Fn.name
def ic5ArmTableNames : List Sym := ic5Tables.map CallTable.name

private def ic5ArmAllCheckFn
    (res : Except String (List Arm64.armTarget.Directive × List (Sym × Nat))) : Bool :=
  match res with
  | .error _ => false
  | .ok (code, bounds) =>
    checkCompileTablesResultWithLabels Arm64.armTarget.frame.label
      Arm64.armLayout.labelsNodup Arm64.armLayout.progSmall
      (.ok (code, bounds)) ic5ArmFnNames ic5ArmTableNames [] 2048 &&
    Arm64.Native.noLitAddrProgRo code

private theorem ic5ArmAllCheckFn_parts
    {res : Except String (List Arm64.armTarget.Directive × List (Sym × Nat))}
    (h : ic5ArmAllCheckFn res = true) :
    checkCompileTablesResultWithLabels Arm64.armTarget.frame.label
      Arm64.armLayout.labelsNodup Arm64.armLayout.progSmall
      res ic5ArmFnNames ic5ArmTableNames [] 2048 = true ∧
    Arm64.Native.noLitAddrProgRo (extractCode res) = true := by
  cases res with
  | error _ => cases h
  | ok cb =>
    rcases cb with ⟨code, bounds⟩
    simp only [ic5ArmAllCheckFn, extractCode] at h ⊢
    exact (Bool.and_eq_true _ _).mp h

private theorem ic5ArmAllCheck_ok : ic5ArmAllCheckFn ic5ArmCompileRes = true := by
  t_kernel_rfl

theorem ic5Arm_check_ok :
    checkCompileTablesResultWithLabels Arm64.armTarget.frame.label
      Arm64.armLayout.labelsNodup Arm64.armLayout.progSmall
      ic5ArmCompileRes ic5ArmFnNames ic5ArmTableNames [] 2048 = true :=
  (ic5ArmAllCheckFn_parts ic5ArmAllCheck_ok).1

noncomputable def ic5ArmCert :
    LinkedCertTablesStack Arm64.armTarget Arm64.armLayout Arm64.armLegalTarget
      Arm64.armLabelClean ic5Module ic5Tables [] [] 0 2048 :=
  LinkedCertTablesStack.ofCheckWithLabels ic5ArmHints ic5Arm_check_ok

def ic5ArmCode : List Arm64.armTarget.Directive := extractCode ic5ArmCompileRes

theorem ic5ArmCode_noLitAddrRo : Arm64.Native.noLitAddrProgRo ic5ArmCode = true :=
  (ic5ArmAllCheckFn_parts ic5ArmAllCheck_ok).2

/-! ## 2. Verified NX `.rodata` + `CallTable` `RoCodeImage` & `byteSemStack` Proofs -/

def ic5ArmGlobals : List String := ic5ArmFnNames

def ic5ArmRoBuilt (img : RoCodeImage) : Prop :=
  ∃ ablob,
    Arm64.Native.assembleArm64RoCodeImage ic5ArmGlobals ic5ArmCode ic5Rodata = .ok (img, ablob)

#guard (Arm64.Native.assembleArm64RoCodeImage ic5ArmGlobals ic5ArmCode ic5Rodata).isOk

def u64OfLeBytes (bs : List UInt8) : BitVec 64 :=
  BitVec.ofInt 64 (Int.ofBytes bs)

def allLen8 (bs : List (List UInt8)) : Bool :=
  bs.all fun b => b.length == 8

/-- 13-arg BoringSSL `EVP_AEAD::seal_scatter` ABI (`8` regs `X0..X7` + `5` stack args). -/
def sealScatterAbi (ctxTag : UInt64) : NativeAbiExt :=
  { args :=
      #[ .imm ctxTag
       , .scratchPtr 0, .scratchPtr 1, .scratchPtr 2
       , .imm 16
       , .ptr 0, .len 0
       , .ptr 1, .len 1
       , .ptr 2, .len 2
       , .ptr 3, .len 3 ]
    scratch := #[8, 8, 8]
    outs := #[(0, 8), (1, 8), (2, 8)] }

/-- 10-arg BoringSSL `EVP_AEAD::open_gather` ABI (`8` regs `X0..X7` + `2` stack args). -/
def openGatherAbi (ctxTag : UInt64) : NativeAbiExt :=
  { args :=
      #[ .imm ctxTag
       , .scratchPtr 0
       , .ptr 0, .len 0
       , .ptr 1, .len 1
       , .ptr 2, .len 2
       , .ptr 3, .len 3 ]
    scratch := #[8]
    outs := #[(0, 8)] }

/-- 7-arg BoringSSL virtual `EC_METHOD::mul` ABI (`7` regs `X0..X6` + `0` stack args). -/
def ecMethodMulAbi (vtableTag group gScalar pScalar ctx : UInt64) :
    NativeAbiExt :=
  { args :=
      #[ .imm vtableTag
       , .imm group
       , .scratchPtr 0
       , .imm gScalar
       , .ptr 0
       , .imm pScalar
       , .imm ctx ]
    scratch := #[8]
    outs := #[(0, 8)] }

def sealScatterDom : NativeDom :=
  fun ins =>
    nativeArenaDomExt (sealScatterAbi 0) 128 ins &&
    decide (ins.size = 4) &&
    allLen8 ins.toList

def sealScatterPost (isChacha : Bool) (ctxTag : UInt64) : NativePost :=
  fun ins obs =>
    match ins.toList with
    | [bNonce, bIn, bExtra, bAd] =>
      let wNonce := u64OfLeBytes bNonce
      let wIn := u64OfLeBytes bIn
      let wExtra := u64OfLeBytes bExtra
      let wAd := u64OfLeBytes bAd
      let ct := sealScatterCt wNonce wIn wExtra 8#64 8#64
      let tag := sealScatterTag isChacha wNonce wIn wExtra 8#64 8#64
        wAd 8#64 8#64 16#64 ctxTag.toBitVec
      obs.rc = 1#64 ∧
      obs.outs =
        #[ Int.toBytes 8 ct.toInt
         , Int.toBytes 8 tag.toInt
         , Int.toBytes 8 (16#64 : BitVec 64).toInt ]
    | _ => False

def openGatherDom : NativeDom :=
  fun ins =>
    nativeArenaDomExt (openGatherAbi 0) 128 ins &&
    decide (ins.size = 4) &&
    allLen8 ins.toList

def openGatherPost (isChacha : Bool) (ctxTag : UInt64) : NativePost :=
  fun ins obs =>
    match ins.toList with
    | [bNonce, bIn, bTag, bAd] =>
      let wNonce := u64OfLeBytes bNonce
      let wIn := u64OfLeBytes bIn
      let wTag := u64OfLeBytes bTag
      let wAd := u64OfLeBytes bAd
      let pt := openGatherPt wNonce wIn 8#64 8#64
      let expectedTag := openGatherTag isChacha wIn wAd 8#64 8#64 ctxTag.toBitVec
      obs.rc = (wTag ^^^ expectedTag) ∧
      obs.outs = #[Int.toBytes 8 pt.toInt]
    | _ => False

def ecMethodMulDom : NativeDom :=
  fun ins =>
    nativeArenaDomExt (ecMethodMulAbi 0 0 0 0 0) 128 ins &&
    decide (ins.size = 1) &&
    allLen8 ins.toList

def ecMethodMulPost (isP384 : Bool)
    (vtableTag group gScalar pScalar ctx : UInt64) : NativePost :=
  fun ins obs =>
    match ins.toList with
    | [bP] =>
      let wp := u64OfLeBytes bP
      let res := ecMethodMulRes isP384 wp pScalar.toBitVec gScalar.toBitVec
        group.toBitVec ctx.toBitVec vtableTag.toBitVec
      obs.rc = res ∧
      obs.outs = #[Int.toBytes 8 res.toInt]
    | _ => False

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

private theorem eq_At_eq_cell64_len8 {a : BitVec 64} {bs : List UInt8} (hlen : bs.length = 8) :
    Eq (bs.At a) = cell64 a (u64OfLeBytes bs) := by
  change Eq (bs.At a) =
    Eq ((Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes bs)).toInt).At a)
  have htb : Int.toBytes 8 (Int.ofBytes bs) = bs := by
    have h1 := Int.toBytes_ofBytes_all bs
    rwa [hlen] at h1
  rw [toBytes_ofInt_eq_8, htb]

private theorem cell64_zero_of_replicate8 (a : BitVec 64) :
    Eq ((List.replicate 8 (0 : UInt8)).At a) = cell64 a 0#64 := by
  have h : List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt := by decide
  rw [h]; rfl

private theorem loadBytes_cell64 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a v ⋆ R) m) :
    m.loadBytes a 8 = some (Int.toBytes 8 v.toInt) := by
  have hm' : (Eq ((Int.toBytes 8 v.toInt).At a) ⋆ R) m := hm
  simpa [Int.toBytes_length] using
    loadBytes_sep_At (a := a) (bs := Int.toBytes 8 v.toInt) (by simp) hm'

private theorem arena4_to_cells {p0 p1 p2 p3 : BitVec 64} {b0 b1 b2 b3 : List UInt8}
    (h0 : b0.length = 8) (h1 : b1.length = 8)
    (h2 : b2.length = 8) (h3 : b3.length = 8) {m : Mem 64}
    (hm : arenaMem [(p0, b0), (p1, b1), (p2, b2), (p3, b3)] m) :
    (cell64 p0 (u64OfLeBytes b0) ⋆ cell64 p1 (u64OfLeBytes b1) ⋆
     cell64 p2 (u64OfLeBytes b2) ⋆ cell64 p3 (u64OfLeBytes b3)) m := by
  dsimp only [arenaMem] at hm
  rw [sep_emp, eq_At_eq_cell64_len8 h0, eq_At_eq_cell64_len8 h1,
      eq_At_eq_cell64_len8 h2, eq_At_eq_cell64_len8 h3] at hm
  sep_ac hm

private theorem arena1_to_cell {p0 : BitVec 64} {b0 : List UInt8}
    (h0 : b0.length = 8) {m : Mem 64} (hm : arenaMem [(p0, b0)] m) :
    cell64 p0 (u64OfLeBytes b0) m := by
  dsimp only [arenaMem] at hm
  rw [sep_emp, eq_At_eq_cell64_len8 h0] at hm
  exact hm

private theorem scr3_to_cells {p0 p1 p2 : BitVec 64} {m : Mem 64}
    (hm : arenaMem [(p0, List.replicate 8 0), (p1, List.replicate 8 0),
      (p2, List.replicate 8 0)] m) :
    (cell64 p0 0#64 ⋆ cell64 p1 0#64 ⋆ cell64 p2 0#64) m := by
  dsimp only [arenaMem] at hm
  rw [sep_emp, cell64_zero_of_replicate8, cell64_zero_of_replicate8,
      cell64_zero_of_replicate8] at hm
  sep_ac hm

private theorem scr1_to_cell {p0 : BitVec 64} {m : Mem 64}
    (hm : arenaMem [(p0, List.replicate 8 0)] m) :
    cell64 p0 0#64 m := by
  dsimp only [arenaMem] at hm
  rw [sep_emp, cell64_zero_of_replicate8] at hm
  exact hm

private theorem ic5Arm_ro_fnSpecRoStack
    {img : RoCodeImage} {ablob : Arm64.AsmV2.Arm64RoBlob}
    (hbuild : Arm64.Native.assembleArm64RoCodeImage ic5ArmGlobals ic5ArmCode ic5Rodata =
      .ok (img, ablob))
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {f : Fn} (hf : f ∈ ic5Module.fns)
    (has : Arm64.armLegalTarget.legalSig f.as = f.as)
    (hrs : Arm64.armLegalTarget.legalSig f.rs = f.rs)
    (hnoex : ∀ args m Q X X',
      ic5Env f.name f.as f.rs args m Q X → ic5Env f.name f.as f.rs args m Q X') :
    let h := Arm64.Native.arm64RoHostOfBuild ic5ArmGlobals ic5ArmCode ic5Rodata img ablob hbuild
      baseAddr
    h.prog = ic5ArmCode ++ Arm64.Native.arm64RoTailDirs ablob ∧
    h.layout.toSpec = Arm64.AsmV2.NativeBridge.mkArm64V2Layout baseAddr ∧
    Kraken.Executable.sizeBefore (@_root_.Host.exe h) ic5ArmCode.length = img.codeSize ∧
    Arm64.Native.Arm64V2RoCodeLoaded img baseAddr h ∧
    Arm64.armTarget.FnSpecRoStack h (img.roStateAt baseAddr) f.name
      (ic5Env f.name f.as f.rs) (ic5ArmCert.bound f.name) 0 := by
  let h := Arm64.Native.arm64RoHostOfBuild ic5ArmGlobals ic5ArmCode ic5Rodata img ablob hbuild
    baseAddr
  obtain ⟨hprog, hlay, _, hcodeEnd, hload, _⟩ :=
    Arm64.Native.arm64RoHostOfBuild_loaded ic5ArmGlobals ic5ArmCode ic5Rodata img ablob hbuild
      baseAddr halign hfit
  have hcm := ic5ArmCert.compile_eq
  dsimp only [compileModuleTablesStack] at hcm
  have htables : Arm64.armTarget.TablesOk h ic5Tables := by
    cases haux : compileModuleTablesStackAux Arm64.armIsa Arm64.armLegalTarget
        0 [] [] 0 ic5Tables ic5Module.fns ic5ArmCert.hints with
    | error _ => rw [haux] at hcm; cases hcm
    | ok res =>
      rcases res with ⟨cs, bs⟩
      rw [haux] at hcm
      simp only [Except.ok.injEq, Prod.mk.injEq] at hcm
      have hcodeEq : ic5ArmCert.code = cs ++ emitTables Arm64.armIsa ic5Tables :=
        hcm.1.symm
      have hinfTbl : (ic5Tables.flatMap Arm64.armFrame.emitTable).IsInfixAt h.prog cs.length :=
        ⟨Arm64.Native.arm64RoTailDirs ablob, by
          change ic5Tables.flatMap Arm64.armFrame.emitTable ++
              Arm64.Native.arm64RoTailDirs ablob = h.prog.drop cs.length
          rw [hprog, show ic5ArmCode = ic5ArmCert.code from rfl, hcodeEq, List.append_assoc,
            List.drop_left]
          rfl⟩
      exact Arm64.AsmV2.NativeBridge.arm64_tablesOk_of_v2Layout_flatMap
        hload.labels_unique hlay hinfTbl
  have hc : ic5ArmCert.code.IsInfixAt (Arm64.armTarget.mach.prog h) 0 :=
    ⟨Arm64.Native.arm64RoTailDirs ablob, by
      rw [List.drop_zero]
      exact hprog.symm⟩
  have hu : Arm64.armTarget.LabelsUnique h := fun i j l hi hj => hload.labels_unique i j l hi hj
  have hfn := (ic5ArmCert.fnSpecRoStack_noExit_id Arm64.Native.armTarget_frameStackOk h
    (img.roStateAt baseAddr) ic5Env 0 hc hu ic5Module_acyclic ic5Module_wf ic5Module_wp
    htables hf has hrs hnoex).2
  exact ⟨hprog, hlay, hcodeEnd, hload, hfn⟩

private theorem dom_to_arena {abi0 abi : NativeAbiExt}
    (heq : nativeArenaDomExt abi 128 = nativeArenaDomExt abi0 128)
    {p : NativeInputs → Bool} {ins : NativeInputs}
    (h : (nativeArenaDomExt abi0 128 ins && p ins) = true) :
    nativeArenaDomExt abi 128 ins = true := by
  rw [heq]; exact (Bool.and_eq_true _ _).mp h |>.1

/-- **Closed Host-Free AArch64 `byteSemStack` Proof (`13`-Arg `EVP_AEAD::seal_scatter`,
`8` regs `X0..X7` + `5` AAPCS64 stack args `[sp+0 .. sp+32]` through `evp_aead_seal_scatter_tbl`
(`<= std3`).** -/
theorem arm64_seal_scatter_dispatch_byteSemStack {img : RoCodeImage}
    (hbuilt : ic5ArmRoBuilt img) (ctxTag : UInt64) (isChacha : Bool)
    (htag : (ctxTag.toBitVec.setWidth 32 = 0#32 ∧ isChacha = false) ∨
            (ctxTag.toBitVec.setWidth 32 = 1#32 ∧ isChacha = true)) :
    img.SpecStack Arm64.Native.byteSemStack sealScatterDom
      "bssl_aead_seal_scatter_dispatch" (sealScatterAbi ctxTag)
      (sealScatterPost isChacha ctxTag) := by
  rcases hbuilt with ⟨ablob, hbuild⟩
  obtain ⟨_, harch, _, _, _, _, hcr, hrt, hsz63, _, _, _, _, _, _, _, hnx⟩ :=
    Arm64.Native.assembleArm64RoCodeImage_spec ic5ArmGlobals ic5ArmCode ic5Rodata img ablob hbuild
  have hentOk : ∃ off, img.entry? "bssl_aead_seal_scatter_dispatch" = some off ∧
      off < img.codeSize :=
    (RoImageOk.of_nxValid hnx).entry_ok "bssl_aead_seal_scatter_dispatch" (by decide)
  have hconfBase := Arm64.Native.arm64_conformingCallStack_of_dom (abi := sealScatterAbi ctxTag)
    (maxBytes := 128) hcr hrt hsz63 hentOk
    (by unfold maxNativeArenaBytes; decide)
    (by show 8 * (13 - 8) ≤ maxNativeArenaBytes; unfold maxNativeArenaBytes; decide)
  have hconfEx : Arm64.Native.Arm64HostConfExStack img "bssl_aead_seal_scatter_dispatch"
      (sealScatterAbi ctxTag) sealScatterDom maxNativeStack := fun ins hdom =>
    hconfBase ins (dom_to_arena rfl (p := fun ins => decide (ins.size = 4))
      ((Bool.and_eq_true _ _).mp hdom).1)
  have hdo : Arm64.Native.isDataOnlyArmProg (Arm64.Native.arm64RoTailDirs ablob) = true :=
    (Arm64.Native.arm64RoHostOfBuild_loaded ic5ArmGlobals ic5ArmCode ic5Rodata img ablob hbuild
      0 rfl (by change 0 + img.text.size < 2 ^ 64; omega)).2.2.1
  refine Arm64.Native.spec_byteSemStack_of_fnSpecRoStack
    (bound := ic5ArmCert.bound "bssl_aead_seal_scatter_dispatch") (nX := 0)
    (code := ic5ArmCode) (tail := Arm64.Native.arm64RoTailDirs ablob)
    (hostOf := Arm64.Native.arm64RoHostOfBuild ic5ArmGlobals ic5ArmCode ic5Rodata img ablob hbuild)
    harch hcr hrt hsz63
    (Nat.le_trans (ic5ArmCert.bound_le_max (f := bsslAeadSealScatterDispatchFn)
      (by simp [ic5Module])) (by unfold maxNativeStack; decide))
    rfl ic5ArmCode_noLitAddrRo hdo hconfEx ?_
  intro baseAddr halign hfit
  obtain ⟨hprog, hlay, hcodeEnd, hload, hfn⟩ :=
    ic5Arm_ro_fnSpecRoStack hbuild baseAddr halign hfit (f := bsslAeadSealScatterDispatchFn)
      (by simp [ic5Module]) (by decide) (by decide) (fun _ _ _ _ _ h => h)
  refine ⟨hprog, hlay, hcodeEnd, hload,
    ic5Env "bssl_aead_seal_scatter_dispatch" sealScatterSig [i64], hfn, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr m hm _
  have hdom' := hdom
  simp only [sealScatterDom, Bool.and_eq_true, decide_eq_true_eq] at hdom'
  have hszIns : ins.size = 4 := hdom'.1.2
  have hall8 : allLen8 ins.toList = true := hdom'.2
  have hlenIn : inBufs.length = 4 := hin.1.trans hszIns
  have hlenScr : scrBufs.length = 3 := hscr.1
  rcases inBufs with _ | ⟨⟨pN, bN⟩, _ | ⟨⟨pI, bI⟩, _ | ⟨⟨pE, bE⟩, _ | ⟨⟨pA, bA⟩, _ | _⟩⟩⟩⟩ <;>
    try (simp at hlenIn; done)
  rcases scrBufs with _ | ⟨⟨pO, bO⟩, _ | ⟨⟨pT, bT⟩, _ | ⟨⟨pL, bL⟩, _ | _⟩⟩⟩ <;>
    try (simp at hlenScr; done)
  have hi0 : ins[0] = bN := (hin.2 0 (by omega)).symm
  have hi1 : ins[1] = bI := (hin.2 1 (by omega)).symm
  have hi2 : ins[2] = bE := (hin.2 2 (by omega)).symm
  have hi3 : ins[3] = bA := (hin.2 3 (by omega)).symm
  have hlist : ins.toList = [bN, bI, bE, bA] := by
    apply List.ext_getElem (by simp [hszIns])
    intro k hk _
    rcases k with _ | _ | _ | _ | k
    · simpa [Array.getElem_toList] using hi0
    · simpa [Array.getElem_toList] using hi1
    · simpa [Array.getElem_toList] using hi2
    · simpa [Array.getElem_toList] using hi3
    · simp at hk; omega
  rw [hlist] at hall8
  simp only [allLen8, List.all_cons, List.all_nil, Bool.and_eq_true, beq_iff_eq,
    Bool.and_true] at hall8
  obtain ⟨hbNlen, hbIlen, hbElen, hbAlen⟩ := hall8
  have hbO : bO = List.replicate 8 0 := hscr.2 0 (by show 0 < 3; decide)
  have hbT : bT = List.replicate 8 0 := hscr.2 1 (by show 1 < 3; decide)
  have hbL : bL = List.replicate 8 0 := hscr.2 2 (by show 2 < 3; decide)
  subst hbO hbT hbL
  have hm1 : ((cell64 pN (u64OfLeBytes bN) ⋆ cell64 pI (u64OfLeBytes bI) ⋆
      cell64 pE (u64OfLeBytes bE) ⋆ cell64 pA (u64OfLeBytes bA)) ⋆
      (cell64 pO 0#64 ⋆ cell64 pT 0#64 ⋆ cell64 pL 0#64)) m :=
    sep_mono2 (fun _ => arena4_to_cells hbNlen hbIlen hbElen hbAlen)
      (fun _ => scr3_to_cells) m hm
  have hmCell : (cell64 pO 0#64 ⋆ cell64 pT 0#64 ⋆ cell64 pL 0#64 ⋆
      cell64 pN (u64OfLeBytes bN) ⋆ cell64 pI (u64OfLeBytes bI) ⋆
      cell64 pE (u64OfLeBytes bE) ⋆ cell64 pA (u64OfLeBytes bA) ⋆ emp) m := by
    sep_ac hm1
  change ic5Env "bssl_aead_seal_scatter_dispatch" sealScatterSig [i64]
    (ctxTag.toBitVec, pO, pT, pL, 16#64, pN, BitVec.ofNat 64 bN.length,
     pI, BitVec.ofNat 64 bI.length, pE, BitVec.ofNat 64 bE.length,
     pA, BitVec.ofNat 64 bA.length, ()) m _ _
  rw [hbNlen, hbIlen, hbElen, hbAlen]
  let ct := sealScatterCt (u64OfLeBytes bN) (u64OfLeBytes bI) (u64OfLeBytes bE) 8#64 8#64
  let tag := sealScatterTag isChacha (u64OfLeBytes bN) (u64OfLeBytes bI)
    (u64OfLeBytes bE) 8#64 8#64 (u64OfLeBytes bA) 8#64 8#64 16#64 ctxTag.toBitVec
  have hbody : sealScatterSpec isChacha
      (ctxTag.toBitVec, pO, pT, pL, 16#64, pN, BitVec.ofNat 64 8, pI, BitVec.ofNat 64 8,
       pE, BitVec.ofNat 64 8, pA, BitVec.ofNat 64 8, ()) m
      (fun rets m' => ∃ outs, ArenaReadsOuts m'
          [(pO, List.replicate 8 0), (pT, List.replicate 8 0), (pL, List.replicate 8 0)]
          #[(0, 8), (1, 8), (2, 8)] outs ∧
        sealScatterPost isChacha ctxTag ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) := by
    refine ⟨0#64, 0#64, 0#64, u64OfLeBytes bN, u64OfLeBytes bI, u64OfLeBytes bE,
      u64OfLeBytes bA, emp, hmCell, fun m' hm' => ?_⟩
    refine ⟨#[Int.toBytes 8 ct.toInt, Int.toBytes 8 tag.toInt,
      Int.toBytes 8 (16#64 : BitVec 64).toInt], ⟨rfl, fun k hk => ?_⟩, ?_⟩
    · rcases k with _ | _ | _ | k
      · have h0 : (cell64 pO ct ⋆ (cell64 pT tag ⋆ cell64 pL 16#64 ⋆
            cell64 pN (u64OfLeBytes bN) ⋆ cell64 pI (u64OfLeBytes bI) ⋆
            cell64 pE (u64OfLeBytes bE) ⋆ cell64 pA (u64OfLeBytes bA))) m' := by
          sep_ac hm'
        change Mem.loadBytes m' pO 8 = _
        exact loadBytes_cell64 h0
      · have h1 : (cell64 pT tag ⋆ (cell64 pO ct ⋆ cell64 pL 16#64 ⋆
            cell64 pN (u64OfLeBytes bN) ⋆ cell64 pI (u64OfLeBytes bI) ⋆
            cell64 pE (u64OfLeBytes bE) ⋆ cell64 pA (u64OfLeBytes bA))) m' := by
          sep_ac hm'
        change Mem.loadBytes m' pT 8 = _
        exact loadBytes_cell64 h1
      · have h2 : (cell64 pL 16#64 ⋆ (cell64 pO ct ⋆ cell64 pT tag ⋆
            cell64 pN (u64OfLeBytes bN) ⋆ cell64 pI (u64OfLeBytes bI) ⋆
            cell64 pE (u64OfLeBytes bE) ⋆ cell64 pA (u64OfLeBytes bA))) m' := by
          sep_ac hm'
        change Mem.loadBytes m' pL 8 = _
        exact loadBytes_cell64 h2
      · simp at hk; omega
    · simp [sealScatterPost, hlist, ct, tag]
  rcases htag with ⟨h0, rfl⟩ | ⟨h1, rfl⟩
  · exact Or.inl ⟨h0, hbody⟩
  · exact Or.inr ⟨h1, hbody⟩

/-- **Closed Host-Free AArch64 `byteSemStack` Proof (`10`-Arg `EVP_AEAD::open_gather`,
`8` regs `X0..X7` + `2` AAPCS64 stack args `[sp+0 .. sp+8]` through `evp_aead_open_gather_tbl`
(`<= std3`).** -/
theorem arm64_open_gather_dispatch_byteSemStack {img : RoCodeImage}
    (hbuilt : ic5ArmRoBuilt img) (ctxTag : UInt64) (isChacha : Bool)
    (htag : (ctxTag.toBitVec.setWidth 32 = 0#32 ∧ isChacha = false) ∨
            (ctxTag.toBitVec.setWidth 32 = 1#32 ∧ isChacha = true)) :
    img.SpecStack Arm64.Native.byteSemStack openGatherDom
      "bssl_aead_open_gather_dispatch" (openGatherAbi ctxTag)
      (openGatherPost isChacha ctxTag) := by
  rcases hbuilt with ⟨ablob, hbuild⟩
  obtain ⟨_, harch, _, _, _, _, hcr, hrt, hsz63, _, _, _, _, _, _, _, hnx⟩ :=
    Arm64.Native.assembleArm64RoCodeImage_spec ic5ArmGlobals ic5ArmCode ic5Rodata img ablob hbuild
  have hentOk : ∃ off, img.entry? "bssl_aead_open_gather_dispatch" = some off ∧
      off < img.codeSize :=
    (RoImageOk.of_nxValid hnx).entry_ok "bssl_aead_open_gather_dispatch" (by decide)
  have hconfBase := Arm64.Native.arm64_conformingCallStack_of_dom (abi := openGatherAbi ctxTag)
    (maxBytes := 128) hcr hrt hsz63 hentOk
    (by unfold maxNativeArenaBytes; decide)
    (by show 8 * (10 - 8) ≤ maxNativeArenaBytes; unfold maxNativeArenaBytes; decide)
  have hconfEx : Arm64.Native.Arm64HostConfExStack img "bssl_aead_open_gather_dispatch"
      (openGatherAbi ctxTag) openGatherDom maxNativeStack := fun ins hdom =>
    hconfBase ins (dom_to_arena rfl (p := fun ins => decide (ins.size = 4))
      ((Bool.and_eq_true _ _).mp hdom).1)
  have hdo : Arm64.Native.isDataOnlyArmProg (Arm64.Native.arm64RoTailDirs ablob) = true :=
    (Arm64.Native.arm64RoHostOfBuild_loaded ic5ArmGlobals ic5ArmCode ic5Rodata img ablob hbuild
      0 rfl (by change 0 + img.text.size < 2 ^ 64; omega)).2.2.1
  refine Arm64.Native.spec_byteSemStack_of_fnSpecRoStack
    (bound := ic5ArmCert.bound "bssl_aead_open_gather_dispatch") (nX := 0)
    (code := ic5ArmCode) (tail := Arm64.Native.arm64RoTailDirs ablob)
    (hostOf := Arm64.Native.arm64RoHostOfBuild ic5ArmGlobals ic5ArmCode ic5Rodata img ablob hbuild)
    harch hcr hrt hsz63
    (Nat.le_trans (ic5ArmCert.bound_le_max (f := bsslAeadOpenGatherDispatchFn)
      (by simp [ic5Module])) (by unfold maxNativeStack; decide))
    rfl ic5ArmCode_noLitAddrRo hdo hconfEx ?_
  intro baseAddr halign hfit
  obtain ⟨hprog, hlay, hcodeEnd, hload, hfn⟩ :=
    ic5Arm_ro_fnSpecRoStack hbuild baseAddr halign hfit (f := bsslAeadOpenGatherDispatchFn)
      (by simp [ic5Module]) (by decide) (by decide) (fun _ _ _ _ _ h => h)
  refine ⟨hprog, hlay, hcodeEnd, hload,
    ic5Env "bssl_aead_open_gather_dispatch" openGatherSig [i64], hfn, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr m hm _
  have hdom' := hdom
  simp only [openGatherDom, Bool.and_eq_true, decide_eq_true_eq] at hdom'
  have hszIns : ins.size = 4 := hdom'.1.2
  have hall8 : allLen8 ins.toList = true := hdom'.2
  have hlenIn : inBufs.length = 4 := hin.1.trans hszIns
  have hlenScr : scrBufs.length = 1 := hscr.1
  rcases inBufs with _ | ⟨⟨pN, bN⟩, _ | ⟨⟨pI, bI⟩, _ | ⟨⟨pT, bT⟩, _ | ⟨⟨pA, bA⟩, _ | _⟩⟩⟩⟩ <;>
    try (simp at hlenIn; done)
  rcases scrBufs with _ | ⟨⟨pO, bO⟩, _ | _⟩ <;> try (simp at hlenScr; done)
  have hi0 : ins[0] = bN := (hin.2 0 (by omega)).symm
  have hi1 : ins[1] = bI := (hin.2 1 (by omega)).symm
  have hi2 : ins[2] = bT := (hin.2 2 (by omega)).symm
  have hi3 : ins[3] = bA := (hin.2 3 (by omega)).symm
  have hlist : ins.toList = [bN, bI, bT, bA] := by
    apply List.ext_getElem (by simp [hszIns])
    intro k hk _
    rcases k with _ | _ | _ | _ | k
    · simpa [Array.getElem_toList] using hi0
    · simpa [Array.getElem_toList] using hi1
    · simpa [Array.getElem_toList] using hi2
    · simpa [Array.getElem_toList] using hi3
    · simp at hk; omega
  rw [hlist] at hall8
  simp only [allLen8, List.all_cons, List.all_nil, Bool.and_eq_true, beq_iff_eq,
    Bool.and_true] at hall8
  obtain ⟨hbNlen, hbIlen, hbTlen, hbAlen⟩ := hall8
  have hbO : bO = List.replicate 8 0 := hscr.2 0 (by show 0 < 1; decide)
  subst hbO
  have hm1 : ((cell64 pN (u64OfLeBytes bN) ⋆ cell64 pI (u64OfLeBytes bI) ⋆
      cell64 pT (u64OfLeBytes bT) ⋆ cell64 pA (u64OfLeBytes bA)) ⋆ cell64 pO 0#64) m :=
    sep_mono2 (fun _ => arena4_to_cells hbNlen hbIlen hbTlen hbAlen)
      (fun _ => scr1_to_cell) m hm
  have hmCell : (cell64 pO 0#64 ⋆ cell64 pN (u64OfLeBytes bN) ⋆
      cell64 pI (u64OfLeBytes bI) ⋆ cell64 pT (u64OfLeBytes bT) ⋆
      cell64 pA (u64OfLeBytes bA) ⋆ emp) m := by
    sep_ac hm1
  change ic5Env "bssl_aead_open_gather_dispatch" openGatherSig [i64]
    (ctxTag.toBitVec, pO, pN, BitVec.ofNat 64 bN.length,
     pI, BitVec.ofNat 64 bI.length, pT, BitVec.ofNat 64 bT.length,
     pA, BitVec.ofNat 64 bA.length, ()) m _ _
  rw [hbNlen, hbIlen, hbTlen, hbAlen]
  let pt := openGatherPt (u64OfLeBytes bN) (u64OfLeBytes bI) 8#64 8#64
  have hbody : openGatherSpec isChacha
      (ctxTag.toBitVec, pO, pN, BitVec.ofNat 64 8, pI, BitVec.ofNat 64 8,
       pT, BitVec.ofNat 64 8, pA, BitVec.ofNat 64 8, ()) m
      (fun rets m' => ∃ outs, ArenaReadsOuts m' [(pO, List.replicate 8 0)] #[(0, 8)] outs ∧
        openGatherPost isChacha ctxTag ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) := by
    refine ⟨0#64, u64OfLeBytes bN, u64OfLeBytes bI, u64OfLeBytes bT, u64OfLeBytes bA,
      emp, hmCell, fun m' hm' => ?_⟩
    have h0 : (cell64 pO pt ⋆ (cell64 pN (u64OfLeBytes bN) ⋆ cell64 pI (u64OfLeBytes bI) ⋆
        cell64 pT (u64OfLeBytes bT) ⋆ cell64 pA (u64OfLeBytes bA))) m' := by
      sep_ac hm'
    refine ⟨#[Int.toBytes 8 pt.toInt],
      ArenaReadsOuts.singleton (by change Mem.loadBytes m' pO 8 = _; exact loadBytes_cell64 h0),
      ?_⟩
    simp [openGatherPost, hlist, pt]
  rcases htag with ⟨h0, rfl⟩ | ⟨h1, rfl⟩
  · exact Or.inl ⟨h0, hbody⟩
  · exact Or.inr ⟨h1, hbody⟩

/-- **Closed Host-Free AArch64 `byteSemStack` Proof (`7`-Arg `EC_METHOD::mul`,
`7` regs `X0..X6` + `0` stack args through `ec_method_mul_tbl` (`<= std3`).** -/
theorem arm64_ec_method_mul_dispatch_byteSemStack {img : RoCodeImage}
    (hbuilt : ic5ArmRoBuilt img) (vtableTag group gScalar pScalar ctx : UInt64)
    (isP384 : Bool)
    (htag : (vtableTag.toBitVec.setWidth 32 = 0#32 ∧ isP384 = false) ∨
            (vtableTag.toBitVec.setWidth 32 = 1#32 ∧ isP384 = true)) :
    img.SpecStack Arm64.Native.byteSemStack ecMethodMulDom
      "bssl_ec_method_mul_dispatch" (ecMethodMulAbi vtableTag group gScalar pScalar ctx)
      (ecMethodMulPost isP384 vtableTag group gScalar pScalar ctx) := by
  rcases hbuilt with ⟨ablob, hbuild⟩
  obtain ⟨_, harch, _, _, _, _, hcr, hrt, hsz63, _, _, _, _, _, _, _, hnx⟩ :=
    Arm64.Native.assembleArm64RoCodeImage_spec ic5ArmGlobals ic5ArmCode ic5Rodata img ablob hbuild
  have hentOk : ∃ off, img.entry? "bssl_ec_method_mul_dispatch" = some off ∧ off < img.codeSize :=
    (RoImageOk.of_nxValid hnx).entry_ok "bssl_ec_method_mul_dispatch" (by decide)
  have hconfBase := Arm64.Native.arm64_conformingCallStack_of_dom
    (abi := ecMethodMulAbi vtableTag group gScalar pScalar ctx)
    (maxBytes := 128) hcr hrt hsz63 hentOk
    (by unfold maxNativeArenaBytes; decide)
    (by show 8 * (7 - 8) ≤ maxNativeArenaBytes; unfold maxNativeArenaBytes; decide)
  have hconfEx : Arm64.Native.Arm64HostConfExStack img "bssl_ec_method_mul_dispatch"
      (ecMethodMulAbi vtableTag group gScalar pScalar ctx) ecMethodMulDom maxNativeStack :=
    fun ins hdom => hconfBase ins (dom_to_arena rfl (p := fun ins => decide (ins.size = 1))
      ((Bool.and_eq_true _ _).mp hdom).1)
  have hdo : Arm64.Native.isDataOnlyArmProg (Arm64.Native.arm64RoTailDirs ablob) = true :=
    (Arm64.Native.arm64RoHostOfBuild_loaded ic5ArmGlobals ic5ArmCode ic5Rodata img ablob hbuild
      0 rfl (by change 0 + img.text.size < 2 ^ 64; omega)).2.2.1
  refine Arm64.Native.spec_byteSemStack_of_fnSpecRoStack
    (bound := ic5ArmCert.bound "bssl_ec_method_mul_dispatch") (nX := 0)
    (code := ic5ArmCode) (tail := Arm64.Native.arm64RoTailDirs ablob)
    (hostOf := Arm64.Native.arm64RoHostOfBuild ic5ArmGlobals ic5ArmCode ic5Rodata img ablob hbuild)
    harch hcr hrt hsz63
    (Nat.le_trans (ic5ArmCert.bound_le_max (f := bsslEcMethodMulDispatchFn)
      (by simp [ic5Module])) (by unfold maxNativeStack; decide))
    rfl ic5ArmCode_noLitAddrRo hdo hconfEx ?_
  intro baseAddr halign hfit
  obtain ⟨hprog, hlay, hcodeEnd, hload, hfn⟩ :=
    ic5Arm_ro_fnSpecRoStack hbuild baseAddr halign hfit (f := bsslEcMethodMulDispatchFn)
      (by simp [ic5Module]) (by decide) (by decide) (fun _ _ _ _ _ h => h)
  refine ⟨hprog, hlay, hcodeEnd, hload,
    ic5Env "bssl_ec_method_mul_dispatch" ecMethodMulSig [i64], hfn, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr m hm _
  have hdom' := hdom
  simp only [ecMethodMulDom, Bool.and_eq_true, decide_eq_true_eq] at hdom'
  have hszIns : ins.size = 1 := hdom'.1.2
  have hall8 : allLen8 ins.toList = true := hdom'.2
  have hlenIn : inBufs.length = 1 := hin.1.trans hszIns
  have hlenScr : scrBufs.length = 1 := hscr.1
  rcases inBufs with _ | ⟨⟨pP, bP⟩, _ | _⟩ <;> try (simp at hlenIn; done)
  rcases scrBufs with _ | ⟨⟨pR, bR⟩, _ | _⟩ <;> try (simp at hlenScr; done)
  have hi0 : ins[0] = bP := (hin.2 0 (by omega)).symm
  have hlist : ins.toList = [bP] := by
    apply List.ext_getElem (by simp [hszIns])
    intro k hk _
    rcases k with _ | k
    · simpa [Array.getElem_toList] using hi0
    · simp at hk; omega
  rw [hlist] at hall8
  simp only [allLen8, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at hall8
  have hbR : bR = List.replicate 8 0 := hscr.2 0 (by show 0 < 1; decide)
  subst hbR
  have hm1 : (cell64 pP (u64OfLeBytes bP) ⋆ cell64 pR 0#64) m :=
    sep_mono2 (fun _ => arena1_to_cell hall8) (fun _ => scr1_to_cell) m hm
  have hmCell : (cell64 pR 0#64 ⋆ cell64 pP (u64OfLeBytes bP) ⋆ emp) m := by sep_ac hm1
  change ic5Env "bssl_ec_method_mul_dispatch" ecMethodMulSig [i64]
    (vtableTag.toBitVec, group.toBitVec, pR, gScalar.toBitVec, pP,
     pScalar.toBitVec, ctx.toBitVec, ()) m _ _
  let res := ecMethodMulRes isP384 (u64OfLeBytes bP) pScalar.toBitVec gScalar.toBitVec
    group.toBitVec ctx.toBitVec vtableTag.toBitVec
  have hbody : ecMethodMulSpec isP384
      (vtableTag.toBitVec, group.toBitVec, pR, gScalar.toBitVec, pP,
       pScalar.toBitVec, ctx.toBitVec, ()) m
      (fun rets m' => ∃ outs, ArenaReadsOuts m' [(pR, List.replicate 8 0)] #[(0, 8)] outs ∧
        ecMethodMulPost isP384 vtableTag group gScalar pScalar ctx ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) := by
    refine ⟨0#64, u64OfLeBytes bP, emp, hmCell, fun m' hm' => ?_⟩
    have h0 : (cell64 pR res ⋆ cell64 pP (u64OfLeBytes bP)) m' := by sep_ac hm'
    refine ⟨#[Int.toBytes 8 res.toInt],
      ArenaReadsOuts.singleton (by change Mem.loadBytes m' pR 8 = _; exact loadBytes_cell64 h0),
      ?_⟩
    simp [ecMethodMulPost, hlist, res]
  rcases htag with ⟨h0, rfl⟩ | ⟨h1, rfl⟩
  · exact Or.inl ⟨h0, hbody⟩
  · exact Or.inr ⟨h1, hbody⟩

def ic5NonceBytes : List UInt8 := [1, 2, 3, 4, 5, 6, 7, 8]
def ic5InBytes : List UInt8 := [10, 20, 30, 40, 50, 60, 70, 80]
def ic5ExtraBytes : List UInt8 := [3, 1, 4, 1, 5, 9, 2, 6]
def ic5AdBytes : List UInt8 := [9, 8, 7, 6, 5, 4, 3, 2]
def ic5TagBytes : List UInt8 :=
  [0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0xFF, 0x11, 0x22]
def ic5PtBytes : List UInt8 :=
  [0x12, 0x34, 0x56, 0x78, 0x9A, 0xBC, 0xDE, 0xF0]

def ic5SealInputs : NativeInputs :=
  #[ic5NonceBytes, ic5InBytes, ic5ExtraBytes, ic5AdBytes]

def ic5OpenInputs : NativeInputs :=
  #[ic5NonceBytes, ic5InBytes, ic5TagBytes, ic5AdBytes]

def ic5EcInputs : NativeInputs :=
  #[ic5PtBytes]

/-- **Operational Totality Witness (`<= std3`)** across all 3 BoringSSL arities (`13`-arg
`seal_scatter`, `10`-arg `open_gather`, `7`-arg `ec_method_mul`) and both dispatch slots each. -/
theorem arm64_ic5_all_returns_byteSemStack {img : RoCodeImage}
    (hbuilt : ic5ArmRoBuilt img) :
    (∃ obs, img.ReturnsStack Arm64.Native.byteSemStack
        "bssl_aead_seal_scatter_dispatch" (sealScatterAbi 0) ic5SealInputs obs ∧
      sealScatterPost false 0 ic5SealInputs obs) ∧
    (∃ obs, img.ReturnsStack Arm64.Native.byteSemStack
        "bssl_aead_seal_scatter_dispatch" (sealScatterAbi 1) ic5SealInputs obs ∧
      sealScatterPost true 1 ic5SealInputs obs) ∧
    (∃ obs, img.ReturnsStack Arm64.Native.byteSemStack
        "bssl_aead_open_gather_dispatch" (openGatherAbi 0) ic5OpenInputs obs ∧
      openGatherPost false 0 ic5OpenInputs obs) ∧
    (∃ obs, img.ReturnsStack Arm64.Native.byteSemStack
        "bssl_aead_open_gather_dispatch" (openGatherAbi 1) ic5OpenInputs obs ∧
      openGatherPost true 1 ic5OpenInputs obs) ∧
    (∃ obs, img.ReturnsStack Arm64.Native.byteSemStack
        "bssl_ec_method_mul_dispatch" (ecMethodMulAbi 0 11 22 33 44) ic5EcInputs obs ∧
      ecMethodMulPost false 0 11 22 33 44 ic5EcInputs obs) ∧
    (∃ obs, img.ReturnsStack Arm64.Native.byteSemStack
        "bssl_ec_method_mul_dispatch" (ecMethodMulAbi 1 11 22 33 44) ic5EcInputs obs ∧
      ecMethodMulPost true 1 11 22 33 44 ic5EcInputs obs) :=
  ⟨ RoCodeImage.total_of_spec_stack
      (arm64_seal_scatter_dispatch_byteSemStack hbuilt 0 false (Or.inl ⟨rfl, rfl⟩)) (by decide)
  , RoCodeImage.total_of_spec_stack
      (arm64_seal_scatter_dispatch_byteSemStack hbuilt 1 true (Or.inr ⟨rfl, rfl⟩)) (by decide)
  , RoCodeImage.total_of_spec_stack
      (arm64_open_gather_dispatch_byteSemStack hbuilt 0 false (Or.inl ⟨rfl, rfl⟩)) (by decide)
  , RoCodeImage.total_of_spec_stack
      (arm64_open_gather_dispatch_byteSemStack hbuilt 1 true (Or.inr ⟨rfl, rfl⟩)) (by decide)
  , RoCodeImage.total_of_spec_stack
      (arm64_ec_method_mul_dispatch_byteSemStack hbuilt 0 11 22 33 44 false (Or.inl ⟨rfl, rfl⟩))
      (by decide)
  , RoCodeImage.total_of_spec_stack
      (arm64_ec_method_mul_dispatch_byteSemStack hbuilt 1 11 22 33 44 true (Or.inr ⟨rfl, rfl⟩))
      (by decide) ⟩

/-! ## 3. Live AArch64 ELF64 `.o` Emission + Soundness + `readelf` Verification -/

def armElfInput : Asm.Elf64Input :=
  match packRodataImage ic5Rodata,
      Arm64.AsmV2.lowerDirectives ic5ArmGlobals ic5ArmCode false with
  | .ok packed, .ok lm => Arm64.AsmV2.toElf64InputRo lm packed
  | _, _ => default

def armElfBytes : ByteArray :=
  match Asm.serializeElf64 armElfInput with
  | .ok bs => bs
  | .error _ => ByteArray.empty

#guard (Arm64.AsmV2.lowerDirectives ic5ArmGlobals ic5ArmCode false).isOk
#guard (Asm.serializeElf64 armElfInput).isOk

theorem armElf_sound {bs : ByteArray}
    (hser : Asm.serializeElf64 armElfInput = .ok bs) :
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness armElfInput bs) :=
  AsmV2.Elf64Sound.serializeElf64_sound armElfInput bs hser

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

#eval show IO Unit from do
  let armObj := armElfBytes
  if armObj.isEmpty then
    throw <| IO.userError "AArch64 IC-5 ELF64 object is empty"
  IO.FS.withTempDir fun dir => do
    let armPath := dir / "ic5_arm64.o"
    IO.FS.writeBinFile armPath armObj
    let reArm ← IO.Process.output
      { cmd := "readelf", args := #["-W", "-h", "-S", "-s", "-r", armPath.toString] }
    if reArm.exitCode != 0 then
      throw <| IO.userError s!"readelf AArch64 failed:\n{reArm.stderr}"
    for needle in [ "AArch64"
                  , ".text"
                  , ".rodata"
                  , "bssl_ic5_method_desc"
                  , "bssl_aead_seal_scatter_dispatch"
                  , "bssl_aead_open_gather_dispatch"
                  , "bssl_ec_method_mul_dispatch"
                  , "bssl_aead_seal_scatter_aes"
                  , "bssl_aead_seal_scatter_chacha"
                  , "bssl_ec_method_mul_p256" ] do
      if !containsSubstr reArm.stdout needle then
        throw <| IO.userError s!"AArch64 readelf missing '{needle}':\n{reArm.stdout}"
    let lldCheck ← IO.Process.output { cmd := "which", args := #["ld.lld"] }
    if lldCheck.exitCode == 0 then
      let armSo := dir / "ic5_arm64.so"
      let lldArm ← IO.Process.output
        { cmd := "ld.lld"
          args := #["-m", "aarch64linux", "-shared", "-o", armSo.toString, armPath.toString] }
      if lldArm.exitCode != 0 then
        throw <| IO.userError s!"ld.lld AArch64 shared link failed:\n{lldArm.stderr}"

/-! ## 4. `#assert_std3` Guards (`<= std3`, `0` `sorry`, `0` `unsafe`) -/

-- `arm64_ic5_all_returns_byteSemStack` transitively depends on all 3 dispatch theorems
-- (`seal_scatter`, `open_gather`, `ec_method_mul`), `compileModuleTablesStack_sound`, and
-- `Rega.lowerFnStack_tables_ro_correct`.
#assert_std3 LeanQbeTest.T.Ic5StackArgsArm64.arm64_ic5_all_returns_byteSemStack
#assert_std3 LeanQbeTest.T.Ic5StackArgsArm64.armElf_sound
#assert_std3 LeanQbe.T.Arm64.Native.byteSemStack_realize

end LeanQbeTest.T.Ic5StackArgsArm64
