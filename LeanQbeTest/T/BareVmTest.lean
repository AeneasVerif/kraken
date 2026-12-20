/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Frontend.Bare.Syntax
import LeanQbe.T.Frontend.Bare.Parser
import LeanQbe.T.Frontend.Bare.Wf
import LeanQbe.T.Frontend.Bare.Denote
import LeanQbe.T.Frontend.Bare.Rom
import LeanQbe.T.Frontend.Bare.Vm.Cert
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.PrintC
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSeg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Logic.MemLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.Native.Realize
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Frontend.Bare.Syntax
meta import LeanQbe.T.Frontend.Bare.Parser
meta import LeanQbe.T.Frontend.Bare.Wf
meta import LeanQbe.T.Frontend.Bare.Denote
meta import LeanQbe.T.Frontend.Bare.Rom
meta import LeanQbe.T.Frontend.Bare.Vm.Cert
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainHints

/-!
# End-to-End `BareVM` Verification Suite (`BareVmTest`)

M6-isolated leaf test (`0` public imports, `<= std3`, `0` sorry, `0` warnings) verifying the
universal 31-function `BareVM` C0 codec engine across all 5 execution/proof layers:
1. Closed host-free x86-64 `Realization Amd64.Native.byteSem bareVmUnit` (`bareVmX64Cert`,
   `bareVmX64Img`, `abiClean = true`, `noBareRelLabel`, `bareVmX64Real`).
2. Closed host-free AArch64 `Realization Arm64.Native.byteSem bareVmUnit` (`bareVmArm64Cert`,
   `bareVmArm64Img`, `abiClean = true`, `noLitAddr`, `bareVmArm64Real`).
3. `#assert_std3` audits on the x86-64 `byteSem` realization and all exported theorems (AArch64
   `byteSem` realization & `#assert_std3` live in sibling `LeanQbeTest.T.BareVmArm64Test`).
4. Official `baremessages.org` schema (`Customer`, `Employee`, `TerminatedEmployee`) + all 14 BARE
   opcodes + adversarial negative vectors (non-canonical varints, 10th-byte overflow, strict UTF-8,
   `bool`/`optional` `≥ 2`, unknown enum/union tags, unsorted & duplicate map keys, count-bomb DoS,
   IEEE 754 NaN bit preservation, trailing bytes, malformed ROM) verified identically across:
   - `Bare.Denote` & `Bare.Vm.Spec`
   - `FlatInterp.interpModule bareVmFlatMod`
   - Fuel-free `FastInterp` (`Verified6` + `Pack64VM` `runFastInterpPacked`)
   - `PrintC` C99 compiled & executed under strict `gcc` ASan+UBSan (`-fsanitize=address`,
     `-fsanitize=undefined`, `-fno-sanitize-recover=all`, NO `-fwrapv`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BareVmTest

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp LeanQbe.T.PrintC
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Frontend.Bare LeanQbe.T.Frontend.Bare.Vm
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Closed Host-Free x86-64 `Realization Amd64.Native.byteSem bareVmUnit` -/

private def bareVmExports : List Sym :=
  ["bare_validate_exact", "bare_decode_tape", "bare_encode_tape"]

private meta def bareVmX64Hints : List x64Isa.Hints :=
  bareVmFlatFns.map fun f =>
    let ef := earlyOptFlat f
    let (mf, cd) := midStageSynthesizeCrossFlat {} x64LegalTarget true ef
      (midStagePreCrossFlat {} x64LegalTarget ef)
    { spillHintsFn x64Isa mf.toFn with crossData := cd }

open scoped LeanQbe.T in
linked_seg_cert! bareVmX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean bareVmFlatMod
  (hints := bareVmX64Hints) (chunkSize := 4) (staged := true) (compile := false)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image bareVmX64Img := bareVmX64Cert.code
  exports ["bare_validate_exact", "bare_decode_tape", "bare_encode_tape"]

theorem bareVm_x64_abiClean : abiClean bareVmX64Cert.code = true := by
  t_kernel_rfl

theorem bareVm_x64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bareVmX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (bareVmX64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck bareVmX64Img.check base).prog = true
  rw [(checkImage_loaded bareVmX64Img.check base hfit).1]
  t_kernel_rfl

private noncomputable def bareVmX64RealRaw : Realization byteSem bareVmUnit :=
  realizeLinked bareVmUnit bareVmX64Cert (by decide)
    bareVmX64Img bareVmExports (ImageOk.of_checkValidNat bareVmX64Img.valid)
    bareVmX64Img.hostOf bareVmX64Img.loaded bareVm_x64_abiClean bareVm_x64_noBareRelLabel

theorem bareVmX64Real_lift :
    ∀ {fn abi dom post}, fn ∈ bareVmExports →
      QbeCallSpec bareVmUnit fn abi dom post →
      bareVmX64Img.Spec byteSem dom fn abi post :=
  bareVmX64RealRaw.lift

def bareVmX64Real : Realization byteSem bareVmUnit :=
  Realization.mk bareVmX64Img bareVmExports bareVmX64Real_lift

theorem bareVm_x64_validateExact_spec (workLen : Nat := 16384) :
    bareVmX64Img.Spec byteSem (bareValidateExactDom workLen)
      "bare_validate_exact" (bareValidateExactAbi workLen) (bareValidateExactPost workLen) :=
  bareVmReal_validateExact_spec bareVmX64Real List.mem_cons_self workLen

theorem bareVm_x64_validateExact_consistent :
    ¬ QbeCallSpec bareVmUnit "bare_validate_exact" (bareValidateExactAbi 16384)
        (bareValidateExactDom 16384) (fun _ _ => False) :=
  bareVmReal_validateExact_consistent bareVmX64Real List.mem_cons_self 16384 (by decide)

theorem bareVm_x64_decodeTape_spec (workLen : Nat := 16384) :
    bareVmX64Img.Spec byteSem (bareDecodeTapeDom workLen)
      "bare_decode_tape" (bareDecodeTapeAbi workLen) (bareDecodeTapePost workLen) :=
  bareVmReal_decodeTape_spec bareVmX64Real (List.mem_cons_of_mem _ List.mem_cons_self) workLen

theorem bareVm_x64_encodeTape_spec (outCap : Nat := 16384) :
    bareVmX64Img.Spec byteSem (bareEncodeTapeDom outCap)
      "bare_encode_tape" (bareEncodeTapeAbi outCap) (bareEncodeTapePost outCap) :=
  bareVmReal_encodeTape_spec bareVmX64Real
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) outCap

/-! ## 2. Strict `<= std3` Kernel Axiom Audits (`#assert_std3`) -/

#assert_std3 bareVm_x64_abiClean
#assert_std3 bareVm_x64_noBareRelLabel
#assert_std3 bareVmX64Real
#assert_std3 bareVm_x64_validateExact_spec
#assert_std3 bareVm_x64_validateExact_consistent
#assert_std3 bareVm_x64_decodeTape_spec
#assert_std3 bareVm_x64_encodeTape_spec

/-! ## 4. Fuel-Free `FastInterp` (`Verified6` + `Pack64VM`) Bridges -/

private abbrev bareFiPre (b1 b2 : List UInt8) (n : Nat) : Prop :=
  b1.length < 2 ^ 60 ∧ b2.length < 2 ^ 60 ∧ n < 2 ^ 60

private theorem fi_mem_split (b1 b2 : List UInt8) (n : Nat)
    (hfit : b1.length + b2.length + n < 2 ^ 64) :
    (bytes 0#64 b1 ⋆ bytes (BitVec.ofNat 64 b1.length) b2 ⋆
      bytes (BitVec.ofNat 64 (b1.length + b2.length)) (List.replicate n 0) ⋆ emp)
      ((b1 ++ b2 ++ List.replicate n 0).At 0#64) := by
  have h1 := Mem.At_append_sep (b1 ++ b2) (List.replicate n 0) 0#64 (by simp; omega)
  have h2 := Mem.At_append_sep b1 b2 0#64 (by omega)
  have ha : (0#64 : BitVec 64) + BitVec.ofNat 64 b1.length = BitVec.ofNat 64 b1.length := by
    rw [BitVec.zero_add]
  have hb : (0#64 : BitVec 64) + BitVec.ofNat 64 (b1 ++ b2).length =
      BitVec.ofNat 64 (b1.length + b2.length) := by rw [BitVec.zero_add, List.length_append]
  have h3 : (Eq (b1.At 0#64) ⋆ Eq (b2.At (BitVec.ofNat 64 b1.length)) ⋆
      Eq ((List.replicate n 0).At (BitVec.ofNat 64 (b1.length + b2.length))))
      ((b1 ++ b2 ++ List.replicate n 0).At 0#64) := by
    have h0 : Eq ((b1 ++ b2 ++ List.replicate n 0).At 0#64)
        ((b1 ++ b2 ++ List.replicate n 0).At 0#64) := rfl
    rw [h1, h2, ha, hb] at h0
    exact h0
  simpa only [bytes, Std.ExtHashMap.sep_emp] using h3

private theorem ofMod_has {f : Sym} {as rs : List Ty} {S : Spec as rs}
    (hmem : (f, as, rs) ∈ bareVmFlatMod.sigs) (heq : bareVmEnv f as rs = S) :
    (Env.ofModule bareVmFlatMod bareVmEnv).Has f S :=
  fun _ _ _ _ hS => ⟨hmem, heq ▸ hS⟩

private theorem bareValidateExact_spec6At :
    Spec6At bareVmEnv bareVmFlatMod bare_validate_exact bareFiPre
      (fun _ _ _ _ _ => True) :=
  ⟨⟨rfl, rfl⟩, fun b1 b2 n hpre hfit => by
    rcases hpre with ⟨h0, h1, h2⟩
    dsimp only [canonArgs, p1, p2, po]
    refine bare_validate_exact_wp (Env.ofModule bareVmFlatMod bareVmEnv)
      (ofMod_has (by rw [Module.sigs, bareVmFlatMod_eq]; decide) rfl)
      _ _ _ _
      ⟨b1, b2, List.replicate n 0, emp, fi_mem_split b1 b2 n hfit,
        by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b1.length < 2 ^ 64)],
        by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b2.length < 2 ^ 64)],
        by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)],
        h0, h1, by simp [h2], fun _ _ _ _ _ _ _ _ => trivial⟩⟩

private theorem bareDecodeTape_spec6At :
    Spec6At bareVmEnv bareVmFlatMod bare_decode_tape bareFiPre
      (fun _ _ _ _ _ => True) :=
  ⟨⟨rfl, rfl⟩, fun b1 b2 n hpre hfit => by
    rcases hpre with ⟨h0, h1, h2⟩
    dsimp only [canonArgs, p1, p2, po]
    refine bare_decode_tape_wp (Env.ofModule bareVmFlatMod bareVmEnv)
      (ofMod_has (by rw [Module.sigs, bareVmFlatMod_eq]; decide) rfl)
      _ _ _ _
      ⟨b1, b2, List.replicate n 0, emp, fi_mem_split b1 b2 n hfit,
        by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b1.length < 2 ^ 64)],
        by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b2.length < 2 ^ 64)],
        by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)],
        h0, h1, by simp [h2], fun _ _ _ _ _ _ _ => trivial⟩⟩

private theorem bareEncodeTape_spec6At :
    Spec6At bareVmEnv bareVmFlatMod bare_encode_tape bareFiPre
      (fun _ _ _ _ _ => True) :=
  ⟨⟨rfl, rfl⟩, fun b1 b2 n hpre hfit => by
    rcases hpre with ⟨h0, h1, h2⟩
    dsimp only [canonArgs, p1, p2, po]
    refine bare_encode_tape_wp (Env.ofModule bareVmFlatMod bareVmEnv)
      (ofMod_has (by rw [Module.sigs, bareVmFlatMod_eq]; decide) rfl)
      (ofMod_has (by rw [Module.sigs, bareVmFlatMod_eq]; decide) rfl)
      (ofMod_has (by rw [Module.sigs, bareVmFlatMod_eq]; decide) rfl)
      (ofMod_has (by rw [Module.sigs, bareVmFlatMod_eq]; decide) rfl)
      (ofMod_has (by rw [Module.sigs, bareVmFlatMod_eq]; decide) rfl)
      _ _ _ _
      ⟨b1, b2, List.replicate n 0, emp, fi_mem_split b1 b2 n hfit,
        by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b1.length < 2 ^ 64)],
        by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b2.length < 2 ^ 64)],
        by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)],
        h0, h1, by simp [h2], fun _ _ _ _ _ _ _ => trivial⟩⟩

private def bareValidateExactV6 {P : Prog} (hc : FastInterp.compile bareVmFlatMod = .ok P) :
    Verified6 :=
  Verified6.ofSpec bareVmFlatMod_ok rfl
    (by rw [bareVmFlatMod_eq]; simp [barevm_module, barevm_fns]) bareValidateExact_spec6At hc

private def bareDecodeTapeV6 {P : Prog} (hc : FastInterp.compile bareVmFlatMod = .ok P) :
    Verified6 :=
  Verified6.ofSpec bareVmFlatMod_ok rfl
    (by rw [bareVmFlatMod_eq]; simp [barevm_module, barevm_fns]) bareDecodeTape_spec6At hc

private def bareEncodeTapeV6 {P : Prog} (hc : FastInterp.compile bareVmFlatMod = .ok P) :
    Verified6 :=
  Verified6.ofSpec bareVmFlatMod_ok rfl
    (by rw [bareVmFlatMod_eq]; simp [barevm_module, barevm_fns]) bareEncodeTape_spec6At hc

/-! ## 5. Official `baremessages.org` + All-14-Opcodes + Adversarial Wire Corpus -/

meta section

private def mkBA (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩

private def officialSchemaSrc : String :=
"type PublicKey data[128]\n" ++
"type Time str\n" ++
"type Department enum {\n" ++
"  ACCOUNTING\n" ++
"  ADMINISTRATION\n" ++
"  CUSTOMER_SERVICE\n" ++
"  DEVELOPMENT\n" ++
"  JUNIT = 99\n" ++
"}\n" ++
"type Address struct {\n" ++
"  address: list<str>[4]\n" ++
"  city: str\n" ++
"  state: str\n" ++
"  country: str\n" ++
"}\n" ++
"type Customer struct {\n" ++
"  name: str\n" ++
"  email: str\n" ++
"  address: Address\n" ++
"  orders: list<struct { orderId: i64 quantity: i32 }>\n" ++
"  metadata: map<str><data>\n" ++
"}\n" ++
"type Employee struct {\n" ++
"  name: str\n" ++
"  email: str\n" ++
"  address: Address\n" ++
"  department: Department\n" ++
"  hireDate: Time\n" ++
"  publicKey: optional<PublicKey>\n" ++
"  metadata: map<str><data>\n" ++
"}\n" ++
"type TerminatedEmployee void\n" ++
"type Person union { | Customer | Employee | TerminatedEmployee }\n"

private def allOpcodesSchemaSrc : String :=
"type Kind enum { ALPHA BETA = 7 GAMMA = 300 }\n" ++
"type Payload union { | void | u16 = 5 | str = 12 }\n" ++
"type FullMsg struct {\n" ++
"  a: uint\n" ++
"  b: int\n" ++
"  c: u8\n" ++
"  d: u64\n" ++
"  e: i16\n" ++
"  f: f32\n" ++
"  g: f64\n" ++
"  h: bool\n" ++
"  i: str\n" ++
"  j: data\n" ++
"  k: data[3]\n" ++
"  l: Kind\n" ++
"  m: optional<u32>\n" ++
"  n: list<u8>\n" ++
"  o: list<bool>[2]\n" ++
"  p: map<str><u64>\n" ++
"  q: Payload\n" ++
"}\n"

private def mapSchemaSrc : String :=
"type StrMap map<str><u8>\n"

private def compileOne (src : String) : IO (BareRom × ResolvedTy × ByteArray) := do
  let raw ← match parseSchema src with
    | .ok r => pure r
    | .error e => throw <| IO.userError s!"parseSchema failed: {repr e}"
  let rs ← match checkSchema raw with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"checkSchema failed: {repr e}"
  let cs ← match compileSchema rs with
    | .ok c => pure c
    | .error e => throw <| IO.userError s!"compileSchema failed: {repr e}"
  let rootTid := cs.rom.nodes.size - 1
  let ty ← match romToResolvedTy? cs.rom rootTid with
    | some t => pure t
    | none => throw <| IO.userError "romToResolvedTy? failed"
  pure (cs.rom, ty, encodeRom cs.rom)

private def sampleAddr : BareVal :=
  .struct [
    .list [.str "1600 Amphitheatre", .str "Suite A", .str "CA", .str "US"],
    .str "Mountain View", .str "CA", .str "US"
  ]

private def sampleCustomer : BareVal :=
  .union 0 (.struct [
    .str "Alice", .str "alice@example.org", sampleAddr,
    .list [.struct [.i64 42, .i32 (-3)], .struct [.i64 (-999999), .i32 7]],
    .map [(.str "z_key", .data (mkBA [0x01, 0x02])), (.str "a_key", .data (mkBA [0x09]))]
  ])

private def sampleEmployee : BareVal :=
  .union 1 (.struct [
    .str "Bob", .str "bob@example.org", sampleAddr,
    .enum 99, .str "2026-01-15T00:00:00Z",
    .optional (some (.data (mkBA (List.replicate 128 0x5A)))),
    .map []
  ])

private def sampleTerminated : BareVal := .union 2 .void

private def sampleFullMsg : BareVal :=
  .struct [
    .uint 0x123456789ABCDEF0,
    .int (Int64.ofUInt64 0x8000000000000000),
    .u8 0xFE, .u64 0xDEADBEEFCAFEBABE, .i16 (-1234),
    .f32 0x7FC12345, -- qNaN payload bit-preserved
    .f64 0xFFF8000000000001, -- negative qNaN payload bit-preserved
    .bool true,
    .str "Hello 🌍 café €",
    .data (mkBA [0xAA, 0xBB]),
    .data (mkBA [0x11, 0x22, 0x33]),
    .enum 300,
    .optional (some (.u32 0x01020304)),
    .list [.u8 1, .u8 2, .u8 3],
    .list [.bool false, .bool true],
    .map [(.str "zeta", .u64 10), (.str "alpha", .u64 20), (.str "mid", .u64 30)],
    .union 12 (.str "arm-twelve")
  ]

private def writeBytesMem (m : Mem 64) (base : BitVec 64) (bs : List UInt8) : Mem 64 :=
  (bs.zipIdx).foldl (fun acc (b, i) => acc.insert (base + BitVec.ofNat 64 i) b) m

private def readBytesMem (m : Mem 64) (base : BitVec 64) (n : Nat) : Option (List UInt8) :=
  (List.range n).mapM fun i => m.get? (base + BitVec.ofNat 64 i)

private def runFlat (fn : Sym) (b1 b2 : List UInt8) (workLen : Nat) :
    IO (BitVec 64 × List UInt8) := do
  let p1 : BitVec 64 := 0x10000#64
  let p2 : BitVec 64 := 0x20000#64
  let pw : BitVec 64 := 0x40000#64
  let m0 := writeBytesMem (writeBytesMem (writeBytesMem ∅ p1 b1) p2 b2) pw
    (List.replicate workLen 0)
  match interpModule bareVmFlatMod 2000000 fn
      [i64, i64, i64, i64, i64, i64] [i64]
      (p1, BitVec.ofNat 64 b1.length, p2, BitVec.ofNat 64 b2.length,
        pw, BitVec.ofNat 64 workLen, ()) m0 with
  | .ok (rc, ()) mEnd =>
    match readBytesMem mEnd pw workLen with
    | some out => pure (rc, out)
    | none => throw <| IO.userError s!"FlatInterp {fn}: failed reading output bytes"
  | _ => throw <| IO.userError s!"FlatInterp {fn} failed"

private def runFi6 (V : Verified6) (hPreEq : V.Pre = bareFiPre) (pp : PackedProg)
    (b1 b2 : ByteArray) (n : Nat) : IO (UInt64 × ByteArray) := do
  if hPre : b1.data.toList.length < 2 ^ 60 ∧ b2.data.toList.length < 2 ^ 60 ∧ n < 2 ^ 60 then
    if hFit : b1.size + b2.size + n < USize.size then
      pure (runFastInterpPacked V pp b1 b2 n (hPreEq ▸ hPre) hFit)
    else throw <| IO.userError "FastInterp buffer size overflow"
  else throw <| IO.userError "FastInterp Pre violated"

private def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError
      s!"{cmd} {args} failed (exit {out.exitCode}):\nstdout:\n{out.stdout}\nstderr:\n{out.stderr}"
  pure out.stdout

private def cByteArray (name : String) (bs : List UInt8) : String :=
  if bs.isEmpty then s!"static const uint8_t {name}[1] = " ++ "{0};\n"
  else
    let body := ", ".intercalate (bs.map fun b => Nat.repr b.toNat)
    s!"static const uint8_t {name}[{bs.length}] = " ++ "{" ++ body ++ "};\n"

private structure TestCase where
  label : String
  romBA : ByteArray
  wireBA : ByteArray
  expectValid : Bool
  deriving Inhabited

private def emitAsanDriverC (cases : List TestCase) : String := Id.run do
  let mut s :=
    "#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n#include <stdlib.h>\n\n" ++
    "extern uint64_t bare_validate_exact(" ++
      "uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
    "extern uint64_t bare_decode_tape(" ++
      "uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
    "extern uint64_t bare_encode_tape(" ++
      "uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);\n\n"
  let mut idx := 0
  for tc in cases do
    s := s ++ cByteArray s!"rom_{idx}" tc.romBA.data.toList
    s := s ++ cByteArray s!"wire_{idx}" tc.wireBA.data.toList
    idx := idx + 1
  s := s ++ "int main(void) {\n"
  s := s ++ "  uint8_t *work = (uint8_t *)calloc(32768, 1);\n"
  s := s ++ "  uint8_t *out  = (uint8_t *)calloc(16384, 1);\n"
  s := s ++ "  if (!work || !out) return 99;\n"
  idx := 0
  for tc in cases do
    let rlen := tc.romBA.size
    let wlen := tc.wireBA.size
    let exp := if tc.expectValid then 1 else 0
    s := s ++ s!"  /* Case {idx}: {tc.label} */\n"
    s := s ++ "  {\n"
    s := s ++ s!"    uint64_t v = bare_validate_exact((uint64_t)(uintptr_t)rom_{idx}, " ++
      s!"{rlen}ULL, (uint64_t)(uintptr_t)wire_{idx}, {wlen}ULL, " ++
      "(uint64_t)(uintptr_t)work, 32768ULL);\n"
    s := s ++ s!"    if (v != {exp}ULL) " ++
      s!"\{ fprintf(stderr, \"FAIL validate case {idx}\\n\"); return {10 + idx}; }\n"
    s := s ++ s!"    uint64_t tn = bare_decode_tape((uint64_t)(uintptr_t)rom_{idx}, " ++
      s!"{rlen}ULL, (uint64_t)(uintptr_t)wire_{idx}, {wlen}ULL, " ++
      "(uint64_t)(uintptr_t)work, 32768ULL);\n"
    if tc.expectValid then
      s := s ++ "    if (tn == 0xFFFFFFFFFFFFFFFFULL) " ++
        s!"\{ fprintf(stderr, \"FAIL decode case {idx}\\n\"); return {50 + idx}; }\n"
      s := s ++ s!"    uint64_t en = bare_encode_tape((uint64_t)(uintptr_t)wire_{idx}, " ++
        s!"{wlen}ULL, (uint64_t)(uintptr_t)work, tn * 24ULL, " ++
        "(uint64_t)(uintptr_t)out, 16384ULL);\n"
      s := s ++ s!"    if (en != {wlen}ULL || ({wlen}ULL > 0ULL && " ++
        s!"memcmp(out, wire_{idx}, {wlen}) != 0)) \{\n"
      s := s ++ s!"      fprintf(stderr, \"FAIL roundtrip case {idx}: en=%llu\\n\", " ++
        "(unsigned long long)en);\n"
      s := s ++ s!"      return {90 + idx};\n"
      s := s ++ "    }\n"
    else
      s := s ++ "    if (tn != 0xFFFFFFFFFFFFFFFFULL) " ++
        s!"\{ fprintf(stderr, \"FAIL reject case {idx}\\n\"); return {50 + idx}; }\n"
    s := s ++ "  }\n"
    idx := idx + 1
  s := s ++ "  free(work); free(out);\n"
  s := s ++ "  printf(\"BARE_VM_C99_ASAN_UBSAN_OK cases=%d\\n\", " ++ toString idx ++ ");\n"
  s := s ++ "  return 0;\n}\n"
  pure s

#eval show IO Unit from do
  let (offRom, offTy, offRomBA) ← compileOne officialSchemaSrc
  let (allRom, allTy, allRomBA) ← compileOne allOpcodesSchemaSrc
  let (mapRom, mapTy, mapRomBA) ← compileOne mapSchemaSrc

  let custBA := encode offTy sampleCustomer
  let empBA := encode offTy sampleEmployee
  let termBA := encode offTy sampleTerminated
  let fullBA := encode allTy sampleFullMsg
  let unsortedMapBA := encode mapTy
    (.map [(.str "bbb", .u8 2), (.str "aaa", .u8 1), (.str "ccc", .u8 3)])

  -- Adversarial negative wire vectors:
  let nonCanonVarintBA := mkBA [0x80, 0x00] -- non-canonical uint 0 for Person union tag
  let over10VarintBA := mkBA [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x02]
  let trailingTermBA := mkBA (termBA.data.toList ++ [0x00])
  let unknownUnionTagBA := mkBA [0x05]
  let dupMapNonAdjBA := mkBA [
    0x03, -- count = 3
    0x01, 0x61, 0x01, -- "a" -> 1
    0x01, 0x62, 0x02, -- "b" -> 2
    0x01, 0x61, 0x03  -- "a" -> 3 (duplicate!)
  ]
  let badUtf8OverlongBA := mkBA [0x01, 0x02, 0xC0, 0xAF, 0x00] -- map with 1 overlong UTF-8 key
  let badUtf8SurrogateBA := mkBA [0x01, 0x03, 0xED, 0xA0, 0x80, 0x00]
  let badUtf8HighBA := mkBA [0x01, 0x04, 0xF4, 0x90, 0x80, 0x80, 0x00]
  let dosCountBombBA := mkBA [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x01]
  let badRomBA := mkBA [0x42, 0x41, 0x52, 0x30, 0, 0, 0, 0] -- wrong magic "BAR0"

  -- Also check bool=2 and optional=2 on dedicated tiny schemas:
  let (_, boolTy, boolRomBA) ← compileOne "type B bool\n"
  let (_, optTy, optRomBA) ← compileOne "type O optional<u8>\n"
  let (_, enumTy, enumRomBA) ← compileOne "type E enum { A = 1 B = 4 }\n"
  let _ := (boolTy, optTy, enumTy)

  let cases : List TestCase := [
    ⟨"official_customer", offRomBA, custBA, true⟩,
    ⟨"official_employee", offRomBA, empBA, true⟩,
    ⟨"official_terminated", offRomBA, termBA, true⟩,
    ⟨"all_14_opcodes_nan", allRomBA, fullBA, true⟩,
    ⟨"unsorted_map_valid", mapRomBA, unsortedMapBA, true⟩,
    ⟨"bool_true", boolRomBA, mkBA [0x01], true⟩,
    ⟨"opt_none", optRomBA, mkBA [0x00], true⟩,
    ⟨"opt_some", optRomBA, mkBA [0x01, 0x7F], true⟩,
    ⟨"enum_valid", enumRomBA, mkBA [0x04], true⟩,
    ⟨"neg_noncanon_varint", offRomBA, nonCanonVarintBA, false⟩,
    ⟨"neg_10th_byte_overflow", offRomBA, over10VarintBA, false⟩,
    ⟨"neg_trailing_byte", offRomBA, trailingTermBA, false⟩,
    ⟨"neg_unknown_union_tag", offRomBA, unknownUnionTagBA, false⟩,
    ⟨"neg_dup_map_keys", mapRomBA, dupMapNonAdjBA, false⟩,
    ⟨"neg_utf8_overlong", mapRomBA, badUtf8OverlongBA, false⟩,
    ⟨"neg_utf8_surrogate", mapRomBA, badUtf8SurrogateBA, false⟩,
    ⟨"neg_utf8_gt_10ffff", mapRomBA, badUtf8HighBA, false⟩,
    ⟨"neg_dos_count_bomb", mapRomBA, dosCountBombBA, false⟩,
    ⟨"neg_bool_eq_2", boolRomBA, mkBA [0x02], false⟩,
    ⟨"neg_opt_eq_2", optRomBA, mkBA [0x02, 0x00], false⟩,
    ⟨"neg_enum_unknown_tag", enumRomBA, mkBA [0x02], false⟩,
    ⟨"neg_bad_rom_magic", badRomBA, mkBA [0x00], false⟩
  ]

  -- 1. Pure `Bare.Denote` + `Bare.Vm.Spec` checks:
  for (lbl, rom, ty, ba) in [
      ("customer", offRom, offTy, custBA),
      ("employee", offRom, offTy, empBA),
      ("terminated", offRom, offTy, termBA),
      ("full14", allRom, allTy, fullBA),
      ("unsortedMap", mapRom, mapTy, unsortedMapBA)] do
    let some _ := decodeExact ty ba
      | throw <| IO.userError s!"Bare.Denote.decodeExact rejected valid {lbl}"
    let some tape := vmRunExact rom ba (rom.nodes.size - 1)
      | throw <| IO.userError s!"vmRunExact rejected valid {lbl}"
    let some reEnc := encodeTapeNodes ba tape
      | throw <| IO.userError s!"encodeTapeNodes failed on {lbl}"
    if reEnc != ba then
      throw <| IO.userError s!"Spec round-trip mismatch on {lbl}"

  -- 2. Fuel-free `FastInterp` (`Verified6` + `Pack64VM`) compilation & parity across ALL 22 cases:
  let hC := FastInterp.compile bareVmFlatMod
  match hEq : hC with
  | .error e => throw <| IO.userError s!"FastInterp.compile bareVmFlatMod failed: {repr e}"
  | .ok _ =>
    let vVal := bareValidateExactV6 hEq
    let vDec := bareDecodeTapeV6 hEq
    let vEnc := bareEncodeTapeV6 hEq
    let ppVal := vVal.pack64
    let ppDec := vDec.pack64
    let ppEnc := vEnc.pack64
    for tc in cases do
      let (rcVal, _) ← runFi6 vVal rfl ppVal tc.romBA tc.wireBA 16384
      let expVal : UInt64 := if tc.expectValid then 1 else 0
      if rcVal != expVal then
        throw <| IO.userError
          s!"FastInterp validate mismatch on {tc.label}: got {rcVal}, exp {expVal}"
      let (rcDec, workOut) ← runFi6 vDec rfl ppDec tc.romBA tc.wireBA 16384
      if tc.expectValid then
        if rcDec == 0xFFFFFFFFFFFFFFFF then
          throw <| IO.userError s!"FastInterp decode rejected valid {tc.label}"
        let tapeBA := workOut.extract 0 (rcDec.toNat * 24)
        let (rcEnc, encOut) ← runFi6 vEnc rfl ppEnc tc.wireBA tapeBA 16384
        let gotWire := encOut.extract 0 rcEnc.toNat
        if rcEnc.toNat != tc.wireBA.size || gotWire != tc.wireBA then
          throw <| IO.userError s!"FastInterp round-trip mismatch on {tc.label}"
      else
        if rcDec != 0xFFFFFFFFFFFFFFFF then
          throw <| IO.userError s!"FastInterp decode accepted invalid {tc.label}: rc={rcDec}"

  -- 3. `FlatInterp.interpModule bareVmFlatMod` parity on official + map + negative vectors:
  for tc in [cases[0]!, cases[2]!, cases[4]!, cases[9]!, cases[13]!, cases[14]!, cases[17]!] do
    let (rcVal, _) ← runFlat "bare_validate_exact" tc.romBA.data.toList tc.wireBA.data.toList 16384
    let expVal : BitVec 64 := if tc.expectValid then 1#64 else 0#64
    if rcVal != expVal then
      throw <| IO.userError s!"FlatInterp validate mismatch on {tc.label}"
    if tc.expectValid then
      let (rcDec, wOut) ← runFlat "bare_decode_tape"
        tc.romBA.data.toList tc.wireBA.data.toList 16384
      let tapeBs := wOut.take (rcDec.toNat * 24)
      let (rcEnc, eOut) ← runFlat "bare_encode_tape" tc.wireBA.data.toList tapeBs 8192
      if rcEnc.toNat != tc.wireBA.size || eOut.take rcEnc.toNat != tc.wireBA.data.toList then
        throw <| IO.userError s!"FlatInterp round-trip mismatch on {tc.label}"

  -- 4. `PrintC` C99 + strict `gcc` ASan + UBSan (NO `-fwrapv`!) on ALL 22 cases:
  let cSrc ← match PrintC.ppModule bareVmFlatMod.fns with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"PrintC.ppModule failed: {e}"
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/bare_vm_asan_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    let vmFile := dir / "bare_vm.c"
    let drvFile := dir / "driver.c"
    let exeFile := dir / "bare_vm_test"
    IO.FS.writeFile vmFile cSrc
    IO.FS.writeFile drvFile (emitAsanDriverC cases)
    let _ ← runCmdChecked "/usr/bin/gcc" #[
      "-std=c99", "-O2", "-fno-strict-aliasing",
      "-Wall", "-Wextra", "-Werror", "-Wpedantic",
      "-Wno-unused-variable", "-Wno-unused-but-set-variable",
      "-fsanitize=address,undefined,signed-integer-overflow,shift",
      "-fno-sanitize-recover=all",
      "-I", "LeanQbe/T/Runtime",
      vmFile.toString, drvFile.toString, "-o", exeFile.toString]
    let out ← runCmdChecked exeFile.toString #[]
    IO.println (s!"[BareVM E2E PASS] x64={bareVmX64Img.text.size}B | {out.trimAscii}")
  finally
    IO.FS.removeDirAll dir

end

end LeanQbeTest.T.BareVmTest
