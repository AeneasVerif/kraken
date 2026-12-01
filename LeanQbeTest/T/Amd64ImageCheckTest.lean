module

import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.LratBytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.LratBytes

/-!
# End-to-End Tests for the x86-64 Image Validator (`Amd64ImageCheckTest`)

Closed `X64V2CodeLoaded` proofs with **zero** `hbuild` hypotheses and zero trusted assembler
(`<= std3`, `0` `@[extern]`, `0` Arm64 imports):

1. A small multi-entry program (two exports, call, conditional branch, RIP-relative label
   reference, raw bytes, data words): `x64_native_image smallImg`, closed loading and entry-address
   theorems, and kernel-evaluated rejection of a tampered literal, a wrong entry offset, and a
   wrong label offset.
2. The full x86-64 `LratBytes` program (`lratCert.code`): `x64_native_image lratImg`, closed
   `X64V2CodeLoaded` at every base, and the closed `FnSpec` of `lrat_check_bytes` on the validated
   host.
3. Differential check: the kernel-validated LRAT literal is byte-for-byte what the compiled
   `assembleX64With` emits for the compiled `Driver.compileFns` output.
4. Command diagnostics (`#guard_msgs`) and `#assert_std3` on every headline theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Amd64ImageCheckTest

open Lean Lean.Meta
open Kraken LeanQbe.T LeanQbe.T.Native LeanQbe.T.Asm
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Examples.LratBytes

/-! ## 1. Small Multi-Entry Program -/

private def ins (op : Operation .W64) : _root_.Directive := .instr (.regular .W64 .W64 op)

/-- Two exported functions; `main_fn` calls `helper_fn`, branches over a RIP-relative load of
`L_data`, and is followed by raw bytes and data words. -/
def smallProg : _root_.Program :=
  [ .label "main_fn"
  , ins (.call (.rel (.label "helper_fn")))
  , ins (.jcc .z "L_done")
  , ins (.lea (.low .rax .W64) { base := some .rip, idx := none, disp := .label "L_data" })
  , .label "L_done"
  , ins .ret
  , .label "helper_fn"
  , ins (.mov (.reg (.low .rax .W64)) (.imm (.int64 7)))
  , ins (.jmp (.rel (.label "L_done")))
  , .label "L_data"
  , .byteArray ⟨#[0x90, 0x90]⟩
  , .word 4 (.int64 0x12345678)
  , .word 8 (.int64 0x1122334455667788) ]

x64_native_image smallImg := smallProg exports ["main_fn", "helper_fn"]

/-- The image has two entries, at the offsets of the two exported labels. -/
theorem smallImg_entries : smallImg.entries = [("main_fn", 0), ("helper_fn", 19)] := rfl

theorem smallImg_size : smallImg.text.size = 45 := checkImage_text_size smallImg.check _

/-- Closed: the literal is loaded at every non-wrapping base (no build hypothesis). -/
theorem smallImg_loaded (base : Int64) (hfit : base.toUInt64.toNat + 45 < 2 ^ 64) :
    X64V2CodeLoaded XedKrakenDecodeRel smallImg base (smallImg.hostOf base) :=
  checkImage_loaded_of_len smallImg.check base hfit

/-- Closed: the second export resolves to `base + 19` on the validated host. -/
theorem smallImg_helper_addr (base : Int64) (hfit : base.toUInt64.toNat + 45 < 2 ^ 64) :
    (letI := smallImg.hostOf base; Labels.label "helper_fn" = base + Int64.ofNat 19) :=
  ((smallImg_loaded base hfit).entry_label_eq (entry := "helper_fn") (off := 19) rfl).1

/-- The host program of the validated image is the source program. -/
theorem smallImg_host_prog (base : Int64) : (smallImg.hostOf base).prog = smallProg := rfl

/-- A literal with one flipped bit is rejected. -/
theorem smallImg_reject_tampered :
    checkImage .allRel32 smallProg smallImg.witness (smallImg.textNat ^^^ 1) smallImg.len
      smallImg.entries = none := by decide

/-- A wrong entry offset is rejected. -/
theorem smallImg_reject_entry :
    checkImage .allRel32 smallProg smallImg.witness smallImg.textNat smallImg.len
      [("main_fn", 0), ("helper_fn", 20)] = none := by decide

/-- A literal validated against a different program is rejected. -/
theorem smallImg_reject_prog :
    checkImage .allRel32 (smallProg ++ [ins .ret]) smallImg.witness smallImg.textNat smallImg.len
      smallImg.entries = none := by decide

/-! ## 2. Full x86-64 `LratBytes` -/

x64_native_image lratImg := LeanQbe.T.Amd64.LratBytes.lratCert.code exports ["lrat_check_bytes"]

/-- Closed (`0` build hypotheses): at every non-wrapping base the LRAT image literal is loaded on
a host whose program is the verified compiler output `lratCert.code`. -/
theorem lratImg_loaded (base : Int64)
    (hfit : base.toUInt64.toNat + lratImg.text.size < 2 ^ 64) :
    LeanQbe.T.Amd64.LratBytes.lratCert.code.IsInfixAt (lratImg.hostOf base).prog 0 ∧
    X64V2CodeLoaded XedKrakenDecodeRel lratImg base (lratImg.hostOf base) :=
  lratImg.loaded base hfit

theorem lratImg_valid_entry : lratImg.hasValidEntry "lrat_check_bytes" = true :=
  CodeImage.checkValidNat_hasValidEntry lratImg.valid (by simp)

/-- Closed: `lrat_check_bytes` is defined and satisfies its verified `FnSpec` on the validated
host at every base, with the entry at `base +` its exported offset. -/
theorem lratImg_fnSpec (base : Int64)
    (hfit : base.toUInt64.toNat + lratImg.text.size < 2 ^ 64) :
    x64Target.Defined (lratImg.hostOf base) "lrat_check_bytes" ∧
    x64Target.FnSpec (lratImg.hostOf base) "lrat_check_bytes"
      (lratBytesEnv "lrat_check_bytes" [i64, i64, i64, i64, i64, i64] [i64])
      (LeanQbe.T.Amd64.LratBytes.compiled.bound "lrat_check_bytes") 0 := by
  obtain ⟨hc, hload⟩ := lratImg_loaded base hfit
  exact LeanQbe.T.Amd64.LratBytes.lrat_bytes_module_fnspec (hh := lratImg.hostOf base) 0 hc
    hload.labels_unique
    (f := ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩)
    (by simp [lratBytesModule, lratBytesFns])

/-! ## 3. Differential Check Against the Compiled Assembler -/

run_meta do
  let dirs ← match Driver.compileFns LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget
      lratBytesModule.fns with
    | .ok ds => pure ds
    | .error e => throwError "lratBytes x64 compileFns failed: {e}"
  let blob ← match assembleX64With .allRel32 dirs none with
    | .ok b => pure b
    | .error e => throwError "assembleX64With failed: {e}"
  let litOf (nm : Name) : MetaM Nat := do
    match Lean.Kernel.whnf (← getEnv) {} (mkConst nm) with
    | .ok (.lit (.natVal n)) => pure n
    | _ => throwError "{nm} is not a Nat literal"
  let n ← litOf ``lratImg.textNat
  let len ← litOf ``lratImg.len
  unless n == encodeByteArray blob.bytes do
    throwError "kernel-validated LRAT literal differs from the compiled assembler output"
  unless len == blob.bytes.size do
    throwError "LRAT literal length {len} != assembled size {blob.bytes.size}"

/-! ## 4. Command Diagnostics -/

/-- error: x64_native_image: undefined label 'nowhere' -/
#guard_msgs in
x64_native_image badRef := [.label "f", ins (.jmp (.rel (.label "nowhere")))] exports ["f"]

/-- error: x64_native_image: duplicate label 'f' -/
#guard_msgs in
x64_native_image badDup := [.label "f", ins .ret, .label "f"] exports ["f"]

/-- error: x64_native_image: missing entry symbol 'g' -/
#guard_msgs in
x64_native_image badEntry := [.label "f", ins .ret] exports ["g"]

/-! ## 5. Axiom Audit -/

#assert_std3 LeanQbe.T.Amd64.AsmV2.ImageCheck.checkImage_text_size
#assert_std3 LeanQbe.T.Amd64.AsmV2.ImageCheck.checkImage_small
#assert_std3 LeanQbe.T.Amd64.AsmV2.ImageCheck.checkImage_refines
#assert_std3 LeanQbe.T.Amd64.AsmV2.ImageCheck.checkImage_loaded
#assert_std3 LeanQbe.T.Amd64.AsmV2.ImageCheck.checkImage_loaded_of_len
#assert_std3 LeanQbe.T.Amd64.AsmV2.ImageCheck.checkImage_hostsImage
#assert_std3 smallImg.check
#assert_std3 smallImg.valid
#assert_std3 smallImg.loaded
#assert_std3 smallImg_entries
#assert_std3 smallImg_size
#assert_std3 smallImg_loaded
#assert_std3 smallImg_helper_addr
#assert_std3 smallImg_host_prog
#assert_std3 smallImg_reject_tampered
#assert_std3 smallImg_reject_entry
#assert_std3 smallImg_reject_prog
#assert_std3 lratImg.check
#assert_std3 lratImg.valid
#assert_std3 lratImg.loaded
#assert_std3 lratImg_loaded
#assert_std3 lratImg_valid_entry
#assert_std3 lratImg_fnSpec

end LeanQbeTest.T.Amd64ImageCheckTest
