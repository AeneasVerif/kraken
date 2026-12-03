module

import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.LratBytes
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Tests for the AArch64 Image Validator (`Arm64ImageCheckTest`)

Closed `Arm64V2CodeLoaded` proofs with no build hypothesis: the only evidence about the bytes is
`checkImage … = true`, checked by the kernel.

1. A small two-entry program with forward and backward branches, a cross-function branch, a
   deduplicated literal pool behind a pad word, and both entries exported.
2. The same program through `unique` (label uniqueness supplied as a proof), and its check
   assembled from two per-chunk walks.
3. Rejection: a flipped text bit, a wrong label hint, a wrong label offset, a wrong pool
   constant, an entry that is not a label, and a duplicated label key all fail the check.
4. The full AArch64 `LratBytes` program (`lratCert.code`), in both modes; the structural mode
   takes label uniqueness from the compiler certificate.
5. `#assert_std3` on every headline theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Arm64ImageCheckTest

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck

/-! ## 1. Small Multi-Entry Program -/

/-- `f` (offset 0) and `g` (offset 16) share the tail `done` (offset 32). Nine instructions end
at byte 36, so a pad word precedes the pool at byte 40; the constant of `f` is reused by `g`. -/
def smallDirs : Program :=
  [ .label "f"
  , .instr ⟨.W64, .LDR (.low (.reg .X0) .W64)
      (.lit (.pool { expr := .int64 (Int64.ofInt 0x1122334455667788) }))⟩
  , .label "f.loop"
  , .instr ⟨.W64, .CBZ (.low (.reg .X1) .W64) (.label "done")⟩
  , .instr ⟨.W64, .ADD_e (.low (.reg .X0) .W64) (.low (.reg .X0) .W64)
      (.imm { imm := .int64 (Int64.ofInt 1), shift := .S0 })⟩
  , .instr ⟨.W64, .B (.label "f.loop")⟩
  , .label "g"
  , .instr ⟨.W64, .LDR (.low (.reg .X0) .W64)
      (.lit (.pool { expr := .int64 (Int64.ofInt 0x0123456789abcdef) }))⟩
  , .instr ⟨.W64, .LDR (.low (.reg .X1) .W64)
      (.lit (.pool { expr := .int64 (Int64.ofInt 0x1122334455667788) }))⟩
  , .instr ⟨.W64, .TBNZ (.low (.reg .X0) .W64) 37 (.label "f")⟩
  , .instr ⟨.W64, .NOP⟩
  , .label "done"
  , .instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩ ]

arm64_image_check smallImg := smallDirs exports ["f", "g"]

example : smallImg.codeEnd = 36 := rfl
example : smallImg.textLen = 56 := rfl
example : smallImg.numLabels = 4 := rfl
example : smallImg.needPad = true := by decide
example : smallImg.poolStart = 40 := by decide
example : smallImg.pool = [0x1122334455667788, 0x0123456789abcdef] := by decide
example : smallImg.entries = [("f", 0), ("g", 16)] := rfl

/-- The image is loaded at every non-wrapping address; the statement has no hypothesis about an
assembler run. -/
theorem small_loaded (base : Int64)
    (hfit : base.toUInt64.toNat + smallImg.image.text.size < 2 ^ 64) :
    Arm64V2CodeLoaded ArmXmlKrakenDecodeRel smallImg.image base
      (imageHostOf smallImg.core base) :=
  smallImg.loaded base hfit

theorem small_text_size : smallImg.image.text.size = 56 :=
  checkImageCore_textSize smallImg.core

/-- With the literal size, the fit hypothesis is a plain bound on `base`. -/
theorem small_loaded_of_bound (base : Int64) (hfit : base.toUInt64.toNat + 56 < 2 ^ 64) :
    Arm64V2CodeLoaded ArmXmlKrakenDecodeRel smallImg.image base
      (imageHostOf smallImg.core base) :=
  smallImg.loaded base (by rw [small_text_size]; exact hfit)

theorem small_entry_f : smallImg.image.hasValidEntry "f" = true :=
  checkImageCore_hasValidEntry smallImg.core (by decide)

theorem small_entry_g : smallImg.image.hasValidEntry "g" = true :=
  checkImageCore_hasValidEntry smallImg.core (by decide)

/-- Both entries resolve to `base` plus their literal offsets in the host. -/
theorem small_entry_addrs (base : Int64)
    (hfit : base.toUInt64.toNat + smallImg.image.text.size < 2 ^ 64) :
    (letI := imageHostOf smallImg.core base; _root_.Labels.label "f") = base + Int64.ofNat 0 ∧
    (letI := imageHostOf smallImg.core base; _root_.Labels.label "g") = base + Int64.ofNat 16 :=
  ⟨((small_loaded base hfit).entry_label_eq (entry := "f") (off := 0) (by decide)).1,
   ((small_loaded base hfit).entry_label_eq (entry := "g") (off := 16) (by decide)).1⟩

/-- The checked directives start the host program (what `Native.realize` needs). -/
theorem small_infix (base : Int64) :
    smallDirs.IsInfixAt (@_root_.Host.prog (imageHostOf smallImg.core base)) 0 :=
  imageHostOf_infixAt smallImg.core base

/-! ## 2. Label Uniqueness Supplied as a Proof -/

theorem smallDirs_unique : ∀ (i j : Nat) (l : String),
    smallDirs[i]? = some (.label l) → smallDirs[j]? = some (.label l) → i = j :=
  smallImg.dirs_labelsUnique (checkImage_labelsUnique smallImg.checked)

arm64_image_check smallImgU := smallDirs exports ["g"] unique smallDirs_unique

theorem smallU_loaded (base : Int64)
    (hfit : base.toUInt64.toNat + smallImgU.image.text.size < 2 ^ 64) :
    Arm64V2CodeLoaded ArmXmlKrakenDecodeRel smallImgU.image base
      (imageHostOf smallImgU.core base) :=
  smallImgU.loaded base hfit

example : smallImgU.entries = [("g", 16)] := rfl
example : smallImgU.textNat = smallImg.textNat := rfl

/-- Per-chunk checks compose: `f` and the rest of the program are walked separately, each from
the offset and label row where the previous chunk ended. -/
theorem small_core_chunked : checkImageCore smallDirs smallImg ["f", "g"] = true :=
  checkImageCore_of_walk (by decide)
    (smallImg.walk_append_of (a := smallDirs.take 6) (b := smallDirs.drop 6) (r := (16, 2))
      (by decide) (by decide))

/-! ## 3. Rejection -/

/-- One flipped bit of the first instruction word. -/
example : checkImage smallDirs { smallImg with textNat := smallImg.textNat ^^^ 1 }
    ["f", "g"] = false := by decide

/-- One flipped bit of the pad word. -/
example : checkImage smallDirs { smallImg with textNat := smallImg.textNat ^^^ (1 <<< (8 * 36)) }
    ["f", "g"] = false := by decide

/-- One flipped bit of the second pool constant. -/
example : checkImage smallDirs { smallImg with textNat := smallImg.textNat ^^^ (1 <<< (8 * 48)) }
    ["f", "g"] = false := by decide

/-- A label hint that names another table row. -/
example : checkImage smallDirs { smallImg with hints := smallImg.hints ^^^ (1 <<< (8 * 4)) }
    ["f", "g"] = false := by decide

/-- A label offset moved by one instruction. -/
example : checkImage smallDirs { smallImg with lblOffs := smallImg.lblOffs + (4 <<< 64) }
    ["f", "g"] = false := by decide

/-- An entry offset that is no label of that name. -/
example : checkImage smallDirs { smallImg with entries := [("f", 0), ("g", 20)] }
    ["f", "g"] = false := by decide

/-- A required entry that is not exported. -/
example : checkImage smallDirs smallImg ["f", "g", "h"] = false := by decide

/-- A program that differs from the checked one in a single operand. -/
example : checkImage (smallDirs.set 3 (.instr ⟨.W64, .CBZ (.low (.reg .X2) .W64) (.label "done")⟩))
    smallImg ["f", "g"] = false := by decide

/-- Two table rows with one key fail the uniqueness scan. -/
example : ({ smallImg with numLabels := 2, keyBits := 8, lblKeys := 0x0707 } : ImageLit).keysNodup 2
    = false := by decide

/-! ## 4. Full AArch64 `LratBytes` -/

open LeanQbe.T.Arm64.LratBytes in
arm64_image_check lratImg := lratCert.code exports ["lrat_check_bytes"]

/-- **`hbuild` closed for AArch64 LRAT.** The image of `lratCert.code` is loaded at every
non-wrapping address; the theorem has no assembler or build hypothesis. -/
theorem lrat_loaded (base : Int64)
    (hfit : base.toUInt64.toNat + lratImg.image.text.size < 2 ^ 64) :
    Arm64V2CodeLoaded ArmXmlKrakenDecodeRel lratImg.image base
      (imageHostOf lratImg.core base) :=
  lratImg.loaded base hfit

theorem lrat_text_size : lratImg.image.text.size = lratImg.textLen :=
  checkImageCore_textSize lratImg.core

theorem lrat_entry : lratImg.image.hasValidEntry "lrat_check_bytes" = true :=
  checkImageCore_hasValidEntry lratImg.core (by decide)

/-- The compiler certificate's code starts the host program at every address. -/
theorem lrat_infix (base : Int64) :
    LeanQbe.T.Arm64.LratBytes.lratCert.code.IsInfixAt
      (@_root_.Host.prog (imageHostOf lratImg.core base)) 0 :=
  imageHostOf_infixAt lratImg.core base

/-- Host-family form consumed by a realization: code prefix and loaded image together. -/
theorem lrat_hosts (base : Int64)
    (hfit : base.toUInt64.toNat + lratImg.image.text.size < 2 ^ 64) :
    LeanQbe.T.Arm64.LratBytes.lratCert.code.IsInfixAt
        (@_root_.Host.prog (imageHostOf lratImg.core base)) 0 ∧
      Arm64V2CodeLoaded ArmXmlKrakenDecodeRel lratImg.image base
        (imageHostOf lratImg.core base) :=
  lratImg.hosts base hfit

/-- Label uniqueness of the certificate's code, from the compiler's label discipline (no scan
over the labels). -/
theorem lratCode_unique : ∀ (i j : Nat) (l : String),
    LeanQbe.T.Arm64.LratBytes.lratCert.code[i]? = some (.label l) →
    LeanQbe.T.Arm64.LratBytes.lratCert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts LeanQbe.T.Arm64.LratBytes.lratCert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    LeanQbe.T.Arm64.LratBytes.lratCert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

open LeanQbe.T.Arm64.LratBytes in
arm64_image_check lratImgU := lratCert.code exports ["lrat_check_bytes"] unique lratCode_unique

/-- The same image without the label scan: uniqueness is the certificate's. -/
theorem lratU_loaded (base : Int64)
    (hfit : base.toUInt64.toNat + lratImgU.image.text.size < 2 ^ 64) :
    Arm64V2CodeLoaded ArmXmlKrakenDecodeRel lratImgU.image base
      (imageHostOf lratImgU.core base) :=
  lratImgU.loaded base hfit

example : lratImgU.textNat = lratImg.textNat := rfl

#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImage_loaded
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImageCore_loaded
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImage_labelsUnique
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImage_core
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImageCore_progSmall
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImageCore_validNat
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImageCore_textSize
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImageCore_hasValidEntry
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.imageHostOf_prog
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.imageHostOf_infixAt
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.ImageLit.walk_append
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.ImageLit.walk_append_of
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImageCore_of_walk
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.ImageLit.prog_labelsUnique
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.ImageLit.dirs_labelsUnique
#assert_std3 smallImg.checked
#assert_std3 smallImg.loaded
#assert_std3 small_loaded
#assert_std3 small_loaded_of_bound
#assert_std3 small_entry_addrs
#assert_std3 small_infix
#assert_std3 smallImgU.core
#assert_std3 smallU_loaded
#assert_std3 lratImg.checked
#assert_std3 lratImg.loaded
#assert_std3 lrat_loaded
#assert_std3 lrat_infix
#assert_std3 lrat_hosts
#assert_std3 lratImgU.hosts
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImage_hosts
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImageCore_hosts
#assert_std3 small_core_chunked
#assert_std3 lratCode_unique
#assert_std3 lratImgU.core
#assert_std3 lratU_loaded

/-! ## 6. Flatten & PoolTail Helpers -/

private theorem smallDirs_eq_flatten :
    smallDirs = [smallDirs.take 6, smallDirs.drop 6].flatten := by
  decide

theorem smallDirs_abiClean_flatten :
    LeanQbe.T.Arm64.Native.abiClean [smallDirs.take 6, smallDirs.drop 6].flatten = true :=
  LeanQbe.T.Arm64.Native.abiClean_flatten fun ds h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide

theorem smallDirs_noLitAddr_flatten :
    LeanQbe.T.Arm64.Native.noLitAddrProg [smallDirs.take 6, smallDirs.drop 6].flatten = true :=
  LeanQbe.T.Arm64.Native.noLitAddrProg_flatten fun ds h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide

theorem smallImg_noLitAddr_host (base : Int64) :
    LeanQbe.T.Arm64.Native.noLitAddrProg (imageHostOf smallImg.core base).prog = true :=
  LeanQbe.T.Arm64.Native.noLitAddrProg_imageHostOf smallImg.core
    (smallDirs_eq_flatten ▸ smallDirs_noLitAddr_flatten) base

#assert_std3 smallDirs_abiClean_flatten
#assert_std3 smallDirs_noLitAddr_flatten
#assert_std3 smallImg_noLitAddr_host

end LeanQbeTest.T.Arm64ImageCheckTest
