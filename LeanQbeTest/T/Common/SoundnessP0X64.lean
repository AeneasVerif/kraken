module

import LeanQbe.T.Amd64.Native.ByteSem
import LeanQbe.T.Amd64.Native.ByteSemInterp
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# x86-64 Soundness P0 ISA / `byteSem` Regression Suite (`SoundnessP0X64`)

Verifies `S2-01`, `S2-02`, `S2-03`, and x86-64 `S2-11` (`<= std3`), exporting arch-free opaque
`Bool`/`Prop` witnesses so `LeanQbeTest.T.SoundnessP0IsaByteSemTest` can import both ISAs without
`Kraken` root collisions.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.SoundnessP0X64

open LeanQbe.T.Native
open LeanQbe.T.Amd64.Native

private def mkBytes (bs : List UInt8) : ByteArray := ByteArray.mk bs.toArray

private def x64Decode (bs : List UInt8) : Option DecodedX64Step :=
  (decodeXed? (mkBytes bs)).bind decodeToKraken

public def x64DecodeIsNone (bs : List UInt8) : Bool := (x64Decode bs).isNone
public def x64DecodeIsSome (bs : List UInt8) : Bool := (x64Decode bs).isSome

public def x64StepIsUnimpl (bs : List UInt8) : Bool :=
  let img : CodeImage := { arch := .x86_64, text := mkBytes bs, entries := [("f", 0)] }
  match stepB img 0x400000 ⟨{}, 0x400000⟩ .done with
  | .unimplemented _ => true
  | _ => false

/-! ## S2-01: 3-Operand `IMUL r, r/m, imm` Preserves Source `o1` -/

private theorem s2_01_imul3_reg_raw :
    x64Decode [0x48, 0x6B, 0xC3, 0x05] =
      some {
        len := 4
        instr := .regular .W64 .W64 (.imul
          (some (.reg (.low .rax .W64)))
          (.reg (.low .rbx .W64))
          (.imm (.int64 5)))
      } := by
  t_kernel_rfl

public def s2_01_imul3_reg_ok : Bool :=
  match x64Decode [0x48, 0x6B, 0xC3, 0x05] with
  | some { len := 4, instr := .regular .W64 .W64 (.imul
      (some (.reg (.low .rax .W64)))
      (.reg (.low .rbx .W64))
      (.imm (.int64 5))), jccRel? := none } => true
  | _ => false

public theorem s2_01_imul3_reg_preserves_o1 : s2_01_imul3_reg_ok = true := by t_kernel_rfl
#assert_std3 s2_01_imul3_reg_preserves_o1

public def s2_01_imul3_mem_ok : Bool :=
  match x64Decode [0x48, 0x6B, 0x07, 0x05] with
  | some { len := 4, instr := .regular .W64 .W64 (.imul
      (some (.reg (.low .rax .W64)))
      (.mem { base := some (.reg .rdi), idx := none, disp := .int64 0 })
      (.imm (.int64 5))), jccRel? := none } => true
  | _ => false

public theorem s2_01_imul3_mem_preserves_o1 : s2_01_imul3_mem_ok = true := by t_kernel_rfl
#assert_std3 s2_01_imul3_mem_preserves_o1

public def s2_01_imul3_reg_stepB_prop : Prop :=
  let img : CodeImage :=
    { arch := .x86_64, text := mkBytes [0x48, 0x6B, 0xC3, 0x05], entries := [("f", 0)] }
  let d0 : Kraken.X64.MachineData :=
    { regs := (({} : Kraken.X64.MachineData).regs.set64 .rax 1#64).set64 .rbx 7#64 }
  byteStep1 img 0x400000 ⟨d0, 0x400000⟩
    (fun st' => st'.pc = 0x400004 ∧ st'.data.regs.get64 .rax = 35#64)

public theorem s2_01_imul3_reg_stepB_computes_o1_mul_imm : s2_01_imul3_reg_stepB_prop := by
  unfold s2_01_imul3_reg_stepB_prop
  simp only [byteStep1, stepB]
  have hdec : decodeXed?
      ((mkBytes [0x48, 0x6B, 0xC3, 0x05]).extract 0
        (min (0 + 15) (mkBytes [0x48, 0x6B, 0xC3, 0x05]).size)) =
      decodeXed? (mkBytes [0x48, 0x6B, 0xC3, 0x05]) := by t_kernel_rfl
  rw [show ((0x400000 : Int64).toUInt64.toNat - (0x400000 : Int64).toUInt64.toNat) = 0 from rfl]
  simp only [dite_eq_left (show (0x400000 : Int64).toUInt64.toNat ≤
      (0x400000 : Int64).toUInt64.toNat ∧
      (0x400000 : Int64).toUInt64.toNat <
        (0x400000 : Int64).toUInt64.toNat + (mkBytes [0x48, 0x6B, 0xC3, 0x05]).size by decide)]
  rw [hdec]
  have hkr := s2_01_imul3_reg_raw
  unfold x64Decode at hkr
  cases hx : decodeXed? (mkBytes [0x48, 0x6B, 0xC3, 0x05]) with
  | none => rw [hx] at hkr; cases hkr
  | some x =>
    rw [hx] at hkr
    simp only [Option.bind_some] at hkr
    dsimp only
    rw [hkr]
    dsimp only
    simp only [dite_eq_left (show 1 ≤ 4 ∧ 4 ≤ ((mkBytes [0x48, 0x6B, 0xC3, 0x05]).extract 0
        (min (0 + 15) (mkBytes [0x48, 0x6B, 0xC3, 0x05]).size)).size by decide)]
    dsimp only [dirClean, opClean]
    simp only [↓reduceIte]
    intro _ _ _ _
    exact ⟨rfl, rfl⟩
#assert_std3 s2_01_imul3_reg_stepB_computes_o1_mul_imm

/-! ## S2-02: Unchecked `LOCK`, `0x67` (`ASZ`), `FS:`/`GS:`, and Spurious `REP` -/

public theorem s2_02_rejects_illegal_lock :
    x64DecodeIsNone [0xF0, 0x48, 0x01, 0xC0] = true := by t_kernel_rfl
public theorem s2_02_rejects_asz_0x67 :
    x64DecodeIsNone [0x67, 0x8B, 0x07] = true := by t_kernel_rfl
public theorem s2_02_rejects_fs_seg :
    x64DecodeIsNone [0x64, 0x48, 0x8B, 0x07] = true := by t_kernel_rfl
public theorem s2_02_rejects_gs_seg :
    x64DecodeIsNone [0x65, 0x48, 0x8B, 0x07] = true := by t_kernel_rfl
public theorem s2_02_rejects_spurious_rep :
    x64DecodeIsNone [0xF3, 0x48, 0x01, 0xC0] = true := by t_kernel_rfl
public theorem s2_02_accepts_valid_f3_popcnt :
    x64DecodeIsSome [0xF3, 0x48, 0x0F, 0xB8, 0xC3] = true := by t_kernel_rfl
public theorem s2_02_stepB_faults_on_lock :
    x64StepIsUnimpl [0xF0, 0x48, 0x01, 0xC0] = true := by t_kernel_rfl
#assert_std3 s2_02_rejects_illegal_lock
#assert_std3 s2_02_rejects_asz_0x67
#assert_std3 s2_02_rejects_fs_seg
#assert_std3 s2_02_rejects_gs_seg
#assert_std3 s2_02_rejects_spurious_rep
#assert_std3 s2_02_accepts_valid_f3_popcnt
#assert_std3 s2_02_stepB_faults_on_lock

/-! ## S2-03: `66 C3` / `DF64` / `IMMUNE66` / 16-bit `BSWAP` Guards -/

public theorem s2_03_rejects_66_ret : x64DecodeIsNone [0x66, 0xC3] = true := by t_kernel_rfl
public theorem s2_03_rejects_66_jmp_mem :
    x64DecodeIsNone [0x66, 0xFF, 0x27] = true := by t_kernel_rfl
public theorem s2_03_rejects_66_call_mem :
    x64DecodeIsNone [0x66, 0xFF, 0x17] = true := by t_kernel_rfl
public theorem s2_03_rejects_66_rexw_push :
    x64DecodeIsNone [0x66, 0x48, 0x50] = true := by t_kernel_rfl
public theorem s2_03_rejects_66_push : x64DecodeIsNone [0x66, 0x50] = true := by t_kernel_rfl
public theorem s2_03_rejects_66_f3_adox :
    x64DecodeIsNone [0x66, 0xF3, 0x0F, 0x38, 0xF6, 0xC3] = true := by t_kernel_rfl
public theorem s2_03_rejects_66_bswap16 :
    x64DecodeIsNone [0x66, 0x0F, 0xC8] = true := by t_kernel_rfl
public theorem s2_03_stepB_faults_on_66_ret :
    x64StepIsUnimpl [0x66, 0xC3] = true := by t_kernel_rfl
public theorem s2_03_accepts_valid_ret : x64DecodeIsSome [0xC3] = true := by t_kernel_rfl
public theorem s2_03_accepts_valid_push : x64DecodeIsSome [0x50] = true := by t_kernel_rfl
public theorem s2_03_accepts_valid_nop2 : x64DecodeIsSome [0x66, 0x90] = true := by t_kernel_rfl
public theorem s2_03_accepts_valid_bswap64 :
    x64DecodeIsSome [0x48, 0x0F, 0xC8] = true := by t_kernel_rfl
#assert_std3 s2_03_rejects_66_ret
#assert_std3 s2_03_rejects_66_jmp_mem
#assert_std3 s2_03_rejects_66_call_mem
#assert_std3 s2_03_rejects_66_rexw_push
#assert_std3 s2_03_rejects_66_push
#assert_std3 s2_03_rejects_66_f3_adox
#assert_std3 s2_03_rejects_66_bswap16
#assert_std3 s2_03_stepB_faults_on_66_ret
#assert_std3 s2_03_accepts_valid_ret
#assert_std3 s2_03_accepts_valid_push
#assert_std3 s2_03_accepts_valid_nop2
#assert_std3 s2_03_accepts_valid_bswap64

/-! ## S2-11: x86-64 `abiClean` Enforced in `stepB` -/

public theorem s2_11_x64_stepB_rejects_std : x64StepIsUnimpl [0xFD] = true := by t_kernel_rfl
public theorem s2_11_x64_stepB_rejects_cld : x64StepIsUnimpl [0xFC] = true := by t_kernel_rfl
#assert_std3 s2_11_x64_stepB_rejects_std
#assert_std3 s2_11_x64_stepB_rejects_cld
#assert_std3 LeanQbe.T.Amd64.Native.dirClean_of_decodeToKraken
#assert_std3 LeanQbe.T.Amd64.Native.spec_byteSem_of_pinned

end LeanQbeTest.T.Common.SoundnessP0X64
