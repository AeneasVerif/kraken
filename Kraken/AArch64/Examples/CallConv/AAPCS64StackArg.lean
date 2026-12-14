module

import Kraken.Tactics
import Kraken.AArch64.Parser
import Kraken.AArch64.Sep
public import Kraken.AArch64.OmniSemantics
public import Kraken.AArch64.AAPCS64

/-!
# A stack argument under the AArch64 AAPCS64 convention

`aapcs64_stack_arg` returns its first stack argument (the ninth integer argument of a procedure
taking nine), which its caller passes at the entry `sp`.

The stacked argument area starts at the entry `sp`, where the next stacked argument address (NSAA)
starts (AAPCS64, *Parameter passing rules*, A.4). For floating-point, short vector, HFA and HVA
arguments, stage C rounds the NSAA up to a multiple of 8, or of 16 if the natural alignment is 16 or
more, for an HFA, an HVA, or a quad-precision or short vector argument (C.4), widens half- and
single-precision arguments to 8 bytes (C.5), and places the argument at the NSAA (C.6). For the
integral, pointer and composite arguments that reach C.14, it rounds the NSAA up to a multiple of
the larger of 8 and the argument's natural alignment (C.14); composite sizes are already rounded up
to a multiple of 8 (B.5), and integral and pointer arguments smaller than 8 bytes are widened to 8
(C.16). So the area includes alignment gaps and padding, whose bytes are unspecified. The callee
need not preserve the area, so it comes back owned.
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64
open Kraken.AArch64.Parser
open Kraken.AArch64.Stack
open Kraken.AArch64.AAPCS64
open Std.ExtHashMap

public section

namespace CallConv.AAPCS64StackArg

def prog : Program := ⸨prog|
aapcs64_stack_arg:
  ldr x0, [sp]
  ret⸩

variable [WellFormedLayout prog] [PACFunction] [SymbolResolver]

/-- Called with the 8-byte stack argument `bs` and no stack reservation, `aapcs64_stack_arg` returns
it in `x0`. -/
theorem stack_arg_spec (bs : List UInt8) (hbs : bs.length = 8) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec prog "aapcs64_stack_arg" ra
      (fun t => Call 0 (Eq (bs.At t.regs.SP.toBitVec) ⋆ R) ra t)
      (fun t s => Ret 0 (Owned bs.length t.regs.SP.toBitVec ⋆ R) ra t s ∧
        RetU64 s (.ofInt 64 (Int.ofBytes bs))) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨hal, hlr, hmem⟩
  simp only [Reserve, Owned.zero, emp_sep] at hmem
  have hsp_align : (t.regs.SP.toBitVec % 16#64 != 0#64) = false := by
    dsimp only [EntryAligned] at hal; simp only [bne_eq_false_iff_eq]; bv_omega
  sym =>
  kstep 1
  tactic =>
  simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hsp_align,
    Bool.false_eq_true, ↓reduceIte]
  rw [show t.regs.SP.toBitVec + BitVec.ofInt 64 (Int64.toInt 0) = t.regs.SP.toBitVec by
    simp [show Int64.toInt 0 = 0 from rfl]]
  rw [load_sep _ _ .W64 _ bs R hmem hbs, Kraken.Effects.All_require_read_access]
  sym =>
  kstep 1
  tactic =>
  refine Eventually.done _ ⟨?_, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl⟩
  · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hlr]
    exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
  · simp only [Owned.zero, emp_sep]
    exact Owned.intro hmem rfl

end CallConv.AAPCS64StackArg
