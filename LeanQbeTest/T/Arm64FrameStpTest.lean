module

import LeanQbe.T.Arm64.FrameLemmas
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.RegaLemmas
import LeanQbe.T.Spill
import LeanQbeTest.T.RegaTestKit
import Kraken.AArch64.Parser
meta import LeanQbe.T.Arm64.TargLemmas
meta import LeanQbe.T.Spill
meta import LeanQbeTest.T.RegaTestKit

/-!
# AAPCS64 Arm64 `STP`/`LDP` Callee-Saved Pairing Tests

Verifies:
1. Even (`4` regs) and odd (`3` regs) callee-saved save/restore pairing (`stp`/`ldp` + trailing
   `str`/`ldr`).
2. Signed 7-bit scaled offset boundary (`[sp, #504]` at slot `63` uses `stp`/`ldp`; `[sp, #512]`
   at slot `64` falls back cleanly to `str`/`ldr`).
3. End-to-end `checkCompile` / `compileModule` emission counts (`stp`/`ldp` vs `str`/`ldr`) on
   `armTarget` with `armLabelClean` and `armLayout`.
4. `armFrameSpec.saveRegs_spec` / `armFrameSpec.restoreRegs_spec` round-trip proof and standard
   `#print axioms` audit.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.Arm64FrameStpTest

open LeanQbe.T LeanQbe.T.Arm64
open Kraken.AArch64 Kraken.AArch64.Parser
open Std Std.ExtHashMap LeanQbeTest.T.RegaTestKit

/-! ## 1. Directive counters and unit boundary checks -/

def isStp : Directive → Bool
  | .instr ⟨_, .STP _ _ _⟩ => true
  | _ => false

def isLdp : Directive → Bool
  | .instr ⟨_, .LDP _ _ _⟩ => true
  | _ => false

def isStr : Directive → Bool
  | .instr ⟨_, .STR _ _⟩ => true
  | _ => false

def isLdr : Directive → Bool
  | .instr ⟨_, .LDR _ (.addr _)⟩ => true
  | _ => false

def isSubSp : Directive → Bool
  | .instr ⟨.W64, .SUB_e (.low .SP .W64) (.low .SP .W64) _⟩ => true
  | _ => false

def isAddSp : Directive → Bool
  | .instr ⟨.W64, .ADD_e (.low .SP .W64) (.low .SP .W64) _⟩ => true
  | _ => false

def isStpPre : Directive → Bool
  | .instr ⟨_, .STP _ _ ⟨.low .SP .W64, .imm ⟨_, some .Pre⟩⟩⟩ => true
  | _ => false

def isLdpPost : Directive → Bool
  | .instr ⟨_, .LDP _ _ ⟨.low .SP .W64, .imm ⟨_, some .Post⟩⟩⟩ => true
  | _ => false

#guard countDirs isStp (armSaveRegs 0 [.reg .X19, .reg .X20, .reg .X21, .reg .X22]) == 2
#guard countDirs isStr (armSaveRegs 0 [.reg .X19, .reg .X20, .reg .X21, .reg .X22]) == 0
#guard countDirs isLdp (armRestoreRegs 0 [.reg .X19, .reg .X20, .reg .X21, .reg .X22]) == 2
#guard countDirs isLdr (armRestoreRegs 0 [.reg .X19, .reg .X20, .reg .X21, .reg .X22]) == 0

#guard countDirs isStp (armSaveRegs 1 [.reg .X19, .reg .X20, .reg .X21]) == 1
#guard countDirs isStr (armSaveRegs 1 [.reg .X19, .reg .X20, .reg .X21]) == 1
#guard countDirs isLdp (armRestoreRegs 1 [.reg .X19, .reg .X20, .reg .X21]) == 1
#guard countDirs isLdr (armRestoreRegs 1 [.reg .X19, .reg .X20, .reg .X21]) == 1

#guard countDirs isStp (armSaveRegs 63 [.reg .X19, .reg .X20]) == 1
#guard countDirs isStr (armSaveRegs 63 [.reg .X19, .reg .X20]) == 0
#guard countDirs isLdp (armRestoreRegs 63 [.reg .X19, .reg .X20]) == 1
#guard countDirs isLdr (armRestoreRegs 63 [.reg .X19, .reg .X20]) == 0

#guard countDirs isStp (armSaveRegs 64 [.reg .X19, .reg .X20]) == 0
#guard countDirs isStr (armSaveRegs 64 [.reg .X19, .reg .X20]) == 2
#guard countDirs isLdp (armRestoreRegs 64 [.reg .X19, .reg .X20]) == 0
#guard countDirs isLdr (armRestoreRegs 64 [.reg .X19, .reg .X20]) == 2

theorem armSaveRestore_parser_rfl :
    ⸨prog|
      stp x19, x20, [sp, #0]
      str x21, [sp, #16]
      ldp x19, x20, [sp, #0]
      ldr x21, [sp, #16]
    ⸩ =
      armSaveRegs 0 [.reg .X19, .reg .X20, .reg .X21] ++
        armRestoreRegs 0 [.reg .X19, .reg .X20, .reg .X21] := rfl

/-! ## 2. Verified `compileModule` / `checkCompile` checks on `armTarget` -/

meta def idFn : Fn :=
  ⟨"id", [i64], [i64], fun _ _ (x, ()) => .ret (.var x, ())⟩

meta def cs3Fn : Fn :=
  ⟨"cs3", [i64, i64, i64], [i64], fun _ _ (a, b, c, ()) =>
    .call "id" (as := [i64]) (bs := [i64]) (.var a, ()) fun (r, ()) =>
    .let_ (op2 (.add i64) (.var r) (.var a)) fun (t1, ()) =>
    .let_ (op2 (.add i64) (.var t1) (.var b)) fun (t2, ()) =>
    .let_ (op2 (.add i64) (.var t2) (.var c)) fun (t3, ()) => .ret (.var t3, ())⟩

meta def cs4Fn : Fn :=
  ⟨"cs4", [i64, i64, i64, i64], [i64], fun _ _ (a, b, c, d, ()) =>
    .call "id" (as := [i64]) (bs := [i64]) (.var a, ()) fun (r, ()) =>
    .let_ (op2 (.add i64) (.var r) (.var a)) fun (t1, ()) =>
    .let_ (op2 (.add i64) (.var t1) (.var b)) fun (t2, ()) =>
    .let_ (op2 (.add i64) (.var t2) (.var c)) fun (t3, ()) =>
    .let_ (op2 (.add i64) (.var t3) (.var d)) fun (t4, ()) => .ret (.var t4, ())⟩

meta def chk (fs : List Fn) (hs : List armTarget.toIsa.Hints) : Bool :=
  checkCompile armTarget armLayout armLegalTarget [] [] 0 fs hs 4096

meta def codeOf (fs : List Fn) (hs : List armTarget.toIsa.Hints) : List Directive :=
  extractCode (compileModule armTarget.toIsa armLegalTarget 0 [] [] 0 fs hs)

meta def leafFn : Fn :=
  ⟨"leaf", [i64, i64], [i64], fun _ _ (a, b, ()) =>
    .let_ (op2 (.add i64) (.var a) (.var b)) fun (c, ()) => .ret (.var c, ())⟩

meta def hintWithSlots (ns : Nat) (sv : List Reg) : armTarget.toIsa.Hints :=
  { Fn.computeHints armTarget.toIsa armLegalTarget leafFn with nslots := ns, saved := sv }

meta def hCs1 : armTarget.toIsa.Hints :=
  hintWithSlots 0 [.reg .X19]

meta def hCs3 : armTarget.toIsa.Hints :=
  hintWithSlots 0 [.reg .X19, .reg .X20, .reg .X21]

meta def hCs4 : armTarget.toIsa.Hints :=
  hintWithSlots 0 [.reg .X19, .reg .X20, .reg .X21, .reg .X22]

meta def hSlot1Even : armTarget.toIsa.Hints :=
  hintWithSlots 1 [.reg .X19, .reg .X20]

meta def hSlot2Odd : armTarget.toIsa.Hints :=
  hintWithSlots 2 [.reg .X19, .reg .X20, .reg .X21]

meta def hAt504 : armTarget.toIsa.Hints := hintWithSlots 63 [.reg .X19, .reg .X20]
meta def hAt512 : armTarget.toIsa.Hints := hintWithSlots 64 [.reg .X19, .reg .X20]

-- 0-slot odd (`[x19]`) fuses into `stp x19, x30, [sp, #-16]!` / `ldp x19, x30, [sp], #16`.
#guard chk [leafFn] [hCs1]
#guard countDirs isStp (codeOf [leafFn] [hCs1]) == 1
#guard countDirs isLdp (codeOf [leafFn] [hCs1]) == 1
#guard countDirs isStpPre (codeOf [leafFn] [hCs1]) == 1
#guard countDirs isLdpPost (codeOf [leafFn] [hCs1]) == 1
#guard countDirs isStr (codeOf [leafFn] [hCs1]) == 0
#guard countDirs isLdr (codeOf [leafFn] [hCs1]) == 0
#guard countDirs isSubSp (codeOf [leafFn] [hCs1]) == 0
#guard countDirs isAddSp (codeOf [leafFn] [hCs1]) == 0

-- 0-slot odd (`[x19..x21]`): `x21`+`x30` pair + pre/post `stp`/`ldp`, 0 `str`/`ldr`/`sub sp`.
#guard chk [leafFn] [hCs3]
#guard chk [leafFn] [hCs4]
#guard countDirs isStp (codeOf [leafFn] [hCs3]) == 2
#guard countDirs isLdp (codeOf [leafFn] [hCs3]) == 2
#guard countDirs isStpPre (codeOf [leafFn] [hCs3]) == 1
#guard countDirs isLdpPost (codeOf [leafFn] [hCs3]) == 1
#guard countDirs isStr (codeOf [leafFn] [hCs3]) == 0
#guard countDirs isLdr (codeOf [leafFn] [hCs3]) == 0
#guard countDirs isSubSp (codeOf [leafFn] [hCs3]) == 0
#guard countDirs isAddSp (codeOf [leafFn] [hCs3]) == 0

-- 0-slot even (`[x19..x22]`): pre/post `stp`/`ldp`, 0 `sub sp`/`add sp`, 1 `str`/`ldr` for `x30`.
#guard countDirs isStp (codeOf [leafFn] [hCs4]) == 2
#guard countDirs isLdp (codeOf [leafFn] [hCs4]) == 2
#guard countDirs isStpPre (codeOf [leafFn] [hCs4]) == 1
#guard countDirs isLdpPost (codeOf [leafFn] [hCs4]) == 1
#guard countDirs isStr (codeOf [leafFn] [hCs4]) == 1
#guard countDirs isLdr (codeOf [leafFn] [hCs4]) == 1
#guard countDirs isSubSp (codeOf [leafFn] [hCs4]) == 0
#guard countDirs isAddSp (codeOf [leafFn] [hCs4]) == 0

-- 1-slot even (`[x19, x20]`): `stp xzr, x19, [sp, #-32]!` + `stp x20, x30, [sp, #16]`.
#guard chk [leafFn] [hSlot1Even]
#guard countDirs isStp (codeOf [leafFn] [hSlot1Even]) == 2
#guard countDirs isLdp (codeOf [leafFn] [hSlot1Even]) == 2
#guard countDirs isStpPre (codeOf [leafFn] [hSlot1Even]) == 1
#guard countDirs isLdpPost (codeOf [leafFn] [hSlot1Even]) == 1
#guard countDirs isStr (codeOf [leafFn] [hSlot1Even]) == 0
#guard countDirs isLdr (codeOf [leafFn] [hSlot1Even]) == 0
#guard countDirs isSubSp (codeOf [leafFn] [hSlot1Even]) == 0
#guard countDirs isAddSp (codeOf [leafFn] [hSlot1Even]) == 0

-- 2-slot odd (`[x19..x21]`): `sub sp, #48` + `stp x19, x20` + `stp x21, x30` (0 `str`/`ldr`).
#guard chk [leafFn] [hSlot2Odd]
#guard countDirs isStp (codeOf [leafFn] [hSlot2Odd]) == 2
#guard countDirs isLdp (codeOf [leafFn] [hSlot2Odd]) == 2
#guard countDirs isStr (codeOf [leafFn] [hSlot2Odd]) == 0
#guard countDirs isLdr (codeOf [leafFn] [hSlot2Odd]) == 0
#guard countDirs isSubSp (codeOf [leafFn] [hSlot2Odd]) == 1
#guard countDirs isAddSp (codeOf [leafFn] [hSlot2Odd]) == 1

#guard chk [leafFn] [hAt504]
#guard chk [leafFn] [hAt512]
#guard countDirs isStp (codeOf [leafFn] [hAt504]) == 1
#guard countDirs isLdp (codeOf [leafFn] [hAt504]) == 1
#guard countDirs isStp (codeOf [leafFn] [hAt512]) == 0
#guard countDirs isLdp (codeOf [leafFn] [hAt512]) == 0
#guard countDirs isStr (codeOf [leafFn] [hAt512]) == 3
#guard countDirs isLdr (codeOf [leafFn] [hAt512]) == 3

/-! ## 3. Generic `armFrameSpec` `enterFn_spec` + `leaveFn_spec` round-trip -/

theorem armSaveRestore_roundtrip {h : Host} {k : Nat} {s : MachineData} {ra : Int64}
    {R : Mem 64 → Prop} {post : MachineState → Prop}
    (hra : armFrameSpec.raReg s ra)
    (hsp : armFrameSpec.spEntry (armMach.getGpr s armFrame.sp))
    (hmem : s.dmem =⋆ armFrameSpec.RetAddr (armMach.getGpr s armFrame.sp) ra ⋆
      region (armMach.getGpr s armFrame.sp - BitVec.ofNat 64 (armFrameSize 3)) (armFrameSize 3) ⋆ R)
    (hc : ((armEnterFn 0 [.reg .X19, .reg .X20, .reg .X21]).1 ++
        (armLeaveFn 0 [.reg .X19, .reg .X20, .reg .X21]).1).IsInfixAt
      (armMach.prog h) k)
    (hk : ∀ s' : MachineData,
      armMach.getGpr s' (.reg .X19) = armMach.getGpr s (.reg .X19) →
      armMach.getGpr s' (.reg .X20) = armMach.getGpr s (.reg .X20) →
      armMach.getGpr s' (.reg .X21) = armMach.getGpr s (.reg .X21) →
      armMach.Run h (k + ((armEnterFn 0 [.reg .X19, .reg .X20, .reg .X21]).1 ++
        (armLeaveFn 0 [.reg .X19, .reg .X20, .reg .X21]).1).length) s' post) :
    armMach.Run h k s post := by
  let rs : List Reg := [.reg .X19, .reg .X20, .reg .X21]
  have henter : armFrame.enterFn? = some armEnterFn := rfl
  have hleave : armFrame.leaveFn? = some armLeaveFn := rfl
  have hnd : rs.Nodup := by decide
  have hsub : ∀ r ∈ rs, r ∈ armFrame.calleeSaved := by simp [rs]
  refine armFrameSpec.enterFn_spec henter hra hsp hnd hsub (by decide) hmem hc.append.1
    fun s1 ⟨hsp1, hm1⟩ _ => ?_
  have hsp1Ok : armFrameSpec.spOk (armMach.getGpr s1 armFrame.sp) := by
    rw [hsp1]; exact armFrameSpec.spOk_frame _ _ hsp
  have hm1' : s1.dmem =⋆ region (armMach.getGpr s1 armFrame.sp) (8 * 0) ⋆
      armFrameSpec.CsFrame
        (armMach.getGpr s1 armFrame.sp + BitVec.ofNat 64 (armFrame.frameSize (0 + rs.length)))
        ra 0 (rs.map (armMach.getGpr s)) ⋆ R := by
    rw [hsp1] at hm1 ⊢
    rw [BitVec.sub_add_cancel]
    exact hm1
  refine armFrameSpec.leaveFn_spec hleave hnd hsub hsp1Ok (by decide) hm1' hc.append.2
    fun s2 hq2 _ => ?_
  have hlen : k + ((armEnterFn 0 rs).1 ++ (armLeaveFn 0 rs).1).length =
      k + (armEnterFn 0 rs).1.length + (armLeaveFn 0 rs).1.length := by
    simp [List.length_append, Nat.add_assoc]
  rw [← hlen]
  exact hk s2 (hq2.2.2.1 (.reg .X19) (by simp [rs])) (hq2.2.2.1 (.reg .X20) (by simp [rs]))
    (hq2.2.2.1 (.reg .X21) (by simp [rs]))

/-! ## 4. Axiom audit (`[propext, Classical.choice, Quot.sound]`) -/

#print axioms LeanQbe.T.Arm64.armFrameSpec
#print axioms LeanQbe.T.Arm64.armEnterFn_noLab
#print axioms LeanQbe.T.Arm64.armLeaveFn_noLab
#print axioms LeanQbe.T.Arm64.armLabelClean
#print axioms LeanQbe.T.Rega.lowerFn_correct
#print axioms LeanQbeTest.T.Arm64FrameStpTest.armSaveRestore_roundtrip

end LeanQbeTest.T.Arm64FrameStpTest
