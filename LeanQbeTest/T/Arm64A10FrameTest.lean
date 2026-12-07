module

import LeanQbe.T.Arm64.FrameLemmas
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.AsmV2.Encode
import LeanQbe.T.RegaLemmas
import LeanQbe.T.Spill
import LeanQbeTest.T.RegaTestKit
import Kraken.AArch64.Parser
meta import LeanQbe.T.Arm64.TargLemmas
meta import LeanQbe.T.Arm64.AsmV2.Encode
meta import LeanQbe.T.Spill
meta import LeanQbeTest.T.RegaTestKit

/-!
# PR-A10 Arm64 Prologue/Epilogue `STP`/`LDP` Frame Fusion & Struct-Field Remat Tests

Verifies:
1. CSR-bottom / local-slots-above fused AAPCS64 prologues & epilogues (`armEnterFnFused`,
   `armLeaveFnFused`, `armSlotStAt`, `armSlotLdAt`):
   - Zero `sub sp` / `add sp` instructions and exact 1 pre-indexed `stp [sp, #-sz]!` + 1
     post-indexed `ldp [sp], #sz` across all `(nslots, saved)` frames with `sz ≤ 504`.
   - `sz = 496` fused vs `sz = 512` fallback boundary, keeping CSRs paired via `STP`/`LDP` at
     `[sp, #0..]` even when `sz > 504`.
   - Exhaustive `Arm64.AsmV2.assembleArm64` + `encodeInstr` + `decodeWord` round-trip checks.
2. Separation-logic round-trip theorem `armEnterFnFused_slot_roundtrip` (`nslots = 2`, 3 CSRs)
   proving local slot writes/reads at `[sp, #32..#48)` preserve CSRs + `x30` at `[sp, #0..32)`.
3. `SpillRemat` struct-field rematerialization (`rematAddrDispOk` on large `16784` & negative
   `-2304` displacements, stack-backed `.gpr` `bkArr` remat, and in-place binary GPR op remat)
   verified end-to-end through `checkCompile armTarget` and `AsmV2.assembleArm64`.
4. Standard `#print axioms` audit (`<= std3`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.Arm64A10FrameTest

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open Kraken.AArch64 Kraken.AArch64.Parser
open Std Std.ExtHashMap LeanQbeTest.T.RegaTestKit

/-! ## 1. Directive predicates & `AsmV2` matrix for `armEnterFnFused` / `armLeaveFnFused` -/

meta def isStp : Directive → Bool
  | .instr ⟨_, .STP _ _ _⟩ => true
  | _ => false

meta def isLdp : Directive → Bool
  | .instr ⟨_, .LDP _ _ _⟩ => true
  | _ => false

meta def isStr : Directive → Bool
  | .instr ⟨_, .STR _ _⟩ => true
  | _ => false

meta def isLdr : Directive → Bool
  | .instr ⟨_, .LDR _ (.addr _)⟩ => true
  | _ => false

meta def isSubSp : Directive → Bool
  | .instr ⟨.W64, .SUB_e (.low .SP .W64) (.low .SP .W64) _⟩ => true
  | _ => false

meta def isAddSp : Directive → Bool
  | .instr ⟨.W64, .ADD_e (.low .SP .W64) (.low .SP .W64) _⟩ => true
  | _ => false

meta def isStpPre : Directive → Bool
  | .instr ⟨_, .STP _ _ ⟨.low .SP .W64, .imm ⟨_, some .Pre⟩⟩⟩ => true
  | _ => false

meta def isLdpPost : Directive → Bool
  | .instr ⟨_, .LDP _ _ ⟨.low .SP .W64, .imm ⟨_, some .Post⟩⟩⟩ => true
  | _ => false

meta def decodeOpOfDir? : Directive → Option ArmXmlOp
  | .instr ins =>
    match encodeInstr (fun _ => .error "no label") (fun _ => .error "no pool") ins with
    | .ok w => (decodeWord w).map (·.op)
    | .error _ => none
  | _ => none

meta def checkFusedMatrix : Bool :=
  let allCs := armFrame.calleeSaved
  let nslotsList : List Nat := [0, 1, 2, 3, 4, 8, 16, 31, 50, 58, 60, 61, 62, 64, 128, 512]
  let savedCounts : List Nat := List.range (allCs.length + 1)
  nslotsList.all fun ns =>
    savedCounts.all fun k =>
      let sv := allCs.take k
      let sz := armFrameSize (ns + sv.length)
      let ent := (armEnterFnFused ns sv).1
      let lv := (armLeaveFnFused ns sv).1
      let prog := (.label "fn" :: ent) ++ lv ++ armFrame.ret
      let asmOk := match assembleArm64 prog with
        | .ok blob => blob.codeEnd == 4 * (ent.length + lv.length + 1) && blob.poolEntries.isEmpty
        | .error _ => false
      let shapeOk :=
        if armFitsPairOff sz then
          countDirs isSubSp ent == 0 &&
          countDirs isAddSp lv == 0 &&
          countDirs isStpPre ent == 1 &&
          countDirs isLdpPost lv == 1 &&
          ent.head?.bind decodeOpOfDir? == some .stpPre &&
          lv.getLast?.bind decodeOpOfDir? == some .ldpPost
        else
          countDirs isSubSp ent >= 1 &&
          countDirs isAddSp lv >= 1 &&
          countDirs isStpPre ent == 0 &&
          countDirs isLdpPost lv == 0 &&
          -- Even when `sz > 504`, CSRs at `[sp, #0..]` still pair cleanly via `STP`/`LDP`:
          countDirs isStp ent == (sv.length + 1) / 2 &&
          countDirs isLdp lv == (sv.length + 1) / 2 &&
          countDirs isStr ent == (sv.length + 1) % 2 &&
          countDirs isLdr lv == (sv.length + 1) % 2
      asmOk && shapeOk

#guard checkFusedMatrix

-- Exact `sz = 496` (`≤ 504`, fused) vs `sz = 512` (`> 504`, fallback with paired CSRs) check:
#guard armFrameSize (58 + 3) == 496
#guard countDirs isSubSp (armEnterFnFused 58 [.reg .X19, .reg .X20, .reg .X21]).1 == 0
#guard countDirs isStpPre (armEnterFnFused 58 [.reg .X19, .reg .X20, .reg .X21]).1 == 1
#guard countDirs isLdpPost (armLeaveFnFused 58 [.reg .X19, .reg .X20, .reg .X21]).1 == 1

#guard armFrameSize (60 + 3) == 512
#guard countDirs isSubSp (armEnterFnFused 60 [.reg .X19, .reg .X20, .reg .X21]).1 == 1
#guard countDirs isStp (armEnterFnFused 60 [.reg .X19, .reg .X20, .reg .X21]).1 == 2
#guard countDirs isStr (armEnterFnFused 60 [.reg .X19, .reg .X20, .reg .X21]).1 == 0

/-! ## 2. Separation-logic round-trip proof with `nslots = 2` local slot traffic -/

theorem armEnterFnFused_slot_roundtrip {h : Host} {k : Nat} {s : MachineData} {ra : Int64}
    {R : Mem 64 → Prop} {post : MachineState → Prop}
    (hra : armFramePreds.raReg s ra)
    (hsp : armFramePreds.spEntry (armMach.getGpr s armFrame.sp))
    (hmem : s.dmem =⋆ armFramePreds.RetAddr (armMach.getGpr s armFrame.sp) ra ⋆
      region (armMach.getGpr s armFrame.sp - BitVec.ofNat 64 (armFrameSize 5))
        (armFrameSize 5) ⋆ R)
    (hc : ((armEnterFnFused 2 [.reg .X19, .reg .X20, .reg .X21]).1 ++
        (armSlotStAt 3 0 (.reg .X0) ++ (armSlotStAt 3 1 (.reg .X1) ++
          (armSlotLdAt 3 (.reg .X2) 0 ++ (armSlotLdAt 3 (.reg .X3) 1 ++
            (armLeaveFnFused 2 [.reg .X19, .reg .X20, .reg .X21]).1))))).IsInfixAt
      (armMach.prog h) k)
    (hk : ∀ s' : MachineData,
      armMach.getGpr s' (.reg .X2) = armMach.getGpr s (.reg .X0) →
      armMach.getGpr s' (.reg .X3) = armMach.getGpr s (.reg .X1) →
      armMach.getGpr s' (.reg .X19) = armMach.getGpr s (.reg .X19) →
      armMach.getGpr s' (.reg .X20) = armMach.getGpr s (.reg .X20) →
      armMach.getGpr s' (.reg .X21) = armMach.getGpr s (.reg .X21) →
      armFramePreds.raReg s' ra →
      armMach.getGpr s' armFrame.sp = armMach.getGpr s armFrame.sp →
      armMach.Run h (k + ((armEnterFnFused 2 [.reg .X19, .reg .X20, .reg .X21]).1 ++
        (armSlotStAt 3 0 (.reg .X0) ++ (armSlotStAt 3 1 (.reg .X1) ++
          (armSlotLdAt 3 (.reg .X2) 0 ++ (armSlotLdAt 3 (.reg .X3) 1 ++
            (armLeaveFnFused 2 [.reg .X19, .reg .X20, .reg .X21]).1))))).length) s' post) :
    armMach.Run h k s post := by
  let rs : List Reg := [.reg .X19, .reg .X20, .reg .X21]
  have hnd : rs.Nodup := by decide
  have hsub : ∀ r ∈ rs, r ∈ armFrame.calleeSaved := by simp [rs]
  have hns0 : XRegOrSp.reg .X0 ∉ armScratch := by simp [armScratch]
  have hns1 : XRegOrSp.reg .X1 ∉ armScratch := by simp [armScratch]
  have hns2 : XRegOrSp.reg .X2 ∉ armScratch := by simp [armScratch]
  have hns3 : XRegOrSp.reg .X3 ∉ armScratch := by simp [armScratch]
  have hsp_ne_ent : armFrame.sp ∉ armScratch := by simp [armScratch]
  refine armEnterFnFused_spec (nslots := 2) (saved := rs) hra hsp hsub (by decide) hmem
    hc.append.1 fun s1 ⟨hsp1, hm1⟩ hfr1 => ?_
  have hsp1Al : (Arm64.get s1 .SP).toNat % 16 = 0 := by
    have hok : armFramePreds.spOk (armMach.getGpr s1 armFrame.sp) := by
      have h1 : armMach.getGpr s1 armFrame.sp =
          armMach.getGpr s armFrame.sp - BitVec.ofNat 64 (armFrame.frameSize 5) := hsp1
      rw [h1]; exact armFrameSpec.spOk_frame _ _ hsp
    exact hok
  have hsplit : region (Arm64.get s1 .SP + 32#64) 16 =
      (region (Arm64.get s1 .SP + 32#64) 8 ⋆ region (Arm64.get s1 .SP + 40#64) 8) := by
    have hs := region_split (a := Arm64.get s1 .SP + 32#64) (n1 := 8) (n2 := 8) (by decide)
    have ha : Arm64.get s1 .SP + 32#64 + 8#64 = Arm64.get s1 .SP + 40#64 := by bv_omega
    rwa [ha] at hs
  have hm1' : (region (Arm64.get s1 .SP + BitVec.ofNat 64 (8 * (armFusedSlotBase 3 + 0))) 8 ⋆
      (region (Arm64.get s1 .SP + 40#64) 8 ⋆
        armCsFrameFused (Arm64.get s .SP) ra 2 (rs.map (Arm64.get s)) ⋆ R)) s1.dmem := by
    have h0 : (region (Arm64.get s1 .SP + 32#64) 16 ⋆
        armCsFrameFused (Arm64.get s .SP) ra 2 (rs.map (Arm64.get s)) ⋆ R) s1.dmem := hm1
    rw [hsplit] at h0
    change (region (Arm64.get s1 .SP + 32#64) 8 ⋆ _) s1.dmem
    exact sep_cast h0 (by ac_rfl)
  have hc2 := hc.append.2
  refine armSlotStAt_spec (savedLen := 3) (i := 0) (r := .reg .X0) hns0 hsp1Al hm1'
    hc2.append.1 fun s2 hm2 hfr2 => ?_
  have hsp2 : Arm64.get s2 .SP = Arm64.get s1 .SP := hfr2.1 .SP hsp_ne_ent
  have hx0_1 : Arm64.get s1 (.reg .X0) = Arm64.get s (.reg .X0) :=
    hfr1.1 (.reg .X0) (by simp [armScratch])
  have hx1_2 : Arm64.get s2 (.reg .X1) = Arm64.get s (.reg .X1) :=
    (hfr2.1 (.reg .X1) hns1).trans (hfr1.1 (.reg .X1) (by simp [armScratch]))
  rw [hx0_1, ← hsp2] at hm2
  have hm2' : (region (Arm64.get s2 .SP + BitVec.ofNat 64 (8 * (armFusedSlotBase 3 + 1))) 8 ⋆
      (cell64 (Arm64.get s2 .SP + 32#64) (Arm64.get s (.reg .X0)) ⋆
        armCsFrameFused (Arm64.get s .SP) ra 2 (rs.map (Arm64.get s)) ⋆ R)) s2.dmem := by
    change (region (Arm64.get s2 .SP + 40#64) 8 ⋆ _) s2.dmem
    change (cell64 (Arm64.get s2 .SP + 32#64) _ ⋆ _) s2.dmem at hm2
    exact sep_cast hm2 (by ac_rfl)
  have hc3 := hc2.append.2
  refine armSlotStAt_spec (savedLen := 3) (i := 1) (r := .reg .X1) hns1 (hsp2 ▸ hsp1Al) hm2'
    hc3.append.1 fun s3 hm3 hfr3 => ?_
  have hsp3 : Arm64.get s3 .SP = Arm64.get s2 .SP := hfr3.1 .SP hsp_ne_ent
  rw [hx1_2, ← hsp3] at hm3
  have hm3' : (cell64 (Arm64.get s3 .SP + BitVec.ofNat 64 (8 * (armFusedSlotBase 3 + 0)))
        (Arm64.get s (.reg .X0)) ⋆
      (cell64 (Arm64.get s3 .SP + 40#64) (Arm64.get s (.reg .X1)) ⋆
        armCsFrameFused (Arm64.get s .SP) ra 2 (rs.map (Arm64.get s)) ⋆ R)) s3.dmem := by
    change (cell64 (Arm64.get s3 .SP + 32#64) _ ⋆ _) s3.dmem
    change (cell64 (Arm64.get s3 .SP + 40#64) _ ⋆ _) s3.dmem at hm3
    exact sep_cast hm3 (by ac_rfl)
  have hc4 := hc3.append.2
  refine armSlotLdAt_spec (savedLen := 3) (i := 0) (rd := .reg .X2)
    (v := Arm64.get s (.reg .X0)) hns2 (hsp3 ▸ hsp2 ▸ hsp1Al) hm3'
    hc4.append.1 fun s4 ⟨hx2_4, hd4⟩ hfr4 => ?_
  have hsp4 : Arm64.get s4 .SP = Arm64.get s3 .SP :=
    hfr4.1 .SP (by simp [armScratch])
  have hm4 : (cell64 (Arm64.get s4 .SP + BitVec.ofNat 64 (8 * (armFusedSlotBase 3 + 1)))
        (Arm64.get s (.reg .X1)) ⋆
      (cell64 (Arm64.get s4 .SP + 32#64) (Arm64.get s (.reg .X0)) ⋆
        armCsFrameFused (Arm64.get s .SP) ra 2 (rs.map (Arm64.get s)) ⋆ R)) s4.dmem := by
    rw [hd4, hsp4]
    change (cell64 (Arm64.get s3 .SP + 40#64) _ ⋆ _) s3.dmem
    change (cell64 (Arm64.get s3 .SP + 32#64) _ ⋆ _) s3.dmem at hm3'
    exact sep_cast hm3' (by ac_rfl)
  have hc5 := hc4.append.2
  refine armSlotLdAt_spec (savedLen := 3) (i := 1) (rd := .reg .X3)
    (v := Arm64.get s (.reg .X1)) hns3 (hsp4 ▸ hsp3 ▸ hsp2 ▸ hsp1Al) hm4
    hc5.append.1 fun s5 ⟨hx3_5, hd5⟩ hfr5 => ?_
  have hsp5 : Arm64.get s5 .SP = Arm64.get s4 .SP :=
    hfr5.1 .SP (by simp [armScratch])
  have hx2_5 : Arm64.get s5 (.reg .X2) = Arm64.get s (.reg .X0) :=
    (hfr5.1 (.reg .X2) (by simp [armScratch])).trans hx2_4
  have hsp5_1 : Arm64.get s5 .SP = Arm64.get s1 .SP := by rw [hsp5, hsp4, hsp3, hsp2]
  have hsp5Al : armFramePreds.spOk (Arm64.get s5 .SP) := hsp5_1 ▸ hsp1Al
  have hm5 : (region (Arm64.get s5 .SP + BitVec.ofNat 64 (8 * armFusedSlotBase rs.length)) (8 * 2) ⋆
      armCsFrameFused (Arm64.get s5 .SP + BitVec.ofNat 64 (armFrameSize (2 + rs.length)))
        ra 2 (rs.map (Arm64.get s)) ⋆ R) s5.dmem := by
    have hm4' : (cell64 (Arm64.get s5 .SP + 40#64) (Arm64.get s (.reg .X1)) ⋆
        (cell64 (Arm64.get s5 .SP + 32#64) (Arm64.get s (.reg .X0)) ⋆
          armCsFrameFused (Arm64.get s .SP) ra 2 (rs.map (Arm64.get s)) ⋆ R)) s5.dmem := by
      rw [hd5, hsp5]
      exact hm4
    have h1 : (cell64 (Arm64.get s5 .SP + 32#64) (Arm64.get s (.reg .X0)) ⋆
        (cell64 (Arm64.get s5 .SP + 40#64) (Arm64.get s (.reg .X1)) ⋆
          (armCsFrameFused (Arm64.get s .SP) ra 2 (rs.map (Arm64.get s)) ⋆ R))) s5.dmem :=
      sep_cast hm4' (by ac_rfl)
    have h2 : (region (Arm64.get s5 .SP + 32#64) 8 ⋆
        (region (Arm64.get s5 .SP + 40#64) 8 ⋆
          (armCsFrameFused (Arm64.get s .SP) ra 2 (rs.map (Arm64.get s)) ⋆ R))) s5.dmem :=
      sep_mono (fun _ => cell64_region)
        (sep_mono_r (fun _ => sep_mono (fun _ => cell64_region)) h1)
    have hsplit5 : region (Arm64.get s5 .SP + 32#64) 16 =
        (region (Arm64.get s5 .SP + 32#64) 8 ⋆ region (Arm64.get s5 .SP + 40#64) 8) := by
      rw [hsp5_1]; exact hsplit
    have hsp_cancel : Arm64.get s5 .SP + BitVec.ofNat 64 (armFrameSize 5) = Arm64.get s .SP := by
      have h1' : Arm64.get s1 .SP = Arm64.get s .SP - BitVec.ofNat 64 (armFrameSize 5) := hsp1
      rw [hsp5_1, h1', BitVec.sub_add_cancel]
    show (region (Arm64.get s5 .SP + 32#64) 16 ⋆
      armCsFrameFused (Arm64.get s5 .SP + BitVec.ofNat 64 (armFrameSize 5))
        ra 2 (rs.map (Arm64.get s)) ⋆ R) s5.dmem
    rw [hsp_cancel, hsplit5]
    exact sep_cast h2 (by ac_rfl)
  refine armLeaveFnFused_spec (nslots := 2) (saved := rs) (s₀ := s) hnd hsub hsp5Al
    (by decide) hm5 hc5.append.2 fun s6 ⟨hsp6, hra6, hcs6, _⟩ hfr6 => ?_
  have hx2_6 : armMach.getGpr s6 (.reg .X2) = armMach.getGpr s (.reg .X0) :=
    (hfr6.1 (.reg .X2) (by simp [rs, armScratch])).trans hx2_5
  have hx3_6 : armMach.getGpr s6 (.reg .X3) = armMach.getGpr s (.reg .X1) :=
    (hfr6.1 (.reg .X3) (by simp [rs, armScratch])).trans hx3_5
  have hsp6_0 : armMach.getGpr s6 armFrame.sp = armMach.getGpr s armFrame.sp := by
    have h1' : Arm64.get s1 .SP = Arm64.get s .SP - BitVec.ofNat 64 (armFrameSize 5) := hsp1
    have h25 : 2 + rs.length = 5 := rfl
    change Arm64.get s6 .SP = Arm64.get s .SP
    rw [hsp6, h25, hsp5_1, h1', BitVec.sub_add_cancel]
  have hlen : k + (armEnterFnFused 2 rs).1.length + (armSlotStAt 3 0 (.reg .X0)).length +
      (armSlotStAt 3 1 (.reg .X1)).length + (armSlotLdAt 3 (.reg .X2) 0).length +
      (armSlotLdAt 3 (.reg .X3) 1).length + (armLeaveFnFused 2 rs).1.length =
      k + ((armEnterFnFused 2 rs).1 ++ (armSlotStAt 3 0 (.reg .X0) ++
        (armSlotStAt 3 1 (.reg .X1) ++ (armSlotLdAt 3 (.reg .X2) 0 ++
          (armSlotLdAt 3 (.reg .X3) 1 ++ (armLeaveFnFused 2 rs).1))))).length := by
    simp [List.length_append, Nat.add_assoc]
  rw [hlen]
  exact hk s6 hx2_6 hx3_6 (hcs6 (.reg .X19) (by simp [rs])) (hcs6 (.reg .X20) (by simp [rs]))
    (hcs6 (.reg .X21) (by simp [rs])) hra6 hsp6_0

/-! ## 3. `SpillRemat` struct-field & stack-backed `.gpr` remat verification on `armTarget` -/

meta def extCallee : Fn :=
  ⟨"ext_tick", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.add i64) (.var x) (.imm 1#64)) fun (y, ()) => .ret (.var y, ())⟩

/-- Function keeping `base` in CSR `x19` across two calls while rematerializing both a large
multi-insn struct-field offset (`base + 16784`, `> 16380` for `i32`) and a negative header offset
(`base - 2304`, `< -256`): both defs elide (`nslots = 0`), fusing `stp x19, x30, [sp, #-16]!`
and `ldp x19, x30, [sp], #16` with zero `sub sp` / `add sp`. -/
meta def structOffRematFn : Fn :=
  ⟨"struct_off_remat", [i64], [i64], fun _ _ (base, ()) =>
    .let_ (op2 (.add i64) (.var base) (.imm 16784#64)) fun (pLarge, ()) =>
    .let_ (op2 (.sub i64) (.var base) (.imm 2304#64)) fun (pNeg, ()) =>
    .call "ext_tick" (as := [i64]) (bs := [i64]) (.var base, ()) fun (c1, ()) =>
    .call "ext_tick" (as := [i64]) (bs := [i64]) (.var base, ()) fun (c2, ()) =>
    .load i32 (.var pLarge) fun v32 =>
    .let_ (op1 (.zext 32 64) (.var v32)) fun (v64, ()) =>
    .load i64 (.var pNeg) fun h64 =>
    .let_ (op2 (.add i64) (.var base) (.var c2)) fun (a1, ()) =>
    .let_ (op2 (.add i64) (.var a1) (.var v64)) fun (a2, ()) =>
    .let_ (op2 (.add i64) (.var a2) (.var h64)) fun (a3, ()) =>
    .let_ (op2 (.add i64) (.var a3) (.var c1)) fun (_u, ()) =>
    .ret (.var a3, ())⟩

/-- Function rematerializing a stack-backed `.gpr` `base + 64` operand directly into an in-place
binary GPR `sub` (`c2 - (base + 64)`), keeping `nslots = 0` and fused `stp`/`ldp`. -/
meta def inPlaceBinRematFn : Fn :=
  ⟨"inplace_bin_remat", [i64], [i64], fun _ _ (base, ()) =>
    .let_ (op2 (.add i64) (.var base) (.imm 64#64)) fun (pOff, ()) =>
    .call "ext_tick" (as := [i64]) (bs := [i64]) (.var base, ()) fun (_c1, ()) =>
    .call "ext_tick" (as := [i64]) (bs := [i64]) (.var base, ()) fun (c2, ()) =>
    .let_ (op2 (.sub i64) (.var c2) (.var pOff)) fun (diff, ()) =>
    .let_ (op2 (.xor i64) (.var diff) (.var base)) fun (res, ()) =>
    .ret (.var res, ())⟩

/-- 1-CSR view of `armTarget.toIsa` (`Hints` type identical to `armTarget.toIsa.Hints`) so `base`
saturates `.X19` and deterministically exercises `SpillRemat` elision on `pLarge`/`pNeg`/`pOff`. -/
meta def arm1CsIsa : Isa :=
  { armTarget.toIsa with
    frame := { armFrame with calleeSaved := [.reg .X19] } }

meta def chkMod (fs : List Fn) : Bool :=
  let hs := fs.map (Fn.computeHints armTarget.toIsa armLegalTarget)
  checkCompile armTarget armLayout armLegalTarget [] [] 0 fs hs 4096

meta def asmModOk (fs : List Fn) : Bool :=
  let hs := fs.map (Fn.computeHints armTarget.toIsa armLegalTarget)
  let ds := extractCode (compileModule armTarget.toIsa armLegalTarget 0 [] [] 0 fs hs)
  (assembleArm64 ds).isOk

#guard chkMod [extCallee, structOffRematFn, inPlaceBinRematFn]
#guard asmModOk [extCallee, structOffRematFn, inPlaceBinRematFn]

#guard
  let hE := Fn.computeHints armTarget.toIsa armLegalTarget extCallee
  let hS := Fn.computeHints arm1CsIsa armLegalTarget structOffRematFn
  let hB := Fn.computeHints arm1CsIsa armLegalTarget inPlaceBinRematFn
  let fs := [extCallee, structOffRematFn, inPlaceBinRematFn]
  let hs : List armTarget.toIsa.Hints := [hE, hS, hB]
  let ds := extractCode (compileModule armTarget.toIsa armLegalTarget 0 [] [] 0 fs hs)
  hS.nslots == 0 && hS.elide.getD 0 false && hS.elide.getD 1 false &&
  hB.nslots == 0 && hB.elide.getD 0 false &&
  checkCompile armTarget armLayout armLegalTarget [] [] 0 fs hs 4096 &&
  (assembleArm64 ds).isOk &&
  countDirs isSubSp ds == 0 && countDirs isAddSp ds == 0 &&
  countDirs isStpPre ds == 2 && countDirs isLdpPost ds == 2

#guard
  let fs := [extCallee, structOffRematFn, inPlaceBinRematFn]
  let hs := fs.map (Fn.computeHints armTarget.toIsa armLegalTarget)
  let ds := extractCode (compileModule armTarget.toIsa armLegalTarget 0 [] [] 0 fs hs)
  countDirs isSubSp ds == 0 && countDirs isAddSp ds == 0 &&
  countDirs isStpPre ds == 2 && countDirs isLdpPost ds == 2

/-! ## 4. Standard axiom audit (`<= std3`) -/

#print axioms LeanQbe.T.Arm64.armFrameSpec
#print axioms LeanQbe.T.Arm64.armEnterFnFused_spec
#print axioms LeanQbe.T.Arm64.armLeaveFnFused_spec
#print axioms LeanQbe.T.Arm64.armSlotStAt_spec
#print axioms LeanQbe.T.Arm64.armSlotLdAt_spec
#print axioms LeanQbe.T.Arm64.armEnterFnFused_pureB
#print axioms LeanQbe.T.Arm64.armLeaveFnFused_pureB
#print axioms LeanQbeTest.T.Arm64A10FrameTest.armEnterFnFused_slot_roundtrip

end LeanQbeTest.T.Arm64A10FrameTest
