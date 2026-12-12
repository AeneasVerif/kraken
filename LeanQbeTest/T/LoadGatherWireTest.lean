/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Opt
import LeanQbe.T.OptLemmas
import LeanQbe.T.MainFlat
import LeanQbe.T.MainFlatLemmas
import LeanQbe.T.MainLinkReuseCalls
import LeanQbe.T.Driver
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.OptFlatLoadGather
import LeanQbe.T.OptFlatLoadGatherLemmas1
import LeanQbe.T.OptFlatLoadGatherFlatLemmas
import LeanQbe.T.OptFlatLoadGatherLemmas
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.FastInterp.IrPrepassLemmas
import LeanQbe.T.FastInterp.LoadGatherPass
import LeanQbe.T.Examples.Bitblast.Src.Full
import LeanQbe.T.Examples.Cec.Src.Module
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Notation
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Opt
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.FastInterp.IrPrepassLemmas
meta import LeanQbe.T.Examples.Bitblast.Src.Full
meta import LeanQbe.T.Examples.Cec.Src.Module
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Notation

/-!
# End-to-End Compiler & FastInterp Wiring Test for `OptFlatLoadGather` (`LoadGatherWireTest`)

Verifies `W2-LOAD32LE-WIRE` across the compiler mid-end (`Opt`, `MainFlat`, `Driver`), x86-64
backend, AArch64 `LegalTarget`, and FastInterp `IrPrepass`:
1. `OptConfig.loadGather` default (`true`) and CLI `--opt-flags=load-gather`/`no-load-gather`.
2. `midStageFlat` / `midStageFlatWithCfg` coalescing 2-, 4-, and 8-byte LE gathers on both
   `LegalTarget.x64` and `LegalTarget.aarch64`, gated by `cfg.loadGather`, plus store barrier
   preservation and `midStageFlat_toFn` PHOAS parity.
3. Real Bitblast (`bv_read_u32`, inlined `bv_validate_node`) and Cec (`cec_rd32`) x86-64 lowering
   instruction-count reduction with `loadGather := true` vs `false`.
4. FastInterp `fiPrepassPasses` (`.loadGather` right after `.memLoad`): verified `ModuleOk` +
   `Spec6At` + `Verified6` differential execution across raw, `fiPrepassNoInl`, and zero-round-trip
   `compileFlat (fiPrepassNoInlTFlat ...)`, confirming `.ld1: 4 -> 0` and `.ld4: 0 -> 1`.
5. Single-line `#print axioms` (`<= std3`) on every touched compiler and FastInterp theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LoadGatherWireTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Driver
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Cec.Src.Module

/-! ## 1. `OptConfig.loadGather` & CLI Flag Gating -/

#guard ({} : OptConfig).loadGather == true
#guard OptConfig.o1.loadGather == true
#guard OptConfig.o2.loadGather == true
#guard OptConfig.o3.loadGather == true
#guard (parseOptFlags {} "no-load-gather").toOption == some { loadGather := false }
#guard (parseOptFlags { loadGather := false } "load-gather").toOption == some {}

/-! ## 2. `midStageFlat` Wiring (x86-64 & AArch64 `LegalTarget` + Store Barrier + Parity) -/

mutual
private def countLoadsT : {rs : List Ty} → Ty → TFlat rs → Nat
  | _, target, .let_ _ k => countLoadsT target k
  | _, target, .load t _ k => (if t == target then 1 else 0) + countLoadsT target k
  | _, target, .store _ _ k => countLoadsT target k
  | _, target, .call _ _ _ k _ => countLoadsT target k
  | _, target, .jnz _ t e => countLoadsT target t + countLoadsT target e
  | _, _, .jump _ _ | _, _, .ret _ | _, _, .exit _ _ | _, _, .hlt => 0
  | _, target, .group bs k => countLoadsB target bs + countLoadsT target k
  | _, target, .roAddr _ k | _, target, .fnAddr _ k | _, target, .callTable _ _ _ _ k
  | _, target, .callInd _ _ _ k => countLoadsT target k
  | _, target, .stackalloc _ _ _ body k => countLoadsT target body + countLoadsT target k

private def countLoadsB : {rs : List Ty} → {sig : List (List Ty)} → Ty → TBlocks rs sig → Nat
  | _, _, _, .nil => 0
  | _, _, target, .cons b bs => countLoadsT target b + countLoadsB target bs
end

private def countLoadsFn (target : Ty) (f : TFlatFn) : Nat :=
  countLoadsT target f.body

private def gather2Fn : TFlatFn :=
  { name := "wire_gather2"
    as := [i64]
    rs := [i32]
    body :=
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 1, .imm 1#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.zext 8 32, (.var 2, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 1, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 8#32, ())⟩ <|
      .let_ ⟨.or i32, (.var 2, .var 0, ())⟩ <|
      .ret (.var 0, ()) }

private def gather4Fn : TFlatFn :=
  { name := "wire_gather4"
    as := [i64]
    rs := [i32]
    body :=
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 1, .imm 1#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 3, .imm 2#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 5, .imm 3#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.zext 8 32, (.var 6, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 5, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 8#32, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 5, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 16#32, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 5, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 24#32, ())⟩ <|
      .let_ ⟨.or i32, (.var 2, .var 0, ())⟩ <|
      .let_ ⟨.or i32, (.var 5, .var 0, ())⟩ <|
      .let_ ⟨.or i32, (.var 8, .var 0, ())⟩ <|
      .ret (.var 0, ()) }

private def gatherStoreBarrierFn : TFlatFn :=
  { name := "wire_gather_store_barrier"
    as := [i64, i64]
    rs := [i32]
    body :=
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 1, .imm 1#64, ())⟩ <|
      .load i8 (.var 0) <|
      .store (t := i32) (.imm 0#32) (.var 4) <|
      .let_ ⟨.add i64, (.var 3, .imm 2#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.add i64, (.var 5, .imm 3#64, ())⟩ <|
      .load i8 (.var 0) <|
      .let_ ⟨.zext 8 32, (.var 6, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 5, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 8#32, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 5, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 16#32, ())⟩ <|
      .let_ ⟨.zext 8 32, (.var 5, ())⟩ <|
      .let_ ⟨.shl i32, (.var 0, .imm 24#32, ())⟩ <|
      .let_ ⟨.or i32, (.var 2, .var 0, ())⟩ <|
      .let_ ⟨.or i32, (.var 5, .var 0, ())⟩ <|
      .let_ ⟨.or i32, (.var 8, .var 0, ())⟩ <|
      .ret (.var 0, ()) }

private theorem gather4_wf : gather4Fn.wfCheck = true := by decide

/-- Exact PHOAS/flat pipeline parity witness with `loadGather` wired into `midStageFlat`. -/
example :
    (midStageFlat LegalTarget.x64 (earlyOptFlat gather4Fn)).toFn =
      Fn.midFromEarly LegalTarget.x64 (earlyOptFlat gather4Fn).toFn :=
  midStageFlat_toFn LegalTarget.x64 (earlyOptFlat gather4Fn)
    (earlyOptFlat_wfCheck gather4Fn gather4_wf)

#guard
  let m2x := midStageFlat LegalTarget.x64 (earlyOptFlat gather2Fn)
  let m2a := midStageFlat LegalTarget.aarch64 (earlyOptFlat gather2Fn)
  let m2Off := midStageFlatWithCfg { loadGather := false } LegalTarget.x64 []
    (earlyOptFlat gather2Fn)
  countLoadsFn i16 m2x == 1 && countLoadsFn i8 m2x == 0 &&
  countLoadsFn i16 m2a == 1 && countLoadsFn i8 m2a == 0 &&
  countLoadsFn i16 m2Off == 0 && countLoadsFn i8 m2Off == 2

#guard
  let m4x := midStageFlat LegalTarget.x64 (earlyOptFlat gather4Fn)
  let m4a := midStageFlat LegalTarget.aarch64 (earlyOptFlat gather4Fn)
  let m4Off := midStageFlatWithCfg { loadGather := false } LegalTarget.aarch64 []
    (earlyOptFlat gather4Fn)
  countLoadsFn i32 m4x == 1 && countLoadsFn i8 m4x == 0 &&
  countLoadsFn i32 m4a == 1 && countLoadsFn i8 m4a == 0 &&
  countLoadsFn i32 m4Off == 0 && countLoadsFn i8 m4Off == 4

#guard
  let mb := midStageFlat LegalTarget.x64 (earlyOptFlat gatherStoreBarrierFn)
  countLoadsFn i32 mb == 0 && countLoadsFn i8 mb == 4

/-! ## 3. Bitblast & Cec x86-64 Lowering Checks -/

private def countX64Insns (ds : List Amd64.x64Isa.Directive) : Nat :=
  ds.foldl (fun acc d => match d with | .instr _ => acc + 1 | _ => acc) 0

private def x64InsnCount (cfg : OptConfig) (f : Fn) : Nat :=
  match compileFnFlatWith cfg Amd64.x64Isa Amd64.x64LegalTarget f with
  | .ok ds => countX64Insns ds
  | .error _ => 0

#guard
  match bitblastFns.find? (·.name == "bv_read_u32"),
        cecCoreFns.find? (·.name == "cec_rd32") with
  | some fBv, some fCec =>
    let bvOff := x64InsnCount { loadGather := false } fBv
    let bvOn := x64InsnCount {} fBv
    let cecOff := x64InsnCount { loadGather := false } fCec
    let cecOn := x64InsnCount {} fCec
    bvOff == 11 && bvOn == 2 && cecOff == 11 && cecOn == 2
  | _, _ => false

#guard
  let bvInl := (Module.optInline bitblastModule).fns
  match bvInl.find? (·.name == "bv_validate_node") with
  | some fVal =>
    let offN := x64InsnCount { loadGather := false } fVal
    let onN := x64InsnCount {} fVal
    offN > 500 && onN * 2 < offN
  | none => false

/-! ## 4. FastInterp `fiPrepassPasses` (`.loadGather`) Differential & Bytecode Test -/

private def toBA (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

private def countLd1 (code : Array FastInterp.Instr) : Nat :=
  code.foldl (fun acc ins => match ins with | .ld1 .. | .ld1d .. => acc + 1 | _ => acc) 0

private def countLd4 (code : Array FastInterp.Instr) : Nat :=
  code.foldl (fun acc ins => match ins with | .ld4 .. | .ld4d .. => acc + 1 | _ => acc) 0

private def gatherFiFn : Fn :=
  tqbe $gather_fi_entry(%p1:l, %l1:l, %p2:l, %l2:l, %po:l, %n:l) -> l {
    %short =b cultl %l1, 4
    jnz %short, { ret 0 }, {
      %b0 =i8 load %p1
      %p1_1 =l add %p1, 1
      %b1 =i8 load %p1_1
      %p1_2 =l add %p1, 2
      %b2 =i8 load %p1_2
      %p1_3 =l add %p1, 3
      %b3 =i8 load %p1_3
      %w0 =w zext %b0
      %w1 =w zext %b1
      %s1 =w shl %w1, 8
      %w2 =w zext %b2
      %s2 =w shl %w2, 16
      %w3 =w zext %b3
      %s3 =w shl %w3, 24
      %o01 =w or %w0, %s1
      %o23 =w or %s2, %s3
      %w =w or %o01, %o23
      %res =l zext %w
      ret %res
    }
  }

private def gatherFiMod : Module :=
  ⟨[gatherFiFn], [], [], []⟩

private def gatherFiExpected (bs1 : List UInt8) : BitVec 64 :=
  match bs1 with
  | b0 :: b1 :: b2 :: b3 :: _ =>
    let w0 : BitVec 32 := b0.toBitVec.setWidth 32
    let w1 : BitVec 32 := (b1.toBitVec.setWidth 32) <<< 8
    let w2 : BitVec 32 := (b2.toBitVec.setWidth 32) <<< 16
    let w3 : BitVec 32 := (b3.toBitVec.setWidth 32) <<< 24
    ((w0 ||| w1) ||| (w2 ||| w3)).setWidth 64
  | _ => 0#64

private def gatherFiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, l1, _, _, _, _, ()) m Q _ =>
    ∃ (bs1 : List UInt8) (R : Mem 64 → Prop),
      l1 = BitVec.ofNat 64 bs1.length ∧
      bs1.length < 2 ^ 64 ∧
      (bytes p1 bs1 ⋆ R) m ∧
      Q (gatherFiExpected bs1, ()) m

private def gatherFiEnv : Env
  | "gather_fi_entry", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      gatherFiSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem gatherFi_wf : gatherFiFn.Wf := by t_wf_reify
private theorem gatherFiMod_acyclic : gatherFiMod.checkAcyclic = true := by t_kernel_rfl

private theorem loadVal_i8_singleton {p : BitVec 64} {b : UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (bytes p [b] ⋆ R) m) :
    loadVal m i8 p = some b.toBitVec := by
  have h1 : m.loadInt p 1 = some (Int.ofBytes [b]) :=
    Mem.loadInt_sep [b] p 1 R m hm rfl (by decide)
  dsimp only [loadVal]
  rw [show i8.bytes = 1 from rfl, h1]
  simp only [Option.bind_some, Option.some.injEq]
  have hof : Int.ofBytes [b] = Int.ofNat b.toNat := by
    simp [Int.ofBytes]
  rw [hof]
  apply BitVec.eq_of_toNat_eq
  simp [ofBits]

private theorem loadVal_bytes4 {p : BitVec 64} {b0 b1 b2 b3 : UInt8} {rest : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : (b0 :: b1 :: b2 :: b3 :: rest).length < 2 ^ 64)
    (hm : (bytes p (b0 :: b1 :: b2 :: b3 :: rest) ⋆ R) m) :
    loadVal m i8 p = some b0.toBitVec ∧
    loadVal m i8 (p + 1#64) = some b1.toBitVec ∧
    loadVal m i8 (p + 2#64) = some b2.toBitVec ∧
    loadVal m i8 (p + 3#64) = some b3.toBitVec := by
  have hsplit : bytes p (b0 :: b1 :: b2 :: b3 :: rest) =
      bytes p [b0] ⋆ bytes (p + 1#64) [b1] ⋆ bytes (p + 2#64) [b2] ⋆
      bytes (p + 3#64) [b3] ⋆ bytes (p + 4#64) rest := by
    simp only [bytes]
    have h0 := Mem.At_append_sep [b0] (b1 :: b2 :: b3 :: rest) p (by simp at hlen ⊢; omega)
    have h1 := Mem.At_append_sep [b1] (b2 :: b3 :: rest) (p + 1#64) (by simp at hlen ⊢; omega)
    have h2 := Mem.At_append_sep [b2] (b3 :: rest) (p + 2#64) (by simp at hlen ⊢; omega)
    have h3 := Mem.At_append_sep [b3] rest (p + 3#64) (by simp at hlen ⊢; omega)
    simp only [List.cons_append, List.nil_append, List.length_singleton,
      BitVec.add_assoc] at h0 h1 h2 h3
    have ha2 : (1#64 + 1#64 : BitVec 64) = 2#64 := by decide
    have ha3 : (2#64 + 1#64 : BitVec 64) = 3#64 := by decide
    have ha4 : (3#64 + 1#64 : BitVec 64) = 4#64 := by decide
    rw [ha2] at h1; rw [ha3] at h2; rw [ha4] at h3
    rw [h0, h1, h2, h3]
    ac_rfl
  rw [hsplit] at hm
  refine ⟨loadVal_i8_singleton
      (R := bytes (p + 1#64) [b1] ⋆ bytes (p + 2#64) [b2] ⋆
        bytes (p + 3#64) [b3] ⋆ bytes (p + 4#64) rest ⋆ R)
      (sep_cast hm (by ac_rfl)),
    loadVal_i8_singleton
      (R := bytes p [b0] ⋆ bytes (p + 2#64) [b2] ⋆
        bytes (p + 3#64) [b3] ⋆ bytes (p + 4#64) rest ⋆ R)
      (sep_cast hm (by ac_rfl)),
    loadVal_i8_singleton
      (R := bytes p [b0] ⋆ bytes (p + 1#64) [b1] ⋆
        bytes (p + 3#64) [b3] ⋆ bytes (p + 4#64) rest ⋆ R)
      (sep_cast hm (by ac_rfl)),
    loadVal_i8_singleton
      (R := bytes p [b0] ⋆ bytes (p + 1#64) [b1] ⋆
        bytes (p + 2#64) [b2] ⋆ bytes (p + 4#64) rest ⋆ R)
      (sep_cast hm (by ac_rfl))⟩

private theorem gatherFiMod_ok : ModuleOk gatherFiEnv gatherFiMod := by
  refine Module.moduleOk_of_checkAcyclic gatherFiMod_acyclic
    (fun f hf => by simp [gatherFiMod] at hf; subst hf; exact gatherFi_wf) ?_
  intro f hf xs m Q X hc
  simp [gatherFiMod] at hf; subst hf
  rcases xs with ⟨p1, l1, p2, l2, po, n, ⟨⟩⟩
  obtain ⟨bs1, R, hl1, hlen, hm, hQ⟩ := hc
  subst hl1
  unfold Func.wp gatherFiFn
  dsimp only [gatherFiFn] at Q ⊢
  dsimp only [wp, Op.wp, OpCode.wp, Arg.val, vals, liftCmp, CmpOp.evalBits, lift2]
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have hltNat : bs1.length < 4 := by
      have h1 : (BitVec.ofNat 64 bs1.length).toNat < (4#64).toNat := by
        simpa [BitVec.ult] using hlt
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen] at h1
      simpa using h1
    cases bs1 with
    | nil => simpa [gatherFiExpected] using hQ
    | cons b0 t0 =>
      cases t0 with
      | nil => simpa [gatherFiExpected] using hQ
      | cons b1 t1 =>
        cases t1 with
        | nil => simpa [gatherFiExpected] using hQ
        | cons b2 t2 =>
          cases t2 with
          | nil => simpa [gatherFiExpected] using hQ
          | cons b3 t3 => exfalso; simp at hltNat; omega
  · have hgeNat : 4 ≤ bs1.length := by
      have h1 : ¬ ((BitVec.ofNat 64 bs1.length).toNat < (4#64).toNat) := by
        simpa [BitVec.ult] using hge
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen] at h1
      simpa using Nat.le_of_not_lt h1
    rcases bs1 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
    all_goals try (simp at hgeNat)
    obtain ⟨hl0, hl1, hl2, hl3⟩ := loadVal_bytes4 hlen hm
    refine ⟨b0.toBitVec, hl0, b1.toBitVec, hl1, b2.toBitVec, hl2, b3.toBitVec, hl3, ?_⟩
    simpa [gatherFiExpected, lift2, BitVec.toNat_ofNat] using hQ

private theorem gatherFi_mem : gatherFiFn ∈ gatherFiMod.fns := by simp [gatherFiMod]

private theorem gatherFi_spec6At :
    Spec6At gatherFiEnv gatherFiMod gatherFiFn (fun _ _ _ => True)
      (fun bs1 _ _ rc _ => rc = gatherFiExpected bs1) := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  exact gatherFiMod_ok.ofModule.wp_mem gatherFi_mem
    ⟨List.mem_append_left _ (List.mem_map_of_mem gatherFi_mem),
      ⟨bs1, bytes (fiPtr2 bs1.length) bs2 ⋆ region (fiPtrOut bs1.length bs2.length) n,
        rfl, by omega, sep_cast hm (by unfold p1; ac_rfl), rfl⟩⟩

#guard fiPrepassPasses.contains .loadGather

#guard
  let mOpt := fiPrepassNoInl gatherFiMod
  let fnsFlat := fiPrepassNoInlTFlat gatherFiMod
  match hRaw : FastInterp.compile gatherFiMod,
        hOpt : FastInterp.compile mOpt,
        hFlat : FastInterp.compileFlat gatherFiMod.externs fnsFlat with
  | .ok pRaw, .ok pOpt, .ok pFlat =>
    let vRaw := Verified6.ofSpec gatherFiMod_ok rfl gatherFi_mem gatherFi_spec6At hRaw
    let vOpt := Verified6.ofPrepassNoInlEq rfl gatherFiMod_ok rfl gatherFi_mem
      gatherFi_spec6At hOpt
    let vFlat := Verified6.ofPrepassNoInlFlatEq rfl gatherFiMod_ok rfl gatherFi_mem
      gatherFi_spec6At hFlat
    let optChecks :=
      countLd1 pRaw.code == 4 && countLd4 pRaw.code == 0 &&
      countLd1 pOpt.code == 0 && countLd4 pOpt.code == 1 &&
      pFlat == pOpt
    let inputs : List (List UInt8) :=
      [ []
      , [1, 2, 3]
      , [0x78, 0x56, 0x34, 0x12]
      , [0xff, 0x00, 0xaa, 0x55, 0x99]
      , [0xde, 0xad, 0xbe, 0xef] ]
    optChecks && inputs.all fun bs1 =>
      let b1 := toBA bs1
      if h : b1.size + 0 + 0 < USize.size then
        let rRaw := runFastInterpRc vRaw b1 ByteArray.empty 0 trivial h
        let rOpt := runFastInterpRc vOpt b1 ByteArray.empty 0 trivial h
        let rFlat := runFastInterpRc vFlat b1 ByteArray.empty 0 trivial h
        let exp := UInt64.ofBitVec (gatherFiExpected bs1)
        rRaw == exp && rOpt == exp && rFlat == exp
      else false
  | _, _, _ => false

/-! ## 5. Single-Line Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.OptFlatLoadGather.loadGatherCoreFlat_wfCheck
#assert_std3 LeanQbe.T.OptFlatLoadGather.loadGatherCoreFlat_callsOk
#assert_std3 LeanQbe.T.OptFlatLoadGather.loadGatherCoreFlat_spec
#assert_std3 LeanQbe.T.OptFlatLoadGather.loadGatherFlat_wfCheck
#assert_std3 LeanQbe.T.OptFlatLoadGather.loadGatherFlat_callsOk
#assert_std3 LeanQbe.T.OptFlatLoadGather.loadGatherFlat_spec
#assert_std3 LeanQbe.T.OptFlatLoadGather.denoteFunc_loadGatherFlat
#assert_std3 LeanQbe.T.Func.loadGather_wf
#assert_std3 LeanQbe.T.Func.loadGather_spec
#assert_std3 LeanQbe.T.Func.loadGather_callsOk
#assert_std3 LeanQbe.T.Func.lateCorePostWith_wf
#assert_std3 LeanQbe.T.Func.lateCorePostWith_spec
#assert_std3 LeanQbe.T.Func.lateCorePost_callsOk
#assert_std3 LeanQbe.T.midStageFlat_toFn
#assert_std3 LeanQbe.T.FastInterp.FiPassKind.apply_tflatPass
#assert_std3 LeanQbe.T.FastInterp.fiPrepassFlat_tflatPass
#assert_std3 LeanQbe.T.OptFlatLoadGather.loadGatherFlat_tflatPass

end LeanQbeTest.T.LoadGatherWireTest
