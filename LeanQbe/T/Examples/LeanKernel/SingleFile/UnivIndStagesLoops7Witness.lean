/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Top
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Inductive Loop Stages Concrete Real-`Mem 64` `0`-Hyp Witness
(`SingleFile/UnivIndStagesLoops7Witness`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
concrete real-`Mem 64` non-vacuity witness shard for `UnivIndStagesLoops7*`:

1. **Concrete Real-`Mem 64` Stage-3 Executions (`False`, Error Rejection, & `String`-Structure)**:
   - `nvMemStage3False` (`hp = 0, he = 0`): runs `sfIndStage3_initProjsEta_frame_step0` +
     `sfIndStage3_initProjsEta_err_sound`, overwriting `projP := 0#8, etaP := 0#8` while
     preserving surrounding `LkIndState` frame cells (`pool = 0x2000#64`)!
   - `nvMemStage3Err` (`hp = 0, he = 1`): runs `sfIndStage3_initProjsEta_err_sound`, rejecting
     with `(false, 18#32, ())` (`18#32 ≠ 0#32`)!
   - `nvMemStage3Struct` (`hp = 1, he = 1, nct = 1, nind = 0, isImpred = 0, isRec = false`):
     genuinely executes `lkAddIndInitProjsEtaSpec` on `lkIndPreK 35`, unwrapping
     `"lean__add_inductive_fn__is_rec"` (`lkIsRecOuterLoop` → `lkIsRecCtorLoop` → `lkIsRecPiLoop`),
     writing `projP := 1#8, etaP := 1#8` and returning `(true, 0#32, ())`!
2. **Concrete Real-`Mem 64` Stage-8 `baseFlags` Pin & Stage-9 Zero-Iteration Executions**:
   - `nvMemStage8EqFlags`: pins the actual stored `Eq` flag cells (`isU = 0, imp = 1, kt = 1,
     le = 1`, `recBit = 0`) in `nvMemStage8EqFlags` to exact `bf = 76#32` (`=
     bsKissatIndShape_baseFlags .indEq`) via `sfIndStage8_declareTypes_baseFlags_pin` on
     `lkIndPreK 30` (zero-iteration `sz = 0#64` loop exit path)!
   - `nvMemStage9Zero`: executes the `sz = 0#64` zero-iteration loop exit path of
     `lkAddIndDeclareCtorsSpec (lkIndPreK 33)` via `sfIndStage9_declareCtors_err_sound`!
3. **Non-Vacuous Concrete `SfIndLoopStages8` Bundle (`nvLoops8_concrete`)**:
   - Discharges all 8 compiled loop stages (`2`, `3`, `7`, `8`, `9`, `10`, `11`, `12`) via
     `sfIndLoopStages8_compiled` with `StInv := fun _ _ => True` over `nvL7BotEnv` /
     `nvL7BotPsi = ⊥`!
4. **Compile-Time `#eval`-Verified `0`-Hyp (`isForall = false`) Headline Witness**:
   - `nv_indStagesLoops7_zero_hyp_witness` bundling all concrete real-`Mem 64` executions,
     `nvLoops8_concrete`, all 6 `bs_kissat` inductive shape verifications, and `nvL7MemInd288`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Witness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (SpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Callees
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7RecRules
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Early
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Late
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Top
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndStagesLoops7Witness leaked arch imports: {arch.toList}"

local notation "ty2" => ([i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)
local notation "tyExpB" => ([Ty.bool, Ty.bool, i32] : List Ty)

/-! ## 0. Private Disjoint Concrete `Mem 64` Assembly & `t_kernel_rfl` Helpers -/

private theorem hni_dec_30_w7 :
    (((lkIndDecl6_fns ++ lkIndRem37_fns).take 30).any fun g => g.name == "lk_dec") = false := by
  t_kernel_rfl

private theorem cSpec_mono_w7 {Γc : Env} {f : Sym} {as bs : List Ty} :
    SpecMono (Env.InductiveWp5.cSpec Γc f as bs) :=
  fun _ _ _ _ _ _ h hi => wp5_cCall_mono h hi

private theorem mem_At_bounds_w7 {a k : BitVec 64} {bs : List UInt8}
    (hfit : a.toNat + bs.length < 2 ^ 64) (hk : k ∈ bs.At a) :
    a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + bs.length := by
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs a k).mp hk
  have h1 : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt : i < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem inter_empty_of_disj_w7 {m1 m2 : Mem 64} (hd : ∀ k, k ∈ m1 → k ∉ m2) :
    m1.inter m2 = ∅ := by
  change m1 ∩ m2 = ∅
  apply Std.ExtHashMap.ext_getElem?
  intro k
  rw [Std.ExtHashMap.getElem?_inter, Std.ExtHashMap.getElem?_empty]
  by_cases h1 : k ∈ m1
  · simp [hd k h1]
  · simp [Std.ExtHashMap.getElem?_eq_none h1]

private theorem sep_disj_union_w7 {m1 m2 : Mem 64} {P1 P2 : Mem 64 → Prop}
    (h1 : P1 m1) (h2 : P2 m2) (hd : ∀ k, k ∈ m1 → k ∉ m2) :
    (P1 ⋆ P2) (m1 ∪ m2) :=
  sep_iff.mpr ⟨m1, m2, rfl, inter_empty_of_disj_w7 hd, h1, h2⟩

private theorem mem_union_bounds_w7 {m1 m2 : Mem 64} {lo1 hi1 lo2 hi2 lo hi : Nat}
    (h1 : ∀ k ∈ m1, lo1 ≤ k.toNat ∧ k.toNat < hi1)
    (h2 : ∀ k ∈ m2, lo2 ≤ k.toNat ∧ k.toNat < hi2)
    (hl1 : lo ≤ lo1) (hh1 : hi1 ≤ hi) (hl2 : lo ≤ lo2) (hh2 : hi2 ≤ hi) :
    ∀ k ∈ m1 ∪ m2, lo ≤ k.toNat ∧ k.toNat < hi := by
  intro k hk
  rcases Std.ExtHashMap.mem_union_iff.mp hk with hA | hB
  · have := h1 k hA; omega
  · have := h2 k hB; omega

private theorem disj_of_bounds_w7 {m1 m2 : Mem 64} {lo1 hi1 lo2 hi2 : Nat}
    (h1 : ∀ k ∈ m1, lo1 ≤ k.toNat ∧ k.toNat < hi1)
    (h2 : ∀ k ∈ m2, lo2 ≤ k.toNat ∧ k.toNat < hi2)
    (hsep : hi1 ≤ lo2 ∨ hi2 ≤ lo1) : ∀ k, k ∈ m1 → k ∉ m2 := by
  intro k hk1 hk2
  have hb1 := h1 k hk1; have hb2 := h2 k hk2; omega

private theorem cell64_at_w7 (a v : BitVec 64) : cell64 a v ((scalarToBytes i64 v).At a) := rfl
private theorem cell32_at_w7 (a : BitVec 64) (v : BitVec 32) :
    cell (t := i32) a v ((scalarToBytes i32 v).At a) := rfl
private theorem cell8_at_w7 (a : BitVec 64) (v : BitVec 8) :
    cell (t := i8) a v ((scalarToBytes i8 v).At a) := rfl
private theorem hdr_at_w7 (a : BitVec 64) (h : LeanObjHdr) :
    LeanObjHdr.bytesRep.atPtr a h ((LeanObjHdr.toBytes h).At a) := rfl

private theorem cell64_bounds_w7 (a v : BitVec 64) (hfit : a.toNat + 8 < 2 ^ 64) :
    ∀ k ∈ (scalarToBytes i64 v).At a, a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + 8 := by
  intro k hk
  have hb := mem_At_bounds_w7 (by rw [scalarToBytes_length]; exact hfit) hk
  rw [scalarToBytes_length] at hb; exact hb

private theorem cell32_bounds_w7 (a : BitVec 64) (v : BitVec 32) (hfit : a.toNat + 4 < 2 ^ 64) :
    ∀ k ∈ (scalarToBytes i32 v).At a, a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + 4 := by
  intro k hk
  have hb := mem_At_bounds_w7 (by rw [scalarToBytes_length]; exact hfit) hk
  rw [scalarToBytes_length] at hb; exact hb

private theorem cell8_bounds_w7 (a : BitVec 64) (v : BitVec 8) (hfit : a.toNat + 1 < 2 ^ 64) :
    ∀ k ∈ (scalarToBytes i8 v).At a, a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + 1 := by
  intro k hk
  have hb := mem_At_bounds_w7 (by rw [scalarToBytes_length]; exact hfit) hk
  rw [scalarToBytes_length] at hb; exact hb

private theorem hdr_bounds_w7 (a : BitVec 64) (h : LeanObjHdr) (hfit : a.toNat + 8 < 2 ^ 64) :
    ∀ k ∈ (LeanObjHdr.toBytes h).At a, a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + 8 := by
  intro k hk
  have hb := mem_At_bounds_w7 (by rw [LeanObjHdr.toBytes_length]; exact hfit) hk
  rw [LeanObjHdr.toBytes_length] at hb; exact hb

public section

/-! ## 1. Concrete Environment, Addresses, & Finite Real-`Mem 64` Instances -/

/-- Concrete empty `RoState` for concrete real-`Mem 64` stage witnesses. -/
@[expose] def nvL7Ro : RoState where
  addr := fun _ => none
  mem := ∅
  codeAddr := fun _ => none

/-- Concrete bottom external `Env` (`⊥`). -/
@[expose] def nvL7BotEnv : Env := fun _ _ _ _ _ _ _ => False

/-- Concrete bottom indirect-call `CodeSpecEnv` (`⊥`). -/
@[expose] def nvL7BotPsi : RoState → CodeSpecEnv := fun _ _ _ _ _ _ _ _ => False

/-- Concrete runtime address (`0x10000#64`). -/
@[expose] def nvL7RtAddr : BitVec 64 := 0x10000#64
/-- Concrete `LkIndState` base address (`0x30000#64`). -/
@[expose] def nvL7StAddr : BitVec 64 := 0x30000#64
/-- Concrete `ind_types.data` address (`0x40000#64`). -/
@[expose] def nvL7IndDAddr : BitVec 64 := 0x40000#64
/-- Concrete `InductiveType` object address (`0x50000#64`). -/
@[expose] def nvL7ItAddr : BitVec 64 := 0x50000#64
/-- Concrete `nindices` array address (`0x58000#64`). -/
@[expose] def nvL7NindAddr : BitVec 64 := 0x58000#64
/-- Concrete `m_has_projs` byte array address (`0x60000#64`). -/
@[expose] def nvL7ProjAddr : BitVec 64 := 0x60000#64
/-- Concrete `m_has_eta` byte array address (`0x70000#64`). -/
@[expose] def nvL7EtaAddr : BitVec 64 := 0x70000#64
/-- Concrete 1-element constructor list cell address (`0x80000#64`). -/
@[expose] def nvL7CsAddr : BitVec 64 := 0x80000#64
/-- Concrete constructor declaration object address (`0x90000#64`). -/
@[expose] def nvL7CdAddr : BitVec 64 := 0x90000#64

/-- Concrete `288`-byte mapped `Mem 64` for a zeroed `LkIndState` at `0x30000#64`. -/
@[expose] def nvL7MemInd288 : Mem 64 :=
  (List.replicate 288 0).At nvL7StAddr

/-- Concrete `Mem 64` for Stage 3 (`False` shape: `hp = 0#8, he = 0#8`, initial `proj = 7#8`,
`eta = 9#8`, plus preserved `pool = 0x2000#64` frame cell). -/
@[expose] def nvMemStage3False : Mem 64 :=
  ((scalarToBytes i64 0x2000#64).At (nvL7StAddr + 8#64) ∪
   (scalarToBytes i64 nvL7IndDAddr).At (nvL7StAddr + 168#64) ∪
   (scalarToBytes i64 1#64).At (nvL7StAddr + 176#64) ∪
   (scalarToBytes i64 nvL7ProjAddr).At (nvL7StAddr + 272#64) ∪
   (scalarToBytes i64 nvL7EtaAddr).At (nvL7StAddr + 280#64)) ∪
  ((scalarToBytes i64 nvL7ItAddr).At nvL7IndDAddr ∪
   (scalarToBytes i8 0#8).At (nvL7ItAddr + 34#64) ∪
   (scalarToBytes i8 0#8).At (nvL7ItAddr + 35#64) ∪
   (scalarToBytes i8 7#8).At nvL7ProjAddr ∪
   (scalarToBytes i8 9#8).At nvL7EtaAddr)

/-- Concrete `Mem 64` for Stage 3 error rejection (`hp = 0#8, he = 1#8` → `18#32`). -/
@[expose] def nvMemStage3Err : Mem 64 :=
  ((scalarToBytes i64 nvL7IndDAddr).At (nvL7StAddr + 168#64) ∪
   (scalarToBytes i64 1#64).At (nvL7StAddr + 176#64)) ∪
  ((scalarToBytes i64 nvL7ItAddr).At nvL7IndDAddr ∪
   (scalarToBytes i8 0#8).At (nvL7ItAddr + 34#64) ∪
   (scalarToBytes i8 1#8).At (nvL7ItAddr + 35#64))

/-- Concrete `Mem 64` for Stage 3 `String`/`UInt64`/`ByteArray` structure shape
(`hp = 1#8, he = 1#8, nct = 1#64, nind = 0#64, isImpred = 0#32`, non-recursive ctor type `1#64`). -/
@[expose] def nvMemStage3Struct : Mem 64 :=
  (((scalarToBytes i64 nvL7NindAddr).At (nvL7StAddr + 144#64) ∪
    (scalarToBytes i64 nvL7IndDAddr).At (nvL7StAddr + 168#64) ∪
    (scalarToBytes i64 1#64).At (nvL7StAddr + 176#64) ∪
    (scalarToBytes i32 0#32).At (nvL7StAddr + 264#64) ∪
    (scalarToBytes i64 nvL7ProjAddr).At (nvL7StAddr + 272#64) ∪
    (scalarToBytes i64 nvL7EtaAddr).At (nvL7StAddr + 280#64)) ∪
   ((scalarToBytes i64 nvL7ItAddr).At nvL7IndDAddr ∪
    (scalarToBytes i64 nvL7CsAddr).At (nvL7ItAddr + 24#64) ∪
    (scalarToBytes i8 1#8).At (nvL7ItAddr + 34#64) ∪
    (scalarToBytes i8 1#8).At (nvL7ItAddr + 35#64) ∪
    (scalarToBytes i64 0#64).At nvL7NindAddr ∪
    (scalarToBytes i8 0#8).At nvL7ProjAddr ∪
    (scalarToBytes i8 0#8).At nvL7EtaAddr)) ∪
  ((LeanObjHdr.toBytes { rc := 0#32, csSz := 0#16, other := 2#8, tag := 1#8 }).At nvL7CsAddr ∪
   (scalarToBytes i64 nvL7CdAddr).At (nvL7CsAddr + 8#64) ∪
   (scalarToBytes i64 1#64).At (nvL7CsAddr + 16#64) ∪
   (scalarToBytes i64 1#64).At (nvL7CdAddr + 16#64))

/-- Concrete `Mem 64` for Stage 8 `Eq` `baseFlags` pin (`isU=0, imp=1, kt=1, le=1`, `bf = 76#32`,
plus `ind_types.size = 0#64` at `st + 176#64`). -/
@[expose] def nvMemStage8EqFlags : Mem 64 :=
  (scalarToBytes i32 0#32).At (nvL7StAddr + 88#64) ∪
  (scalarToBytes i32 1#32).At (nvL7StAddr + 124#64) ∪
  (scalarToBytes i64 0#64).At (nvL7StAddr + 176#64) ∪
  (scalarToBytes i32 1#32).At (nvL7StAddr + 264#64) ∪
  (scalarToBytes i32 1#32).At (nvL7StAddr + 268#64)

/-- Concrete `Mem 64` for Stage 9 zero-iteration compiled execution (`st + 176#64 = 0#64`). -/
@[expose] def nvMemStage9Zero : Mem 64 :=
  (scalarToBytes i64 0#64).At (nvL7StAddr + 176#64)

end

/-! ## 2. Private Concrete Real-Memory Separation Proofs -/

private theorem nvL7BotPsi_mono_w7 : CodeSpecMono (nvL7BotPsi nvL7Ro) :=
  fun _ _ _ _ _ _ _ h _ => False.elim h

private theorem nvMemStage3False_sep :
    (cell64 (nvL7StAddr + 8#64) 0x2000#64 ⋆
     cell64 (nvL7StAddr + 168#64) nvL7IndDAddr ⋆
     cell64 (nvL7StAddr + 176#64) 1#64 ⋆
     cell64 (nvL7StAddr + 272#64) nvL7ProjAddr ⋆
     cell64 (nvL7StAddr + 280#64) nvL7EtaAddr ⋆
     cell64 nvL7IndDAddr nvL7ItAddr ⋆
     cell (t := i8) (nvL7ItAddr + 34#64) 0#8 ⋆
     cell (t := i8) (nvL7ItAddr + 35#64) 0#8 ⋆
     cell (t := i8) nvL7ProjAddr 7#8 ⋆
     cell (t := i8) nvL7EtaAddr 9#8) nvMemStage3False := by
  have h12 := sep_disj_union_w7 (cell64_at_w7 (nvL7StAddr + 8#64) 0x2000#64)
    (cell64_at_w7 (nvL7StAddr + 168#64) nvL7IndDAddr)
    (disj_of_bounds_w7 (cell64_bounds_w7 _ _ (by decide))
      (cell64_bounds_w7 _ _ (by decide)) (by decide))
  have b12 := mem_union_bounds_w7 (cell64_bounds_w7 (nvL7StAddr + 8#64) 0x2000#64 (by decide))
    (cell64_bounds_w7 (nvL7StAddr + 168#64) nvL7IndDAddr (by decide))
    (lo := 0x30008) (hi := 0x300b0) (by decide) (by decide) (by decide) (by decide)
  have h13 := sep_disj_union_w7 h12 (cell64_at_w7 (nvL7StAddr + 176#64) 1#64)
    (disj_of_bounds_w7 b12 (cell64_bounds_w7 _ _ (by decide)) (by decide))
  have b13 := mem_union_bounds_w7 b12 (cell64_bounds_w7 (nvL7StAddr + 176#64) 1#64 (by decide))
    (lo := 0x30008) (hi := 0x300b8) (by decide) (by decide) (by decide) (by decide)
  have h14 := sep_disj_union_w7 h13 (cell64_at_w7 (nvL7StAddr + 272#64) nvL7ProjAddr)
    (disj_of_bounds_w7 b13 (cell64_bounds_w7 _ _ (by decide)) (by decide))
  have b14 := mem_union_bounds_w7 b13
    (cell64_bounds_w7 (nvL7StAddr + 272#64) nvL7ProjAddr (by decide))
    (lo := 0x30008) (hi := 0x30118) (by decide) (by decide) (by decide) (by decide)
  have h15 := sep_disj_union_w7 h14 (cell64_at_w7 (nvL7StAddr + 280#64) nvL7EtaAddr)
    (disj_of_bounds_w7 b14 (cell64_bounds_w7 _ _ (by decide)) (by decide))
  have b15 := mem_union_bounds_w7 b14
    (cell64_bounds_w7 (nvL7StAddr + 280#64) nvL7EtaAddr (by decide))
    (lo := 0x30008) (hi := 0x30120) (by decide) (by decide) (by decide) (by decide)
  have h21 := sep_disj_union_w7 (cell64_at_w7 nvL7IndDAddr nvL7ItAddr)
    (cell8_at_w7 (nvL7ItAddr + 34#64) 0#8)
    (disj_of_bounds_w7 (cell64_bounds_w7 _ _ (by decide))
      (cell8_bounds_w7 _ _ (by decide)) (by decide))
  have b21 := mem_union_bounds_w7 (cell64_bounds_w7 nvL7IndDAddr nvL7ItAddr (by decide))
    (cell8_bounds_w7 (nvL7ItAddr + 34#64) 0#8 (by decide))
    (lo := 0x40000) (hi := 0x50023) (by decide) (by decide) (by decide) (by decide)
  have h22 := sep_disj_union_w7 h21 (cell8_at_w7 (nvL7ItAddr + 35#64) 0#8)
    (disj_of_bounds_w7 b21 (cell8_bounds_w7 _ _ (by decide)) (by decide))
  have b22 := mem_union_bounds_w7 b21 (cell8_bounds_w7 (nvL7ItAddr + 35#64) 0#8 (by decide))
    (lo := 0x40000) (hi := 0x50024) (by decide) (by decide) (by decide) (by decide)
  have h23 := sep_disj_union_w7 h22 (cell8_at_w7 nvL7ProjAddr 7#8)
    (disj_of_bounds_w7 b22 (cell8_bounds_w7 _ _ (by decide)) (by decide))
  have b23 := mem_union_bounds_w7 b22 (cell8_bounds_w7 nvL7ProjAddr 7#8 (by decide))
    (lo := 0x40000) (hi := 0x60001) (by decide) (by decide) (by decide) (by decide)
  have h24 := sep_disj_union_w7 h23 (cell8_at_w7 nvL7EtaAddr 9#8)
    (disj_of_bounds_w7 b23 (cell8_bounds_w7 _ _ (by decide)) (by decide))
  have b24 := mem_union_bounds_w7 b23 (cell8_bounds_w7 nvL7EtaAddr 9#8 (by decide))
    (lo := 0x40000) (hi := 0x70001) (by decide) (by decide) (by decide) (by decide)
  have hAll := sep_disj_union_w7 h15 h24 (disj_of_bounds_w7 b15 b24 (by decide))
  unfold nvMemStage3False; fperm hAll

private theorem nvMemStage3Err_sep :
    (cell64 (nvL7StAddr + 168#64) nvL7IndDAddr ⋆
     cell64 (nvL7StAddr + 176#64) 1#64 ⋆
     cell64 nvL7IndDAddr nvL7ItAddr ⋆
     cell (t := i8) (nvL7ItAddr + 34#64) 0#8 ⋆
     cell (t := i8) (nvL7ItAddr + 35#64) 1#8) nvMemStage3Err := by
  have h1 := sep_disj_union_w7 (cell64_at_w7 (nvL7StAddr + 168#64) nvL7IndDAddr)
    (cell64_at_w7 (nvL7StAddr + 176#64) 1#64)
    (disj_of_bounds_w7 (cell64_bounds_w7 _ _ (by decide))
      (cell64_bounds_w7 _ _ (by decide)) (by decide))
  have b1 := mem_union_bounds_w7 (cell64_bounds_w7 (nvL7StAddr + 168#64) nvL7IndDAddr (by decide))
    (cell64_bounds_w7 (nvL7StAddr + 176#64) 1#64 (by decide))
    (lo := 0x300a8) (hi := 0x300b8) (by decide) (by decide) (by decide) (by decide)
  have h2 := sep_disj_union_w7 (cell64_at_w7 nvL7IndDAddr nvL7ItAddr)
    (cell8_at_w7 (nvL7ItAddr + 34#64) 0#8)
    (disj_of_bounds_w7 (cell64_bounds_w7 _ _ (by decide))
      (cell8_bounds_w7 _ _ (by decide)) (by decide))
  have b2 := mem_union_bounds_w7 (cell64_bounds_w7 nvL7IndDAddr nvL7ItAddr (by decide))
    (cell8_bounds_w7 (nvL7ItAddr + 34#64) 0#8 (by decide))
    (lo := 0x40000) (hi := 0x50023) (by decide) (by decide) (by decide) (by decide)
  have h3 := sep_disj_union_w7 h2 (cell8_at_w7 (nvL7ItAddr + 35#64) 1#8)
    (disj_of_bounds_w7 b2 (cell8_bounds_w7 _ _ (by decide)) (by decide))
  have b3 := mem_union_bounds_w7 b2 (cell8_bounds_w7 (nvL7ItAddr + 35#64) 1#8 (by decide))
    (lo := 0x40000) (hi := 0x50024) (by decide) (by decide) (by decide) (by decide)
  have hAll := sep_disj_union_w7 h1 h3 (disj_of_bounds_w7 b1 b3 (by decide))
  unfold nvMemStage3Err; fperm hAll

private theorem nvMemStage3Struct_sep :
    (cell64 (nvL7StAddr + 144#64) nvL7NindAddr ⋆
     cell64 (nvL7StAddr + 168#64) nvL7IndDAddr ⋆
     cell64 (nvL7StAddr + 176#64) 1#64 ⋆
     cell (t := i32) (nvL7StAddr + 264#64) 0#32 ⋆
     cell64 (nvL7StAddr + 272#64) nvL7ProjAddr ⋆
     cell64 (nvL7StAddr + 280#64) nvL7EtaAddr ⋆
     cell64 nvL7IndDAddr nvL7ItAddr ⋆
     cell64 (nvL7ItAddr + 24#64) nvL7CsAddr ⋆
     cell (t := i8) (nvL7ItAddr + 34#64) 1#8 ⋆
     cell (t := i8) (nvL7ItAddr + 35#64) 1#8 ⋆
     cell64 nvL7NindAddr 0#64 ⋆
     cell (t := i8) nvL7ProjAddr 0#8 ⋆
     cell (t := i8) nvL7EtaAddr 0#8 ⋆
     LeanObjHdr.bytesRep.atPtr nvL7CsAddr { rc := 0#32, csSz := 0#16, other := 2#8, tag := 1#8 } ⋆
     cell64 (nvL7CsAddr + 8#64) nvL7CdAddr ⋆
     cell64 (nvL7CsAddr + 16#64) 1#64 ⋆
     cell64 (nvL7CdAddr + 16#64) 1#64) nvMemStage3Struct := by
  have ha1 := sep_disj_union_w7 (cell64_at_w7 (nvL7StAddr + 144#64) nvL7NindAddr)
    (cell64_at_w7 (nvL7StAddr + 168#64) nvL7IndDAddr)
    (disj_of_bounds_w7 (cell64_bounds_w7 _ _ (by decide))
      (cell64_bounds_w7 _ _ (by decide)) (by decide))
  have ba1 := mem_union_bounds_w7 (cell64_bounds_w7 (nvL7StAddr + 144#64) nvL7NindAddr (by decide))
    (cell64_bounds_w7 (nvL7StAddr + 168#64) nvL7IndDAddr (by decide))
    (lo := 0x30090) (hi := 0x300b0) (by decide) (by decide) (by decide) (by decide)
  have ha2 := sep_disj_union_w7 ha1 (cell64_at_w7 (nvL7StAddr + 176#64) 1#64)
    (disj_of_bounds_w7 ba1 (cell64_bounds_w7 _ _ (by decide)) (by decide))
  have ba2 := mem_union_bounds_w7 ba1 (cell64_bounds_w7 (nvL7StAddr + 176#64) 1#64 (by decide))
    (lo := 0x30090) (hi := 0x300b8) (by decide) (by decide) (by decide) (by decide)
  have ha3 := sep_disj_union_w7 ha2 (cell32_at_w7 (nvL7StAddr + 264#64) 0#32)
    (disj_of_bounds_w7 ba2 (cell32_bounds_w7 _ _ (by decide)) (by decide))
  have ba3 := mem_union_bounds_w7 ba2 (cell32_bounds_w7 (nvL7StAddr + 264#64) 0#32 (by decide))
    (lo := 0x30090) (hi := 0x3010c) (by decide) (by decide) (by decide) (by decide)
  have ha4 := sep_disj_union_w7 ha3 (cell64_at_w7 (nvL7StAddr + 272#64) nvL7ProjAddr)
    (disj_of_bounds_w7 ba3 (cell64_bounds_w7 _ _ (by decide)) (by decide))
  have ba4 := mem_union_bounds_w7 ba3
    (cell64_bounds_w7 (nvL7StAddr + 272#64) nvL7ProjAddr (by decide))
    (lo := 0x30090) (hi := 0x30118) (by decide) (by decide) (by decide) (by decide)
  have ha5 := sep_disj_union_w7 ha4 (cell64_at_w7 (nvL7StAddr + 280#64) nvL7EtaAddr)
    (disj_of_bounds_w7 ba4 (cell64_bounds_w7 _ _ (by decide)) (by decide))
  have ba5 := mem_union_bounds_w7 ba4
    (cell64_bounds_w7 (nvL7StAddr + 280#64) nvL7EtaAddr (by decide))
    (lo := 0x30090) (hi := 0x30120) (by decide) (by decide) (by decide) (by decide)
  have hb1 := sep_disj_union_w7 (cell64_at_w7 nvL7IndDAddr nvL7ItAddr)
    (cell64_at_w7 (nvL7ItAddr + 24#64) nvL7CsAddr)
    (disj_of_bounds_w7 (cell64_bounds_w7 _ _ (by decide))
      (cell64_bounds_w7 _ _ (by decide)) (by decide))
  have bb1 := mem_union_bounds_w7 (cell64_bounds_w7 nvL7IndDAddr nvL7ItAddr (by decide))
    (cell64_bounds_w7 (nvL7ItAddr + 24#64) nvL7CsAddr (by decide))
    (lo := 0x40000) (hi := 0x50020) (by decide) (by decide) (by decide) (by decide)
  have hb2 := sep_disj_union_w7 hb1 (cell8_at_w7 (nvL7ItAddr + 34#64) 1#8)
    (disj_of_bounds_w7 bb1 (cell8_bounds_w7 _ _ (by decide)) (by decide))
  have bb2 := mem_union_bounds_w7 bb1 (cell8_bounds_w7 (nvL7ItAddr + 34#64) 1#8 (by decide))
    (lo := 0x40000) (hi := 0x50023) (by decide) (by decide) (by decide) (by decide)
  have hb3 := sep_disj_union_w7 hb2 (cell8_at_w7 (nvL7ItAddr + 35#64) 1#8)
    (disj_of_bounds_w7 bb2 (cell8_bounds_w7 _ _ (by decide)) (by decide))
  have bb3 := mem_union_bounds_w7 bb2 (cell8_bounds_w7 (nvL7ItAddr + 35#64) 1#8 (by decide))
    (lo := 0x40000) (hi := 0x50024) (by decide) (by decide) (by decide) (by decide)
  have hb4 := sep_disj_union_w7 hb3 (cell64_at_w7 nvL7NindAddr 0#64)
    (disj_of_bounds_w7 bb3 (cell64_bounds_w7 _ _ (by decide)) (by decide))
  have bb4 := mem_union_bounds_w7 bb3 (cell64_bounds_w7 nvL7NindAddr 0#64 (by decide))
    (lo := 0x40000) (hi := 0x58008) (by decide) (by decide) (by decide) (by decide)
  have hb5 := sep_disj_union_w7 hb4 (cell8_at_w7 nvL7ProjAddr 0#8)
    (disj_of_bounds_w7 bb4 (cell8_bounds_w7 _ _ (by decide)) (by decide))
  have bb5 := mem_union_bounds_w7 bb4 (cell8_bounds_w7 nvL7ProjAddr 0#8 (by decide))
    (lo := 0x40000) (hi := 0x60001) (by decide) (by decide) (by decide) (by decide)
  have hb6 := sep_disj_union_w7 hb5 (cell8_at_w7 nvL7EtaAddr 0#8)
    (disj_of_bounds_w7 bb5 (cell8_bounds_w7 _ _ (by decide)) (by decide))
  have bb6 := mem_union_bounds_w7 bb5 (cell8_bounds_w7 nvL7EtaAddr 0#8 (by decide))
    (lo := 0x40000) (hi := 0x70001) (by decide) (by decide) (by decide) (by decide)
  have hab := sep_disj_union_w7 ha5 hb6 (disj_of_bounds_w7 ba5 bb6 (by decide))
  have bab := mem_union_bounds_w7 ba5 bb6 (lo := 0x30090) (hi := 0x70001)
    (by decide) (by decide) (by decide) (by decide)
  let cHdr : LeanObjHdr := { rc := 0#32, csSz := 0#16, other := 2#8, tag := 1#8 }
  have hc1 := sep_disj_union_w7 (hdr_at_w7 nvL7CsAddr cHdr)
    (cell64_at_w7 (nvL7CsAddr + 8#64) nvL7CdAddr)
    (disj_of_bounds_w7 (hdr_bounds_w7 _ _ (by decide))
      (cell64_bounds_w7 _ _ (by decide)) (by decide))
  have bc1 := mem_union_bounds_w7 (hdr_bounds_w7 nvL7CsAddr cHdr (by decide))
    (cell64_bounds_w7 (nvL7CsAddr + 8#64) nvL7CdAddr (by decide))
    (lo := 0x80000) (hi := 0x80010) (by decide) (by decide) (by decide) (by decide)
  have hc2 := sep_disj_union_w7 hc1 (cell64_at_w7 (nvL7CsAddr + 16#64) 1#64)
    (disj_of_bounds_w7 bc1 (cell64_bounds_w7 _ _ (by decide)) (by decide))
  have bc2 := mem_union_bounds_w7 bc1 (cell64_bounds_w7 (nvL7CsAddr + 16#64) 1#64 (by decide))
    (lo := 0x80000) (hi := 0x80018) (by decide) (by decide) (by decide) (by decide)
  have hc3 := sep_disj_union_w7 hc2 (cell64_at_w7 (nvL7CdAddr + 16#64) 1#64)
    (disj_of_bounds_w7 bc2 (cell64_bounds_w7 _ _ (by decide)) (by decide))
  have bc3 := mem_union_bounds_w7 bc2 (cell64_bounds_w7 (nvL7CdAddr + 16#64) 1#64 (by decide))
    (lo := 0x80000) (hi := 0x90018) (by decide) (by decide) (by decide) (by decide)
  have hAll := sep_disj_union_w7 hab hc3 (disj_of_bounds_w7 bab bc3 (by decide))
  unfold nvMemStage3Struct; fperm hAll

private theorem nvMemStage8EqFlags_sep :
    (cell (t := i32) (nvL7StAddr + 88#64) 0#32 ⋆
     cell (t := i32) (nvL7StAddr + 124#64) 1#32 ⋆
     cell64 (nvL7StAddr + 176#64) 0#64 ⋆
     cell (t := i32) (nvL7StAddr + 264#64) 1#32 ⋆
     cell (t := i32) (nvL7StAddr + 268#64) 1#32) nvMemStage8EqFlags := by
  have h1 := sep_disj_union_w7 (cell32_at_w7 (nvL7StAddr + 88#64) 0#32)
    (cell32_at_w7 (nvL7StAddr + 124#64) 1#32)
    (disj_of_bounds_w7 (cell32_bounds_w7 _ _ (by decide))
      (cell32_bounds_w7 _ _ (by decide)) (by decide))
  have b1 := mem_union_bounds_w7 (cell32_bounds_w7 (nvL7StAddr + 88#64) 0#32 (by decide))
    (cell32_bounds_w7 (nvL7StAddr + 124#64) 1#32 (by decide))
    (lo := 0x30058) (hi := 0x30080) (by decide) (by decide) (by decide) (by decide)
  have h2 := sep_disj_union_w7 h1 (cell64_at_w7 (nvL7StAddr + 176#64) 0#64)
    (disj_of_bounds_w7 b1 (cell64_bounds_w7 _ _ (by decide)) (by decide))
  have b2 := mem_union_bounds_w7 b1 (cell64_bounds_w7 (nvL7StAddr + 176#64) 0#64 (by decide))
    (lo := 0x30058) (hi := 0x300b8) (by decide) (by decide) (by decide) (by decide)
  have h3 := sep_disj_union_w7 h2 (cell32_at_w7 (nvL7StAddr + 264#64) 1#32)
    (disj_of_bounds_w7 b2 (cell32_bounds_w7 _ _ (by decide)) (by decide))
  have b3 := mem_union_bounds_w7 b2 (cell32_bounds_w7 (nvL7StAddr + 264#64) 1#32 (by decide))
    (lo := 0x30058) (hi := 0x3010c) (by decide) (by decide) (by decide) (by decide)
  have h4 := sep_disj_union_w7 h3 (cell32_at_w7 (nvL7StAddr + 268#64) 1#32)
    (disj_of_bounds_w7 b3 (cell32_bounds_w7 _ _ (by decide)) (by decide))
  unfold nvMemStage8EqFlags; fperm h4

public section

/-! ## 3. Concrete Non-Vacuous Real-`Mem 64` Stage Executions & `0`-Hyp Headline Witness -/

/-- **Concrete Real-`Mem 64` Stage-3 Execution (`False` Shape)**:
executes `lkAddIndInitProjsEtaSpec` on `nvMemStage3False` (`hp=0, he=0`), updates
`projP := 0#8, etaP := 0#8`, and preserves `pool = 0x2000#64`! -/
theorem nvStage3_false_concrete :
    lkAddIndInitProjsEtaSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 35 nvL7BotEnv nvL7BotPsi nvL7Ro)
        "lean__add_inductive_fn__is_rec" ty2 tyExpB)
      (nvL7RtAddr, nvL7StAddr, ()) nvMemStage3False
      (fun (ok, err, ()) m' =>
        ok = true ∧ err = 0#32 ∧ (ok = false → err ≠ 0#32) ∧
        (ok = true →
          (cell64 (nvL7StAddr + 272#64) nvL7ProjAddr ⋆
           cell64 (nvL7StAddr + 280#64) nvL7EtaAddr ⋆
           cell (t := i8) nvL7ProjAddr 0#8 ⋆
           cell (t := i8) nvL7EtaAddr 0#8 ⋆
           cell64 (nvL7StAddr + 8#64) 0x2000#64 ⋆
           cell64 (nvL7StAddr + 168#64) nvL7IndDAddr ⋆
           cell64 (nvL7StAddr + 176#64) 1#64 ⋆
           cell64 nvL7IndDAddr nvL7ItAddr ⋆
           cell (t := i8) (nvL7ItAddr + 34#64) 0#8 ⋆
           cell (t := i8) (nvL7ItAddr + 35#64) 0#8) m'))
      (fun _ _ _ _ => False) := by
  let S := Env.InductiveWp5.cSpec (lkIndPreK 35 nvL7BotEnv nvL7BotPsi nvL7Ro)
    "lean__add_inductive_fn__is_rec" ty2 tyExpB
  have hSep := nvMemStage3False_sep
  have hBase : lkInitProjsEtaChain S
      nvL7RtAddr nvL7StAddr nvL7IndDAddr 1#64 nvL7NindAddr nvL7ProjAddr nvL7EtaAddr 1#32
      0 [(nvL7ItAddr, 0#64, 7#8, 9#8)] nvMemStage3False
      (fun (ok, err, ()) _ => ok = true ∧ err = 0#32) := by
    refine ⟨⟨_, by fperm hSep⟩, 0#8, _, by fperm hSep, ?_⟩
    dsimp only; rw [ite_eq_left (by decide)]
    refine ⟨0#8, _, by fperm hSep, ?_⟩
    dsimp only; rw [ite_eq_right (by decide)]
    refine ⟨_, by simp only [BitVec.add_zero]; fperm hSep, fun m3 hm3 => ?_⟩
    exact ⟨⟨_, by fperm hm3⟩, rfl, rfl⟩
  have hFr := sfIndStage3_initProjsEta_frame_step0 (S_isRec := S)
    (F := cell64 (nvL7StAddr + 8#64) 0x2000#64 ⋆ cell64 (nvL7StAddr + 168#64) nvL7IndDAddr ⋆
      cell64 (nvL7StAddr + 176#64) 1#64 ⋆ cell64 nvL7IndDAddr nvL7ItAddr ⋆
      cell (t := i8) (nvL7ItAddr + 34#64) 0#8 ⋆ cell (t := i8) (nvL7ItAddr + 35#64) 0#8)
    ⟨_, by fperm hSep⟩ ⟨_, by fperm hSep⟩ (by fperm hSep) hBase
  have hSpec : lkAddIndInitProjsEtaSpec S (nvL7RtAddr, nvL7StAddr, ()) nvMemStage3False _
      (fun _ _ _ _ => False) :=
    ⟨nvL7IndDAddr, 1#64, nvL7NindAddr, nvL7ProjAddr, nvL7EtaAddr, 1#32,
      [(nvL7ItAddr, 0#64, 7#8, 9#8)], rfl, by decide, hFr⟩
  have hErr := sfIndStage3_initProjsEta_err_sound hSpec
  exact sfIndStage3_initProjsEta_mono (S_isRec := S) cSpec_mono_w7 hErr
    fun ⟨_, _, ⟨⟩⟩ _ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h4, fun ht => by have h := h3 ht; fperm h⟩

/-- **Concrete Real-`Mem 64` Stage-3 Error Rejection (`hp=0, he=1` → `18#32 ≠ 0#32`)**! -/
theorem nvStage3_err_concrete :
    lkAddIndInitProjsEtaSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 35 nvL7BotEnv nvL7BotPsi nvL7Ro)
        "lean__add_inductive_fn__is_rec" ty2 tyExpB)
      (nvL7RtAddr, nvL7StAddr, ()) nvMemStage3Err
      (fun (ok, err, ()) m' =>
        ok = false ∧ err = 18#32 ∧ m' = nvMemStage3Err ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  let S := Env.InductiveWp5.cSpec (lkIndPreK 35 nvL7BotEnv nvL7BotPsi nvL7Ro)
    "lean__add_inductive_fn__is_rec" ty2 tyExpB
  have hSep := nvMemStage3Err_sep
  have hSpec : lkAddIndInitProjsEtaSpec S (nvL7RtAddr, nvL7StAddr, ()) nvMemStage3Err
      (fun (ok, err, ()) m' => ok = false ∧ err = 18#32 ∧ m' = nvMemStage3Err)
      (fun _ _ _ _ => False) := by
    refine ⟨nvL7IndDAddr, 1#64, nvL7NindAddr, nvL7ProjAddr, nvL7EtaAddr, 0#32,
      [(nvL7ItAddr, 0#64, 0#8, 0#8)], rfl, by decide, ?_⟩
    refine ⟨⟨_, by fperm hSep⟩, 0#8, _, by fperm hSep, ?_⟩
    dsimp only; rw [ite_eq_left (by decide)]
    refine ⟨1#8, _, by fperm hSep, ?_⟩
    dsimp only; rw [ite_eq_left (by decide)]
    exact ⟨rfl, rfl, rfl⟩
  have hErr := sfIndStage3_initProjsEta_err_sound hSpec
  exact sfIndStage3_initProjsEta_mono (S_isRec := S) cSpec_mono_w7 hErr
    fun ⟨_, _, ⟨⟩⟩ _ ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩

/-- **Concrete Real-`Mem 64` Stage-3 Execution (`String`/`UInt64`/`ByteArray` Structure Shape)**:
genuinely runs `lkAddIndInitProjsEtaSpec` on `nvMemStage3Struct` (`hp=1, he=1, nct=1, nind=0,
isImpred=0`), enters `"lean__add_inductive_fn__is_rec"` at `lkIndPreK 35`, walks `is_rec` to
`isRec = false`, updates `projP := 1#8, etaP := 1#8`, and returns `(true, 0#32, ())`! -/
theorem nvStage3_struct_concrete :
    lkAddIndInitProjsEtaSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 35 nvL7BotEnv nvL7BotPsi nvL7Ro)
        "lean__add_inductive_fn__is_rec" ty2 tyExpB)
      (nvL7RtAddr, nvL7StAddr, ()) nvMemStage3Struct
      (fun (ok, err, ()) m' =>
        ok = true ∧ err = 0#32 ∧ (ok = false → err ≠ 0#32) ∧
        (∃ R, (cell (t := i8) nvL7ProjAddr 1#8 ⋆ cell (t := i8) nvL7EtaAddr 1#8 ⋆ R) m'))
      (fun _ _ _ _ => False) := by
  let S := Env.InductiveWp5.cSpec (lkIndPreK 35 nvL7BotEnv nvL7BotPsi nvL7Ro)
    "lean__add_inductive_fn__is_rec" ty2 tyExpB
  have hSep := nvMemStage3Struct_sep
  have hSpec : lkAddIndInitProjsEtaSpec S (nvL7RtAddr, nvL7StAddr, ()) nvMemStage3Struct
      (fun (ok, err, ()) m' =>
        ok = true ∧ err = 0#32 ∧
        ∃ R, (cell (t := i8) nvL7ProjAddr 1#8 ⋆ cell (t := i8) nvL7EtaAddr 1#8 ⋆ R) m')
      (fun _ _ _ _ => False) := by
    refine ⟨nvL7IndDAddr, 1#64, nvL7NindAddr, nvL7ProjAddr, nvL7EtaAddr, 0#32,
      [(nvL7ItAddr, 0#64, 0#8, 0#8)], rfl, by decide, ?_⟩
    refine ⟨⟨_, by fperm hSep⟩, 1#8, _, by fperm hSep, ?_⟩
    dsimp only; rw [ite_eq_right (by decide)]
    refine ⟨nvL7CsAddr, _, by fperm hSep, ?_⟩
    refine ⟨Unit, fun _ _ => True, [()], by decide, ?_, ?_⟩
    · refine ⟨by decide, { rc := 0#32, csSz := 0#16, other := 2#8, tag := 1#8 }, nvL7CdAddr, 1#64,
        _, rfl, by fperm hSep, trivial, rfl⟩
    dsimp only; rw [ite_eq_right (by decide)]
    refine ⟨_, by fperm hSep, ?_⟩
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    refine ⟨_, by simp only [BitVec.add_zero]; fperm hSep, fun m3 hm3 => ?_⟩
    refine ⟨1#8, _, by fperm hm3, ?_⟩
    dsimp only; rw [ite_eq_left (by decide)]
    have hIsRec : lkAddIndIsRecSpec
        (Env.InductiveWp5.cSpec (lkIndPreK 29 nvL7BotEnv nvL7BotPsi nvL7Ro)
          "lk_ind_has_ind_occ" ty2 [i32])
        (nvL7RtAddr, nvL7StAddr, ()) m3
        (fun r m5 => r = (true, false, 0#32, ()) ∧ m5 = m3) (fun _ _ _ _ => False) := by
      refine ⟨nvL7IndDAddr, 1#64, [nvL7ItAddr], rfl, by decide, ?_⟩
      refine ⟨⟨_, by simp only [lkU64Array]; fperm hm3⟩,
        nvL7CsAddr, _, by fperm hm3, 1, ?_⟩
      refine ⟨by decide, by decide, nvL7CdAddr, _, by fperm hm3,
        1#64, _, by fperm hm3, 1, ?_⟩
      dsimp only [lkIsRecPiLoop, Env.QuotProofs.lkCps, lkObjTagSpec]
      have hsc1 : isTaggedScalar 1#64 = true := by decide
      rw [ite_eq_left hsc1, ite_eq_right (by decide)]
      refine ⟨1#64, _, by fperm hm3, Or.inr hsc1, ?_⟩
      exact ⟨⟨_, by simp only [lkU64Array]; fperm hm3⟩, rfl, rfl⟩
    refine ⟨_, lkIndPre35_enter_is_rec hIsRec, fun ⟨okR, isRec, errR, ⟨⟩⟩ m5 ⟨hr, hm5⟩ => ?_⟩
    cases hr; cases hm5
    dsimp only; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    refine ⟨_, by simp only [BitVec.add_zero]; fperm hm3, fun m6 hm6 => ?_⟩
    exact ⟨⟨_, by fperm hm6⟩, rfl, rfl, _, by fperm hm6⟩
  have hErr := sfIndStage3_initProjsEta_err_sound hSpec
  exact sfIndStage3_initProjsEta_mono (S_isRec := S) cSpec_mono_w7 hErr
    fun ⟨_, _, ⟨⟩⟩ _ ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h4, h3⟩

/-- **Concrete Real-`Mem 64` Stage-8 `Eq` `baseFlags` Pin (`sz = 0#64` on `lkIndPreK 30`)**:
genuinely pins the stored `i32` flag cells (`st + 88/264/124/268#64`) of `nvMemStage8EqFlags`
via `sfIndStage8_declareTypes_baseFlags_pin` and `sfLoopCell32_agree` so the exact packed
`baseFlags` value read from `m'` (`nvMemStage8EqFlags`) equals `76#32`
(`= bsKissatIndShape_baseFlags .indEq`), executing the `sz = 0#64` zero-iteration exit path! -/
theorem nvStage8_eq_baseFlags_concrete :
    lkDeclIndTypesAfterFlags (lkIndPreK 30 nvL7BotEnv nvL7BotPsi nvL7Ro)
      nvL7RtAddr nvL7StAddr 1#64 0#32
      (fun (ok, err, ()) m' =>
        ok = true ∧ err = 0#32 ∧ m' = nvMemStage8EqFlags ∧
        ∀ (isU imp kt le : BitVec 32) (R1 R2 R3 R4 : Mem 64 → Prop),
          (cell (t := i32) (nvL7StAddr + 88#64) isU ⋆ R1) m' →
          (cell (t := i32) (nvL7StAddr + 264#64) imp ⋆ R2) m' →
          (cell (t := i32) (nvL7StAddr + 124#64) kt ⋆ R3) m' →
          (cell (t := i32) (nvL7StAddr + 268#64) le ⋆ R4) m' →
          let bf : BitVec 32 :=
            0#32 ||| ((isU &&& 1#32) <<< (1 : Nat)) ||| ((imp &&& 1#32) <<< (2 : Nat)) |||
              ((kt &&& 1#32) <<< (3 : Nat)) ||| ((le &&& 1#32) <<< (6 : Nat))
          bf = 76#32 ∧ bf = bsKissatIndShape_baseFlags .indEq)
      nvMemStage8EqFlags := by
  have hSep := nvMemStage8EqFlags_sep
  have hDec1 : Env.InductiveWp5.cDec (lkIndPreK 30 nvL7BotEnv nvL7BotPsi nvL7Ro) nvL7RtAddr 1#64
      (fun m' => m' = nvMemStage8EqFlags) nvMemStage8EqFlags :=
    ⟨fun _ m' => m' = nvMemStage8EqFlags,
      lkIndPreK_enter_dec_loops (k := 30) hni_dec_30_w7
        (Or.inr (by dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))])),
      fun _ _ hm => hm⟩
  have hBase : lkDeclIndTypesAfterFlags (lkIndPreK 30 nvL7BotEnv nvL7BotPsi nvL7Ro)
      nvL7RtAddr nvL7StAddr 1#64 0#32
      (fun (ok, err, ()) m' => ok = true ∧ err = 0#32 ∧ m' = nvMemStage8EqFlags)
      nvMemStage8EqFlags := by
    dsimp only [lkDeclIndTypesAfterFlags]
    refine ⟨0#32, _, by fperm hSep, 1#32, _, by fperm hSep,
      1#32, _, by fperm hSep, 1#32, _, by fperm hSep, 0, ?_⟩
    exact ⟨0#64, _, by fperm hSep, by decide,
      wp5_cDec_mono hDec1 fun _ hm => ⟨rfl, rfl, hm⟩⟩
  exact sfIndStage8_declareTypes_baseFlags_pin
    (by fperm hSep) (by fperm hSep) (by fperm hSep) (by fperm hSep) hBase
    fun n hL => by
      cases n with
      | zero =>
        exact wp5_mGuard64_lift hL fun _ h1 =>
          wp5_cDec_mono h1 fun _ ⟨hA, hB, hC⟩ => ⟨hA, hB, hC, by
            subst hC
            intro isU imp kt le R1 R2 R3 R4 hU hI hK hL'
            have eU : isU = 0#32 := sfLoopCell32_agree hU (by fperm hSep)
            have eI : imp = 1#32 := sfLoopCell32_agree hI (by fperm hSep)
            have eK : kt = 1#32 := sfLoopCell32_agree hK (by fperm hSep)
            have eL : le = 1#32 := sfLoopCell32_agree hL' (by fperm hSep)
            subst eU; subst eI; subst eK; subst eL
            exact ⟨by decide, by decide⟩⟩
      | succ _ =>
        rcases hL with ⟨sz, _, hm, hlt, _⟩
        have hEq : sz = 0#64 := sfLoopCell64_agree hm (by fperm hSep)
        subst hEq; simp at hlt

/-- **Concrete Real-`Mem 64` Stage-9 Execution (`sz = 0#64` on `lkIndPreK 33`)**! -/
theorem nvStage9_zero_concrete :
    lkAddIndDeclareCtorsSpec (lkIndPreK 33 nvL7BotEnv nvL7BotPsi nvL7Ro)
      (nvL7RtAddr, nvL7StAddr, ()) nvMemStage9Zero
      (fun (ok, err, ()) m' =>
        ok = true ∧ err = 0#32 ∧ m' = nvMemStage9Zero ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  have hSpec : lkAddIndDeclareCtorsSpec (lkIndPreK 33 nvL7BotEnv nvL7BotPsi nvL7Ro)
      (nvL7RtAddr, nvL7StAddr, ()) nvMemStage9Zero
      (fun (ok, err, ()) m' => ok = true ∧ err = 0#32 ∧ m' = nvMemStage9Zero)
      (fun _ _ _ _ => False) := by
    refine ⟨0, 0#64, emp, ?_, by decide, rfl, rfl, rfl⟩
    unfold nvMemStage9Zero
    simpa [sep_emp] using cell64_at_w7 (nvL7StAddr + 176#64) 0#64
  have hErr := sfIndStage9_declareCtors_err_sound hSpec
  exact sfIndStage9_declareCtors_mono hErr
    fun ⟨_, _, ⟨⟩⟩ _ ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩

/-- **Non-Vacuous Concrete `SfIndLoopStages8` Bundle (`nvLoops8_concrete`)**:
discharges ALL 8 compiled loop stages (`2`, `3`, `7`, `8`, `9`, `10`, `11`, `12`) over
`lkIndPreK 28/35/32/30/33/36/38/39` on inhabited `StInv := fun _ _ => True`! -/
theorem nvLoops8_concrete :
    SfIndLoopStages8 nvL7BotEnv nvL7BotPsi nvL7Ro nvL7RtAddr nvL7StAddr (fun _ _ => True) :=
  sfIndLoopStages8_compiled nvL7BotPsi_mono_w7
    { ok2_checkTypes := fun _ h =>
        sfIndStage2_checkTypes_mono h fun _ _ hq => ⟨hq, fun _ => trivial⟩
    , ok3_initProjsEta := fun _ h =>
        sfIndStage3_initProjsEta_mono cSpec_mono_w7 h fun _ _ hq => ⟨hq, fun _ => trivial⟩
    , ok7_chkCtors := fun _ h =>
        sfIndStage7_chkCtors_lift nvL7BotPsi_mono_w7
          (fun _ _ _ hq => ⟨hq, fun _ => trivial⟩) (fun _ hq => ⟨hq, fun _ => trivial⟩) h
    , ok8_declareTypes := fun _ h =>
        sfIndStage8_declareTypes_mono h fun _ _ hq => ⟨hq, fun _ => trivial⟩
    , ok9_declareCtors := fun _ h =>
        sfIndStage9_declareCtors_mono h fun _ _ hq => ⟨hq, fun _ => trivial⟩
    , ok10_mkRecInfos := fun _ h =>
        sfIndStage10_mkRecInfos_lift nvL7BotPsi_mono_w7
          (fun _ _ _ hq => ⟨hq, fun _ => trivial⟩) (fun _ hq => ⟨hq, fun _ => trivial⟩) h
    , ok11_declareRecs := fun _ h =>
        sfIndStage11_declareRecs_lift nvL7BotPsi_mono_w7
          (fun _ _ _ hq => ⟨hq, fun _ => trivial⟩) (fun _ hq => ⟨hq, fun _ => trivial⟩) h
    , ok12_checkRecs := fun _ h =>
        sfIndStage12_checkRecs_lift
          (fun _ _ _ hq => ⟨hq, fun _ => trivial⟩) (fun _ hq => ⟨hq, fun _ => trivial⟩) h }

/-- **Headline `0`-Hyp (`isForall = false`) Concrete Real-`Mem 64` Witness**:
combines:
1. Concrete real-`Mem 64` Stage-3 executions on `False` (`hp=0, he=0` frame update), error
   rejection (`hp=0, he=1` → `18#32 ≠ 0#32`), and `String`/`UInt64`/`ByteArray` structure
   (`hp=1, he=1` entering compiled `lean__add_inductive_fn__is_rec` at `lkIndPreK 35`),
2. Concrete real-`Mem 64` Stage-8 `Eq` `baseFlags` cell pin (tying the stored `i32` flag cells
   of `nvMemStage8EqFlags` to `bf = 76#32` on the `sz = 0#64` zero-iteration exit path of
   `lkIndPreK 30`) and Stage-9 `sz = 0#64` zero-iteration exit execution on `lkIndPreK 33`,
3. Non-vacuous concrete 8-stage `SfIndLoopStages8` bundle across all 8 compiled loop stages
   with `StInv := fun _ _ => True` over `nvL7BotEnv` / `nvL7BotPsi = ⊥`,
4. All 6 `bs_kissat` inductive shapes (`False`, `Nat`, `String`, `UInt64`, `ByteArray`, `Eq`)
   Stage-3 `lkProjsEtaStepOk`, Stage-8 exact `baseFlags`/`indValFlags`, and the `288`-byte
   `nvL7MemInd288` region! -/
theorem nv_indStagesLoops7_zero_hyp_witness :
    lkAddIndInitProjsEtaSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 35 nvL7BotEnv nvL7BotPsi nvL7Ro)
        "lean__add_inductive_fn__is_rec" ty2 tyExpB)
      (nvL7RtAddr, nvL7StAddr, ()) nvMemStage3False
      (fun (ok, err, ()) m' =>
        ok = true ∧ err = 0#32 ∧ (ok = false → err ≠ 0#32) ∧
        (ok = true →
          (cell64 (nvL7StAddr + 272#64) nvL7ProjAddr ⋆
           cell64 (nvL7StAddr + 280#64) nvL7EtaAddr ⋆
           cell (t := i8) nvL7ProjAddr 0#8 ⋆
           cell (t := i8) nvL7EtaAddr 0#8 ⋆
           cell64 (nvL7StAddr + 8#64) 0x2000#64 ⋆
           cell64 (nvL7StAddr + 168#64) nvL7IndDAddr ⋆
           cell64 (nvL7StAddr + 176#64) 1#64 ⋆
           cell64 nvL7IndDAddr nvL7ItAddr ⋆
           cell (t := i8) (nvL7ItAddr + 34#64) 0#8 ⋆
           cell (t := i8) (nvL7ItAddr + 35#64) 0#8) m'))
      (fun _ _ _ _ => False) ∧
    lkAddIndInitProjsEtaSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 35 nvL7BotEnv nvL7BotPsi nvL7Ro)
        "lean__add_inductive_fn__is_rec" ty2 tyExpB)
      (nvL7RtAddr, nvL7StAddr, ()) nvMemStage3Err
      (fun (ok, err, ()) m' =>
        ok = false ∧ err = 18#32 ∧ m' = nvMemStage3Err ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) ∧
    lkAddIndInitProjsEtaSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 35 nvL7BotEnv nvL7BotPsi nvL7Ro)
        "lean__add_inductive_fn__is_rec" ty2 tyExpB)
      (nvL7RtAddr, nvL7StAddr, ()) nvMemStage3Struct
      (fun (ok, err, ()) m' =>
        ok = true ∧ err = 0#32 ∧ (ok = false → err ≠ 0#32) ∧
        (∃ R, (cell (t := i8) nvL7ProjAddr 1#8 ⋆ cell (t := i8) nvL7EtaAddr 1#8 ⋆ R) m'))
      (fun _ _ _ _ => False) ∧
    lkDeclIndTypesAfterFlags (lkIndPreK 30 nvL7BotEnv nvL7BotPsi nvL7Ro)
      nvL7RtAddr nvL7StAddr 1#64 0#32
      (fun (ok, err, ()) m' =>
        ok = true ∧ err = 0#32 ∧ m' = nvMemStage8EqFlags ∧
        ∀ (isU imp kt le : BitVec 32) (R1 R2 R3 R4 : Mem 64 → Prop),
          (cell (t := i32) (nvL7StAddr + 88#64) isU ⋆ R1) m' →
          (cell (t := i32) (nvL7StAddr + 264#64) imp ⋆ R2) m' →
          (cell (t := i32) (nvL7StAddr + 124#64) kt ⋆ R3) m' →
          (cell (t := i32) (nvL7StAddr + 268#64) le ⋆ R4) m' →
          let bf : BitVec 32 :=
            0#32 ||| ((isU &&& 1#32) <<< (1 : Nat)) ||| ((imp &&& 1#32) <<< (2 : Nat)) |||
              ((kt &&& 1#32) <<< (3 : Nat)) ||| ((le &&& 1#32) <<< (6 : Nat))
          bf = 76#32 ∧ bf = bsKissatIndShape_baseFlags .indEq)
      nvMemStage8EqFlags ∧
    lkAddIndDeclareCtorsSpec (lkIndPreK 33 nvL7BotEnv nvL7BotPsi nvL7Ro)
      (nvL7RtAddr, nvL7StAddr, ()) nvMemStage9Zero
      (fun (ok, err, ()) m' =>
        ok = true ∧ err = 0#32 ∧ m' = nvMemStage9Zero ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) ∧
    SfIndLoopStages8 nvL7BotEnv nvL7BotPsi nvL7Ro nvL7RtAddr nvL7StAddr (fun _ _ => True) ∧
    (∀ s ∈ bsKissatIndShape_all,
      let m := bsKissatIndMeta s
      lkProjsEtaStepOk m.hasProj m.hasEta m.numCtors m.numIndices m.isImpred m.isRec = true) ∧
    (bsKissatIndShape_baseFlags .indFalse = 68#32 ∧
      bsKissatIndShape_baseFlags .indNat = 65#32 ∧
      bsKissatIndShape_indValFlags .indString = 112#32 ∧
      bsKissatIndShape_indValFlags .indUInt64 = 112#32 ∧
      bsKissatIndShape_indValFlags .indByteArray = 112#32 ∧
      bsKissatIndShape_baseFlags .indEq = 76#32) ∧
    region nvL7StAddr 288 nvL7MemInd288 :=
  ⟨nvStage3_false_concrete, nvStage3_err_concrete, nvStage3_struct_concrete,
    nvStage8_eq_baseFlags_concrete, nvStage9_zero_concrete, nvLoops8_concrete,
    fun s _ => bsKissatIndShape_projsEta_ok s,
    ⟨bsKissatIndShape_flags_exact.1.1, bsKissatIndShape_flags_exact.2.1.1,
     bsKissatIndShape_flags_exact.2.2.1.2, bsKissatIndShape_flags_exact.2.2.2.1.2,
     bsKissatIndShape_flags_exact.2.2.2.2.1.2, bsKissatIndShape_flags_exact.2.2.2.2.2.1⟩,
    ⟨List.replicate 288 0, List.length_replicate, rfl⟩⟩

end

-- Compile-time `0`-hyp (`isForall = false`) guard on headline witness!
#eval show Lean.CoreM Unit from do
  let ci ← Lean.getConstInfo ``nv_indStagesLoops7_zero_hyp_witness
  if ci.type.isForall then
    throwError "nv_indStagesLoops7_zero_hyp_witness MUST have 0 hypotheses (isForall = false)!"

/-! ## 4. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 nvL7Ro
#assert_std3 nvL7BotEnv
#assert_std3 nvL7BotPsi
#assert_std3 nvL7RtAddr
#assert_std3 nvL7StAddr
#assert_std3 nvL7IndDAddr
#assert_std3 nvL7ItAddr
#assert_std3 nvL7NindAddr
#assert_std3 nvL7ProjAddr
#assert_std3 nvL7EtaAddr
#assert_std3 nvL7CsAddr
#assert_std3 nvL7CdAddr
#assert_std3 nvL7MemInd288
#assert_std3 nvMemStage3False
#assert_std3 nvMemStage3Err
#assert_std3 nvMemStage3Struct
#assert_std3 nvMemStage8EqFlags
#assert_std3 nvMemStage9Zero
#assert_std3 nvStage3_false_concrete
#assert_std3 nvStage3_err_concrete
#assert_std3 nvStage3_struct_concrete
#assert_std3 nvStage8_eq_baseFlags_concrete
#assert_std3 nvStage9_zero_concrete
#assert_std3 nvLoops8_concrete
#assert_std3 nv_indStagesLoops7_zero_hyp_witness
