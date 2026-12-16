/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Sim.SimIR
public import LeanQbe.T.Examples.Quartz.Sim.FrontendQuartz
public import LeanQbe.T.Examples.Quartz.Sim.LimbSpec
public import LeanQbe.T.Examples.Quartz.Sim.LowerTFlat
public import LeanQbe.T.Examples.Quartz.Sim.StepSound
public import LeanQbe.T.Examples.Quartz.Backend.FlattenLemmas
public import LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.Logic.FrameCalc.HypFrameSyntax
meta import LeanQbe.T.Logic.FrameCalc.HypFrameSyntax
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab

/-!
# Multi-Cycle Trace Equivalence & Phase 4 Multi-Clock / ICG / Async-Reset Soundness
(`Quartz.Sim.TraceSound`)

End-to-end `<= std3` formal trace refinement (`set_option framecalc.check true`, `0` `sorry`,
`0` `OpCode.wp` / `Operation.interp` in `simp`) composing `StepSound` across multi-cycle
execution (`mkSimRunTraceFn`), `SimModule.ofWordModule`, `simOfQSeq` (`FlattenLemmas`), and
bit-level silicon netlist `TraceEquiv`:

1. **`simRunTrace_wp` & `traceSound_simModule`**: multi-cycle `Func.wp` refinement for
   `mkSimRunTraceFn` calling `compileSimTickMask`, certifying both the final register state
   `sm.stateAt s0 (fun _ => domMask.toNat) tr nCycles.toNat` and every cycle's output vector
   `(sm.runTrace s0 (fun _ => domMask.toNat) tr t).2` (`t < nCycles.toNat`).
2. **`traceSound_wordModule`**: multi-cycle `WordModule.stateAt` & `WordModule.runTrace`
   refinement via `SimModule.stateAt_ofWordModule` and `SimModule.runTrace_ofWordModule`.
3. **`traceSound_qSeq` & `traceSound_qSeq_silicon_netlist`**: multi-cycle `QSeqModule` trace
   refinement via `simOfQSeq_stateAt` / `simOfQSeq_outAt` (`flattenQSeq_stateAt` /
   `flattenQSeq_outAt`) composed with `TraceEquiv.traceEquiv_of_singleStepEquiv` up to any
   `BijectiveRMap`.
4. **Phase 4 Stretch Corollaries**:
   - `evalComb_clockless_wp`: T2 clockless combinational output propagation (`safe_kill`/`uio_oe`)
     leaving register memory untouched.
   - `applyAsyncResets_nonzero_head_wp`: clockless non-zero `resetVal` loading.
   - `tickMask_asyncReset_precedence_wp`: async-reset precedence (`dfrbp`/`dfstp`) over any clock
     domain mask or ICG state (`SimModule.asyncReset_precedence_head`).
   - `tickMask_icg_stutter_wp`: split-bank ICG stutter (`ite effEn d q`) holding register state
     when `domainIcgEnabled = false` (`SimModule.icg_stutter_head`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Quartz.Sim

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv

/-! ## 1. Contiguous Multi-Cycle Input / Output Limb Buffers & `simRunTraceSpec` -/

@[expose] public section

/-- Flat `u64` limb buffer concatenating `rem` consecutive input frames starting at cycle `t0`. -/
def encodeTraceInputsFrom64 {In : List Nat} (tr : Nat → BitVecs In) :
    Nat → Nat → List (BitVec 64)
  | _, 0 => []
  | t0, rem + 1 => encodeHVec64 (tr t0) ++ encodeTraceInputsFrom64 tr (t0 + 1) rem

/-- Flat `u64` limb buffer for `n` cycles (`0 .. n - 1`) of `tr : Nat → BitVecs In`. -/
def encodeTraceInputs64 {In : List Nat} (tr : Nat → BitVecs In) (n : Nat) :
    List (BitVec 64) :=
  encodeTraceInputsFrom64 tr 0 n

/-- Flat `u64` limb buffer concatenating `rem` consecutive `SimModule.runTrace` output frames
starting at cycle `t0` under constant domain mask `domMask`. -/
def encodeTraceOutputsFrom64 {In Reg Out : List Nat} (sm : SimModule In Reg Out)
    (s0 : BitVecs Reg) (domMask : Nat) (tr : Nat → BitVecs In) :
    Nat → Nat → List (BitVec 64)
  | _, 0 => []
  | t0, rem + 1 =>
    encodeHVec64 (sm.runTrace s0 (fun _ => domMask) tr t0).2 ++
      encodeTraceOutputsFrom64 sm s0 domMask tr (t0 + 1) rem

/-- Flat `u64` limb buffer for `n` cycles (`0 .. n - 1`) of `SimModule.runTrace` outputs. -/
def encodeTraceOutputs64 {In Reg Out : List Nat} (sm : SimModule In Reg Out)
    (s0 : BitVecs Reg) (domMask : Nat) (tr : Nat → BitVecs In) (n : Nat) :
    List (BitVec 64) :=
  encodeTraceOutputsFrom64 sm s0 domMask tr 0 n

/-- Flat `u64` limb buffer concatenating `rem` consecutive `WordModule.runTrace` output frames
starting at cycle `t0`. -/
def encodeWordTraceOutputsFrom64 {In Reg Out : List Nat} (wm : WordModule In Reg Out)
    (s0 : BitVecs Reg) (tr : Nat → BitVecs In) :
    Nat → Nat → List (BitVec 64)
  | _, 0 => []
  | t0, rem + 1 =>
    encodeHVec64 (wm.runTrace s0 tr t0).2 ++
      encodeWordTraceOutputsFrom64 wm s0 tr (t0 + 1) rem

/-- Flat `u64` limb buffer for `n` cycles (`0 .. n - 1`) of `WordModule.runTrace` outputs. -/
def encodeWordTraceOutputs64 {In Reg Out : List Nat} (wm : WordModule In Reg Out)
    (s0 : BitVecs Reg) (tr : Nat → BitVecs In) (n : Nat) :
    List (BitVec 64) :=
  encodeWordTraceOutputsFrom64 wm s0 tr 0 n

/-- Separation-logic contract for `mkSimRunTraceFn`
(`fn(pIn0, pSt, pOut0, nCycles) -> 1#64`). -/
def simRunTraceSpec {In Reg Out : List Nat} (sm : SimModule In Reg Out)
    (domMask : BitVec 64 := 1#64) : Spec [i64, i64, i64, i64] [i64] :=
  fun (pIn0, pSt, pOut0, nCycles, ()) m Q _ =>
    ∃ (s0 : BitVecs Reg) (tr : Nat → BitVecs In)
      (out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      out0.length = nCycles.toNat * Out.length ∧
      (array64 pIn0 (encodeTraceInputs64 tr nCycles.toNat) ⋆
        array64 pSt (encodeHVec64 s0) ⋆ array64 pOut0 out0 ⋆ R) m ∧
      ∀ m' : Mem 64,
        (array64 pIn0 (encodeTraceInputs64 tr nCycles.toNat) ⋆
          array64 pSt
            (encodeHVec64 (sm.stateAt s0 (fun _ => domMask.toNat) tr nCycles.toNat)) ⋆
          array64 pOut0
            (encodeTraceOutputs64 sm s0 domMask.toNat tr nCycles.toNat) ⋆ R) m' →
        Q (1#64, ()) m'

end

/-! ## 2. Trace Buffer Decomposition & Slice Decoding Lemmas -/

public section

theorem encodeTraceInputsFrom64_length {In : List Nat} (tr : Nat → BitVecs In)
    (t0 : Nat) :
    ∀ n : Nat, (encodeTraceInputsFrom64 tr t0 n).length = n * In.length
  | 0 => by simp [encodeTraceInputsFrom64]
  | n + 1 => by
    simp only [encodeTraceInputsFrom64, List.length_append, encodeHVec64_length,
      encodeTraceInputsFrom64_length tr (t0 + 1) n, Nat.succ_mul, Nat.add_comm]

theorem encodeTraceInputs64_length {In : List Nat} (tr : Nat → BitVecs In) (n : Nat) :
    (encodeTraceInputs64 tr n).length = n * In.length :=
  encodeTraceInputsFrom64_length tr 0 n

theorem encodeTraceInputsFrom64_add {In : List Nat} (tr : Nat → BitVecs In) :
    ∀ (t0 a b : Nat),
      encodeTraceInputsFrom64 tr t0 (a + b) =
        encodeTraceInputsFrom64 tr t0 a ++ encodeTraceInputsFrom64 tr (t0 + a) b
  | _, 0, _ => by simp [encodeTraceInputsFrom64]
  | t0, a + 1, b => by
    have hadd : (a + 1) + b = (a + b) + 1 := Nat.succ_add a b
    have ht : t0 + (a + 1) = (t0 + 1) + a := by
      rw [Nat.add_assoc, Nat.add_comm a 1, ← Nat.add_assoc]
    rw [hadd, encodeTraceInputsFrom64, encodeTraceInputsFrom64,
      encodeTraceInputsFrom64_add tr (t0 + 1) a b, ht, List.append_assoc]

theorem encodeTraceOutputsFrom64_length {In Reg Out : List Nat}
    (sm : SimModule In Reg Out) (s0 : BitVecs Reg) (domMask : Nat)
    (tr : Nat → BitVecs In) (t0 : Nat) :
    ∀ n : Nat,
      (encodeTraceOutputsFrom64 sm s0 domMask tr t0 n).length = n * Out.length
  | 0 => by simp [encodeTraceOutputsFrom64]
  | n + 1 => by
    simp only [encodeTraceOutputsFrom64, List.length_append, encodeHVec64_length,
      encodeTraceOutputsFrom64_length sm s0 domMask tr (t0 + 1) n, Nat.succ_mul, Nat.add_comm]

theorem encodeTraceOutputs64_length {In Reg Out : List Nat}
    (sm : SimModule In Reg Out) (s0 : BitVecs Reg) (domMask : Nat)
    (tr : Nat → BitVecs In) (n : Nat) :
    (encodeTraceOutputs64 sm s0 domMask tr n).length = n * Out.length :=
  encodeTraceOutputsFrom64_length sm s0 domMask tr 0 n

theorem encodeTraceOutputsFrom64_add {In Reg Out : List Nat}
    (sm : SimModule In Reg Out) (s0 : BitVecs Reg) (domMask : Nat)
    (tr : Nat → BitVecs In) :
    ∀ (t0 a b : Nat),
      encodeTraceOutputsFrom64 sm s0 domMask tr t0 (a + b) =
        encodeTraceOutputsFrom64 sm s0 domMask tr t0 a ++
          encodeTraceOutputsFrom64 sm s0 domMask tr (t0 + a) b
  | _, 0, _ => by simp [encodeTraceOutputsFrom64]
  | t0, a + 1, b => by
    have hadd : (a + 1) + b = (a + b) + 1 := Nat.succ_add a b
    have ht : t0 + (a + 1) = (t0 + 1) + a := by
      rw [Nat.add_assoc, Nat.add_comm a 1, ← Nat.add_assoc]
    rw [hadd, encodeTraceOutputsFrom64, encodeTraceOutputsFrom64,
      encodeTraceOutputsFrom64_add sm s0 domMask tr (t0 + 1) a b, ht,
      List.append_assoc]

/-- Extract cycle `t < n`'s exact output frame from `encodeTraceOutputs64` via `drop`/`take`. -/
theorem encodeTraceOutputs64_frame {In Reg Out : List Nat}
    (sm : SimModule In Reg Out) (s0 : BitVecs Reg) (domMask : Nat)
    (tr : Nat → BitVecs In) {t n : Nat} (ht : t < n) :
    ((encodeTraceOutputs64 sm s0 domMask tr n).drop (t * Out.length)).take Out.length =
      encodeHVec64 (sm.runTrace s0 (fun _ => domMask) tr t).2 := by
  have hsplit : n = t + (1 + (n - t - 1)) := by
    rw [Nat.sub_sub, ← Nat.add_assoc, Nat.add_sub_cancel' ht]
  unfold encodeTraceOutputs64
  rw [hsplit, encodeTraceOutputsFrom64_add sm s0 domMask tr 0 t (1 + (n - t - 1))]
  have hlen1 : (encodeTraceOutputsFrom64 sm s0 domMask tr 0 t).length = t * Out.length :=
    encodeTraceOutputsFrom64_length sm s0 domMask tr 0 t
  rw [← hlen1, List.drop_left]
  rw [Nat.zero_add, Nat.add_comm 1 (n - t - 1), encodeTraceOutputsFrom64]
  have hlen2 :
      (encodeHVec64 (sm.runTrace s0 (fun _ => domMask) tr t).2).length = Out.length :=
    encodeHVec64_length _
  rw [← hlen2, List.take_left]

/-- Decoding cycle `t < n`'s slice of `encodeTraceOutputs64` recovers the exact heterogeneous
`BitVecs Out` produced by `sm.runTrace` whenever `allWidthsLe64 Out = true`. -/
theorem decodeHVec64_encodeTraceOutputs64_frame {In Reg Out : List Nat}
    (sm : SimModule In Reg Out) (s0 : BitVecs Reg) (domMask : Nat)
    (tr : Nat → BitVecs In) (hOut : allWidthsLe64 Out = true) {t n : Nat} (ht : t < n) :
    decodeHVec64 Out
      (((encodeTraceOutputs64 sm s0 domMask tr n).drop (t * Out.length)).take Out.length) =
      (sm.runTrace s0 (fun _ => domMask) tr t).2 := by
  rw [encodeTraceOutputs64_frame sm s0 domMask tr ht]
  exact decodeHVec64_encodeHVec64 hOut _

theorem encodeTraceOutputsFrom64_ofWordModule {In Reg Out : List Nat}
    (name : String) (wm : WordModule In Reg Out) (s0 : BitVecs Reg)
    (tr : Nat → BitVecs In) :
    ∀ (t0 rem : Nat),
      encodeTraceOutputsFrom64 (SimModule.ofWordModule name wm) s0 1 tr t0 rem =
        encodeWordTraceOutputsFrom64 wm s0 tr t0 rem
  | _, 0 => rfl
  | t0, rem + 1 => by
    simp only [encodeTraceOutputsFrom64, encodeWordTraceOutputsFrom64,
      SimModule.runTrace_ofWordModule,
      encodeTraceOutputsFrom64_ofWordModule name wm s0 tr (t0 + 1) rem]

theorem encodeTraceOutputs64_ofWordModule {In Reg Out : List Nat}
    (name : String) (wm : WordModule In Reg Out) (s0 : BitVecs Reg)
    (tr : Nat → BitVecs In) (n : Nat) :
    encodeTraceOutputs64 (SimModule.ofWordModule name wm) s0 1 tr n =
      encodeWordTraceOutputs64 wm s0 tr n :=
  encodeTraceOutputsFrom64_ofWordModule name wm s0 tr 0 n

theorem checkSimModuleLe64_ofWordModule {In Reg Out : List Nat} (name : String)
    (wm : WordModule In Reg Out) (h : checkWordModuleLe64 wm = true) :
    checkSimModuleLe64 (SimModule.ofWordModule name wm) = true := by
  unfold checkWordModuleLe64 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨hwf, hIn⟩, hReg⟩, hOut⟩, hOps⟩
  have hswf := SimModule.checkWf_ofWordModule name wm hwf
  have hbb : (SimModule.ofWordModule name wm).blackboxes.isEmpty = true := rfl
  have hdom : (SimModule.ofWordModule name wm).domains.size ≤ 64 := by
    dsimp only [SimModule.ofWordModule]; decide
  have hstmts : (SimModule.ofWordModule name wm).stmts = wm.stmts := rfl
  simp only [checkSimModuleLe64, hswf, hbb, hdom, decide_true, hIn, hReg, hOut,
    hstmts, hOps, Bool.and_self]

/-! ## 3. Multi-Cycle Trace Runner `Func.wp` Soundness (`simRunTrace_wp`) -/

private theorem bv64_stride_step (base : BitVec 64) (k w : Nat) :
    base + BitVec.ofNat 64 (8 * (k * w)) + BitVec.ofNat 64 (8 * w) =
      base + BitVec.ofNat 64 (8 * ((k + 1) * w)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmul : 8 * (k * w) + 8 * w = 8 * ((k + 1) * w) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
  rw [hmul]

private theorem bv64_ult_of_lt_toNat {k : Nat} {nCycles : BitVec 64}
    (hlt : k < nCycles.toNat) :
    BitVec.ult (BitVec.ofNat 64 k) nCycles = true := by
  have hk2 : k < 2 ^ 64 := Nat.lt_trans hlt nCycles.isLt
  simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2, hlt]

private theorem bv64_ofNat_succ_eq (k : Nat) :
    BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
  change BitVec.ofNat 64 k + BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1)
  rw [← BitVec.ofNat_add]

/-- **Multi-Cycle Trace Runner `Func.wp` Soundness (`<= std3`):**
For any `SimModule In Reg Out` whose single-step `tickFnName` satisfies `simTickMaskSpec sm`
in `Γ`, `mkSimRunTraceFn` refines `simRunTraceSpec sm domMask` over any `nCycles : BitVec 64`. -/
theorem simRunTrace_wp {In Reg Out : List Nat}
    (traceFnName tickFnName : Sym) (sm : SimModule In Reg Out)
    (domMask : BitVec 64 := 1#64) (Γ : Env)
    (hTick : ∀ args m Q X,
      simTickMaskSpec sm args m Q X →
      Γ tickFnName [i64, i64, i64, i64] [i64] args m Q X) :
    ∀ (xs : Tup Val [i64, i64, i64, i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost),
      simRunTraceSpec sm domMask xs m Q X →
      Func.wp Γ
        (mkSimRunTraceFn traceFnName tickFnName In.length Out.length domMask).body
        xs m Q X := by
  rintro ⟨pIn0, pSt, pOut0, nCycles, ⟨⟩⟩ m Q X ⟨s0, tr, out0, R, houtLen, hm0, hQ⟩
  dsimp only [Func.wp, mkSimRunTraceFn, mkSimRunTraceBody, wp]
  rintro ⟨done, lp, ⟨⟩⟩ ⟨hdone, hlp, -⟩
  have hLoop :
      ∀ (rem k : Nat),
        k + rem = nCycles.toNat →
        ∀ (outRem : List (BitVec 64)) (mCur : Mem 64),
          outRem.length = rem * Out.length →
          (array64 pIn0 (encodeTraceInputsFrom64 tr 0 k) ⋆
            array64 (pIn0 + BitVec.ofNat 64 (8 * (k * In.length)))
              (encodeTraceInputsFrom64 tr k rem) ⋆
            array64 pSt
              (encodeHVec64 (sm.stateAt s0 (fun _ => domMask.toNat) tr k)) ⋆
            array64 pOut0
              (encodeTraceOutputsFrom64 sm s0 domMask.toNat tr 0 k) ⋆
            array64 (pOut0 + BitVec.ofNat 64 (8 * (k * Out.length))) outRem ⋆
            R) mCur →
          lp (BitVec.ofNat 64 k,
              pIn0 + BitVec.ofNat 64 (8 * (k * In.length)),
              pOut0 + BitVec.ofNat 64 (8 * (k * Out.length)), ()) mCur := by
    intro rem
    induction rem with
    | zero =>
      intro k hkEq outRem mCur houtRem hmCur
      have hk : k = nCycles.toNat := Nat.add_zero k ▸ hkEq
      subst hk
      have houtNil : outRem = [] := List.eq_nil_of_length_eq_zero (by simpa using houtRem)
      subst houtNil
      refine hlp _ mCur ?_
      dsimp only [wp, Op.wp, OpCode.wp, op2, vals, Arg.val, liftCmp, CmpOp.evalBits]
      have hnot : BitVec.ult (BitVec.ofNat 64 nCycles.toNat) nCycles = false := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        simp [BitVec.ult]
      refine ⟨fun h => (by rw [hnot] at h; cases h), fun _ => ?_⟩
      refine hdone () mCur (hQ mCur ?_)
      dsimp only [encodeTraceInputs64, encodeTraceOutputs64, encodeTraceInputsFrom64] at hmCur ⊢
      rw [array64_nil, array64_nil] at hmCur
      fperm hmCur
    | succ rem ih =>
      intro k hkEq outRem mCur houtRem hmCur
      have hkLt : k < nCycles.toNat :=
        hkEq ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le rem)) k)
      refine hlp _ mCur ?_
      dsimp only [wp, Op.wp, OpCode.wp, op2, vals, Arg.val, liftCmp, CmpOp.evalBits]
      have hyes : BitVec.ult (BitVec.ofNat 64 k) nCycles = true :=
        bv64_ult_of_lt_toNat hkLt
      refine ⟨fun _ => ?_, fun h => (by rw [hyes] at h; cases h)⟩
      let pInCur := pIn0 + BitVec.ofNat 64 (8 * (k * In.length))
      let pOutCur := pOut0 + BitVec.ofNat 64 (8 * (k * Out.length))
      have hInCons :
          array64 pInCur (encodeTraceInputsFrom64 tr k (rem + 1)) =
            (array64 pInCur (encodeHVec64 (tr k)) ⋆
              array64 (pInCur + BitVec.ofNat 64 (8 * In.length))
                (encodeTraceInputsFrom64 tr (k + 1) rem)) := by
        dsimp only [encodeTraceInputsFrom64]
        rw [array64_append, encodeHVec64_length]
      have houtGe : Out.length ≤ outRem.length := by
        rw [houtRem, Nat.succ_mul]
        exact Nat.le_add_left Out.length (rem * Out.length)
      have hOutSplitEq : outRem = outRem.take Out.length ++ outRem.drop Out.length :=
        (List.take_append_drop Out.length outRem).symm
      have hTakeLen : (outRem.take Out.length).length = Out.length :=
        List.length_take_of_le houtGe
      have hDropLen : (outRem.drop Out.length).length = rem * Out.length := by
        rw [List.length_drop, houtRem, Nat.succ_mul, Nat.add_sub_cancel]
      have hOutCons :
          array64 pOutCur outRem =
            (array64 pOutCur (outRem.take Out.length) ⋆
              array64 (pOutCur + BitVec.ofNat 64 (8 * Out.length))
                (outRem.drop Out.length)) := by
        conv => lhs; rw [hOutSplitEq]
        rw [array64_append, hTakeLen]
      change (array64 pIn0 (encodeTraceInputsFrom64 tr 0 k) ⋆
        array64 pInCur (encodeTraceInputsFrom64 tr k (rem + 1)) ⋆
        array64 pSt (encodeHVec64 (sm.stateAt s0 (fun _ => domMask.toNat) tr k)) ⋆
        array64 pOut0 (encodeTraceOutputsFrom64 sm s0 domMask.toNat tr 0 k) ⋆
        array64 pOutCur outRem ⋆ R) mCur at hmCur
      rw [hInCons, hOutCons] at hmCur
      let Rcall : Mem 64 → Prop :=
        array64 pIn0 (encodeTraceInputsFrom64 tr 0 k) ⋆
          array64 (pInCur + BitVec.ofNat 64 (8 * In.length))
            (encodeTraceInputsFrom64 tr (k + 1) rem) ⋆
          array64 pOut0 (encodeTraceOutputsFrom64 sm s0 domMask.toNat tr 0 k) ⋆
          array64 (pOutCur + BitVec.ofNat 64 (8 * Out.length))
            (outRem.drop Out.length) ⋆ R
      have hmCall :
          (array64 pInCur (encodeHVec64 (tr k)) ⋆
            array64 pSt (encodeHVec64 (sm.stateAt s0 (fun _ => domMask.toNat) tr k)) ⋆
            array64 pOutCur (outRem.take Out.length) ⋆ Rcall) mCur := by
        dsimp only [Rcall]
        fperm hmCur
      let Pcall : Post [i64] := fun _ m1 =>
        let stepRes := sm.stepMask domMask.toNat (tr k)
          (sm.stateAt s0 (fun _ => domMask.toNat) tr k)
        (array64 pInCur (encodeHVec64 (tr k)) ⋆
          array64 pSt (encodeHVec64 stepRes.1) ⋆
          array64 pOutCur (encodeHVec64 stepRes.2) ⋆ Rcall) m1
      refine ⟨Pcall, fun _ _ _ _ => False,
        hTick (pInCur, pSt, pOutCur, domMask, ()) mCur Pcall (fun _ _ _ _ => False)
          ⟨tr k, sm.stateAt s0 (fun _ => domMask.toNat) tr k, outRem.take Out.length,
            Rcall, hTakeLen, hmCall, fun m1 hm1 => hm1⟩,
        fun _ m1 hm1 => ?_, fun _ _ _ _ hx => nomatch hx⟩
      try dsimp only [wp, Op.wp, OpCode.wp, lift2, op2, vals, Arg.val]
      have hpInStep :
          pInCur + BitVec.ofNat 64 (8 * In.length) =
            pIn0 + BitVec.ofNat 64 (8 * ((k + 1) * In.length)) :=
        bv64_stride_step pIn0 k In.length
      have hpOutStep :
          pOutCur + BitVec.ofNat 64 (8 * Out.length) =
            pOut0 + BitVec.ofNat 64 (8 * ((k + 1) * Out.length)) :=
        bv64_stride_step pOut0 k Out.length
      rw [bv64_ofNat_succ_eq k, hpInStep, hpOutStep]
      refine ih (k + 1) (by rw [Nat.add_assoc, Nat.add_comm 1 rem, ← Nat.add_assoc]; exact hkEq)
        (outRem.drop Out.length) m1 hDropLen ?_
      dsimp only [Pcall, Rcall] at hm1
      have hInJoin :
          array64 pIn0 (encodeTraceInputsFrom64 tr 0 (k + 1)) =
            (array64 pIn0 (encodeTraceInputsFrom64 tr 0 k) ⋆
              array64 pInCur (encodeHVec64 (tr k))) := by
        rw [encodeTraceInputsFrom64_add tr 0 k 1, Nat.zero_add,
          encodeTraceInputsFrom64, encodeTraceInputsFrom64, List.append_nil,
          array64_append, encodeTraceInputsFrom64_length]
      have hOutJoin :
          array64 pOut0 (encodeTraceOutputsFrom64 sm s0 domMask.toNat tr 0 (k + 1)) =
            (array64 pOut0 (encodeTraceOutputsFrom64 sm s0 domMask.toNat tr 0 k) ⋆
              array64 pOutCur
                (encodeHVec64
                  (sm.stepMask domMask.toNat (tr k)
                    (sm.stateAt s0 (fun _ => domMask.toNat) tr k)).2)) := by
        rw [encodeTraceOutputsFrom64_add sm s0 domMask.toNat tr 0 k 1, Nat.zero_add,
          encodeTraceOutputsFrom64, encodeTraceOutputsFrom64, List.append_nil,
          array64_append, encodeTraceOutputsFrom64_length]
        rfl
      have hStNext :
          (sm.stepMask domMask.toNat (tr k)
            (sm.stateAt s0 (fun _ => domMask.toNat) tr k)).1 =
            sm.stateAt s0 (fun _ => domMask.toNat) tr (k + 1) := rfl
      rw [hpInStep, hpOutStep, hStNext] at hm1
      rw [hInJoin, hOutJoin]
      fperm hm1
  have hpInInit : pIn0 + BitVec.ofNat 64 (8 * (0 * In.length)) = pIn0 := by simp
  have hpOutInit : pOut0 + BitVec.ofNat 64 (8 * (0 * Out.length)) = pOut0 := by simp
  have hmInit :
      (array64 pIn0 (encodeTraceInputsFrom64 tr 0 0) ⋆
        array64 (pIn0 + BitVec.ofNat 64 (8 * (0 * In.length)))
          (encodeTraceInputsFrom64 tr 0 nCycles.toNat) ⋆
        array64 pSt (encodeHVec64 (sm.stateAt s0 (fun _ => domMask.toNat) tr 0)) ⋆
        array64 pOut0 (encodeTraceOutputsFrom64 sm s0 domMask.toNat tr 0 0) ⋆
        array64 (pOut0 + BitVec.ofNat 64 (8 * (0 * Out.length))) out0 ⋆ R) m := by
    dsimp only [encodeTraceInputsFrom64, encodeTraceOutputsFrom64, SimModule.stateAt]
    dsimp only [encodeTraceInputs64] at hm0
    rw [hpInInit, hpOutInit, array64_nil, array64_nil]
    fperm hm0
  have h0 := hLoop nCycles.toNat 0 (Nat.zero_add _) out0 m houtLen hmInit
  rw [hpInInit, hpOutInit] at h0
  exact h0

/-! ## 4. End-to-End Multi-Cycle Trace Theorems (`SimModule`, `WordModule`, `QSeqModule`, CEC) -/

/-- **End-to-End `SimModule` Multi-Cycle Trace Soundness (`<= std3`):**
Compiling `sm` via `compileSimTickMask` and pairing with `mkSimRunTraceFn` yields a two-function
verified simulator whose `Func.wp` matches `sm.stateAt` and `sm.runTrace` across arbitrary cycle
counts `nCycles`. -/
theorem traceSound_simModule {In Reg Out : List Nat}
    {tickName : Sym} (traceName : Sym) {sm : SimModule In Reg Out}
    {tickTf : LeanQbe.T.TFlatFn}
    (domMask : BitVec 64 := 1#64)
    (hchk : checkSimModuleLe64 sm = true)
    (hcomp : compileSimTickMask tickName sm = .ok tickTf) (Γ : Env)
    (hEnvTick : ∀ args m Q X,
      simTickMaskSpec sm args m Q X →
      Γ tickName [i64, i64, i64, i64] [i64] args m Q X) :
    (∃ (has : tickTf.toFn.as = [i64, i64, i64, i64]) (hrs : tickTf.toFn.rs = [i64]),
      ∀ (xs : Tup Val tickTf.toFn.as) (m : Mem 64) (Q : Post tickTf.toFn.rs) (X : XPost),
        simTickMaskSpec sm (has ▸ xs) m (hrs ▸ Q) X →
        Func.wp Γ tickTf.toFn.body xs m Q X) ∧
    (∀ (xs : Tup Val [i64, i64, i64, i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost),
      simRunTraceSpec sm domMask xs m Q X →
      Func.wp Γ
        (mkSimRunTraceFn traceName tickName In.length Out.length domMask).body
        xs m Q X) :=
  ⟨tickMask_wp_refines_simModule hchk hcomp Γ,
   simRunTrace_wp traceName tickName sm domMask Γ hEnvTick⟩

/-- **End-to-End `WordModule` Multi-Cycle Trace Soundness (`<= std3`):**
Composes `simRunTrace_wp` on `SimModule.ofWordModule` (`domMask = 1#64`) with
`SimModule.stateAt_ofWordModule` and `SimModule.runTrace_ofWordModule`, proving multi-cycle
refinement of `wm.stateAt` and `wm.runTrace`. -/
theorem traceSound_wordModule {In Reg Out : List Nat}
    (modName : String) {tickName : Sym} (traceName : Sym)
    {wm : WordModule In Reg Out} {tickTf : LeanQbe.T.TFlatFn}
    (hchk : checkWordModuleLe64 wm = true)
    (hcomp : compileSimTickMask tickName (SimModule.ofWordModule modName wm) = .ok tickTf)
    (Γ : Env)
    (hEnvTick : ∀ args m Q X,
      simTickMaskSpec (SimModule.ofWordModule modName wm) args m Q X →
      Γ tickName [i64, i64, i64, i64] [i64] args m Q X)
    (pIn0 pSt pOut0 nCycles : BitVec 64)
    (s0 : BitVecs Reg) (tr : Nat → BitVecs In)
    (out0 : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (houtLen : out0.length = nCycles.toNat * Out.length)
    (hm : (array64 pIn0 (encodeTraceInputs64 tr nCycles.toNat) ⋆
      array64 pSt (encodeHVec64 s0) ⋆ array64 pOut0 out0 ⋆ R) m)
    (hQ : ∀ m' : Mem 64,
      (array64 pIn0 (encodeTraceInputs64 tr nCycles.toNat) ⋆
        array64 pSt (encodeHVec64 (wm.stateAt s0 tr nCycles.toNat)) ⋆
        array64 pOut0 (encodeWordTraceOutputs64 wm s0 tr nCycles.toNat) ⋆ R) m' →
      Q (1#64, ()) m') :
    (∃ (has : tickTf.toFn.as = [i64, i64, i64, i64]) (hrs : tickTf.toFn.rs = [i64]),
      ∀ (xs : Tup Val tickTf.toFn.as) (m0 : Mem 64) (Q0 : Post tickTf.toFn.rs) (X0 : XPost),
        simTickMaskSpec (SimModule.ofWordModule modName wm) (has ▸ xs) m0 (hrs ▸ Q0) X0 →
        Func.wp Γ tickTf.toFn.body xs m0 Q0 X0) ∧
    Func.wp Γ
      (mkSimRunTraceFn traceName tickName In.length Out.length 1#64).body
      (pIn0, pSt, pOut0, nCycles, ()) m Q X := by
  have hSimChk := checkSimModuleLe64_ofWordModule modName wm hchk
  refine ⟨tickMask_wp_refines_simModule hSimChk hcomp Γ, ?_⟩
  refine simRunTrace_wp traceName tickName (SimModule.ofWordModule modName wm) 1#64 Γ
    hEnvTick (pIn0, pSt, pOut0, nCycles, ()) m Q X
    ⟨s0, tr, out0, R, houtLen, hm, fun m' hm' => hQ m' ?_⟩
  have h1 : (1#64).toNat = 1 := rfl
  rw [h1, SimModule.stateAt_ofWordModule, encodeTraceOutputs64_ofWordModule] at hm'
  exact hm'

/-- **End-to-End `QSeqModule` Multi-Cycle Trace Soundness (`<= std3`):**
Composes `simRunTrace_wp` on `simOfQSeq qm` with `simOfQSeq_stateAt` (`flattenQSeq_stateAt`)
and `simOfQSeq_outAt` (`flattenQSeq_outAt`), proving that the lowered QBE trace runner computes
`State.pack (qm.stateAt s0 inputs nCycles.toNat)` and every cycle's packed output
`Out.pack (qm.outAt s0 inputs t)` (`t < nCycles.toNat`). -/
theorem traceSound_qSeq {In State Out : QType}
    (qm : QSeqModule In State Out) (hwf : qm.Wf)
    {tickName : Sym} (traceName : Sym) {tickTf : LeanQbe.T.TFlatFn}
    (hchk : checkSimModuleLe64 (simOfQSeq qm) = true)
    (hcomp : compileSimTickMask tickName (simOfQSeq qm) = .ok tickTf)
    (Γ : Env)
    (hEnvTick : ∀ args m Q X,
      simTickMaskSpec (simOfQSeq qm) args m Q X →
      Γ tickName [i64, i64, i64, i64] [i64] args m Q X)
    (pIn0 pSt pOut0 nCycles : BitVec 64)
    (s0 : State.interp) (inputs : Nat → In.interp)
    (out0 : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (houtLen : out0.length = nCycles.toNat * 1)
    (hm : (array64 pIn0
        (encodeTraceInputs64 (In := [In.size])
          (fun k => (In.pack (inputs k), ())) nCycles.toNat) ⋆
      array64 pSt (encodeHVec64 (ws := [State.size]) (State.pack s0, ())) ⋆
      array64 pOut0 out0 ⋆ R) m)
    (hQ : ∀ (outWords : List (BitVec 64)) (m' : Mem 64),
      outWords.length = nCycles.toNat ∧
      (∀ t < nCycles.toNat,
        (outWords.drop t).take 1 = [encode64 (Out.pack (qm.outAt s0 inputs t))]) →
      (array64 pIn0
          (encodeTraceInputs64 (In := [In.size])
            (fun k => (In.pack (inputs k), ())) nCycles.toNat) ⋆
        array64 pSt [encode64 (State.pack (qm.stateAt s0 inputs nCycles.toNat))] ⋆
        array64 pOut0 outWords ⋆ R) m' →
      Q (1#64, ()) m') :
    (∃ (has : tickTf.toFn.as = [i64, i64, i64, i64]) (hrs : tickTf.toFn.rs = [i64]),
      ∀ (xs : Tup Val tickTf.toFn.as) (m0 : Mem 64) (Q0 : Post tickTf.toFn.rs) (X0 : XPost),
        simTickMaskSpec (simOfQSeq qm) (has ▸ xs) m0 (hrs ▸ Q0) X0 →
        Func.wp Γ tickTf.toFn.body xs m0 Q0 X0) ∧
    Func.wp Γ
      (mkSimRunTraceFn traceName tickName 1 1 1#64).body
      (pIn0, pSt, pOut0, nCycles, ()) m Q X := by
  let tr : Nat → BitVecs [In.size] := fun k => (In.pack (inputs k), ())
  refine ⟨tickMask_wp_refines_simModule hchk hcomp Γ, ?_⟩
  refine simRunTrace_wp traceName tickName (simOfQSeq qm) 1#64 Γ hEnvTick
    (pIn0, pSt, pOut0, nCycles, ()) m Q X
    ⟨(State.pack s0, ()), tr, out0, R, houtLen, hm, fun m' hm' => ?_⟩
  have h1 : (1#64).toNat = 1 := rfl
  rw [h1, simOfQSeq_stateAt qm hwf s0 inputs nCycles.toNat] at hm'
  refine hQ (encodeTraceOutputs64 (simOfQSeq qm) (State.pack s0, ()) 1 tr nCycles.toNat) m'
    ⟨?_, fun t ht => ?_⟩ hm'
  · have hlen := encodeTraceOutputs64_length (simOfQSeq qm) (State.pack s0, ()) 1 tr nCycles.toNat
    simpa using hlen
  · have hfr := encodeTraceOutputs64_frame (simOfQSeq qm) (State.pack s0, ()) 1 tr ht
    have houtEq := simOfQSeq_outAt qm hwf s0 inputs t
    simpa [tr, houtEq, encodeHVec64] using hfr

/-- **End-to-End `QSeqModule → QBE Native Sim → Silicon Netlist` Trace Equivalence (`<= std3`):**
Composes `traceSound_qSeq` with `TraceEquiv.traceEquiv_of_singleStepEquiv`, certifying that for
any `SingleStepEquiv` silicon netlist `netStep` under `BijectiveRMap`, the compiled QBE simulator's
final state is `RMap`-related to `netStateAt` and every cycle's output word matches `netOutAt`
bit-for-bit. -/
theorem traceSound_qSeq_silicon_netlist {In State Out : QType}
    (qm : QSeqModule In State Out) (hwf : qm.Wf)
    (netStep : BitVec State.size → BitVec In.size → BitVec State.size × BitVec Out.size)
    (rmap : Fin State.size → Fin State.size)
    (invBit : Fin State.size → Bool)
    (hBij : BijectiveRMap State.size rmap)
    (hStepEq : SingleStepEquiv qm netStep rmap invBit)
    {tickName : Sym} (traceName : Sym) {tickTf : LeanQbe.T.TFlatFn}
    (hchk : checkSimModuleLe64 (simOfQSeq qm) = true)
    (hcomp : compileSimTickMask tickName (simOfQSeq qm) = .ok tickTf)
    (Γ : Env)
    (hEnvTick : ∀ args m Q X,
      simTickMaskSpec (simOfQSeq qm) args m Q X →
      Γ tickName [i64, i64, i64, i64] [i64] args m Q X)
    (pIn0 pSt pOut0 nCycles : BitVec 64)
    (q0 : State.interp) (a0 : BitVec State.size)
    (hInitRel : StatesRelated rmap invBit q0 a0)
    (inputs : Nat → In.interp)
    (out0 : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (houtLen : out0.length = nCycles.toNat * 1)
    (hm : (array64 pIn0
        (encodeTraceInputs64 (In := [In.size])
          (fun k => (In.pack (inputs k), ())) nCycles.toNat) ⋆
      array64 pSt (encodeHVec64 (ws := [State.size]) (State.pack q0, ())) ⋆
      array64 pOut0 out0 ⋆ R) m)
    (hQ : ∀ (qEnd : State.interp) (outWords : List (BitVec 64)) (m' : Mem 64),
      StatesRelated rmap invBit qEnd
        (netStateAt netStep a0 (fun k => In.pack (inputs k)) nCycles.toNat) →
      outWords.length = nCycles.toNat →
      (∀ t < nCycles.toNat,
        (outWords.drop t).take 1 =
          [encode64 (netOutAt netStep a0 (fun k => In.pack (inputs k)) t)]) →
      (array64 pIn0
          (encodeTraceInputs64 (In := [In.size])
            (fun k => (In.pack (inputs k), ())) nCycles.toNat) ⋆
        array64 pSt [encode64 (State.pack qEnd)] ⋆
        array64 pOut0 outWords ⋆ R) m' →
      Q (1#64, ()) m') :
    Func.wp Γ
      (mkSimRunTraceFn traceName tickName 1 1 1#64).body
      (pIn0, pSt, pOut0, nCycles, ()) m Q X := by
  have hTrEq := traceEquiv_of_singleStepEquiv qm netStep rmap invBit hBij hStepEq
  refine (traceSound_qSeq qm hwf traceName hchk hcomp Γ hEnvTick
    pIn0 pSt pOut0 nCycles q0 inputs out0 R m Q X houtLen hm
    (fun outWords m' ⟨hlen, hframes⟩ hm' => ?_)).2
  refine hQ (qm.stateAt q0 inputs nCycles.toNat) outWords m'
    (hTrEq q0 a0 hInitRel inputs nCycles.toNat).1 hlen (fun t ht => ?_) hm'
  rw [hframes t ht, (hTrEq q0 a0 hInitRel inputs t).2]

/-! ## 5. Phase 4 Multi-Clock, Clockless T2, Async-Reset Precedence, & ICG Stutter Corollaries -/

/-- **Phase 4 T2 Clockless Combinational Propagation (`qz_eval_comb`, `<= std3`):**
`compileSimEvalComb` updates `pOut` to `encodeHVec64 (sm.evalComb ins regs)` with zero clock edges
and strictly preserves `array64 pSt (encodeHVec64 regs)` (certifying clockless tri-state paths such
as `safe_kill` -> `uio_oe`). -/
theorem evalComb_clockless_wp {In Reg Out : List Nat}
    {name : Sym} {sm : SimModule In Reg Out} {tf : LeanQbe.T.TFlatFn}
    (hchk : checkSimModuleLe64 sm = true)
    (hcomp : compileSimEvalComb name sm = .ok tf) (Γ : Env)
    (pIn pSt pOut : BitVec 64)
    (ins : BitVecs In) (regs : BitVecs Reg)
    (out0 : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post tf.toFn.rs) (X : XPost)
    (houtLen : out0.length = Out.length)
    (hm : (array64 pIn (encodeHVec64 ins) ⋆ array64 pSt (encodeHVec64 regs) ⋆
      array64 pOut out0 ⋆ R) m) :
    ∃ (has : tf.toFn.as = [i64, i64, i64]) (hrs : tf.toFn.rs = [i64]),
      ∀ (xs : Tup Val tf.toFn.as),
        @Eq (Tup Val [i64, i64, i64]) (has ▸ xs) (pIn, pSt, pOut, ()) →
        (∀ m' : Mem 64,
          (array64 pIn (encodeHVec64 ins) ⋆ array64 pSt (encodeHVec64 regs) ⋆
            array64 pOut (encodeHVec64 (sm.evalComb ins regs)) ⋆ R) m' →
          (hrs ▸ Q) (1#64, ()) m') →
        Func.wp Γ tf.toFn.body xs m Q X := by
  obtain ⟨has, hrs, hwp⟩ := evalComb_wp_refines_simModule hchk hcomp Γ
  refine ⟨has, hrs, fun xs hxs hQ => hwp xs m Q X ?_⟩
  rw [hxs]
  exact ⟨ins, regs, out0, R, houtLen, hm, hQ⟩

/-- **Phase 4 Clockless Non-Zero Async-Reset Loading (`qz_apply_async_resets`, `<= std3`):**
When head register `0` (`w :: ws`) has an asserted `AsyncReset` (`ar.resetVal w`, including
arbitrary non-zero seeds), `compileSimApplyAsyncResets` writes `encode64 (ar.resetVal w)` to
`pSt[0]` immediately without a clock edge. -/
theorem applyAsyncResets_nonzero_head_wp {In : List Nat} {w : Nat} {ws Out : List Nat}
    {name : Sym} {sm : SimModule In (w :: ws) Out} {tf : LeanQbe.T.TFlatFn}
    (hchk : checkSimModuleLe64 sm = true)
    (hcomp : compileSimApplyAsyncResets name sm = .ok tf) (Γ : Env)
    (pIn pSt : BitVec 64)
    (ins : BitVecs In) (cur : BitVec w) (rest : BitVecs ws)
    (rd : RegDesc) (ar : AsyncReset)
    (hrd : sm.regs[0]? = some rd) (har : rd.asyncReset? = some ar)
    (hassert : ar.isAsserted (sm.evalEnv ins (cur, rest)) = true)
    (R : Mem 64 → Prop) (m : Mem 64) (Q : Post tf.toFn.rs) (X : XPost)
    (hm : (array64 pIn (encodeHVec64 ins) ⋆
      array64 pSt (encodeHVec64 (ws := w :: ws) (cur, rest)) ⋆ R) m) :
    ∃ (has : tf.toFn.as = [i64, i64]) (hrs : tf.toFn.rs = [i64]),
      ∀ (xs : Tup Val tf.toFn.as),
        @Eq (Tup Val [i64, i64]) (has ▸ xs) (pIn, pSt, ()) →
        (∀ m' : Mem 64,
          (array64 pIn (encodeHVec64 ins) ⋆
            cell64 pSt (encode64 (ar.resetVal w)) ⋆
            array64 (pSt + 8)
              (encodeHVec64
                (applyAsyncResetsAux sm.regs (sm.evalEnv ins (cur, rest)) ws rest 1)) ⋆
            R) m' →
          (hrs ▸ Q) (1#64, ()) m') →
        Func.wp Γ tf.toFn.body xs m Q X := by
  obtain ⟨has, hrs, hwp⟩ := applyAsyncResets_wp_refines_simModule hchk hcomp Γ
  refine ⟨has, hrs, fun xs hxs hQ => hwp xs m Q X ?_⟩
  rw [hxs]
  refine ⟨ins, (cur, rest), R, hm, fun m' hm' => hQ m' ?_⟩
  have happ :
      sm.applyAsyncResets ins (cur, rest) =
        (ar.resetVal w,
         applyAsyncResetsAux sm.regs (sm.evalEnv ins (cur, rest)) ws rest 1) := by
    rw [SimModule.applyAsyncResets, applyAsyncResetsAux]
    simp [hrd, har, hassert]
  rw [happ] at hm'
  dsimp only [encodeHVec64, array64_cons] at hm'
  fperm hm'

/-- **Phase 4 Async-Reset Precedence over Clock & ICG (`qz_tick_domains_mask`, `<= std3`):**
Composes `tickMask_wp_refines_simModule` with `SimModule.asyncReset_precedence_head`: when `ar`
is asserted on register `0`, `compileSimTickMask` forces `pSt[0]` to `encode64 (ar.resetVal w)`
regardless of `domMaskV` (even if `domMaskV = 0#64` or `domainIcgEnabled = false`). -/
theorem tickMask_asyncReset_precedence_wp {In : List Nat} {w : Nat} {ws Out : List Nat}
    {name : Sym} {sm : SimModule In (w :: ws) Out} {tf : LeanQbe.T.TFlatFn}
    (hchk : checkSimModuleLe64 sm = true)
    (hcomp : compileSimTickMask name sm = .ok tf) (Γ : Env)
    (pIn pSt pOut domMaskV : BitVec 64)
    (ins : BitVecs In) (cur : BitVec w) (rest : BitVecs ws)
    (rd : RegDesc) (ar : AsyncReset)
    (hrd : sm.regs[0]? = some rd) (har : rd.asyncReset? = some ar)
    (hassert : ar.isAsserted (sm.evalEnv ins (cur, rest)) = true)
    (out0 : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post tf.toFn.rs) (X : XPost)
    (houtLen : out0.length = Out.length)
    (hm : (array64 pIn (encodeHVec64 ins) ⋆
      array64 pSt (encodeHVec64 (ws := w :: ws) (cur, rest)) ⋆
      array64 pOut out0 ⋆ R) m) :
    ∃ (has : tf.toFn.as = [i64, i64, i64, i64]) (hrs : tf.toFn.rs = [i64]),
      ∀ (xs : Tup Val tf.toFn.as),
        @Eq (Tup Val [i64, i64, i64, i64]) (has ▸ xs) (pIn, pSt, pOut, domMaskV, ()) →
        (∀ m' : Mem 64,
          let stepRes := sm.stepMask domMaskV.toNat ins (cur, rest)
          (array64 pIn (encodeHVec64 ins) ⋆
            cell64 pSt (encode64 (ar.resetVal w)) ⋆
            array64 (pSt + 8) (encodeHVec64 stepRes.1.2) ⋆
            array64 pOut (encodeHVec64 stepRes.2) ⋆ R) m' →
          (hrs ▸ Q) (1#64, ()) m') →
        Func.wp Γ tf.toFn.body xs m Q X := by
  obtain ⟨has, hrs, hwp⟩ := tickMask_wp_refines_simModule hchk hcomp Γ
  refine ⟨has, hrs, fun xs hxs hQ => hwp xs m Q X ?_⟩
  rw [hxs]
  refine ⟨ins, (cur, rest), out0, R, houtLen, hm, fun m' hm' => hQ m' ?_⟩
  have hprec := SimModule.asyncReset_precedence_head sm.domains sm.regs
    (sm.evalEnv ins (cur, rest)) domMaskV.toNat w ws cur rest 0 rd ar hrd har hassert
  have hhead : (sm.stepMask domMaskV.toNat ins (cur, rest)).1.1 = ar.resetVal w := hprec
  rcases hst : (sm.stepMask domMaskV.toNat ins (cur, rest)).1 with ⟨stHead, stTail⟩
  rw [hst] at hhead hm'
  dsimp only at hhead
  subst hhead
  dsimp only [encodeHVec64, array64_cons] at hm'
  fperm hm'

/-- **Phase 4 Split-Bank ICG Stutter (`qz_tick_domains_mask`, `<= std3`):**
Composes `tickMask_wp_refines_simModule` with `SimModule.icg_stutter_head`: when `rd` has no
asserted async reset and its domain's ICG enable is `false` (`0#1`), `compileSimTickMask` stutters
`pSt[0]` at `encode64 cur` even when `domMaskV` ticks `rd.domainId`. -/
theorem tickMask_icg_stutter_wp {In : List Nat} {w : Nat} {ws Out : List Nat}
    {name : Sym} {sm : SimModule In (w :: ws) Out} {tf : LeanQbe.T.TFlatFn}
    (hchk : checkSimModuleLe64 sm = true)
    (hcomp : compileSimTickMask name sm = .ok tf) (Γ : Env)
    (pIn pSt pOut domMaskV : BitVec 64)
    (ins : BitVecs In) (cur : BitVec w) (rest : BitVecs ws)
    (rd : RegDesc)
    (hrd : sm.regs[0]? = some rd)
    (hnoRst : ∀ ar, rd.asyncReset? = some ar → ar.isAsserted (sm.evalEnv ins (cur, rest)) = false)
    (hdis : domainIcgEnabled sm.domains (sm.evalEnv ins (cur, rest)) rd.domainId = false)
    (out0 : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post tf.toFn.rs) (X : XPost)
    (houtLen : out0.length = Out.length)
    (hm : (array64 pIn (encodeHVec64 ins) ⋆
      array64 pSt (encodeHVec64 (ws := w :: ws) (cur, rest)) ⋆
      array64 pOut out0 ⋆ R) m) :
    ∃ (has : tf.toFn.as = [i64, i64, i64, i64]) (hrs : tf.toFn.rs = [i64]),
      ∀ (xs : Tup Val tf.toFn.as),
        @Eq (Tup Val [i64, i64, i64, i64]) (has ▸ xs) (pIn, pSt, pOut, domMaskV, ()) →
        (∀ m' : Mem 64,
          let stepRes := sm.stepMask domMaskV.toNat ins (cur, rest)
          (array64 pIn (encodeHVec64 ins) ⋆
            cell64 pSt (encode64 cur) ⋆
            array64 (pSt + 8) (encodeHVec64 stepRes.1.2) ⋆
            array64 pOut (encodeHVec64 stepRes.2) ⋆ R) m' →
          (hrs ▸ Q) (1#64, ()) m') →
        Func.wp Γ tf.toFn.body xs m Q X := by
  obtain ⟨has, hrs, hwp⟩ := tickMask_wp_refines_simModule hchk hcomp Γ
  refine ⟨has, hrs, fun xs hxs hQ => hwp xs m Q X ?_⟩
  rw [hxs]
  refine ⟨ins, (cur, rest), out0, R, houtLen, hm, fun m' hm' => hQ m' ?_⟩
  have hstut := SimModule.icg_stutter_head sm.domains sm.regs
    (sm.evalEnv ins (cur, rest)) domMaskV.toNat w ws cur rest 0 rd hrd hnoRst hdis
  have hhead : (sm.stepMask domMaskV.toNat ins (cur, rest)).1.1 = cur := hstut
  rcases hst : (sm.stepMask domMaskV.toNat ins (cur, rest)).1 with ⟨stHead, stTail⟩
  rw [hst] at hhead hm'
  dsimp only at hhead
  subst hhead
  dsimp only [encodeHVec64, array64_cons] at hm'
  fperm hm'

#assert_std3 simRunTrace_wp
#assert_std3 traceSound_simModule
#assert_std3 traceSound_wordModule
#assert_std3 traceSound_qSeq
#assert_std3 traceSound_qSeq_silicon_netlist
#assert_std3 evalComb_clockless_wp
#assert_std3 applyAsyncResets_nonzero_head_wp
#assert_std3 tickMask_asyncReset_precedence_wp
#assert_std3 tickMask_icg_stutter_wp

end

/-! ## 6. Canonical SerDes PRBS/BER + `safe_kill` + ICG `QSeqModule` Canary (`qSerdesBer`) -/

@[expose] public section

/-- Combinational transition function for `qSerdesBer`:
- `inp : BitVec 16` = `{rxByte[15:8], reserved[7:3], icgEn[2], safeKill[1], rstN[0]}`
- `st  : BitVec 16` = `{berCnt[15:8], prbs[7:0]}`
- `out : BitVec 16` = `{uioOe[15], berCnt[14:8], txClamped[7:0]}`
  (`safeKill = 1` clamps `txClamped = 0#8` and `uioOe = 0#1` in 0 cycles, `rstN = 0` loads non-zero
  PRBS seed `0xA5#8`, and `icgEn = 0` stutters both `prbs` and `berCnt`). -/
def qSerdesBerStep {var fn} :
    QFns var fn (.pair (.bits 16) (.bits 16)) (.pair (.bits 16) (.bits 16)) :=
  (quartz|
    fn step (arg) :=
      ((if !slice(arg.2, 0, 1) then 0#8
        else if slice(arg.2, 2, 1) then slice(arg.1, 8, 8) + 1#8
        else slice(arg.1, 8, 8)) ++
       (if !slice(arg.2, 0, 1) then 0xA5#8
        else if slice(arg.2, 2, 1) then
          ((slice(arg.1, 0, 8) <<< 1#8) ^^^ (slice(arg.1, 0, 8) >>> 1#8)) ^^^ 0xB9#8
        else slice(arg.1, 0, 8)),
       ((!slice(arg.2, 1, 1)) ++ slice(arg.1, 8, 7)) ++
       (if slice(arg.2, 1, 1) then 0#8
        else (slice(arg.1, 0, 8) ^^^ slice(arg.2, 8, 8)))))

/-- SerDes PRBS/BER + clockless `safe_kill` + ICG counter `QSeqModule`. -/
def qSerdesBer : QSeqModule (.bits 16) (.bits 16) (.bits 16) where
  name := "qz_serdes_ber"
  initState := .det 0x00A5#16
  step := fun {_var _fn} => qSerdesBerStep

/-- Flattened `SimModule [16] [16] [16]` lowered from `qSerdesBer`. -/
def canarySim : SimModule [16] [16] [16] :=
  simOfQSeq qSerdesBer

/-- Exported 4-argument C-ABI wrapper `qz_canary_sim(outPtr, inPtr, inLen, workPtr) -> rc`
(`NativeAbi.buf1_2Scr 40 8 40`):
- Validates `inLen == 40` (`5` `u64` words = `[s0, in0, in1, in2, in3]`) AND that all `5` words
  are canonical `16`-bit limb values (`w < 65536`); returns `0` otherwise.
- Copies `s0` into `*workPtr`, calls `qz_canary_trace(inPtr + 8, workPtr, outPtr, 4)`, stores
  final state `*workPtr` to `*(outPtr + 32)`, and returns `1`. -/
def canarySimEntryBody : Func [i64, i64, i64, i64] [i64] :=
  fun _V _L (outPtr, inPtr, inLen, workPtr, ()) =>
    .let_ (op2 (.cmp .eq i64) (.var inLen) (.imm 40#64)) fun (okLen, ()) =>
    .jnz (.var okLen)
      (.load i64 (.var inPtr) fun w0 =>
       .let_ (op2 (.add i64) (.var inPtr) (.imm 8#64)) fun (pIn1, ()) =>
       .load i64 (.var pIn1) fun w1 =>
       .let_ (op2 (.add i64) (.var inPtr) (.imm 16#64)) fun (pIn2, ()) =>
       .load i64 (.var pIn2) fun w2 =>
       .let_ (op2 (.add i64) (.var inPtr) (.imm 24#64)) fun (pIn3, ()) =>
       .load i64 (.var pIn3) fun w3 =>
       .let_ (op2 (.add i64) (.var inPtr) (.imm 32#64)) fun (pIn4, ()) =>
       .load i64 (.var pIn4) fun w4 =>
       .let_ (op2 (.cmp .ult i64) (.var w0) (.imm 65536#64)) fun (c0, ()) =>
       .let_ (op2 (.cmp .ult i64) (.var w1) (.imm 65536#64)) fun (c1, ()) =>
       .let_ (op2 (.cmp .ult i64) (.var w2) (.imm 65536#64)) fun (c2, ()) =>
       .let_ (op2 (.cmp .ult i64) (.var w3) (.imm 65536#64)) fun (c3, ()) =>
       .let_ (op2 (.cmp .ult i64) (.var w4) (.imm 65536#64)) fun (c4, ()) =>
       .let_ (op2 (.and .bool) (.var c0) (.var c1)) fun (c01, ()) =>
       .let_ (op2 (.and .bool) (.var c2) (.var c3)) fun (c23, ()) =>
       .let_ (op2 (.and .bool) (.var c01) (.var c23)) fun (c03, ()) =>
       .let_ (op2 (.and .bool) (.var c03) (.var c4)) fun (okCanon, ()) =>
       .jnz (.var okCanon)
         (.store (.var w0) (.var workPtr) <|
          .call "qz_canary_trace" (as := [i64, i64, i64, i64]) (bs := [i64])
            (.var pIn1, .var workPtr, .var outPtr, .imm 4#64, ()) fun _ =>
          .load i64 (.var workPtr) fun sEnd =>
          .let_ (op2 (.add i64) (.var outPtr) (.imm 32#64)) fun (pOutEnd, ()) =>
          .store (.var sEnd) (.var pOutEnd) <|
          .ret (.imm 1#64, ()))
         (.ret (.imm 0#64, ())))
      (.ret (.imm 0#64, ()))

end

end LeanQbe.T.Examples.Quartz.Sim
